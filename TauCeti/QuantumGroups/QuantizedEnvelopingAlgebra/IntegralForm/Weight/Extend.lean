/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Functoriality
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Weight.Grading
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Weight.Quotient.ChangeOfDatum

/-!
# Extending the action on a weight module along a morphism of Cartan data

Let `φ : D → D'` be a morphism of Cartan data, with transpose `φ^* : X' → X` on weights, and let `R`
be a commutative `ℤ[v, v⁻¹]`-algebra. Let `M` be a `U_R(D)`-module with a weight grading, all of
whose weights lie in the image of `φ^*`. This file shows that the action of `U_R(D)` on `M` is the
restriction of an action of `U_R(D')` for which `M` has a weight grading by `X'`.

The map `φ^*` need not be injective. The simple roots of a Cartan datum are linearly independent, so
there is a section `s` of `φ^*` over its image that is compatible with adding simple roots
(`CartanDatum.Hom.exists_weightMap_section`), and a vector of weight `λ` for `D` gets the weight
`s λ` for `D'`.

For the proof, let `P` be the direct sum of the modules `U_R(D') 1_(s λ)`, over the vectors `m` of
`M` of weight `λ`, for all `λ` in the image of `φ^*`. The isomorphisms
`U_R(D) 1_(φ^* μ) ≃ U_R(D') 1_μ` give a surjection `π : P → M` that sends the generator with index
`m` to `m`, and `π (φ(u) p) = u π(p)` for `u ∈ U_R(D)`. An element of `U_R(D')` acts on a vector of
weight `μ` as some element of `U_R(D)`. The kernel of `π` is spanned by weight vectors for `D'`, so
it is stable under `U_R(D')`, and `M` is a quotient of the `U_R(D')`-module `P`.

## Main results

* `TauCeti.CartanDatum.Hom.exists_weightMap_section`: the section `s`.
* `TauCeti.QuantizedEnvelopingAlgebra.exists_sub_specializedFormMap_mem_integralFormWeightIdeal`:
  every element of `U_R(D')` is congruent to the image of an element of `U_R(D)` modulo the left
  ideal of a weight.
* `TauCeti.QuantizedEnvelopingAlgebra.IsWeightGrading.exists_algHom_specializedFormMap`: the
  extension of the action.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §23.1 and §31.1.
-/

public section

open LaurentPolynomial
open scoped DirectSum

namespace TauCeti

variable {ι X Y X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  {D : CartanDatum ι X Y} {D' : CartanDatum ι X' Y'}

/-- The transpose of a morphism `φ : D → D'` of Cartan data has a section over its image that is
compatible with adding integral combinations of simple roots. -/
theorem CartanDatum.Hom.exists_weightMap_section (φ : CartanDatum.Hom D D') :
    ∃ s : X → X', ∀ x ∈ Set.range φ.weightMap, φ.weightMap (s x) = x ∧
      ∀ c : ι →₀ ℤ, s (x + Finsupp.linearCombination ℤ D.root c) =
        s x + Finsupp.linearCombination ℤ D'.root c := by
  classical
  let Q : Submodule ℤ X := LinearMap.range (Finsupp.linearCombination ℤ D.root)
  -- `r x` represents the coset of `x`, and `x = r x + ∑ cᵢ αᵢ` for `c = d x`.
  let r (x : X) : X := (Q.mkQ x).out
  have hr (x : X) : ∃ c, Finsupp.linearCombination ℤ D.root c = x - r x :=
    (Submodule.Quotient.eq Q).mp (Quotient.out_eq (Q.mkQ x)).symm
  choose d hd using hr
  have hφ (c : ι →₀ ℤ) : φ.weightMap (Finsupp.linearCombination ℤ D'.root c) =
      Finsupp.linearCombination ℤ D.root c := by
    simp [Finsupp.linearCombination_apply, Finsupp.sum]
  refine ⟨fun x => Function.invFun φ.weightMap (r x) + Finsupp.linearCombination ℤ D'.root (d x),
    fun x hx => ⟨?_, fun c => ?_⟩⟩
  · have hrx : r x ∈ Set.range φ.weightMap := by
      obtain ⟨y, rfl⟩ := hx
      exact ⟨y - Finsupp.linearCombination ℤ D'.root (d (φ.weightMap y)), by
        rw [map_sub, hφ, hd, sub_sub_cancel]⟩
    rw [map_add, hφ, Function.invFun_eq hrx, hd, add_sub_cancel]
  · have hrc : r (x + Finsupp.linearCombination ℤ D.root c) = r x :=
      congrArg Quotient.out ((Submodule.Quotient.eq Q).mpr ⟨c, (add_sub_cancel_left _ _).symm⟩)
    have hdc : d (x + Finsupp.linearCombination ℤ D.root c) = d x + c :=
      D.linearIndependent_root (by rw [hd, hrc, map_add, hd]; abel)
    simp only [hrc, hdc, map_add, add_assoc]

namespace QuantizedEnvelopingAlgebra

variable [DecidableEq ι] {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]

/-- Every element of `U_R(D')` is congruent to the image of an element of `U_R(D)` modulo the left
ideal of `μ`. So the two act in the same way on vectors of weight `μ`. -/
theorem exists_sub_specializedFormMap_mem_integralFormWeightIdeal (φ : CartanDatum.Hom D D')
    (μ : X') (u' : IntegralFormBaseChange D' R) :
    ∃ u, u' - specializedFormMap R φ u ∈ integralFormWeightIdeal D' R μ := by
  obtain ⟨x, hx⟩ := (weightQuotientMap_bijective R φ μ).surjective (Submodule.Quotient.mk u')
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [weightQuotientMap_mk] at hx
  exact ⟨u, (Submodule.Quotient.eq _).mp hx.symm⟩

section Weights

variable [DecidableEq X]

/-- The degrees of `U_R` are integral combinations of simple roots. -/
theorem exists_linearCombination_eq_of_specializedGrading_piece_ne_bot {ν : X}
    (h : (specializedGrading D R).piece ν ≠ ⊥) : ∃ c, Finsupp.linearCombination ℤ D.root c = ν := by
  by_contra! hc
  exact h (eq_bot_iff.mpr (specializedGrading_piece_le_iff.mpr fun c _ h _ => (hc c h).elim))

/-- The weights of `U_R 1_μ` differ from `μ` by integral combinations of simple roots. -/
theorem exists_add_linearCombination_eq_of_weightQuotientGrading_piece_ne_bot {μ ν : X}
    (h : (weightQuotientGrading D R μ).piece ν ≠ ⊥) :
    ∃ c, μ + Finsupp.linearCombination ℤ D.root c = ν := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp h
  obtain ⟨u, hu, rfl⟩ := mem_weightQuotientGrading_piece.mp hx
  obtain ⟨c, hc⟩ := exists_linearCombination_eq_of_specializedGrading_piece_ne_bot
    ((Submodule.ne_bot_iff _).mpr ⟨u, hu, fun h0 => hx0 (by
      subst h0
      exact zero_smul (IntegralFormBaseChange D R) (weightGenerator D R μ))⟩)
  exact ⟨c, by rw [hc, add_sub_cancel]⟩

end Weights

variable {M : Type*} [AddCommGroup M] [Module R M] [Module (IntegralFormBaseChange D R) M]
  [IsScalarTower R (IntegralFormBaseChange D R) M]

section Kernel

variable {P : Type*} [AddCommGroup P] [Module R P] [Module (IntegralFormBaseChange D' R) P]
  [IsScalarTower R (IntegralFormBaseChange D' R) P] {φ : CartanDatum.Hom D D'} {π : P →ₗ[R] M}

/-- A map `π : P → M` that carries the action of `φ(u)` to the action of `u` sends vectors of weight
`μ` for `D'` to vectors of weight `φ^* μ` for `D`. -/
private theorem map_mem_toralWeightSpace_weightMap
    (hπ : ∀ u p, π (specializedFormMap R φ u • p) = u • π p) {μ : X'} {p : P}
    (hp : p ∈ toralWeightSpace D' R P μ) : π p ∈ toralWeightSpace D R M (φ.weightMap μ) := by
  refine integralFormWeightIdeal_le_ker_toSpanSingleton_iff.mp fun u hu => ?_
  have h := integralFormWeightIdeal_le_ker_toSpanSingleton_iff.mpr hp
    (specializedFormMap_mem_integralFormWeightIdeal R hu)
  rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at h ⊢
  rw [← hπ, h, map_zero]

/-- If `π : P → M` carries the action of `φ(u)` to the action of `u`, and the transpose `φ^*` is
injective on the weights of `P`, then the kernel of `π` is stable under `U_R(D')`. -/
private theorem map_smul_eq_zero_of_injOn [DecidableEq X'] {G : InternalGrading R P X'}
    (hG : IsWeightGrading D' G) (hφ : Set.InjOn φ.weightMap {μ | G.piece μ ≠ ⊥})
    (hπ : ∀ u p, π (specializedFormMap R φ u • p) = u • π p) (u' : IntegralFormBaseChange D' R)
    {p : P} (hp : π p = 0) : π (u' • p) = 0 := by
  classical
  let x (μ : X') : P := DirectSum.decompose G.piece p μ
  let S := (DirectSum.decompose G.piece p).support
  have hx (μ : X') : x μ ∈ G.piece μ := (DirectSum.decompose G.piece p μ).property
  have hsum : ∑ μ ∈ S, x μ = p := DirectSum.sum_support_decompose G.piece p
  have hS : Set.InjOn φ.weightMap (S : Set X') :=
    hφ.mono fun μ hμ => (Submodule.ne_bot_iff _).mpr
      ⟨x μ, hx μ, fun h => DFinsupp.mem_support_iff.mp hμ (Subtype.ext h)⟩
  -- The components of `p` are in the kernel, since their images have different weights.
  have h0 (μ : X') (hμ : μ ∈ S) : π (x μ) = 0 := by
    have hi (ν : X') (hν : ν ∈ S) :
        Function.invFunOn φ.weightMap (S : Set X') (φ.weightMap ν) = ν :=
      hS.leftInvOn_invFunOn hν
    have h := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp (iSupIndep_toralWeightSpace D R M)
      (S.image φ.weightMap) (fun κ => π (x (Function.invFunOn φ.weightMap (S : Set X') κ)))
      (fun κ hκ => by
        obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp hκ
        rw [hi ν hν]
        exact map_mem_toralWeightSpace_weightMap hπ (hG.piece_le ν (hx ν)))
      (by
        rw [Finset.sum_image hS, Finset.sum_congr rfl fun ν hν => by rw [hi ν hν], ← map_sum, hsum,
          hp])
      (φ.weightMap μ) (Finset.mem_image_of_mem _ hμ)
    rwa [hi μ hμ] at h
  rw [← hsum, Finset.smul_sum, map_sum]
  refine Finset.sum_eq_zero fun μ hμ => ?_
  obtain ⟨u, hu⟩ := exists_sub_specializedFormMap_mem_integralFormWeightIdeal φ μ u'
  have h := integralFormWeightIdeal_le_ker_toSpanSingleton_iff.mpr (hG.piece_le μ (hx μ)) hu
  rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, sub_smul, sub_eq_zero] at h
  rw [h, hπ, h0 μ hμ, smul_zero]

/-- Let `π : P → M` be a map that carries the action of `φ(u)` to the action of `u`, where `P` has a
weight grading for `D'` with weights `μ` that satisfy `s (φ^* μ) = μ`. If every element of `M` of
degree `x` is the image of a vector of weight `s x`, then the action of `U_R(D')` on `P` descends
to `M`, and the elements of `M` of degree `x` have weight `s x` for it. -/
private theorem exists_algHom_of_lift [DecidableEq X] [DecidableEq X'] {GP : InternalGrading R P X'}
    (hGP : IsWeightGrading D' GP) (G : InternalGrading R M X) {s : X → X'}
    (hs : ∀ μ, GP.piece μ ≠ ⊥ → s (φ.weightMap μ) = μ)
    (hπ : ∀ u p, π (specializedFormMap R φ u • p) = u • π p)
    (hl : ∀ x, ∀ m ∈ G.piece x, ∃ p ∈ toralWeightSpace D' R P (s x), π p = m) :
    ∃ (ρ : IntegralFormBaseChange D' R →ₐ[R] Module.End R M) (G' : InternalGrading R M X'),
      (∀ u m, ρ (specializedFormMap R φ u) m = u • m) ∧
        ∀ μ, ∀ m ∈ G'.piece μ, ∀ u ∈ integralFormWeightIdeal D' R μ, ρ u m = 0 := by
  have hsurj : Function.Surjective π := by
    refine LinearMap.range_eq_top.mp (top_le_iff.mp ?_)
    rw [← G.isInternal.submodule_iSup_eq_top]
    refine iSup_le fun x m hm => ?_
    obtain ⟨p, -, hp⟩ := hl x m hm
    exact ⟨p, hp⟩
  -- The kernel `K` of `π` is stable under `U_R(D')`, which therefore acts on `P ⧸ K ≃ M`.
  let K : Submodule (IntegralFormBaseChange D' R) P :=
    { LinearMap.ker π with
      smul_mem' := fun u' _ hp => map_smul_eq_zero_of_injOn hGP
        (fun μ hμ ν hν hμν => by rw [← hs μ hμ, hμν, hs ν hν]) hπ u' hp }
  let e : (P ⧸ K) ≃ₗ[R] M :=
    (Submodule.Quotient.restrictScalarsEquiv R K).symm ≪≫ₗ π.quotKerEquivOfSurjective hsurj
  have he (p : P) : e (Submodule.Quotient.mk p) = π p := rfl
  let ρ : IntegralFormBaseChange D' R →ₐ[R] Module.End R M :=
    (e.conjAlgEquiv R).toAlgHom.comp (Algebra.lsmul R R (P ⧸ K))
  have hρ (u' : IntegralFormBaseChange D' R) (p : P) : ρ u' (π p) = π (u' • p) := by
    have hp : e.symm (π p) = Submodule.Quotient.mk p := by rw [← he, e.symm_apply_apply]
    change e (u' • e.symm (π p)) = _
    rw [hp, ← Submodule.Quotient.mk_smul, he]
  refine ⟨ρ, G.coarsen s, fun u m => ?_, fun μ m hm u hu => ?_⟩
  · obtain ⟨p, rfl⟩ := hsurj m
    rw [hρ, hπ]
  · rw [InternalGrading.coarsen_piece] at hm
    refine coarsenGrading_induction (motive := fun m => ρ u m = 0) hm (fun x hx m hm => ?_)
      (map_zero _) fun m m' hm hm' => by rw [map_add, hm, hm', add_zero]
    obtain ⟨p, hp, rfl⟩ := hl x m hm
    have h0 := integralFormWeightIdeal_le_ker_toSpanSingleton_iff.mpr hp (hx ▸ hu)
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at h0
    rw [hρ, h0, map_zero]

end Kernel

/-- The version of `exists_algHom_of_lift` for the direct sum of a family of maps `N i → M`. -/
private theorem exists_algHom_of_lift_directSum [DecidableEq X] [DecidableEq X'] {I : Type*}
    {N : I → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    [∀ i, Module (IntegralFormBaseChange D' R) (N i)]
    [∀ i, IsScalarTower R (IntegralFormBaseChange D' R) (N i)] {φ : CartanDatum.Hom D D'}
    {f : ∀ i, N i →ₗ[R] M} {GN : ∀ i, InternalGrading R (N i) X'}
    (hGN : ∀ i, IsWeightGrading D' (GN i)) (G : InternalGrading R M X) {s : X → X'}
    (hs : ∀ i μ, (GN i).piece μ ≠ ⊥ → s (φ.weightMap μ) = μ)
    (hf : ∀ i u n, f i (specializedFormMap R φ u • n) = u • f i n)
    (hl : ∀ x, ∀ m ∈ G.piece x, m ≠ 0 →
      ∃ i, ∃ n ∈ toralWeightSpace D' R (N i) (s x), f i n = m) :
    ∃ (ρ : IntegralFormBaseChange D' R →ₐ[R] Module.End R M) (G' : InternalGrading R M X'),
      (∀ u m, ρ (specializedFormMap R φ u) m = u • m) ∧
        ∀ μ, ∀ m ∈ G'.piece μ, ∀ u ∈ integralFormWeightIdeal D' R μ, ρ u m = 0 := by
  classical
  have hπ (u : IntegralFormBaseChange D R) (p : ⨁ i, N i) :
      DirectSum.toModule R I M f (specializedFormMap R φ u • p) =
        u • DirectSum.toModule R I M f p := by
    refine DFunLike.congr_fun (f := (DirectSum.toModule R I M f).toAddMonoidHom.comp
      (DistribSMul.toAddMonoidHom (⨁ i, N i) (specializedFormMap R φ u)))
      (g := (DistribSMul.toAddMonoidHom M u).comp (DirectSum.toModule R I M f).toAddMonoidHom)
      (DirectSum.addHom_ext fun i n => ?_) p
    change DirectSum.toModule R I M f (specializedFormMap R φ u •
      DirectSum.lof (IntegralFormBaseChange D' R) I N i n) =
        u • DirectSum.toModule R I M f (DirectSum.lof R I N i n)
    rw [← map_smul, DirectSum.toModule_lof, ← hf]
    exact DirectSum.toModule_lof R i _
  refine exists_algHom_of_lift (IsWeightGrading.directSum hGN) G (s := s) (fun μ hμ => ?_) hπ
    fun x m hm => ?_
  · obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hμ
    rw [InternalGrading.directSum_piece, InternalGrading.mem_directSumPiece_iff] at hx
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! h0
      exact hx0 (DFinsupp.ext h0)
    exact hs i μ ((Submodule.ne_bot_iff _).mpr ⟨x i, hx i, hi⟩)
  · by_cases hm0 : m = 0
    · exact ⟨0, zero_mem _, by rw [map_zero, hm0]⟩
    obtain ⟨i, n, hn, rfl⟩ := hl x m hm hm0
    exact ⟨_, (DirectSum.lof (IntegralFormBaseChange D' R) I N i).map_mem_toralWeightSpace hn,
      DirectSum.toModule_lof R i n⟩

/-- **Extension of the action along a morphism of Cartan data.** Let `M` be a `U_R(D)`-module with a
weight grading `G`, all of whose weights lie in the image of `φ^*`. Then the action of `U_R(D)` on
`M` is the restriction along `φ` of an action `ρ` of `U_R(D')`, and `M` has a grading `G'` by `X'`
such that the elements of degree `μ` have weight `μ` for `ρ`: the left ideal of `μ` annihilates
them. -/
theorem IsWeightGrading.exists_algHom_specializedFormMap [DecidableEq X] [DecidableEq X']
    {G : InternalGrading R M X} (hG : IsWeightGrading D G) (φ : CartanDatum.Hom D D')
    (h : ∀ x, G.piece x ≠ ⊥ → x ∈ Set.range φ.weightMap) :
    ∃ (ρ : IntegralFormBaseChange D' R →ₐ[R] Module.End R M) (G' : InternalGrading R M X'),
      (∀ u m, ρ (specializedFormMap R φ u) m = u • m) ∧
        ∀ μ, ∀ m ∈ G'.piece μ, ∀ u ∈ integralFormWeightIdeal D' R μ, ρ u m = 0 := by
  classical
  obtain ⟨s, hs⟩ := φ.exists_weightMap_section
  -- The index `(μ, m)` stands for a copy of `U_R(D') 1_μ` whose generator maps to `m`.
  let I := {i : X' × M // s (φ.weightMap i.1) = i.1 ∧ i.2 ∈ G.piece (φ.weightMap i.1)}
  let f (i : I) : WeightQuotient D' R i.val.1 →ₗ[R] M :=
    ((weightQuotientHomEquiv M (φ.weightMap i.val.1)).symm
      ⟨i.val.2, hG.piece_le _ i.property.2⟩).restrictScalars R ∘ₗ
        (weightQuotientMapEquiv R φ i.val.1).symm.toLinearMap
  have hf (i : I) (u : IntegralFormBaseChange D R) (x : WeightQuotient D' R i.val.1) :
      f i (specializedFormMap R φ u • x) = u • f i x := by
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      weightQuotientMapEquiv_symm_smul, LinearMap.coe_restrictScalars, map_smul]
  have hf1 (i : I) : f i (weightGenerator D' R i.val.1) = i.val.2 := by
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      weightQuotientMapEquiv_symm_weightGenerator, LinearMap.coe_restrictScalars,
      weightQuotientHomEquiv_symm_apply_weightGenerator]
  refine exists_algHom_of_lift_directSum (N := fun i : I => WeightQuotient D' R i.val.1) (φ := φ)
    (f := f) (GN := fun i => weightQuotientGrading D' R i.val.1) (s := s)
    (fun i => isWeightGrading_weightQuotientGrading i.val.1) G (fun i μ hμ => ?_) hf
    fun x m hm hm0 => ?_
  · -- The weights of `U_R(D') 1_(s λ)` differ from `s λ` by combinations of simple roots.
    obtain ⟨c, rfl⟩ := exists_add_linearCombination_eq_of_weightQuotientGrading_piece_ne_bot hμ
    have hc : φ.weightMap (Finsupp.linearCombination ℤ D'.root c) =
        Finsupp.linearCombination ℤ D.root c := by
      simp [Finsupp.linearCombination_apply, Finsupp.sum]
    rw [map_add, hc, (hs _ ⟨_, rfl⟩).2, i.property.1]
  · -- An element of degree `x` is the image of a generator of weight `s x`.
    have hsx := (hs x (h x ((Submodule.ne_bot_iff _).mpr ⟨m, hm, hm0⟩))).1
    exact ⟨⟨(s x, m), by rw [hsx], by rwa [hsx]⟩, _,
      weightGenerator_mem_toralWeightSpace D' R (s x), hf1 _⟩

end QuantizedEnvelopingAlgebra

end TauCeti
