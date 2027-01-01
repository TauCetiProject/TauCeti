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
(`TauCeti.CartanDatum.Hom.exists_weightMap_section`), and a vector of weight `λ` for `D` gets the
weight `s λ` for `D'`.

For the proof, let `P` be the direct sum of the modules `U_R(D') 1_(s λ)`, over the vectors `m` of
`M` of weight `λ`, for all `λ` in the image of `φ^*`. The isomorphisms
`U_R(D) 1_(φ^* μ) ≃ U_R(D') 1_μ` give a surjection `π : P → M` that sends the generator with index
`m` to `m`, and `π (φ(u) p) = u π(p)` for `u ∈ U_R(D)`. An element of `U_R(D')` acts on a vector of
weight `μ` as some element of `U_R(D)`. The kernel of `π` is spanned by weight vectors for `D'`, so
it is stable under `U_R(D')`, and `M` is a quotient of the `U_R(D')`-module `P`.

## Main results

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

namespace QuantizedEnvelopingAlgebra

variable [DecidableEq ι] {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]

variable {M : Type*} [AddCommGroup M] [Module R M] [Module (IntegralFormBaseChange D R) M]
  [IsScalarTower R (IntegralFormBaseChange D R) M]

section Kernel

variable {P : Type*} [AddCommGroup P] [Module R P] [Module (IntegralFormBaseChange D' R) P]
  [IsScalarTower R (IntegralFormBaseChange D' R) P] {φ : CartanDatum.Hom D D'} {π : P →ₗ[R] M}

/-- Let `π : P → M` be an `R`-linear map that carries the action of `φ(u)` to the action of `u`,
where `P` has a weight grading for `D'` with `s (φ^* μ) = μ` whenever `P_μ ≠ 0`, and `M` has a
grading `G` by `X` as an `R`-module. If every element of `M` of degree `x` is the image of a vector
of weight `s x`, then the action of `U_R(D)` on `M` is the restriction along `φ` of an action `ρ` of
`U_R(D')`, and `M` has a grading by `X'` whose elements of degree `μ` have weight `μ` for `ρ`. -/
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
      smul_mem' := fun u' _ hp => map_smul_eq_zero_of_injOn_weightMap hGP
        (Set.LeftInvOn.injOn (f₁' := s) fun μ hμ => hs μ hμ) hπ u' hp }
  -- By definition, `K` has the elements of `ker π`.
  have hK : K.restrictScalars R = LinearMap.ker π := rfl
  let e : (P ⧸ K) ≃ₗ[R] M := (Submodule.Quotient.restrictScalarsEquiv R K).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ hK ≪≫ₗ π.quotKerEquivOfSurjective hsurj
  have he (p : P) : e (Submodule.Quotient.mk p) = π p := by
    simp only [e, LinearEquiv.trans_apply, Submodule.Quotient.restrictScalarsEquiv_symm_mk,
      Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  let ρ : IntegralFormBaseChange D' R →ₐ[R] Module.End R M :=
    (e.conjAlgEquiv R).toAlgHom.comp (Algebra.lsmul R R (P ⧸ K))
  have hρ (u' : IntegralFormBaseChange D' R) (p : P) : ρ u' (π p) = π (u' • p) := by
    have hp : e.symm (π p) = Submodule.Quotient.mk p := by rw [← he, e.symm_apply_apply]
    simp only [ρ, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, LinearEquiv.conjAlgEquiv_apply,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Algebra.lsmul_apply]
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

/-- The version of `exists_algHom_of_lift` for a family of `R`-linear maps `f i : N i → M` in place
of `π`. Each `f i` and each `N i` satisfy the conditions there on `π` and `P`, and every nonzero
element of `M` of degree `x` is the image under some `f i` of a vector of weight `s x`. -/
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
    induction p using DirectSum.induction_on with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | of i n =>
      rw [← DirectSum.of_smul, ← DirectSum.lof_eq_of R, ← DirectSum.lof_eq_of R,
        DirectSum.toModule_lof, DirectSum.toModule_lof, hf]
    | add p p' hp hp' => rw [smul_add, map_add, hp, hp', map_add, smul_add]
  refine exists_algHom_of_lift (IsWeightGrading.directSum hGN) G (s := s) (fun μ hμ => ?_) hπ
    fun x m hm => ?_
  · obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hμ
    rw [InternalGrading.directSum_piece, InternalGrading.mem_directSumPiece_iff] at hx
    obtain ⟨i, hi⟩ := DFinsupp.ne_iff.mp hx0
    exact hs i μ ((Submodule.ne_bot_iff _).mpr ⟨x i, hx i, hi⟩)
  · by_cases hm0 : m = 0
    · exact ⟨0, zero_mem _, by rw [map_zero, hm0]⟩
    obtain ⟨i, n, hn, rfl⟩ := hl x m hm hm0
    refine ⟨DirectSum.lof R I N i n, ?_, DirectSum.toModule_lof R i n⟩
    rw [DirectSum.lof_eq_of, ← DirectSum.lof_eq_of (IntegralFormBaseChange D' R)]
    exact (DirectSum.lof (IntegralFormBaseChange D' R) I N i).map_mem_toralWeightSpace hn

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
    rw [map_add, φ.weightMap_linearCombination_root, (hs _ ⟨_, rfl⟩).2, i.property.1]
  · -- An element of degree `x` is the image of a generator of weight `s x`.
    have hsx := (hs x (h x ((Submodule.ne_bot_iff _).mpr ⟨m, hm, hm0⟩))).1
    exact ⟨⟨(s x, m), by rw [hsx], by rwa [hsx]⟩, _,
      weightGenerator_mem_toralWeightSpace D' R (s x), hf1 _⟩

end QuantizedEnvelopingAlgebra

end TauCeti
