/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.HighestWeight.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable
public import TauCeti.RepresentationTheory.Crystal.Basis.Isotypic
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Algebra.DirectSum.Submodule
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.CompleteReducibility
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Isotypic

/-!
# Decomposition of a crystal basis of a module in `O_int`

Let `q` be generic and let `M` be a semisimple module in `O_int` over
`U = QuantizedEnvelopingAlgebra D q`, with operators `Fₖ`, `Eₖ` that come from operators on the
modules `V(λ)`, `λ` dominant: every `U`-linear map `V(λ) → M` intertwines them. Kashiwara's and
Lusztig's operators are examples. Suppose that `V(λ)` has a raising basis `β_λ`
(`TauCeti.IsRaisingBasis`) of weight vectors with the highest vector `u_λ` as distinguished member,
and let `L_λ` be its span over a local ring `O` with fraction field `K`.

We show that every crystal basis `(L, B)` of `M` over `O` is a direct sum of copies of the pairs
`(L_λ, β_λ)`: there is a `U`-linear isomorphism `Φ : ⨁ V(λ_m) ≃ M` that maps `⨁ L_(λ_m)` onto `L`
and the members of the `β_(λ_m)` to the members of `B`, modulo `𝔪 L`. As in
`TauCeti.IsCrystalBasis.exists_basis_of_isotypic`, we assume that `O` is a principal ideal ring and
that its quotient map to the residue field has a section, or that the spaces of highest-weight
vectors of `M` are finite-dimensional.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.InOint.exists_directSum_linearEquiv_of_isCrystalBasis`: the
  decomposition of a crystal basis.

## References

* M. Kashiwara, *On crystal bases*, in: Representations of groups (Banff, 1994), CMS Conf. Proc. 16,
  1995, §4.
-/

public section

open _root_.Module IsLocalRing _root_.DirectSum TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}
  {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

local notation "U" => QuantizedEnvelopingAlgebra D q
local notation "V" => IrreducibleIntegrable D q
local notation "Λ" => {lam : X // CartanDatum.IsDominant D lam}

variable [IsSemisimpleModule (QuantizedEnvelopingAlgebra D q) M] (hM : InOint D q M)
  (hq : IsGenericQuantumParameter q)
  {J : {lam : X // D.IsDominant lam} → Type*}
  {β : ∀ lam, Basis (J lam) K (IrreducibleIntegrable D q lam.val)} {wt : ∀ lam, J lam → X}
  {u : ∀ lam, J lam}

section Coordinates

variable [DecidableEq X]

include hM hq in
/-- The isotypic decomposition of `M` as a `K`-linear map to `⨁ V(λ) ⊗ Hom_U(V(λ), M)`: it sends
`a x`, for `a : V(λ) → M`, to `x ⊗ a`. -/
private theorem exists_linearEquiv_isotypic :
    ∃ ψ : M ≃ₗ[K] ⨁ lam : Λ, V lam.val ⊗[K] (V lam.val →ₗ[U] M),
      ∀ (lam : Λ) (a : V lam.val →ₗ[U] M) x, ψ (a x) =
        lof K Λ (fun lam => V lam.val ⊗[K] (V lam.val →ₗ[U] M)) lam (x ⊗ₜ a) :=
  ⟨((hM.isotypicEquiv hq).restrictScalars K).symm, fun _ a x =>
    hM.isotypicEquiv_symm_apply_apply hq a x⟩

variable (ψ : M ≃ₗ[K] ⨁ lam : {lam : X // D.IsDominant lam},
    IrreducibleIntegrable D q lam.val ⊗[K]
      (IrreducibleIntegrable D q lam.val →ₗ[QuantizedEnvelopingAlgebra D q] M))
  (hψ : ∀ (lam : {lam : X // D.IsDominant lam})
    (a : IrreducibleIntegrable D q lam.val →ₗ[QuantizedEnvelopingAlgebra D q] M) x, ψ (a x) =
      lof K {lam : X // D.IsDominant lam} (fun lam => IrreducibleIntegrable D q lam.val ⊗[K]
        (IrreducibleIntegrable D q lam.val →ₗ[QuantizedEnvelopingAlgebra D q] M)) lam (x ⊗ₜ a))
include hψ

omit [IsSemisimpleModule (QuantizedEnvelopingAlgebra D q) M] in
include hq in
/-- The isotypic decomposition sends the vectors of weight `μ` to the elements of weight `μ` of
`⨁ V(λ) ⊗ Hom_U(V(λ), M)`, for bases of weight vectors of the `V(λ)`. -/
private theorem apply_mem_isotypicWeightSpace
    (hwt : ∀ lam j, β lam j ∈ weightSpace D q (V lam.val) (wt lam j)) {μ : X} {m : M}
    (hm : m ∈ weightSpace D q M μ) :
    ψ m ∈ isotypicWeightSpace (fun lam : Λ => V lam.val →ₗ[U] M) β wt μ := by
  let G (ν : X) := (isotypicWeightSpace (fun lam : Λ => V lam.val →ₗ[U] M) β wt ν).comap
    ψ.toLinearMap
  have hG (N : Submodule K M) (m : M)
      (h : ∀ lam j, isotypicCoord β lam j (ψ m) (β lam j) ∈ N) : m ∈ N := by
    have := mem_of_forall_lof_tmul_isotypicCoord_mem β (x := ψ m)
      (A := (N.comap ψ.symm.toLinearMap).toAddSubmonoid) fun lam j => by
        rw [Submodule.mem_toAddSubmonoid, Submodule.mem_comap, LinearEquiv.coe_toLinearMap, ← hψ,
          ψ.symm_apply_apply]
        exact h lam j
    simpa using this
  have hk (ν : X) (y : Y) (m : M) (hm : m ∈ G ν) : k D q y • m = q ^ D.pairing ν y • m := by
    refine mem_weightSpace.mp (hG _ m fun lam j => ?_) y
    by_cases hj : wt lam j = ν
    · exact map_mem_weightSpace _ (hj ▸ hwt lam j)
    · have h0 : isotypicCoord β lam j (ψ m) = 0 := mem_isotypicWeightSpace_iff.mp hm lam j hj
      rw [h0, LinearMap.zero_apply]
      exact zero_mem _
  have htop : ⨆ ν, G ν = ⊤ := Submodule.eq_top_iff'.mpr fun m => hG _ m fun lam j => by
    refine Submodule.mem_iSup_of_mem (wt lam j) ?_
    rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, hψ, ← isotypicIncl_apply]
    exact isotypicIncl_mem_isotypicWeightSpace β wt lam j _
  rw [← eq_weightSpace_of_iSup_eq_top hq htop hk] at hm
  exact hm

omit [IsSemisimpleModule (QuantizedEnvelopingAlgebra D q) M] in
/-- The isotypic decomposition intertwines operators on `M` with operators on the `V(λ)` if every
`U`-linear map `V(λ) → M` does. -/
private theorem apply_end_eq_isotypicMap {g : ∀ lam : Λ, End K (V lam.val)} {g' : End K M}
    (hg : ∀ (lam : Λ) (a : V lam.val →ₗ[U] M) (x : V lam.val), a (g lam x) = g' (a x)) (m : M) :
    ψ (g' m) = isotypicMap (fun lam : Λ => V lam.val →ₗ[U] M) g (ψ m) := by
  suffices h : g' ∘ₗ ψ.symm.toLinearMap =
      ψ.symm.toLinearMap ∘ₗ isotypicMap (fun lam : Λ => V lam.val →ₗ[U] M) g by
    simpa [ψ.eq_symm_apply] using LinearMap.congr_fun h (ψ m)
  refine DirectSum.linearMap_ext K fun lam => TensorProduct.ext' fun v a => ?_
  simp only [LinearMap.comp_apply, isotypicMap_lof_tmul]
  rw [← hψ, ← hψ]
  simp [hg]

end Coordinates

section Bases

variable {α : {lam : X // D.IsDominant lam} → Type*}
  (t : ∀ lam : {lam : X // D.IsDominant lam},
    Basis (α lam) K (IrreducibleIntegrable D q lam.val →ₗ[QuantizedEnvelopingAlgebra D q] M))
include hM hq

/-- Bases of the spaces `Hom_U(V(λ), M)` give linearly independent highest-weight vectors. -/
private theorem linearIndependent_apply_highestVector :
    LinearIndependent K fun p : Σ lam, α lam => t p.1 p.2 (highestVector D q p.1.val) := by
  classical
  obtain ⟨ψ, hψ⟩ := exists_linearEquiv_isotypic hM hq
  -- Coordinates for bases of the `V(λ)` that contain `u_λ`.
  have hne (lam : Λ) : highestVector D q lam.val ≠ 0 :=
    highestVector_ne_zero hq.ne_zero lam.property
  have hs (lam : Λ) : LinearIndepOn K id {highestVector D q lam.val} := .singleton (hne lam)
  let b (lam : Λ) := Basis.extend (hs lam)
  let j (lam : Λ) : (hs lam).extend (Set.subset_univ _) :=
    ⟨highestVector D q lam.val, (hs lam).subset_extend _ rfl⟩
  have hb (lam : Λ) : b lam (j lam) = highestVector D q lam.val := Basis.extend_apply_self _ _
  let φ (p : Σ lam, α lam) : M →ₗ[K] K := (t p.1).coord p.2 ∘ₗ isotypicCoord b p.1 (j p.1) ∘ₗ
    ψ.toLinearMap
  have hφ (p r : Σ lam, α lam) : φ p (t r.1 r.2 (highestVector D q r.1.val)) =
      (t p.1).repr (isotypicCoord (H := fun lam : Λ => V lam.val →ₗ[U] M) b p.1 (j p.1)
        (isotypicIncl b r.1 (j r.1) (t r.1 r.2))) p.2 := by
    rw [isotypicIncl_apply, hb, ← hψ]
    rfl
  refine .of_pairwise_dual_eq_zero_one _ φ (fun p r hpr => ?_) fun p => ?_
  · obtain ⟨lam, a⟩ := p
    obtain ⟨mu, c⟩ := r
    rw [hφ]
    by_cases h : mu = lam
    · subst h
      rw [isotypicCoord_isotypicIncl_self, Basis.repr_self, Finsupp.single_eq_of_ne]
      rintro rfl
      exact hpr rfl
    · rw [isotypicCoord_isotypicIncl_of_index_ne b h, map_zero, _root_.zero_apply]
  · rw [hφ, isotypicCoord_isotypicIncl_self, Basis.repr_self, Finsupp.single_eq_same]

omit [IsSemisimpleModule (QuantizedEnvelopingAlgebra D q) M] in
/-- Bases of the spaces `Hom_U(V(λ), M)` give highest-weight vectors that span all of them. -/
private theorem mem_span_apply_highestVector {μ : X} {m : M} (hm : m ∈ weightSpace D q M μ)
    (he : ∀ i, e D q i • m = 0) :
    m ∈ Submodule.span K
      (Set.range fun p : Σ lam, α lam => t p.1 p.2 (highestVector D q p.1.val)) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · exact zero_mem _
  have hgen (i : ι) := hq.pow (D.symmetrizer_pos i)
  have hμ := hM.isIntegrable.isDominant hgen hm he hm0
  obtain ⟨g, rfl, -⟩ := hM.isIntegrable.existsUnique_irreducibleIntegrable_hom hgen hm he
  have hle : Submodule.span K (Set.range (t ⟨μ, hμ⟩)) ≤ (Submodule.span K (Set.range
      fun p : Σ lam, α lam => t p.1 p.2 (highestVector D q p.1.val))).comap
        (LinearMap.applyₗ' K (highestVector D q μ)) :=
    Submodule.span_le.mpr <| by
      rintro _ ⟨a, rfl⟩
      exact Submodule.subset_span ⟨⟨⟨μ, hμ⟩, a⟩, rfl⟩
  exact hle ((t ⟨μ, hμ⟩).mem_span g)

/-- Bases `t` of the spaces `Hom_U(V(λ), M)` give an isomorphism of `M` with a direct sum of modules
`V(λ)`, whose components are the members of the `t_λ`. The summands are indexed by the images of the
highest vectors. -/
private theorem exists_directSum_linearEquiv_of_basis [DecidableEq M] :
    ∃ (s : Set M) (σ : (Σ lam, α lam) ≃ s) (Φ : (⨁ m, V (σ.symm m).1.val) ≃ₗ[U] M),
      (∀ m, Φ (lof U s (fun m => V (σ.symm m).1.val) m (highestVector D q _)) = m) ∧
        ∀ m x, Φ (lof U s (fun m => V (σ.symm m).1.val) m x) =
          t (σ.symm m).1 (σ.symm m).2 x := by
  have hli := linearIndependent_apply_highestVector hM hq t
  let s := Set.range fun p : Σ lam, α lam => t p.1 p.2 (highestVector D q p.1.val)
  let σ : (Σ lam, α lam) ≃ s := Equiv.ofInjective _ hli.injective
  have hσ (m : s) : t (σ.symm m).1 (σ.symm m).2 (highestVector D q (σ.symm m).1.val) = m :=
    congrArg Subtype.val (σ.apply_symm_apply m)
  obtain ⟨Φ, hΦ⟩ := hM.exists_directSum_linearEquiv hq (v := fun m : s => (m : M))
    (wt := fun m => (σ.symm m).1.val)
    (fun m => hσ m ▸ map_mem_weightSpace _ highestVector_mem_weightSpace)
    (fun m i => by rw [← hσ m, ← map_smul, e_smul_highestVector, map_zero])
    hli.linearIndepOn_id fun μ m hm he => by
      rw [Subtype.range_coe]
      exact mem_span_apply_highestVector hM hq t hm he
  refine ⟨_, σ, Φ, hΦ, fun m x => ?_⟩
  exact LinearMap.congr_fun (IrreducibleIntegrable.hom_ext
    (g := Φ.toLinearMap ∘ₗ lof U _ (fun m => V (σ.symm m).1.val) m) ((hΦ m).trans (hσ m).symm)) x

variable {O : Type*} [CommRing O] [IsLocalRing O] [Algebra O K] [Module O M] [IsScalarTower O K M]
  {L : Submodule O M} {B : Set M}

/-- The decomposition of a pair `(L, B)` that is given by bases of the spaces `Hom_U(V(λ), M)`. -/
private theorem exists_directSum_linearEquiv_of_span_eq [DecidableEq M]
    (hL : Submodule.span O {x | ∃ lam j a, t lam a (β lam j) = x} = L)
    (hB : ∀ lam j a, ∃ b ∈ B, t lam a (β lam j) - b ∈ maximalIdeal O • L)
    (hB' : ∀ b ∈ B, ∃ lam j a, t lam a (β lam j) - b ∈ maximalIdeal O • L) :
    ∃ (s : Set M) (lam : s → Λ) (Φ : (⨁ m, V (lam m).val) ≃ₗ[U] M),
      (∀ m, Φ (lof U s (fun m => V (lam m).val) m (highestVector D q (lam m).val)) = m) ∧
      (∀ x, Φ x ∈ L ↔ x ∈ DirectSum.piSubmodule fun m => Submodule.span O (Set.range (β (lam m)))) ∧
      (∀ m j, ∃ b ∈ B, Φ (lof U s (fun m => V (lam m).val) m (β (lam m) j)) - b ∈
        maximalIdeal O • L) ∧
      ∀ b ∈ B, ∃ m j, Φ (lof U s (fun m => V (lam m).val) m (β (lam m) j)) - b ∈
        maximalIdeal O • L := by
  obtain ⟨s, σ, Φ, hΦ, hΦt⟩ := exists_directSum_linearEquiv_of_basis hM hq t
  have hj {lam : Λ} (j : J lam) (a : α lam) {p : Σ lam, α lam} (hp : p = ⟨lam, a⟩) :
      ∃ j', t p.1 p.2 (β p.1 j') = t lam a (β lam j) := by
    subst hp
    exact ⟨j, rfl⟩
  let Ψ := (Φ.restrictScalars K).restrictScalars O
  have hΨ : (DirectSum.piSubmodule fun m => Submodule.span O (Set.range (β (σ.symm m).1))).map
      Ψ.toLinearMap = L := by
    rw [← hL, DirectSum.piSubmodule_eq_iSup_map_lof, Submodule.map_iSup]
    refine le_antisymm (iSup_le fun m => ?_) (Submodule.span_le.mpr ?_)
    · rw [Submodule.map_span, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, rfl⟩
      refine Submodule.subset_span ⟨_, j, (σ.symm m).2, ?_⟩
      rw [DirectSum.lof_eq_lof O U]
      exact (hΦt m _).symm
    · rintro _ ⟨lam, j, a, rfl⟩
      obtain ⟨m, hm⟩ := σ.symm.surjective ⟨lam, a⟩
      obtain ⟨j', hj'⟩ := hj j a hm
      refine Submodule.mem_iSup_of_mem m ⟨_, ⟨_, Submodule.subset_span ⟨j', rfl⟩, rfl⟩, ?_⟩
      rw [DirectSum.lof_eq_lof O U]
      exact (hΦt m _).trans hj'
  refine ⟨s, fun m => (σ.symm m).1, Φ, hΦ, fun x => ?_, fun m j => ?_, fun b hb => ?_⟩
  · rw [← hΨ]
    exact Ψ.injective.mem_set_image
  · rw [hΦt]
    exact hB _ j _
  · obtain ⟨lam, j, a, h⟩ := hB' b hb
    obtain ⟨m, hm⟩ := σ.symm.surjective ⟨lam, a⟩
    obtain ⟨j', hj'⟩ := hj j a hm
    exact ⟨m, j', by rwa [hΦt, hj']⟩

end Bases

section Transport

variable {O : Type*} [CommRing O] [IsLocalRing O] [Algebra O K] [Module O M] [IsScalarTower O K M]
  {L : Submodule O M} {B : Set M}

omit [IsSemisimpleModule (QuantizedEnvelopingAlgebra D q) M] [IsLocalRing O] in
/-- The isotypic decomposition maps the span of the vectors `t a (b)`, for members `b` of `β_λ`, to
the span of the elements `b ⊗ t a`. -/
private theorem map_span_eq_span_isotypicIncl [DecidableEq X]
    (ψ : M ≃ₗ[K] ⨁ lam : Λ, V lam.val ⊗[K] (V lam.val →ₗ[U] M))
    (hψ : ∀ (lam : Λ) (a : V lam.val →ₗ[U] M) (x : V lam.val), ψ (a x) =
      lof K Λ (fun lam => V lam.val ⊗[K] (V lam.val →ₗ[U] M)) lam (x ⊗ₜ a))
    {α : Λ → Type*} (t : ∀ lam : Λ, α lam → (V lam.val →ₗ[U] M)) :
    (Submodule.span O {x | ∃ lam j a, t lam a (β lam j) = x}).map
        (ψ.restrictScalars O).toLinearMap =
      Submodule.span O {x | ∃ (lam : Λ) (j : J lam) (a : α lam),
        isotypicIncl (H := fun lam : Λ => V lam.val →ₗ[U] M) β lam j (t lam a) = x} := by
  have h (lam : Λ) (j : J lam) (a : α lam) : ψ (t lam a (β lam j)) =
      isotypicIncl (H := fun lam : Λ => V lam.val →ₗ[U] M) β lam j (t lam a) := by
    rw [hψ, isotypicIncl_apply]
  rw [Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨lam, j, a, rfl⟩, rfl⟩
    exact ⟨lam, j, a, (h lam j a).symm⟩
  · rintro ⟨lam, j, a, rfl⟩
    exact ⟨_, ⟨lam, j, a, rfl⟩, h lam j a⟩

include hM hq in
/-- A crystal basis of `M` comes from bases of the spaces `Hom_U(V(λ), M)`. -/
private theorem exists_basis_hom_of_isCrystalBasis
    {κ : Type*} {F E : κ → End K M}
    (h : IsCrystalBasis F E (weightSpace D q M) L B)
    {F₀ E₀ : ∀ lam : Λ, κ → End K (V lam.val)}
    (hF : ∀ (lam : Λ) k (g : V lam.val →ₗ[U] M) (x : V lam.val), g (F₀ lam k x) = F k (g x))
    (hE : ∀ (lam : Λ) k (g : V lam.val →ₗ[U] M) (x : V lam.val), g (E₀ lam k x) = E k (g x))
    {shift : κ → X → X}
    (hβ : ∀ lam, IsRaisingBasis O (F₀ lam) (E₀ lam) shift (β lam) (wt lam) (u lam))
    (hwt : ∀ lam j, β lam j ∈ weightSpace D q (V lam.val) (wt lam j))
    (hinj : Function.Injective fun lam => wt lam (u lam))
    (hO : (IsPrincipalIdealRing O ∧
        ∃ σ : O ⧸ maximalIdeal O →+* O, ∀ a, Ideal.Quotient.mk (maximalIdeal O) (σ a) = a) ∨
      ∀ μ, FiniteDimensional K (highestWeightSpace D q M μ)) :
    ∃ (α : Λ → Set (⨁ lam : Λ, V lam.val ⊗[K] (V lam.val →ₗ[U] M)))
      (t : ∀ lam : Λ, Basis (α lam) K (V lam.val →ₗ[U] M)),
      Submodule.span O {x | ∃ lam j a, t lam a (β lam j) = x} = L ∧
      (∀ lam j a, ∃ b ∈ B, t lam a (β lam j) - b ∈ maximalIdeal O • L) ∧
      ∀ b ∈ B, ∃ lam j a, t lam a (β lam j) - b ∈ maximalIdeal O • L := by
  classical
  let _ (lam : Λ) : Module O (V lam.val →ₗ[U] M) := .compHom _ (algebraMap O K)
  have (lam : Λ) : IsScalarTower O K (V lam.val →ₗ[U] M) := .of_algebraMap_smul fun _ _ => rfl
  obtain ⟨ψ, hψ⟩ := exists_linearEquiv_isotypic hM hq
  -- Instance search does not find the group structure on the direct sum without this one.
  let _ (lam : Λ) : AddCommGroup (V lam.val ⊗[K] (V lam.val →ₗ[U] M)) := inferInstance
  have hψwt (μ : X) (x : M) (hx : x ∈ weightSpace D q M μ) :
      ψ x ∈ isotypicWeightSpace (fun lam : Λ => V lam.val →ₗ[U] M) β wt μ :=
    apply_mem_isotypicWeightSpace hq ψ hψ hwt hx
  have h' := h.map (W := ⨁ lam : Λ, V lam.val ⊗[K] (V lam.val →ₗ[U] M)) ψ
    (fun k => apply_end_eq_isotypicMap ψ hψ (g := fun lam => F₀ lam k) fun lam => hF lam k)
    (fun k => apply_end_eq_isotypicMap ψ hψ (g := fun lam => E₀ lam k) fun lam => hE lam k)
    hψwt
  have hsmul (x : M) : ψ x ∈ maximalIdeal O • L.map (ψ.restrictScalars O).toLinearMap ↔
      x ∈ maximalIdeal O • L := by
    rw [← Submodule.map_smul'']
    exact ψ.injective.mem_set_image
  obtain ⟨t, htL, -, htB, htB'⟩ := h'.exists_basis_of_isotypic hβ hinj <|
    hO.imp_right fun hO (lam : Λ) =>
      have : FiniteDimensional K (highestWeightSpace D q M lam.val) := hO lam.val
      (hM.isIntegrable.homEquivHighestWeightSpace
        (fun i => hq.pow (D.symmetrizer_pos i)) lam.val).symm.finiteDimensional
  refine ⟨_, t, ?_, fun lam j a => ?_, fun b hb => ?_⟩
  · refine Submodule.map_injective_of_injective (f := (ψ.restrictScalars O).toLinearMap)
      ψ.injective ?_
    exact (map_span_eq_span_isotypicIncl ψ hψ fun lam => t lam).trans
      (span_isotypicIncl_eq hβ hinj h'.F_mem h'.E_mem h'.le_iSup htL)
  · obtain ⟨_, ⟨b, hb, rfl⟩, hbt⟩ := htB lam j a
    refine ⟨b, hb, (hsmul _).mp ?_⟩
    rwa [map_sub, hψ]
  · obtain ⟨lam, j, a, hbt⟩ := htB' _ (Set.mem_image_of_mem ψ hb)
    refine ⟨lam, j, a, (hsmul _).mp ?_⟩
    rwa [map_sub, hψ]

end Transport

include hM hq in
/-- **Crystal bases are direct sums of crystal bases of modules `V(λ)`.** Let `q` be generic and
let `M` be a semisimple module in `O_int`. Let `O` be a local ring with maximal ideal `𝔪`, and let
`(L, B)` be a crystal basis of `M` over `O` for operators `Fₖ`, `Eₖ`. Suppose that

* the modules `V(λ)`, `λ` dominant, have operators that every `U`-linear map `V(λ) → M` intertwines
  with the `Fₖ` and `Eₖ`;
* `V(λ)` has a raising basis `β_λ` of weight vectors for these operators, with the highest vector
  `u_λ` as distinguished member;
* `O` is a principal ideal ring and the quotient map from `O` to its residue field has a ring
  homomorphism as a section, or the spaces of highest-weight vectors of `M` are finite-dimensional.

Then there are a set `s` of highest-weight vectors of `M` and an isomorphism `Φ : ⨁ V(λ_m) ≃ M`,
where `m` runs over `s`, that maps the highest vector of the summand `m` to `m`, such that `L` is
the image of the direct sum of the `O`-spans of the `β_(λ_m)`, and such that modulo `𝔪 L` the images
of the members of the `β_(λ_m)` are the members of `B`. -/
theorem InOint.exists_directSum_linearEquiv_of_isCrystalBasis [DecidableEq M]
    {O : Type*} [CommRing O] [IsLocalRing O] [Algebra O K] [Module O M] [IsScalarTower O K M]
    {L : Submodule O M} {B : Set M} {κ : Type*} {F E : κ → End K M}
    (h : IsCrystalBasis F E (weightSpace D q M) L B)
    {F₀ E₀ : ∀ lam : Λ, κ → End K (V lam.val)}
    (hF : ∀ (lam : Λ) k (g : V lam.val →ₗ[U] M) (x : V lam.val), g (F₀ lam k x) = F k (g x))
    (hE : ∀ (lam : Λ) k (g : V lam.val →ₗ[U] M) (x : V lam.val), g (E₀ lam k x) = E k (g x))
    {shift : κ → X → X}
    (hβ : ∀ lam, IsRaisingBasis O (F₀ lam) (E₀ lam) shift (β lam) (wt lam) (u lam))
    (hwt : ∀ lam j, β lam j ∈ weightSpace D q (V lam.val) (wt lam j))
    (hu : ∀ lam, β lam (u lam) = highestVector D q lam.val)
    (hO : (IsPrincipalIdealRing O ∧
        ∃ σ : O ⧸ maximalIdeal O →+* O, ∀ a, Ideal.Quotient.mk (maximalIdeal O) (σ a) = a) ∨
      ∀ μ, FiniteDimensional K (highestWeightSpace D q M μ)) :
    ∃ (s : Set M) (lam : s → Λ) (Φ : (⨁ m, V (lam m).val) ≃ₗ[U] M),
      (∀ m, Φ (lof U s (fun m => V (lam m).val) m (highestVector D q (lam m).val)) = m) ∧
      (∀ x, Φ x ∈ L ↔ x ∈ DirectSum.piSubmodule fun m => Submodule.span O (Set.range (β (lam m)))) ∧
      (∀ m j, ∃ b ∈ B, Φ (lof U s (fun m => V (lam m).val) m (β (lam m) j)) - b ∈
        maximalIdeal O • L) ∧
      ∀ b ∈ B, ∃ m j, Φ (lof U s (fun m => V (lam m).val) m (β (lam m) j)) - b ∈
        maximalIdeal O • L := by
  classical
  have hinj : Function.Injective fun lam => wt lam (u lam) := fun lam mu hlm => Subtype.ext <| by
    have hw (nu : Λ) : wt nu (u nu) = nu.val := weight_eq_of_repr_ne_zero hq (hwt nu)
      highestVector_mem_weightSpace (j := u nu) (by simp [← hu])
    rw [← hw lam, ← hw mu]
    exact hlm
  obtain ⟨_, t, hL, hB, hB'⟩ :=
    exists_basis_hom_of_isCrystalBasis hM hq h hF hE hβ hwt hinj hO
  exact exists_directSum_linearEquiv_of_span_eq hM hq t hL hB hB'

end TauCeti.QuantizedEnvelopingAlgebra
