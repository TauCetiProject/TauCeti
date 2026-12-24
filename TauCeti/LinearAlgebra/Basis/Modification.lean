/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Submodule
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.RingTheory.Nakayama
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.FiniteType
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.Sum

/-!
# Bases for elementary modifications

Consider a reduction map from a finite module to a module over a quotient ring.
If the kernel consists of multiples of a regular element `z` in the Jacobson radical,
a basis downstairs lifts to a basis upstairs under the expected rank hypothesis.
The inverse image of a coordinate submodule then has a basis obtained by multiplying
precisely the complementary vectors by `z`. This produces the two frames for an
elementary modification over a base which may have zero divisors.
-/

public section

open Submodule
open scoped Pointwise

namespace Module.Basis

variable {ι R M : Type*}

section Scaling

variable [CommSemiring R] [AddCommMonoid M] [Module R M] (b : Basis ι R M)
  (s : Set ι) [DecidablePred (· ∈ s)] (z : R)

/-- Keeping the vectors indexed by `s` and scaling the others by `z` generates the sum
of their coordinate submodule and the multiples of `z`. -/
theorem span_range_ite_smul :
    span R (Set.range fun i ↦ (if i ∈ s then 1 else z) • b i) =
      span R (b '' s) ⊔ z • (⊤ : Submodule R M) := by
  apply le_antisymm
  · refine span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    dsimp only
    split
    · rename_i hi
      rw [one_smul]
      exact mem_sup_left (subset_span (Set.mem_image_of_mem b hi))
    · exact mem_sup_right (smul_mem_pointwise_smul _ _ _ (mem_top : b i ∈ (⊤ : Submodule R M)))
  · refine sup_le (span_le.mpr ?_) ?_
    · rintro _ ⟨i, hi, rfl⟩
      exact subset_span ⟨i, by simp [hi]⟩
    rw [← b.span_eq, smul_span]
    refine span_le.mpr ?_
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    by_cases hi : i ∈ s
    · exact Submodule.smul_mem _ z (subset_span ⟨i, by simp [hi]⟩)
    exact subset_span ⟨i, by simp [hi]⟩

/-- A basis of a coordinate submodule enlarged by all multiples of a regular scalar. -/
noncomputable def modification (hz : IsRightRegular z) :
    Basis ι R (span R (b '' s) ⊔ z • (⊤ : Submodule R M) : Submodule R M) :=
  let w := fun i ↦ if i ∈ s then (1 : R) else z
  have hw : ∀ i, IsRightRegular (w i) := fun i ↦ by
    dsimp [w]
    split
    · exact isRegular_one.right
    · exact hz
  (Basis.span (b.linearIndependent.smul_of_isRightRegular hw)).map
    (LinearEquiv.ofEq _ _ (b.span_range_ite_smul s z))

@[simp]
theorem coe_modification_apply (hz : IsRightRegular z) (i : ι) :
    (b.modification s z hz i : M) = (if i ∈ s then 1 else z) • b i := by
  rw [modification, Basis.map_apply, Basis.span_apply]
  rfl

end Scaling

section Reduction

variable {A N : Type*} [CommRing R] [CommRing A] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module A N] {σ : R →+* A} [RingHomSurjective σ]
  (f : M →ₛₗ[σ] N) (b : Basis ι A N)

/-- Lift a basis along a semilinear map with small kernel. The prescribed lifts form
a basis when the cardinality agrees with the rank of the source. -/
theorem exists_lift_of_ker_le [Fintype ι] [Module.Finite R M]
    {I : Ideal R} (hI : I ≤ Ring.jacobson R) (hk : f.ker ≤ I • (⊤ : Submodule R M))
    (hr : Fintype.card ι = finrank R M) (v : ι → M) (hv : ∀ i, f (v i) = b i) :
    ∃ e : Basis ι R M, ⇑e = v := by
  have h : ⊤ ≤ span R (Set.range v) ⊔ f.ker := by
    rw [← comap_map_eq, map_span, ← Set.range_comp, show f ∘ v = ⇑b from funext hv,
      b.span_eq, comap_top]
  have hs := le_of_le_smul_of_le_jacobson Finite.fg_top hI
    (h.trans (sup_le_sup_left hk _))
  exact ⟨basisOfTopLeSpanOfCardEqFinrank v hs hr, coe_basisOfTopLeSpanOfCardEqFinrank ..⟩

/-- Lift a basis and simultaneously diagonalize the inclusion of the inverse image of
a coordinate submodule. The diagonal entry is one along the specified submodule and
`z` along its complement. -/
theorem exists_basis_comap_span_image [Fintype ι] [Module.Finite R M]
    (hf : Function.Surjective f) {z : R} (hz : IsRightRegular z)
    (hj : z ∈ Ring.jacobson R) (hk : f.ker = z • (⊤ : Submodule R M))
    (hr : Fintype.card ι = finrank R M) (s : Set ι) [DecidablePred (· ∈ s)] :
    ∃ (e : Basis ι R M) (d : Basis ι R ((span A (b '' s)).comap f)),
      (∀ i, f (e i) = b i) ∧ ∀ i, (d i : M) = (if i ∈ s then 1 else z) • e i := by
  choose v hv using fun i ↦ hf (b i)
  obtain ⟨e, he⟩ := b.exists_lift_of_ker_le f (Ideal.span_le.mpr <| Set.singleton_subset_iff.mpr hj)
    (by rw [hk, ideal_span_singleton_smul]) hr v hv
  have he' : ∀ i, f (e i) = b i := by rw [he]; exact hv
  have hp : (span A (b '' s)).comap f = span R (e '' s) ⊔ f.ker := by
    rw [← comap_map_eq, map_span, Set.image_image]
    simp_rw [he']
  rw [hk] at hp
  refine ⟨e, (e.modification s z hz).map (LinearEquiv.ofEq _ _ hp.symm), he', fun i ↦ ?_⟩
  rw [Basis.map_apply]
  exact e.coe_modification_apply s z hz i

variable {κ : Type*} {P : Submodule A N}

/-- A free submodule with free quotient determines a pair of bases for its inverse
image under reduction. The quotient indices are exactly those with diagonal entry `z`. -/
theorem exists_basis_comap_of_quotient [Nontrivial A] [Finite ι] [Finite κ]
    [Module.Finite R M]
    (hf : Function.Surjective f) {z : R} (hz : IsRightRegular z)
    (hj : z ∈ Ring.jacobson R) (hk : f.ker = z • (⊤ : Submodule R M))
    (hr : finrank A N = finrank R M) (u : Basis ι A P) (v : Basis κ A (N ⧸ P)) :
    ∃ (e : Basis (ι ⊕ κ) R M) (d : Basis (ι ⊕ κ) R (P.comap f)),
      (∀ i, f (e (.inl i)) = u i) ∧ (∀ j, P.mkQ (f (e (.inr j))) = v j) ∧
      (∀ i, (d (.inl i) : M) = e (.inl i)) ∧ ∀ j, (d (.inr j) : M) = z • e (.inr j) := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  let c := u.sumQuot v
  have hp : span A (c '' Set.range Sum.inl) = P := by
    rw [← Set.range_comp, show c ∘ Sum.inl = P.subtype ∘ u from funext (u.sumQuot_inl v),
      Set.range_comp, ← map_span, u.span_eq, Submodule.map_top, range_subtype]
  obtain ⟨e, d, he, hd⟩ := c.exists_basis_comap_span_image f hf hz hj hk
    ((finrank_eq_card_basis c).symm.trans hr) (Set.range Sum.inl)
  refine ⟨e, d.map (LinearEquiv.ofEq _ _ (congrArg (comap f) hp)),
    fun i ↦ (he _).trans (u.sumQuot_inl v i), fun j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [he]
    exact u.sumQuot_inr v j
  · rw [Basis.map_apply]
    change (d (.inl i) : M) = _
    simp [hd]
  · rw [Basis.map_apply]
    change (d (.inr j) : M) = _
    simp [hd]

end Reduction

end Module.Basis
