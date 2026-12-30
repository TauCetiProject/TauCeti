/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SemilinearGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.Ring.Action.ConjAct
import Mathlib.Algebra.Ring.Action.End

/-!
# Scalar multiplications and normalizers in the group of additive automorphisms

Let `V` be a vector space over a division ring `K`. Multiplication by a nonzero scalar is an
additive automorphism of `V`, and these automorphisms form the subgroup `TauCeti.scalarInt K V`
of `V ≃ₗ[ℤ] V`. The vector space structure of `V` can be recovered from this subgroup, so an
additive automorphism that normalizes it is semilinear: the normalizer of `scalarInt K V` is
the semilinear group `ΓL(V)` (`TauCeti.normalizer_scalarInt`).

For `V = K` a finite field, `scalarInt K K` is a Singer cycle, a cyclic group that is regular on
the nonzero vectors, and its normalizer is `ΓL₁(K)`, the group of the maps `x ↦ a * σ x`.
For the normalizer of `Eˣ` among the `F`-linear automorphisms of a field extension `E` of `F`, see
`TauCeti.mem_normalizer_lmulUnitsRange_iff`.

An element that normalizes a set `H` of additive automorphisms also normalizes the centralizer
of `H`. Hence if only the scalars commute with `H`, every additive automorphism normalizing `H` is
semilinear (`TauCeti.normalizer_le_semilinearGroup`). This bounds the normalizers of the
classical linear groups inside all additive automorphisms.

## References

* P. J. Cameron, *Notes on classical groups*, §1.2 and §1.3.
-/

public section

open Subgroup

namespace TauCeti

section Semiring

variable (K : Type*) [Semiring K] (V : Type*) [AddCommGroup V] [Module K V]

/-- The multiplications by units of `K`, as a subgroup of the additive automorphisms of `V`. -/
def scalarInt : Subgroup (V ≃ₗ[ℤ] V) :=
  (DistribMulAction.toModuleAut ℤ V : Kˣ →* (V ≃ₗ[ℤ] V)).range

/-- The group of scalars is the image of the action of `Kˣ` on `V` by additive automorphisms. -/
theorem range_toModuleAut_eq_scalarInt :
    (DistribMulAction.toModuleAut ℤ V : Kˣ →* (V ≃ₗ[ℤ] V)).range = scalarInt K V :=
  (rfl)

variable {K V}

/-- An additive automorphism is a scalar if it is multiplication by a unit. -/
@[simp] theorem mem_scalarInt_iff {f : V ≃ₗ[ℤ] V} :
    f ∈ scalarInt K V ↔ ∃ u : Kˣ, ∀ v, f v = u • v := by
  simp [scalarInt, LinearEquiv.ext_iff, eq_comm]

-- The priority is high so that `simp` tries this before `mem_scalarInt_iff`.
/-- Multiplication by a unit is a scalar. -/
@[simp high] theorem toLinearEquiv_mem_scalarInt (u : Kˣ) :
    DistribMulAction.toLinearEquiv ℤ V u ∈ scalarInt K V :=
  mem_scalarInt_iff.2 ⟨u, fun v ↦ by simp⟩

variable (K V)

/-- If the units of the scalar semiring form a cyclic group, so do the scalar automorphisms. -/
instance isCyclic_scalarInt [IsCyclic Kˣ] : IsCyclic (scalarInt K V) := by
  rw [← range_toModuleAut_eq_scalarInt]
  exact isCyclic_of_surjective _ (MonoidHom.rangeRestrict_surjective _)

/-- Multiplication by a unit `u` is semilinear for the inner automorphism `c ↦ u * c * u⁻¹`. -/
theorem scalarInt_le_semilinearGroup : scalarInt K V ≤ semilinearGroup K V := by
  intro f hf
  obtain ⟨u, hu⟩ := mem_scalarInt_iff.1 hf
  refine (mem_semilinearGroup_iff K V).2
    ⟨MulSemiringAction.toRingAut (ConjAct Kˣ) K (ConjAct.toConjAct u), fun c v ↦ ?_⟩
  simp [hu, ConjAct.units_smul_def, Units.smul_def, smul_smul]

/-- Semilinear automorphisms normalize the scalars. -/
theorem semilinearGroup_le_normalizer_scalarInt :
    semilinearGroup K V ≤ normalizer (scalarInt K V : Set (V ≃ₗ[ℤ] V)) := by
  rw [le_normalizer_iff]
  intro f hf g hg
  obtain ⟨σ, hσ⟩ := (mem_semilinearGroup_iff K V).1 hf
  obtain ⟨u, hu⟩ := mem_scalarInt_iff.1 hg
  refine mem_scalarInt_iff.2 ⟨Units.map σ u, fun v ↦ ?_⟩
  simp [hu, hσ, Units.smul_def]

/-- The scalars form a normal subgroup of the semilinear group. -/
instance normal_scalarInt_subgroupOf :
    ((scalarInt K V).subgroupOf (semilinearGroup K V)).Normal :=
  (normal_subgroupOf_iff_le_normalizer (scalarInt_le_semilinearGroup K V)).2
    (semilinearGroup_le_normalizer_scalarInt K V)

end Semiring

variable {K : Type*} [DivisionRing K] {V : Type*} [AddCommGroup V] [Module K V]

/-- Over a division ring it is enough to know that `f` is multiplication by some element of `K`,
which is then nonzero unless `V` is zero. -/
theorem mem_scalarInt_iff_exists {f : V ≃ₗ[ℤ] V} :
    f ∈ scalarInt K V ↔ ∃ c : K, ∀ v, f v = c • v := by
  rw [mem_scalarInt_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨u, hu⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  rcases eq_or_ne c 0 with rfl | h
  · have (v : V) : v = 0 := f.map_eq_zero_iff.1 (by simpa using hc v)
    exact ⟨1, fun v ↦ by rw [this v]; simp⟩
  · exact ⟨Units.mk0 c h, hc⟩

/-- If conjugation by `f` sends scalars to scalars, then `f` intertwines each scalar with some
scalar. -/
private theorem exists_apply_smul_eq {f : V ≃ₗ[ℤ] V}
    (hf : f ∈ normalizer (scalarInt K V : Set (V ≃ₗ[ℤ] V))) (c : K) :
    ∃ d : K, ∀ v, f (c • v) = d • f v := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact ⟨0, by simp⟩
  have h := (mem_normalizer_iff.1 hf (DistribMulAction.toLinearEquiv ℤ V (Units.mk0 c hc))).1
    (toLinearEquiv_mem_scalarInt _)
  obtain ⟨d, hd⟩ := mem_scalarInt_iff_exists.1 h
  exact ⟨d, fun v ↦ by simpa [Units.smul_def] using hd (f v)⟩

variable (K V)

/-- **The normalizer of the scalars is the semilinear group.** The additive automorphisms of `V`
that normalize the group of multiplications by nonzero elements of `K` are the semilinear ones.
For `V = K` a finite field this computes the normalizer of a Singer cycle. -/
theorem normalizer_scalarInt :
    normalizer (scalarInt K V : Set (V ≃ₗ[ℤ] V)) = semilinearGroup K V := by
  refine le_antisymm (fun f hf ↦ (mem_semilinearGroup_iff K V).2 ?_)
    (semilinearGroup_le_normalizer_scalarInt K V)
  cases subsingleton_or_nontrivial V
  · exact ⟨1, fun _ _ ↦ Subsingleton.elim _ _⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hfv : f v ≠ 0 := f.map_ne_zero_iff.2 hv
  -- `σ` and `τ` are the maps induced on `K` by conjugation with `f` and with `f⁻¹`.
  choose σ hσ using exists_apply_smul_eq hf
  choose τ hτ using exists_apply_smul_eq (inv_mem hf)
  have hστ (w : V) : f⁻¹ (f w) = w := by simp
  have hτσ (w : V) : f (f⁻¹ w) = w := by simp
  exact ⟨{ toFun := σ
           invFun := τ
           left_inv := fun c ↦ smul_left_injective K hv <| by
             simpa only [hστ, ← hσ] using (hτ (σ c) (f v)).symm
           right_inv := fun c ↦ smul_left_injective K hv <| by
             simpa only [hτσ, ← hτ] using (hσ (τ c) (f⁻¹ v)).symm
           map_mul' := fun a b ↦ smul_left_injective K hfv <| by
             simp only [← hσ, mul_smul]
           map_add' := fun a b ↦ smul_left_injective K hfv <| by
             simp only [← hσ, add_smul, map_add] }, hσ⟩

variable {K V}

/-- If only the scalars commute with a set `H` of additive automorphisms of `V`, then every
additive automorphism that normalizes `H` is semilinear. -/
theorem normalizer_le_semilinearGroup {H : Set (V ≃ₗ[ℤ] V)}
    (hH : centralizer H = scalarInt K V) : normalizer H ≤ semilinearGroup K V := by
  rw [← normalizer_scalarInt, ← hH]
  exact le_normalizer_of_normal_subgroupOf (centralizer_le_normalizer _)

end TauCeti
