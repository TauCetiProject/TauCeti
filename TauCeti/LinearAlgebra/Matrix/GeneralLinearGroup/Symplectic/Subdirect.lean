/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.NormalSubgroup.Perfect.Product
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Simple
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.RankOne

/-!
# Subdirect products of symplectic groups

For symplectic groups over a field with more than three elements, a finite family
of surjections with distinct inverse images of the centers is jointly surjective.

In rank one, the fixed-space condition in Lawrence–Venkatesh, Lemma 2.12, suffices:
two unipotents with unequal fixed-space dimensions consist of the identity and a
noncentral element. This argument concerns abstract groups of points and requires no
Zariski-closedness assumption.

## References

* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*, Invent. Math.
  221 (2020), §2.7, Lemma 2.12.
-/

public section

open Function Module Subgroup Matrix.GeneralLinearGroup

namespace TauCeti.GLSymplecticFin

variable {K : Type*} [Field K] {G ι : Type*} [Group G]

variable [Finite ι]

/-- Joint surjectivity onto a finite product of symplectic groups, possibly of
different ranks, follows from surjectivity in each coordinate and distinct inverse
images of the centers. The scalar hypothesis holds over any field of size at least four. -/
theorem surjective_pi_of_injective_comap_center {m : ι → ℕ} {a : K}
    (ha : a ≠ 0) (ha' : a ^ 2 ≠ 1) {f : ∀ i, G →* GLSymplecticFin (m i) K}
    (hf : ∀ i, Surjective (f i))
    (hsep : Injective fun i ↦ (center (GLSymplecticFin (m i) K)).comap (f i)) :
    Surjective (MonoidHom.pi f) := by
  apply MonoidHom.surjective_pi_of_injective_comap_center hf _ hsep
  exact fun _ N _ hN ↦ le_center_of_normal_of_ne_top (commutator_eq_top ha ha') N hN

/-- **The symplectic plane case of Lawrence–Venkatesh, Lemma 2.12, on points.**
Surjections onto copies of the symplectic group of a plane are jointly surjective if
every pair of factors admits unipotent images with unequal fixed-space dimensions.
The witnessing element can have arbitrary images in all other factors. -/
theorem surjective_pi_of_unbalanced_unipotents {a : K} (ha : a ≠ 0) (ha' : a ^ 2 ≠ 1)
    {f : ι → G →* GLSymplecticFin 1 K} (hf : ∀ i, Surjective (f i))
    (hpair : Pairwise fun i j ↦ ∃ x : G,
      (toLin (f i x).val).IsUnipotent ∧ (toLin (f j x).val).IsUnipotent ∧
      finrank K (toLin (f i x).val : End K (Fin (1 + 1) → K)).fixedSubmodule ≠
        finrank K (toLin (f j x).val : End K (Fin (1 + 1) → K)).fixedSubmodule) :
    Surjective (MonoidHom.pi f) := by
  apply surjective_pi_of_injective_comap_center (m := fun _ ↦ 1) ha ha' hf
  intro i j heq
  by_contra hij
  obtain ⟨x, hi, hj, hne⟩ := hpair hij
  have hx : f i x = 1 ↔ f j x = 1 := by
    rw [← mem_center_iff_eq_one_of_isUnipotent hi, ← mem_center_iff_eq_one_of_isUnipotent hj]
    exact SetLike.ext_iff.mp heq x
  apply hne
  by_cases h : f i x = 1
  · rw [hx.mp h, h]
  rw [finrank_fixedSubmodule_eq_one_of_isUnipotent hi h,
    finrank_fixedSubmodule_eq_one_of_isUnipotent hj (mt hx.mpr h)]

end TauCeti.GLSymplecticFin
