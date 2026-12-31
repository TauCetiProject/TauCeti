/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Enriques.Coordinates
public import TauCeti.LinearAlgebra.BilinearForm.Isometry.Positive

/-!
# Positive isometries of the lattice of an isotropic 10-sequence

The vector `δ` orients the positive cone. Its stabilizer permutes the ten isotropic
vectors, and every image of `δ` under a positive isometry meets each of them at least
three times. These bounds constrain the orbit of `δ` in a fundamental chamber.

## References

* C. Peters and H. Sterk, *On K3 double planes covering Enriques surfaces*, Appendix A,
  Lemma A.2(i).
* I. Dolgachev, *A brief introduction to Enriques surfaces*, §3.
-/

public section

namespace LinearMap.BilinForm.IsotropicTenSequence

variable {M : Type*} [AddCommGroup M] {B : LinearMap.BilinForm ℤ M} (s : IsotropicTenSequence B)

/-- The integral orthogonal group preserving the positive cone component of `δ`. -/
def positiveIsometryGroup : Subgroup (s.lattice ≃ₗ[ℤ] s.lattice) :=
  (B.restrict s.lattice).positiveIsometryGroup s.latticeDelta s.isSymm_restrict_lattice
    (by simp) (by
      intro y hy
      exact s.apply_self_nonpos_of_apply_δ_eq_zero y.property (by simpa using hy))

/-- Membership is tested on the form and the height of the image of `δ`. -/
theorem mem_positiveIsometryGroup_iff {g : s.lattice ≃ₗ[ℤ] s.lattice} :
    g ∈ s.positiveIsometryGroup ↔
      g ∈ (B.restrict s.lattice).isometryGroup ∧ 0 < B (g s.latticeDelta) s.δ := by
  unfold positiveIsometryGroup
  refine (BilinForm.mem_positiveIsometryGroup_iff _ _ _).trans ?_
  simp only [restrict_apply, domRestrict_apply, coe_latticeDelta]

variable {s} {g : s.lattice ≃ₗ[ℤ] s.lattice}

/-- The stabilizer of `δ` permutes the ten isotropic vectors. -/
theorem exists_perm_of_apply_latticeDelta_eq (hg : g ∈ (B.restrict s.lattice).isometryGroup)
    (hd : g s.latticeDelta = s.latticeDelta) :
    ∃ σ : Equiv.Perm (Fin 10), ∀ i, g (s.latticeF i) = s.latticeF (σ i) := by
  have he (x y : s.lattice) : B (g x) (g y) = B x y := mem_isometryGroup_iff.mp hg x y
  have h (i : Fin 10) : ∃ j, g (s.latticeF i) = s.latticeF j := by
    have h3 : B (g (s.latticeF i)) s.δ = 3 := by
      simpa [hd] using he (s.latticeF i) s.latticeDelta
    obtain ⟨j, hj⟩ := (s.mem_range_f_iff (g (s.latticeF i)).property).mpr
      ⟨by simp [he], h3⟩
    exact ⟨j, Subtype.ext (by simp [hj])⟩
  choose σ hσ using h
  have hinj : Function.Injective σ := by
    intro i j hij
    apply s.latticeF_injective
    exact g.injective (by rw [hσ, hσ, hij])
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj), hσ⟩

/-- A positive isometry sends `δ` to a vector meeting every member of the sequence
at least three times. -/
theorem three_le_apply_latticeDelta_f (hg : g ∈ s.positiveIsometryGroup) (i : Fin 10) :
    3 ≤ B (g s.latticeDelta) (s.f i) := by
  obtain ⟨hi, hp⟩ := s.mem_positiveIsometryGroup_iff.mp (inv_mem hg)
  have h0 : B (g⁻¹ (s.latticeF i)) (g⁻¹ (s.latticeF i)) = 0 := by
    simpa using mem_isometryGroup_iff.mp hi (s.latticeF i) (s.latticeF i)
  have hpos : 0 < B (g⁻¹ (s.latticeF i)) s.δ := by
    simpa using apply_pos_of_mem_isometryGroup s.isSymm_restrict_lattice
      (h := s.latticeDelta) (by simp)
      (fun y hy ↦ s.apply_self_nonpos_of_apply_δ_eq_zero y.property (by simpa using hy))
      hi (by simpa using hp) (x := s.latticeF i) (by simp) (by simp)
  have h := s.three_le_apply_δ (g⁻¹ (s.latticeF i)).property h0 hpos
  have he : B (g s.latticeDelta) (s.f i) = B (g⁻¹ (s.latticeF i)) s.δ := by
    have hg' := (s.mem_positiveIsometryGroup_iff.mp hg).1
    simpa using ((apply_symm_apply_of_mem_isometryGroup hg' (s.latticeF i) s.latticeDelta).trans
      (s.isSymm_restrict_lattice.eq _ _)).symm
  rwa [he]

end LinearMap.BilinForm.IsotropicTenSequence
