/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Lagrangian.Inertia.Leray

/-!
# The microstalk shift as a positive index

For a vertical Lagrangian `F`, a tangent Lagrangian `L` and a test graph `T` transverse to
both, the microstalk shift is half the sum of the inertia index and the codimension of
`F ⊓ L` in `L`. We compute it without division as the positive index of the Leray graph
form on `L`. In particular it is nonnegative and its change under replacement of the
test graph cancels the relative shift of the local cohomology groups.

## References

* S. Guillermou, *Sheaves and symplectic geometry of cotangent bundles*, arXiv:1905.07341,
  Section 1.4.
-/

public section

open Module QuadraticMap LinearMap.BilinForm

namespace TauCeti.SymplecticForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {σ : SymplecticForm V}
  {F L T T' : Submodule ℝ V}

/-- For a Lagrangian middle entry and complementary isotropic outer entries, the radical
of the Leray graph form inside the ambient space is the sum of the two intersections
with the middle entry. -/
theorem map_radical_lerayGraphForm (hF : σ.IsIsotropic F) (hL : σ.IsLagrangian L)
    (hT : σ.IsIsotropic T) (h : IsCompl F T) :
    (σ.toBilinForm.lerayGraphForm h L).radical.map L.subtype = (F ⊓ L) ⊔ (L ⊓ T) := by
  have key (y : L) : y ∈ (σ.toBilinForm.lerayGraphForm h L).radical ↔
      (lerayGraphMap h L y : V) ∈ L := by
    rw [radical_eq_ker_polarBilin, LinearMap.mem_ker, LinearMap.ext_iff]
    refine Iff.trans ?_ (show (lerayGraphMap h L y : V) ∈ σ.orthogonal L ↔
      (lerayGraphMap h L y : V) ∈ L from ⟨fun hx ↦ (isCoisotropic_iff_le.mp hL.isCoisotropic) hx,
        fun hx ↦ (isIsotropic_iff_le.mp hL.isIsotropic) hx⟩)
    simp only [polarBilin_apply_apply, LinearMap.zero_apply, polar_comm _ y,
      polar_lerayGraphForm σ.isAlt (isIsotropic_iff_le.mp hF)
        (isIsotropic_iff_le.mp hL.isIsotropic) (isIsotropic_iff_le.mp hT),
      TauCeti.SymplecticForm.mem_orthogonal_iff]
    exact ⟨fun hy x hx ↦ hy ⟨x, hx⟩, fun hy x ↦ hy x x.property⟩
  ext x
  rw [Submodule.mem_map, Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have ht := (key y).mp hy
    exact ⟨-(lerayGraphMap h L y : V), ⟨F.neg_mem (lerayGraphMap h L y).property, L.neg_mem ht⟩,
      (y : V) + lerayGraphMap h L y, ⟨L.add_mem y.property ht, add_lerayGraphMap_mem h L y⟩,
      by simp⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    let y : L := ⟨a + b, L.add_mem ha.2 hb.1⟩
    refine ⟨y, (key y).mpr ?_, rfl⟩
    rw [lerayGraphMap_eq_of_mem (y := y) (z := -a) (F.neg_mem ha.1) (by
      change a + b + -a ∈ T
      rw [add_right_comm, add_neg_cancel, zero_add]
      exact hb.2)]
    exact L.neg_mem ha.2

variable (σ) in
/-- The linear microstalk shift for the vertical space `F`, tangent space `L` and a test
graph `T` complementary to `F`, computed by counting positive directions. -/
noncomputable def microstalkShift (L : Submodule ℝ V) (h : IsCompl F T) : ℕ :=
  sigPos (σ.toBilinForm.lerayGraphForm h L)

variable [FiniteDimensional ℝ V]

/-- The doubled shift with both intersection corrections, allowing the test graph to
meet the tangent space nontrivially. -/
theorem two_mul_microstalkShift (hF : σ.IsIsotropic F) (hL : σ.IsLagrangian L)
    (hT : σ.IsIsotropic T) (h : IsCompl F T) :
    2 * (σ.microstalkShift L h : ℤ) = σ.inertiaIndex F L T + finrank ℝ L -
      finrank ℝ ↥(F ⊓ L) - finrank ℝ ↥(L ⊓ T) := by
  have hs := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := σ.toBilinForm.lerayGraphForm h L)
  rw [← Submodule.finrank_map_subtype_eq L (σ.toBilinForm.lerayGraphForm h L).radical,
    map_radical_lerayGraphForm hF hL hT h] at hs
  have hd : Disjoint (F ⊓ L) (L ⊓ T) := h.disjoint.mono inf_le_left inf_le_right
  have hr := Submodule.finrank_sup_add_finrank_inf_eq (F ⊓ L) (L ⊓ T)
  rw [hd.eq_bot, finrank_bot] at hr
  rw [microstalkShift, σ.inertiaIndex_eq_signature_lerayGraphForm (L₂ := L) hF hT h]
  omega

/-- **Integrality of the microstalk shift.** For a transverse test graph the positive
index realizes the half-integer expression in the normalization of the microstalk. -/
theorem two_mul_microstalkShift_of_disjoint (hF : σ.IsIsotropic F) (hL : σ.IsLagrangian L)
    (hT : σ.IsIsotropic T) (h : IsCompl F T) (hd : Disjoint L T) :
    2 * (σ.microstalkShift L h : ℤ) =
      σ.inertiaIndex F L T + finrank ℝ L - finrank ℝ ↥(F ⊓ L) := by
  rw [two_mul_microstalkShift hF hL hT, hd.eq_bot, finrank_bot, Nat.cast_zero, sub_zero]

/-- Changing transverse tests changes the shift by half the difference of the inertia
indices, cancelling the opposite change of degree in sections with supports. -/
theorem microstalkShift_sub (hF : σ.IsIsotropic F) (hL : σ.IsLagrangian L)
    (hT : σ.IsIsotropic T) (hT' : σ.IsIsotropic T') (h : IsCompl F T) (h' : IsCompl F T')
    (hd : Disjoint L T) (hd' : Disjoint L T') :
    (σ.microstalkShift L h : ℤ) - σ.microstalkShift L h' =
      (σ.inertiaIndex F L T - σ.inertiaIndex F L T') / 2 := by
  have ht := two_mul_microstalkShift_of_disjoint hF hL hT h hd
  have ht' := two_mul_microstalkShift_of_disjoint hF hL hT' h' hd'
  omega

end TauCeti.SymplecticForm
