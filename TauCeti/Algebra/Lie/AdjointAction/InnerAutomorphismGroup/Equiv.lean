/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.AdjointAction.InnerAutomorphismGroup

/-!
# Transport of inner automorphisms along isomorphisms of Lie algebras

An isomorphism `e : L ≃ L'` of Lie algebras carries `exp (ad x)` to `exp (ad (e x))`, hence inner
automorphisms of `L` to inner automorphisms of `L'`.

## Main results

* `LieEquiv.exists_mem_intLieAlgebra_smul_apply_eq`: for `g ∈ Int L` there is `g' ∈ Int L'` with
  `g' (e x) = e (g x)`.
-/

public section

open LieAlgebra TauCeti

variable {K L L' : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] [LieAlgebra ℚ L]
  [LieRing L'] [LieAlgebra K L'] [LieAlgebra ℚ L']

/-- **Isomorphisms of Lie algebras carry inner automorphisms to inner automorphisms.** For
`g ∈ Int L`, the automorphism `e ∘ g ∘ e⁻¹` of `L'` is given by an element of `Int L'`. -/
theorem LieEquiv.exists_mem_intLieAlgebra_smul_apply_eq (e : L ≃ₗ⁅K⁆ L')
    {g : LinearMap.GeneralLinearGroup K L} (hg : g ∈ intLieAlgebra K L) :
    ∃ g' ∈ intLieAlgebra K L', ∀ x, g' • e x = e (g • x) := by
  induction hg using intLieAlgebra_induction with
  | expAd x hx =>
    have hx' : IsNilpotent (ad K L' (e x)) :=
      (e : L →ₗ⁅K⁆ L').isNilpotent_ad_of_surjective e.surjective hx
    exact ⟨_, ofLinearEquiv_expAd_mem_intLieAlgebra (e x) hx', fun y ↦
      ((e : L →ₗ⁅K⁆ L').map_expAd hx.exists_pow_apply_eq_zero hx'.exists_pow_apply_eq_zero y).symm⟩
  | one => exact ⟨1, one_mem _, fun x ↦ by simp⟩
  | mul g h _ _ ihg ihh =>
    obtain ⟨g', hg', hg⟩ := ihg
    obtain ⟨h', hh', hh⟩ := ihh
    exact ⟨g' * h', mul_mem hg' hh', fun x ↦ by rw [mul_smul, hh, hg, mul_smul]⟩
  | inv g _ ih =>
    obtain ⟨g', hg', hg⟩ := ih
    exact ⟨g'⁻¹, inv_mem hg', fun x ↦ by rw [inv_smul_eq_iff, hg, smul_inv_smul]⟩
