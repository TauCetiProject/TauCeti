/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Isometry
import TauCeti.LinearAlgebra.Matrix.Charpoly.DetSign

/-!
# The sign of `det (f - 1)` for an isometry of a positive definite form

Let `f` be an endomorphism of a finite-dimensional real vector space `V` that preserves a positive
definite bilinear form and fixes a subspace `p` pointwise. If `det f > 0`, then the endomorphism
`f - 1` of `V ⧸ p` has nonnegative determinant. For the adjoint action of a maximal torus, this
removes the absolute value from the density in Weyl's integration formula.

## Main results

* `TauCeti.BilinForm.IsIsometry.det_mapQ_sub_id_nonneg`: the sign of `det (f - 1)` on `V ⧸ p`.
-/

public section

open Module Set

namespace TauCeti.BilinForm.IsIsometry

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {B : LinearMap.BilinForm ℝ V} {f : V →ₗ[ℝ] V} {p : Submodule ℝ V}

/-- An isometry of a positive definite form that fixes `p` pointwise has no eigenvalue in `[0, 1)`
on `V ⧸ p`. -/
private theorem mem_of_sub_smul_mem (hf : IsIsometry B f)
    (hpos : ∀ v, v ≠ 0 → 0 < B v v) (hp : ∀ v ∈ p, f v = v) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1)
    {v : V} (hv : f v - s • v ∈ p) : v ∈ p := by
  have hs1 : 1 - s ≠ 0 := by linarith [hs.2]
  -- Subtracting a vector of `p` from `v` gives an eigenvector `w` of `f` with eigenvalue `s`.
  set w := v - (1 - s)⁻¹ • (f v - s • v) with hw
  have hfw : f w = s • w := by
    have hsmul : (1 - s) • (1 - s)⁻¹ • (f v - s • v) = f v - s • v := smul_inv_smul₀ hs1 _
    rw [hw, map_sub, map_smul, hp _ hv, smul_sub]
    rw [sub_smul, one_smul] at hsmul
    linear_combination (norm := module) -hsmul
  have hw0 : w = 0 := by
    by_contra h
    have h1 := hf.apply w w
    simp only [hfw, map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
    nlinarith [hpos w h, hs.1, hs.2, mul_pos (hpos w h) (sub_pos.2 hs.2),
      mul_nonneg hs.1 (hpos w h).le]
  rw [sub_eq_zero.1 hw0]
  exact p.smul_mem _ hv

/-- **The sign of `det (f - 1)`.** Let `f` preserve a positive definite form on `V`, fix the
subspace `p` pointwise and have positive determinant. Then `f - 1` has nonnegative determinant on
`V ⧸ p`. -/
theorem det_mapQ_sub_id_nonneg [FiniteDimensional ℝ V] (hf : IsIsometry B f)
    (hpos : ∀ v, v ≠ 0 → 0 < B v v) (hp : ∀ v ∈ p, f v = v) (hdet : 0 < f.det)
    (hle : p ≤ p.comap (f - LinearMap.id)) :
    0 ≤ (p.mapQ p (f - LinearMap.id) hle).det := by
  have hfp : p ≤ p.comap f := fun v hv ↦ by rwa [Submodule.mem_comap, hp v hv]
  let Q := p.mapQ p f hfp
  -- `f` and `Q` have the same determinant, since `f` is the identity on `p`.
  have hQ : 0 < Q.det := by
    have hres : f.restrict hfp = LinearMap.id :=
      LinearMap.ext fun v ↦ Subtype.ext (hp v v.property)
    rwa [LinearMap.det_eq_det_mul_det p f hfp, hres, LinearMap.det_id, one_mul] at hdet
  have hsub : p.mapQ p (f - LinearMap.id) hle = (-1 : ℝ) • (1 - Q) := by
    refine p.linearMap_qext (LinearMap.ext fun v ↦ ?_)
    simp [Q]
  by_cases h0 : (p.mapQ p (f - LinearMap.id) hle).det = 0
  · exact h0.ge
  -- `Q` has no eigenvalue in `[0, 1)`, and `1` is not an eigenvalue since `det (Q - 1) ≠ 0`.
  have hev : ∀ s ∈ Icc (0 : ℝ) 1, ¬ Module.End.HasEigenvalue Q s := by
    intro s hs h
    obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    rcases hs.2.eq_or_lt with rfl | hs1
    · refine h0 (LinearMap.det_eq_zero_iff_ker_ne_bot.2
        ((Submodule.ne_bot_iff _).2 ⟨x, ?_, hx.2⟩))
      rw [LinearMap.mem_ker, hsub, LinearMap.smul_apply, LinearMap.sub_apply, one_apply_eq_self,
        hx.apply_eq_smul, one_smul, sub_self, smul_zero]
    · obtain ⟨v, rfl⟩ := p.mkQ_surjective x
      refine hx.2 ((Submodule.Quotient.mk_eq_zero p).2
        (mem_of_sub_smul_mem hf hpos hp ⟨hs.1, hs1⟩ ((Submodule.Quotient.mk_eq_zero p).1 ?_)))
      simpa [Q, sub_eq_zero] using hx.apply_eq_smul
  have hsign : SignType.sign (p.mapQ p (f - LinearMap.id) hle).det = 1 := by
    rw [hsub, LinearMap.det_smul, sign_mul, LinearMap.sign_det_one_sub_of_not_hasEigenvalue hev,
      sign_pos hQ]
    simp [sign_pow, ← mul_pow]
  exact (sign_eq_one_iff.1 hsign).le

end TauCeti.BilinForm.IsIsometry
