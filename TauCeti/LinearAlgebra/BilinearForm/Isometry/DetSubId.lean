/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Isometry
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# The sign of `det (f - 1)` for an isometry of a positive definite form

Let `f` be an endomorphism of a finite-dimensional real vector space `V` that preserves a positive
definite bilinear form and fixes a subspace `p` pointwise. If `det f > 0`, then the endomorphism
`f - 1` of `V ⧸ p` has nonnegative determinant. Applied to the adjoint action of a maximal torus,
this shows that the Jacobian in Weyl's integration formula has a constant sign.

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
  -- `g s = det (Q - s)` is a polynomial in `s`, without zeros in `[0, 1)`.
  let g : ℝ → ℝ := fun s ↦ (Q - s • LinearMap.id).det
  have hg : Continuous g := by
    have h : g = fun s ↦ (-1) ^ finrank ℝ (V ⧸ p) * Q.charpoly.eval s := by
      funext s
      have hneg : Q - s • LinearMap.id = (-1 : ℝ) • (algebraMap ℝ _ s - Q) := by
        rw [Algebra.algebraMap_eq_smul_one, Module.End.one_eq_id]
        module
      simp only [g, hneg, LinearMap.det_smul, LinearMap.eval_charpoly]
    rw [h]
    exact continuous_const.mul Q.charpoly.continuous
  have hg0 : ∀ s ∈ Ico (0 : ℝ) 1, g s ≠ 0 := by
    intro s hs h
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.bot_lt_ker_of_det_eq_zero h).ne'
    obtain ⟨v, rfl⟩ := p.mkQ_surjective x
    refine hx0 ((Submodule.Quotient.mk_eq_zero p).2
      (mem_of_sub_smul_mem hf hpos hp hs ((Submodule.Quotient.mk_eq_zero p).1 ?_)))
    simpa [Q] using hx
  have hg1 : g 1 = (p.mapQ p (f - LinearMap.id) hle).det := by
    refine congrArg LinearMap.det (p.linearMap_qext (LinearMap.ext fun v ↦ ?_))
    simp [Q]
  rw [← hg1]
  by_contra! hneg
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' zero_le_one hg.continuousOn
    ⟨hneg.le, by simpa [g] using hQ.le⟩
  exact hg0 s ⟨hs.1, hs.2.lt_of_ne fun h ↦ hneg.ne (h ▸ hs0)⟩ hs0

end TauCeti.BilinForm.IsIsometry
