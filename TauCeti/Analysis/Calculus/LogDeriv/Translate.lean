/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Additivity of logarithmic derivatives of translation quotients

The identity `f (u + v + w) / f w = (f (v + w) / f w) * (f (u + (v + w)) / f (v + w))`
implies additivity of the corresponding constant logarithmic derivatives. This is the calculus
step used to extend logarithmic derivatives from a lattice to its ambient vector space in the
construction of factors of automorphy.
-/

public section

namespace TauCeti

variable {𝕜 V : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- If `f : V → 𝕜` has no zero, `w ↦ f (u + w) / f w` has derivative `(f (u + v) / f v) • a_u` at
`v`, and `w ↦ f (v + w) / f w` and `w ↦ f (u + v + w) / f w` have derivatives
`(f v / f 0) • a_v` and `(f (u + v) / f 0) • a_uv` at `0`, then `a_uv = a_u + a_v`. -/
theorem eq_add_of_hasFDerivAt_div_add {f : V → 𝕜} (hf_ne : ∀ z : V, f z ≠ 0) {u v : V}
    {a_u a_v a_uv : V →L[𝕜] 𝕜}
    (hu : HasFDerivAt (fun w ↦ f (u + w) / f w) ((f (u + v) / f v) • a_u) v)
    (hv : HasFDerivAt (fun w ↦ f (v + w) / f w) ((f v / f 0) • a_v) 0)
    (huv : HasFDerivAt (fun w ↦ f (u + v + w) / f w) ((f (u + v) / f 0) • a_uv) 0) :
    a_uv = a_u + a_v := by
  have h_quot : (fun w : V ↦ f (u + v + w) / f w) =
      fun w : V ↦ f (v + w) / f w * (f (u + (v + w)) / f (v + w)) := by
    ext w
    rw [add_assoc]
    have hv_ne := hf_ne (v + w)
    field_simp
  have hu' : HasFDerivAt (fun w ↦ f (u + (v + w)) / f (v + w)) ((f (u + v) / f v) • a_u) 0 :=
    (hasFDerivAt_comp_add_left v).mpr (by rwa [add_zero])
  rw [h_quot] at huv
  have h := huv.unique (hv.mul hu')
  have hv_ne := hf_ne v; have h0 := hf_ne 0
  have hcoeff : f v / f 0 * (f (u + v) / f v) = f (u + v) / f 0 := by field_simp
  simp only [add_zero, smul_smul, mul_comm (f (u + v) / f v), hcoeff] at h
  exact (smul_right_inj (div_ne_zero (hf_ne _) h0)).mp (h.trans (smul_add _ _ _).symm)

end TauCeti
