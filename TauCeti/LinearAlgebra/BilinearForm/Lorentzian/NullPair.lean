/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.CausalCharacter
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Basic
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Null pairs in a Lorentzian plane

In a plane with a Lorentzian form `b` and a timelike vector `t`, there are null vectors `p` and `q`
with `b t p < 0`, `b t q < 0` and `b p q = -2`. In an orthonormal basis `u`, `e` with `u` a positive
multiple of `t` they are `u + e` and `u - e`. By `LinearMap.BilinForm.exists_pos_eq_smul_of_null`
the null vectors `w` with `b t w < 0` are the positive multiples of `p` and of `q`.

## Main results

* `LinearMap.BilinForm.IsLorentzian.exists_null_pair`: existence of a normalized null pair.

## References

* B. O'Neill, *Semi-Riemannian Geometry*, Academic Press, 1983, Chapter 5, the section on timecones.
-/

public section

open Module

namespace LinearMap.BilinForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {b : LinearMap.BilinForm ℝ V}

/-- **Null pairs in a Lorentzian plane.** For a Lorentzian form on a plane and a timelike vector
`t`, there are null vectors `p`, `q` with `b p q = -2` that both pair negatively with `t`. -/
theorem IsLorentzian.exists_null_pair (hb : b.IsLorentzian) (hV : finrank ℝ V = 2) {t : V}
    (ht : b.IsTimelike t) :
    ∃ p q, b p p = 0 ∧ b q q = 0 ∧ b p q = -2 ∧ b t p < 0 ∧ b t q < 0 := by
  have := hb.finiteDimensional
  rw [isTimelike_iff] at ht
  have hdim := finrank_orthogonal_span_singleton_add_one b ht.ne
  have : Nontrivial (b.orthogonal (ℝ ∙ t)) := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨⟨e, he⟩, he0⟩ := exists_ne (0 : b.orthogonal (ℝ ∙ t))
  have hte : b t e = 0 := mem_orthogonal_iff.mp he t (Submodule.mem_span_singleton_self t)
  have hee : 0 < b e e := hb.apply_self_pos_of_apply_eq_zero ht hte (by simpa using he0)
  have het : b e t = 0 := by rw [hb.isSymm.eq e t, hte]
  -- Normalize `t` and `e` to squares `-1` and `1`.
  have hr : 0 < √(-b t t) := Real.sqrt_pos.mpr (neg_pos.mpr ht)
  have : 0 < √(b e e) := Real.sqrt_pos.mpr hee
  have hr2 := Real.sq_sqrt (neg_pos.mpr ht).le
  have hs2 := Real.sq_sqrt hee.le
  have hu : (√(-b t t))⁻¹ * ((√(-b t t))⁻¹ * b t t) = -1 := by field_simp; linarith
  have hv : (√(b e e))⁻¹ * ((√(b e e))⁻¹ * b e e) = 1 := by field_simp; linarith
  have hneg : (√(-b t t))⁻¹ * b t t < 0 := mul_neg_of_pos_of_neg (inv_pos.mpr hr) ht
  refine ⟨(√(-b t t))⁻¹ • t + (√(b e e))⁻¹ • e, (√(-b t t))⁻¹ • t - (√(b e e))⁻¹ • e,
    ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, hte, het, mul_zero] <;> linarith

end LinearMap.BilinForm
