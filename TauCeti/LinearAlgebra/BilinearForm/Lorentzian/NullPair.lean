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
# Null pairs of a Lorentzian form

For a Lorentzian form `b` on a space of dimension at least two and a timelike vector `t`, there are
null vectors `p` and `q` with `b t p < 0`, `b t q < 0` and `b p q = -2`. For orthonormal vectors
`u`, `e` with `u` a positive multiple of `t` they are `u + e` and `u - e`. In a plane, by
`LinearMap.BilinForm.exists_pos_eq_smul_of_null`, the null vectors `w` with `b t w < 0` are the
positive multiples of `p` and of `q`.

## Main results

* `LinearMap.BilinForm.IsTimelike.null_pair_of_orthonormalize`: a null pair from a timelike vector
  and a second vector, by orthonormalization.
* `LinearMap.BilinForm.IsLorentzian.exists_null_pair`: existence of a normalized null pair.

## References

* B. O'Neill, *Semi-Riemannian Geometry*, Academic Press, 1983, Chapter 5, the section on timecones.
-/

public section

open Module

namespace LinearMap.BilinForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {b : LinearMap.BilinForm ℝ V}

/-- **Null pairs by orthonormalization.** Let `t` be timelike for a symmetric form `b`, and let the
component of `w` orthogonal to `t` have square `e > 0`. With the multiple `u` of `t` of square `-1`
and the multiple `v` of that component of square `1`, the vectors `u + v` and `u - v` are null, pair
to `-2`, and pair negatively with `t`. -/
theorem IsTimelike.null_pair_of_orthonormalize (hb : b.IsSymm) {t w p q : V} (ht : b.IsTimelike t)
    {a d e : ℝ} (ha : a = -b t t) (hd : d = b t w) (he : e = b w w + d ^ 2 / a) (he0 : 0 < e)
    (hp : p = ((√a)⁻¹ + d / a * (√e)⁻¹) • t + (√e)⁻¹ • w)
    (hq : q = ((√a)⁻¹ - d / a * (√e)⁻¹) • t - (√e)⁻¹ • w) :
    b p p = 0 ∧ b q q = 0 ∧ b p q = -2 ∧ b t p < 0 ∧ b t q < 0 := by
  have ha0 : 0 < a := by rw [ha, neg_pos]; exact isTimelike_iff.1 ht
  have hwt : b w t = d := by rw [hb.eq w t, hd]
  have htt : b t t = -a := by rw [ha, neg_neg]
  have h1 : (√a)⁻¹ ^ 2 * a = 1 := by rw [inv_pow, Real.sq_sqrt ha0.le, inv_mul_cancel₀ ha0.ne']
  have h2 : (√e)⁻¹ ^ 2 * e = 1 := by rw [inv_pow, Real.sq_sqrt he0.le, inv_mul_cancel₀ he0.ne']
  have hr0 : 0 < (√a)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 ha0)
  have h3 : d / a * a = d := div_mul_cancel₀ d ha0.ne'
  have hww : b w w = e - d / a * d := by rw [he]; ring
  subst hp hq
  set r := (√a)⁻¹
  set s := (√e)⁻¹
  set c := d / a
  have h4 : s * (c * a) = s * d := by rw [h3]
  have h5 := mul_pos hr0 ha0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, htt, hwt, ← hd, hww]
  · linear_combination (-1 : ℝ) * h1 + h2 - (2 * r * s + c * s ^ 2) * h3
  · linear_combination (-1 : ℝ) * h1 + h2 + (2 * r * s - c * s ^ 2) * h3
  · linear_combination (-1 : ℝ) * h1 - h2 + c * s ^ 2 * h3
  · linarith
  · linarith

/-- **Null pairs of a Lorentzian form.** For a Lorentzian form on a space of dimension at least two
and a timelike vector `t`, there are null vectors `p`, `q` with `b p q = -2` that both pair
negatively with `t`. -/
theorem IsLorentzian.exists_null_pair (hb : b.IsLorentzian) (hV : 2 ≤ finrank ℝ V) {t : V}
    (ht : b.IsTimelike t) :
    ∃ p q, b p p = 0 ∧ b q q = 0 ∧ b p q = -2 ∧ b t p < 0 ∧ b t q < 0 := by
  have := hb.finiteDimensional
  have ht' := ht
  rw [isTimelike_iff] at ht
  have hdim := finrank_orthogonal_span_singleton_add_one b ht.ne
  have : Nontrivial (b.orthogonal (ℝ ∙ t)) := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨⟨e, he⟩, he0⟩ := exists_ne (0 : b.orthogonal (ℝ ∙ t))
  have hte : b t e = 0 := mem_orthogonal_iff.mp he t (Submodule.mem_span_singleton_self t)
  have hee : 0 < b e e := hb.apply_self_pos_of_apply_eq_zero ht hte (by simpa using he0)
  exact ⟨_, _, ht'.null_pair_of_orthonormalize hb.isSymm (w := e) rfl rfl rfl
    (by simpa [hte] using hee) rfl rfl⟩

end LinearMap.BilinForm
