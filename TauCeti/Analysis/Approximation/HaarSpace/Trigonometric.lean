/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.Analysis.Approximation.HaarSpace.Uniqueness
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.TrigPoly

import TauCeti.Analysis.Fourier.Monomial

/-!
# Trigonometric polynomials on the circle form a Haar space

On the circle `ℝ / 2πℤ` (`AddCircle (2 * π)`), let `TauCeti.cosCircle k` and
`TauCeti.sinCircle k` be the functions `θ ↦ cos kθ` and `θ ↦ sin kθ`, the real and imaginary parts
of `AddCircle.fourier k`. The real trigonometric polynomials of degree at most `n`,
`TauCeti.trigPolyDegLE n`, are their real span for `k ≤ n`.

With `z = e^{iθ}`, a trigonometric polynomial `t` of degree at most `n` is `z⁻ⁿ P(z)` for a complex
polynomial `P` of degree at most `2n`. So a nonzero `t` vanishes at no more than `2n` points of the
circle, and `trigPolyDegLE n` is a Haar space of dimension `2n + 1`. By Haar's theorem on the
compact circle, best uniform approximation by trigonometric polynomials of degree at most `n` is
unique.

## Main definitions

* `TauCeti.cosCircle k`, `TauCeti.sinCircle k`: `θ ↦ cos kθ` and `θ ↦ sin kθ` on the circle.
* `TauCeti.trigPolyDegLE n`: the real trigonometric polynomials of degree at most `n`, as a
  subspace of `C(AddCircle (2 * π), ℝ)`.

## Main results

* `TauCeti.cosCircle_coe`, `TauCeti.sinCircle_coe`: `cosCircle k θ = cos (k θ)` and
  `sinCircle k θ = sin (k θ)` for `θ : ℝ`; also `TauCeti.cosCircle_apply`,
  `TauCeti.sinCircle_apply`, `TauCeti.cosCircle_zero`, `TauCeti.sinCircle_zero`.
* `TauCeti.trigPolyDegLE_def`, `TauCeti.cosCircle_mem_trigPolyDegLE`,
  `TauCeti.sinCircle_mem_trigPolyDegLE`, `TauCeti.trigPolyDegLE_mono`, and the instance that
  `trigPolyDegLE n` is finite-dimensional.
* `TauCeti.mem_trigPolyDegLE_iff` gives the real coefficient expansion, and
  `TauCeti.exists_eval_eq_of_mem_trigPolyDegLE` gives the complex polynomial representation.
* `TauCeti.isHaarSpace_trigPolyDegLE`: `trigPolyDegLE n` has dimension `2n + 1` and is a Haar space
  of dimension `2n + 1`.
* `TauCeti.existsUnique_bestApprox_trigPolyDegLE`: every continuous function on the circle has
  exactly one best uniform approximation from `trigPolyDegLE n`.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993, Chapter 3, p. 68
  (the zero count of trigonometric polynomials), and Theorems 4.2 and 4.3, p. 72 (Haar's theorem).
-/

public section

noncomputable section

open Complex ComplexConjugate Module Polynomial Real Set
open AddCircle (injective_toCircle toCircle)

namespace TauCeti

local instance trigPolyDegLETwoPiPos : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-- `θ ↦ cos kθ` on the circle `ℝ / 2πℤ`, the real part of `AddCircle.fourier k`. -/
def cosCircle (k : ℕ) : C(AddCircle (2 * π), ℝ) :=
  ⟨fun x ↦ (AddCircle.fourier (k : ℤ) x).re,
    continuous_re.comp (AddCircle.fourier (k : ℤ)).continuous⟩

/-- `θ ↦ sin kθ` on the circle `ℝ / 2πℤ`, the imaginary part of `AddCircle.fourier k`. -/
def sinCircle (k : ℕ) : C(AddCircle (2 * π), ℝ) :=
  ⟨fun x ↦ (AddCircle.fourier (k : ℤ) x).im,
    continuous_im.comp (AddCircle.fourier (k : ℤ)).continuous⟩

/-- The real trigonometric polynomials of degree at most `n` on the circle `ℝ / 2πℤ`. -/
def trigPolyDegLE (n : ℕ) : Submodule ℝ C(AddCircle (2 * π), ℝ) :=
  Submodule.span ℝ (cosCircle '' Iic n ∪ sinCircle '' Iic n)

/-- `cosCircle k` is the real part of `AddCircle.fourier k`. -/
theorem cosCircle_apply (k : ℕ) (x : AddCircle (2 * π)) :
    cosCircle k x = (AddCircle.fourier (k : ℤ) x).re :=
  (rfl)

/-- `sinCircle k` is the imaginary part of `AddCircle.fourier k`. -/
theorem sinCircle_apply (k : ℕ) (x : AddCircle (2 * π)) :
    sinCircle k x = (AddCircle.fourier (k : ℤ) x).im :=
  (rfl)

/-- The definition of `trigPolyDegLE n` as a span. -/
theorem trigPolyDegLE_def (n : ℕ) :
    trigPolyDegLE n = Submodule.span ℝ (cosCircle '' Iic n ∪ sinCircle '' Iic n) :=
  (rfl)

/-- `cosCircle k θ = cos (k θ)` for `θ : ℝ`. -/
@[simp]
theorem cosCircle_coe (k : ℕ) (θ : ℝ) : cosCircle k θ = Real.cos (k * θ) := by
  rw [cosCircle_apply, AddCircle.fourier_coe_two_pi, Int.cast_natCast,
    ← ofReal_natCast, ← ofReal_mul, exp_ofReal_mul_I_re]

/-- `sinCircle k θ = sin (k θ)` for `θ : ℝ`. -/
@[simp]
theorem sinCircle_coe (k : ℕ) (θ : ℝ) : sinCircle k θ = Real.sin (k * θ) := by
  rw [sinCircle_apply, AddCircle.fourier_coe_two_pi, Int.cast_natCast,
    ← ofReal_natCast, ← ofReal_mul, exp_ofReal_mul_I_im]

/-- `cosCircle 0` is the constant function `1`. -/
@[simp]
theorem cosCircle_zero : cosCircle 0 = 1 := by
  ext x
  simp [cosCircle_apply]

/-- `sinCircle 0` is the zero function. -/
@[simp]
theorem sinCircle_zero : sinCircle 0 = 0 := by
  ext x
  simp [sinCircle_apply]

/-- `cos kθ` is a trigonometric polynomial of degree at most `n` when `k ≤ n`. -/
theorem cosCircle_mem_trigPolyDegLE {k n : ℕ} (hk : k ≤ n) : cosCircle k ∈ trigPolyDegLE n :=
  Submodule.subset_span (Or.inl ⟨k, hk, rfl⟩)

/-- `sin kθ` is a trigonometric polynomial of degree at most `n` when `k ≤ n`. -/
theorem sinCircle_mem_trigPolyDegLE {k n : ℕ} (hk : k ≤ n) : sinCircle k ∈ trigPolyDegLE n :=
  Submodule.subset_span (Or.inr ⟨k, hk, rfl⟩)

/-- The trigonometric polynomials of degree at most `n` grow with `n`. -/
theorem trigPolyDegLE_mono : Monotone trigPolyDegLE := fun _ _ h ↦
  Submodule.span_mono (union_subset_union (image_mono (Iic_subset_Iic.2 h))
    (image_mono (Iic_subset_Iic.2 h)))

/-- The trigonometric polynomials of degree at most `n` form a finite-dimensional space. -/
instance (n : ℕ) : FiniteDimensional ℝ (trigPolyDegLE n) :=
  FiniteDimensional.span_of_finite ℝ (((finite_Iic n).image _).union ((finite_Iic n).image _))

/-- Membership in the circle span is equivalent to a real coefficient expansion on ℝ. -/
theorem mem_trigPolyDegLE_iff {n : ℕ} {f : C(AddCircle (2 * π), ℝ)} :
    f ∈ trigPolyDegLE n ↔ ∃ a b : ℕ → ℝ, ∀ θ : ℝ, f θ = trigPoly n a b θ := by
  have hr : Iic n = (Finset.range (n + 1) : Set ℕ) := by
    ext k
    simp
  rw [trigPolyDegLE_def, hr, Submodule.span_union, Submodule.mem_sup]
  simp_rw [Submodule.mem_span_image_finset_iff_exists_fun']
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact ⟨a, b, fun θ ↦ by simp [trigPoly_def, Finset.sum_add_distrib, _root_.sum_apply]⟩
  · rintro ⟨a, b, h⟩
    refine ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, ?_⟩
    ext x
    obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective x
    simpa [trigPoly_def, Finset.sum_add_distrib, _root_.sum_apply] using (h θ).symm

/-! ### Trigonometric polynomials as polynomials in `e^{iθ}` -/

/-- With `z = e^{iθ}` and `k ≤ n`: `cos kθ · zⁿ = (z^{n+k} + z^{n-k}) / 2`. -/
private theorem ofReal_cosCircle_mul_pow {k n : ℕ} (hk : k ≤ n) (x : AddCircle (2 * π)) :
    (cosCircle k x : ℂ) * (toCircle x : ℂ) ^ n =
      ((toCircle x : ℂ) ^ (n + k) + (toCircle x : ℂ) ^ (n - k)) / 2 := by
  rw [cosCircle_apply, re_eq_add_conj, div_mul_eq_mul_div, add_mul,
    fourier_mul_toCircle_pow, conj_fourier_mul_toCircle_pow hk]

/-- With `z = e^{iθ}` and `k ≤ n`: `sin kθ · zⁿ = (z^{n+k} - z^{n-k}) / (2i)`. -/
private theorem ofReal_sinCircle_mul_pow {k n : ℕ} (hk : k ≤ n) (x : AddCircle (2 * π)) :
    (sinCircle k x : ℂ) * (toCircle x : ℂ) ^ n =
      ((toCircle x : ℂ) ^ (n + k) - (toCircle x : ℂ) ^ (n - k)) / (2 * I) := by
  rw [sinCircle_apply, im_eq_sub_conj, div_mul_eq_mul_div, sub_mul,
    fourier_mul_toCircle_pow, conj_fourier_mul_toCircle_pow hk]

/-- A trigonometric polynomial `t` of degree at most `n` is `z⁻ⁿ P(z)`, `z = e^{iθ}`, for a
complex polynomial `P` of degree at most `2n`. -/
theorem exists_eval_eq_of_mem_trigPolyDegLE {n : ℕ} {f : C(AddCircle (2 * π), ℝ)}
    (hf : f ∈ trigPolyDegLE n) :
    ∃ P ∈ degreeLE ℂ (2 * n : ℕ),
      ∀ x, (f x : ℂ) * (toCircle x : ℂ) ^ n = P.eval (toCircle x : ℂ) := by
  have hX {m : ℕ} (hm : m ≤ 2 * n) : (X ^ m : ℂ[X]) ∈ degreeLE ℂ (2 * n : ℕ) :=
    mem_degreeLE.2 ((degree_X_pow_le m).trans (by exact_mod_cast hm))
  induction hf using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · refine ⟨(2⁻¹ : ℂ) • (X ^ (n + k) + X ^ (n - k)),
        Submodule.smul_mem _ _ (add_mem (hX (by grind)) (hX (by grind))), fun x ↦ ?_⟩
      rw [ofReal_cosCircle_mul_pow hk]
      simp only [eval_smul, eval_add, eval_pow, eval_X, smul_eq_mul]
      ring
    · refine ⟨(2 * I)⁻¹ • (X ^ (n + k) - X ^ (n - k)),
        Submodule.smul_mem _ _ (sub_mem (hX (by grind)) (hX (by grind))), fun x ↦ ?_⟩
      rw [ofReal_sinCircle_mul_pow hk]
      simp only [eval_smul, eval_sub, eval_pow, eval_X, smul_eq_mul]
      ring
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨P, hP, hfP⟩ := hf
    obtain ⟨Q, hQ, hgQ⟩ := hg
    exact ⟨P + Q, add_mem hP hQ, fun x ↦ by simp [add_mul, hfP, hgQ]⟩
  | smul c f _ hf =>
    obtain ⟨P, hP, hfP⟩ := hf
    exact ⟨(c : ℂ) • P, Submodule.smul_mem _ _ hP, fun x ↦ by simp [mul_assoc, hfP]⟩

/-- `cos (n + 1)θ` and `sin (n + 1)θ` are linearly independent modulo the trigonometric
polynomials of degree at most `n`. -/
private theorem eq_zero_of_add_smul_cosCircle_add_smul_sinCircle_eq_zero {n : ℕ}
    {f : C(AddCircle (2 * π), ℝ)} (hf : f ∈ trigPolyDegLE n) {a b : ℝ}
    (h : f + a • cosCircle (n + 1) + b • sinCircle (n + 1) = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨P, hP, hfP⟩ := exists_eval_eq_of_mem_trigPolyDegLE hf
  -- Multiplied by `z^{n+1}`, the relation becomes a polynomial identity in `z = e^{iθ}`.
  set Q : ℂ[X] := X * P + C (a / 2 + b / (2 * I)) * X ^ (2 * n + 2) + C (a / 2 - b / (2 * I))
  have hQ : Q = 0 := by
    have hinj : Function.Injective fun x : AddCircle (2 * π) ↦ (toCircle x : ℂ) :=
      Circle.coe_injective.comp (injective_toCircle two_pi_pos.ne')
    refine eq_zero_of_infinite_isRoot Q (Set.infinite_of_injective_forall_mem hinj fun x ↦ ?_)
    have hfx : (f x : ℂ) + a * cosCircle (n + 1) x + b * sinCircle (n + 1) x = 0 := by
      exact_mod_cast DFunLike.congr_fun h x
    have hcos := ofReal_cosCircle_mul_pow (le_refl (n + 1)) x
    have hsin := ofReal_sinCircle_mul_pow (le_refl (n + 1)) x
    rw [Nat.sub_self, pow_zero] at hcos hsin
    simp only [mem_ofPred_eq, IsRoot.def, eval_add, eval_mul, eval_X, eval_C, eval_pow, Q]
    linear_combination (toCircle x : ℂ) ^ (n + 1) * hfx - (toCircle x : ℂ) * hfP x - a * hcos -
      b * hsin
  have hP1 : P.coeff (2 * n + 1) = 0 :=
    coeff_eq_zero_of_degree_lt ((mem_degreeLE.1 hP).trans_lt (by exact_mod_cast by omega))
  have h0 : (a / 2 - b / (2 * I) : ℂ) = 0 := by
    simpa [Q] using congrArg (fun p : ℂ[X] ↦ p.coeff 0) hQ
  have h2 : (a / 2 + b / (2 * I) : ℂ) = 0 := by
    simpa [Q, hP1, coeff_C_mul, -map_add] using
      congrArg (fun p : ℂ[X] ↦ p.coeff (2 * n + 1 + 1)) hQ
  have ha : (a : ℂ) = 0 := by linear_combination h0 + h2
  have hb : (b : ℂ) / I = 0 := by linear_combination h2 - h0
  exact ⟨by exact_mod_cast ha, by simpa [I_ne_zero] using hb⟩

/-- The trigonometric polynomials of degree at most `n` have dimension at least `2n + 1`. -/
private theorem le_finrank_trigPolyDegLE (n : ℕ) : 2 * n + 1 ≤ finrank ℝ (trigPolyDegLE n) := by
  induction n with
  | zero =>
    refine Submodule.one_le_finrank_iff.2 fun h ↦ ?_
    have h1 := cosCircle_mem_trigPolyDegLE (le_refl 0)
    rw [h, Submodule.mem_bot, cosCircle_zero] at h1
    exact one_ne_zero h1
  | succ n ih =>
    set V := trigPolyDegLE n
    set W := V ⊔ ℝ ∙ cosCircle (n + 1)
    have h1 : V < W := Submodule.lt_sup_iff_notMem.2 fun h ↦ by
      simpa using (eq_zero_of_add_smul_cosCircle_add_smul_sinCircle_eq_zero (neg_mem h)
        (a := 1) (b := 0) (by simp)).1
    have h2 : W < W ⊔ ℝ ∙ sinCircle (n + 1) := Submodule.lt_sup_iff_notMem.2 fun h ↦ by
      obtain ⟨g, hg, c, hc, hgc⟩ := Submodule.mem_sup.1 h
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hc
      simpa using (eq_zero_of_add_smul_cosCircle_add_smul_sinCircle_eq_zero (neg_mem hg)
        (a := -t) (b := 1) (by rw [← hgc]; module)).2
    have h3 : W ⊔ ℝ ∙ sinCircle (n + 1) ≤ trigPolyDegLE (n + 1) :=
      sup_le (sup_le (trigPolyDegLE_mono n.le_succ)
        ((Submodule.span_singleton_le_iff_mem _ _).2 (cosCircle_mem_trigPolyDegLE le_rfl)))
        ((Submodule.span_singleton_le_iff_mem _ _).2 (sinCircle_mem_trigPolyDegLE le_rfl))
    have := Submodule.finrank_lt_finrank_of_lt h1
    have := Submodule.finrank_lt_finrank_of_lt h2
    have := Submodule.finrank_mono h3
    omega

/-- **Trigonometric polynomials form a Haar space.** The real trigonometric polynomials of degree
at most `n` on the circle have dimension `2n + 1` and form a Haar space of dimension `2n + 1`: no
nonzero one vanishes at `2n + 1` distinct points. -/
theorem isHaarSpace_trigPolyDegLE (n : ℕ) :
    finrank ℝ (trigPolyDegLE n) = 2 * n + 1 ∧ IsHaarSpace (trigPolyDegLE n) (2 * n + 1) := by
  have hle := le_finrank_trigPolyDegLE n
  have hH : IsHaarSpace (trigPolyDegLE n) (2 * n + 1) := by
    refine (isHaarSpace_iff_forall_eq_zero _ hle).2 fun v x hx hv ↦ ?_
    obtain ⟨P, hP, hvP⟩ := exists_eval_eq_of_mem_trigPolyDegLE v.property
    -- `P` has degree at most `2n` and vanishes at the `2n + 1` distinct points `e^{i x_j}`.
    have hP0 : P = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
      (f := fun i ↦ (toCircle (x i) : ℂ))
      (Circle.coe_injective.comp ((injective_toCircle two_pi_pos.ne').comp hx))
      (fun i ↦ by simp [← hvP, hv i])
      (by simpa [Nat.lt_succ_iff] using natDegree_le_iff_degree_le.2 (mem_degreeLE.1 hP))
    refine Subtype.ext (ContinuousMap.ext fun y ↦ ?_)
    simpa [hP0, Circle.coe_ne_zero] using hvP y
  obtain ⟨x, hx⟩ := exists_injective_of_le_finrank hle
  exact ⟨hH.finrank_eq hx, hH⟩

/-- **Unique best trigonometric approximation.** Every continuous `2π`-periodic function has
exactly one best uniform approximation among the real trigonometric polynomials of degree at most
`n`. -/
theorem existsUnique_bestApprox_trigPolyDegLE (n : ℕ) (g : C(AddCircle (2 * π), ℝ)) :
    ∃! t : trigPolyDegLE n,
      ‖g - (t : C(AddCircle (2 * π), ℝ))‖ =
        Metric.infDist g (trigPolyDegLE n : Set C(AddCircle (2 * π), ℝ)) :=
  (isHaarSpace_trigPolyDegLE n).2.existsUnique_norm_sub_eq_infDist
    (isHaarSpace_trigPolyDegLE n).1.ge g

end TauCeti
