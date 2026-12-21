/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.Hyperbolic.Complex
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Analysis.MvPolynomial.Hyperbolic.Garding
import TauCeti.Analysis.MvPolynomial.L1Norm
import TauCeti.Topology.Algebra.MvPolynomial.DirectionalOrder

/-!
# Strictly hyperbolic polynomials

A complex polynomial `P_m`, homogeneous of degree `m`, is *strictly hyperbolic with respect to*
the real direction `θ` (`MvPolynomial.IsStrictlyHyperbolicWrt`) if `P_m(θ) ≠ 0` and, for every
real `ξ` not parallel to `θ`, the restriction `s ↦ P_m(ξ + sθ)` has `m` distinct real roots. For
`ξ` parallel to `θ` the restriction is `P_m(θ) (s + a)^m`, so the roots cannot be distinct there
when `m ≥ 2`. The wave polynomial `-ξ₀² + |ξ'|²` is strictly hyperbolic with respect to
`(1, 0, …, 0)`, with roots `-ξ₀ ± |ξ'|` (`MvPolynomial.isStrictlyHyperbolicWrt_wave`).

A strictly hyperbolic polynomial is hyperbolic
(`MvPolynomial.IsStrictlyHyperbolicWrt.isHyperbolicWrt`), and, unlike general hyperbolic
polynomials, it stays hyperbolic under every perturbation of lower degree: `P_m + Q` is
hyperbolic with respect to `θ` whenever `Q` has total degree less than `m`
(`MvPolynomial.IsStrictlyHyperbolicWrt.isHyperbolicWrt_add`). For instance the symbols of the
damped wave and Klein–Gordon operators are hyperbolic. Strictness cannot be dropped: `-ξ₀²` is
hyperbolic with respect to `(1, 0)`, but `-ξ₀² + iξ₁`, the symbol of `∂ₜ² + ∂ₓ`, is not
(`MvPolynomial.not_isHyperbolicWrt_neg_X_sq_add_I_mul_X`).

The proof rests on the lower bound
`|P_m(ξ + iτθ)| ≥ κ |τ| max(|ξ|, |τ|)^(m - 1)` for real `ξ` and `τ`
(`MvPolynomial.IsStrictlyHyperbolicWrt.exists_pos_mul_le_norm_eval`), which beats the bound
`|Q(ξ + iτθ)| ≤ C max(|ξ|, |τ|)^(m - 1)` once `|τ|` is large. By homogeneity it suffices to prove
the lower bound on the unit sphere of `(ξ, τ)`. Write `P_m = P_m(θ) p` with `p` real
(`MvPolynomial.IsHyperbolicWrt.exists_isHyperbolic`). Expanding `p(ξ + iτθ)` in Taylor
coefficients along `θ` gives `Im p(ξ + iτθ) = τ R(ξ, τ)` with `R` continuous and `R(ξ, 0)` the
directional derivative `D_θ p(ξ)`. So `|p(ξ + iτθ)| ≥ |τ| max(|p(ξ + iτθ)|, |R(ξ, τ)|)` on the
sphere, and the maximum is positive there: for `τ ≠ 0` the roots of `p` along `θ` are real, and
for `τ = 0` a common zero of `p` and `D_θ p` at `ξ` would be a double root of `s ↦ p(ξ + sθ)`.

## Main definitions

* `MvPolynomial.IsStrictlyHyperbolicWrt P m θ`: the homogeneous polynomial `P` of degree `m` is
  strictly hyperbolic with respect to `θ`.

## Main results

* `MvPolynomial.IsStrictlyHyperbolicWrt.im_eq_zero_of_eval_eq_zero`: the roots of
  `z ↦ P(ξ + zθ)` are real.
* `MvPolynomial.IsStrictlyHyperbolicWrt.isHyperbolicWrt`: a strictly hyperbolic polynomial is
  hyperbolic.
* `MvPolynomial.IsStrictlyHyperbolicWrt.exists_pos_mul_le_norm_eval`: the lower bound
  `|P(ξ + iτθ)| ≥ κ |τ| max(|ξ|, |τ|)^(m - 1)`.
* `MvPolynomial.IsStrictlyHyperbolicWrt.isHyperbolicWrt_add`: `P + Q` is hyperbolic for every
  `Q` of total degree less than `m`.
* `MvPolynomial.isStrictlyHyperbolicWrt_wave`: the wave polynomial is strictly hyperbolic.
* `MvPolynomial.not_isHyperbolicWrt_neg_X_sq_add_I_mul_X`: `-ξ₀² + iξ₁` is not hyperbolic.

## References

* L. Gårding, *Linear hyperbolic partial differential equations with constant coefficients*,
  Acta Math. 85 (1951), 1–62.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators II*, Springer, 1983,
  Chapter 12.
-/

public section

open Complex

namespace MvPolynomial

variable {ι : Type*}

/-- A complex polynomial `P`, homogeneous of degree `m`, is *strictly hyperbolic with respect to*
the real direction `θ` if `P(θ) ≠ 0` and, for every real `ξ` not parallel to `θ`, the restriction
`s ↦ P(ξ + sθ)` has `m` distinct real roots. -/
structure IsStrictlyHyperbolicWrt (P : MvPolynomial ι ℂ) (m : ℕ) (θ : ι → ℝ) : Prop where
  /-- A strictly hyperbolic polynomial is homogeneous. -/
  isHomogeneous : P.IsHomogeneous m
  /-- A strictly hyperbolic polynomial does not vanish at its direction. -/
  eval_ne_zero : eval (fun i ↦ (θ i : ℂ)) P ≠ 0
  /-- Along the line through a point `ξ` not parallel to `θ`, in the direction `θ`, a strictly
  hyperbolic polynomial of degree `m` has `m` distinct real roots. -/
  exists_card_eq (ξ : ι → ℝ) (hξ : ∀ a : ℝ, ξ ≠ a • θ) :
    ∃ s : Finset ℝ, s.card = m ∧ ∀ t ∈ s, eval (fun i ↦ (ξ i : ℂ) + t * θ i) P = 0

namespace IsStrictlyHyperbolicWrt

variable {P : MvPolynomial ι ℂ} {m : ℕ} {θ : ι → ℝ}

/-- A strictly hyperbolic polynomial is nonzero. -/
theorem ne_zero (hP : IsStrictlyHyperbolicWrt P m θ) : P ≠ 0 := by
  rintro rfl
  exact hP.eval_ne_zero (by simp)

/-- A strictly hyperbolic polynomial of degree `m` has total degree `m`. -/
theorem totalDegree_eq (hP : IsStrictlyHyperbolicWrt P m θ) : P.totalDegree = m :=
  hP.isHomogeneous.totalDegree hP.ne_zero

/-- For a strictly hyperbolic polynomial `P` and real `ξ`, the roots of `z ↦ P(ξ + zθ)` are
real. -/
theorem im_eq_zero_of_eval_eq_zero (hP : IsStrictlyHyperbolicWrt P m θ) (ξ : ι → ℝ) {z : ℂ}
    (hz : eval (fun i ↦ (ξ i : ℂ) + z * θ i) P = 0) : z.im = 0 := by
  by_cases hξ : ∃ a : ℝ, ξ = a • θ
  · -- On the line through `0` in the direction `θ`, `P((a + z)θ) = (a + z)^m P(θ)`.
    obtain ⟨a, rfl⟩ := hξ
    have hpt : (fun i ↦ (((a • θ) i : ℝ) : ℂ) + z * θ i) = ((a : ℂ) + z) • fun i ↦ (θ i : ℂ) := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, ofReal_mul]
      ring
    rw [hpt, hP.isHomogeneous.eval_smul, mul_eq_zero, or_iff_left hP.eval_ne_zero] at hz
    have h := congrArg Complex.im (pow_eq_zero_iff'.1 hz).1
    simpa using h
  · -- Off that line, the `m` distinct real roots are all the roots of the restriction.
    simp only [not_exists] at hξ
    obtain ⟨s, hcard, hs⟩ := hP.exists_card_eq ξ hξ
    set L := aeval (fun i ↦ Polynomial.C (ξ i : ℂ) + Polynomial.C (θ i : ℂ) * Polynomial.X) P
    have hL : L ≠ 0 :=
      aeval_C_add_C_mul_X_ne_zero_of_isHomogeneous hP.isHomogeneous _ hP.eval_ne_zero
    have hdeg : L.natDegree = m :=
      natDegree_aeval_C_add_C_mul_X_of_isHomogeneous hP.isHomogeneous _ hP.eval_ne_zero
    have heq := Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero (p := L)
      (S := s.map ⟨((↑) : ℝ → ℂ), ofReal_injective⟩) (fun w hw ↦ by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 hw
        rw [eval_aeval_C_add_C_mul_X]
        exact hs t ht) (by rw [Finset.card_map, hcard, hdeg]) hL
    have hz' : z ∈ L.roots := by
      rw [Polynomial.mem_roots hL, Polynomial.IsRoot, eval_aeval_C_add_C_mul_X]
      exact hz
    rw [heq, Finset.mem_val, Finset.mem_map] at hz'
    obtain ⟨t, -, rfl⟩ := hz'
    exact ofReal_im t

/-- **A strictly hyperbolic polynomial is hyperbolic**, with `τ₀ = 0`. -/
theorem isHyperbolicWrt (hP : IsStrictlyHyperbolicWrt P m θ) : IsHyperbolicWrt P θ where
  eval_homogeneousComponent_ne_zero := by
    rw [hP.totalDegree_eq, homogeneousComponent_eq_self hP.isHomogeneous]
    exact hP.eval_ne_zero
  exists_eval_ne_zero := ⟨0, fun ξ τ hτ h ↦ by
    have := hP.im_eq_zero_of_eval_eq_zero ξ h
    simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero] at this
    linarith⟩

end IsStrictlyHyperbolicWrt

section Real

variable {p : MvPolynomial ι ℝ} {m : ℕ} {θ : ι → ℝ}

/-- If the real polynomial `p`, homogeneous of degree `m` with `p(θ) ≠ 0`, has `m` distinct real
roots on every line in the direction `θ` other than `ℝθ`, then a zero `ξ ∉ ℝθ` of `p` is a simple
root of `s ↦ p(ξ + sθ)`: the restriction has nonzero coefficient in degree `1`. -/
private theorem coeff_one_aeval_ne_zero (hp : p.IsHomogeneous m) (hθ : eval θ p ≠ 0)
    (hs : ∀ ξ : ι → ℝ, (∀ a : ℝ, ξ ≠ a • θ) →
      ∃ s : Finset ℝ, s.card = m ∧ ∀ t ∈ s, eval (ξ + t • θ) p = 0)
    {ξ : ι → ℝ} (hξ : ∀ a : ℝ, ξ ≠ a • θ) (h0 : eval ξ p = 0) :
    (aeval (fun i ↦ Polynomial.C (ξ i) + Polynomial.C (θ i) * Polynomial.X) p).coeff 1 ≠ 0 := by
  intro h1
  set L := aeval (fun i ↦ Polynomial.C (ξ i) + Polynomial.C (θ i) * Polynomial.X) p
  have hL : L ≠ 0 := aeval_C_add_C_mul_X_ne_zero_of_isHomogeneous hp ξ hθ
  have hdeg : L.natDegree = m := natDegree_aeval_C_add_C_mul_X_of_isHomogeneous hp ξ hθ
  obtain ⟨s, hcard, hs⟩ := hs ξ hξ
  -- The `m` distinct roots are all the roots of `L`, so every root of `L` is simple ...
  have heq := Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero (p := L) (S := s)
    (fun t ht ↦ by rw [eval_aeval_C_add_C_mul_X]; exact hs t ht) (by rw [hcard, hdeg]) hL
  have hcount := Multiset.nodup_iff_count_le_one.1 (heq ▸ s.nodup : L.roots.Nodup) 0
  -- ... but `0` is a double root.
  have h2 : 2 ≤ L.rootMultiplicity 0 := by
    rw [Polynomial.le_rootMultiplicity_iff hL, map_zero, sub_zero, Polynomial.X_pow_dvd_iff]
    intro d hd
    interval_cases d
    · rw [Polynomial.coeff_zero_eq_eval_zero, eval_aeval_C_add_C_mul_X, zero_smul, add_zero]
      exact h0
    · exact h1
  rw [Polynomial.count_roots] at hcount
  omega

/-- For a real polynomial `p`, `Im p(ξ + iτθ) = τ R(ξ, τ)` for a continuous `R` whose value
`R(ξ, 0)` is the coefficient of `s` in `s ↦ p(ξ + sθ)`: expand `p(ξ + iτθ)` in the coefficients of
`s ↦ p(ξ + sθ)`, which are real and continuous in `ξ`. -/
private theorem exists_continuous_im_eval_map_eq_mul (p : MvPolynomial ι ℝ) (θ : ι → ℝ) :
    ∃ R : (ι → ℝ) × ℝ → ℝ, Continuous R ∧
      (∀ ξ, R (ξ, 0) =
        (aeval (fun i ↦ Polynomial.C (ξ i) + Polynomial.C (θ i) * Polynomial.X) p).coeff 1) ∧
      ∀ x : (ι → ℝ) × ℝ,
        (eval (fun i ↦ (x.1 i : ℂ) + x.2 * I * θ i) (p.map ofRealHom)).im = x.2 * R x := by
  set N := p.totalDegree
  -- `a k ξ` is the `k`-th coefficient of `s ↦ p(ξ + sθ)`.
  obtain ⟨a, ha⟩ : ∃ a : ℕ → (ι → ℝ) → ℝ, ∀ k ξ,
      (aeval (fun i ↦ Polynomial.C (ξ i) + Polynomial.C (θ i) * Polynomial.X) p).coeff k =
        a k ξ := ⟨_, fun _ _ ↦ rfl⟩
  have hac (k : ℕ) : Continuous (a k) :=
    ((continuous_coeff_aeval_C_add_C_mul_X p k).comp
      (continuous_id.prodMk continuous_const)).congr fun ξ ↦ ha k ξ
  refine ⟨fun x ↦ ∑ k ∈ Finset.range (N + 1), a (k + 1) x.1 * ((x.2 * I) ^ k).re,
    continuous_finsetSum _ fun k _ ↦ ((hac _).comp continuous_fst).mul (by fun_prop),
    fun ξ ↦ ?_, fun x ↦ ?_⟩
  · beta_reduce
    rw [Finset.sum_eq_single_of_mem 0 (by simp) fun k _ hk ↦ by simp [zero_pow hk], ha]
    simp
  -- `p(ξ + iτθ) = ∑ₖ aₖ(ξ) (iτ)^k`; the `k`-th term has imaginary part `τ aₖ(ξ) Re (iτ)^(k-1)`.
  have hpt : (fun i ↦ (x.1 i : ℂ) + x.2 * I * θ i) =
      ofRealHom ∘ x.1 + ((x.2 : ℂ) * I) • ofRealHom ∘ θ := by
    funext i
    simp
  have hdeg : (aeval (fun i ↦ Polynomial.C (x.1 i) + Polynomial.C (θ i) * Polynomial.X)
      p).natDegree ≤ N := by
    simpa [aeval_def, Polynomial.algebraMap_eq] using
      natDegree_eval₂_C_add_C_mul_X_le p (RingHom.id ℝ) x.1 θ
  rw [hpt, ← eval_map_aeval_C_add_C_mul_X, Polynomial.eval_eq_sum_range' (n := N + 2)
    (by rw [Polynomial.natDegree_map]; omega), Finset.sum_range_succ', add_im, im_sum,
    Finset.mul_sum]
  simp only [Polynomial.coeff_map, ha, ofRealHom_eq_coe, pow_zero, mul_one, ofReal_im, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [im_ofReal_mul, pow_succ, mul_im]
  simp
  ring

variable [Fintype ι]

/-- By homogeneity, a bound `κ |τ| ≤ |p(ξ + iτθ)|` on the unit sphere of `(ξ, τ)`, for `p`
homogeneous of degree `m ≥ 1`, gives `κ |τ| max(|ξ|, |τ|)^(m - 1) ≤ |p(ξ + iτθ)|` everywhere. -/
private theorem mul_le_norm_eval_map_of_forall_mem_sphere (hp : p.IsHomogeneous m) (hm : m ≠ 0)
    {κ : ℝ} (h : ∀ x ∈ Metric.sphere (0 : (ι → ℝ) × ℝ) 1,
      κ * |x.2| ≤ ‖eval (fun i ↦ (x.1 i : ℂ) + x.2 * I * θ i) (p.map ofRealHom)‖)
    (ξ : ι → ℝ) (τ : ℝ) :
    κ * |τ| * max ‖ξ‖ |τ| ^ (m - 1) ≤
      ‖eval (fun i ↦ (ξ i : ℂ) + τ * I * θ i) (p.map ofRealHom)‖ := by
  set r := max ‖ξ‖ |τ|
  rcases (show 0 ≤ r by positivity).eq_or_lt with hr | hr
  · rw [abs_nonpos_iff.1 ((le_max_right ‖ξ‖ |τ|).trans_eq hr.symm)]
    simp
  -- `(ξ, τ) = r • y` with `y` on the unit sphere, and `p(ξ + iτθ) = r^m p(y₁ + i y₂ θ)`.
  have hy := h (r⁻¹ • ξ, r⁻¹ * τ) <| by
    simp only [mem_sphere_iff_norm, sub_zero, Prod.norm_def, norm_smul, norm_inv,
      Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hr,
      ← mul_max_of_nonneg _ _ (inv_nonneg.2 hr.le)]
    exact inv_mul_cancel₀ hr.ne'
  have hpt : (fun i ↦ (ξ i : ℂ) + τ * I * θ i) =
      (r : ℂ) • fun i ↦ (((r⁻¹ • ξ) i : ℝ) : ℂ) + ((r⁻¹ * τ : ℝ) : ℂ) * I * θ i := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, ofReal_mul, ofReal_inv]
    field_simp
  have hrm : r ^ m = r * r ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hm)]
  rw [hpt, (hp.map ofRealHom).eval_smul, norm_mul, norm_pow, norm_real,
    Real.norm_of_nonneg hr.le]
  calc κ * |τ| * r ^ (m - 1) = r ^ m * (κ * |r⁻¹ * τ|) := by
        rw [hrm, abs_mul, abs_inv, abs_of_pos hr]
        field_simp
    _ ≤ _ := by gcongr

/-- The lower bound `|p(ξ + iτθ)| ≥ κ |τ| max(|ξ|, |τ|)^(m - 1)` for a real hyperbolic polynomial
`p` of degree `m ≥ 1` with `m` distinct real roots on every line in the direction `θ` other than
`ℝθ`. -/
private theorem exists_pos_mul_le_norm_eval_map (hp : IsHyperbolic p m θ) (hm : m ≠ 0)
    (hs : ∀ ξ : ι → ℝ, (∀ a : ℝ, ξ ≠ a • θ) →
      ∃ s : Finset ℝ, s.card = m ∧ ∀ t ∈ s, eval (ξ + t • θ) p = 0) :
    ∃ κ > 0, ∀ (ξ : ι → ℝ) (τ : ℝ), κ * |τ| * max ‖ξ‖ |τ| ^ (m - 1) ≤
      ‖eval (fun i ↦ (ξ i : ℂ) + τ * I * θ i) (p.map ofRealHom)‖ := by
  obtain ⟨R, hRc, hR0, hIm⟩ := exists_continuous_im_eval_map_eq_mul p θ
  obtain ⟨φ, hφ_def⟩ : ∃ φ : (ι → ℝ) × ℝ → ℂ, ∀ x,
      φ x = eval (fun i ↦ (x.1 i : ℂ) + x.2 * I * θ i) (p.map ofRealHom) := ⟨_, fun _ ↦ rfl⟩
  have hφc : Continuous φ := ((continuous_eval _).comp (continuous_pi fun i ↦ by fun_prop)).congr
    fun x ↦ (hφ_def x).symm
  -- `|φ x| ≥ |x.2| max(|φ x|, |R x|)` when `|x.2| ≤ 1`, since `|φ x| ≥ |Im φ x| = |x.2| |R x|`.
  have hG (x : (ι → ℝ) × ℝ) (hx : |x.2| ≤ 1) : |x.2| * max ‖φ x‖ |R x| ≤ ‖φ x‖ := by
    rw [mul_max_of_nonneg _ _ (abs_nonneg _)]
    refine max_le (mul_le_of_le_one_left (norm_nonneg _) hx) ?_
    rw [← abs_mul, ← hIm, ← hφ_def]
    exact abs_im_le_norm _
  -- `max(|φ|, |R|)` is positive on the unit sphere.
  have hGpos : ∀ x ∈ Metric.sphere (0 : (ι → ℝ) × ℝ) 1, 0 < max ‖φ x‖ |R x| := by
    rintro ⟨ξ, τ⟩ hx
    have hx' : max ‖ξ‖ |τ| = 1 := by simpa [Prod.norm_def] using hx
    by_contra hG0
    have hφ0 : φ (ξ, τ) = 0 := norm_le_zero_iff.1 ((le_max_left _ _).trans (not_lt.1 hG0))
    have hR0' : R (ξ, τ) = 0 := abs_nonpos_iff.1 ((le_max_right _ _).trans (not_lt.1 hG0))
    rw [hφ_def] at hφ0
    by_cases hτ : τ = 0
    · -- At `τ = 0`, `ξ` would be a zero of `p` and a multiple root of `s ↦ p(ξ + sθ)`.
      subst hτ
      have hξ0 : eval ξ p = 0 := by
        rw [← ofReal_eq_zero, ← eval_map_ofReal]
        simpa using hφ0
      refine coeff_one_aeval_ne_zero hp.isHomogeneous hp.eval_pos.ne' hs (fun b hb ↦ ?_) hξ0
        (by rw [← hR0, hR0'])
      subst hb
      rw [hp.isHomogeneous.eval_smul, mul_eq_zero, or_iff_left hp.eval_pos.ne'] at hξ0
      simp [(pow_eq_zero_iff'.1 hξ0).1] at hx'
    · -- For `τ ≠ 0`, `p` has no zero `ξ + iτθ`.
      refine hp.eval_map_ofReal_add_smul_ne_zero ξ (t := τ * I) (by simpa using hτ) ?_
      rw [← hφ0]
      congr 1
  obtain ⟨x₀, hx₀S, hx₀⟩ := (isCompact_sphere (0 : (ι → ℝ) × ℝ) 1).exists_isMinOn
    ⟨(0, 1), by simp⟩ (hφc.norm.max hRc.abs).continuousOn
  refine ⟨_, hGpos x₀ hx₀S, mul_le_norm_eval_map_of_forall_mem_sphere hp.isHomogeneous hm
    fun x hx ↦ ?_⟩
  rw [← hφ_def, mul_comm]
  exact (mul_le_mul_of_nonneg_left (hx₀ hx) (abs_nonneg _)).trans
    (hG x (by simpa [Prod.norm_def] using (norm_snd_le x).trans_eq (mem_sphere_zero_iff_norm.1 hx)))

end Real

namespace IsStrictlyHyperbolicWrt

variable {P : MvPolynomial ι ℂ} {m : ℕ} {θ : ι → ℝ}

/-- **The lower bound for strictly hyperbolic polynomials.** If `P` is strictly hyperbolic of
degree `m ≥ 1` with respect to `θ`, then for some `κ > 0`,
`|P(ξ + iτθ)| ≥ κ |τ| max(|ξ|, |τ|)^(m - 1)` for every real `ξ` and `τ`. -/
theorem exists_pos_mul_le_norm_eval [Fintype ι] (hP : IsStrictlyHyperbolicWrt P m θ) (hm : m ≠ 0) :
    ∃ κ > 0, ∀ (ξ : ι → ℝ) (τ : ℝ), κ * |τ| * max ‖ξ‖ |τ| ^ (m - 1) ≤
      ‖eval (fun i ↦ (ξ i : ℂ) + τ * I * θ i) P‖ := by
  -- Write `P = P(θ) p` with `p` real hyperbolic, and transfer the distinct roots to `p`.
  obtain ⟨p, hp, hPp⟩ := hP.isHyperbolicWrt.exists_isHyperbolic
  rw [hP.totalDegree_eq] at hp hPp
  rw [homogeneousComponent_eq_self hP.isHomogeneous] at hPp
  have hs (ξ : ι → ℝ) (hξ : ∀ a : ℝ, ξ ≠ a • θ) :
      ∃ s : Finset ℝ, s.card = m ∧ ∀ t ∈ s, eval (ξ + t • θ) p = 0 := by
    obtain ⟨s, hcard, hs⟩ := hP.exists_card_eq ξ hξ
    refine ⟨s, hcard, fun t ht ↦ ?_⟩
    have h := hs t ht
    rw [hPp, smul_eval, mul_eq_zero, or_iff_right hP.eval_ne_zero] at h
    rw [← ofReal_eq_zero, ← eval_map_ofReal, ← h]
    refine congrArg (fun x ↦ eval x _) ?_
    funext i
    simp
  obtain ⟨κ, hκ, hb⟩ := exists_pos_mul_le_norm_eval_map hp hm hs
  refine ⟨‖eval (fun i ↦ (θ i : ℂ)) P‖ * κ, mul_pos (norm_pos_iff.2 hP.eval_ne_zero) hκ,
    fun ξ τ ↦ ?_⟩
  have hw : eval (fun i ↦ (ξ i : ℂ) + τ * I * θ i) P = eval (fun i ↦ (θ i : ℂ)) P *
      eval (fun i ↦ (ξ i : ℂ) + τ * I * θ i) (p.map ofRealHom) := by
    conv_lhs => rw [hPp]
    rw [smul_eval]
  rw [hw, norm_mul, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using hb ξ τ) (norm_nonneg _)

/-- **Strict hyperbolicity is stable under lower-order perturbations.** If `P` is strictly
hyperbolic of degree `m` with respect to `θ` and `Q` has total degree less than `m`, then `P + Q`
is hyperbolic with respect to `θ`. -/
theorem isHyperbolicWrt_add [Finite ι] (hP : IsStrictlyHyperbolicWrt P m θ)
    {Q : MvPolynomial ι ℂ} (hQ : Q.totalDegree < m) : IsHyperbolicWrt (P + Q) θ := by
  have := Fintype.ofFinite ι
  have hm : m ≠ 0 := (Nat.zero_le _).trans_lt hQ |>.ne'
  have hdeg : (P + Q).totalDegree = m := by
    rw [totalDegree_add_eq_left_of_totalDegree_lt (hP.totalDegree_eq ▸ hQ), hP.totalDegree_eq]
  refine ⟨?_, ?_⟩
  · rw [hdeg, map_add, homogeneousComponent_eq_self hP.isHomogeneous,
      homogeneousComponent_eq_zero _ _ hQ, add_zero]
    exact hP.eval_ne_zero
  -- `|P(ξ + iτθ)| ≥ κ |τ| r^(m - 1)` beats `|Q(ξ + iτθ)| ≤ C r^(m - 1)`, `r = max(|ξ|, |τ|)`,
  -- once `|τ| > C / κ`.
  obtain ⟨κ, hκ, hb⟩ := hP.exists_pos_mul_le_norm_eval hm
  set C := Q.l1Norm * (1 + ‖θ‖) ^ (m - 1)
  refine ⟨max 1 (C / κ), fun ξ τ hτ h0 ↦ ?_⟩
  set w : ι → ℂ := fun i ↦ (ξ i : ℂ) + τ * I * θ i
  set r := max ‖ξ‖ |τ|
  have hτ1 : 1 < |τ| := by
    rw [abs_of_neg (by linarith [le_max_left 1 (C / κ)])]
    linarith [le_max_left 1 (C / κ)]
  have hτC : C < κ * |τ| := by
    rw [← div_lt_iff₀' hκ]
    rw [abs_of_neg (by linarith [le_max_left 1 (C / κ)])]
    linarith [le_max_right 1 (C / κ)]
  have hr1 : 1 ≤ r := hτ1.le.trans (le_max_right _ _)
  have hw : ‖w‖ ≤ (1 + ‖θ‖) * r := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    calc ‖w i‖ ≤ ‖(ξ i : ℂ)‖ + ‖(τ : ℂ) * I * θ i‖ := norm_add_le _ _
      _ = ‖ξ i‖ + |τ| * ‖θ i‖ := by simp
      _ ≤ r + r * ‖θ‖ := add_le_add ((norm_le_pi_norm ξ i).trans (le_max_left _ _))
          (mul_le_mul (le_max_right _ _) (norm_le_pi_norm θ i) (norm_nonneg _) (by positivity))
      _ = (1 + ‖θ‖) * r := by ring
  have hθr : 1 ≤ (1 + ‖θ‖) * r :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (norm_nonneg _)) hr1
  have hQb : ‖eval w Q‖ ≤ C * r ^ (m - 1) :=
    calc ‖eval w Q‖ ≤ Q.l1Norm * max 1 ‖w‖ ^ Q.totalDegree :=
          norm_eval_le_l1Norm_mul_max_one_pow Q w
      _ ≤ Q.l1Norm * ((1 + ‖θ‖) * r) ^ (m - 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (l1Norm_nonneg Q)
          calc max 1 ‖w‖ ^ Q.totalDegree ≤ ((1 + ‖θ‖) * r) ^ Q.totalDegree :=
                pow_le_pow_left₀ (by positivity) (max_le hθr hw) _
            _ ≤ ((1 + ‖θ‖) * r) ^ (m - 1) := pow_le_pow_right₀ hθr (by omega)
      _ = C * r ^ (m - 1) := by rw [mul_pow, ← mul_assoc]
  rw [eval_add, add_eq_zero_iff_eq_neg] at h0
  have hPQ : ‖eval w P‖ = ‖eval w Q‖ := by rw [h0, norm_neg]
  have := mul_lt_mul_of_pos_right hτC (pow_pos (zero_lt_one.trans_le hr1) (m - 1))
  linarith [hb ξ τ]

end IsStrictlyHyperbolicWrt

/-- **The wave polynomial is strictly hyperbolic.** The symbol `-ξ₀² + |ξ'|²` of the wave
operator `∂ₜ² - Δ` is strictly hyperbolic of degree `2` with respect to `(1, 0, …, 0)`: on the line
through `ξ` its roots are `-ξ₀ ± |ξ'|`, distinct unless `ξ' = 0`. -/
theorem isStrictlyHyperbolicWrt_wave (n : ℕ) :
    IsStrictlyHyperbolicWrt (-X 0 ^ 2 + ∑ j : Fin n, X j.succ ^ 2 : MvPolynomial (Fin (n + 1)) ℂ) 2
      (Pi.single 0 1) where
  isHomogeneous := (isHomogeneous_X_pow _ _).neg.add
    (IsHomogeneous.sum _ _ _ fun j _ ↦ isHomogeneous_X_pow _ _)
  eval_ne_zero := by simp [Pi.single_apply, Fin.succ_ne_zero]
  exists_card_eq ξ hξ := by
    set ρ := √(∑ j : Fin n, ξ j.succ ^ 2)
    have hρ : ρ ≠ 0 := by
      intro h0
      rw [Real.sqrt_eq_zero (by positivity),
        Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at h0
      refine hξ (ξ 0) ?_
      ext i
      cases i using Fin.cases with
      | zero => simp
      | succ j => simpa [Fin.succ_ne_zero] using h0 j (Finset.mem_univ _)
    have hsum : ∑ j : Fin n, (ξ j.succ : ℂ) ^ 2 = (ρ : ℂ) ^ 2 := by
      rw [← ofReal_pow, Real.sq_sqrt (by positivity)]
      push_cast
      rfl
    refine ⟨{-ξ 0 + ρ, -ξ 0 - ρ}, Finset.card_pair fun h ↦ hρ (by linarith), ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro t (rfl | rfl)
    · simp [Pi.single_apply, Fin.succ_ne_zero, hsum]
    · simp [Pi.single_apply, Fin.succ_ne_zero, hsum]
      ring

/-- Strictness cannot be dropped from `MvPolynomial.IsStrictlyHyperbolicWrt.isHyperbolicWrt_add`:
the principal part `-ξ₀²` is hyperbolic with respect to `(1, 0)`, but the symbol `-ξ₀² + iξ₁` of
`∂ₜ² + ∂ₓ` is not, since it vanishes at `(τ, 2τ²) + iτ(1, 0)` for every real `τ`. -/
theorem not_isHyperbolicWrt_neg_X_sq_add_I_mul_X :
    ¬ IsHyperbolicWrt (-X 0 ^ 2 + C I * X 1 : MvPolynomial (Fin 2) ℂ) (Pi.single 0 1) := by
  rintro ⟨-, τ₀, h⟩
  refine h ![-|τ₀| - 1, 2 * (-|τ₀| - 1) ^ 2] (-|τ₀| - 1) (by linarith [le_abs_self τ₀]) ?_
  simp [Pi.single_apply]
  linear_combination -(-((|τ₀| : ℝ) : ℂ) - 1) ^ 2 * I_sq

end MvPolynomial
