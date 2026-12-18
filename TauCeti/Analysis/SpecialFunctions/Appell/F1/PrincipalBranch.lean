/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Appell.Contiguous
public import TauCeti.Analysis.SpecialFunctions.Appell.Continuation
public import TauCeti.Analysis.SpecialFunctions.Appell.F1.EulerIntegral

/-!
# The principal branch of Appell's `F₁`

Euler's integral `Complex.appellF1EulerIntegral a b b' c x y` (DLMF 16.15.1) represents the
regularized Appell series `𝐅₁(α; β, β′; γ; x, y)` on the bidisc, and is analytic in `(x, y)` on
the principal domain `Complex.appellDomain1 = {1 - x ∈ slitPlane, 1 - y ∈ slitPlane}`, but only
where `0 < re α < re γ`. Two contiguous relations of the series (Matsumoto, Remark 3.8.3)
move the parameters towards that region:

* `𝐅₁(α; β, β′; γ) = 𝐅₁(α + 1; β, β′; γ) − β x 𝐅₁(α + 1; β + 1, β′; γ + 1)
    − β′ y 𝐅₁(α + 1; β, β′ + 1; γ + 1)` raises `re α` by one in every term and lowers
  `re (γ − α)` by at most one;
* `𝐅₁(α; β, β′; γ) = γ 𝐅₁(α; β, β′; γ + 1) + α β x 𝐅₁(α + 1; β + 1, β′; γ + 2)
    + α β′ y 𝐅₁(α + 1; β, β′ + 1; γ + 2)` raises `re (γ − α)` by one in every term and does not
  lower `re α`.

Applying the first relation `p` times and then the second `q` times to Euler's integral gives
`Complex.appellF1EulerIntegralShift p q`, defined by structural recursion with fixed counts. For
fixed parameters `(α, γ)` in `Complex.appellF1EulerIntegralShiftRegion p q`, that is
`-p < re α` and `p - q < re (γ - α)`, it is analytic in `(x, y)` on `appellDomain1` and equals
the series on the bidisc. Every pair `(α, γ)` lies in such a region, so the series continues
analytically from the simplex `‖x‖ + ‖y‖ < 1` to `appellDomain1` for all parameters
(`Complex.exists_isAppellContinuation_F1`). The principal branch `Complex.regularizedAppellF1` is
the value of that continuation, unique by `Complex.IsAppellContinuation.eqOn_appellDomain1`, and
`0` off `appellDomain1`; `Complex.appellF1` is `Γ(γ) 𝐅₁`.

## Main definitions

* `Complex.appellF1EulerIntegralShift p q`: Euler's integral continued by `p` shifts in `α` and
  `q` shifts raising `γ − α`.
* `Complex.appellF1EulerIntegralShiftRegion p q`: the region of `(α, γ)` where it continues the
  series.
* `Complex.regularizedAppellF1 a b b' c x y`: the principal branch of `𝐅₁(α; β, β′; γ; x, y)`.
* `Complex.appellF1 a b b' c x y`: the principal branch of `F₁ = Γ(γ) 𝐅₁`.

## Main results

* `Complex.analyticOnNhd_appellF1EulerIntegralShift`: analyticity on `appellDomain1`.
* `Complex.appellF1EulerIntegralShift_eq_regularizedAppellF1Series`: agreement with the series on
  the bidisc.
* `Complex.exists_isAppellContinuation_F1`: existence of the continuation, for all parameters.
* `Complex.isAppellContinuation_regularizedAppellF1`,
  `Complex.IsAppellContinuation.regularizedAppellF1_eq`: `𝐅₁` is a continuation of the series to
  `appellDomain1`, and equals every such continuation there.
* `Complex.regularizedAppellF1_eq_eulerIntegral`: Euler's integral for `0 < re α < re γ` on
  `appellDomain1` (DLMF 16.15.1); `Complex.appellF1_eq_integral`: its classical form with `Γ(γ)`
  in the numerator.
* `Complex.regularizedAppellF1_eq_series`, `Complex.appellF1_eq_appellF1Series`: agreement with the
  series on the bidisc.

## References

* K. Matsumoto, Appell and Lauricella hypergeometric functions, Chapter 3 of T. H. Koornwinder
  and J. V. Stokman (eds.), *Encyclopedia of Special Functions: The Askey–Bateman Project*,
  Vol. II, Cambridge University Press, 2020, Thm. 3.4.1 and Remark 3.8.3.
* NIST *Digital Library of Mathematical Functions*, Release 1.2.8, 16.15.1,
  <https://dlmf.nist.gov/16.15>.
-/

public section

open Set

namespace Complex

/-! ### Euler's integral continued by contiguous shifts -/

/-- Euler's integral for `F₁` continued by contiguous shifts with fixed counts: `p` shifts raising
`α` (each term reads `α + 1`) and `q` shifts raising `γ − α` (each term reads `γ + 1` at `α`, or
`γ + 2` at `α + 1`). For `(α, γ)` in `appellF1EulerIntegralShiftRegion p q` it is analytic in
`(x, y)` on `appellDomain1` and equals the regularized series `𝐅₁` on the bidisc. -/
noncomputable def appellF1EulerIntegralShift : ℕ → ℕ → ℂ → ℂ → ℂ → ℂ → ℂ → ℂ → ℂ
  | 0, 0, a, b, b', c, x, y => appellF1EulerIntegral a b b' c x y
  | 0, q + 1, a, b, b', c, x, y =>
    c * appellF1EulerIntegralShift 0 q a b b' (c + 1) x y +
      a * b * x * appellF1EulerIntegralShift 0 q (a + 1) (b + 1) b' (c + 2) x y +
      a * b' * y * appellF1EulerIntegralShift 0 q (a + 1) b (b' + 1) (c + 2) x y
  | p + 1, q, a, b, b', c, x, y =>
    appellF1EulerIntegralShift p q (a + 1) b b' c x y -
      b * x * appellF1EulerIntegralShift p q (a + 1) (b + 1) b' (c + 1) x y -
      b' * y * appellF1EulerIntegralShift p q (a + 1) b (b' + 1) (c + 1) x y

/-- With no shifts, `appellF1EulerIntegralShift 0 0` is Euler's integral. -/
@[simp]
theorem appellF1EulerIntegralShift_zero_zero (a b b' c x y : ℂ) :
    appellF1EulerIntegralShift 0 0 a b b' c x y = appellF1EulerIntegral a b b' c x y := by
  rw [appellF1EulerIntegralShift]

/-- The shift raising `γ − α`, which defines `appellF1EulerIntegralShift 0 (q + 1)`. -/
theorem appellF1EulerIntegralShift_zero_succ (q : ℕ) (a b b' c x y : ℂ) :
    appellF1EulerIntegralShift 0 (q + 1) a b b' c x y =
      c * appellF1EulerIntegralShift 0 q a b b' (c + 1) x y +
        a * b * x * appellF1EulerIntegralShift 0 q (a + 1) (b + 1) b' (c + 2) x y +
        a * b' * y * appellF1EulerIntegralShift 0 q (a + 1) b (b' + 1) (c + 2) x y := by
  rw [appellF1EulerIntegralShift]

/-- The shift raising `α`, which defines `appellF1EulerIntegralShift (p + 1) q`. -/
theorem appellF1EulerIntegralShift_succ (p q : ℕ) (a b b' c x y : ℂ) :
    appellF1EulerIntegralShift (p + 1) q a b b' c x y =
      appellF1EulerIntegralShift p q (a + 1) b b' c x y -
        b * x * appellF1EulerIntegralShift p q (a + 1) (b + 1) b' (c + 1) x y -
        b' * y * appellF1EulerIntegralShift p q (a + 1) b (b' + 1) (c + 1) x y := by
  rw [appellF1EulerIntegralShift]

/-- The region `-p < re α`, `p - q < re (γ - α)` of parameters `(α, γ)` on which
`appellF1EulerIntegralShift p q` continues the regularized series `𝐅₁`. -/
def appellF1EulerIntegralShiftRegion (p q : ℕ) : Set (ℂ × ℂ) :=
  {s | -(p : ℝ) < s.1.re ∧ (p : ℝ) - q < s.2.re - s.1.re}

/-- Membership in `appellF1EulerIntegralShiftRegion p q`. -/
@[simp]
theorem mem_appellF1EulerIntegralShiftRegion {p q : ℕ} {s : ℂ × ℂ} :
    s ∈ appellF1EulerIntegralShiftRegion p q ↔
      -(p : ℝ) < s.1.re ∧ (p : ℝ) - q < s.2.re - s.1.re :=
  Iff.rfl

/-- With no shifts, the region is the Euler region `0 < re α < re γ`. -/
theorem mem_appellF1EulerIntegralShiftRegion_zero_zero {a c : ℂ} :
    (a, c) ∈ appellF1EulerIntegralShiftRegion 0 0 ↔ 0 < a.re ∧ a.re < c.re := by
  simp only [mem_appellF1EulerIntegralShiftRegion, CharP.cast_eq_zero, neg_zero, sub_zero,
    sub_pos]

/-- Every pair of parameters `(α, γ)` lies in some region `appellF1EulerIntegralShiftRegion p q`. -/
theorem exists_mem_appellF1EulerIntegralShiftRegion (s : ℂ × ℂ) :
    ∃ p q : ℕ, s ∈ appellF1EulerIntegralShiftRegion p q := by
  obtain ⟨p, hp⟩ := exists_nat_gt (-s.1.re)
  obtain ⟨q, hq⟩ := exists_nat_gt ((p : ℝ) - (s.2.re - s.1.re))
  exact ⟨p, q, by linarith, by linarith⟩

/-- The terms of the shift raising `γ − α` read `appellF1EulerIntegralShift p q` at points of its
region. -/
theorem mem_appellF1EulerIntegralShiftRegion_shift_c_sub_a {p q : ℕ} {a c : ℂ}
    (h : (a, c) ∈ appellF1EulerIntegralShiftRegion p (q + 1)) :
    (a, c + 1) ∈ appellF1EulerIntegralShiftRegion p q ∧
      (a + 1, c + 2) ∈ appellF1EulerIntegralShiftRegion p q := by
  obtain ⟨ha, hca⟩ := h
  push_cast at hca
  refine ⟨⟨ha, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [add_re, one_re, re_ofNat] <;> linarith

/-- The terms of the shift raising `α` read `appellF1EulerIntegralShift p q` at points of its
region. -/
theorem mem_appellF1EulerIntegralShiftRegion_shift_a {p q : ℕ} {a c : ℂ}
    (h : (a, c) ∈ appellF1EulerIntegralShiftRegion (p + 1) q) :
    (a + 1, c) ∈ appellF1EulerIntegralShiftRegion p q ∧
      (a + 1, c + 1) ∈ appellF1EulerIntegralShiftRegion p q := by
  obtain ⟨ha, hca⟩ := h
  push_cast at ha hca
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [add_re, one_re] <;> linarith

-- The coordinate projections are analytic; registered locally so that `fun_prop` can prove the
-- analyticity of the polynomial coefficients of the shifts.
attribute [local fun_prop] analyticAt_fst analyticAt_snd

/-- For parameters `(α, γ)` in `appellF1EulerIntegralShiftRegion p q`,
`appellF1EulerIntegralShift p q` is analytic in `(x, y)` on the principal domain
`appellDomain1`. -/
theorem analyticOnNhd_appellF1EulerIntegralShift {p q : ℕ} (b b' : ℂ) {a c : ℂ}
    (h : (a, c) ∈ appellF1EulerIntegralShiftRegion p q) :
    AnalyticOnNhd ℂ (fun z : ℂ × ℂ ↦ appellF1EulerIntegralShift p q a b b' c z.1 z.2)
      appellDomain1 := by
  induction p generalizing q a b b' c with
  | zero =>
    induction q generalizing a b b' c with
    | zero =>
      obtain ⟨ha, hac⟩ := mem_appellF1EulerIntegralShiftRegion_zero_zero.1 h
      simpa only [appellF1EulerIntegralShift_zero_zero] using
        analyticOnNhd_appellF1EulerIntegral b b' ha hac
    | succ q ih =>
      obtain ⟨h₁, h₂⟩ := mem_appellF1EulerIntegralShiftRegion_shift_c_sub_a h
      simp only [appellF1EulerIntegralShift_zero_succ]
      exact ((AnalyticOnNhd.mul (fun _ _ ↦ by fun_prop) (ih b b' h₁)).add
        (AnalyticOnNhd.mul (fun _ _ ↦ by fun_prop) (ih (b + 1) b' h₂))).add
        (AnalyticOnNhd.mul (fun _ _ ↦ by fun_prop) (ih b (b' + 1) h₂))
  | succ p ih =>
    obtain ⟨h₁, h₂⟩ := mem_appellF1EulerIntegralShiftRegion_shift_a h
    simp only [appellF1EulerIntegralShift_succ]
    exact ((ih b b' h₁).sub (AnalyticOnNhd.mul (fun _ _ ↦ by fun_prop) (ih (b + 1) b' h₂))).sub
      (AnalyticOnNhd.mul (fun _ _ ↦ by fun_prop) (ih b (b' + 1) h₂))

/-- For parameters `(α, γ)` in `appellF1EulerIntegralShiftRegion p q`,
`appellF1EulerIntegralShift p q` is the regularized series `𝐅₁` on the bidisc. -/
theorem appellF1EulerIntegralShift_eq_regularizedAppellF1Series {p q : ℕ} (b b' : ℂ) {a c x y : ℂ}
    (h : (a, c) ∈ appellF1EulerIntegralShiftRegion p q) (hxy : (x, y) ∈ appellBidisc) :
    appellF1EulerIntegralShift p q a b b' c x y = regularizedAppellF1Series a b b' c x y := by
  induction p generalizing q a b b' c with
  | zero =>
    induction q generalizing a b b' c with
    | zero =>
      obtain ⟨ha, hac⟩ := mem_appellF1EulerIntegralShiftRegion_zero_zero.1 h
      rw [appellF1EulerIntegralShift_zero_zero, regularizedAppellF1Series_def,
        (hasSum_appellF1EulerIntegral b b' ha hac hxy).tsum_eq]
    | succ q ih =>
      obtain ⟨h₁, h₂⟩ := mem_appellF1EulerIntegralShiftRegion_shift_c_sub_a h
      rw [appellF1EulerIntegralShift_zero_succ, ih b b' h₁, ih (b + 1) b' h₂, ih b (b' + 1) h₂,
        ← regularizedAppellF1Series_shift_c_sub_a a b b' c hxy]
  | succ p ih =>
    obtain ⟨h₁, h₂⟩ := mem_appellF1EulerIntegralShiftRegion_shift_a h
    rw [appellF1EulerIntegralShift_succ, ih b b' h₁, ih (b + 1) b' h₂, ih b (b' + 1) h₂,
      ← regularizedAppellF1Series_shift_a a b b' c hxy]

/-- For parameters `(α, γ)` in `appellF1EulerIntegralShiftRegion p q`,
`appellF1EulerIntegralShift p q` continues the regularized series `𝐅₁` to `appellDomain1`. -/
theorem isAppellContinuation_appellF1EulerIntegralShift {p q : ℕ} (b b' : ℂ) {a c : ℂ}
    (h : (a, c) ∈ appellF1EulerIntegralShiftRegion p q) :
    IsAppellContinuation appellDomain1 (fun z ↦ regularizedAppellF1Series a b b' c z.1 z.2)
      (fun z ↦ appellF1EulerIntegralShift p q a b b' c z.1 z.2) :=
  ⟨analyticOnNhd_appellF1EulerIntegralShift b b' h, fun _ hz ↦
    appellF1EulerIntegralShift_eq_regularizedAppellF1Series b b' h
      (appellSimplex_subset_appellBidisc hz)⟩

/-- **Existence of the principal branch of `𝐅₁`.** For all parameters, the regularized Appell
series `𝐅₁(α; β, β′; γ; x, y)` continues analytically from the simplex `‖x‖ + ‖y‖ < 1` to the
principal domain `appellDomain1`. -/
theorem exists_isAppellContinuation_F1 (a b b' c : ℂ) :
    ∃ f, IsAppellContinuation appellDomain1
      (fun p => regularizedAppellF1Series a b b' c p.1 p.2) f := by
  obtain ⟨p, q, h⟩ := exists_mem_appellF1EulerIntegralShiftRegion (a, c)
  exact ⟨_, isAppellContinuation_appellF1EulerIntegralShift b b' h⟩

/-! ### The principal branch -/

open scoped Classical in
/-- The principal branch of the regularized Appell function `𝐅₁(α; β, β′; γ; x, y)`, for all
complex parameters and `(x, y) ∈ appellDomain1`: the value of the analytic continuation of the
regularized series from the simplex to `appellDomain1`, which exists
(`Complex.exists_isAppellContinuation_F1`) and is unique there
(`Complex.IsAppellContinuation.eqOn_appellDomain1`). The value `0` off `appellDomain1` is junk. -/
noncomputable def regularizedAppellF1 (a b b' c x y : ℂ) : ℂ :=
  if h : ∃ f, IsAppellContinuation appellDomain1
      (fun p => regularizedAppellF1Series a b b' c p.1 p.2) f then
    if (x, y) ∈ appellDomain1 then h.choose (x, y) else 0
  else 0

/-- The principal branch of Appell's `F₁(α; β, β′; γ; x, y) = Γ(γ) 𝐅₁(α; β, β′; γ; x, y)`; the
value `0` at `γ ∈ {0, -1, -2, …}` is Mathlib's junk value of `Γ`, and off `appellDomain1` it is
the junk value of `𝐅₁`. -/
noncomputable def appellF1 (a b b' c x y : ℂ) : ℂ :=
  Gamma c * regularizedAppellF1 a b b' c x y

/-- The defining formula of `Complex.appellF1`. -/
theorem appellF1_def (a b b' c x y : ℂ) :
    appellF1 a b b' c x y = Gamma c * regularizedAppellF1 a b b' c x y := (rfl)

/-- On `appellDomain1`, `𝐅₁` is the value of any continuation of its series to `appellDomain1`. -/
theorem IsAppellContinuation.regularizedAppellF1_eq {a b b' c : ℂ} {f : ℂ × ℂ → ℂ}
    (hf : IsAppellContinuation appellDomain1
      (fun p => regularizedAppellF1Series a b b' c p.1 p.2) f)
    {x y : ℂ} (hxy : (x, y) ∈ appellDomain1) :
    regularizedAppellF1 a b b' c x y = f (x, y) := by
  have h : ∃ f, IsAppellContinuation appellDomain1
      (fun p => regularizedAppellF1Series a b b' c p.1 p.2) f := ⟨f, hf⟩
  rw [regularizedAppellF1, dite_eq_left h, ite_eq_left hxy]
  exact h.choose_spec.eqOn_appellDomain1 hf hxy

/-- Off `appellDomain1`, `𝐅₁` has the junk value `0`. -/
@[simp]
theorem regularizedAppellF1_of_notMem_appellDomain1 {a b b' c x y : ℂ}
    (hxy : (x, y) ∉ appellDomain1) : regularizedAppellF1 a b b' c x y = 0 := by
  simp [regularizedAppellF1, hxy]

/-- Off `appellDomain1`, `F₁` has the junk value `0`. -/
@[simp]
theorem appellF1_of_notMem_appellDomain1 {a b b' c x y : ℂ} (hxy : (x, y) ∉ appellDomain1) :
    appellF1 a b b' c x y = 0 := by
  rw [appellF1_def, regularizedAppellF1_of_notMem_appellDomain1 hxy, mul_zero]

/-- `𝐅₁` continues its series analytically from the simplex to `appellDomain1`. -/
theorem isAppellContinuation_regularizedAppellF1 (a b b' c : ℂ) :
    IsAppellContinuation appellDomain1 (fun p => regularizedAppellF1Series a b b' c p.1 p.2)
      (fun p => regularizedAppellF1 a b b' c p.1 p.2) := by
  obtain ⟨f, hf⟩ := exists_isAppellContinuation_F1 a b b' c
  exact hf.congr isOpen_appellDomain1 appellSimplex_subset_appellDomain1
    fun _ hz ↦ (hf.regularizedAppellF1_eq hz).symm

/-- On `appellDomain1`, `𝐅₁` is `appellF1EulerIntegralShift p q` for parameters `(α, γ)` in
`appellF1EulerIntegralShiftRegion p q`. -/
theorem regularizedAppellF1_eq_appellF1EulerIntegralShift {p q : ℕ} {a b b' c x y : ℂ}
    (h : (a, c) ∈ appellF1EulerIntegralShiftRegion p q) (hxy : (x, y) ∈ appellDomain1) :
    regularizedAppellF1 a b b' c x y = appellF1EulerIntegralShift p q a b b' c x y :=
  (isAppellContinuation_appellF1EulerIntegralShift b b' h).regularizedAppellF1_eq hxy

/-- **Euler's integral for `𝐅₁`** (DLMF 16.15.1, regularized): for `0 < re α < re γ` and
`(x, y) ∈ appellDomain1`,
`𝐅₁(α; β, β′; γ; x, y) = (Γ(α) Γ(γ − α))⁻¹ ∫₀¹ u^{α−1} (1 − u)^{γ−α−1} (1 − xu)^{−β}
(1 − yu)^{−β′} du`. -/
theorem regularizedAppellF1_eq_eulerIntegral {a b b' c x y : ℂ} (h : (x, y) ∈ appellDomain1)
    (ha : 0 < a.re) (hac : a.re < c.re) :
    regularizedAppellF1 a b b' c x y = appellF1EulerIntegral a b b' c x y := by
  rw [regularizedAppellF1_eq_appellF1EulerIntegralShift
      (mem_appellF1EulerIntegralShiftRegion_zero_zero.2 ⟨ha, hac⟩) h,
    appellF1EulerIntegralShift_zero_zero]

/-- **Euler's integral for `F₁`** (DLMF 16.15.1): for `0 < re α < re γ` and
`(x, y) ∈ appellDomain1`,
`F₁(α; β, β′; γ; x, y) = Γ(γ) / (Γ(α) Γ(γ − α)) ∫₀¹ u^{α−1} (1 − u)^{γ−α−1} (1 − xu)^{−β}
(1 − yu)^{−β′} du`. -/
theorem appellF1_eq_integral {a b b' c x y : ℂ} (h : (x, y) ∈ appellDomain1) (ha : 0 < a.re)
    (hac : a.re < c.re) :
    appellF1 a b b' c x y =
      Gamma c / (Gamma a * Gamma (c - a)) *
        ∫ u : ℝ in 0..1, (u : ℂ) ^ (a - 1) * (1 - (u : ℂ)) ^ (c - a - 1) *
          ((1 - x * u) ^ (-b) * (1 - y * u) ^ (-b')) := by
  rw [appellF1_def, regularizedAppellF1_eq_eulerIntegral h ha hac, appellF1EulerIntegral_def,
    div_eq_mul_inv, mul_assoc]

/-- `𝐅₁` is the sum of its regularized series on the bidisc `max(‖x‖, ‖y‖) < 1`, for all
parameters. -/
theorem regularizedAppellF1_eq_series (a b b' c : ℂ) {x y : ℂ} (h : (x, y) ∈ appellBidisc) :
    regularizedAppellF1 a b b' c x y = regularizedAppellF1Series a b b' c x y := by
  obtain ⟨p, q, hpq⟩ := exists_mem_appellF1EulerIntegralShiftRegion (a, c)
  rw [regularizedAppellF1_eq_appellF1EulerIntegralShift hpq (appellBidisc_subset_appellDomain1 h),
    appellF1EulerIntegralShift_eq_regularizedAppellF1Series b b' hpq h]

/-- `F₁` is the sum of its classical series `Γ(γ) 𝐅₁` on the bidisc, for all parameters. -/
theorem appellF1_eq_appellF1Series (a b b' c : ℂ) {x y : ℂ} (h : (x, y) ∈ appellBidisc) :
    appellF1 a b b' c x y = appellF1Series a b b' c x y := by
  rw [appellF1_def, appellF1Series_def, regularizedAppellF1_eq_series a b b' c h]

end Complex
