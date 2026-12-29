/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.CompareExp
public import TauCeti.Analysis.Asymptotics.Expansion.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Sectorial asymptotic expansions and flat exponentials

Sectors at `z = 0` are written in the logarithmic coordinate `ζ` with `z = exp ζ`, so that
`z → 0` is `re ζ → -∞`, directions are real numbers, and `zⁿ` is `exp (n ζ)`. The germ at `0` of
the closed sector `a ≤ arg z ≤ b` is the filter `logSubsectorFilter a b` of `re ζ → -∞` with
`a ≤ im ζ ≤ b`; it is `⊥` exactly when `b < a`.

A family `f(·, u)`, `u ∈ U`, has the asymptotic expansion `∑ cₙ(u) zⁿ` on the open sector
`a < arg z < b`, uniformly in `u ∈ U` (`TauCeti.HasSectorialExpansion`), when on every closed
proper subsector `a < a' ≤ arg z ≤ b' < b` the remainder after `N` terms is `O(|z|^N)` with one
constant for all `u ∈ U` (Loday-Richaud, Definition 1.1.1).

## Main results

* `TauCeti.hasBasis_logSubsectorFilter`, `TauCeti.mem_logSubsectorFilter_iff`,
  `TauCeti.logSubsectorFilter_eq_bot_iff`,
  `TauCeti.logSubsectorFilter_neBot`, `TauCeti.logSubsectorFilter_mono`,
  `TauCeti.tendsto_re_logSubsectorFilter`, `TauCeti.eventually_im_mem_logSubsectorFilter`,
  `TauCeti.tendsto_cexp_logSubsectorFilter` and
  `TauCeti.tendsto_ofReal_add_mul_I_logSubsectorFilter`: the filter of a closed subsector;
* `TauCeti.isAsymptoticScale_cexp_logSubsectorFilter`: the powers of `z = exp ζ` form an
  asymptotic scale along each closed subsector;
* `TauCeti.HasSectorialExpansion.mono`: a sectorial expansion restricts to smaller sectors and
  parameter sets;
* `TauCeti.hasSectorialExpansion_singleton_iff`: at a single parameter `u`, a sectorial expansion
  is `Asymptotics.HasAsymptoticExpansion` in the scale `exp (n ζ)` along every closed proper
  subsector;
* `TauCeti.HasSectorialExpansion.hasAsymptoticExpansion`,
  `TauCeti.HasSectorialExpansion.tendsto`: at each parameter, a sectorial expansion is an asymptotic
  expansion along every closed proper subsector, and gives the limit at `z = 0`;
* `TauCeti.isExpCmpFilter_map_neg_logSubsectorFilter`,
  `TauCeti.isLittleO_pow_mul_cexp_neg_smul_logSubsectorFilter` and
  `TauCeti.isBigO_exp_neg_mul_exp_logSubsectorFilter`: along a closed subsector,
  `(log z)^m z^(-n) = o(z^(-s))` for real `n < s`, and `exp (-A |z|^(-r))` is `O(|z|^N)` for every
  `N` and real `A, r > 0`;
* `TauCeti.mul_cexp_neg_ofReal_mul_eq`: `exp (-r ζ)` is the positive real `exp (-r re ζ)` times the
  unimodular `exp (-i r im ζ)`;
* `TauCeti.isFlat_cexp_iff`: for `r > 0`, `exp (a z^(-r)) z^μ` is `O(|z|^N)` for every `N` on the
  closed arc `φ₁ ≤ arg z ≤ φ₂` exactly when `re (a exp (-i r φ)) < 0` for every `φ` in the arc
  (for an empty arc, `φ₂ < φ₁`, both sides hold).

## References

* M. Loday-Richaud, *Divergent Series, Summability and Resurgence II: Simple and Multiple
  Summability*, Lecture Notes in Mathematics 2154, Springer, 2016. Definition 1.1.1, p. 2,
  and p. 103.
-/

public section

open Filter Set Complex Asymptotics
open scoped Topology

namespace TauCeti

/-- The germ at `z = 0` of the closed sector `a ≤ arg z ≤ b`, in the logarithmic coordinate
`z = exp ζ`: the filter of `re ζ → -∞` with `a ≤ im ζ ≤ b`. It is `⊥` when `b < a`. -/
def logSubsectorFilter (a b : ℝ) : Filter ℂ :=
  comap re atBot ⊓ 𝓟 {ζ | ζ.im ∈ Icc a b}

/-- The defining formula of `TauCeti.logSubsectorFilter`. -/
theorem logSubsectorFilter_def (a b : ℝ) :
    logSubsectorFilter a b = comap re atBot ⊓ 𝓟 {ζ | ζ.im ∈ Icc a b} := (rfl)

/-- The sets `{ζ | re ζ ≤ X, a ≤ im ζ ≤ b}` form a basis of `logSubsectorFilter a b`. -/
theorem hasBasis_logSubsectorFilter (a b : ℝ) :
    (logSubsectorFilter a b).HasBasis (fun _ : ℝ ↦ True)
      fun X ↦ {ζ | ζ.re ≤ X ∧ ζ.im ∈ Icc a b} := by
  rw [logSubsectorFilter_def]
  convert (atBot_basis.comap re).inf_principal {ζ : ℂ | ζ.im ∈ Icc a b} using 1
  ext X ζ
  simp

/-- A set belongs to `logSubsectorFilter a b` exactly when it contains every `ζ` with
`a ≤ im ζ ≤ b` and `re ζ` small enough. -/
theorem mem_logSubsectorFilter_iff {a b : ℝ} {s : Set ℂ} :
    s ∈ logSubsectorFilter a b ↔ ∃ X : ℝ, ∀ ζ : ℂ, ζ.re ≤ X → ζ.im ∈ Icc a b → ζ ∈ s := by
  simp [(hasBasis_logSubsectorFilter a b).mem_iff, subset_def]

/-- Along `logSubsectorFilter a b`, `re ζ → -∞`. -/
theorem tendsto_re_logSubsectorFilter (a b : ℝ) :
    Tendsto re (logSubsectorFilter a b) atBot :=
  tendsto_comap.mono_left inf_le_left

/-- Along `logSubsectorFilter a b`, the direction `im ζ` stays in `[a, b]`. -/
theorem eventually_im_mem_logSubsectorFilter (a b : ℝ) :
    ∀ᶠ ζ in logSubsectorFilter a b, ζ.im ∈ Icc a b :=
  mem_logSubsectorFilter_iff.2 ⟨0, fun _ _ h ↦ h⟩

/-- Along `logSubsectorFilter a b`, `z = exp ζ` tends to `0`. -/
theorem tendsto_cexp_logSubsectorFilter (a b : ℝ) :
    Tendsto cexp (logSubsectorFilter a b) (𝓝 0) :=
  tendsto_exp_comap_re_atBot.mono_left inf_le_left

/-- For a direction `φ ∈ [a, b]`, the ray `x + i φ`, `x → -∞`, tends to `logSubsectorFilter a b`.
-/
theorem tendsto_ofReal_add_mul_I_logSubsectorFilter {a b φ : ℝ} (hφ : φ ∈ Icc a b) :
    Tendsto (fun x : ℝ ↦ (x : ℂ) + φ * I) atBot (logSubsectorFilter a b) :=
  (hasBasis_logSubsectorFilter a b).tendsto_right_iff.2 fun X _ ↦
    (eventually_le_atBot X).mono fun x hx ↦ by simpa using ⟨hx, hφ⟩

/-- The filter of a nonempty closed arc is not `⊥`. -/
theorem logSubsectorFilter_neBot {a b : ℝ} (h : a ≤ b) : (logSubsectorFilter a b).NeBot :=
  (tendsto_ofReal_add_mul_I_logSubsectorFilter (left_mem_Icc.2 h)).neBot

/-- `logSubsectorFilter a b` is `⊥` exactly when the arc `[a, b]` is empty. -/
@[simp]
theorem logSubsectorFilter_eq_bot_iff {a b : ℝ} : logSubsectorFilter a b = ⊥ ↔ b < a :=
  ⟨fun h ↦ not_le.1 fun hab ↦ (logSubsectorFilter_neBot hab).ne h, fun h ↦ by
    simp [logSubsectorFilter_def, Icc_eq_empty_of_lt h]⟩

/-- The filter of a closed subsector is monotone in the arc: a smaller arc `[a', b'] ⊆ [a, b]` has
a smaller filter. -/
theorem logSubsectorFilter_mono {a a' b b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) :
    logSubsectorFilter a' b' ≤ logSubsectorFilter a b :=
  inf_le_inf_left _ (principal_mono.2 fun _ h ↦ Icc_subset_Icc ha hb h)

/-- The monomials `zⁿ = exp (n ζ)` form an asymptotic scale as `z` tends to zero in a closed
subsector. -/
theorem isAsymptoticScale_cexp_logSubsectorFilter (a b : ℝ) :
    IsAsymptoticScale (logSubsectorFilter a b) (fun n ζ ↦ cexp (n * ζ)) := by
  simp only [exp_natCast_mul]
  exact isAsymptoticScale_pow (tendsto_cexp_logSubsectorFilter a b)

variable {P E : Type*}

/-- The family `f(·, u)`, `u ∈ U`, has the asymptotic expansion `∑ cₙ(u) zⁿ` on the open sector
`a < arg z < b`, uniformly in `u ∈ U`, in the logarithmic coordinate `z = exp ζ`: on every closed
proper subsector `a < a' ≤ arg z ≤ b' < b`, the remainder after `N` terms is `O(|z|^N)`, with one
constant for all `u ∈ U`. -/
def HasSectorialExpansion [SeminormedAddCommGroup E] [Module ℂ E] (a b : ℝ) (U : Set P)
    (c : ℕ → P → E) (f : ℂ → P → E) : Prop :=
  ∀ a' b', a < a' → b' < b → ∀ N : ℕ,
    (fun p : ℂ × P ↦ f p.1 p.2 - ∑ n ∈ Finset.range N, cexp (n * p.1) • c n p.2)
      =O[logSubsectorFilter a' b' ×ˢ 𝓟 U] fun p ↦ cexp (N * p.1)

/-- The defining property of `TauCeti.HasSectorialExpansion`. -/
theorem hasSectorialExpansion_iff [SeminormedAddCommGroup E] [Module ℂ E] {a b : ℝ} {U : Set P}
    {c : ℕ → P → E} {f : ℂ → P → E} :
    HasSectorialExpansion a b U c f ↔ ∀ a' b', a < a' → b' < b → ∀ N : ℕ,
      (fun p : ℂ × P ↦ f p.1 p.2 - ∑ n ∈ Finset.range N, cexp (n * p.1) • c n p.2)
        =O[logSubsectorFilter a' b' ×ˢ 𝓟 U] fun p ↦ cexp (N * p.1) := Iff.rfl

/-- A sectorial expansion on the open sector `a < arg z < b`, uniformly in `u ∈ U`, restricts to
every smaller open sector `a₁ < arg z < b₁` with `a ≤ a₁`, `b₁ ≤ b`, and to every smaller parameter
set `V ⊆ U`. -/
theorem HasSectorialExpansion.mono [SeminormedAddCommGroup E] [Module ℂ E] {a a₁ b b₁ : ℝ}
    {U V : Set P} {c : ℕ → P → E} {f : ℂ → P → E} (h : HasSectorialExpansion a b U c f)
    (ha : a ≤ a₁) (hb : b₁ ≤ b) (hV : V ⊆ U) : HasSectorialExpansion a₁ b₁ V c f :=
  fun a' b' ha' hb' N ↦ (h a' b' (ha.trans_lt ha') (hb'.trans_le hb) N).mono
    (prod_mono le_rfl (principal_mono.2 hV))

/-- At a single parameter `u`, the sectorial expansion is the asymptotic expansion
`Asymptotics.HasAsymptoticExpansion` in the scale `exp (n ζ)` along every closed proper
subsector. -/
theorem hasSectorialExpansion_singleton_iff [NormedAddCommGroup E] [NormedSpace ℂ E] (a b : ℝ)
    (u : P) (c : ℕ → P → E) (f : ℂ → P → E) :
    HasSectorialExpansion a b {u} c f ↔ ∀ a' b', a < a' → b' < b →
      HasAsymptoticExpansion (logSubsectorFilter a' b') (fun n ζ ↦ cexp (n * ζ))
        (fun n ↦ c n u) fun ζ ↦ f ζ u := by
  simp only [hasSectorialExpansion_iff, hasAsymptoticExpansion_iff, principal_singleton, prod_pure,
    isBigO_map, Function.comp_def]

/-- At each parameter `u ∈ U`, a sectorial expansion is an asymptotic expansion in the scale
`exp (n ζ)` along every closed proper subsector. -/
theorem HasSectorialExpansion.hasAsymptoticExpansion [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a b a' b' : ℝ} {U : Set P} {c : ℕ → P → E} {f : ℂ → P → E}
    (h : HasSectorialExpansion a b U c f) {u : P} (hu : u ∈ U) (ha : a < a') (hb : b' < b) :
    HasAsymptoticExpansion (logSubsectorFilter a' b') (fun n ζ ↦ cexp (n * ζ)) (fun n ↦ c n u)
      fun ζ ↦ f ζ u :=
  (hasSectorialExpansion_singleton_iff a b u c f).1
    (h.mono le_rfl le_rfl (singleton_subset_iff.2 hu)) a' b' ha hb

/-- A function with a sectorial expansion tends to the constant term as `z → 0` in every closed
proper subsector. -/
theorem HasSectorialExpansion.tendsto [NormedAddCommGroup E] [NormedSpace ℂ E] {a b a' b' : ℝ}
    {U : Set P} {c : ℕ → P → E} {f : ℂ → P → E} (h : HasSectorialExpansion a b U c f) {u : P}
    (hu : u ∈ U) (ha : a < a') (hb : b' < b) :
    Tendsto (fun ζ ↦ f ζ u) (logSubsectorFilter a' b') (𝓝 (c 0 u)) := by
  have h' := h.hasAsymptoticExpansion hu ha hb
  simp only [exp_natCast_mul] at h'
  exact h'.tendsto_coeff_zero_of_pow (tendsto_cexp_logSubsectorFilter a' b')

/-- The reflection of a closed subsector filter is a filter on which powers and exponentials can be
compared. -/
theorem isExpCmpFilter_map_neg_logSubsectorFilter (φ₁ φ₂ : ℝ) :
    IsExpCmpFilter (map Neg.neg (logSubsectorFilter φ₁ φ₂)) := by
  refine .of_boundedUnder_abs_im (tendsto_map'_iff.2 ?_)
    (isBoundedUnder_map_iff.2 ⟨max |φ₁| |φ₂|, eventually_map.2 ?_⟩)
  · simpa [Function.comp_def] using
      tendsto_neg_atBot_atTop.comp (tendsto_re_logSubsectorFilter φ₁ φ₂)
  · exact mem_logSubsectorFilter_iff.2 ⟨0, fun ζ _ h ↦ by
      simpa using abs_le_max_abs_abs h.1 h.2⟩

/-- Along a closed subsector, `(log z) ^ m z ^ (-n) b` is negligible against `z ^ (-s)` for
real `n < s`, in the coordinate `z = exp ζ`. -/
theorem isLittleO_pow_mul_cexp_neg_smul_logSubsectorFilter [NormedAddCommGroup E]
    [NormedSpace ℂ E] (m : ℕ) {n s : ℝ} (hn : n < s) (b : E) (φ₁ φ₂ : ℝ) :
    (fun ζ : ℂ ↦ (ζ ^ m * cexp (-(n * ζ))) • b)
      =o[logSubsectorFilter φ₁ φ₂] fun ζ ↦ cexp (-(s * ζ)) := by
  have h := ((isExpCmpFilter_map_neg_logSubsectorFilter φ₁ φ₂).isLittleO_pow_mul_exp
    hn m 0).comp_tendsto tendsto_map
  refine ((h.const_mul_left ((-1) ^ m)).smul_isBigO (isBigO_const_const b (one_ne_zero (α := ℂ))
    (logSubsectorFilter φ₁ φ₂))).congr (fun ζ ↦ ?_) fun ζ ↦ ?_
  · simp [← mul_assoc, ← mul_pow]
  · simp

/-- Along a closed subsector, `exp (-A |z| ^ (-r))` is `O(|z| ^ N)` for every `N`, if `A > 0` and
`r > 0`, in the coordinate `z = exp ζ`. -/
theorem isBigO_exp_neg_mul_exp_logSubsectorFilter {r : ℝ} (hr : 0 < r) {A : ℝ} (hA : 0 < A)
    (φ₁ φ₂ : ℝ) (N : ℕ) : (fun ζ : ℂ ↦ Real.exp (-A * Real.exp (-r * ζ.re)))
      =O[logSubsectorFilter φ₁ φ₂] fun ζ ↦ cexp (N * ζ) := by
  -- compare `exp (-A u)` with `u ^ (-M)` for `u = |z| ^ (-r)` and `M r ≥ N`
  obtain ⟨M, hM⟩ := exists_nat_ge (N / r)
  have hMr : (N : ℝ) ≤ M * r := (div_le_iff₀ hr).1 hM
  have hu : Tendsto (fun ζ : ℂ ↦ Real.exp (-r * ζ.re)) (logSubsectorFilter φ₁ φ₂) atTop :=
    Real.tendsto_exp_atTop.comp
      ((tendsto_re_logSubsectorFilter φ₁ φ₂).const_mul_atBot_of_neg (by linarith))
  have h := ((isLittleO_pow_exp_pos_mul_atTop M hA).comp_tendsto hu).bound one_pos
  refine .of_bound' ?_
  filter_upwards [h, (tendsto_re_logSubsectorFilter φ₁ φ₂).eventually_le_atBot 0] with ζ hζ hre
  simp only [Function.comp_apply, one_mul, Real.norm_eq_abs, Real.abs_exp,
    ← Real.exp_natCast_mul, Real.exp_le_exp] at hζ
  rw [Real.norm_eq_abs, Real.abs_exp, norm_exp, Real.exp_le_exp,
    show (N * ζ).re = N * ζ.re by simp]
  nlinarith [mul_nonneg (sub_nonneg.2 hMr) (neg_nonneg.2 hre)]

/-- For real `r`, `exp (-r ζ)` is the positive real `exp (-r re ζ)` times the unimodular
`exp (-i r im ζ)`: `a exp (-r ζ) = exp (-r re ζ) (a exp (-i r im ζ))`. -/
theorem mul_cexp_neg_ofReal_mul_eq (r : ℝ) (a ζ : ℂ) :
    a * cexp (-(r * ζ)) = (Real.exp (-(r * ζ.re)) : ℂ) * (a * cexp (-(r * ζ.im * I))) := by
  rw [mul_left_comm, ofReal_exp, ← exp_add]
  congr 2
  conv_lhs => rw [← re_add_im ζ]
  push_cast
  ring

/-- The modulus of `exp (a exp (-r ζ) + μ ζ)`, with the real and imaginary parts of `ζ`
separated. -/
private lemma norm_cexp_mul_cexp_add (r : ℝ) (a μ ζ : ℂ) :
    ‖cexp (a * cexp (-(r * ζ)) + μ * ζ)‖ =
      Real.exp (Real.exp (-(r * ζ.re)) * (a * cexp (-(r * ζ.im * I))).re +
        (μ.re * ζ.re - μ.im * ζ.im)) := by
  rw [norm_exp, add_re, mul_cexp_neg_ofReal_mul_eq, re_ofReal_mul, mul_re μ ζ]

/-- Necessity in `TauCeti.isFlat_cexp_iff`: if `exp (a exp (-r ζ) + μ ζ)` is `O(exp (N ζ))` for
every `N` along the closed arc `[φ₁, φ₂]`, then `re (a exp (-i r φ)) < 0` on the arc; along a ray
where it is `≥ 0`, the modulus is at least `|exp (μ ζ)|`. -/
private lemma re_neg_of_isFlat_cexp {r : ℝ} {a μ : ℂ} {φ₁ φ₂ : ℝ}
    (hflat : ∀ N : ℕ, (fun ζ ↦ cexp (a * cexp (-(r * ζ)) + μ * ζ))
      =O[logSubsectorFilter φ₁ φ₂] fun ζ ↦ cexp (N * ζ))
    {φ : ℝ} (hφ : φ ∈ Icc φ₁ φ₂) : (a * cexp (-(r * φ * I))).re < 0 := by
  by_contra hneg
  obtain ⟨N, hN⟩ := exists_nat_gt μ.re
  obtain ⟨C, hC⟩ :=
    ((hflat N).comp_tendsto (tendsto_ofReal_add_mul_I_logSubsectorFilter hφ)).bound
  have hlim : Tendsto (fun x : ℝ ↦ (μ.re - N) * x - μ.im * φ) atBot atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atBot_of_neg (by linarith))
  obtain ⟨x, hx1, hx2⟩ :=
    (hC.and (hlim.eventually (Real.tendsto_exp_atTop.eventually_gt_atTop C))).exists
  have hre : ((x : ℂ) + φ * I).re = x := by simp
  have him : ((x : ℂ) + φ * I).im = φ := by simp
  have hNre : ((N : ℂ) * ((x : ℂ) + φ * I)).re = N * x := by simp
  simp only [Function.comp_apply] at hx1
  rw [norm_cexp_mul_cexp_add, norm_exp, hre, him, hNre] at hx1
  have h1 : C * Real.exp (N * x) < Real.exp (μ.re * x - μ.im * φ) := by
    calc C * Real.exp (N * x) < Real.exp ((μ.re - N) * x - μ.im * φ) * Real.exp (N * x) :=
          mul_lt_mul_of_pos_right hx2 (Real.exp_pos _)
      _ = Real.exp (μ.re * x - μ.im * φ) := by rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (μ.re * x - μ.im * φ) ≤ Real.exp (Real.exp (-(r * x)) *
      (a * cexp (-(r * φ * I))).re + (μ.re * x - μ.im * φ)) :=
    Real.exp_le_exp.2 (le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le (not_lt.1 hneg)))
  linarith

/-- Sufficiency in `TauCeti.isFlat_cexp_iff`: if `re (a exp (-i r φ)) ≤ -c < 0` on the arc
`[φ₁, φ₂]` and `r > 0`, then `exp (a exp (-r ζ) + μ ζ)` is `O(exp (N ζ))` along the arc, since
`exp (-c exp (-r x))` decays faster than every `exp (N x)` as `x → -∞`. -/
private lemma isBigO_cexp_of_re_le {r c : ℝ} (hr : 0 < r) (hc : 0 < c) {a μ : ℂ} {φ₁ φ₂ : ℝ}
    (hh : ∀ φ ∈ Icc φ₁ φ₂, (a * cexp (-(r * φ * I))).re ≤ -c) (N : ℕ) :
    (fun ζ ↦ cexp (a * cexp (-(r * ζ)) + μ * ζ)) =O[logSubsectorFilter φ₁ φ₂]
      fun ζ ↦ cexp (N * ζ) := by
  set k := |μ.re - N|
  have hcr : 0 < c * r ^ 2 := mul_pos hc (pow_pos hr 2)
  refine IsBigO.of_bound (Real.exp (|μ.im| * max |φ₁| |φ₂|))
    (mem_logSubsectorFilter_iff.2 ⟨-(2 * k / (c * r ^ 2)), fun ζ hre him ↦ ?_⟩)
  rw [mem_ofPred_eq]
  have hNre : ((N : ℂ) * ζ).re = N * ζ.re := by simp
  rw [norm_cexp_mul_cexp_add, norm_exp, ← Real.exp_add, hNre]
  refine Real.exp_le_exp.2 ?_
  have hx : 0 ≤ -ζ.re := by
    have : 0 ≤ 2 * k / (c * r ^ 2) := div_nonneg (by positivity) hcr.le
    linarith
  have hk : 2 * k ≤ c * r ^ 2 * -ζ.re := by
    have := (div_le_iff₀ hcr).1 (le_neg.1 hre)
    linarith
  have he : (r * -ζ.re) ^ 2 / 2 ≤ Real.exp (-(r * ζ.re)) := by
    have := Real.quadratic_le_exp_of_nonneg (mul_nonneg hr.le hx)
    rw [mul_neg] at this
    nlinarith [mul_nonneg hr.le hx]
  have hy : -(μ.im * ζ.im) ≤ |μ.im| * max |φ₁| |φ₂| := by
    rw [← neg_mul]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left (abs_le_max_abs_abs him.1 him.2) (abs_nonneg _)
  have hμ : (μ.re - N) * ζ.re ≤ k * -ζ.re := by
    nlinarith [mul_le_mul_of_nonneg_right (neg_le_abs (μ.re - N)) hx]
  nlinarith [mul_le_mul_of_nonneg_left he hc.le, mul_le_mul_of_nonneg_right hk hx,
    mul_le_mul_of_nonneg_left (hh _ him) (Real.exp_pos (-(r * ζ.re))).le]

/-- **Flat exponentials.** For `r > 0`, `exp (a z^(-r)) z^μ`, written `exp (a exp (-r ζ) + μ ζ)`
in the coordinate `z = exp ζ`, is `O(|z|^N)` for every `N` on the closed arc `φ₁ ≤ arg z ≤ φ₂`
exactly when `re (a exp (-i r φ)) < 0` for every direction `φ` of the arc. For `φ₂ < φ₁` the arc
is empty and both sides hold. -/
theorem isFlat_cexp_iff {r : ℝ} (hr : 0 < r) (a μ : ℂ) (φ₁ φ₂ : ℝ) :
    (∀ N : ℕ, (fun ζ ↦ cexp (a * cexp (-(r * ζ)) + μ * ζ)) =O[logSubsectorFilter φ₁ φ₂]
      fun ζ ↦ cexp (N * ζ)) ↔
      ∀ φ ∈ Icc φ₁ φ₂, (a * cexp (-(r * φ * I))).re < 0 := by
  refine ⟨fun hflat _ hφ ↦ re_neg_of_isFlat_cexp hflat hφ, fun hneg N ↦ ?_⟩
  rcases lt_or_ge φ₂ φ₁ with hlt | hle
  · rw [logSubsectorFilter_eq_bot_iff.2 hlt]
    exact isBigO_bot _ _
  have hcont : Continuous fun φ : ℝ ↦ (a * cexp (-(r * φ * I))).re := by fun_prop
  obtain ⟨φm, hφm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hle) hcont.continuousOn
  refine isBigO_cexp_of_re_le hr (neg_pos.2 (hneg φm hφm)) (fun φ hφ ↦ ?_) N
  rw [neg_neg]
  exact isMaxOn_iff.1 hmax φ hφ

end TauCeti
