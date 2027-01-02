/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import TauCeti.Analysis.Complex.VerticalStrip.AtImInfty
import Mathlib.Analysis.Normed.Group.Bounded
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Modular
import Mathlib.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Normed.Algebra.NilpotentExponential

/-!
# Growth bounds on the upper half-plane

An exponential growth bound with real rate `k` on the upper half-plane (typically at `i∞`), in
the form `exp (2 π k Im z / w)` or `exp (k Im z)`, remains valid after increasing `k`. This
monotonicity feeds the independence of a cusp Laurent expansion from the chosen growth bound, and
the closure properties of exponential growth conditions such as that defining weak forms. Every
bound `O(exp (c Im z))` is also a bound `O(exp (2 π k Im z / w))` with an integer rate `k`, for
any `w > 0` (`TauCeti.UpperHalfPlane.exists_isBigO_exp_div`): the form of the growth condition at
a cusp of width `w`.

At `i∞` the constant `1` is `O(Im z)` (`TauCeti.UpperHalfPlane.isBigO_one_im`), more generally
`(Im z)ᵐ = O((Im z)ⁿ)` for `m ≤ n` (`TauCeti.UpperHalfPlane.isBigO_im_pow_of_le`), and `z` itself
is `O(Im z)` on a vertical strip `a ≤ Re z ≤ b` (`TauCeti.UpperHalfPlane.isBigO_coe_im_strip`).
So a polynomial of degree `w` in `z` is `O((Im z)ʷ)` on such a strip, and a function that is
`O(exp (-c Im z))` at `i∞`, with `0 < c`, times one that is `O((Im z)ⁿ)` tends to `0`
(`TauCeti.UpperHalfPlane.tendsto_mul_of_isBigO_exp`).

Integer translation `τ ↦ T ^ m • τ = τ + m` does not change `Im τ`, so it carries `i∞` to `i∞`
(`TauCeti.UpperHalfPlane.tendsto_coe_T_zpow_smul`): growth conditions at `i∞` may be checked after
such a translation, as at the cusps of a congruence subgroup reached through `T ^ m`. Likewise,
for an `h`-periodic function an exponential bound on one vertical half-strip `0 ≤ Re τ ≤ h` is a
bound at `i∞` (`TauCeti.UpperHalfPlane.isBigO_exp_of_periodic_of_strip_bound`), since every point
is the translate of a point of the strip by an integer multiple of `h`. Conversely, a continuous
function that is `O(exp (B · Im τ))` at `i∞` has an exponential bound on every half-strip
`a ≤ Re τ ≤ b`, `Im τ ≥ C > 0` (`TauCeti.UpperHalfPlane.exists_strip_bound_of_isBigO_exp`): above
some height the bound at `i∞` applies, and below it the strip is a compact rectangle. Only the
restriction of the bound to the strip is used, so that statement is the special case of
`TauCeti.UpperHalfPlane.exists_norm_le_mul_exp_of_isBigO_of_continuous` below in which the
hypothesis is given on all of `atImInfty`.

For `σ = [a, b; c, d]` in `SL(2, ℤ)` with `c ≠ 0`, a bound `C exp (M / Im z)` for `f` near the real
line bounds `f ∘ σ` exponentially on such a half-strip
(`TauCeti.UpperHalfPlane.norm_smul_le_exp_of_norm_le_exp_div_im`), because `|c z + d|` is comparable
to `Im z` there (`TauCeti.UpperHalfPlane.norm_denom_mem_Icc`).

Conversely, continuity and an exponential bound at `i∞` give a bound with the same rate on
every positive-height half-strip (`TauCeti.UpperHalfPlane.exists_bound_of_isBigO_exp`), by
bounding the normalized function on the remaining compact rectangle.

The filter `atImInftyOnStrip a b` approaches infinity within the closed strip
`a ≤ Re τ ≤ b`. The predicate `HasStripExponentialGrowth` allows a separate exponential rate on
each bounded strip, as in Calegari--Dimitrov--Tang, Definition 7.3.1. It is stable under linear
operations and upper-triangular pullback, and its big-O bounds yield explicit eventual norm bounds.

-/

public section

open Asymptotics Filter Matrix Set UpperHalfPlane
open scoped MatrixGroups

namespace TauCeti.UpperHalfPlane

/-- A continuous function with exponential growth at `i∞` has an exponential bound on every
vertical half-strip of positive height, with the same growth rate. -/
theorem exists_bound_of_isBigO_exp {E : Type*} [SeminormedAddCommGroup E] {f : ℍ → E}
    (hf : Continuous f) {B : ℝ}
    (hB : f =O[atImInfty] fun τ ↦ Real.exp (B * τ.im))
    (a b c : ℝ) (hc : 0 < c) :
    ∃ A : ℝ, ∀ τ : ℍ, a ≤ τ.re → τ.re ≤ b → c ≤ τ.im →
      ‖f τ‖ ≤ A * Real.exp (B * τ.im) := by
  obtain ⟨A, hA⟩ := Asymptotics.isBigO_iff.mp hB
  obtain ⟨d, hd⟩ := (atImInfty_mem _).mp hA
  have hg : Continuous fun τ : ℍ ↦ ‖f τ‖ / Real.exp (B * τ.im) := by
    exact hf.norm.div (by fun_prop) (fun τ ↦ Real.exp_ne_zero _)
  have hs : IsCompact {τ : ℍ | τ.re ∈ Icc a b ∧ τ.im ∈ Icc c d} :=
    isCompact_setOf_re_mem_Icc_im_mem_Icc hc
  obtain ⟨K, hK⟩ := hs.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max A K, fun τ ha hb hτ ↦ ?_⟩
  by_cases hdτ : d ≤ τ.im
  · calc ‖f τ‖ ≤ A * Real.exp (B * τ.im) := by
          simpa only [Set.mem_ofPred_eq, Real.norm_eq_abs, Real.abs_exp] using hd τ hdτ
        _ ≤ max A K * Real.exp (B * τ.im) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · have h : ‖f τ‖ / Real.exp (B * τ.im) ≤ K :=
      (le_abs_self _).trans (by
        simpa only [Real.norm_eq_abs] using
          hK τ ⟨⟨ha, hb⟩, hτ, (not_le.mp hdτ).le⟩)
    exact (div_le_iff₀ (Real.exp_pos _)).mp (h.trans (le_max_right _ _))

/-- An exponential growth bound `O(exp (C · Im z))` on `ℍ` remains valid after increasing the
real rate `C`. -/
theorem isBigO_exp_mul_im_of_le {E : Type*} [Norm E] {l : Filter ℍ} {C C' : ℝ} (hCC' : C ≤ C')
    {f : ℍ → E} (hf : f =O[l] fun z ↦ Real.exp (C * z.im)) :
    f =O[l] fun z ↦ Real.exp (C' * z.im) :=
  hf.trans <| Asymptotics.isBigO_of_le _ fun z ↦ by
    simp only [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right hCC' z.im_pos.le

/-- An exponential growth bound on `ℍ` remains valid after increasing its real rate. Since the
comparison holds pointwise, this works along any filter, in particular `atImInfty`. -/
theorem isBigO_exp_of_le {E : Type*} [Norm E] {l : Filter ℍ} {w : ℝ} (hw : 0 ≤ w)
    {k k' : ℝ} (hkk' : k ≤ k') {f : ℍ → E}
    (hf : f =O[l] fun z ↦ Real.exp (2 * Real.pi * k * z.im / w)) :
    f =O[l] fun z ↦ Real.exp (2 * Real.pi * k' * z.im / w) := by
  simp only [mul_div_right_comm _ (UpperHalfPlane.im _) w] at hf ⊢
  exact isBigO_exp_mul_im_of_le (div_le_div_of_nonneg_right (by gcongr) hw) hf

/-- At `i∞`, `1 = O(Im z)`. -/
theorem isBigO_one_im : (fun _ : ℍ ↦ (1 : ℝ)) =O[atImInfty] fun z ↦ z.im := by
  have h1 : ∀ᶠ z : ℍ in atImInfty, 1 ≤ z.im := (atImInfty_mem _).mpr ⟨1, fun _ h ↦ h⟩
  exact IsBigO.of_bound 1 (h1.mono fun z hz ↦ by simpa [abs_of_pos z.im_pos] using hz)

/-- At `i∞`, `(Im z)ᵐ = O((Im z)ⁿ)` for `m ≤ n`. -/
theorem isBigO_im_pow_of_le {m n : ℕ} (hmn : m ≤ n) :
    (fun z : ℍ ↦ z.im ^ m) =O[atImInfty] fun z ↦ z.im ^ n := by
  have h1 : ∀ᶠ z : ℍ in atImInfty, 1 ≤ z.im := (atImInfty_mem _).mpr ⟨1, fun _ h ↦ h⟩
  refine IsBigO.of_bound 1 (h1.mono fun z hz ↦ ?_)
  simp only [norm_pow, Real.norm_of_nonneg z.im_pos.le, one_mul]
  exact pow_le_pow_right₀ hz hmn

/-- On a vertical strip `a ≤ Re z ≤ b`, `z = O(Im z)` at `i∞`. -/
theorem isBigO_coe_im_strip (a b : ℝ) :
    (fun z : ℍ ↦ (z : ℂ)) =O[atImInfty ⊓ 𝓟 {z : ℍ | z.re ∈ Icc a b}] fun z ↦ z.im := by
  have h1 : ∀ᶠ z : ℍ in atImInfty, 1 ≤ z.im := (atImInfty_mem _).mpr ⟨1, fun _ h ↦ h⟩
  have hl : ∀ᶠ z : ℍ in atImInfty ⊓ 𝓟 {z : ℍ | z.re ∈ Icc a b}, 1 ≤ z.im ∧ z.re ∈ Icc a b :=
    (h1.filter_mono inf_le_left).and (mem_inf_of_right (mem_principal_self _))
  refine IsBigO.of_bound (max |a| |b| + 1) (hl.mono fun z hz ↦ ?_)
  obtain ⟨him, hre⟩ := hz
  have hre' : |z.re| ≤ max |a| |b| := abs_le_max_abs_abs hre.1 hre.2
  rw [Real.norm_of_nonneg z.im_pos.le]
  calc ‖(z : ℂ)‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ max |a| |b| + z.im := by rw [abs_of_pos z.im_pos]; linarith
    _ ≤ (max |a| |b| + 1) * z.im := by
      have hM : 0 ≤ max |a| |b| := le_max_of_le_left (abs_nonneg a)
      nlinarith [mul_le_mul_of_nonneg_left him hM]

section ClosedStrip

open Function ContinuousLinearMap
open scoped Topology
open TauCeti.Complex.HadamardThreeLines
open _root_.Complex.HadamardThreeLines (verticalClosedStrip)

/-- The upper-half-plane extension carries the closed strip filter to the corresponding strip. -/
theorem tendsto_ofComplex_strip (a b : ℝ) :
    Tendsto _root_.UpperHalfPlane.ofComplex (atImInftyInStrip a b)
      (_root_.UpperHalfPlane.atImInfty ⊓
        𝓟 {z : _root_.UpperHalfPlane | z.re ∈ Set.Icc a b}) := by
  refine tendsto_inf.2 ⟨?_, ?_⟩
  · exact _root_.UpperHalfPlane.tendsto_comap_im_ofComplex.mono_left
      (atImInftyInStrip_le_comap_im a b)
  · rw [tendsto_principal]
    filter_upwards [eventually_le_im_atImInftyInStrip a b 1,
      eventually_mem_verticalClosedStrip_atImInftyInStrip a b] with z hz hs
    rw [_root_.UpperHalfPlane.ofComplex_apply_of_im_pos (zero_lt_one.trans_le hz)]
    rw [_root_.UpperHalfPlane.mk_re]
    simpa only [verticalClosedStrip, Set.mem_preimage] using hs

/-- On the closed strip filter the upper-half-plane extension eventually takes its given value. -/
theorem eventuallyEq_coe_ofComplex_strip (a b : ℝ) :
    (fun z : ℂ ↦ (_root_.UpperHalfPlane.ofComplex z : ℂ)) =ᶠ[atImInftyInStrip a b] id := by
  filter_upwards [eventually_le_im_atImInftyInStrip a b 1] with z hz
  rw [_root_.UpperHalfPlane.ofComplex_apply_of_im_pos (zero_lt_one.trans_le hz)]
  rw [_root_.UpperHalfPlane.coe_mk, id_eq]

/-- The exponential of a scaled nilpotent element of a complex normed algebra has polynomial
growth on a closed strip. -/
theorem isBigO_exp_smul_im_pow_of_pow_eq_zero {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {N : A} {k : ℕ} (hN : N ^ k = 0)
    (c : ℂ) (a b : ℝ) :
    (fun z : ℂ ↦ NormedSpace.exp ((c * z) • N)) =O[atImInftyInStrip a b]
      fun z ↦ z.im ^ k := by
  have ht := tendsto_ofComplex_strip a b
  have heq := eventuallyEq_coe_ofComplex_strip a b
  have hz : (fun z : ℂ ↦ z) =O[atImInftyInStrip a b] fun z ↦ z.im :=
    ((isBigO_coe_im_strip a b).comp_tendsto ht).congr' heq (heq.fun_comp Complex.im)
  have hs : (fun z : ℂ ↦ (c * z) • N) =O[atImInftyInStrip a b] fun z ↦ z.im :=
    ((toSpanSingleton ℂ N).isBigOTVS_fun_comp.isBigO.trans
      (hz.const_mul_left c)).congr_left (fun _ ↦ toSpanSingleton_apply _ _ _)
  have hsum :
      (∑ j ∈ Finset.range k, ((j.factorial : ℂ)⁻¹) •
        (fun z : ℂ ↦ ((c * z) • N) ^ j)) =O[atImInftyInStrip a b] fun z ↦ z.im ^ k :=
    IsBigO.sum fun j hj ↦
      let hp := (isBigO_im_pow_of_le (Finset.mem_range.mp hj).le).comp_tendsto
        (ht.mono_right inf_le_left)
      ((hs.pow j).trans (hp.congr' (heq.fun_comp (fun z : ℂ ↦ z.im ^ j))
        (heq.fun_comp (fun z : ℂ ↦ z.im ^ k)))).const_smul_left ((j.factorial : ℂ)⁻¹)
  refine hsum.congr_left fun z ↦ ?_
  simpa only [Finset.sum_apply, Pi.smul_apply] using
    (NormedSpace.exp_eq_sum_of_pow_eq_zero ℂ
      (show ((c * z) • N) ^ k = 0 by simp [smul_pow, hN])).symm

end ClosedStrip

open Topology in
/-- Exponential decay at `i∞` beats polynomial growth in the imaginary part: if `u = O(e^{-c Im z})`
at `i∞` with `0 < c` and `v = O((Im z)ⁿ)` along a filter `l ≤ atImInfty`, then `u v` tends to `0`
along `l`. -/
theorem tendsto_mul_of_isBigO_exp {R : Type*} [NormedRing R] {l : Filter ℍ}
    (hl : l ≤ atImInfty) {c : ℝ} (hc : 0 < c) {n : ℕ} {u v : ℍ → R}
    (hu : u =O[atImInfty] fun z ↦ Real.exp (-c * z.im)) (hv : v =O[l] fun z ↦ z.im ^ n) :
    Tendsto (fun z ↦ u z * v z) l (𝓝 0) := by
  have hO : (fun z ↦ u z * v z) =O[l] fun z ↦ z.im ^ n / Real.exp (c * z.im) :=
    ((hu.mono hl).mul hv).congr_right fun z ↦ by
      rw [neg_mul, Real.exp_neg, div_eq_mul_inv, mul_comm]
  exact hO.trans_tendsto ((isLittleO_pow_exp_pos_mul_atTop n hc).tendsto_div_nhds_zero.comp
    (tendsto_comap.mono_left hl))

/-- **An exponential growth bound has an integer rate.** For `w > 0`, a bound `O(exp (c · Im z))`
on `ℍ` is a bound `O(exp (2 π k Im z / w))` for an integer `k`, namely `k = ⌈c w / (2 π)⌉`. -/
theorem exists_isBigO_exp_div {E : Type*} [Norm E] {l : Filter ℍ} {c w : ℝ} (hw : 0 < w)
    {f : ℍ → E} (hf : f =O[l] fun z ↦ Real.exp (c * z.im)) :
    ∃ k : ℤ, f =O[l] fun z ↦ Real.exp (2 * Real.pi * k * z.im / w) := by
  refine ⟨⌈c * w / (2 * Real.pi)⌉, ?_⟩
  have hc : c ≤ 2 * Real.pi * ⌈c * w / (2 * Real.pi)⌉ / w := by
    rw [le_div_iff₀ hw, ← div_le_iff₀' (by positivity)]
    exact Int.le_ceil _
  simp only [mul_div_right_comm _ (UpperHalfPlane.im _) w]
  exact isBigO_exp_mul_im_of_le hc hf

/-- `τ + m → i∞` in `ℂ` as `Im τ → ∞` in `ℍ`, for every integer `m`. -/
theorem tendsto_coe_T_zpow_smul (m : ℤ) :
    Tendsto (fun τ : ℍ ↦ ((ModularGroup.T ^ m • τ : ℍ) : ℂ)) atImInfty
      (comap Complex.im atTop) := by
  refine tendsto_comap_iff.2 ?_
  have h : (fun τ : ℍ ↦ ((ModularGroup.T ^ m • τ : ℍ) : ℂ).im) = UpperHalfPlane.im :=
    funext fun τ ↦ by rw [UpperHalfPlane.coe_im, ModularGroup.im_T_zpow_smul]
  simp only [Function.comp_def, h]
  exact tendsto_comap

/-- Approach to `i∞` within the closed vertical strip `a ≤ re τ ≤ b`. -/
def atImInftyOnStrip (a b : ℝ) : Filter ℍ :=
  atImInfty ⊓ Filter.principal {τ : ℍ | τ.re ∈ Set.Icc a b}

/-- The strip filter restricts the approach to infinity to `a ≤ re τ ≤ b`. -/
theorem atImInftyOnStrip_def (a b : ℝ) :
    atImInftyOnStrip a b = atImInfty ⊓ Filter.principal {τ : ℍ | τ.re ∈ Set.Icc a b} := by
  rfl

/-- A statement is eventual on a closed strip exactly when it holds above some height there. -/
theorem eventually_atImInftyOnStrip_iff {a b : ℝ} {P : ℍ → Prop} :
    (∀ᶠ τ in atImInftyOnStrip a b, P τ) ↔
      ∃ Y : ℝ, ∀ τ : ℍ, Y ≤ τ.im → τ.re ∈ Set.Icc a b → P τ := by
  rw [atImInftyOnStrip, eventually_inf_principal]
  exact UpperHalfPlane.atImInfty_mem _

/-- Exponential growth on each bounded vertical strip, with a strip-dependent rate. -/
def HasStripExponentialGrowth {V : Type*} [Norm V] (f : ℍ → V) : Prop :=
  ∀ a b : ℝ, ∃ C : ℝ, f =O[atImInftyOnStrip a b] fun τ ↦ Real.exp (C * τ.im)

/-- Strip growth gives a separate exponential bound on each closed vertical strip. -/
theorem hasStripExponentialGrowth_iff {V : Type*} [Norm V] {f : ℍ → V} :
    HasStripExponentialGrowth f ↔
      ∀ a b : ℝ, ∃ C : ℝ, f =O[atImInftyOnStrip a b] fun τ ↦ Real.exp (C * τ.im) := by
  rfl

/-- The zero function has exponential growth on every bounded vertical strip. -/
theorem HasStripExponentialGrowth.zero {V : Type*} [NormedAddCommGroup V] :
    HasStripExponentialGrowth (0 : ℍ → V) := by
  intro a b
  exact ⟨0, isBigO_zero _ _⟩

/-- Strip exponential growth is preserved by addition. -/
theorem HasStripExponentialGrowth.add {V : Type*} [NormedAddCommGroup V] {f g : ℍ → V}
    (hf : HasStripExponentialGrowth f) (hg : HasStripExponentialGrowth g) :
    HasStripExponentialGrowth (f + g) := by
  intro a b
  obtain ⟨C, hC⟩ := hf a b
  obtain ⟨D, hD⟩ := hg a b
  exact ⟨max C D, (isBigO_exp_mul_im_of_le (le_max_left C D) hC).add
    (isBigO_exp_mul_im_of_le (le_max_right C D) hD)⟩

/-- Strip exponential growth is preserved by constant scalar multiplication. -/
theorem HasStripExponentialGrowth.const_smul {𝕜 V : Type*} [NormedField 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] {f : ℍ → V}
    (hf : HasStripExponentialGrowth f) (c : 𝕜) : HasStripExponentialGrowth (c • f) := by
  intro a b
  obtain ⟨C, hC⟩ := hf a b
  exact ⟨C, hC.const_smul_left c⟩

/-- The affine real-part action of an upper-triangular matrix sends a bounded strip into
an explicitly bounded strip. -/
theorem mapsTo_strip_of_upperTriangular (g : GL (Fin 2) ℝ) (hg : g 1 0 = 0)
    (a b : ℝ) :
    let B := |g 0 0 / g 1 1| * max |a| |b| + |g 0 1 / g 1 1|
    Set.MapsTo (g • ·) {τ : ℍ | τ.re ∈ Set.Icc a b}
      {τ : ℍ | τ.re ∈ Set.Icc (-B) B} := by
  let B := |g 0 0 / g 1 1| * max |a| |b| + |g 0 1 / g 1 1|
  have hre (τ : ℍ) : (g • τ).re = (g 0 0 / g 1 1) * τ.re + g 0 1 / g 1 1 := by
    have hd : g 1 1 ≠ 0 := by
      intro h
      have hden := UpperHalfPlane.denom_ne_zero g τ
      apply hden
      simp [UpperHalfPlane.denom, hg, h]
    rw [UpperHalfPlane.re_smul]
    simp only [UpperHalfPlane.num, UpperHalfPlane.denom, hg, Complex.ofReal_zero,
      zero_mul, zero_add, Complex.div_re, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.normSq_ofReal]
    field_simp
    simp only [UpperHalfPlane.coe_re]
    ring
  have hmap (τ : ℍ) (hτ : τ.re ∈ Set.Icc a b) :
      (g • τ).re ∈ Set.Icc (-B) B := by
    have hx : |τ.re| ≤ max |a| |b| := abs_le_max_abs_abs hτ.1 hτ.2
    have hbound : |(g • τ).re| ≤ B := by
      rw [hre]
      calc
        _ ≤ |(g 0 0 / g 1 1) * τ.re| + |g 0 1 / g 1 1| := abs_add_le _ _
        _ ≤ B := by
          rw [abs_mul]
          dsimp [B]
          exact add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) le_rfl
    exact abs_le.mp hbound
  exact hmap

/-- Precomposing with an upper-triangular matrix preserves exponential growth on bounded
strips. -/
theorem hasStripExponentialGrowth_comp_smul_upperTriangular {V : Type*} [Norm V]
    {f : ℍ → V} (hC : HasStripExponentialGrowth f) (g : GL (Fin 2) ℝ)
    (hg : g 1 0 = 0) : HasStripExponentialGrowth (fun τ ↦ f (g • τ)) := by
  rw [hasStripExponentialGrowth_iff] at hC ⊢
  intro a b
  let B := |g 0 0 / g 1 1| * max |a| |b| + |g 0 1 / g 1 1|
  have hmap := mapsTo_strip_of_upperTriangular g hg a b
  obtain ⟨C, hc⟩ := hC (-B) B
  have ht : Tendsto (g • ·) (atImInftyOnStrip a b) (atImInftyOnStrip (-B) B) := by
    simp only [atImInftyOnStrip_def]
    apply tendsto_inf.mpr
    constructor
    · exact (UpperHalfPlane.tendsto_smul_atImInfty hg).mono_left inf_le_left
    · apply tendsto_principal.mpr
      rw [eventually_inf_principal]
      exact Filter.Eventually.of_forall hmap
  have hcomp := hc.comp_tendsto ht
  have him (τ : ℍ) : (g • τ).im = |g 0 0 / g 1 1| * τ.im := by
    simp [UpperHalfPlane.im_smul, UpperHalfPlane.num, UpperHalfPlane.denom, hg, abs_div,
      abs_mul, abs_of_pos (UpperHalfPlane.im_pos τ), mul_div_right_comm]
  exact ⟨C * |g 0 0 / g 1 1|, by
    simpa only [Function.comp_def, him, mul_assoc] using hcomp⟩

/-- A strip big-O estimate gives an explicit eventual norm inequality on that strip. -/
theorem exists_norm_le_mul_exp_of_isBigO {W : Type*} [Norm W] {F : ℍ → W} {C a b : ℝ}
    (hF : F =O[atImInftyOnStrip a b] fun τ ↦ Real.exp (C * τ.im)) :
    ∃ A Y : ℝ, 0 ≤ A ∧ ∀ τ : ℍ, Y ≤ τ.im → τ.re ∈ Set.Icc a b →
      ‖F τ‖ ≤ A * Real.exp (C * τ.im) := by
  rw [isBigO_iff] at hF
  rcases hF with ⟨c, hc⟩
  obtain ⟨Y, hY⟩ := eventually_atImInftyOnStrip_iff.mp hc
  refine ⟨max c 0, Y, le_max_right _ _, fun τ hτ hstrip ↦ ?_⟩
  calc
    ‖F τ‖ ≤ c * ‖Real.exp (C * τ.im)‖ := hY τ hτ hstrip
    _ ≤ max c 0 * ‖Real.exp (C * τ.im)‖ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    _ = max c 0 * Real.exp (C * τ.im) := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- A continuous function with an eventual exponential strip bound obeys a literal exponential
bound above every prescribed positive height. -/
theorem exists_norm_le_mul_exp_of_isBigO_of_continuous {W : Type*}
    [SeminormedAddGroup W] {F : ℍ → W} {B a b : ℝ}
    (hF : F =O[atImInftyOnStrip a b] fun τ ↦ Real.exp (B * τ.im))
    (hcont : Continuous F) (C : ℝ) (hC : 0 < C) :
    ∃ A B' : ℝ, ∀ τ : ℍ, a ≤ τ.re → τ.re ≤ b → C ≤ τ.im →
      ‖F τ‖ ≤ A * Real.exp (B' * τ.im) := by
  obtain ⟨A, Y, hA, hbound⟩ := exists_norm_le_mul_exp_of_isBigO hF
  let K : Set ℍ := {τ | τ.re ∈ Set.Icc a b ∧ τ.im ∈ Set.Icc C (max C Y)}
  have hK : IsCompact K := isCompact_setOf_re_mem_Icc_im_mem_Icc hC
  obtain ⟨D, hD⟩ := hK.bddAbove_image hcont.norm.continuousOn
  refine ⟨max A |D|, max B 0, fun τ ha hb hCτ ↦ ?_⟩
  by_cases hYτ : Y ≤ τ.im
  · calc
      ‖F τ‖ ≤ A * Real.exp (B * τ.im) := hbound τ hYτ ⟨ha, hb⟩
      _ ≤ max A |D| * Real.exp (max B 0 * τ.im) := by
        have hrate : Real.exp (B * τ.im) ≤ Real.exp (max B 0 * τ.im) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) τ.im_pos.le)
        exact mul_le_mul (le_max_left _ _) hrate (Real.exp_pos _).le
          (hA.trans (le_max_left _ _))
  · have hτK : τ ∈ K := ⟨⟨ha, hb⟩, hCτ, le_max_of_le_right (le_of_not_ge hYτ)⟩
    have hnorm : ‖F τ‖ ≤ D := hD (Set.mem_image_of_mem _ hτK)
    calc
      ‖F τ‖ ≤ D := hnorm
      _ ≤ |D| := le_abs_self D
      _ ≤ max A |D| := le_max_right _ _
      _ = max A |D| * 1 := (mul_one _).symm
      _ ≤ max A |D| * Real.exp (max B 0 * τ.im) := by
        exact mul_le_mul_of_nonneg_left
          (Real.one_le_exp (mul_nonneg (le_max_right _ _) τ.im_pos.le))
          (hA.trans (le_max_left _ _))

/-- A vector-valued exponential bound in the finite product norm supplies one uniform literal
bound for every component. -/
theorem exists_forall_norm_apply_le_mul_exp_of_isBigO {ι : Type*} [Fintype ι]
    {W : Type*} [SeminormedAddCommGroup W] {F : ℍ → ι → W} {C a b : ℝ}
    (hF : F =O[atImInftyOnStrip a b] fun τ ↦ Real.exp (C * τ.im)) :
    ∃ A Y : ℝ, 0 ≤ A ∧ ∀ (j : ι) (τ : ℍ), Y ≤ τ.im → τ.re ∈ Set.Icc a b →
      ‖F τ j‖ ≤ A * Real.exp (C * τ.im) := by
  obtain ⟨A, Y, hA, hbound⟩ := exists_norm_le_mul_exp_of_isBigO hF
  exact ⟨A, Y, hA, fun j τ hτ hstrip ↦ (norm_le_pi_norm (F τ) j).trans (hbound τ hτ hstrip)⟩

/-- **From a strip bound to a bound at `i∞`.** Let `f` be `h`-periodic with `h > 0`. If
`‖f τ‖ ≤ A exp (B · Im τ)` on the half-strip `0 ≤ Re τ ≤ h`, `Im τ ≥ C`, then
`f = O(exp (B · Im τ))` at `i∞`. -/
theorem isBigO_exp_of_periodic_of_strip_bound {E : Type*} [Norm E] {h : ℝ} {f : ℍ → E}
    (hh : 0 < h) (hper : Function.Periodic (f ∘ ofComplex) h) {A B C : ℝ}
    (hbound : ∀ τ : ℍ, 0 ≤ τ.re → τ.re ≤ h → C ≤ τ.im → ‖f τ‖ ≤ A * Real.exp (B * τ.im)) :
    f =O[atImInfty] fun τ ↦ Real.exp (B * τ.im) := by
  refine Asymptotics.IsBigO.of_bound A ?_
  filter_upwards [(atImInfty_mem {τ : ℍ | C ≤ τ.im}).mpr ⟨C, fun τ hτ ↦ hτ⟩] with τ hτ
  -- Along the horizontal line through `τ`, periodicity moves `Re τ` into `[0, h)`.
  have hline : Function.Periodic (fun x : ℝ ↦ (f ∘ ofComplex) (x + τ.im * Complex.I)) h :=
    fun x ↦ by simpa only [Complex.ofReal_add, add_right_comm] using hper (x + τ.im * Complex.I)
  obtain ⟨y, hy, hfy⟩ := hline.exists_mem_Ico₀ hh τ.re
  set τ₀ : ℍ := ⟨y + τ.im * Complex.I, by simpa using τ.im_pos⟩
  have hre : τ₀.re = y := by simp [τ₀, ← coe_re]
  have him : τ₀.im = τ.im := by simp [τ₀, ← coe_im]
  have hfτ : f τ = f τ₀ := by
    have hτ : (τ.re : ℂ) + τ.im * Complex.I = τ := Complex.re_add_im (τ : ℂ)
    have hτ₀ : (y : ℂ) + τ.im * Complex.I = τ₀ := rfl
    simpa only [Function.comp_apply, hτ, hτ₀, ofComplex_apply] using hfy
  rw [hfτ, Real.norm_of_nonneg (Real.exp_pos _).le, ← him]
  exact hbound τ₀ (hre ▸ hy.1) (hre ▸ hy.2.le) (him ▸ hτ)

/-- For a matrix `σ = [a, b; c, d]` with `c ≠ 0`, the size of the automorphy factor `c τ + d` is
comparable to `Im τ` on the half-strip `0 ≤ Re τ ≤ h`, `1 ≤ Im τ`. -/
theorem norm_denom_mem_Icc {σ : SL(2, ℤ)} (hc : σ 1 0 ≠ 0) {h : ℝ} {τ : ℍ}
    (h₀ : 0 ≤ τ.re) (h₁ : τ.re ≤ h) (hτ : 1 ≤ τ.im) :
    ‖denom σ τ‖ ∈ Set.Icc τ.im ((|(σ 1 0 : ℝ)| * (h + 1) + |(σ 1 1 : ℝ)|) * τ.im) := by
  have hc₁ : (1 : ℝ) ≤ |(σ 1 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hc
  rw [ModularGroup.denom_apply]
  constructor
  · have h := Complex.abs_im_le_norm (σ 1 0 * τ + σ 1 1)
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
      add_zero, coe_im, abs_mul, abs_of_pos τ.im_pos] at h
    exact (le_mul_of_one_le_left τ.im_pos.le hc₁).trans h
  · have hnorm : ‖(τ : ℂ)‖ ≤ h + τ.im := (Complex.norm_le_abs_re_add_abs_im _).trans
      (by rw [coe_re, coe_im, abs_of_nonneg h₀, abs_of_pos τ.im_pos]; gcongr)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_intCast, Complex.norm_intCast]
    calc _ ≤ |(σ 1 0 : ℝ)| * (h + τ.im) + |(σ 1 1 : ℝ)| := by gcongr
      _ ≤ |(σ 1 0 : ℝ)| * (h * τ.im + τ.im) + |(σ 1 1 : ℝ)| * τ.im := by
        gcongr
        · exact le_mul_of_one_le_right (h₀.trans h₁) hτ
        · exact le_mul_of_one_le_right (abs_nonneg _) hτ
      _ = _ := by ring

/-- **From growth near the real line to growth at the cusps.** Let `‖f τ‖ ≤ C exp (M / Im τ)` for
small `Im τ`, and let `σ = [a, b; c, d]` with `c ≠ 0`. Then `f (σ τ)` grows at most exponentially in
`Im τ` on the half-strip `0 ≤ Re τ ≤ h`. -/
theorem norm_smul_le_exp_of_norm_le_exp_div_im {E : Type*} [Norm E] {f : ℍ → E} {C M δ : ℝ}
    (hδ : 0 < δ) (hf : ∀ τ : ℍ, τ.im < δ → ‖f τ‖ ≤ C * Real.exp (M / τ.im)) {σ : SL(2, ℤ)}
    (hc : σ 1 0 ≠ 0) {h : ℝ} {τ : ℍ} (h₀ : 0 ≤ τ.re) (h₁ : τ.re ≤ h)
    (hτ : max 1 (δ⁻¹ + 1) ≤ τ.im) :
    ‖f (σ • τ)‖ ≤
      |C| * Real.exp (|M| * (|(σ 1 0 : ℝ)| * (h + 1) + |(σ 1 1 : ℝ)|) ^ 2 * τ.im) := by
  have hτ₁ : 1 ≤ τ.im := (le_max_left _ _).trans hτ
  obtain ⟨hlow, hup⟩ := norm_denom_mem_Icc hc h₀ h₁ hτ₁
  have hdn : 1 ≤ ‖denom σ τ‖ := hτ₁.trans hlow
  have him : (σ • τ).im = τ.im / ‖denom σ τ‖ ^ 2 := by
    rw [ModularGroup.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq]
  have hsmall : (σ • τ).im < δ := by
    rw [him, div_lt_iff₀ (by positivity)]
    have h2 : 1 < δ * τ.im := by
      rw [← mul_inv_cancel₀ hδ.ne']
      exact mul_lt_mul_of_pos_left ((lt_add_one _).trans_le ((le_max_right _ _).trans hτ)) hδ
    calc τ.im < δ * τ.im * τ.im := lt_mul_of_one_lt_left τ.im_pos h2
      _ ≤ δ * ‖denom σ τ‖ ^ 2 := by rw [mul_assoc, ← sq]; gcongr
  refine (hf _ hsmall).trans ?_
  gcongr
  · exact le_abs_self C
  · rw [him, div_div_eq_mul_div, div_le_iff₀ τ.im_pos]
    set A : ℝ := |(σ 1 0 : ℝ)| * (h + 1) + |(σ 1 1 : ℝ)|
    calc M * ‖denom σ τ‖ ^ 2 ≤ |M| * (A * τ.im) ^ 2 := by gcongr; exact le_abs_self M
      _ = _ := by ring

/-- **From a bound at `i∞` to a strip bound.** If `f` is continuous and
`f = O(exp (B · Im τ))` at `i∞`, then `f` has an exponential bound
`‖f τ‖ ≤ A exp (B' · Im τ)` on every half-strip `a ≤ Re τ ≤ b`, `Im τ ≥ C`, with `C > 0`.

This is the special case of `exists_norm_le_mul_exp_of_isBigO_of_continuous` in which the
hypothesis holds on all of `atImInfty` rather than only on the strip filter, which is smaller. -/
theorem exists_strip_bound_of_isBigO_exp {E : Type*} [SeminormedAddGroup E] {f : ℍ → E}
    (hf : Continuous f) {B : ℝ} (hB : f =O[atImInfty] fun τ ↦ Real.exp (B * τ.im))
    (a b : ℝ) {C : ℝ} (hC : 0 < C) :
    ∃ A B' : ℝ, ∀ τ : ℍ, a ≤ τ.re → τ.re ≤ b → C ≤ τ.im →
      ‖f τ‖ ≤ A * Real.exp (B' * τ.im) :=
  exists_norm_le_mul_exp_of_isBigO_of_continuous
    (hB.mono ((atImInftyOnStrip_def a b).le.trans inf_le_left)) hf C hC

/-- Real translation preserves the filter at infinity on the upper half-plane. -/
theorem tendsto_vadd_atImInfty (r : ℝ) :
    Filter.Tendsto (fun τ : ℍ ↦ r +ᵥ τ) atImInfty atImInfty := by
  simpa only [UpperHalfPlane.upperRightHom_smul] using
    tendsto_smul_atImInfty (g := Matrix.GeneralLinearGroup.upperRightHom r)
      (by simp [Matrix.GeneralLinearGroup.upperRightHom_apply])

/-- The cusp limit of a map that is quasi-periodic under a real translation is fixed by its
monodromy `U` when `U` is continuous at that limit. -/
theorem map_eq_of_translation_tendsto {V : Type*} [TopologicalSpace V] [T2Space V]
    (U : V → V) {h : ℝ} {H : UpperHalfPlane → V} {v : V}
    (hU : ContinuousAt U v) (htrans : ∀ z, H (h +ᵥ z) = U (H z))
    (hlim : Filter.Tendsto H atImInfty (nhds v)) : U v = v := by
  exact tendsto_nhds_unique (hU.tendsto.comp hlim)
    ((hlim.comp (tendsto_vadd_atImInfty h)).congr' (Filter.Eventually.of_forall htrans))

end TauCeti.UpperHalfPlane
