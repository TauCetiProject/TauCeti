/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Order.SuccPred.IntervalSucc
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.MeasureTheory.Group.Translation.Stabilizer
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.Lebesgue.BiUnion
import TauCeti.MeasureTheory.Integral.Lebesgue.Exhaustion
import TauCeti.MeasureTheory.Measure.Ball.Semicontinuity
import TauCeti.MeasureTheory.Measure.Prod.ShiftBall
import TauCeti.MeasureTheory.Measure.Prod.Translation
import TauCeti.MeasureTheory.Measure.Prod.WithDensity
import TauCeti.Order.Interval.Finite

/-!
# Lebesgue integrals over a strip by exhaustion

The strip `ℝ × T` is exhausted by the increasing rectangles `[-n, n] × T`
(`TauCeti.iUnion_Icc_neg_prod`), so the lower Lebesgue integrals of an `ℝ≥0∞`-valued function over
these rectangles converge to its lower Lebesgue integral over the strip
(`TauCeti.tendsto_setLIntegral_Icc_neg_prod`). In particular a common bound for the integrals over
the half-strips `(-j, ∞) × T` for large `j` bounds the integral over the strip
(`TauCeti.setLIntegral_univ_prod_le_of_eventually_Ioi_neg_prod_le`), and for parts `A × T` of an
infinite strip, a common bound for the integrals over `(A ∩ [-n, n]) × T` for large `n` bounds the
integral over `A × T` (`TauCeti.setLIntegral_prod_le_of_eventually_inter_Icc_neg`). If the lower
Lebesgue integral of an `ℝ≥0∞`-valued function over `[-n, n] × T` is eventually
`ENNReal.ofReal (F(n) - F(-n))` for a real function `F` with limits `A₁` at `-∞` and `A₂` at `∞`,
then its integral over the whole strip is `ENNReal.ofReal (A₂ - A₁)`
(`TauCeti.setLIntegral_univ_prod_eq_ofReal_of_tendsto`). Since `ENNReal.ofReal` truncates at zero,
this is `A₂ - A₁` when `A₁ ≤ A₂` and `0` otherwise. More generally, a correction term `G(n)`
converging to `L` may be subtracted on each rectangle, giving `ENNReal.ofReal (A₂ - A₁ - L)`
(`TauCeti.setLIntegral_univ_prod_eq_ofReal_of_tendsto_sub`); the correction term is typically the
integral over `[-n, n] × T` of a function `g` integrable on the strip, and then `L` is the integral
of `g` over the strip (`TauCeti.tendsto_setIntegral_Icc_neg_prod`,
`TauCeti.setLIntegral_univ_prod_eq_ofReal_of_tendsto_sub_integral`).
Likewise the half-strip `[b, ∞) × T` is exhausted by the increasing rectangles `[b, b + n] × T`
(`TauCeti.monotone_Icc_add_prod`, `TauCeti.iUnion_Icc_add_prod`): if the integral over
`[b, b + n] × T` is eventually `ENNReal.ofReal (F(b + n) - F(b))` and `F` tends to `L` at `∞`,
then the integral over the half-strip is `ENNReal.ofReal (L - F(b))`
(`TauCeti.setLIntegral_Ici_prod_eq_ofReal_of_tendsto`), and symmetrically for the half-strip
`(-∞, b] × T` and a limit of `F` at `-∞` (`TauCeti.setLIntegral_Iic_prod_eq_ofReal_of_tendsto`).
On either half-strip, a convergent correction term, or the integral of a function integrable on the
half-strip (`TauCeti.tendsto_setIntegral_Icc_prod_setIntegral_Ici_prod`,
`TauCeti.tendsto_setIntegral_Icc_prod_setIntegral_Iic_prod`), may be subtracted on each rectangle
(`TauCeti.setLIntegral_Ici_prod_eq_ofReal_of_tendsto_sub`,
`TauCeti.setLIntegral_Ici_prod_eq_ofReal_of_tendsto_sub_integral`,
`TauCeti.setLIntegral_Iic_prod_eq_ofReal_of_tendsto_sub`,
`TauCeti.setLIntegral_Iic_prod_eq_ofReal_of_tendsto_sub_integral`).

This is the passage from the energy identity on finite rectangles to the energy of a
holomorphic strip or a Floer cylinder, whose energy is the difference of the limiting actions at
its two ends, and of a Floer half-cylinder at either end.

Let `μ` be a measure invariant under the translation `(s, t) ↦ (s + c, t)` with `c ≠ 0`, and let a
function have period `c` in the first variable almost everywhere for the restriction of `μ` to the
strip `ℝ × T`. Its integrals over the sets `A × T` define a measure on `ℝ` invariant under
translation by `c`. If its integral over the strip is finite, this measure is finite and hence zero,
so the integral over the strip vanishes (`TauCeti.setLIntegral_univ_prod_eq_zero_of_periodic`). For
Lebesgue measure and a closed strip `ℝ × [a, b]` of the plane, periodicity almost everywhere for the
restriction to the open strip `ℝ × (a, b)` is enough
(`TauCeti.setLIntegral_univ_prod_Icc_eq_zero_of_periodic`). For the energy
density of a Floer cylinder this says that a finite-energy cylinder invariant under a nontrivial
translation has zero energy.

For a function on `α × ℝ` of period `c` in the second variable, as the energy density of a Floer
cylinder is, the integrals over all horizontal bands `S × [τ, τ + c]` agree
(`TauCeti.setLIntegral_prod_Icc_add_eq_of_periodic`), with no measurability or s-finiteness
assumption; for `c ≤ 0` the bands are null or empty and both integrals vanish. It is enough that the
function is periodic almost everywhere for the restriction of the product measure to `S × ℝ`. The
integral over `k` consecutive periods `S × [τ, τ + k c]` is therefore `k` times the integral over
one period (`TauCeti.setLIntegral_prod_Icc_add_natCast_mul_eq_of_periodic`). If `T` lies in
`[τ, τ + k c]`, the integral over `S × T` is at most `k` times the integral over one period
(`TauCeti.setLIntegral_prod_le_natCast_mul_of_periodic`, and
`TauCeti.setLIntegral_prod_le_natCast_mul_of_periodic_one` for the period one).

Let `r ≥ 0`. Cutting the strip `ℝ × T` into the windows `(c - r, c + r) × T` for all centres
`c ∈ ℝ` and integrating over `c` counts every point of the strip `2 r` times: the window integrals
of any `ℝ≥0∞`-valued function are lower semicontinuous
(`TauCeti.lowerSemicontinuous_setLIntegral_Ioo_sub_add_prod`) and hence measurable
(`TauCeti.measurable_setLIntegral_Ioo_sub_add_prod`) in `c`, and their integral over `c` is `2 r`
times its integral over the strip (`TauCeti.lintegral_setLIntegral_Ioo_sub_add_prod`), with no
measurability or s-finiteness assumption. This reduces an estimate on the strip to estimates on
windows with constants independent of `c`.

A function with finite integral over a set `E` has small integral over the parts of `E` far out
along the strip: its integrals over sets that eventually lie in `E` and outside every band
`|z.1| < R` tend to zero (`TauCeti.tendsto_setLIntegral_of_eventually_subset`). Applied to
windows `[a + s_k, b + s_k] × T` with `|s_k| → ∞`, this says that a half-cylinder of finite energy
carries less and less energy over its translated windows, since such windows eventually lie
outside every band (`TauCeti.eventually_Icc_add_prod_subset_inter`). The translates
`z + (s_k, 0)` of each point `z` of the strip then also eventually lie in `E`
(`TauCeti.eventually_add_mem_of_eventually_Icc_prod_subset`). If the integrals over the windows
`(aₖ + ρ, bₖ - ρ) × T` are eventually less than `ε` for some `ρ`, and eventually `aₖ ≤ a'ₖ + C` and
`b'ₖ ≤ bₖ + C`, then the integrals over the windows `(a'ₖ + ρ', b'ₖ - ρ') × T` are eventually less
than `ε` for some `ρ'`, which may be larger than `ρ`
(`TauCeti.exists_eventually_lintegral_Ioo_prod_lt_of_le`).

Three elementary facts locate the integral along a strip by means of windows `(s, s + ℓ) × T` of a
fixed length. If the integral over `N` consecutive windows is less than `N κ`, one of them carries
less than `κ` (`TauCeti.exists_setLIntegral_Ioo_add_prod_lt_of_lt_mul`). If `a + ℓ ≤ b` and every
window of length `ℓ` in `(a, b)` carries less than `δ`, so does every shorter one
(`TauCeti.setLIntegral_Ioo_add_prod_lt_of_le`). And let `S` be a finite set of heights and `R > 0`.
Call `p < q` in `[a, b]` consecutive when `p` is `a` or in `S`, `q` is `b` or in `S`, and no height
in `S` lies strictly between them; this includes the gaps adjacent to either end. If each part
`[p + R, q - R] × T` between consecutive `p < q` carries at most `κ`, then the part of
`[a + R, b - R] × T` at distance at least `R` from every height in `S` carries at most
`(S.card + 1) κ` (`TauCeti.setLIntegral_prod_le_of_forall_consecutive`).

If the integrals of `‖g‖²` over the bands `[s - c, s + c] × [0, 1]` of the plane tend to zero as
`s → ∞`, then so do those of `‖f + g‖²` for `f` tending to zero uniformly in the second variable
(`TauCeti.tendsto_setLIntegral_enorm_add_sq`).
-/

public section

namespace TauCeti

open Function MeasureTheory Set Filter Topology
open scoped ENNReal

/-! ### Exhaustion of strips and half-strips -/

/-- The rectangles `[-n, n] × T` increase with `n`. -/
theorem monotone_Icc_neg_prod {β : Type*} (T : Set β) :
    Monotone fun n : ℕ ↦ Icc (-(n : ℝ)) n ×ˢ T := fun _ _ hmn ↦
  prod_mono (Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr hmn)) (Nat.cast_le.mpr hmn)) le_rfl

/-- The rectangles `[-n, n] × T` exhaust the strip `ℝ × T`. -/
theorem iUnion_Icc_neg_prod {β : Type*} (T : Set β) :
    ⋃ n : ℕ, Icc (-(n : ℝ)) n ×ˢ T = (univ : Set ℝ) ×ˢ T := by
  refine (iUnion_subset fun n ↦ prod_mono (subset_univ _) le_rfl).antisymm fun z hz ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_ge |z.1|
  exact mem_iUnion.mpr ⟨n, ⟨abs_le.mp hn, hz.2⟩⟩

/-- The rectangles `[b, b + n] × T` increase with `n`. -/
theorem monotone_Icc_add_prod {β : Type*} (b : ℝ) (T : Set β) :
    Monotone fun n : ℕ ↦ Icc b (b + n) ×ˢ T := fun _ _ hmn ↦
  Set.prod_mono (Icc_subset_Icc le_rfl (by simpa using hmn)) le_rfl

/-- The rectangles `[b, b + n] × T` exhaust the half-strip `[b, ∞) × T`. -/
theorem iUnion_Icc_add_prod {β : Type*} (b : ℝ) (T : Set β) :
    ⋃ n : ℕ, Icc b (b + n) ×ˢ T = Ici b ×ˢ T := by
  rw [← iUnion_prod_const, iUnion_Icc_eq_Ici_self_iff.2 fun x _ ↦ ?_]
  exact (exists_nat_ge (x - b)).imp fun _ ↦ sub_le_iff_le_add'.1

/-- The rectangles `[b - n, b] × T` increase with `n`. -/
theorem monotone_Icc_sub_prod {β : Type*} (b : ℝ) (T : Set β) :
    Monotone fun n : ℕ ↦ Icc (b - n) b ×ˢ T := fun _ _ hmn ↦
  Set.prod_mono (Icc_subset_Icc (sub_le_sub_left (Nat.cast_le.2 hmn) b) le_rfl) le_rfl

/-- The rectangles `[b - n, b] × T` exhaust the half-strip `(-∞, b] × T`. -/
theorem iUnion_Icc_sub_prod {β : Type*} (b : ℝ) (T : Set β) :
    ⋃ n : ℕ, Icc (b - n) b ×ˢ T = Iic b ×ˢ T := by
  rw [← iUnion_prod_const, iUnion_Icc_eq_Iic_self_iff.2 fun x _ ↦ ?_]
  exact (exists_nat_ge (b - x)).imp fun _ ↦ sub_le_comm.1

/-- The lower Lebesgue integrals of an `ℝ≥0∞`-valued function `f` over the rectangles
`[-n, n] × T` converge to its lower Lebesgue integral over the strip `ℝ × T`. -/
theorem tendsto_setLIntegral_Icc_neg_prod {β : Type*} [MeasurableSpace β]
    (μ : Measure (ℝ × β)) (T : Set β) (f : ℝ × β → ℝ≥0∞) :
    Tendsto (fun n : ℕ ↦ ∫⁻ z in Icc (-(n : ℝ)) n ×ˢ T, f z ∂μ) atTop
      (𝓝 (∫⁻ z in (univ : Set ℝ) ×ˢ T, f z ∂μ)) := by
  rw [← iUnion_Icc_neg_prod]
  exact tendsto_setLIntegral_of_monotone (monotone_Icc_neg_prod T)

/-- The lower Lebesgue integral of a function over the strip `ℝ × T` is bounded by a common bound of
its integrals over the half-strips `(-j, ∞) × T` for large `j`. -/
theorem setLIntegral_univ_prod_le_of_eventually_Ioi_neg_prod_le {β : Type*} [MeasurableSpace β]
    {μ : Measure (ℝ × β)} {T : Set β} {f : ℝ × β → ℝ≥0∞} {C : ℝ≥0∞}
    (h : ∀ᶠ j : ℕ in atTop, ∫⁻ z in Ioi (-(j : ℝ)) ×ˢ T, f z ∂μ ≤ C) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ T, f z ∂μ ≤ C := by
  refine le_of_tendsto (tendsto_setLIntegral_Icc_neg_prod μ T f) ?_
  filter_upwards [(tendsto_add_atTop_nat 1).eventually h] with j hj
  refine (lintegral_mono_set (prod_mono (fun s hs ↦ ?_) subset_rfl)).trans hj
  rw [mem_Ioi, Nat.cast_succ]
  linarith [hs.1]

/-- The integral of `f` over a part `A × T` of a strip is bounded by a common bound of its integrals
over the parts of `A × T` in the bands `[-n, n] × T` for large `n`. -/
theorem setLIntegral_prod_le_of_eventually_inter_Icc_neg {β : Type*} [MeasurableSpace β]
    {μ : Measure (ℝ × β)} {T : Set β} {f : ℝ × β → ℝ≥0∞} {A : Set ℝ} {C : ℝ≥0∞}
    (h : ∀ᶠ n : ℕ in atTop, ∫⁻ z in (A ∩ Icc (-(n : ℝ)) n) ×ˢ T, f z ∂μ ≤ C) :
    ∫⁻ z in A ×ˢ T, f z ∂μ ≤ C :=
  setLIntegral_le_of_forall_inter_le (monotone_Icc_neg_prod T)
    ((prod_mono (subset_univ A) subset_rfl).trans (iUnion_Icc_neg_prod T).symm.subset)
    tendsto_const_nhds (h.mono fun n hn ↦ by rwa [prod_inter_prod, inter_self])

/-- The integrals of a function `g` integrable on the strip `ℝ × T` over the rectangles
`[-n, n] × T` converge to its integral over the strip. No measurability of `T` is assumed. -/
theorem tendsto_setIntegral_Icc_neg_prod {β E : Type*} [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure (ℝ × β)} {T : Set β}
    {g : ℝ × β → E} (hg : IntegrableOn g ((univ : Set ℝ) ×ˢ T) μ) :
    Tendsto (fun n : ℕ ↦ ∫ z in Icc (-(n : ℝ)) n ×ˢ T, g z ∂μ) atTop
      (𝓝 (∫ z in (univ : Set ℝ) ×ˢ T, g z ∂μ)) :=
  tendsto_setIntegral_Icc_prod (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    tendsto_natCast_atTop_atTop hg

/-- **Integrals over a strip by exhaustion, with a correction term.** If the integral of `f` over
each rectangle `[-n, n] × T` is eventually `ENNReal.ofReal (F(n) - F(-n) - G(n))`, where `F` tends
to `A₁` at `-∞` and to `A₂` at `∞` and `G(n)` tends to `L`, then the integral of `f` over the strip
`ℝ × T` is `ENNReal.ofReal (A₂ - A₁ - L)`. -/
theorem setLIntegral_univ_prod_eq_ofReal_of_tendsto_sub {β : Type*} [MeasurableSpace β]
    {μ : Measure (ℝ × β)} {T : Set β} {f : ℝ × β → ℝ≥0∞} {F : ℝ → ℝ} {G : ℕ → ℝ} {A₁ A₂ L : ℝ}
    (hE : ∀ᶠ n : ℕ in atTop,
      ∫⁻ z in Icc (-(n : ℝ)) n ×ˢ T, f z ∂μ = ENNReal.ofReal (F n - F (-n) - G n))
    (hbot : Tendsto F atBot (𝓝 A₁)) (htop : Tendsto F atTop (𝓝 A₂))
    (hG : Tendsto G atTop (𝓝 L)) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ T, f z ∂μ = ENNReal.ofReal (A₂ - A₁ - L) :=
  tendsto_nhds_unique (tendsto_setLIntegral_Icc_neg_prod μ T f) <|
    ((ENNReal.continuous_ofReal.tendsto _).comp
      (((htop.comp tendsto_natCast_atTop_atTop).sub
        (hbot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))).sub hG)).congr'
      (hE.mono fun _ h ↦ h.symm)

/-- **Integrals over a strip by exhaustion.** If the integral of `f` over each rectangle
`[-n, n] × T` is eventually `ENNReal.ofReal (F(n) - F(-n))`, where `F` tends to `A₁` at `-∞` and
to `A₂` at `∞`, then the integral of `f` over the strip `ℝ × T` is `ENNReal.ofReal (A₂ - A₁)`,
that is `A₂ - A₁` truncated at zero. -/
theorem setLIntegral_univ_prod_eq_ofReal_of_tendsto {β : Type*} [MeasurableSpace β]
    {μ : Measure (ℝ × β)} {T : Set β} {f : ℝ × β → ℝ≥0∞} {F : ℝ → ℝ} {A₁ A₂ : ℝ}
    (hE : ∀ᶠ n : ℕ in atTop,
      ∫⁻ z in Icc (-(n : ℝ)) n ×ˢ T, f z ∂μ = ENNReal.ofReal (F n - F (-n)))
    (hbot : Tendsto F atBot (𝓝 A₁)) (htop : Tendsto F atTop (𝓝 A₂)) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ T, f z ∂μ = ENNReal.ofReal (A₂ - A₁) := by
  simpa using setLIntegral_univ_prod_eq_ofReal_of_tendsto_sub (G := 0) (L := 0)
    (by simpa using hE) hbot htop tendsto_const_nhds

/-- **Integrals over a strip by exhaustion, with an integral correction term.** Let `g` be
integrable on the strip `ℝ × T`. If the integral of `f` over each rectangle `[-n, n] × T` is
eventually `ENNReal.ofReal (F(n) - F(-n) - ∫_{[-n, n] × T} g)`, where `F` tends to `A₁` at `-∞`
and to `A₂` at `∞`, then the integral of `f` over the strip is
`ENNReal.ofReal (A₂ - A₁ - ∫_{ℝ × T} g)`. -/
theorem setLIntegral_univ_prod_eq_ofReal_of_tendsto_sub_integral {β : Type*} [MeasurableSpace β]
    {μ : Measure (ℝ × β)} {T : Set β} {f : ℝ × β → ℝ≥0∞} {g : ℝ × β → ℝ}
    {F : ℝ → ℝ} {A₁ A₂ : ℝ} (hg : IntegrableOn g ((univ : Set ℝ) ×ˢ T) μ)
    (hE : ∀ᶠ n : ℕ in atTop, ∫⁻ z in Icc (-(n : ℝ)) n ×ˢ T, f z ∂μ =
      ENNReal.ofReal (F n - F (-n) - ∫ z in Icc (-(n : ℝ)) n ×ˢ T, g z ∂μ))
    (hbot : Tendsto F atBot (𝓝 A₁)) (htop : Tendsto F atTop (𝓝 A₂)) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ T, f z ∂μ =
      ENNReal.ofReal (A₂ - A₁ - ∫ z in (univ : Set ℝ) ×ˢ T, g z ∂μ) :=
  setLIntegral_univ_prod_eq_ofReal_of_tendsto_sub hE hbot htop
    (tendsto_setIntegral_Icc_neg_prod hg)

/-- **Integrals over a half-strip by exhaustion, with a correction term.** If the integral of `f`
over each rectangle `[b, b + n] × T` is eventually `ENNReal.ofReal (F(b + n) - F(b) - G(n))`, where
`F` tends to `L` at `∞` and `G(n)` tends to `K`, then the integral of `f` over the half-strip
`[b, ∞) × T` is `ENNReal.ofReal (L - F(b) - K)`. -/
theorem setLIntegral_Ici_prod_eq_ofReal_of_tendsto_sub {β : Type*} [MeasurableSpace β]
    {μ : Measure (ℝ × β)} {T : Set β} {f : ℝ × β → ℝ≥0∞} {F : ℝ → ℝ} {G : ℕ → ℝ} {b L K : ℝ}
    (hE : ∀ᶠ n : ℕ in atTop,
      ∫⁻ z in Icc b (b + n) ×ˢ T, f z ∂μ = ENNReal.ofReal (F (b + n) - F b - G n))
    (htop : Tendsto F atTop (𝓝 L)) (hG : Tendsto G atTop (𝓝 K)) :
    ∫⁻ z in Ici b ×ˢ T, f z ∂μ = ENNReal.ofReal (L - F b - K) := by
  have hlim := tendsto_setLIntegral_of_monotone (μ := μ) (f := f) (monotone_Icc_add_prod b T)
  rw [iUnion_Icc_add_prod] at hlim
  exact tendsto_nhds_unique hlim <|
    ((ENNReal.continuous_ofReal.tendsto _).comp
      (((htop.comp (tendsto_atTop_add_const_left _ b tendsto_natCast_atTop_atTop)).sub_const _).sub
        hG)).congr' (hE.mono fun _ h ↦ h.symm)

/-- **Integrals over a half-strip by exhaustion.** If the integral of `f` over each rectangle
`[b, b + n] × T` is eventually `ENNReal.ofReal (F(b + n) - F(b))`, where `F` tends to `L` at `∞`,
then the integral of `f` over the half-strip `[b, ∞) × T` is `ENNReal.ofReal (L - F(b))`, that is
`L - F(b)` truncated at zero. -/
theorem setLIntegral_Ici_prod_eq_ofReal_of_tendsto {β : Type*} [MeasurableSpace β]
    {μ : Measure (ℝ × β)} {T : Set β} {f : ℝ × β → ℝ≥0∞} {F : ℝ → ℝ} {b L : ℝ}
    (hE : ∀ᶠ n : ℕ in atTop,
      ∫⁻ z in Icc b (b + n) ×ˢ T, f z ∂μ = ENNReal.ofReal (F (b + n) - F b))
    (htop : Tendsto F atTop (𝓝 L)) :
    ∫⁻ z in Ici b ×ˢ T, f z ∂μ = ENNReal.ofReal (L - F b) := by
  simpa using setLIntegral_Ici_prod_eq_ofReal_of_tendsto_sub (G := 0) (K := 0)
    (by simpa using hE) htop tendsto_const_nhds

/-- **Integrals over a half-strip by exhaustion, with an integral correction term.** Let `g` be
integrable on the half-strip `[b, ∞) × T`. If the integral of `f` over each rectangle
`[b, b + n] × T` is eventually `ENNReal.ofReal (F(b + n) - F(b) - ∫_{[b, b + n] × T} g)`, where `F`
tends to `L` at `∞`, then the integral of `f` over the half-strip is
`ENNReal.ofReal (L - F(b) - ∫_{[b, ∞) × T} g)`. -/
theorem setLIntegral_Ici_prod_eq_ofReal_of_tendsto_sub_integral {β : Type*} [MeasurableSpace β]
    {μ : Measure (ℝ × β)} {T : Set β} {f : ℝ × β → ℝ≥0∞} {g : ℝ × β → ℝ}
    {F : ℝ → ℝ} {b L : ℝ} (hg : IntegrableOn g (Ici b ×ˢ T) μ)
    (hE : ∀ᶠ n : ℕ in atTop, ∫⁻ z in Icc b (b + n) ×ˢ T, f z ∂μ =
      ENNReal.ofReal (F (b + n) - F b - ∫ z in Icc b (b + n) ×ˢ T, g z ∂μ))
    (htop : Tendsto F atTop (𝓝 L)) :
    ∫⁻ z in Ici b ×ˢ T, f z ∂μ = ENNReal.ofReal (L - F b - ∫ z in Ici b ×ˢ T, g z ∂μ) :=
  setLIntegral_Ici_prod_eq_ofReal_of_tendsto_sub hE htop
    (tendsto_setIntegral_Icc_prod_setIntegral_Ici_prod
      (tendsto_atTop_add_const_left _ b tendsto_natCast_atTop_atTop) hg)

/-- **Integrals over a negative half-strip by exhaustion, with a correction term.** If the integral
of `f` over each rectangle `[b - n, b] × T` is eventually
`ENNReal.ofReal (F(b) - F(b - n) - G(n))`, where `F` tends to `L` at `-∞` and `G(n)` tends to `K`,
then the integral of `f` over the half-strip `(-∞, b] × T` is `ENNReal.ofReal (F(b) - L - K)`. -/
theorem setLIntegral_Iic_prod_eq_ofReal_of_tendsto_sub {β : Type*} [MeasurableSpace β]
    {μ : Measure (ℝ × β)} {T : Set β} {f : ℝ × β → ℝ≥0∞} {F : ℝ → ℝ} {G : ℕ → ℝ} {b L K : ℝ}
    (hE : ∀ᶠ n : ℕ in atTop,
      ∫⁻ z in Icc (b - n) b ×ˢ T, f z ∂μ = ENNReal.ofReal (F b - F (b - n) - G n))
    (hbot : Tendsto F atBot (𝓝 L)) (hG : Tendsto G atTop (𝓝 K)) :
    ∫⁻ z in Iic b ×ˢ T, f z ∂μ = ENNReal.ofReal (F b - L - K) := by
  have hlim := tendsto_setLIntegral_of_monotone (μ := μ) (f := f) (monotone_Icc_sub_prod b T)
  rw [iUnion_Icc_sub_prod] at hlim
  exact tendsto_nhds_unique hlim <|
    ((ENNReal.continuous_ofReal.tendsto _).comp
      (((hbot.comp (tendsto_atBot_add_const_left _ b
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))).const_sub _).sub hG)).congr'
      (hE.mono fun _ h ↦ h.symm)

/-- **Integrals over a negative half-strip by exhaustion.** If the integral of `f` over each
rectangle `[b - n, b] × T` is eventually `ENNReal.ofReal (F(b) - F(b - n))`, where `F` tends to `L`
at `-∞`, then the integral of `f` over the half-strip `(-∞, b] × T` is `ENNReal.ofReal (F(b) - L)`,
that is `F(b) - L` truncated at zero. -/
theorem setLIntegral_Iic_prod_eq_ofReal_of_tendsto {β : Type*} [MeasurableSpace β]
    {μ : Measure (ℝ × β)} {T : Set β} {f : ℝ × β → ℝ≥0∞} {F : ℝ → ℝ} {b L : ℝ}
    (hE : ∀ᶠ n : ℕ in atTop,
      ∫⁻ z in Icc (b - n) b ×ˢ T, f z ∂μ = ENNReal.ofReal (F b - F (b - n)))
    (hbot : Tendsto F atBot (𝓝 L)) :
    ∫⁻ z in Iic b ×ˢ T, f z ∂μ = ENNReal.ofReal (F b - L) := by
  simpa using setLIntegral_Iic_prod_eq_ofReal_of_tendsto_sub (G := 0) (K := 0)
    (by simpa using hE) hbot tendsto_const_nhds

/-- **Integrals over a negative half-strip by exhaustion, with an integral correction term.** Let
`g` be integrable on the half-strip `(-∞, b] × T`. If the integral of `f` over each rectangle
`[b - n, b] × T` is eventually `ENNReal.ofReal (F(b) - F(b - n) - ∫_{[b - n, b] × T} g)`, where `F`
tends to `L` at `-∞`, then the integral of `f` over the half-strip is
`ENNReal.ofReal (F(b) - L - ∫_{(-∞, b] × T} g)`. -/
theorem setLIntegral_Iic_prod_eq_ofReal_of_tendsto_sub_integral {β : Type*} [MeasurableSpace β]
    {μ : Measure (ℝ × β)} {T : Set β} {f : ℝ × β → ℝ≥0∞} {g : ℝ × β → ℝ}
    {F : ℝ → ℝ} {b L : ℝ} (hg : IntegrableOn g (Iic b ×ˢ T) μ)
    (hE : ∀ᶠ n : ℕ in atTop, ∫⁻ z in Icc (b - n) b ×ˢ T, f z ∂μ =
      ENNReal.ofReal (F b - F (b - n) - ∫ z in Icc (b - n) b ×ˢ T, g z ∂μ))
    (hbot : Tendsto F atBot (𝓝 L)) :
    ∫⁻ z in Iic b ×ˢ T, f z ∂μ = ENNReal.ofReal (F b - L - ∫ z in Iic b ×ˢ T, g z ∂μ) :=
  setLIntegral_Iic_prod_eq_ofReal_of_tendsto_sub hE hbot
    (tendsto_setIntegral_Icc_prod_setIntegral_Iic_prod (tendsto_atBot_add_const_left _ b
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)) hg)

/-! ### Periodic functions on a strip -/

/-- **Periodic functions on a strip.** Let `μ` be a measure on `ℝ × β` invariant under the
translation `(s, t) ↦ (s + c, t)` for some `c ≠ 0`, and let `f` satisfy `f (s + c, t) = f (s, t)`
almost everywhere for the restriction of `μ` to a strip `ℝ × T`. If the integral of `f` over the
strip is finite, then it is zero. No measurability of `f` or `T` is assumed. -/
theorem setLIntegral_univ_prod_eq_zero_of_periodic {β : Type*} [MeasurableSpace β]
    {μ : Measure (ℝ × β)} {T : Set β} {f : ℝ × β → ℝ≥0∞} {c : ℝ} (hc : c ≠ 0)
    (hμ : MeasurePreserving (fun z : ℝ × β ↦ (z.1 + c, z.2)) μ μ)
    (hf : ∀ᵐ z ∂μ.restrict ((univ : Set ℝ) ×ˢ T), f (z.1 + c, z.2) = f z)
    (hfin : ∫⁻ z in (univ : Set ℝ) ×ˢ T, f z ∂μ ≠ ∞) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ T, f z ∂μ = 0 := by
  -- The integrals over `A × T` define a finite measure on `ℝ` invariant under translation by `c`.
  set ρ : Measure ℝ := ((μ.restrict ((univ : Set ℝ) ×ˢ T)).withDensity f).fst
  have hρ {A : Set ℝ} (hA : MeasurableSet A) : ρ A = ∫⁻ z in A ×ˢ T, f z ∂μ := by
    rw [Measure.fst_withDensity_restrict_set_prod_apply μ f univ T hA, inter_univ]
  have hfinite : IsFiniteMeasure ρ := ⟨by rw [hρ .univ]; exact hfin.lt_top⟩
  have hshift : MeasurableEmbedding fun z : ℝ × β ↦ (z.1 + c, z.2) :=
    (measurableEmbedding_addRight c).prodMap MeasurableEmbedding.id
  have hinv : MeasurePreserving (· + c) ρ ρ := by
    refine ⟨measurable_add_const c, Measure.ext fun A hA ↦ ?_⟩
    rw [Measure.map_apply (measurable_add_const c) hA, hρ (measurable_add_const c hA), hρ hA]
    exact (lintegral_congr_ae (ae_restrict_of_ae_restrict_of_subset
      (prod_mono (subset_univ _) subset_rfl) hf)).symm.trans
        (hμ.setLIntegral_comp_preimage_emb hshift f (A ×ˢ T))
  rw [← hρ .univ, Measure.measure_univ_eq_zero]
  -- A nonzero finite measure on `ℝ` is not invariant under a nontrivial translation.
  by_contra h
  have : NeZero ρ := ⟨h⟩
  exact hc (ρ.eq_of_map_add_const_eq (by simpa using hinv.map_eq))

/-- **Periodic functions on a closed strip of the plane.** Let `c ≠ 0` and `f (s + c, t) = f (s, t)`
almost everywhere for the restriction of Lebesgue measure to the open strip `ℝ × (a, b)`. If the
integral of `f` over the closed strip `ℝ × [a, b]` is finite, then it is zero. No measurability of
`f` is assumed. -/
theorem setLIntegral_univ_prod_Icc_eq_zero_of_periodic {f : ℝ × ℝ → ℝ≥0∞} {a b c : ℝ} (hc : c ≠ 0)
    (hf : ∀ᵐ z ∂volume.restrict ((univ : Set ℝ) ×ˢ Ioo a b), f (z.1 + c, z.2) = f z)
    (hfin : ∫⁻ z in (univ : Set ℝ) ×ˢ Icc a b, f z ≠ ∞) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc a b, f z = 0 := by
  -- The open and closed strips differ by the null set `ℝ × {a, b}`.
  have hae : (univ : Set ℝ) ×ˢ Ioo a b =ᵐ[volume] (univ : Set ℝ) ×ˢ Icc a b := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq .rfl Ioo_ae_eq_Icc
  refine setLIntegral_univ_prod_eq_zero_of_periodic hc
    ((measurePreserving_add_right volume c).prod (MeasurePreserving.id volume)) ?_ hfin
  rwa [← Measure.restrict_congr_set hae]

/-- **Functions periodic in the second variable.** If `g (s, t + c) = g (s, t)` almost everywhere
for the restriction of the product measure to `S × ℝ`, the integrals of `g` over all horizontal
bands `S × [τ, τ + c]` agree, for any measure `μ` on `α` and any `S : Set α`. No measurability or
s-finiteness is needed. The bands have width `c` if `c ≥ 0`; for `c ≤ 0` they are null or empty, and
both integrals are zero. -/
theorem setLIntegral_prod_Icc_add_eq_of_periodic {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {c : ℝ} {S : Set α} {g : α × ℝ → ℝ≥0∞}
    (hper : ∀ᵐ z ∂(μ.prod volume).restrict (S ×ˢ univ), g (z.1, z.2 + c) = g z) (τ₁ τ₂ : ℝ) :
    ∫⁻ z in S ×ˢ Icc τ₁ (τ₁ + c), g z ∂μ.prod volume =
      ∫⁻ z in S ×ˢ Icc τ₂ (τ₂ + c), g z ∂μ.prod volume := by
  rw [setLIntegral_congr (Measure.set_prod_ae_eq .rfl Ioc_ae_eq_Icc.symm),
    setLIntegral_congr (Measure.set_prod_ae_eq .rfl Ioc_ae_eq_Icc.symm)]
  rcases le_or_gt c 0 with hc | hc
  · rw [Ioc_eq_empty (by linarith), Ioc_eq_empty (by linarith)]
  let ρ : Measure ℝ := (((μ.prod volume).restrict (S ×ˢ univ)).withDensity g).snd
  have hρ {A : Set ℝ} (hA : MeasurableSet A) : ρ A = ∫⁻ z in S ×ˢ A, g z ∂μ.prod volume := by
    rw [Measure.snd_withDensity_restrict_set_prod_apply _ g S univ hA, inter_univ]
  -- The measure `ρ` is invariant under translation by `c`.
  have hinv : MeasurePreserving (· + c) ρ ρ :=
    ⟨measurable_add_const c, Measure.ext fun A hA ↦ by
      rw [Measure.map_apply (measurable_add_const c) hA, hρ (measurable_add_const c hA), hρ hA]
      exact setLIntegral_prod_preimage_add_eq_of_periodic
        (ae_restrict_of_ae_restrict_of_subset (prod_mono subset_rfl (subset_univ _)) hper)⟩
  -- Hence it is invariant under the integer multiples of `c`, and both intervals are fundamental
  -- domains for these translations.
  have : VAddInvariantMeasure (AddSubgroup.zmultiples c) ℝ ρ :=
    Measure.le_vaddStabilizer_iff.mp <| AddSubgroup.zmultiples_le.mpr <|
      Measure.mem_vaddStabilizer.mpr <| by simpa only [vadd_eq_add, add_comm c] using hinv
  rw [← hρ measurableSet_Ioc, ← hρ measurableSet_Ioc]
  exact (isAddFundamentalDomain_Ioc hc τ₁ ρ).measure_eq (isAddFundamentalDomain_Ioc hc τ₂ ρ)

/-- **Functions periodic in the second variable, over several periods.** If
`g (s, t + c) = g (s, t)` almost everywhere for the restriction of the product measure to `S × ℝ`,
the integral of `g` over `k` consecutive periods `S × [τ, τ + k c]` is `k` times its integral over
any one period `S × [τ₀, τ₀ + c]`. No measurability or s-finiteness is needed. For `c ≤ 0` both
sides are zero. -/
theorem setLIntegral_prod_Icc_add_natCast_mul_eq_of_periodic {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {c : ℝ} {S : Set α} {g : α × ℝ → ℝ≥0∞}
    (hper : ∀ᵐ z ∂(μ.prod volume).restrict (S ×ˢ univ), g (z.1, z.2 + c) = g z) (τ τ₀ : ℝ)
    (k : ℕ) :
    ∫⁻ z in S ×ˢ Icc τ (τ + k * c), g z ∂μ.prod volume =
      k * ∫⁻ z in S ×ˢ Icc τ₀ (τ₀ + c), g z ∂μ.prod volume := by
  have hnull {a b : ℝ} (h : b ≤ a) : ∫⁻ z in S ×ˢ Icc a b, g z ∂μ.prod volume = 0 := by
    have h' : (S ×ˢ Icc a b : Set (α × ℝ)) =ᵐ[μ.prod volume] S ×ˢ (∅ : Set ℝ) :=
      Measure.set_prod_ae_eq .rfl (by simp [ae_eq_empty, h])
    rw [setLIntegral_congr h']
    simp
  rcases le_or_gt c 0 with hc | hc
  · rw [hnull (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos k.cast_nonneg hc)),
      hnull (add_le_of_nonpos_right hc), mul_zero]
  induction k with
  | zero => rw [hnull (by simp), Nat.cast_zero, zero_mul]
  | succ k ih =>
    have hk : 0 ≤ k * c := by positivity
    have hstep : τ + (k + 1 : ℕ) * c = τ + k * c + c := by push_cast; ring
    -- Cut the band at the height `τ + k c`, above which the last period remains.
    have hB : MeasurableSet ((univ : Set α) ×ˢ Iic (τ + k * c)) :=
      MeasurableSet.univ.prod measurableSet_Iic
    have h₁ : S ×ˢ Icc τ (τ + k * c + c) ∩ univ ×ˢ Iic (τ + k * c) = S ×ˢ Icc τ (τ + k * c) := by
      ext ⟨s, t⟩
      simp only [mem_inter_iff, mem_prod, mem_univ, true_and, mem_Icc, mem_Iic]
      exact ⟨fun h ↦ ⟨h.1.1, h.1.2.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.1, by linarith [h.2.2]⟩, h.2.2⟩⟩
    have h₂ : S ×ˢ Icc τ (τ + k * c + c) \ univ ×ˢ Iic (τ + k * c) =
        S ×ˢ Ioc (τ + k * c) (τ + k * c + c) := by
      ext ⟨s, t⟩
      simp only [Set.mem_sdiff, mem_prod, mem_univ, true_and, mem_Icc, mem_Iic, not_le, mem_Ioc]
      exact ⟨fun h ↦ ⟨h.1.1, h.2, h.1.2.2⟩, fun h ↦ ⟨⟨h.1, by linarith [h.2.1], h.2.2⟩, h.2.1⟩⟩
    rw [hstep, ← lintegral_inter_add_sdiff _ _ hB, h₁, h₂, ih,
      setLIntegral_congr (Measure.set_prod_ae_eq .rfl Ioc_ae_eq_Icc),
      setLIntegral_prod_Icc_add_eq_of_periodic hper (τ + k * c) τ₀, Nat.cast_add_one, add_one_mul]

/-- **Functions periodic in the second variable, inside several periods.** If
`g (s, t + c) = g (s, t)` almost everywhere for the restriction of the product measure to `S × ℝ`
and `T` lies in `k` consecutive periods `[τ, τ + k c]`, the integral of `g` over `S × T` is at most
`k` times its integral over any one period `S × [τ₀, τ₀ + c]`. No measurability or s-finiteness is
needed. For `T = [τ, τ + k c]` this is an equality, see
`TauCeti.setLIntegral_prod_Icc_add_natCast_mul_eq_of_periodic`. -/
theorem setLIntegral_prod_le_natCast_mul_of_periodic {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {c : ℝ} {S : Set α} {g : α × ℝ → ℝ≥0∞}
    (hper : ∀ᵐ z ∂(μ.prod volume).restrict (S ×ˢ univ), g (z.1, z.2 + c) = g z)
    {T : Set ℝ} {τ : ℝ} {k : ℕ} (hT : T ⊆ Icc τ (τ + k * c)) (τ₀ : ℝ) :
    ∫⁻ z in S ×ˢ T, g z ∂μ.prod volume ≤ k * ∫⁻ z in S ×ˢ Icc τ₀ (τ₀ + c), g z ∂μ.prod volume :=
  (lintegral_mono_set (prod_mono subset_rfl hT)).trans_eq
    (setLIntegral_prod_Icc_add_natCast_mul_eq_of_periodic hper τ τ₀ k)

/-- **Functions of period one in the second variable, over several periods.** The case `c = 1`,
`τ₀ = 0` of `TauCeti.setLIntegral_prod_le_natCast_mul_of_periodic`: if `T` lies in an interval
`[τ, τ + k]`, the integral over `S × T` is at most `k` times the integral over `S × [0, 1]`. -/
theorem setLIntegral_prod_le_natCast_mul_of_periodic_one {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} {g : α × ℝ → ℝ≥0∞}
    (hper : ∀ᵐ z ∂(μ.prod volume).restrict (S ×ˢ univ), g (z.1, z.2 + 1) = g z)
    {T : Set ℝ} {τ : ℝ} {k : ℕ} (hT : T ⊆ Icc τ (τ + k)) :
    ∫⁻ z in S ×ˢ T, g z ∂μ.prod volume ≤ k * ∫⁻ z in S ×ˢ Icc 0 1, g z ∂μ.prod volume := by
  simpa only [zero_add] using
    setLIntegral_prod_le_natCast_mul_of_periodic hper (by rwa [mul_one]) 0

/-! ### Averaging over windows -/

/-- The integral of `g` over the window `(c - r, c + r) × T` is the mass of a ball for the first
marginal of the measure with density `g` on the strip `ℝ × T`. -/
private theorem setLIntegral_Ioo_sub_add_prod_eq_measure_ball {β : Type*} [MeasurableSpace β]
    (μ : Measure (ℝ × β)) (g : ℝ × β → ℝ≥0∞) (r : ℝ) (T : Set β) (c : ℝ) :
    ∫⁻ z in Ioo (c - r) (c + r) ×ˢ T, g z ∂μ =
      ((μ.restrict ((univ : Set ℝ) ×ˢ T)).withDensity g).fst (Metric.ball c r) := by
  rw [Measure.fst_withDensity_restrict_set_prod_apply μ g univ T measurableSet_ball, inter_univ,
    Real.ball_eq_Ioo]

/-- The integral of any `ℝ≥0∞`-valued function over the window `(c - r, c + r) × T` is lower
semicontinuous in the centre `c`. No measurability of `g` or `T` and no s-finiteness of `μ` is
needed. -/
theorem lowerSemicontinuous_setLIntegral_Ioo_sub_add_prod {β : Type*} [MeasurableSpace β]
    (μ : Measure (ℝ × β)) (g : ℝ × β → ℝ≥0∞) (r : ℝ) (T : Set β) :
    LowerSemicontinuous fun c ↦ ∫⁻ z in Ioo (c - r) (c + r) ×ˢ T, g z ∂μ := by
  simpa only [setLIntegral_Ioo_sub_add_prod_eq_measure_ball, Metric.eball_ofReal] using
    Measure.lowerSemicontinuous_measure_eball
      ((μ.restrict ((univ : Set ℝ) ×ˢ T)).withDensity g).fst (ENNReal.ofReal r)

/-- The integral of any `ℝ≥0∞`-valued function over the window `(c - r, c + r) × T` is measurable
in the centre `c`. No measurability of `g` or `T` and no s-finiteness of `μ` is needed. -/
theorem measurable_setLIntegral_Ioo_sub_add_prod {β : Type*} [MeasurableSpace β]
    (μ : Measure (ℝ × β)) (g : ℝ × β → ℝ≥0∞) (r : ℝ) (T : Set β) :
    Measurable fun c ↦ ∫⁻ z in Ioo (c - r) (c + r) ×ˢ T, g z ∂μ :=
  (lowerSemicontinuous_setLIntegral_Ioo_sub_add_prod μ g r T).measurable

/-- **Averaging over windows.** The integrals of any `ℝ≥0∞`-valued function over the windows
`(c - r, c + r) × T` of the strip `ℝ × T`, integrated over the centre `c`, give `2 r` times its
integral over the strip if `r ≥ 0`, and zero if `r ≤ 0`. No measurability of `g` or `T` and no
s-finiteness of `μ` is needed. -/
theorem lintegral_setLIntegral_Ioo_sub_add_prod {β : Type*} [MeasurableSpace β]
    (μ : Measure (ℝ × β)) (g : ℝ × β → ℝ≥0∞) (r : ℝ) (T : Set β) :
    ∫⁻ c, ∫⁻ z in Ioo (c - r) (c + r) ×ˢ T, g z ∂μ =
      ENNReal.ofReal (2 * r) * ∫⁻ z in (univ : Set ℝ) ×ˢ T, g z ∂μ := by
  simp_rw [setLIntegral_Ioo_sub_add_prod_eq_measure_ball]
  rw [lintegral_measure_ball, Real.volume_ball,
    Measure.fst_withDensity_restrict_set_prod_apply μ g univ T MeasurableSet.univ, inter_univ]

/-! ### Sets escaping along a strip -/

/-- If `|s_i| → ∞` and the translated window `[a + s_i, b + s_i] × T` eventually lies in `E`, then
it eventually lies in `E` and outside the band `|z.1| < R`, for every `R`. These windows are thus
sets to which `TauCeti.tendsto_setLIntegral_of_eventually_subset` applies. -/
theorem eventually_Icc_add_prod_subset_inter {ι β : Type*} {l : Filter ι} {s : ι → ℝ}
    {T : Set β} {E : Set (ℝ × β)} {a b : ℝ} (hs : Tendsto s l (cocompact ℝ))
    (hW : ∀ᶠ i in l, Icc (a + s i) (b + s i) ×ˢ T ⊆ E) (R : ℝ) :
    ∀ᶠ i in l, Icc (a + s i) (b + s i) ×ˢ T ⊆ E ∩ {z | R ≤ |z.1|} := by
  filter_upwards [hW,
    hs.eventually (isCompact_closedBall (0 : ℝ) (R + |a| + |b|)).compl_mem_cocompact]
    with i hi hsi z hz
  refine ⟨hi hz, ?_⟩
  have hsi' : R + |a| + |b| < |s i| := by
    simpa [Metric.mem_closedBall, Real.dist_eq] using hsi
  have h₁ : |z.1 - s i| ≤ |a| + |b| := by
    obtain ⟨⟨h₁, h₂⟩, -⟩ := hz
    refine abs_le.2 ⟨?_, ?_⟩ <;>
      linarith [neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]
  have h₂ : |s i| ≤ |z.1| + |z.1 - s i| := by
    simpa using abs_sub z.1 (z.1 - s i)
  exact mem_ofPred.2 (by linarith)

/-- If every translated window `[a + s_i, b + s_i] × T` eventually lies in `E`, then so does the
translate `z + (s_i, 0)` of every point `z` of the strip `ℝ × T`. -/
theorem eventually_add_mem_of_eventually_Icc_prod_subset {ι β : Type*} [AddZeroClass β]
    {l : Filter ι} {s : ι → ℝ} {T : Set β} {E : Set (ℝ × β)}
    (hW : ∀ a b : ℝ, ∀ᶠ i in l, Icc (a + s i) (b + s i) ×ˢ T ⊆ E) :
    ∀ z ∈ (univ : Set ℝ) ×ˢ T, ∀ᶠ i in l, z + (s i, 0) ∈ E :=
  fun z hz ↦ (hW z.1 z.1).mono fun _ hi ↦ hi ⟨⟨by simp, by simp⟩, by simpa using hz.2⟩

/-- **Integrals over sets escaping along the strip.** If `f` has finite integral over `E`, then its
integrals over sets `A i` that eventually lie in `E` and outside every band `|z.1| < R` tend to
zero. For the energy density of a half-cylinder of finite energy, this says that the energy over
a window translated towards the end tends to zero. No measurability of `f`, `E` or `A i` is
assumed. -/
theorem tendsto_setLIntegral_of_eventually_subset {ι β : Type*} [MeasurableSpace β]
    {μ : Measure (ℝ × β)} {E : Set (ℝ × β)} {f : ℝ × β → ℝ≥0∞}
    (hE : ∫⁻ z in E, f z ∂μ ≠ ∞) {l : Filter ι} {A : ι → Set (ℝ × β)}
    (hA : ∀ R : ℝ, ∀ᶠ i in l, A i ⊆ E ∩ {z | R ≤ |z.1|}) :
    Tendsto (fun i ↦ ∫⁻ z in A i, f z ∂μ) l (𝓝 0) := by
  set ν := (μ.restrict E).withDensity f
  set C : ℕ → Set (ℝ × β) := fun n ↦ {z | (n : ℝ) ≤ |z.1|}
  have hC (n : ℕ) : MeasurableSet (C n) :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp measurable_fst)
  have hν (n : ℕ) : ν (C n) = ∫⁻ z in C n ∩ E, f z ∂μ := by
    rw [withDensity_apply _ (hC n), Measure.restrict_restrict (hC n)]
  -- The integrals over `E` outside the bands `|z.1| < n` decrease to zero.
  have hlim : Tendsto (fun n ↦ ν (C n)) atTop (𝓝 0) := by
    have hanti : Antitone C := fun m n hmn z (hz : (n : ℝ) ≤ |z.1|) ↦
      show (m : ℝ) ≤ |z.1| from le_trans (by exact_mod_cast hmn) hz
    have hfin : ν (C 0) ≠ ∞ := by
      rw [hν]
      exact ne_top_of_le_ne_top hE (lintegral_mono_set inter_subset_right)
    have hempty : ⋂ n, C n = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_gt |z.1|
      exact (mem_iInter.1 hz n).not_gt hn
    have h := tendsto_measure_iInter_atTop (fun n ↦ (hC n).nullMeasurableSet) hanti ⟨0, hfin⟩
    rwa [hempty, measure_empty] at h
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 hlim ε hε)
  filter_upwards [hA n] with i hi
  calc ∫⁻ z in A i, f z ∂μ ≤ ∫⁻ z in C n ∩ E, f z ∂μ :=
        lintegral_mono_set fun z hz ↦ ⟨(hi hz).2, (hi hz).1⟩
    _ = ν (C n) := (hν n).symm
    _ ≤ ε := hn n le_rfl

/-- If for some `ρ` the integrals of `fₖ` over the windows `(aₖ + ρ, bₖ - ρ) × T` are eventually
less than `ε`, and eventually `aₖ ≤ a'ₖ + C` and `b'ₖ ≤ bₖ + C`, then for some `ρ'` the integrals
over the windows `(a'ₖ + ρ', b'ₖ - ρ') × T` are eventually less than `ε`. The number `ρ'` may differ
from `ρ`; one can take `ρ' = ρ + C`. -/
theorem exists_eventually_lintegral_Ioo_prod_lt_of_le {ι β : Type*} [MeasurableSpace β]
    {μ : Measure (ℝ × β)} {l : Filter ι} {f : ι → ℝ × β → ℝ≥0∞} {T : Set β} {a b a' b' : ι → ℝ}
    {C : ℝ} {ε : ℝ≥0∞} (ha : ∀ᶠ k in l, a k ≤ a' k + C) (hb : ∀ᶠ k in l, b' k ≤ b k + C)
    (hE : ∃ ρ, ∀ᶠ k in l, ∫⁻ z in Ioo (a k + ρ) (b k - ρ) ×ˢ T, f k z ∂μ < ε) :
    ∃ ρ', ∀ᶠ k in l, ∫⁻ z in Ioo (a' k + ρ') (b' k - ρ') ×ˢ T, f k z ∂μ < ε := by
  obtain ⟨ρ, hρ⟩ := hE
  refine ⟨ρ + C, ?_⟩
  filter_upwards [hρ, ha, hb] with k hk hak hbk
  exact (lintegral_mono_set (prod_mono
    (Ioo_subset_Ioo (by linarith) (by linarith)) subset_rfl)).trans_lt hk

/-! ### Windows of a fixed length -/

section Window

variable {β : Type*} [MeasurableSpace β] {μ : Measure (ℝ × β)} {T : Set β} {f : ℝ × β → ℝ≥0∞}

/-- **One of `N` consecutive windows carries less than a bound for the average.** If the integral of
`f` over `(a, a + N L) × T` is less than `N κ`, then some window `(s, s + L)` inside `(a, a + N L)`
carries less than `κ`. -/
theorem exists_setLIntegral_Ioo_add_prod_lt_of_lt_mul {a L : ℝ} (hL : 0 ≤ L) {N : ℕ} {κ : ℝ≥0∞}
    (h : ∫⁻ z in Ioo a (a + N * L) ×ˢ T, f z ∂μ < N * κ) :
    ∃ s, a ≤ s ∧ s + L ≤ a + N * L ∧ ∫⁻ z in Ioo s (s + L) ×ˢ T, f z ∂μ < κ := by
  -- Integrals over `A × T` are integrals over `A × β` for `μ` restricted to the strip `ℝ × T`.
  have hT {A : Set ℝ} (hA : MeasurableSet A) :
      ∫⁻ z in A ×ˢ T, f z ∂μ = ∫⁻ z in A ×ˢ univ, f z ∂(μ.restrict (univ ×ˢ T)) := by
    rw [Measure.restrict_restrict (hA.prod MeasurableSet.univ), prod_inter_prod, inter_univ,
      univ_inter]
  set g : ℕ → ℝ := fun j ↦ a + j * L
  have hg : Monotone g := fun i j hij ↦
    add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hij) hL) a
  have hsucc (j : ℕ) : g (j + 1) = g j + L := by simp only [g]; push_cast; ring
  have hdisj : Pairwise (Disjoint on fun j ↦ Ioo (g j) (g j + L)) := by
    simpa only [Order.succ_eq_add_one, hsucc] using hg.pairwise_disjoint_on_Ioo_succ
  have hstart (j : ℕ) : a ≤ g j := le_add_of_nonneg_right (by positivity)
  have hend {j : ℕ} (hj : j ∈ Finset.range N) : g j + L ≤ a + N * L := by
    rw [← hsucc]
    exact hg (Finset.mem_range.1 hj)
  obtain ⟨j, hj, hlt⟩ := Finset.exists_lt_of_sum_lt (s := Finset.range N) (g := fun _ ↦ κ) <|
    calc ∑ j ∈ Finset.range N, ∫⁻ z in Ioo (g j) (g j + L) ×ˢ T, f z ∂μ
        = ∫⁻ z in ⋃ j ∈ Finset.range N, Ioo (g j) (g j + L) ×ˢ univ,
            f z ∂(μ.restrict (univ ×ˢ T)) := by
          rw [lintegral_biUnion_finset (fun i _ j _ hij ↦ (hdisj hij).set_prod_left _ _)
            (fun _ _ ↦ measurableSet_Ioo.prod MeasurableSet.univ)]
          exact Finset.sum_congr rfl fun j _ ↦ hT measurableSet_Ioo
      _ ≤ ∫⁻ z in Ioo a (a + N * L) ×ˢ univ, f z ∂(μ.restrict (univ ×ˢ T)) :=
        lintegral_mono_set (iUnion₂_subset fun j hj ↦ prod_mono
          (Ioo_subset_Ioo (hstart j) (hend hj)) subset_rfl)
      _ < ∑ _j ∈ Finset.range N, κ := by
        rw [← hT measurableSet_Ioo, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact h
  exact ⟨g j, hstart j, hend hj, hlt⟩

/-- **Shorter windows carry less.** If every window of length `ℓ` in `(a, b)`, an interval of length
at least `ℓ`, carries less than `δ`, then every window of length `ℓ₀ ≤ ℓ` in `(a, b)` carries less
than `δ₀`, for every `δ₀ ≥ δ`. -/
theorem setLIntegral_Ioo_add_prod_lt_of_le {a b ℓ₀ ℓ : ℝ} {δ₀ δ : ℝ≥0∞} (hδ : δ ≤ δ₀) (hℓ : ℓ₀ ≤ ℓ)
    (hab : a + ℓ ≤ b) (h : ∀ s, a ≤ s → s + ℓ ≤ b → ∫⁻ z in Ioo s (s + ℓ) ×ˢ T, f z ∂μ < δ) {s : ℝ}
    (hs : a ≤ s) (hsb : s + ℓ₀ ≤ b) : ∫⁻ z in Ioo s (s + ℓ₀) ×ˢ T, f z ∂μ < δ₀ := by
  refine (lintegral_mono_set (prod_mono (Ioo_subset_Ioo (min_le_left s (b - ℓ)) ?_)
    subset_rfl)).trans_lt ((h _ (le_min hs (by linarith)) ?_).trans_le hδ)
  · rw [← min_add_add_right]
    exact le_min (by linarith) (by linarith)
  · linarith [min_le_right s (b - ℓ)]

/-- **The part of a strip away from finitely many heights.** Let `S` be a finite set of heights and
`R > 0`. Suppose that `f` carries at most `κ` over `[p + R, q - R] × T` whenever `a ≤ p < q ≤ b`,
`p` is `a` or in `S`, `q` is `b` or in `S`, and no height in `S` lies strictly between `p` and `q`;
this includes the gaps between `a` and the lowest height and between the highest height and `b`.
Then `f` carries at most `(S.card + 1) * κ` over the part of `[a + R, b - R] × T` at distance at
least `R` from every height in `S`. -/
theorem setLIntegral_prod_le_of_forall_consecutive {a b R : ℝ} (hR : 0 < R)
    {S : Finset ℝ} {κ : ℝ≥0∞}
    (h : ∀ p ∈ insert a S, ∀ q ∈ insert b S, a ≤ p →
      p < q → q ≤ b → (∀ x ∈ S, x ≤ p ∨ q ≤ x) → ∫⁻ z in Icc (p + R) (q - R) ×ˢ T, f z ∂μ ≤ κ) :
    ∫⁻ z in {s | s ∈ Icc (a + R) (b - R) ∧ ∀ x ∈ S, R ≤ |s - x|} ×ˢ T, f z ∂μ ≤
      (S.card + 1) * κ := by
  set P : Finset ℝ := insert a S
  -- The end points and heights in `[a, b]`, and the part of the region just above `p`, which is
  -- cut off by the next point `q` of `Q`.
  set Q : Finset ℝ := (insert b P).filter (· ∈ Icc a b)
  set A : ℝ → Set ℝ := fun p ↦ {s | a ≤ p ∧ ∃ q ∈ Q, p < q ∧ p + R ≤ s ∧ s + R ≤ q ∧
    ∀ x ∈ Q, x ∉ Ioo p q}
  have hcover : {s | s ∈ Icc (a + R) (b - R) ∧ ∀ x ∈ S, R ≤ |s - x|} ×ˢ T ⊆
      ⋃ p ∈ P, A p ×ˢ T := by
    rintro ⟨s, t⟩ ⟨⟨hs, hsS⟩, ht⟩
    have hab : a ≤ b := by linarith [hs.1, hs.2]
    have hgap : ∀ x ∈ Q, id x ∉ Ioo (s - R) (s + R) := by
      rintro x hx ⟨h₁, h₂⟩
      obtain rfl | hx := Finset.mem_insert.1 (Finset.mem_filter.1 hx).1
      · exact h₂.not_ge (by simpa using le_sub_iff_add_le.1 hs.2)
      obtain rfl | hx := Finset.mem_insert.1 hx
      · exact h₁.not_ge (by simpa using le_sub_iff_add_le.2 hs.1)
      exact (hsS x hx).not_gt (abs_sub_lt_iff.2 ⟨sub_lt_comm.1 h₁, sub_lt_iff_lt_add'.2 h₂⟩)
    obtain ⟨p, hp, q, hq, hpq, hps, hsq, hcons⟩ := Finset.exists_consecutive_of_notMem_Ioo
      (Q := Q) (θ := id) (a := a) (b := b) (by simp [Q, P, hab]) (by simp [Q, hab])
      (fun x hx ↦ (Finset.mem_filter.1 hx).2.1) (by linarith) (le_sub_iff_add_le.2 hs.1)
      (le_sub_iff_add_le.1 hs.2) hgap
    obtain ⟨hpP, hap, -⟩ := Finset.mem_filter.1 hp
    exact mem_iUnion₂.2 ⟨p, (Finset.mem_insert.1 hpP).resolve_left
      (hpq.trans_le (Finset.mem_filter.1 hq).2.2).ne,
      ⟨hap, q, hq, hpq, le_sub_iff_add_le.1 hps, hsq, hcons⟩, ht⟩
  -- The next point `q` is determined by `p`, so such a part lies in `[p + R, q - R]`.
  have hpart {p : ℝ} (hpP : p ∈ P) : ∫⁻ z in A p ×ˢ T, f z ∂μ ≤ κ := by
    rcases (A p).eq_empty_or_nonempty with hA | ⟨-, hap, q, hq, hpq, -, -, hcons⟩
    · simp [hA]
    obtain ⟨hqP, -, hqb⟩ := Finset.mem_filter.1 hq
    refine (lintegral_mono_set (prod_mono ?_ subset_rfl)).trans
      (h p hpP q ?_ hap hpq hqb fun x hx ↦ ?_)
    · rintro s ⟨-, q', -, -, hps, hsq', hcons'⟩
      exact ⟨hps, by linarith [not_lt.1 fun hlt ↦ hcons' q hq ⟨hpq, hlt⟩]⟩
    · rw [Finset.insert_comm] at hqP
      exact (Finset.mem_insert.1 hqP).resolve_left (hap.trans_lt hpq).ne'
    · by_contra! hx'
      exact hcons x (by simp [Q, P, hx, hap.trans hx'.1.le, hx'.2.le.trans hqb]) hx'
  calc ∫⁻ z in {s | s ∈ Icc (a + R) (b - R) ∧ ∀ x ∈ S, R ≤ |s - x|} ×ˢ T, f z ∂μ
      ≤ ∫⁻ z in (⋃ p ∈ P, A p ×ˢ T), f z ∂μ := lintegral_mono_set hcover
    _ ≤ ∑ p ∈ P, ∫⁻ z in A p ×ˢ T, f z ∂μ := lintegral_biUnion_finset_le P (fun p ↦ A p ×ˢ T) f
    _ ≤ ∑ _p ∈ P, κ := Finset.sum_le_sum fun _ hp ↦ hpart hp
    _ ≤ (S.card + 1) * κ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      gcongr
      exact_mod_cast Finset.card_insert_le _ _

end Window

/-- **Adding a uniformly small function to one with small band integrals.** If `f` tends to zero
along the strip `ℝ × ℝ`, uniformly in the second variable, and the integrals of `‖g‖²` over the
bands `[s - c, s + c] × [0, 1]` tend to zero as `s → ∞`, then so do those of `‖f + g‖²`. -/
theorem tendsto_setLIntegral_enorm_add_sq {E : Type*} [SeminormedAddCommGroup E]
    {f g : ℝ × ℝ → E} {c : ℝ} (hf : TendstoUniformly (fun s t ↦ f (s, t)) (fun _ ↦ 0) atTop)
    (hg : Tendsto (fun s ↦ ∫⁻ z in Icc (s - c) (s + c) ×ˢ Icc 0 1, ‖g z‖ₑ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun s ↦ ∫⁻ z in Icc (s - c) (s + c) ×ˢ Icc 0 1, ‖f z + g z‖ₑ ^ 2) atTop (𝓝 0) := by
  set A : ℝ≥0∞ := ENNReal.ofReal (2 * c)
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  -- Take `f` of norm at most `δ` and the integral of `‖g‖²` at most `δ`, with `2 (δ² A + δ) ≤ ε`.
  have hlim : Tendsto (fun δ : ℝ ↦ 2 * (ENNReal.ofReal δ ^ 2 * A + ENNReal.ofReal δ)) (𝓝[>] 0)
      (𝓝 0) := by
    have h0 := ENNReal.continuous_ofReal.tendsto 0
    have h := ENNReal.Tendsto.const_mul (a := 2) ((ENNReal.Tendsto.mul_const (b := A)
      ((ENNReal.continuous_pow 2).tendsto _ |>.comp h0) (.inr ENNReal.ofReal_ne_top)).add h0)
      (.inr (by norm_num))
    simp only [ENNReal.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, add_zero, mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  obtain ⟨δ, hδε, hδ⟩ := ((ENNReal.tendsto_nhds_zero.1 hlim ε hε).and self_mem_nhdsWithin).exists
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.1 hf δ hδ)
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hg _ (ENNReal.ofReal_pos.2 hδ),
    eventually_ge_atTop (N + c)] with s hs hsN
  have hm := (measurableSet_Icc (a := s - c) (b := s + c)).prod (measurableSet_Icc (a := (0 : ℝ))
    (b := 1))
  have hpt (z : ℝ × ℝ) (hz : z ∈ Icc (s - c) (s + c) ×ˢ Icc (0 : ℝ) 1) :
      ‖f z + g z‖ₑ ^ 2 ≤ 2 * (ENNReal.ofReal δ ^ 2 + ‖g z‖ₑ ^ 2) := by
    have hfz : ‖f z‖ₑ ≤ ENNReal.ofReal δ := by
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      simpa using (hN z.1 (by linarith [hz.1.1]) z.2).le
    calc ‖f z + g z‖ₑ ^ 2 ≤ (ENNReal.ofReal δ + ‖g z‖ₑ) ^ 2 := by
          gcongr
          exact (eNorm_add_le _ _).trans (by gcongr)
      _ ≤ _ := by
          have h := ENNReal.rpow_add_le_mul_rpow_add_rpow (ENNReal.ofReal δ) ‖g z‖ₑ one_le_two
          norm_num [ENNReal.rpow_two] at h
          exact h
  refine le_trans ?_ hδε
  calc _ ≤ ∫⁻ z in Icc (s - c) (s + c) ×ˢ Icc 0 1, 2 * (ENNReal.ofReal δ ^ 2 + ‖g z‖ₑ ^ 2) :=
        setLIntegral_mono' hm hpt
    _ = 2 * (ENNReal.ofReal δ ^ 2 * A + ∫⁻ z in Icc (s - c) (s + c) ×ˢ Icc 0 1, ‖g z‖ₑ ^ 2) := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left measurable_const,
          setLIntegral_const, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
          Real.volume_Icc, show s + c - (s - c) = 2 * c by ring]
        simp [A]
    _ ≤ _ := by gcongr

end TauCeti
