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
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Order.SuccPred.IntervalSucc
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.MeasureTheory.Integral.Lebesgue.BiUnion
import TauCeti.MeasureTheory.Integral.Lebesgue.Exhaustion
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
half-strip (`TauCeti.tendsto_setIntegral_Icc_add_prod`,
`TauCeti.tendsto_setIntegral_Icc_sub_prod`), may be subtracted on each rectangle
(`TauCeti.setLIntegral_Ici_prod_eq_ofReal_of_tendsto_sub`,
`TauCeti.setLIntegral_Ici_prod_eq_ofReal_of_tendsto_sub_integral`,
`TauCeti.setLIntegral_Iic_prod_eq_ofReal_of_tendsto_sub`,
`TauCeti.setLIntegral_Iic_prod_eq_ofReal_of_tendsto_sub_integral`).

This is the passage from the energy identity on finite rectangles to the energy of a
holomorphic strip or a Floer cylinder, whose energy is the difference of the limiting actions at
its two ends, and of a Floer half-cylinder at either end.

The strip is also the union of the disjoint translates of a period rectangle
`(a, a + c] × T`. A function on a null-measurable strip that is periodic in the first variable with
nonzero period `c` has the same integral over each translate, so if its integral over the strip is
finite, then its integral over each period rectangle vanishes, and hence so does its integral over
the whole strip (`TauCeti.setLIntegral_univ_prod_eq_zero_of_periodic`). For the energy density of a
Floer cylinder this says that a finite-energy cylinder invariant under a nontrivial translation has
zero energy.

For a function on `α × ℝ` of period `c` in the second variable, as the energy density of a Floer
cylinder is, the integrals over all horizontal bands `S × [τ, τ + c]` of width `c` agree
(`TauCeti.setLIntegral_prod_Icc_add_eq_of_periodic`), with no measurability, s-finiteness, or sign
assumption. Over a part `S × T` of the strip with `S` null-measurable on which the function is
periodic, translating `T` by a period does not change the integral
(`TauCeti.setLIntegral_prod_preimage_add_eq_of_periodic`); this moves the energy of a Floer
half-cylinder between the strips `[-1, 0]` and `[0, 1]`.

Cutting the strip `ℝ × T` into the windows `(c - r, c + r) × T` for all centres `c ∈ ℝ` and
integrating over `c` counts every point of the strip `2 r` times: the window integrals of any
`ℝ≥0∞`-valued function are lower semicontinuous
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
(`TauCeti.eventually_add_mem_of_eventually_Icc_prod_subset`). A bound on the windows
`(aₖ + ρ, bₖ - ρ) × T` for some `ρ` passes to the windows `(a'ₖ + ρ, b'ₖ - ρ) × T` whose ends
eventually reach at most `C` beyond the original ones, `aₖ ≤ a'ₖ + C` and `b'ₖ ≤ bₖ + C`
(`TauCeti.exists_eventually_lintegral_Ioo_prod_lt_of_le`).

Three elementary facts locate the integral along a strip by means of windows `(s, s + ℓ) × T` of a
fixed length. If the integral over `N` consecutive windows is less than `N κ`, one of them carries
less than `κ` (`TauCeti.exists_setLIntegral_Ioo_add_prod_lt_of_lt_mul`). If `a + ℓ ≤ b` and every
window of length `ℓ` in `(a, b)` carries less than `δ`, so does every shorter one
(`TauCeti.setLIntegral_Ioo_add_prod_lt_of_le`). And let `S` be a finite set of heights. Call
`p < q` in `[a, b]` consecutive when `p` is `a` or in `S`, `q` is `b` or in `S`, and no height in
`S` lies strictly between them; this includes the gaps adjacent to either end. If each part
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

/-- If the rectangles `[aₙ, bₙ] × β` increase to `U × β`, then the integrals over `[aₙ, bₙ] × T` of
a function `g` integrable on `U × T` converge to its integral over `U × T`. No measurability of `T`
is assumed: integrate over `[aₙ, bₙ] × β` for the restriction of `μ` to `U × T`. -/
private theorem tendsto_setIntegral_Icc_prod_of_monotone {β E : Type*} [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure (ℝ × β)} {a b : ℕ → ℝ} {U : Set ℝ}
    (hmono : Monotone fun n ↦ Icc (a n) (b n) ×ˢ (univ : Set β))
    (hU : ⋃ n, Icc (a n) (b n) ×ˢ (univ : Set β) = U ×ˢ univ) {T : Set β}
    {g : ℝ × β → E} (hg : IntegrableOn g (U ×ˢ T) μ) :
    Tendsto (fun n ↦ ∫ z in Icc (a n) (b n) ×ˢ T, g z ∂μ) atTop (𝓝 (∫ z in U ×ˢ T, g z ∂μ)) := by
  have hm (n : ℕ) : MeasurableSet (Icc (a n) (b n) ×ˢ (univ : Set β)) :=
    measurableSet_Icc.prod MeasurableSet.univ
  have h := tendsto_setIntegral_of_monotone (μ := μ.restrict (U ×ˢ T)) hm hmono hg.integrableOn
  rw [hU, Measure.restrict_restrict (hU ▸ MeasurableSet.iUnion hm), prod_inter_prod, inter_self,
    univ_inter] at h
  refine h.congr fun n ↦ ?_
  have hsub : Icc (a n) (b n) ×ˢ T ⊆ U ×ˢ T := fun z hz ↦
    ⟨(hU.subset (mem_iUnion.2 ⟨n, hz.1, mem_univ _⟩)).1, hz.2⟩
  rw [Measure.restrict_restrict (hm n)]
  congr 2
  ext z
  exact ⟨fun hz ↦ ⟨hz.1.1, hz.2.2⟩, fun hz ↦ ⟨⟨hz.1, mem_univ _⟩, hsub hz⟩⟩

/-- The integrals of a function `g` integrable on the strip `ℝ × T` over the rectangles
`[-n, n] × T` converge to its integral over the strip. No measurability of `T` is assumed. -/
theorem tendsto_setIntegral_Icc_neg_prod {β E : Type*} [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure (ℝ × β)} {T : Set β}
    {g : ℝ × β → E} (hg : IntegrableOn g ((univ : Set ℝ) ×ˢ T) μ) :
    Tendsto (fun n : ℕ ↦ ∫ z in Icc (-(n : ℝ)) n ×ˢ T, g z ∂μ) atTop
      (𝓝 (∫ z in (univ : Set ℝ) ×ˢ T, g z ∂μ)) :=
  tendsto_setIntegral_Icc_prod_of_monotone (monotone_Icc_neg_prod univ)
    (iUnion_Icc_neg_prod univ) hg

/-- The integrals of a function `g` integrable on the half-strip `[b, ∞) × T` over the rectangles
`[b, b + n] × T` converge to its integral over the half-strip. No measurability of `T` is
assumed. -/
theorem tendsto_setIntegral_Icc_add_prod {β E : Type*} [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure (ℝ × β)} {b : ℝ} {T : Set β}
    {g : ℝ × β → E} (hg : IntegrableOn g (Ici b ×ˢ T) μ) :
    Tendsto (fun n : ℕ ↦ ∫ z in Icc b (b + n) ×ˢ T, g z ∂μ) atTop
      (𝓝 (∫ z in Ici b ×ˢ T, g z ∂μ)) :=
  tendsto_setIntegral_Icc_prod_of_monotone (monotone_Icc_add_prod b univ)
    (iUnion_Icc_add_prod b univ) hg

/-- The integrals of a function `g` integrable on the negative half-strip `(-∞, b] × T` over the
rectangles `[b - n, b] × T` converge to its integral over the half-strip. No measurability of `T`
is assumed. -/
theorem tendsto_setIntegral_Icc_sub_prod {β E : Type*} [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure (ℝ × β)} {b : ℝ} {T : Set β}
    {g : ℝ × β → E} (hg : IntegrableOn g (Iic b ×ˢ T) μ) :
    Tendsto (fun n : ℕ ↦ ∫ z in Icc (b - n) b ×ˢ T, g z ∂μ) atTop
      (𝓝 (∫ z in Iic b ×ˢ T, g z ∂μ)) :=
  tendsto_setIntegral_Icc_prod_of_monotone (monotone_Icc_sub_prod b univ)
    (iUnion_Icc_sub_prod b univ) hg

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
  setLIntegral_Ici_prod_eq_ofReal_of_tendsto_sub hE htop (tendsto_setIntegral_Icc_add_prod hg)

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
  setLIntegral_Iic_prod_eq_ofReal_of_tendsto_sub hE hbot (tendsto_setIntegral_Icc_sub_prod hg)

/-! ### Periodic functions on a strip -/

/-- A function on a null-measurable strip `ℝ × T`, periodic in the first variable with period `c`
and with finite integral over the strip, has zero integral over each period rectangle
`(a, a + c] × T`. -/
private theorem setLIntegral_Ioc_prod_eq_zero_of_periodic {β : Type*} [MeasurableSpace β]
    {μ : Measure (ℝ × β)} {T : Set β} (hT : NullMeasurableSet ((univ : Set ℝ) ×ˢ T) μ)
    {f : ℝ × β → ℝ≥0∞} {c : ℝ}
    (hμ : MeasurePreserving (fun z : ℝ × β ↦ (z.1 + c, z.2)) μ μ)
    (hf : ∀ s, ∀ t ∈ T, f (s + c, t) = f (s, t))
    (hfin : ∫⁻ z in (univ : Set ℝ) ×ˢ T, f z ∂μ ≠ ∞) (a : ℝ) :
    ∫⁻ z in Ioc a (a + c) ×ˢ T, f z ∂μ = 0 := by
  set S : ℕ → Set (ℝ × β) := fun n ↦ Ioc (a + n * c) (a + n * c + c) ×ˢ T
  have hS (n : ℕ) : NullMeasurableSet (S n) μ := by
    have heq : S n = (Ioc (a + n * c) (a + n * c + c) ×ˢ (univ : Set β)) ∩
        ((univ : Set ℝ) ×ˢ T) := by
      rw [prod_inter_prod, inter_univ, univ_inter]
    rw [heq]
    exact (measurableSet_Ioc.prod MeasurableSet.univ).nullMeasurableSet.inter hT
  have hshift : MeasurableEmbedding fun z : ℝ × β ↦ (z.1 + c, z.2) :=
    (measurableEmbedding_addRight c).prodMap MeasurableEmbedding.id
  have hstep (n : ℕ) : ∫⁻ z in S (n + 1), f z ∂μ = ∫⁻ z in S n, f z ∂μ := by
    rw [← hμ.setLIntegral_comp_preimage_emb hshift]
    have hpre : (fun z : ℝ × β ↦ (z.1 + c, z.2)) ⁻¹' S (n + 1) = S n := by
      ext z
      simp only [S, mem_preimage, mem_prod, mem_Ioc, Nat.cast_add, Nat.cast_one]
      constructor <;> rintro ⟨⟨h₁, h₂⟩, h₃⟩ <;> refine ⟨⟨?_, ?_⟩, h₃⟩ <;> linarith
    rw [hpre]
    exact lintegral_congr_ae ((ae_restrict_mem₀ (hS n)).mono fun z hz ↦ hf z.1 z.2 hz.2)
  have hconst (n : ℕ) : ∫⁻ z in S n, f z ∂μ = ∫⁻ z in S 0, f z ∂μ := by
    induction n with
    | zero => rfl
    | succ n ih => rw [hstep, ih]
  have hdisj : Pairwise (AEDisjoint μ on S) := fun m n hmn ↦
    (disjoint_prod.2 (Or.inl <| by
      have h := pairwise_disjoint_Ioc_add_zsmul a c (Nat.cast_injective.ne hmn)
      simpa only [Function.onFun, natCast_zsmul, add_smul, one_smul, nsmul_eq_mul, ← add_assoc,
        Int.cast_natCast] using h)).aedisjoint
  have hle : ∑' n, ∫⁻ z in S n, f z ∂μ ≤ ∫⁻ z in (univ : Set ℝ) ×ˢ T, f z ∂μ := by
    rw [← lintegral_iUnion₀ hS hdisj]
    exact lintegral_mono_set (iUnion_subset fun n ↦ prod_mono (subset_univ _) le_rfl)
  simp only [hconst] at hle
  have h0 : ∫⁻ z in S 0, f z ∂μ = 0 := by
    by_contra h
    exact hfin (top_le_iff.1 ((ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) h) ▸ hle))
  simpa [S] using h0

/-- **Periodic functions on a strip.** Let `μ` be a measure on `ℝ × β` invariant under the
translation `(s, t) ↦ (s + c, t)` for some `c ≠ 0`, and let `f` be periodic in `s` with period `c`
on a null-measurable strip `ℝ × T`. If the integral of `f` over the strip is finite, then it is
zero. No measurability of `f` is assumed. -/
theorem setLIntegral_univ_prod_eq_zero_of_periodic {β : Type*} [MeasurableSpace β]
    {μ : Measure (ℝ × β)} {T : Set β} (hT : NullMeasurableSet ((univ : Set ℝ) ×ˢ T) μ)
    {f : ℝ × β → ℝ≥0∞} {c : ℝ} (hc : c ≠ 0)
    (hμ : MeasurePreserving (fun z : ℝ × β ↦ (z.1 + c, z.2)) μ μ)
    (hf : ∀ s, ∀ t ∈ T, f (s + c, t) = f (s, t))
    (hfin : ∫⁻ z in (univ : Set ℝ) ×ˢ T, f z ∂μ ≠ ∞) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ T, f z ∂μ = 0 := by
  wlog hc' : 0 < c generalizing c
  · have hpos : 0 < -c := neg_pos.2 (lt_of_le_of_ne (not_lt.1 hc') hc)
    let e : ℝ × β ≃ᵐ ℝ × β := (MeasurableEquiv.addRight c).prodCongr (MeasurableEquiv.refl β)
    have hμ' : MeasurePreserving (fun z : ℝ × β ↦ (z.1 + -c, z.2)) μ μ := by
      have heq : (e.symm : ℝ × β → ℝ × β) = fun z ↦ (z.1 + -c, z.2) :=
        funext fun z ↦ Prod.ext (sub_eq_add_neg z.1 c) rfl
      rw [← heq]
      exact hμ.symm e
    refine this hpos.ne' hμ' (fun s t ht ↦ ?_) hpos
    simpa [sub_eq_add_neg] using (hf (s + -c) t ht).symm
  -- The strip is the union of the period rectangles `(n c, (n + 1) c] × T`.
  have hunion : (univ : Set ℝ) ×ˢ T = ⋃ n : ℤ, Ioc (n • c) (n • c + c) ×ˢ T := by
    rw [← iUnion_prod_const]
    simpa only [zero_add, add_smul, one_smul] using
      congrArg (· ×ˢ T) (iUnion_Ioc_add_zsmul hc' 0).symm
  refine le_antisymm ?_ zero_le
  rw [hunion]
  refine (lintegral_iUnion_le _ _).trans (le_of_eq ?_)
  simp [setLIntegral_Ioc_prod_eq_zero_of_periodic hT hμ hf hfin]

/-- Translation of the second variable preserves the product of any measure on `α` with Lebesgue
measure. No s-finiteness of `μ` is needed. -/
private theorem measurePreserving_prodMap_id_add_right {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (c : ℝ) :
    MeasurePreserving (Prod.map (id : α → α) (· + c)) (μ.prod volume) (μ.prod volume) :=
  ⟨measurable_id.prodMap (measurable_add_const c), by
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_add_const c), Measure.map_id,
      (measurePreserving_add_right volume c).map_eq]⟩

/-- **Functions periodic in the second variable.** If `g` has period `c` in its second variable on
`α × ℝ`, its integrals over all horizontal bands `S × [τ, τ + c]` of width `c` agree, for any
measure `μ` on `α` and any `S : Set α`. No measurability, s-finiteness, or sign assumption is
needed. -/
theorem setLIntegral_prod_Icc_add_eq_of_periodic {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {c : ℝ} {S : Set α} {g : α × ℝ → ℝ≥0∞}
    (hper : ∀ s t, g (s, t + c) = g (s, t)) (τ₁ τ₂ : ℝ) :
    ∫⁻ z in S ×ˢ Icc τ₁ (τ₁ + c), g z ∂μ.prod volume =
      ∫⁻ z in S ×ˢ Icc τ₂ (τ₂ + c), g z ∂μ.prod volume := by
  rw [setLIntegral_congr (Measure.set_prod_ae_eq .rfl Ioc_ae_eq_Icc.symm),
    setLIntegral_congr (Measure.set_prod_ae_eq .rfl Ioc_ae_eq_Icc.symm)]
  rcases le_or_gt c 0 with hc | hc
  · rw [Ioc_eq_empty (by linarith), Ioc_eq_empty (by linarith)]
  let ν : Measure (α × ℝ) := (μ.prod volume).restrict (S ×ˢ univ)
  have hres (A : Set ℝ) (hA : MeasurableSet A) :
      ν.restrict (univ ×ˢ A) = (μ.prod volume).restrict (S ×ˢ A) := by
    rw [Measure.restrict_restrict (MeasurableSet.univ.prod hA), prod_inter_prod, univ_inter,
      inter_univ]
  have hsplit (a b : ℝ) : ∫⁻ z in S ×ˢ Ioc a (a + c), g z ∂μ.prod volume =
      ∑' n : ℤ, ∫⁻ z in S ×ˢ (Ioc a (a + c) ∩ Ioc (b + n • c) (b + (n + 1) • c)),
        g z ∂μ.prod volume := by
    have hunion : (univ : Set α) ×ˢ Ioc a (a + c) =
        ⋃ n : ℤ, (univ : Set α) ×ˢ (Ioc a (a + c) ∩ Ioc (b + n • c) (b + (n + 1) • c)) := by
      rw [← prod_iUnion, ← inter_iUnion, iUnion_Ioc_add_zsmul hc b, inter_univ]
    rw [← hres _ measurableSet_Ioc, hunion,
      lintegral_iUnion (fun _ ↦ MeasurableSet.univ.prod (measurableSet_Ioc.inter measurableSet_Ioc))
        (fun _ _ hmn ↦ disjoint_prod.2 (Or.inr
          ((pairwise_disjoint_Ioc_add_zsmul b c hmn).mono inter_subset_right inter_subset_right)))]
    exact tsum_congr fun n ↦ by rw [hres _ (measurableSet_Ioc.inter measurableSet_Ioc)]
  rw [hsplit τ₁ τ₂, hsplit τ₂ τ₁, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.neg_apply]
  have hemb : MeasurableEmbedding (Prod.map (id : α → α) (· + (-n) • c)) :=
    MeasurableEmbedding.id.prodMap (measurableEmbedding_addRight _)
  rw [← (measurePreserving_prodMap_id_add_right μ _).setLIntegral_comp_preimage_emb hemb]
  have hpre : Prod.map (id : α → α) (· + (-n) • c) ⁻¹'
      (S ×ˢ (Ioc τ₁ (τ₁ + c) ∩ Ioc (τ₂ + (-n) • c) (τ₂ + (-n + 1) • c))) =
      S ×ˢ (Ioc τ₂ (τ₂ + c) ∩ Ioc (τ₁ + n • c) (τ₁ + (n + 1) • c)) := by
    rw [preimage_prod_map_prod, preimage_id, preimage_inter, preimage_add_const_Ioc,
      preimage_add_const_Ioc, inter_comm]
    congr 2 <;> simp only [add_smul, neg_smul, one_smul] <;> ring_nf
  rw [hpre]
  exact lintegral_congr fun z ↦
    Function.Periodic.zsmul (f := fun t ↦ g (z.1, t)) (hper z.1) (-n) z.2

/-- **Translating by a period over part of the strip.** If `g` has period `c` in its second
variable over a null-measurable set `S`, its integral over `S × (T - c)` is its integral over
`S × T`, for every `T ⊆ ℝ` and every measure `μ` on `α`. No measurability of `g` or `T` and no
s-finiteness of `μ` is needed. -/
theorem setLIntegral_prod_preimage_add_eq_of_periodic {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {c : ℝ} {S : Set α} (hS : NullMeasurableSet S μ) {g : α × ℝ → ℝ≥0∞}
    (hper : ∀ s ∈ S, ∀ t, g (s, t + c) = g (s, t)) (T : Set ℝ) :
    ∫⁻ z in S ×ˢ ((· + c) ⁻¹' T), g z ∂μ.prod volume = ∫⁻ z in S ×ˢ T, g z ∂μ.prod volume := by
  have hemb : MeasurableEmbedding (Prod.map (id : α → α) (· + c)) :=
    MeasurableEmbedding.id.prodMap (measurableEmbedding_addRight c)
  rw [← (measurePreserving_prodMap_id_add_right μ c).setLIntegral_comp_preimage_emb hemb g (S ×ˢ T),
    preimage_prod_map_prod, preimage_id]
  have hSu : NullMeasurableSet (S ×ˢ (univ : Set ℝ)) (μ.prod volume) := by
    rw [prod_univ]
    exact hS.preimage Measure.quasiMeasurePreserving_fst
  have hae : ∀ᵐ z ∂(μ.prod volume).restrict (S ×ˢ ((· + c) ⁻¹' T)), z.1 ∈ S :=
    ae_mono (Measure.restrict_mono (prod_mono subset_rfl (subset_univ _)) le_rfl)
      ((ae_restrict_mem₀ hSu).mono fun _ hz ↦ hz.1)
  exact lintegral_congr_ae (hae.mono fun z hz ↦ (hper z.1 hz z.2).symm)

/-! ### Averaging over windows -/

/-- The integral of any `ℝ≥0∞`-valued function over the window `(c - r, c + r) × T` is lower
semicontinuous in the centre `c`. No measurability of `g` or `T` and no s-finiteness of `μ` is
needed. -/
theorem lowerSemicontinuous_setLIntegral_Ioo_sub_add_prod {β : Type*} [MeasurableSpace β]
    (μ : Measure (ℝ × β)) (g : ℝ × β → ℝ≥0∞) (r : ℝ) (T : Set β) :
    LowerSemicontinuous fun c ↦ ∫⁻ z in Ioo (c - r) (c + r) ×ˢ T, g z ∂μ := by
  rcases le_or_gt r 0 with hr | _
  · have hempty (c : ℝ) : Ioo (c - r) (c + r) = ∅ := Ioo_eq_empty (by linarith)
    simp_rw [hempty, empty_prod, setLIntegral_empty]
    exact lowerSemicontinuous_const
  intro c₀ y hy
  let A : ℕ → Set (ℝ × β) := fun n ↦
    Ioo (c₀ - r + 1 / ((n : ℝ) + 1)) (c₀ + r - 1 / ((n : ℝ) + 1)) ×ˢ T
  have hmono : Monotone A := fun m n hmn ↦ prod_mono (Ioo_subset_Ioo
    (add_le_add_right (one_div_le_one_div_of_le (by positivity) (by gcongr)) _)
    (sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by gcongr)) _)) subset_rfl
  have hunion : ⋃ n, A n = Ioo (c₀ - r) (c₀ + r) ×ˢ T := by
    refine subset_antisymm (iUnion_subset fun n ↦ prod_mono (Ioo_subset_Ioo
      (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
      (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])) subset_rfl) ?_
    rintro ⟨s, t⟩ ⟨⟨hs₁, hs₂⟩, ht⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (sub_pos.2 hs₁) (sub_pos.2 hs₂))
    exact mem_iUnion.2 ⟨n, ⟨by linarith [lt_min_iff.1 hn], by linarith [lt_min_iff.1 hn]⟩, ht⟩
  have hlim := tendsto_setLIntegral_of_monotone (μ := μ) (f := g) hmono
  rw [hunion] at hlim
  obtain ⟨n, hn⟩ := ((hlim.eventually (lt_mem_nhds hy)).exists)
  filter_upwards [Ioo_mem_nhds
    (sub_lt_self c₀ (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity))
    (lt_add_of_pos_right c₀ (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity))] with c hc
  exact hn.trans_le (lintegral_mono_set (prod_mono
    (Ioo_subset_Ioo (by linarith [hc.2]) (by linarith [hc.1])) subset_rfl))

/-- The integral of any `ℝ≥0∞`-valued function over the window `(c - r, c + r) × T` is measurable
in the centre `c`. No measurability of `g` or `T` and no s-finiteness of `μ` is needed. -/
theorem measurable_setLIntegral_Ioo_sub_add_prod {β : Type*} [MeasurableSpace β]
    (μ : Measure (ℝ × β)) (g : ℝ × β → ℝ≥0∞) (r : ℝ) (T : Set β) :
    Measurable fun c ↦ ∫⁻ z in Ioo (c - r) (c + r) ×ˢ T, g z ∂μ :=
  (lowerSemicontinuous_setLIntegral_Ioo_sub_add_prod μ g r T).measurable

/-- **Averaging over windows.** The integrals of any `ℝ≥0∞`-valued function over the windows
`(c - r, c + r) × T` of the strip `ℝ × T`, integrated over the centre `c`, give `2 r` times its
integral over the strip. No measurability of `g` or `T` and no s-finiteness of `μ` is needed. -/
theorem lintegral_setLIntegral_Ioo_sub_add_prod {β : Type*} [MeasurableSpace β]
    (μ : Measure (ℝ × β)) (g : ℝ × β → ℝ≥0∞) (r : ℝ) (T : Set β) :
    ∫⁻ c, ∫⁻ z in Ioo (c - r) (c + r) ×ˢ T, g z ∂μ =
      ENNReal.ofReal (2 * r) * ∫⁻ z in (univ : Set ℝ) ×ˢ T, g z ∂μ := by
  rcases le_or_gt r 0 with hr | hr
  · have hempty (c : ℝ) : Ioo (c - r) (c + r) = ∅ := Ioo_eq_empty (by linarith)
    simp [hempty, ENNReal.ofReal_eq_zero.2 (by linarith)]
  let ρ : Measure ℝ := ((μ.restrict ((univ : Set ℝ) ×ˢ T)).withDensity g).map Prod.fst
  have hρ {A : Set ℝ} (hA : MeasurableSet A) : ρ A = ∫⁻ z in A ×ˢ T, g z ∂μ := by
    rw [Measure.map_apply measurable_fst hA, ← prod_univ,
      withDensity_apply g (hA.prod MeasurableSet.univ),
      Measure.restrict_restrict (hA.prod MeasurableSet.univ), prod_inter_prod, inter_univ,
      univ_inter]
  simp_rw [← hρ measurableSet_Ioo, ← hρ MeasurableSet.univ]
  by_cases hinf : ∃ n : ℤ, ρ (Ico (n • r) ((n + 1) • r)) = ∞
  · obtain ⟨n, hn⟩ := hinf
    rw [(top_le_iff (a := ρ univ)).1 (hn ▸ measure_mono (subset_univ _)),
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    refine top_le_iff.1 (le_trans ?_ (setLIntegral_le_lintegral (Ioo (n • r) ((n + 1) • r)) _))
    rw [setLIntegral_congr_fun measurableSet_Ioo fun c hc ↦
      top_le_iff.1 (hn ▸ measure_mono fun x hx ↦ by
        simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one, add_mul, one_mul] at hc hx
        exact ⟨by linarith [hc.2, hx.1], by linarith [hc.1, hx.2]⟩),
      setLIntegral_const, Real.volume_Ioo, ENNReal.top_mul]
    exact (ENNReal.ofReal_pos.2 (by simp only [add_smul, one_smul]; linarith)).ne'
  · push Not at hinf
    have : SigmaFinite ρ := ⟨⟨⟨fun k ↦ Ico (Equiv.intEquivNat.symm k • r)
      ((Equiv.intEquivNat.symm k + 1) • r), fun _ ↦ trivial, fun k ↦ (hinf _).lt_top, by
      rw [Equiv.intEquivNat.symm.surjective.iUnion_comp (fun n : ℤ ↦ Ico (n • r) ((n + 1) • r))]
      simpa only [zero_add] using iUnion_Ico_add_zsmul hr 0⟩⟩⟩
    have hm : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioo (p.1 - r) (p.1 + r)} :=
      (measurableSet_lt (by fun_prop) (by fun_prop)).inter
        (measurableSet_lt (by fun_prop) (by fun_prop))
    have h1 (c : ℝ) : ρ (Ioo (c - r) (c + r)) =
        ∫⁻ x, {p : ℝ × ℝ | p.2 ∈ Ioo (p.1 - r) (p.1 + r)}.indicator 1 (c, x) ∂ρ := by
      rw [← lintegral_indicator_one measurableSet_Ioo]
      exact lintegral_congr fun x ↦ by simp [indicator]
    simp_rw [h1]
    rw [lintegral_lintegral_swap
      (f := fun c x ↦ {p : ℝ × ℝ | p.2 ∈ Ioo (p.1 - r) (p.1 + r)}.indicator 1 (c, x))
      (measurable_const.indicator hm).aemeasurable, ← lintegral_const]
    refine lintegral_congr fun x ↦ ?_
    have hiff (c : ℝ) : x ∈ Ioo (c - r) (c + r) ↔ c ∈ Ioo (x - r) (x + r) :=
      ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩⟩
    trans ∫⁻ c, (Ioo (x - r) (x + r)).indicator 1 c
    · exact lintegral_congr fun c ↦ by simp only [indicator, Pi.one_apply, mem_ofPred_eq, hiff]
    · rw [lintegral_indicator_one measurableSet_Ioo, Real.volume_Ioo]; congr 1; ring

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
less than `ε`, then for some `ρ` so are its integrals over the windows `(a'ₖ + ρ, b'ₖ - ρ) × T`
whose ends eventually reach at most `C` beyond the original ones, `aₖ ≤ a'ₖ + C` and
`b'ₖ ≤ bₖ + C`. -/
theorem exists_eventually_lintegral_Ioo_prod_lt_of_le {ι β : Type*} [MeasurableSpace β]
    {μ : Measure (ℝ × β)} {l : Filter ι} {f : ι → ℝ × β → ℝ≥0∞} {T : Set β} {a b a' b' : ι → ℝ}
    {C : ℝ} {ε : ℝ≥0∞} (ha : ∀ᶠ k in l, a k ≤ a' k + C) (hb : ∀ᶠ k in l, b' k ≤ b k + C)
    (hE : ∃ ρ, ∀ᶠ k in l, ∫⁻ z in Ioo (a k + ρ) (b k - ρ) ×ˢ T, f k z ∂μ < ε) :
    ∃ ρ, ∀ᶠ k in l, ∫⁻ z in Ioo (a' k + ρ) (b' k - ρ) ×ˢ T, f k z ∂μ < ε := by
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
