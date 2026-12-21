/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import TauCeti.MeasureTheory.Function.Lorentz
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.StronglyMeasurable.OperatorField
import TauCeti.Probability.Martingale.Gundy

/-!
# Weak `L¹` bounds for martingale transforms

Let `f` be a martingale indexed by `ℕ` with values in a real Banach space `E`, and let
`z : Ω → E →L[ℝ] Y` and `v : ℕ → Ω → E →L[ℝ] Y` be operator-valued coefficient fields. The
transform of `f` at time `n` is

`T f = z (f 0) + ∑_{k < n} v (k + 1) (f (k + 1) - f k)`.

If the transform satisfies a weak-type `(q, q)` estimate `‖T g‖_{q, ∞} ≤ K ‖g n‖_q` for every
martingale `g` on the same filtration with `g n ∈ Lᵠ`, for some `1 ≤ q < ∞`, and the coefficients
`v (k + 1)`, `k < n`, satisfy `‖v (k + 1) x‖ ≤ L ‖x‖` almost everywhere for every vector `x`, then
it satisfies the weak-type `(1, 1)` estimate

`‖T f‖_{1, ∞} ≤ (18 K + 8 L) ‖f n‖₁`

for every martingale `f` with integrable values. No predictability of the coefficients is needed:
the weak `(q, q)` hypothesis is only applied to martingales on the same filtration, and the
coefficients enter only through their essential bounds. The exceptional set of each bound may
depend on the vector, so that no separability of `E` is needed. When the coefficients are
normalized so that `L ≤ 2 ^ (1 / q) K ≤ 2 K`, the constant is at most `34 K`.

The weak `(q, q)` hypothesis is only needed for martingales `g` whose initial value is measurable
for a σ-algebra `m₀` for which `f 0` is measurable. With `m₀` the initial σ-algebra this is no
restriction. For a filtration indexed by `ℤ` whose window starts at time `a`, the choice
`m₀ = ⨅ j, ℱ j` restricts the hypothesis to the martingales that extend, constant before `a`, to
the whole filtration.

## Main result

* `MeasureTheory.Martingale.eLorentzNorm_transform_le`: the weak `L¹` bound.

The form for windows of a filtration indexed by `ℤ`, for arbitrary predictable coefficients and
with constant `34 K`, is `TauCeti.MartingaleOnCover.eLorentzNorm_transform_le` in
`TauCeti.Probability.Martingale.Transform.WeakOne.TwoSided`.

## Implementation notes

At a height `t > 0` the martingale is split by its Gundy decomposition
(`MeasureTheory.Martingale.exists_gundy_decomposition`) at the height `t / (4 K)`. The bounded
good part is controlled in `Lᵠ` by `L¹`–`L^∞` interpolation
(`MeasureTheory.setLIntegral_enorm_le_rpow_le`) and then by the weak `(q, q)` hypothesis, the bad
part by the measure of the set where it has moved, and the part of small variation by Markov's
inequality. These contribute `6 K`, `12 K` and `8 L` to the constant. The initial value of the
bounded good part is `1_{‖f 0‖ < t} f 0`, which is `m₀`-measurable when `f 0` is. The
choice of height needs `K > 0`; the case `K = 0` follows by letting a positive bound decrease to
zero.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I:
  Martingales and Littlewood–Paley Theory*, Springer (2016), Section 3.5.c, pp. 229–235.
* R. F. Gundy, *A decomposition for `L¹`-bounded martingales*, Ann. Math. Statist. 39 (1968),
  134–138.
-/

public section

open Filter Finset MeasureTheory TauCeti
open scoped ENNReal NNReal Topology

namespace MeasureTheory.Martingale

-- `m₀` is declared before `m`, so that `m` remains the default instance in statements that also
-- mention `m₀`.
variable {Ω E Y : Type*} {m₀ m : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {z : Ω → E →L[ℝ] Y} {v : ℕ → Ω → E →L[ℝ] Y} {n : ℕ}

/-- The transform of a process `g` at time `n` by the initial coefficient `z` and the coefficients
`v`: `z (g 0) + ∑_{k < n} v (k + 1) (g (k + 1) - g k)`. -/
private def transform (z : Ω → E →L[ℝ] Y) (v : ℕ → Ω → E →L[ℝ] Y) (n : ℕ) (g : ℕ → Ω → E)
    (ω : Ω) : Y :=
  z ω (g 0 ω) + ∑ k ∈ range n, v (k + 1) ω (g (k + 1) ω - g k ω)

private theorem transform_def (g : ℕ → Ω → E) :
    transform z v n g = fun ω ↦ z ω (g 0 ω) + ∑ k ∈ range n, v (k + 1) ω (g (k + 1) ω - g k ω) :=
  rfl

private theorem transform_add (g b : ℕ → Ω → E) :
    transform z v n (g + b) = transform z v n g + transform z v n b := by
  funext ω
  simp only [transform, Pi.add_apply, map_add, add_sub_add_comm, sum_add_distrib]
  abel

/-- The transform vanishes at a point where the process has vanished up to time `n`. -/
private theorem transform_eq_zero {g : ℕ → Ω → E} {ω : Ω} (hg : ∀ j ≤ n, g j ω = 0) :
    transform z v n g ω = 0 := by
  rw [transform, hg 0 n.zero_le, map_zero, zero_add]
  refine sum_eq_zero fun k hk ↦ ?_
  have hk := mem_range.1 hk
  rw [hg (k + 1) hk, hg k hk.le, sub_self, map_zero]

private theorem aestronglyMeasurable_transform
    (hz : ∀ x, AEStronglyMeasurable (fun ω ↦ z ω x) μ)
    (hv : ∀ k < n, ∀ x, AEStronglyMeasurable (fun ω ↦ v (k + 1) ω x) μ) {g : ℕ → Ω → E}
    (hg : ∀ k, AEStronglyMeasurable (g k) μ) :
    AEStronglyMeasurable (transform z v n g) μ :=
  ((hg 0).clm_apply_of_forall hz).add <| Finset.aestronglyMeasurable_fun_sum _ fun k hk ↦
    ((hg (k + 1)).sub (hg k)).clm_apply_of_forall (hv k (mem_range.1 hk))

/-- A transform of a process starting at zero is bounded in `L¹` by the essential bound of the
coefficients times the total `L¹` variation. -/
private theorem lintegral_eNorm_transform_le {L : ℝ≥0}
    (hvL : ∀ k < n, ∀ x, ∀ᵐ ω ∂μ, ‖v (k + 1) ω x‖ₑ ≤ L * ‖x‖ₑ)
    {h : ℕ → Ω → E} (hh : ∀ k, AEStronglyMeasurable (h k) μ) (h0 : h 0 = 0) :
    ∫⁻ ω, ‖transform z v n h ω‖ₑ ∂μ ≤ L * ∑ k ∈ range n, eLpNorm (h (k + 1) - h k) 1 μ := by
  have hdiff (k : ℕ) : AEStronglyMeasurable (h (k + 1) - h k) μ := (hh (k + 1)).sub (hh k)
  calc ∫⁻ ω, ‖transform z v n h ω‖ₑ ∂μ
      ≤ ∫⁻ ω, ∑ k ∈ range n, (L : ℝ≥0∞) * ‖h (k + 1) ω - h k ω‖ₑ ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [(eventually_all_finset (range n)).2 fun k hk ↦
          ae_eNorm_apply_le_mul_of_forall (hvL k (mem_range.1 hk)) (hdiff k)] with ω hω
        rw [transform, h0, Pi.zero_apply, map_zero, zero_add]
        exact (eNorm_sum_le _ _).trans (sum_le_sum fun k hk ↦ hω k hk)
    _ = L * ∑ k ∈ range n, eLpNorm (h (k + 1) - h k) 1 μ := by
        rw [lintegral_finsetSum' (f := fun k ω ↦ (L : ℝ≥0∞) * ‖h (k + 1) ω - h k ω‖ₑ) _
          fun k _ ↦ (hdiff k).eNorm.const_mul _, mul_sum]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, eLpNorm_one_eq_lintegral_eNorm (hdiff k)]
        simp only [Pi.sub_apply]

/-- The constant of the good part: with `c = s / K`, the factor in front of `‖g n‖₁` is `2 K`. -/
private theorem ofReal_mul_rpow_mul_rpow_eq {q : ℝ} {K : ℝ≥0} (hK0 : 0 < K) {s : ℝ} (hs : 0 < s)
    {c : ℝ≥0} (hc : (c : ℝ) = s / K) :
    ENNReal.ofReal (2 * s) * ENNReal.ofReal (s ^ (-q)) * (K : ℝ≥0∞) ^ q * (c : ℝ≥0∞) ^ (q - 1) =
      2 * K := by
  have hK0' : (0 : ℝ) < K := hK0
  -- `c = s / K > 0`, so `c ^ (q - 1)` is finite for every real `q`.
  have hc0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (NNReal.coe_pos.1 (hc ▸ div_pos hs hK0')).ne'
  -- The identity in `ℝ`.
  have h : 2 * s * s ^ (-q) * (K : ℝ) ^ q * (c : ℝ) ^ (q - 1) = 2 * K := by
    rw [hc, Real.div_rpow hs.le hK0'.le, Real.rpow_sub_one hs.ne', Real.rpow_sub_one hK0'.ne',
      Real.rpow_neg hs.le]
    field_simp
  -- Both sides are finite, so it lifts to `ℝ≥0∞` through `ENNReal.toReal`.
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  simpa [ENNReal.toReal_ofReal, ← ENNReal.toReal_rpow, hs.le, Real.rpow_nonneg] using h

/-- The good part: a process bounded by `s / K` at time `n` whose transform satisfies the weak
`(q, q)` bound with constant `K` has `2 s μ {‖T g‖ > s} ≤ 2 K ‖g n‖₁`. -/
private theorem mul_measure_lt_eNorm_transform_le_of_bounded {q : ℝ} (hq : 1 ≤ q) {K : ℝ≥0}
    (hK0 : 0 < K) {s : ℝ} (hs : 0 < s) {c : ℝ≥0} (hc : (c : ℝ) = s / K) {g : ℕ → Ω → E}
    (hgm : AEStronglyMeasurable (g n) μ) (hgle : ∀ᵐ ω ∂μ, ‖g n ω‖ ≤ c)
    (hg1 : eLpNorm (g n) 1 μ ≠ ∞)
    (hK : MemLp (g n) (ENNReal.ofReal q) μ →
      eLorentzNorm (transform z v n g) (ENNReal.ofReal q) ∞ μ ≤
        K * eLpNorm (g n) (ENNReal.ofReal q) μ) :
    ENNReal.ofReal (2 * s) * μ {ω | ENNReal.ofReal s < ‖transform z v n g ω‖ₑ} ≤
      2 * K * eLpNorm (g n) 1 μ := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  -- `L¹`–`L^∞` interpolation: `‖g n‖_q ^ q ≤ c ^ (q - 1) ‖g n‖₁`.
  have hgq : eLpNorm (g n) (ENNReal.ofReal q) μ ^ q ≤
      (c : ℝ≥0∞) ^ (q - 1) * eLpNorm (g n) 1 μ := by
    have h := setLIntegral_enorm_le_rpow_le hgm hq0 hq (c : ℝ≥0∞)
    rw [Measure.restrict_eq_self_of_ae_mem (hgle.mono fun ω hω ↦ eNorm_le_coe.2 hω)] at h
    rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top hgm,
      ENNReal.toReal_ofReal hq0.le, ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' hq0,
      eLpNorm_one_eq_lintegral_eNorm hgm]
    simpa only [ENNReal.rpow_one] using h
  -- `g n ∈ L¹ ∩ L^∞ ⊆ Lᵠ`.
  have hgmem : MemLp (g n) (ENNReal.ofReal q) μ :=
    (memLp_one_iff_integrable.2 ⟨hgm, (hasFiniteIntegral_def _ _).2 <| by
        rw [← eLpNorm_one_eq_lintegral_eNorm hgm]; exact hg1.lt_top⟩).of_le_of_le
      (memLp_top_of_bound hgm c hgle) one_ne_zero (ENNReal.one_le_ofReal.2 hq) le_top
  have hW : eLorentzNorm (transform z v n g) (ENNReal.ofReal q) ∞ μ ^ q ≤
      (K : ℝ≥0∞) ^ q * ((c : ℝ≥0∞) ^ (q - 1) * eLpNorm (g n) 1 μ) := by
    calc _ ≤ ((K : ℝ≥0∞) * eLpNorm (g n) (ENNReal.ofReal q) μ) ^ q :=
          ENNReal.rpow_le_rpow (hK hgmem) hq0.le
      _ = (K : ℝ≥0∞) ^ q * eLpNorm (g n) (ENNReal.ofReal q) μ ^ q :=
          ENNReal.mul_rpow_of_nonneg _ _ hq0.le
      _ ≤ _ := by gcongr
  calc ENNReal.ofReal (2 * s) * μ {ω | ENNReal.ofReal s < ‖transform z v n g ω‖ₑ}
      ≤ ENNReal.ofReal (2 * s) * (ENNReal.ofReal (s ^ (-q)) *
          ((K : ℝ≥0∞) ^ q * ((c : ℝ≥0∞) ^ (q - 1) * eLpNorm (g n) 1 μ))) := by
        gcongr
        exact (measure_ofReal_lt_enorm_le_rpow_neg_mul_eLorentzNorm_top hq0 hs).trans
          (by gcongr)
    _ = (ENNReal.ofReal (2 * s) * ENNReal.ofReal (s ^ (-q)) * (K : ℝ≥0∞) ^ q *
          (c : ℝ≥0∞) ^ (q - 1)) * eLpNorm (g n) 1 μ := by ring
    _ = 2 * K * eLpNorm (g n) 1 μ := by rw [ofReal_mul_rpow_mul_rpow_eq hK0 hs hc]

/-- The part of small variation: a process starting at zero has
`2 s μ {‖T h‖ > s} ≤ 2 L ∑_{k < n} ‖h (k + 1) - h k‖₁`. -/
private theorem mul_measure_lt_eNorm_transform_le_of_variation
    (hz : ∀ x, AEStronglyMeasurable (fun ω ↦ z ω x) μ)
    (hv : ∀ k < n, ∀ x, AEStronglyMeasurable (fun ω ↦ v (k + 1) ω x) μ) {L : ℝ≥0}
    (hvL : ∀ k < n, ∀ x, ∀ᵐ ω ∂μ, ‖v (k + 1) ω x‖ₑ ≤ L * ‖x‖ₑ) {h : ℕ → Ω → E}
    (hh : ∀ k, AEStronglyMeasurable (h k) μ) (h0 : h 0 = 0) (s : ℝ) :
    ENNReal.ofReal (2 * s) * μ {ω | ENNReal.ofReal s < ‖transform z v n h ω‖ₑ} ≤
      2 * L * ∑ k ∈ range n, eLpNorm (h (k + 1) - h k) 1 μ := by
  have hsub : {ω | ENNReal.ofReal s < ‖transform z v n h ω‖ₑ} ⊆
      {ω | ENNReal.ofReal s ≤ ‖transform z v n h ω‖ₑ} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact hω.le
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_assoc, mul_assoc]
  gcongr 2 * ?_
  exact (mul_le_mul_right (measure_mono hsub) _).trans <|
    (mul_meas_ge_le_lintegral₀ (aestronglyMeasurable_transform hz hv hh).eNorm _).trans
      (lintegral_eNorm_transform_le hvL hh h0)

/-- Off the set where the bad part has moved, a large transform of `f = g + b + h` forces a large
transform of `g` or of `h`. -/
private theorem setOf_lt_eNorm_transform_subset {f g b h : ℕ → Ω → E}
    (hfgbh : ∀ k, f k = g k + b k + h k) {s : ℝ} (hs : 0 ≤ s) :
    {ω | ENNReal.ofReal (2 * s) < ‖transform z v n f ω‖ₑ} ⊆
      {ω | ENNReal.ofReal s < ‖transform z v n g ω‖ₑ} ∪ {ω | ∃ j ≤ n, b j ω ≠ 0} ∪
        {ω | ENNReal.ofReal s < ‖transform z v n h ω‖ₑ} := by
  intro ω hω
  by_contra hABC
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_exists, not_and,
    not_not] at hABC hω
  obtain ⟨⟨hA, hB⟩, hC⟩ := hABC
  have hTf : transform z v n f ω = transform z v n g ω + transform z v n h ω := by
    rw [show f = g + b + h from funext hfgbh, transform_add, transform_add, Pi.add_apply,
      Pi.add_apply, transform_eq_zero hB, add_zero]
  refine hω.not_ge ?_
  calc ‖transform z v n f ω‖ₑ ≤ ‖transform z v n g ω‖ₑ + ‖transform z v n h ω‖ₑ :=
        hTf ▸ eNorm_add_le _ _
    _ ≤ ENNReal.ofReal s + ENNReal.ofReal s := add_le_add hA hC
    _ = ENNReal.ofReal (2 * s) := by rw [← ENNReal.ofReal_add hs hs, two_mul]

/-- The distribution estimate behind the weak `L¹` bound, for a positive weak `(q, q)` constant
`K`: at every height `2 s > 0`, `2 s μ {‖T f‖ > 2 s} ≤ (18 K + 8 L) ‖f n‖₁`. -/
private theorem mul_measure_lt_eNorm_transform_le [CompleteSpace E] [SigmaFiniteFiltration μ ℱ]
    {f : ℕ → Ω → E} (hf : Martingale f ℱ μ) (hf₀ : StronglyMeasurable[m₀] (f 0))
    (hz : ∀ x, AEStronglyMeasurable (fun ω ↦ z ω x) μ)
    (hv : ∀ k < n, ∀ x, AEStronglyMeasurable (fun ω ↦ v (k + 1) ω x) μ) {L : ℝ≥0}
    (hvL : ∀ k < n, ∀ x, ∀ᵐ ω ∂μ, ‖v (k + 1) ω x‖ₑ ≤ L * ‖x‖ₑ) {q : ℝ} (hq : 1 ≤ q) {K : ℝ≥0}
    (hK0 : 0 < K)
    (hK : ∀ g : ℕ → Ω → E, Martingale g ℱ μ → StronglyMeasurable[m₀] (g 0) →
      MemLp (g n) (ENNReal.ofReal q) μ →
      eLorentzNorm (transform z v n g) (ENNReal.ofReal q) ∞ μ ≤
        K * eLpNorm (g n) (ENNReal.ofReal q) μ)
    {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal (2 * s) * μ {ω | ENNReal.ofReal (2 * s) < ‖transform z v n f ω‖ₑ} ≤
      (18 * K + 8 * L) * eLpNorm (f n) 1 μ := by
  -- The Gundy decomposition at the height `a = s / (2 K)`.
  set a := (s / (2 * K)).toNNReal
  have ha : (a : ℝ) = s / (2 * K) := Real.coe_toNNReal _ (by positivity)
  have h2a : ((2 * a : ℝ≥0) : ℝ) = s / K := by
    push_cast
    rw [ha]
    field_simp
  obtain ⟨g, b, h, hg, -, hh, hfgbh, hg0, -, hh0, -, hbd⟩ := hf.exists_gundy_decomposition a
  have hg0m : StronglyMeasurable[m₀] (g 0) := hg0 ▸
    hf₀.indicator (measurableSet_lt hf₀.norm.measurable measurable_const)
  obtain ⟨hgle, hg1, hbset, hhvar⟩ := hbd n
  have hmeas {u : ℕ → Ω → E} (hu : Martingale u ℱ μ) (k : ℕ) : AEStronglyMeasurable (u k) μ :=
    (hu.integrable k).aestronglyMeasurable
  set N := eLpNorm (f n) 1 μ
  have hN : N ≠ ∞ := (memLp_one_iff_integrable.2 (hf.integrable n)).eLpNorm_ne_top
  have hA := mul_measure_lt_eNorm_transform_le_of_bounded hq hK0 hs h2a (hmeas hg n)
    (by simpa using hgle)
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) hN) hg1) (hK g hg hg0m)
  have hC := mul_measure_lt_eNorm_transform_le_of_variation hz hv hvL (hmeas hh) hh0 s
  -- The bad part: `2 s = 4 K a`.
  have hta : ENNReal.ofReal (2 * s) = 4 * K * a := by
    rw [← ENNReal.toReal_eq_toReal_iff' ENNReal.ofReal_ne_top (by finiteness)]
    simp only [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * s), ENNReal.toReal_mul,
      ENNReal.coe_toReal, ha]
    field_simp
    norm_num
  calc ENNReal.ofReal (2 * s) * μ {ω | ENNReal.ofReal (2 * s) < ‖transform z v n f ω‖ₑ}
      ≤ ENNReal.ofReal (2 * s) * μ {ω | ENNReal.ofReal s < ‖transform z v n g ω‖ₑ} +
          4 * K * (a * μ {ω | ∃ j ≤ n, b j ω ≠ 0}) +
          ENNReal.ofReal (2 * s) * μ {ω | ENNReal.ofReal s < ‖transform z v n h ω‖ₑ} := by
        rw [← mul_assoc, ← hta, ← mul_add, ← mul_add]
        gcongr
        exact (measure_mono (setOf_lt_eNorm_transform_subset hfgbh hs.le)).trans
          ((measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _))
    _ ≤ 2 * K * (3 * N) + 4 * K * (3 * N) + 2 * L * (4 * N) :=
        add_le_add (add_le_add (hA.trans (by gcongr)) (by gcongr)) (hC.trans (by gcongr))
    _ = (18 * K + 8 * L) * N := by ring

/-- **Weak `L¹` bound for martingale transforms.** Let `f` be a martingale indexed by `ℕ` with
values in a real Banach space, on a filtration with σ-finite levels, and transform it at time `n`
by an initial coefficient field `z` and coefficient fields `v` whose fixed-vector orbits are
almost everywhere strongly measurable:

`T f = z (f 0) + ∑_{k < n} v (k + 1) (f (k + 1) - f k)`.

Let `m₀` be a σ-algebra for which `f 0` is strongly measurable, for instance `ℱ 0`. If, for every
`k < n` and every vector `x`, `‖v (k + 1) x‖ ≤ L ‖x‖` almost everywhere, and for some `1 ≤ q` the
transform satisfies the weak-type bound `‖T g‖_{q, ∞} ≤ K ‖g n‖_q` for every martingale `g` on
the same filtration with `m₀`-measurable initial value and `g n ∈ Lᵠ`, then
`‖T f‖_{1, ∞} ≤ (18 K + 8 L) ‖f n‖₁`. -/
theorem eLorentzNorm_transform_le [CompleteSpace E] [SigmaFiniteFiltration μ ℱ]
    {f : ℕ → Ω → E} (hf : Martingale f ℱ μ) (hf₀ : StronglyMeasurable[m₀] (f 0))
    (hz : ∀ x, AEStronglyMeasurable (fun ω ↦ z ω x) μ)
    (hv : ∀ k < n, ∀ x, AEStronglyMeasurable (fun ω ↦ v (k + 1) ω x) μ) {L : ℝ≥0}
    (hvL : ∀ k < n, ∀ x, ∀ᵐ ω ∂μ, ‖v (k + 1) ω x‖ₑ ≤ L * ‖x‖ₑ) {q : ℝ} (hq : 1 ≤ q) {K : ℝ≥0}
    (hK : ∀ g : ℕ → Ω → E, Martingale g ℱ μ → StronglyMeasurable[m₀] (g 0) →
      MemLp (g n) (ENNReal.ofReal q) μ →
      eLorentzNorm (fun ω ↦ z ω (g 0 ω) + ∑ k ∈ range n, v (k + 1) ω (g (k + 1) ω - g k ω))
        (ENNReal.ofReal q) ∞ μ ≤ K * eLpNorm (g n) (ENNReal.ofReal q) μ) :
    eLorentzNorm (fun ω ↦ z ω (f 0 ω) + ∑ k ∈ range n, v (k + 1) ω (f (k + 1) ω - f k ω))
      1 ∞ μ ≤ (18 * K + 8 * L) * eLpNorm (f n) 1 μ := by
  simp only [← transform_def] at hK ⊢
  have hN : eLpNorm (f n) 1 μ ≠ ∞ :=
    (memLp_one_iff_integrable.2 (hf.integrable n)).eLpNorm_ne_top
  have hmeas := aestronglyMeasurable_transform (n := n) hz hv fun k ↦
    (hf.integrable k).aestronglyMeasurable
  -- The bound for every weak `(q, q)` constant `K' > K`, from the distribution estimate.
  have key (K' : ℝ≥0) (hKK' : K < K') :
      eLorentzNorm (transform z v n f) 1 ∞ μ ≤ (18 * K' + 8 * L) * eLpNorm (f n) 1 μ := by
    have h := eLorentzNorm_top_rpow_le_of_rpow_mul_measure_le one_pos hmeas
      (K := (18 * K' + 8 * L) * eLpNorm (f n) 1 μ) fun t ht ↦ by
        rw [ENNReal.rpow_one, show t = 2 * (t / 2) by ring]
        exact mul_measure_lt_eNorm_transform_le hf hf₀ hz hv hvL hq (zero_le.trans_lt hKK')
          (fun g hg hg₀ hgm ↦ (hK g hg hg₀ hgm).trans (by gcongr)) (half_pos ht)
    rwa [ENNReal.ofReal_one, ENNReal.rpow_one] at h
  -- Let `K'` decrease to `K`.
  have htend : Tendsto (fun K' : ℝ≥0 ↦ (18 * (K' : ℝ≥0∞) + 8 * L) * eLpNorm (f n) 1 μ)
      (𝓝[>] K) (𝓝 ((18 * K + 8 * L) * eLpNorm (f n) 1 μ)) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inr hN)
    refine tendsto_nhdsWithin_of_tendsto_nhds (Tendsto.add_const _ ?_)
    exact ENNReal.Tendsto.const_mul (ENNReal.continuous_coe.tendsto K) (Or.inr (by norm_num))
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall key)

end MeasureTheory.Martingale
