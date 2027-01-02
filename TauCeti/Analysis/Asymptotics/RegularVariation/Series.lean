/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Asymptotics.RegularVariation.Sequence
import TauCeti.Analysis.SumIntegralComparisons.NatFloor
import TauCeti.Data.Nat.ModEq

/-!
# Tails of regularly varying series

Let `a` be a regularly varying sequence with index `ρ < -1`, in the sense that its extension
`x ↦ a ⌈x⌉₊` to the real line is regularly varying. Then `a` is summable
(`TauCeti.IsRegularlyVarying.summable_of_natCeil`), and its tails satisfy the discrete form of
Karamata's theorem,

```text
∑_{j ≥ k} a j ∼ k a k / (-(ρ + 1))     as k → ∞.
```

For the masses `p k = P(ξ = k)` of a law on `ℕ` this compares the tail `P(ξ ≥ k)` with the single
mass `p k`: for `p k ∼ L k / k ^ (1 + θ)` with `θ > 0` and `L` slowly varying, it gives
`P(ξ ≥ k) ∼ k p k / θ`. Such comparisons between a tail and an individual mass are what local
limit theorems and the analysis of a single large jump use.

The comparison extends to sequences `f` with `f j / a j → c`, whose tails are
`∼ c k a k / (-(ρ + 1))`.
If instead `f` vanishes off a residue class modulo `d` and `f j / a j → c` along this class, the
tails are `∼ (c / d) k a k / (-(ρ + 1))`. This is the form taken by the masses of a lattice law of
span `d`, such as the size of a Bienaymé–Galton–Watson tree, when a local limit theorem gives their
asymptotics on the lattice.

## Main results

* `TauCeti.IsRegularlyVarying.tendsto_tsum_nat_add_div_of_natCeil`: **Karamata's theorem for
  tails of series**, `(∑' j, a (j + k)) / (k a k) → (-(ρ + 1))⁻¹`.
* `TauCeti.IsRegularlyVarying.tendsto_tsum_nat_add_div_of_tendsto_div_of_natCeil`: the same for a
  sequence `f` with `f j / a j → c`, `(∑' j, f (j + k)) / (k a k) → c (-(ρ + 1))⁻¹`.
* `TauCeti.IsRegularlyVarying.tendsto_tsum_nat_add_div_of_modEq_of_natCeil`: the same for a
  sequence `f` carried by a residue class modulo `d`, with the limit divided by `d`.

## Implementation notes

The tail is an integral of a step function (`TauCeti.integral_Ioi_natFloor_eq_tsum`): for `k ≥ 1`,
`∫_{t > 1} a ⌊k t⌋₊ / a k dt = (∑' j, a (j + k)) / (k a k)`. The integrands converge pointwise to
`t ^ ρ` by regular variation, and Potter's bound dominates them by a multiple of `t ^ σ` for any
`ρ < σ < -1`, uniformly in `k`, so dominated convergence gives the limit `∫_{t > 1} t ^ ρ dt`.

## References

* N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Encyclopedia of
  Mathematics and its Applications 27, Cambridge University Press, 1987, Proposition 1.5.10 for
  the integral form of the tail estimate and §1.9 for regularly varying sequences.
-/

public section

open Filter MeasureTheory Set Topology

namespace TauCeti

variable {ρ : ℝ} {a : ℕ → ℝ}

/-- The rescaled step function `t ↦ a ⌊k t⌋₊ / a k` on `(1, ∞)` is dominated, for all large `k`,
by `C 2 ^ (-σ) t ^ σ`, for any `ρ < σ ≤ 0` and `C > 1`. -/
private theorem eventually_forall_norm_div_le (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊)
    {σ C : ℝ} (hσ : ρ < σ) (hσ0 : σ ≤ 0) (hC : 1 < C) :
    ∀ᶠ k : ℕ in atTop, ∀ t ∈ Ioi (1 : ℝ),
      ‖a ⌊k * t⌋₊ / a k‖ ≤ C * 2 ^ (-σ) * t ^ σ := by
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < a n := by
    simpa using tendsto_natCast_atTop_atTop.eventually h.eventually_pos
  filter_upwards [h.eventually_forall_le_mul_rpow_mul_of_natCeil hσ hC,
    eventually_forall_ge_atTop.2 hpos, eventually_ge_atTop 1] with k hle hpos hk t ht
  have ht0 : (0 : ℝ) < t := one_pos.trans ht
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  set m := ⌊(k : ℝ) * t⌋₊
  have hkm : k ≤ m := Nat.le_floor (le_mul_of_one_le_right hk0.le ht.le)
  have hm : (k : ℝ) * t / 2 ≤ m := by
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hk.trans hkm
    linarith [Nat.lt_floor_add_one ((k : ℝ) * t)]
  have hmk : t / 2 ≤ (m : ℝ) / k := by
    rw [le_div_iff₀ hk0]
    linarith
  rw [Real.norm_of_nonneg (div_nonneg (hpos m hkm).le (hpos k le_rfl).le),
    div_le_iff₀ (hpos k le_rfl)]
  refine (hle m hkm).trans (mul_le_mul_of_nonneg_right ?_ (hpos k le_rfl).le)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (zero_lt_one.trans hC).le
  calc ((m : ℝ) / k) ^ σ ≤ (t / 2) ^ σ :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hmk hσ0
    _ = 2 ^ (-σ) * t ^ σ := by
        rw [Real.div_rpow ht0.le zero_le_two, Real.rpow_neg zero_le_two, div_eq_inv_mul]

/-- **Karamata's theorem for tails of series.** If `a` is a regularly varying sequence with index
`ρ < -1`, then `∑_{j ≥ k} a j ∼ k a k / (-(ρ + 1))`: the ratio of the tail `∑' j, a (j + k)` and
`k a k` tends to `(-(ρ + 1))⁻¹`. -/
theorem IsRegularlyVarying.tendsto_tsum_nat_add_div_of_natCeil
    (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊) (hρ : ρ < -1) :
    Tendsto (fun k : ℕ ↦ (∑' j, a (j + k)) / (k * a k)) atTop (𝓝 (-(ρ + 1))⁻¹) := by
  set σ := (ρ - 1) / 2
  have hσ : ρ < σ := by simp only [σ]; linarith
  have hσ1 : σ < -1 := by simp only [σ]; linarith
  set F : ℕ → ℝ → ℝ := fun k t ↦ a ⌊k * t⌋₊ / a k
  set g : ℝ → ℝ := fun t ↦ 2 * 2 ^ (-σ) * t ^ σ
  have hg : IntegrableOn g (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt hσ1 one_pos).const_mul _
  have hFm (k : ℕ) : AEStronglyMeasurable (F k) (volume.restrict (Ioi 1)) :=
    ((measurable_from_nat.comp (Nat.measurable_floor.comp (measurable_const_mul (k : ℝ)))).div_const
      _).aestronglyMeasurable
  have hbound := eventually_forall_norm_div_le h hσ (by linarith) one_lt_two
  -- The integrals of the rescaled step functions converge to `∫_{t > 1} t ^ ρ dt`.
  have hlim : Tendsto (fun k ↦ ∫ t in Ioi 1, F k t) atTop (𝓝 (∫ t in Ioi (1 : ℝ), t ^ ρ)) := by
    refine tendsto_integral_filter_of_dominated_convergence g (Eventually.of_forall hFm)
      (hbound.mono fun k hk ↦ (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall hk)) hg
      ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht ↦ ?_))
    have ht0 : (0 : ℝ) < t := one_pos.trans ht
    refine h.tendsto_div_of_natCeil (Or.inl ht0.ne') tendsto_id ?_
    simpa [Function.comp_def, mul_comm] using
      (tendsto_nat_floor_mul_div_atTop ht0.le).comp tendsto_natCast_atTop_atTop
  have hval : ∫ t in Ioi (1 : ℝ), t ^ ρ = (-(ρ + 1))⁻¹ := by
    have hρ1 : ρ + 1 ≠ 0 := by linarith
    rw [integral_Ioi_rpow_of_lt hρ one_pos, Real.one_rpow]
    field_simp
  rw [hval] at hlim
  -- For large `k`, each integral is the normalized tail.
  refine hlim.congr' ?_
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < a n := by
    simpa using tendsto_natCast_atTop_atTop.eventually h.eventually_pos
  filter_upwards [hbound, hpos, eventually_ge_atTop 1] with k hk hak hk1
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk1
  have hFi : IntegrableOn (F k) (Ioi 1) :=
    hg.mono' (hFm k) ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall hk))
  have hi : IntegrableOn (fun t : ℝ ↦ a ⌊t⌋₊) (Ioi ((k : ℝ) * 1)) := by
    rw [← integrableOn_Ioi_comp_mul_left_iff _ _ hk0]
    refine (hFi.const_mul (a k)).congr (.of_forall fun t ↦ ?_)
    simp only [F, mul_div_cancel₀ _ hak.ne']
  simp only [F, integral_div]
  rw [integral_comp_mul_left_Ioi (fun t ↦ a ⌊t⌋₊) 1 hk0, mul_one,
    integral_Ioi_natFloor_eq_tsum k (by simpa using hi), smul_eq_mul]
  field_simp

/-- A sequence `f` with `f j / a j → c`, for a regularly varying sequence `a` with index `ρ < -1`,
is summable. -/
theorem IsRegularlyVarying.summable_of_tendsto_div_of_natCeil
    (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊) (hρ : ρ < -1) {f : ℕ → ℝ} {c : ℝ}
    (hf : Tendsto (fun j ↦ f j / a j) atTop (𝓝 c)) : Summable f := by
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < a n := by
    simpa using tendsto_natCast_atTop_atTop.eventually h.eventually_pos
  exact summable_of_isBigO_nat (h.summable_of_natCeil hρ) <|
    Asymptotics.isBigO_of_div_tendsto_nhds (hpos.mono fun _ hn h0 ↦ absurd h0 hn.ne') c hf

/-- **Karamata's theorem for tails of series, against a comparison sequence.** If `a` is a
regularly varying sequence with index `ρ < -1` and `f j / a j → c`, then
`∑_{j ≥ k} f j ∼ c k a k / (-(ρ + 1))`: the ratio of the tail `∑' j, f (j + k)` and `k a k` tends
to `c (-(ρ + 1))⁻¹`. -/
theorem IsRegularlyVarying.tendsto_tsum_nat_add_div_of_tendsto_div_of_natCeil
    (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊) (hρ : ρ < -1) {f : ℕ → ℝ} {c : ℝ}
    (hf : Tendsto (fun j ↦ f j / a j) atTop (𝓝 c)) :
    Tendsto (fun k : ℕ ↦ (∑' j, f (j + k)) / (k * a k)) atTop (𝓝 (c * (-(ρ + 1))⁻¹)) := by
  set κ := (-(ρ + 1))⁻¹
  have hκ : 0 < κ := inv_pos.2 (by linarith)
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < a n := by
    simpa using tendsto_natCast_atTop_atTop.eventually h.eventually_pos
  have hsa := h.summable_of_natCeil hρ
  have hsf := h.summable_of_tendsto_div_of_natCeil hρ hf
  have hR := h.tendsto_tsum_nat_add_div_of_natCeil hρ
  -- The tail of `f` is `c` times the tail of `a`, up to a small multiple of the tail of `a`.
  have hU : Tendsto (fun k : ℕ ↦ (∑' j, f (j + k)) / (k * a k) - c * ((∑' j, a (j + k)) /
      (k * a k))) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    set δ := ε / (κ + 1)
    have hδ : 0 < δ := div_pos hε (by linarith)
    have hsmall : ∀ᶠ j : ℕ in atTop, |f j - c * a j| ≤ δ * a j := by
      filter_upwards [Metric.tendsto_nhds.1 hf δ hδ, hpos] with j hj haj
      rw [Real.dist_eq] at hj
      rw [show f j - c * a j = (f j / a j - c) * a j by field_simp, abs_mul, abs_of_pos haj]
      exact mul_le_mul_of_nonneg_right hj.le haj.le
    filter_upwards [eventually_forall_ge_atTop.2 hsmall, eventually_forall_ge_atTop.2 hpos,
      eventually_ge_atTop 1, (tendsto_order.1 hR).2 (κ + 1) (by linarith)] with k hk hak hk1 hRk
    have hka : (0 : ℝ) < k * a k := mul_pos (Nat.cast_pos.2 hk1) (hak k le_rfl)
    have hsum : Summable fun j ↦ a (j + k) := (summable_nat_add_iff k).2 hsa
    have hbound : |∑' j, (f (j + k) - c * a (j + k))| ≤ δ * ∑' j, a (j + k) := by
      refine tsum_of_norm_bounded (f := fun j ↦ f (j + k) - c * a (j + k))
        (hsum.hasSum.mul_left δ) fun j ↦ ?_
      simpa using hk (j + k) (Nat.le_add_left k j)
    have heq : ∑' j, (f (j + k) - c * a (j + k)) = ∑' j, f (j + k) - c * ∑' j, a (j + k) := by
      rw [((summable_nat_add_iff k).2 hsf).tsum_sub (hsum.mul_left c), hsum.tsum_mul_left]
    rw [Real.dist_eq, sub_zero, mul_div_assoc', ← sub_div, ← heq, abs_div, abs_of_pos hka,
      div_lt_iff₀ hka]
    calc |∑' j, (f (j + k) - c * a (j + k))| ≤ δ * ∑' j, a (j + k) := hbound
      _ = δ * ((∑' j, a (j + k)) / (k * a k)) * (k * a k) := by
          rw [mul_assoc, div_mul_cancel₀ _ hka.ne']
      _ < ε * (k * a k) := by
          refine mul_lt_mul_of_pos_right ?_ hka
          calc δ * ((∑' j, a (j + k)) / (k * a k)) < δ * (κ + 1) :=
                mul_lt_mul_of_pos_left hRk hδ
            _ = ε := div_mul_cancel₀ _ (by linarith)
  have hlim := hU.add (hR.const_mul c)
  rw [zero_add] at hlim
  exact hlim.congr fun k ↦ sub_add_cancel _ _

/-- The block sums `F j = ∑_{i < d} f (j + i)` of a sequence `f` carried by a residue class modulo
`d` satisfy `F j / a j → c` along all `j`, if `f j / a j → c` along the class, for a regularly
varying `a`: the block at `j` carries the single term `f (j + s j)` with `s j < d`. -/
private theorem tendsto_sum_range_add_div_of_modEq (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊)
    {d m : ℕ} {f : ℕ → ℝ} {c : ℝ} {s : ℕ → ℕ} (hsd : ∀ j, s j < d)
    (hsm : ∀ j, j + s j ≡ m [MOD d]) (hF : ∀ j, ∑ i ∈ Finset.range d, f (j + i) = f (j + s j))
    (hf : Tendsto (fun j ↦ f j / a j) (atTop ⊓ 𝓟 {j | j ≡ m [MOD d]}) (𝓝 c)) :
    Tendsto (fun j ↦ (∑ i ∈ Finset.range d, f (j + i)) / a j) atTop (𝓝 c) := by
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < a n := by
    simpa using tendsto_natCast_atTop_atTop.eventually h.eventually_pos
  have hshift : Tendsto (fun j ↦ j + s j) atTop (atTop ⊓ 𝓟 {j | j ≡ m [MOD d]}) :=
    tendsto_inf.2 ⟨tendsto_atTop_mono (fun j ↦ Nat.le_add_right j (s j)) tendsto_id,
      tendsto_principal.2 (.of_forall hsm)⟩
  -- As `s j < d`, the ratio `(j + s j) / j` tends to `1`, and so does `a (j + s j) / a j`.
  have hratio : Tendsto (fun j ↦ ((j + s j : ℕ) : ℝ) / j) atTop (𝓝 1) := by
    have hsmall : Tendsto (fun j : ℕ ↦ (s j : ℝ) / j) atTop (𝓝 0) :=
      squeeze_zero' (.of_forall fun j ↦ by positivity)
        (.of_forall fun j ↦ div_le_div_of_nonneg_right (Nat.cast_le.2 (hsd j).le)
          (Nat.cast_nonneg j)) (tendsto_const_div_atTop_nhds_zero_nat (d : ℝ))
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add hsmall
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with j hj
    push_cast
    field_simp
  have hadiv := h.tendsto_div_of_natCeil (Or.inl one_ne_zero) tendsto_id hratio
  rw [Real.one_rpow] at hadiv
  have h2 := (hf.comp hshift).mul hadiv
  rw [mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [(hshift.mono_right inf_le_left).eventually hpos] with j hj
  simp only [Function.comp_apply, id, hF]
  rw [div_mul_div_comm, mul_comm (a (j + s j)), mul_div_mul_right _ _ hj.ne']

/-- The tail of the block sums `F j = ∑_{i < d} f (j + i)` is `d` times the tail of `f`, up to
boundary terms. If each block satisfies `∑_{i < d} |f (k + i)| = |F k|`, as when it meets the
support of `f` at most once, and `F j / a j` converges for an eventually positive `a`, then these
boundary terms are negligible against `k a k`. -/
private theorem tendsto_mul_tsum_sub_tsum_sum_range_div {d : ℕ} {f : ℕ → ℝ} {c : ℝ}
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < a n) (hsf : Summable f)
    (habs : ∀ k, ∑ i ∈ Finset.range d, |f (k + i)| = |∑ i ∈ Finset.range d, f (k + i)|)
    (hFa : Tendsto (fun j ↦ (∑ i ∈ Finset.range d, f (j + i)) / a j) atTop (𝓝 c)) :
    Tendsto (fun k : ℕ ↦ (d * ∑' j, f (j + k) - ∑' j, ∑ i ∈ Finset.range d, f (j + k + i)) /
      (k * a k)) atTop (𝓝 0) := by
  set F : ℕ → ℝ := fun j ↦ ∑ i ∈ Finset.range d, f (j + i)
  set E : ℕ → ℝ := fun k ↦ ∑ t ∈ Finset.range d, ∑ i ∈ Finset.range t, f (k + i)
  -- The difference of the tails is the sum `E k` of the boundary terms.
  have htail (k : ℕ) : d * ∑' j, f (j + k) - ∑' j, ∑ i ∈ Finset.range d, f (j + k + i) = E k := by
    have hsk : Summable fun j ↦ f (j + k) := (summable_nat_add_iff k).2 hsf
    have hterm (t : ℕ) :
        ∑' j, f (j + k + t) = ∑' j, f (j + k) - ∑ i ∈ Finset.range t, f (k + i) := by
      have h1 : ∑ i ∈ Finset.range t, f (k + i) = ∑ i ∈ Finset.range t, f (i + k) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [add_comm]
      have h2 : ∑' j, f (j + k + t) = ∑' j, f (j + t + k) :=
        tsum_congr fun j ↦ by rw [Nat.add_right_comm]
      rw [h1, h2, ← hsk.sum_add_tsum_nat_add t, add_sub_cancel_left]
    rw [Summable.tsum_finsetSum fun t _ ↦ (summable_nat_add_iff (k + t)).2 hsf |>.congr
      fun j ↦ by rw [add_assoc]]
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      sub_sub_cancel, E]
  have hE (k : ℕ) : |E k| ≤ d * |F k| :=
    calc |E k| ≤ ∑ t ∈ Finset.range d, ∑ i ∈ Finset.range t, |f (k + i)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _t ∈ Finset.range d, ∑ i ∈ Finset.range d, |f (k + i)| :=
          Finset.sum_le_sum fun _ ht ↦ Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_subset_range.2 (Finset.mem_range.1 ht).le) fun _ _ _ ↦ abs_nonneg _
      _ = d * |F k| := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, habs]
  -- As `F k / a k` converges, `d |F k| / (k a k) → 0`.
  have hFk : Tendsto (fun k : ℕ ↦ d * (F k / a k) / k) atTop (𝓝 0) := by
    simpa using ((hFa.const_mul (d : ℝ)).div_atTop tendsto_natCast_atTop_atTop)
  refine squeeze_zero_norm' ?_ (by simpa using hFk.abs)
  filter_upwards [hpos, eventually_ge_atTop 1] with k hak hk
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  rw [htail, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hk0 hak), abs_div, abs_mul, abs_div,
    abs_of_pos hak, abs_of_pos hk0, Nat.abs_cast, div_le_div_iff₀ (mul_pos hk0 hak) hk0]
  calc |E k| * k ≤ d * |F k| * k := by gcongr; exact hE k
    _ = d * (|F k| / a k) * (k * a k) := by field_simp

/-- **Karamata's theorem for tails of series supported on a residue class.** Let `a` be a regularly
varying sequence with index `ρ < -1`. If `f` vanishes off the residue class of `m` modulo `d`, and
`f j / a j → c` as `j → ∞` in this class, then `∑_{j ≥ k} f j ∼ (c / d) k a k / (-(ρ + 1))`: only
one index in `d` carries mass, so the tail is `1 / d` times what it would be if `f j / a j → c`
along all `j`. For `d = 0` both sides are eventually `0`, through `c / 0 = 0`. -/
theorem IsRegularlyVarying.tendsto_tsum_nat_add_div_of_modEq_of_natCeil
    (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊) (hρ : ρ < -1) {d m : ℕ}
    {f : ℕ → ℝ} {c : ℝ} (hf0 : ∀ j, ¬j ≡ m [MOD d] → f j = 0)
    (hf : Tendsto (fun j ↦ f j / a j) (atTop ⊓ 𝓟 {j | j ≡ m [MOD d]}) (𝓝 c)) :
    Tendsto (fun k : ℕ ↦ (∑' j, f (j + k)) / (k * a k)) atTop
      (𝓝 (c / d * (-(ρ + 1))⁻¹)) := by
  rcases eq_or_ne d 0 with rfl | hd
  · -- For `d = 0`, `f` is carried by `{m}`, so its tails vanish from `m + 1` on.
    rw [Nat.cast_zero, div_zero, zero_mul]
    refine tendsto_const_nhds.congr' ((eventually_gt_atTop m).mono fun k hk ↦ ?_)
    dsimp only
    rw [eq_comm, tsum_congr fun j ↦ hf0 (j + k) (by rw [Nat.modEq_zero_iff]; omega), tsum_zero,
      zero_div]
  choose s hs hsu using fun j ↦ Nat.existsUnique_lt_add_modEq hd j m
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < a n := by
    simpa using tendsto_natCast_atTop_atTop.eventually h.eventually_pos
  -- A block of `d` consecutive terms carries the single term of the block in the class.
  have hblock (g : ℕ → ℝ) (hg : ∀ j, ¬j ≡ m [MOD d] → g j = 0) (j : ℕ) :
      ∑ i ∈ Finset.range d, g (j + i) = g (j + s j) :=
    Finset.sum_eq_single_of_mem _ (Finset.mem_range.2 (hs j).1) fun i hi hij ↦
      hg _ fun hm ↦ hij (hsu j i ⟨Finset.mem_range.1 hi, hm⟩)
  set F : ℕ → ℝ := fun j ↦ ∑ i ∈ Finset.range d, f (j + i)
  have hF (j : ℕ) : F j = f (j + s j) := hblock f hf0 j
  have hFa : Tendsto (fun j ↦ F j / a j) atTop (𝓝 c) :=
    tendsto_sum_range_add_div_of_modEq h (fun j ↦ (hs j).1) (fun j ↦ (hs j).2) hF hf
  -- `|f j| ≤ |F j|`, since `F j = f j` in the class, so `f` is summable.
  have hsf : Summable f := by
    refine (h.summable_of_tendsto_div_of_natCeil hρ hFa).abs.of_norm_bounded fun j ↦ ?_
    by_cases hj : j ≡ m [MOD d]
    · rw [Real.norm_eq_abs, hF, ← hsu j 0 ⟨Nat.pos_of_ne_zero hd, by simpa using hj⟩, add_zero]
    · rw [hf0 j hj, norm_zero]
      exact abs_nonneg _
  have hE := tendsto_mul_tsum_sub_tsum_sum_range_div hpos hsf (fun k ↦ by
    rw [hblock (fun j ↦ |f j|) (fun j hj ↦ by simp [hf0 j hj]) k, hblock f hf0 k]) hFa
  -- Karamata's theorem for `F` now gives the tail of `f`.
  have hlim := ((h.tendsto_tsum_nat_add_div_of_tendsto_div_of_natCeil hρ hFa).add hE).div_const
    (d : ℝ)
  rw [add_zero, show c * (-(ρ + 1))⁻¹ / d = c / d * (-(ρ + 1))⁻¹ by ring] at hlim
  refine hlim.congr fun k ↦ ?_
  rw [← add_div, add_sub_cancel, mul_div_assoc, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hd)]

end TauCeti
