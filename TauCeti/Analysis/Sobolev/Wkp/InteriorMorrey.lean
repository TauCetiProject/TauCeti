/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.InteriorMorrey
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
public import TauCeti.Analysis.Sobolev.Wkp.PreciseRepresentative
import TauCeti.Analysis.Holder.CompLinear
import TauCeti.Analysis.Holder.Jet.Bounds
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical
import TauCeti.Analysis.Sobolev.Wkp.Embedding
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Topology.Sets.Opens

/-!
# Continuity and differentiability of Sobolev functions in the interior

Let `Ω` be an open subset of a finite-dimensional real inner product space of dimension `n`, with
an additive Haar measure, and let `u ∈ W^{2,p}(Ω)`, `1 ≤ p ≤ ∞`. Its precise representative `u*`,
the limit of its averages over shrinking balls, agrees with `u` almost everywhere on `Ω`
(`TauCeti.Wkp.ae_eq_preciseRepresentative`). This file proves the interior embeddings of
`W^{2,p}(Ω)` into spaces of continuous and of continuously differentiable functions, and of
`W^{k+1,p}(Ω)` into spaces of `Cᵏ` functions:

* for `p > n / 2`, `u*` is continuous on `Ω`; it is `(2 - n / p)`-Hölder continuous on every
  compact subset of `Ω` when `n / 2 < p < n`, and `(1 - n / q)`-Hölder continuous there for every
  finite `q > n` when `p ≥ n`;
* for `p > n`, `u*` is `C¹` on `Ω`, its derivative in a direction `v` is the precise representative
  of the weak derivative `∂ᵥu`, and its derivative is `(1 - n / p)`-Hölder continuous on every
  compact subset of `Ω`;
* more generally, for `p > n` the precise representative of `u ∈ W^{k+1,p}(Ω)` is `Cᵏ` on `Ω`, and
  its `k`-th derivative is `(1 - n / p)`-Hölder continuous on every compact subset of `Ω`. At
  `p = ∞` the exponent is `1`: the `k`-th derivative is Lipschitz on compact subsets.

No regularity of `∂Ω` is needed. The bound `p > n / 2` cannot be lowered to `p = n / 2` once
`n ≥ 3`: `log log (1 + 1 / |x|)` lies in `W^{2,n/2}` of the unit ball and is unbounded. (For
`n = 2` and Lebesgue measure, `W^{2,1}(Ω)` is still continuous, by the critical embedding
`TauCeti.Wkp.exists_continuousOn_ae_eq_of_finrank_le`.) For a `W^{2,p}` strong solution of a
non-divergence-form equation, this is the sense in which it is a continuous, respectively `C¹`,
function. The case `p = n` is the borderline one: `W^{1,n}` functions need not be continuous or
even locally bounded once `n ≥ 2`, but one more derivative restores continuity, as used in the
Krylov–Safonov theory.

## The argument

Let `V` be open with compact closure in `Ω`.

* If `n / 2 < p < n`, the interior Sobolev embedding of order two
  (`TauCeti.Wkp.exists_sobolevEmbeddingL_of_isCompact_closure`) puts `u` in `W^{1,p⋆}(V)`, where
  `1 / p⋆ = 1 / p - 1 / n`
  (`TauCeti.Wkp.exists_w1p_value_ae_eq_of_isCompact_closure_of_lt_finrank`). Then `p⋆ > n`
  exactly because `p > n / 2`, and Morrey's exponent is `1 - n / p⋆ = 2 - n / p`.
* If `n ≤ p`, every `W^{1,p}(Ω)` function lies in `L^q(V)` for every finite `q`
  (`TauCeti.W1p.memLp_value_of_isCompact_closure_of_finrank_le`), and the first weak derivatives
  `∂ᵥu` of `u` lie in `W^{1,p}(Ω)` (`TauCeti.Wkp.exists_hasWeakLineDerivOn_value`), so `u`
  represents an element of `W^{1,q}(V)` (`TauCeti.Wkp.exists_w1p_value_ae_eq_of_isCompact_closure`).

In both cases the interior Morrey embedding of `W^{1,q}(V)` for some `q > n`
(`TauCeti.W1p.continuousOn_preciseRepresentative`,
`TauCeti.W1p.exists_holderOnWith_preciseRepresentative_of_isCompact`) applies, and the precise
representative only depends on `u` near each point (`preciseRepresentative_congr_ae_nhds`).

If `p > n`, Morrey's embedding applies to the derivatives `∂ᵢu ∈ W^{1,p}(Ω)` along an orthonormal
basis themselves: their precise representatives are continuous weak derivatives of the continuous
function `u*`, so `u*` is `C¹` (`TauCeti.contDiffOn_succ_of_forall_hasWeakLineDerivOn`), and its
derivative is the sum of their `(1 - n / p)`-Hölder continuous coordinates. For `u ∈ W^{k+1,p}(Ω)`
the same argument applies by induction on `k`, the derivatives `∂ᵢu` lying in `W^{k,p}(Ω)`: the
derivative of `u*` is the sum `∑ᵢ (∂ᵢu)* ⟪bᵢ, ·⟫`, whose `(k - 1)`-th derivative, Hölder
continuous by `TauCeti.holderOnWith_iteratedFDeriv_sum_smul_const`, is the `k`-th derivative of
`u*`.

## Main declarations

* `TauCeti.Wkp.exists_w1p_value_ae_eq_of_isCompact_closure`: `W^{2,p}(Ω) ⊆ W^{1,q}(V)` for every
  finite `q ≥ 1`, when `n ≤ p` and `V` is open with compact closure in `Ω`.
* `TauCeti.Wkp.exists_w1p_value_ae_eq_of_isCompact_closure_of_lt_finrank`:
  `W^{2,p}(Ω) ⊆ W^{1,p⋆}(V)`, `1 / p⋆ = 1 / p - 1 / n`, when `p < n` and `V` is open with compact
  closure in `Ω`.
* `TauCeti.Wkp.continuousOn_preciseRepresentative`: the precise representative of
  `u ∈ W^{2,p}(Ω)`, `n < 2 p`, is continuous on `Ω`.
* `TauCeti.Wkp.le_preciseRepresentative_of_ae_le`,
  `TauCeti.Wkp.preciseRepresentative_le_of_ae_le`: an almost-everywhere comparison between `u`
  and a continuous function on an open subset of `Ω` holds at every point for the precise
  representative.
* `TauCeti.Wkp.abs_preciseRepresentative_le`: an almost-everywhere bound `|u| ≤ M` on an open
  subset of `Ω` holds at every point for the precise representative.
* `TauCeti.Wkp.preciseRepresentative_nonneg`: an almost-everywhere nonnegativity `0 ≤ u` on an
  open subset of `Ω` holds at every point for the precise representative.
* `TauCeti.Wkp.preciseRepresentative_nonneg_of_mem_closure`: if `closure U ⊆ Ω` and `0 ≤ u` almost
  everywhere on the open set `U`, then `0 ≤ u*` on `closure U`.
* `TauCeti.Wkp.exists_holderOnWith_preciseRepresentative_of_isCompact_of_lt_finrank`: it is
  `(2 - n / p)`-Hölder continuous on every compact subset of `Ω`, when `n < 2 p` and `p < n`.
* `TauCeti.Wkp.exists_holderOnWith_preciseRepresentative_of_isCompact`: it is
  `(1 - n / q)`-Hölder continuous on every compact subset of `Ω`, for every finite `q > n`, when
  `n ≤ p`.
* `TauCeti.Wkp.contDiffOn_preciseRepresentative`: for `p > n`, the precise representative of
  `u ∈ W^{k+1,p}(Ω)` is `Cᵏ` on `Ω`.
* `TauCeti.Wkp.exists_holderOnWith_iteratedFDeriv_preciseRepresentative_of_isCompact`: for
  `p > n`, its `k`-th derivative is `(1 - n / p)`-Hölder continuous on every compact subset of `Ω`.
* `TauCeti.Wkp.fderiv_preciseRepresentative_apply`: for `p > n` and `u ∈ W^{2,p}(Ω)`, the
  derivative in the direction `v` is the precise representative of the weak derivative
  `∂ᵥu = TauCeti.Wkp.lineDerivL v 1 u`.
* `TauCeti.Wkp.exists_holderOnWith_fderiv_preciseRepresentative_of_isCompact`: for `p > n` and
  `u ∈ W^{2,p}(Ω)`, the derivative is `(1 - n / p)`-Hölder continuous on every compact subset of
  `Ω`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorems 7.10, 7.15, 7.17 and 7.26 and Corollary 7.11.
* L. C. Evans, *Partial Differential Equations*, §5.6.3, Theorem 6.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Module TauCeti.MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **`W^{2,p}(Ω) ⊆ W^{1,q}(V)` for `n ≤ p`.** Let `n ≤ p ≤ ∞`, where `n` is the dimension, and let
`V` be an open set with compact closure in `Ω`. Every `u ∈ W^{2,p}(Ω)` agrees almost everywhere
on `V` with an element of `W^{1,q}(V)`, for every finite `q ≥ 1`. -/
theorem Wkp.exists_w1p_value_ae_eq_of_isCompact_closure (hp : (finrank ℝ E : ℝ≥0∞) ≤ p)
    (u : Wkp mu Omega p 2) {V : Opens E} (hVc : IsCompact (closure (V : Set E)))
    (hVΩ : closure (V : Set E) ⊆ Omega) (q : ℝ≥0) [Fact (1 ≤ (q : ℝ≥0∞))] :
    ∃ w : W1p mu V q, W1p.value w =ᵐ[mu.restrict V] Wkp.value 2 u := by
  have hV : V ≤ Omega := SetLike.coe_subset_coe.1 (subset_closure.trans hVΩ)
  -- The directional weak derivatives of `u` are `W^{1,p}(Ω)` functions.
  choose d hd using fun v : E => Wkp.exists_hasWeakLineDerivOn_value 1 u v
  obtain ⟨w, hw⟩ := Wkp.exists_value_one_ae_eq_of_forall_hasWeakLineDerivOn (Omega := V)
    (p := (q : ℝ≥0∞)) (w := Wkp.value 2 u)
    (by simpa only [Wkp.value_lowerOrder_one] using
      W1p.memLp_value_of_isCompact_closure_of_finrank_le hp hVc hVΩ q (Wkp.lowerOrder 1 u))
    (fun v => Wkp.value 1 (d v))
    (fun v => by
      simpa only [Wkp.value_one] using
        W1p.memLp_value_of_isCompact_closure_of_finrank_le hp hVc hVΩ q (d v))
    fun v => (hd v).mono hV
  exact ⟨w, by simpa only [Wkp.value_one] using hw⟩

/-- **`W^{2,p}(Ω) ⊆ W^{1,p⋆}(V)` for `p < n`.** Let `p < n`, where `n` is the dimension, let
`1 / p⋆ = 1 / p - 1 / n`, and let `V` be an open set with compact closure in `Ω`. Then `1 ≤ p⋆`, and
every `u ∈ W^{2,p}(Ω)` agrees almost everywhere on `V` with an element of `W^{1,p⋆}(V)`. -/
theorem Wkp.exists_w1p_value_ae_eq_of_isCompact_closure_of_lt_finrank
    (hpn : p < finrank ℝ E) (u : Wkp mu Omega p 2) {V : Opens E}
    (hVc : IsCompact (closure (V : Set E))) (hVΩ : closure (V : Set E) ⊆ Omega) :
    ∃ (_ : Fact (1 ≤ (p⁻¹ - (finrank ℝ E : ℝ≥0∞)⁻¹)⁻¹)),
      ∃ w : W1p mu V (p⁻¹ - (finrank ℝ E : ℝ≥0∞)⁻¹)⁻¹,
        W1p.value w =ᵐ[mu.restrict V] Wkp.value 2 u := by
  have hinv : (finrank ℝ E : ℝ≥0∞)⁻¹ < p⁻¹ := ENNReal.inv_lt_inv.2 hpn
  have hexp : (p⁻¹ - (finrank ℝ E : ℝ≥0∞)⁻¹)⁻¹⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹ := by
    rw [inv_inv, tsub_add_cancel_of_le hinv.le]
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  obtain ⟨T, hT⟩ := Wkp.exists_sobolevEmbeddingL_of_isCompact_closure (mu := mu)
    (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hinv).ne') hexp hVc hVΩ 1
  exact ⟨inferInstance, T u, by simpa only [Wkp.value_one] using hT u⟩

/-- The exponent bookkeeping below the dimension: if `n / 2 < p < n` and `1 / p⋆ = 1 / p - 1 / n`,
then `p⋆` exceeds `n` and has Morrey exponent `1 - n / p⋆ = 2 - n / p`. -/
private theorem exponent_facts_of_lt {n : ℝ≥0∞} (hn : n ≠ ⊤) (hp2 : n < 2 * p) (hpn : p < n) :
    n < (p⁻¹ - n⁻¹)⁻¹ ∧
      ((1 : ℝ≥0∞) - n / (p⁻¹ - n⁻¹)⁻¹).toNNReal = ((2 : ℝ≥0∞) - n / p).toNNReal := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hptop : p ≠ ⊤ := (hpn.trans_le le_top).ne
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le (hp1.trans hpn.le)).ne'
  have hinv : n⁻¹ < p⁻¹ := ENNReal.inv_lt_inv.2 hpn
  -- `1 / p < 2 / n`, i.e. `1 / p - 1 / n < 1 / n`.
  have hinv2 : p⁻¹ < n⁻¹ + n⁻¹ := by
    rw [← two_mul, ← div_eq_mul_inv, ENNReal.lt_div_iff_mul_lt (Or.inl hn0) (Or.inl hn),
      mul_comm, ← div_eq_mul_inv, ENNReal.div_lt_iff (Or.inl hp0) (Or.inl hptop)]
    exact hp2
  refine ⟨?_, ?_⟩
  · rw [← ENNReal.inv_lt_inv, inv_inv]
    exact ENNReal.sub_lt_of_lt_add hinv.le hinv2
  · -- Both exponents are `2 - n / p`: `n / p⋆ = n (1 / p - 1 / n) = n / p - 1`.
    have hnp : n / (p⁻¹ - n⁻¹)⁻¹ = n / p - 1 := by
      rw [div_eq_mul_inv, inv_inv, ENNReal.mul_sub fun _ _ => hn, ENNReal.mul_inv_cancel hn0 hn,
        ← div_eq_mul_inv]
    have h1 : (1 : ℝ≥0∞) ≤ n / p := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl hp0) (Or.inl hptop), one_mul]
      exact hpn.le
    rw [hnp, ← tsub_tsub_tsub_cancel_right h1 (a := 2), ← one_add_one_eq_two,
      ENNReal.add_sub_cancel_right ENNReal.one_ne_top]

/-- For `n < 2 p`, on every open `V` with compact closure in `Ω`, an element of `W^{2,p}(Ω)` agrees
almost everywhere with an element of `W^{1,q}(V)` for some `q > n`. -/
private theorem Wkp.exists_w1p_value_ae_eq_of_lt_two_mul (hp : (finrank ℝ E : ℝ≥0∞) < 2 * p)
    (u : Wkp mu Omega p 2) {V : Opens E} (hVc : IsCompact (closure (V : Set E)))
    (hVΩ : closure (V : Set E) ⊆ Omega) :
    ∃ (q : ℝ≥0∞) (_ : Fact (1 ≤ q)), (finrank ℝ E : ℝ≥0∞) < q ∧
      ∃ w : W1p mu V q, W1p.value w =ᵐ[mu.restrict V] Wkp.value 2 u := by
  rcases le_or_gt (finrank ℝ E : ℝ≥0∞) p with hnp | hpn
  · have : Fact (1 ≤ ((finrank ℝ E + 1 : ℝ≥0) : ℝ≥0∞)) := ⟨by simp⟩
    exact ⟨_, this, by exact_mod_cast lt_add_one (finrank ℝ E),
      Wkp.exists_w1p_value_ae_eq_of_isCompact_closure hnp u hVc hVΩ _⟩
  · obtain ⟨_, w, hw⟩ :=
      Wkp.exists_w1p_value_ae_eq_of_isCompact_closure_of_lt_finrank hpn u hVc hVΩ
    exact ⟨_, inferInstance, (exponent_facts_of_lt (ENNReal.natCast_ne_top _) hp hpn).1, w, hw⟩

/-- **Continuity of `W^{2,p}` functions for `p` above half the dimension.** If `n < 2 p`, where `n`
is the dimension, the precise representative of any `u ∈ W^{2,p}(Ω)`, which agrees with `u` almost
everywhere on `Ω` (`TauCeti.Wkp.ae_eq_preciseRepresentative`), is continuous on `Ω`. -/
theorem Wkp.continuousOn_preciseRepresentative (hp : (finrank ℝ E : ℝ≥0∞) < 2 * p)
    (u : Wkp mu Omega p 2) :
    ContinuousOn (preciseRepresentative mu (Wkp.value 2 u)) Omega := by
  intro x hx
  obtain ⟨V, hxV, hVΩ, hVc⟩ := Opens.exists_mem_and_isCompact_closure hx
  -- On `V`, `u` is a `W^{1,q}` function with `q > n`, to which Morrey's embedding applies.
  obtain ⟨q, _, hq, w, hw⟩ := Wkp.exists_w1p_value_ae_eq_of_lt_two_mul hp u hVc hVΩ
  have heq : EqOn (preciseRepresentative mu (W1p.value w))
      (preciseRepresentative mu (Wkp.value 2 u)) V :=
    fun z hz => preciseRepresentative_congr_ae_nhds (V.isOpen.mem_nhds hz) hw
  exact (((W1p.continuousOn_preciseRepresentative hq w).congr heq.symm).continuousAt
    (V.isOpen.mem_nhds hxV)).continuousWithinAt

/-- **Pointwise lower comparison for the continuous representative.** If `n < 2 p`, where `n` is the
dimension, `g` is continuous on an open set `U ⊆ Ω`, and `g ≤ u` almost everywhere on `U` for
`u ∈ W^{2,p}(Ω)`, then `g ≤ u*` at every point of `U`. -/
theorem Wkp.le_preciseRepresentative_of_ae_le (hp : (finrank ℝ E : ℝ≥0∞) < 2 * p)
    (u : Wkp mu Omega p 2) {U : Set E} (hU : IsOpen U) (hUΩ : U ⊆ Omega) {g : E → ℝ}
    (hg : ContinuousOn g U) (hle : ∀ᵐ x ∂mu.restrict U, g x ≤ Wkp.value 2 u x)
    {x : E} (hx : x ∈ U) : g x ≤ preciseRepresentative mu (Wkp.value 2 u) x := by
  refine hg.le_of_ae_le (μ := mu) hU ((Wkp.continuousOn_preciseRepresentative hp u).mono hUΩ)
    ?_ x hx
  filter_upwards [hle, ae_restrict_of_ae_restrict_of_subset hUΩ
    (Wkp.ae_eq_preciseRepresentative 2 u)] with y hy hyū
  rwa [← hyū]

/-- **Pointwise upper comparison for the continuous representative.** If `n < 2 p`, where `n` is the
dimension, `g` is continuous on an open set `U ⊆ Ω`, and `u ≤ g` almost everywhere on `U` for
`u ∈ W^{2,p}(Ω)`, then `u* ≤ g` at every point of `U`. -/
theorem Wkp.preciseRepresentative_le_of_ae_le (hp : (finrank ℝ E : ℝ≥0∞) < 2 * p)
    (u : Wkp mu Omega p 2) {U : Set E} (hU : IsOpen U) (hUΩ : U ⊆ Omega) {g : E → ℝ}
    (hg : ContinuousOn g U) (hle : ∀ᵐ x ∂mu.restrict U, Wkp.value 2 u x ≤ g x)
    {x : E} (hx : x ∈ U) : preciseRepresentative mu (Wkp.value 2 u) x ≤ g x := by
  refine ((Wkp.continuousOn_preciseRepresentative hp u).mono hUΩ).le_of_ae_le (μ := mu) hU hg
    ?_ x hx
  filter_upwards [hle, ae_restrict_of_ae_restrict_of_subset hUΩ
    (Wkp.ae_eq_preciseRepresentative 2 u)] with y hy hyū
  rwa [← hyū]

/-- **Pointwise bounds on the continuous representative.** If `n < 2 p`, where `n` is the
dimension, and `u ∈ W^{2,p}(Ω)` satisfies `|u| ≤ M` almost everywhere on an open set `U ⊆ Ω`, then
its precise representative is bounded by `M` in absolute value at every point of `U`. -/
theorem Wkp.abs_preciseRepresentative_le (hp : (finrank ℝ E : ℝ≥0∞) < 2 * p)
    (u : Wkp mu Omega p 2) {U : Set E} (hU : IsOpen U) (hUΩ : U ⊆ Omega) {M : ℝ}
    (hM : ∀ᵐ x ∂mu.restrict U, |Wkp.value 2 u x| ≤ M) {x : E} (hx : x ∈ U) :
    |preciseRepresentative mu (Wkp.value 2 u) x| ≤ M :=
  abs_le.2
    ⟨Wkp.le_preciseRepresentative_of_ae_le hp u hU hUΩ continuousOn_const
        (hM.mono fun _ hy => (abs_le.1 hy).1) hx,
      Wkp.preciseRepresentative_le_of_ae_le hp u hU hUΩ continuousOn_const
        (hM.mono fun _ hy => (abs_le.1 hy).2) hx⟩

/-- **Pointwise nonnegativity of the continuous representative.** If `n < 2 p`, where `n` is the
dimension, and `u ∈ W^{2,p}(Ω)` is nonnegative almost everywhere on an open set `U ⊆ Ω`, then its
precise representative is nonnegative at every point of `U`. -/
theorem Wkp.preciseRepresentative_nonneg (hp : (finrank ℝ E : ℝ≥0∞) < 2 * p)
    (u : Wkp mu Omega p 2) {U : Set E} (hU : IsOpen U) (hUΩ : U ⊆ Omega)
    (hnn : ∀ᵐ x ∂mu.restrict U, 0 ≤ Wkp.value 2 u x) {x : E} (hx : x ∈ U) :
    0 ≤ preciseRepresentative mu (Wkp.value 2 u) x :=
  Wkp.le_preciseRepresentative_of_ae_le hp u hU hUΩ continuousOn_const hnn hx

/-- **Pointwise nonnegativity on the closure.** If `n < 2 p`, where `n` is the dimension, `U` is
an open set with `closure U ⊆ Ω`, and `u ∈ W^{2,p}(Ω)` is nonnegative almost everywhere on `U`,
then its precise representative is nonnegative on `closure U`. -/
theorem Wkp.preciseRepresentative_nonneg_of_mem_closure (hp : (finrank ℝ E : ℝ≥0∞) < 2 * p)
    (u : Wkp mu Omega p 2) {U : Set E} (hU : IsOpen U) (hUΩ : closure U ⊆ Omega)
    (hnn : ∀ᵐ x ∂mu.restrict U, 0 ≤ Wkp.value 2 u x) {x : E} (hx : x ∈ closure U) :
    0 ≤ preciseRepresentative mu (Wkp.value 2 u) x :=
  le_on_closure
    (fun _ hz ↦ Wkp.preciseRepresentative_nonneg hp u hU (subset_closure.trans hUΩ) hnn hz)
    continuousOn_const ((Wkp.continuousOn_preciseRepresentative hp u).mono hUΩ) hx

/-- Hölder continuity on a compact set transfers from a `W^{1,q}(V)` function to an element of
`W^{2,p}(Ω)` agreeing with it almost everywhere on an open `V ⊇ K`. -/
private theorem holderOnWith_preciseRepresentative_of_ae_eq {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {u : Wkp mu Omega p 2} {V : Opens E} {w : W1p mu V q}
    (hw : W1p.value w =ᵐ[mu.restrict V] Wkp.value 2 u) {K : Set E} (hKV : K ⊆ V) {C α : ℝ≥0}
    (hC : HolderOnWith C α (preciseRepresentative mu (W1p.value w)) K) :
    HolderOnWith C α (preciseRepresentative mu (Wkp.value 2 u)) K :=
  hC.congr fun _ hz => preciseRepresentative_congr_ae_nhds (V.isOpen.mem_nhds (hKV hz)) hw

/-- **Hölder continuity of `W^{2,p}` functions for `n / 2 < p < n`.** If `n < 2 p` and `p < n`,
where `n` is the dimension, the precise representative of any `u ∈ W^{2,p}(Ω)` is Hölder
continuous with exponent `2 - n / p` on every compact subset of `Ω`. -/
theorem Wkp.exists_holderOnWith_preciseRepresentative_of_isCompact_of_lt_finrank
    (hp : (finrank ℝ E : ℝ≥0∞) < 2 * p) (hpn : p < finrank ℝ E) (u : Wkp mu Omega p 2)
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Omega) :
    ∃ C : ℝ≥0, HolderOnWith C ((2 : ℝ≥0∞) - finrank ℝ E / p).toNNReal
      (preciseRepresentative mu (Wkp.value 2 u)) K := by
  obtain ⟨hq, hα⟩ := exponent_facts_of_lt (ENNReal.natCast_ne_top _) hp hpn
  obtain ⟨V, hKV, hVΩ, hVc⟩ := Opens.exists_between_and_isCompact_closure hK hKΩ
  obtain ⟨_, w, hw⟩ := Wkp.exists_w1p_value_ae_eq_of_isCompact_closure_of_lt_finrank hpn u hVc hVΩ
  obtain ⟨C, hC⟩ := W1p.exists_holderOnWith_preciseRepresentative_of_isCompact hq w hK hKV
  rw [hα] at hC
  exact ⟨C, holderOnWith_preciseRepresentative_of_ae_eq hw hKV hC⟩

/-- **Hölder continuity of `W^{2,p}` functions for `p` at least the dimension.** If `n ≤ p ≤ ∞`,
where `n` is the dimension, then for every finite `q > n` the precise representative of any
`u ∈ W^{2,p}(Ω)` is Hölder continuous with exponent `1 - n / q` on every compact subset of `Ω`. -/
theorem Wkp.exists_holderOnWith_preciseRepresentative_of_isCompact
    (hp : (finrank ℝ E : ℝ≥0∞) ≤ p) (u : Wkp mu Omega p 2) {q : ℝ≥0}
    (hq : (finrank ℝ E : ℝ≥0∞) < q) {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Omega) :
    ∃ C : ℝ≥0, HolderOnWith C ((1 : ℝ≥0∞) - finrank ℝ E / q).toNNReal
      (preciseRepresentative mu (Wkp.value 2 u)) K := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨0, Set.subsingleton_of_subsingleton.holderOnWith _ _ _⟩
  have : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨(Nat.one_le_cast.2 finrank_pos).trans hq.le⟩
  obtain ⟨V, hKV, hVΩ, hVc⟩ := Opens.exists_between_and_isCompact_closure hK hKΩ
  obtain ⟨w, hw⟩ := Wkp.exists_w1p_value_ae_eq_of_isCompact_closure hp u hVc hVΩ q
  obtain ⟨C, hC⟩ := W1p.exists_holderOnWith_preciseRepresentative_of_isCompact hq w hK hKV
  exact ⟨C, holderOnWith_preciseRepresentative_of_ae_eq hw hKV hC⟩

/-! ### Derivatives of every order for `p` above the dimension -/

/-- The precise representative of the weak derivative `∂ᵥu` of `u ∈ W^{k+1,p}(Ω)` is a weak
derivative of the precise representative of `u` in the direction `v`. -/
private theorem Wkp.hasWeakLineDerivOn_preciseRepresentative_lineDerivL (v : E) (k : ℕ)
    (u : Wkp mu Omega p (k + 1)) :
    HasWeakLineDerivOn mu Omega (preciseRepresentative mu (Wkp.value (k + 1) u))
      (preciseRepresentative mu (Wkp.value k (Wkp.lineDerivL v k u))) v :=
  ((Wkp.hasWeakLineDerivOn_lineDerivL v k u).congr_ae
    (Wkp.ae_eq_preciseRepresentative (k + 1) u)).congr_ae_deriv
      (Wkp.ae_eq_preciseRepresentative k _)

/-- For `p > n`, the precise representative of `u ∈ W^{k+1,p}(Ω)` is continuous on `Ω`, by
Morrey's embedding for its first-order part. -/
private theorem Wkp.continuousOn_preciseRepresentative_of_finrank_lt
    (hp : (finrank ℝ E : ℝ≥0∞) < p) (k : ℕ) (u : Wkp mu Omega p (k + 1)) :
    ContinuousOn (preciseRepresentative mu (Wkp.value (k + 1) u)) Omega := by
  have h := W1p.continuousOn_preciseRepresentative hp (Wkp.toOrderL (Nat.le_add_left 1 k) u)
  rwa [← Wkp.value_one, Wkp.value_toOrderL] at h

/-- **The interior Morrey embedding of every order.** For `n < p ≤ ∞`, the precise representative
of `u ∈ W^{k+1,p}(Ω)` is `Cᵏ` on `Ω`, and its `k`-th derivative is `(1 - n / p)`-Hölder continuous
on every compact subset of `Ω`. -/
private theorem Wkp.contDiffOn_preciseRepresentative_and_holderOnWith
    (hp : (finrank ℝ E : ℝ≥0∞) < p) :
    ∀ (k : ℕ) (u : Wkp mu Omega p (k + 1)),
      ContDiffOn ℝ k (preciseRepresentative mu (Wkp.value (k + 1) u)) Omega ∧
        ∀ K : Set E, IsCompact K → K ⊆ Omega → ∃ C : ℝ≥0,
          HolderOnWith C ((1 : ℝ≥0∞) - finrank ℝ E / p).toNNReal
            (iteratedFDeriv ℝ k (preciseRepresentative mu (Wkp.value (k + 1) u))) K
  | 0, u => by
    have hc := Wkp.continuousOn_preciseRepresentative_of_finrank_lt hp 0 u
    refine ⟨by simpa using hc, fun K hK hKΩ ↦ ?_⟩
    obtain ⟨C, hC⟩ := W1p.exists_holderOnWith_preciseRepresentative_of_isCompact hp u hK hKΩ
    refine ⟨C, holderOnWith_iteratedFDeriv_zero_iff.2 ?_⟩
    rwa [Wkp.value_one]
  | k + 1, u => by
    -- By induction, the precise representatives of the weak derivatives `∂ᵢu ∈ W^{k+1,p}(Ω)` along
    -- an orthonormal basis are `Cᵏ`; they are continuous weak derivatives of that of `u`, hence its
    -- classical derivatives.
    set b := stdOrthonormalBasis ℝ E
    set G : Fin (finrank ℝ E) → E → ℝ := fun l ↦
      preciseRepresentative mu (Wkp.value (k + 1) (Wkp.lineDerivL (b l) (k + 1) u))
    have ih (l : Fin (finrank ℝ E)) :=
      Wkp.contDiffOn_preciseRepresentative_and_holderOnWith hp k (Wkp.lineDerivL (b l) (k + 1) u)
    have hu := Wkp.continuousOn_preciseRepresentative_of_finrank_lt hp (k + 1) u
    -- The precise representatives `G l` of the `∂ᵢu` are weak derivatives of that of `u`.
    obtain ⟨hD, hvD⟩ := contDiffOn_sum_innerSL_and_hasWeakFDerivOn (fun l ↦ (ih l).1)
      (hu.locallyIntegrableOn Omega.isOpen.measurableSet)
      fun l ↦ Wkp.hasWeakLineDerivOn_preciseRepresentative_lineDerivL (b l) (k + 1) u
    refine ⟨by exact_mod_cast hvD.contDiffOn_succ hu hD, fun K hK hKΩ ↦ ?_⟩
    choose C hC using fun l ↦ (ih l).2 K hK hKΩ
    -- The `k`-th derivative of `∑ₗ G l • ⟪b l, ·⟫` is Hölder on `K`.
    have hH := holderOnWith_iteratedFDeriv_sum_smul_const (fun l ↦ innerSL ℝ (b l))
      (fun l z hz ↦ (ih l).1.contDiffAt (Omega.isOpen.mem_nhds (hKΩ hz))) hC
    -- On `Ω` the derivative of the precise representative of `u` is `∑ₗ G l • ⟪b l, ·⟫`.
    refine ⟨_, holderOnWith_iteratedFDeriv_succ_iff.2 (hH.congr fun x hx ↦
      ((Filter.EventuallyEq.iteratedFDeriv ℝ (Filter.eventually_of_mem
        (Omega.isOpen.mem_nhds (hKΩ hx)) fun y hy ↦
          hvD.fderiv_eq_of_continuousOn hu hD.continuousOn hy) k).eq_of_nhds).symm)⟩

/-- **`W^{k+1,p}` functions are `Cᵏ` for `p` above the dimension.** If `n < p ≤ ∞`, where `n` is
the dimension, the precise representative of any `u ∈ W^{k+1,p}(Ω)` is `k` times continuously
differentiable on `Ω`. -/
theorem Wkp.contDiffOn_preciseRepresentative (hp : (finrank ℝ E : ℝ≥0∞) < p) (k : ℕ)
    (u : Wkp mu Omega p (k + 1)) :
    ContDiffOn ℝ k (preciseRepresentative mu (Wkp.value (k + 1) u)) Omega :=
  (Wkp.contDiffOn_preciseRepresentative_and_holderOnWith hp k u).1

/-- **Hölder continuity of the top derivative of `W^{k+1,p}` functions for `p` above the
dimension.** If `n < p ≤ ∞`, where `n` is the dimension, the `k`-th derivative of the precise
representative of any `u ∈ W^{k+1,p}(Ω)` is Hölder continuous with exponent `1 - n / p` on every
compact subset of `Ω`. -/
theorem Wkp.exists_holderOnWith_iteratedFDeriv_preciseRepresentative_of_isCompact
    (hp : (finrank ℝ E : ℝ≥0∞) < p) (k : ℕ) (u : Wkp mu Omega p (k + 1)) {K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ Omega) :
    ∃ C : ℝ≥0, HolderOnWith C ((1 : ℝ≥0∞) - finrank ℝ E / p).toNNReal
      (iteratedFDeriv ℝ k (preciseRepresentative mu (Wkp.value (k + 1) u))) K :=
  (Wkp.contDiffOn_preciseRepresentative_and_holderOnWith hp k u).2 K hK hKΩ

/-- **The classical derivative is the weak derivative.** If `n < p ≤ ∞`, where `n` is the
dimension, the derivative of the precise representative of `u ∈ W^{2,p}(Ω)` in the direction `v`
is, at every point of `Ω`, the precise representative of the weak derivative
`∂ᵥu = TauCeti.Wkp.lineDerivL v 1 u`. -/
theorem Wkp.fderiv_preciseRepresentative_apply (hp : (finrank ℝ E : ℝ≥0∞) < p)
    (u : Wkp mu Omega p 2) (v : E) {x : E} (hx : x ∈ Omega) :
    fderiv ℝ (preciseRepresentative mu (Wkp.value 2 u)) x v =
      preciseRepresentative mu (Wkp.value 1 (Wkp.lineDerivL v 1 u)) x := by
  set ū := preciseRepresentative mu (Wkp.value 2 u)
  have hū : ContDiffOn ℝ 1 ū Omega := Wkp.contDiffOn_preciseRepresentative hp 1 u
  -- Both sides are continuous weak derivatives of `ū` in the direction `v`.
  have h₁ : HasWeakLineDerivOn mu Omega ū (fun y => fderiv ℝ ū y v) v :=
    (hū.hasWeakFDerivOn_fderiv (μ := mu)).hasWeakLineDerivOn v
  have hc₁ : ContinuousOn (fun y => fderiv ℝ ū y v) Omega :=
    ((hū.continuousOn_fderiv_of_isOpen Omega.isOpen le_rfl).clm_apply continuousOn_const)
  have hc₂ := Wkp.continuousOn_preciseRepresentative_of_finrank_lt hp 0 (Wkp.lineDerivL v 1 u)
  exact Measure.eqOn_open_of_ae_eq
    (h₁.ae_eq (Wkp.hasWeakLineDerivOn_preciseRepresentative_lineDerivL v 1 u)) Omega.isOpen hc₁
    hc₂ hx

/-- **Hölder continuity of the derivative of `W^{2,p}` functions for `p` above the dimension.** If
`n < p ≤ ∞`, where `n` is the dimension, the derivative of the precise representative of any
`u ∈ W^{2,p}(Ω)` is Hölder continuous with exponent `1 - n / p` on every compact subset of `Ω`. -/
theorem Wkp.exists_holderOnWith_fderiv_preciseRepresentative_of_isCompact
    (hp : (finrank ℝ E : ℝ≥0∞) < p) (u : Wkp mu Omega p 2) {K : Set E} (hK : IsCompact K)
    (hKΩ : K ⊆ Omega) :
    ∃ C : ℝ≥0, HolderOnWith C ((1 : ℝ≥0∞) - finrank ℝ E / p).toNNReal
      (fderiv ℝ (preciseRepresentative mu (Wkp.value 2 u))) K := by
  obtain ⟨C, hC⟩ :=
    Wkp.exists_holderOnWith_iteratedFDeriv_preciseRepresentative_of_isCompact hp 1 u hK hKΩ
  exact ⟨C, holderOnWith_iteratedFDeriv_zero_iff.1
    (holderOnWith_iteratedFDeriv_succ_iff.1 hC)⟩

end TauCeti
