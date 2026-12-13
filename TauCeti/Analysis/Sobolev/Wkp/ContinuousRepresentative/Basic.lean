/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin
import TauCeti.Topology.UniformSpace.UniformConvergence.Complete

/-!
# Continuous representatives from a uniform bound on smooth functions

Let `Ω` be an open subset of a finite-dimensional real inner product space, and let `N` be a
continuous function on `W^{k,p}(Ω)`, for instance a nonnegative combination of the seminorms
`|u|_{j,p}`. Suppose that every `w ∈ W^{k,p}(Ω)` whose value has a representative `f`
smooth on `Ω` satisfies the sup bound `|f x| ≤ N w` at every `x ∈ Ω`. This file shows that the
bound then passes to all of `W^{k,p}(Ω)` when `p < ∞`: every `u` agrees almost everywhere on `Ω`
with a function `g` continuous on `Ω` with `|g x| ≤ N u` on `Ω`.

The argument is the density step of the embedding of `W^{k,p}(Ω)` into the bounded continuous
functions (Brenner–Scott, Lemma 4.3.4). If smooth representatives `f n` of `v n → u` are given, the
bound applied to `t • (v n - v m)`, which `t • (f n - f m)` represents, for `t` large and then
`n, m` large makes `(f n)` uniformly Cauchy on `Ω`
(`TauCeti.Wkp.exists_tendstoUniformlyOn_of_forall_contDiffOn_abs_le`). The uniform limit `g` is
continuous on `Ω`, represents `u` because a subsequence of the values converges almost everywhere,
and inherits the bound since `N` is continuous. Meyers–Serrin density
(`TauCeti.Wkp.exists_contDiffOn_approximation`) supplies the approximants for every `u`
(`TauCeti.Wkp.exists_continuousOn_ae_eq_of_forall_contDiffOn_abs_le`).

No boundedness or regularity of `Ω` is assumed here: the geometry enters only through the bound
on smooth functions. At `p = ∞` smooth functions are not dense in `W^{k,∞}(Ω)`, so the second
statement needs `p < ∞`. On a bounded domain an element of `W^{k,∞}(Ω)` is reduced to a finite
exponent by the inclusion `TauCeti.Wkp.ofExponentLEL`, whose effect on the diameter-weighted
seminorms is `TauCeti.Wkp.diam_rpow_mul_seminorm_ofExponentLEL_le`.

## Main declarations

* `TauCeti.Wkp.exists_tendstoUniformlyOn_of_forall_contDiffOn_abs_le`: smooth representatives of
  a convergent sequence converge uniformly on `Ω` to a bounded continuous representative of the
  limit.
* `TauCeti.Wkp.exists_continuousOn_ae_eq_of_forall_contDiffOn_abs_le`: for `p < ∞`, every element
  of `W^{k,p}(Ω)` has a representative continuous on `Ω` and satisfying the same bound.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer (2008), Lemma 4.3.4.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Topology

namespace TauCeti.Wkp

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {N : Wkp mu Omega p k → ℝ}

/-- **Uniform convergence of smooth representatives.** Let `N` be continuous on `W^{k,p}(Ω)`, and
suppose every `w ∈ W^{k,p}(Ω)` with a representative `f` smooth on `Ω` satisfies `|f x| ≤ N w` for
`x ∈ Ω`. If `v n → u` in `W^{k,p}(Ω)` and `f n` is a representative of `v n`
smooth on `Ω`, then the `f n` converge uniformly on `Ω` to a function `g` that is continuous on
`Ω`, represents `u` almost everywhere on `Ω`, and satisfies `|g x| ≤ N u` for `x ∈ Ω`. -/
theorem exists_tendstoUniformlyOn_of_forall_contDiffOn_abs_le (hN : Continuous N)
    (h : ∀ (w : Wkp mu Omega p k) (f : E → ℝ), ContDiffOn ℝ ∞ f Omega →
      (value k w : E → ℝ) =ᵐ[mu.restrict Omega] f → ∀ x ∈ Omega, |f x| ≤ N w)
    {v : ℕ → Wkp mu Omega p k} {u : Wkp mu Omega p k} (hv : Tendsto v atTop (𝓝 u))
    {f : ℕ → E → ℝ} (hf : ∀ n, ContDiffOn ℝ ∞ (f n) Omega)
    (hfv : ∀ n, (value k (v n) : E → ℝ) =ᵐ[mu.restrict Omega] f n) :
    ∃ g : E → ℝ, TendstoUniformlyOn f g atTop Omega ∧ ContinuousOn g Omega ∧
      (value k u : E → ℝ) =ᵐ[mu.restrict Omega] g ∧ ∀ x ∈ Omega, |g x| ≤ N u := by
  -- `t • (f n - f m)` represents `t • (v n - v m)`, so the bound controls `t |f n - f m|`.
  have hdist (t : ℝ) (ht : 0 < t) (n m : ℕ) (x : E) (hx : x ∈ Omega) :
      t * dist (f n x) (f m x) ≤ N (t • (v n - v m)) := by
    simpa only [Real.dist_eq, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, abs_mul,
      abs_of_pos ht] using h (t • (v n - v m)) (t • (f n - f m))
        (((hf n).sub (hf m)).const_smul t)
        ((value_smul_ae k t _).trans
          (((value_sub_ae k _ _).trans ((hfv n).sub (hfv m))).const_smul t)) x hx
  -- As `t • (v n - v m) → 0`, taking `t` large against `N 0 + 1` makes `(f n)` uniformly Cauchy.
  have hcauchy : UniformCauchySeqOn f atTop Omega := fun U hU => by
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.1 hU
    set t := (|N 0| + 1) / ε
    have ht : 0 < t := by positivity
    have hsub : Tendsto (fun nm : ℕ × ℕ => t • (v nm.1 - v nm.2)) (atTop ×ˢ atTop) (𝓝 0) := by
      simpa only [sub_self, smul_zero, Function.comp_def] using
        ((hv.comp tendsto_fst).sub (hv.comp tendsto_snd)).const_smul t
    filter_upwards [(tendsto_order.1 ((hN.tendsto 0).comp hsub)).2 (N 0 + 1) (lt_add_one _)]
      with nm hnm x hx
    refine hεU (lt_of_mul_lt_mul_left ?_ ht.le)
    calc t * dist (f nm.1 x) (f nm.2 x) ≤ N (t • (v nm.1 - v nm.2)) := hdist t ht _ _ x hx
      _ < N 0 + 1 := hnm
      _ ≤ |N 0| + 1 := by gcongr; exact le_abs_self _
      _ = t * ε := (div_mul_cancel₀ _ hε.ne').symm
  obtain ⟨g, hg⟩ := hcauchy.exists_tendstoUniformlyOn
  refine ⟨g, hg, hg.continuousOn (Frequently.of_forall fun n => (hf n).continuousOn), ?_,
    fun x hx => le_of_tendsto_of_tendsto' (hg.tendsto_at hx).abs ((hN.tendsto u).comp hv)
      fun n => h (v n) (f n) (hf n) (hfv n) x hx⟩
  -- Along a subsequence the values converge almost everywhere, while `f n → g` on `Ω`.
  obtain ⟨ns, hns_mono, hns⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (tendsto_value hv)).exists_seq_tendsto_ae
  filter_upwards [hns, ae_all_iff.2 fun i => hfv (ns i),
    ae_restrict_mem Omega.isOpen.measurableSet] with x hx hxf hxΩ
  exact tendsto_nhds_unique (hx.congr hxf) ((hg.tendsto_at hxΩ).comp hns_mono.tendsto_atTop)

/-- **Continuous representatives from a bound on smooth functions.** For `1 ≤ p < ∞`, let `N` be
continuous on `W^{k,p}(Ω)`, and suppose every `w ∈ W^{k,p}(Ω)` with a representative `f` smooth on
`Ω` satisfies `|f x| ≤ N w` for `x ∈ Ω`. Then every `u ∈ W^{k,p}(Ω)` agrees almost
everywhere on `Ω` with a function `g` continuous on `Ω` such that `|g x| ≤ N u` for `x ∈ Ω`. -/
theorem exists_continuousOn_ae_eq_of_forall_contDiffOn_abs_le (hp : p ≠ ⊤) (hN : Continuous N)
    (h : ∀ (w : Wkp mu Omega p k) (f : E → ℝ), ContDiffOn ℝ ∞ f Omega →
      (value k w : E → ℝ) =ᵐ[mu.restrict Omega] f → ∀ x ∈ Omega, |f x| ≤ N w)
    (u : Wkp mu Omega p k) :
    ∃ g : E → ℝ, ContinuousOn g Omega ∧ (value k u : E → ℝ) =ᵐ[mu.restrict Omega] g ∧
      ∀ x ∈ Omega, |g x| ≤ N u := by
  obtain ⟨v, f, hf, hfv, hv⟩ := exists_contDiffOn_approximation hp k u
  obtain ⟨g, -, hg⟩ := exists_tendstoUniformlyOn_of_forall_contDiffOn_abs_le hN h hv hf hfv
  exact ⟨g, hg⟩

end TauCeti.Wkp
