/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Invariance
public import TauCeti.Analysis.Normed.Operator.Quasicommutator

/-!
# Schatten estimates for polynomial quasicommutators

Let `q = ∑ₙ cₙ Xⁿ` be a polynomial and let `T` be an operator of finite Schatten `p` gauge between
Hilbert spaces. Its quasicommutator expansion `∑ₙ cₙ ∑_{k < n} Aᵏ T Bⁿ⁻¹⁻ᵏ`
(`Polynomial.quasicommutatorExpansion`) depends continuously on `(A, B)` in operator norm, with
values in the Schatten `p` gauge: by the ideal inequality each term `A'ᵏ T B'ʲ - Aᵏ T Bʲ` has gauge
at most `‖A'ᵏ - Aᵏ‖ ‖T‖_p ‖B'ʲ‖ + ‖Aᵏ‖ ‖T‖_p ‖B'ʲ - Bʲ‖`
(`TauCeti.tendsto_schattenGauge_quasicommutatorExpansion_sub`).

This is the limiting step in the polynomial case of the operator-Lipschitz estimate. There one
rounds the spectral resolutions of `A` and `B` to a finite grid and bounds the expansion at the
rounded operators `Aₘ, Bₘ` by a Schur estimate on finite spectra. By lower semicontinuity of the
Schatten gauge in operator norm the bound passes to `A` and `B`, where the expansion of `A V - V B`
is the quasicommutator `q(A) V - V q(B)`
(`TauCeti.schattenGauge_aeval_comp_sub_comp_aeval_le_of_tendsto`). This needs no finiteness
assumption on the gauge of `A V - V B`.

## Main results

* `TauCeti.tendsto_schattenGauge_quasicommutatorExpansion_sub`: termwise convergence of the
  quasicommutator expansion in Schatten gauge.
* `TauCeti.schattenGauge_aeval_comp_sub_comp_aeval_le_of_tendsto`: a bound on the expansions of
  `A V - V B` at approximants `Aₘ → A`, `Bₘ → B` bounds `‖q(A) V - V q(B)‖_p`.

## References

* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, *Analysis in Banach Spaces, Volume I*,
  Springer, 2016, §5.4.
* D. Potapov, F. Sukochev, *Operator-Lipschitz functions in Schatten–von Neumann classes*,
  Acta Math. **207** (2011), 375–389.
-/

public section

open Filter Finset Polynomial
open scoped ENNReal Topology

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- **Termwise convergence of the quasicommutator expansion.** If `A' → A` and `B' → B` in operator
norm and `T` has finite Schatten `p` gauge, the quasicommutator expansions of `q` at `(A', B')`
converge to the one at `(A, B)` in Schatten gauge. -/
theorem tendsto_schattenGauge_quasicommutatorExpansion_sub {α : Type*} {l : Filter α}
    {A' : α → F →L[𝕜] F} {B' : α → E →L[𝕜] E} {A : F →L[𝕜] F} {B : E →L[𝕜] E}
    (hA : Tendsto A' l (𝓝 A)) (hB : Tendsto B' l (𝓝 B)) (q : 𝕜[X]) {T : E →L[𝕜] F}
    (hT : schattenGauge p T ≠ ∞) :
    Tendsto (fun x ↦ schattenGauge p
      (q.quasicommutatorExpansion (A' x) (B' x) T - q.quasicommutatorExpansion A B T)) l (𝓝 0) := by
  set G := (schattenGauge p T).toReal
  have hsum (s : Finset ℕ) (f : ℕ → E →L[𝕜] F) :
      schattenGauge p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, schattenGauge p (f i) :=
    le_sum_of_subadditive (schattenGauge p) (by simp)
      (schattenGauge_add_le p) s f
  -- The ideal inequality, with the gauge of `T` as a real number.
  have hideal (U : F →L[𝕜] F) (W : E →L[𝕜] E) :
      schattenGauge p (U ∘L T ∘L W) ≤ ENNReal.ofReal (‖U‖ * G * ‖W‖) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm,
      ofReal_norm, ENNReal.ofReal_toReal hT]
    exact schattenGauge_comp_comp_le p U T W
  -- The bound on one term `A'ᵏ T B'ᵐ - Aᵏ T Bᵐ` and its limit.
  set f : ℕ → ℕ → α → ℝ := fun k m x ↦
    ‖A' x ^ k - A ^ k‖ * G * ‖B' x ^ m‖ + ‖A ^ k‖ * G * ‖B' x ^ m - B ^ m‖ with hf
  have hterm (k m : ℕ) (x : α) :
      schattenGauge p ((A' x ^ k) ∘L T ∘L (B' x ^ m) - (A ^ k) ∘L T ∘L (B ^ m)) ≤
        ENNReal.ofReal (f k m x) := by
    have hsplit : (A' x ^ k) ∘L T ∘L (B' x ^ m) - (A ^ k) ∘L T ∘L (B ^ m) =
        (A' x ^ k - A ^ k) ∘L T ∘L (B' x ^ m) + (A ^ k) ∘L T ∘L (B' x ^ m - B ^ m) := by
      simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
      abel
    rw [hsplit, hf, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (schattenGauge_add_le p _ _).trans (add_le_add (hideal _ _) (hideal _ _))
  have hlim (k m : ℕ) : Tendsto (f k m) l (𝓝 0) := by
    have := ((((hA.pow k).sub_const (A ^ k)).norm.mul_const G).mul (hB.pow m).norm).add
      (((hB.pow m).sub_const (B ^ m)).norm.const_mul (‖A ^ k‖ * G))
    simpa [hf] using this
  -- Sum the termwise bounds.
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun x ↦ ∑ n ∈ q.support, ‖q.coeff n‖ₑ *
      ∑ k ∈ range n, ENNReal.ofReal (f k (n - 1 - k) x)) ?_ (fun _ ↦ bot_le) fun x ↦ ?_
  · have := tendsto_finsetSum q.support fun n _ ↦ ENNReal.Tendsto.const_mul
      (tendsto_finsetSum (range n) fun k _ ↦ ENNReal.tendsto_ofReal (hlim k (n - 1 - k)))
      (Or.inr (eNorm_ne_top (x := q.coeff n)))
    simpa using this
  · simp only [quasicommutatorExpansion_apply, Polynomial.sum_def, ← sum_sub_distrib, ← smul_sub]
    refine (hsum _ _).trans (sum_le_sum fun n _ ↦ ?_)
    rw [schattenGauge_smul]
    gcongr
    exact (hsum _ _).trans (sum_le_sum fun k _ ↦ hterm _ _ _)

/-- **Passage to the limit in a quasicommutator bound.** Suppose `A' → A` and `B' → B` in operator
norm and eventually the quasicommutator expansion of `q` at `(A', B')` sends `A V - V B` to an
operator of Schatten `p` gauge at most `C`. Then `‖q(A) V - V q(B)‖_p ≤ C`. -/
theorem schattenGauge_aeval_comp_sub_comp_aeval_le_of_tendsto {α : Type*} {l : Filter α}
    [l.NeBot] {A' : α → F →L[𝕜] F} {B' : α → E →L[𝕜] E} {A : F →L[𝕜] F} {B : E →L[𝕜] E}
    (hA : Tendsto A' l (𝓝 A)) (hB : Tendsto B' l (𝓝 B)) (q : 𝕜[X]) (V : E →L[𝕜] F) {C : ℝ≥0∞}
    (hC : ∀ᶠ x in l,
      schattenGauge p (q.quasicommutatorExpansion (A' x) (B' x) (A ∘L V - V ∘L B)) ≤ C) :
    schattenGauge p (aeval A q ∘L V - V ∘L aeval B q) ≤ C := by
  rw [← quasicommutatorExpansion_comp_sub_comp]
  exact ((lowerSemicontinuous_schattenGauge p).isClosed_preimage C).mem_of_tendsto
    (((continuous_quasicommutatorExpansion q _).tendsto (A, B)).comp (hA.prodMk_nhds hB)) hC

end TauCeti
