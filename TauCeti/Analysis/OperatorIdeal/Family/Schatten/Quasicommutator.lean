/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Invariance
public import TauCeti.Analysis.Normed.Operator.Quasicommutator
public import Mathlib.Algebra.Star.Orthogonal
import TauCeti.Algebra.Ring.Idempotent.Basic
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Pinching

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

At finite resolutions `∑ᵢ aᵢ Pᵢ` and `∑ⱼ bⱼ Qⱼ` by orthogonal projections, the expansion is the
Schur multiplier `T ↦ ∑ᵢⱼ Dq(aᵢ, bⱼ) Pᵢ T Qⱼ` whose symbol is the divided difference of `q`: the
difference quotient where the labels differ and `q'` where they agree. The latter part is a
weighted pinching, so it costs at most `sup ‖q'‖` times the gauge of `T`
(`TauCeti.schattenGauge_quasicommutatorExpansion_sum_smul_sum_smul_le`).

## Main results

* `TauCeti.tendsto_schattenGauge_quasicommutatorExpansion_sub`: termwise convergence of the
  quasicommutator expansion in Schatten gauge.
* `TauCeti.schattenGauge_aeval_comp_sub_comp_aeval_le_of_tendsto`: a bound on the expansions of
  `A V - V B` at approximants `Aₘ → A`, `Bₘ → B` bounds `‖q(A) V - V q(B)‖_p`.
* `TauCeti.schattenGauge_quasicommutatorExpansion_sum_smul_sum_smul_le`: on finite resolutions
  the expansion is bounded by its off-diagonal divided-difference part plus `K ‖T‖_p`.

## References

* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, *Analysis in Banach Spaces, Volume I*,
  Springer, 2016, §5.4.
* D. Potapov, F. Sukochev, *Operator-Lipschitz functions in Schatten–von Neumann classes*,
  Acta Math. **207** (2011), 375–389.
-/

public section

open Filter Finset Polynomial
open scoped ENNReal Function NNReal StarRing Topology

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
    refine (schattenGauge_sum_le p _ _).trans (sum_le_sum fun n _ ↦ ?_)
    rw [schattenGauge_smul]
    gcongr
    exact (schattenGauge_sum_le p _ _).trans (sum_le_sum fun k _ ↦ hterm _ _ _)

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

/-- Star projections on a Hilbert space that sum to the identity are pairwise star-orthogonal. -/
private theorem pairwise_isStarOrtho_of_sum_eq_one {ι : Type*} {s : Finset ι}
    {P : ι → F →L[𝕜] F} (hP : ∀ i ∈ s, IsStarProjection (P i)) (hP1 : ∑ i ∈ s, P i = 1) :
    (s : Set ι).Pairwise ((· ⋆⟂ ·) on P) := by
  classical
  intro i hi j hj hij
  -- Compressing `∑ k, P k = 1` by `P j` gives `∑ k ≠ j, star (P k P j) (P k P j) = 0`.
  have hterm (k : ι) (hk : k ∈ s) : P j * P k * P j = star (P k * P j) * (P k * P j) := by
    rw [star_mul, (hP j hj).isSelfAdjoint.star_eq, (hP k hk).isSelfAdjoint.star_eq, mul_assoc,
      mul_assoc, ← mul_assoc (P k), (hP k hk).isIdempotentElem.eq]
  have hsum : ∑ k ∈ s.erase j, star (P k * P j) * (P k * P j) = 0 := by
    have h := congrArg (fun T ↦ P j * T * P j) hP1
    simp only [mul_sum, sum_mul, mul_one, (hP j hj).isIdempotentElem.eq] at h
    rwa [← add_sum_erase s _ hj, (hP j hj).isIdempotentElem.eq, (hP j hj).isIdempotentElem.eq,
      add_eq_left, sum_congr rfl fun k hk ↦ hterm k (mem_of_mem_erase hk)] at h
  have hzero := (sum_eq_zero_iff_of_nonneg fun k _ ↦
    (ContinuousLinearMap.isPositive_adjoint_comp_self (P k * P j)).nonneg).1 hsum i
      (mem_erase.2 ⟨hij, hi⟩)
  exact ((hP i hi).isSelfAdjoint.isStarOrtho_iff_mul_eq_zero (hP j hj).isSelfAdjoint).2
    (star_mul_self_eq_zero.1 hzero)

/-- **The polynomial quasicommutator expansion on finite spectra.** Let `(P i)_{i ∈ s}` on `F` and
`(Q j)_{j ∈ t}` on `E` be finite resolutions of the identity by orthogonal projections, with
labels `a i` and `b j`, and let `‖q'(a i)‖ ≤ K` whenever `a i = b j`. At `∑ a i • P i` and
`∑ b j • Q j` the quasicommutator expansion of `q` sends `T` to an operator of Schatten `p` gauge
at most that of the off-diagonal divided-difference Schur multiplier
`∑_{a i ≠ b j} (q(a i) - q(b j)) / (a i - b j) • P i T Q j`, plus `K ‖T‖_p`. -/
theorem schattenGauge_quasicommutatorExpansion_sum_smul_sum_smul_le {ι κ : Type*}
    {s : Finset ι} {t : Finset κ} {P : ι → F →L[𝕜] F} {Q : κ → E →L[𝕜] E}
    (hP : ∀ i ∈ s, IsStarProjection (P i)) (hP1 : ∑ i ∈ s, P i = 1)
    (hQ : ∀ j ∈ t, IsStarProjection (Q j)) (hQ1 : ∑ j ∈ t, Q j = 1) (a : ι → 𝕜) (b : κ → 𝕜)
    (q : 𝕜[X]) {K : ℝ≥0}
    (hq : ∀ i ∈ s, ∀ j ∈ t, a i = b j → ‖q.derivative.eval (a i)‖ ≤ K) (T : E →L[𝕜] F) :
    schattenGauge p (q.quasicommutatorExpansion (∑ i ∈ s, a i • P i) (∑ j ∈ t, b j • Q j) T) ≤
      schattenGauge p (∑ i ∈ s, ∑ j ∈ t, if a i ≠ b j then
        ((q.eval (a i) - q.eval (b j)) / (a i - b j)) • P i ∘L T ∘L Q j else 0) +
      K * schattenGauge p T := by
  classical
  have hPo := pairwise_isStarOrtho_of_sum_eq_one hP hP1
  have hQo := pairwise_isStarOrtho_of_sum_eq_one hQ hQ1
  -- On the finite index types `s` and `t` the projections are complete orthogonal idempotents.
  have hPc := completeOrthogonalIdempotents_of_pairwise_mul_eq_zero_of_sum_eq_one
    (fun i _ j hj hij ↦ (hPo ‹_› hj hij).mul_eq_zero' (hP j hj).isSelfAdjoint) hP1
  have hQc := completeOrthogonalIdempotents_of_pairwise_mul_eq_zero_of_sum_eq_one
    (fun i _ j hj hij ↦ (hQo ‹_› hj hij).mul_eq_zero' (hQ j hj).isSelfAdjoint) hQ1
  -- The expansion is the Schur multiplier with the `dslope` symbol.
  have hexp := q.quasicommutatorExpansion_sum_smul_sum_smul_eq_dslope hPc hQc
    (fun i : s ↦ a i) (fun j : t ↦ b j) T
  beta_reduce at hexp
  have hsum : ∑ i : s, ∑ j : t, dslope (fun x ↦ q.eval x) (a i) (b j) • P i ∘L T ∘L Q j =
      ∑ i ∈ s, ∑ j ∈ t, dslope (fun x ↦ q.eval x) (a i) (b j) • P i ∘L T ∘L Q j := by
    rw [← sum_coe_sort s]
    exact sum_congr rfl fun i _ ↦ sum_coe_sort t fun j ↦
      dslope (fun x ↦ q.eval x) (a i) (b j) • P i ∘L T ∘L Q j
  rw [sum_coe_sort s (fun i ↦ a i • P i), sum_coe_sort t (fun j ↦ b j • Q j), hsum] at hexp
  -- Split the symbol into its off-diagonal part and the weights `q'(a i)` on the diagonal.
  set c : ι → 𝕜 := fun i ↦ if ∃ j ∈ t, a i = b j then q.derivative.eval (a i) else 0
  have hsplit : ∑ i ∈ s, ∑ j ∈ t, dslope (fun x ↦ q.eval x) (a i) (b j) • P i ∘L T ∘L Q j =
      (∑ i ∈ s, ∑ j ∈ t, if a i ≠ b j then
        ((q.eval (a i) - q.eval (b j)) / (a i - b j)) • P i ∘L T ∘L Q j else 0) +
      ∑ i ∈ s, ∑ j ∈ t, if a i = b j then c i • P i ∘L T ∘L Q j else 0 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j hj ↦ ?_
    by_cases h : a i = b j
    · have hci : c i = q.derivative.eval (a i) := ite_eq_left ⟨j, hj, h⟩
      rw [← h, dslope_same, Polynomial.deriv, hci]
      simp
    · rw [dslope_of_ne _ (Ne.symm h), slope_comm, slope_def_field]
      simp [h]
  have hc : ∀ i ∈ s, ‖c i‖ ≤ K := fun i hi ↦ by
    by_cases h : ∃ j ∈ t, a i = b j
    · obtain ⟨j, hj, hij⟩ := h
      rw [show c i = q.derivative.eval (a i) from ite_eq_left ⟨j, hj, hij⟩]
      exact hq i hi j hj hij
    · rw [show c i = 0 from ite_eq_right h, norm_zero]
      exact K.coe_nonneg
  rw [hexp, hsplit]
  exact (schattenGauge_add_le p _ _).trans (add_le_add_right
    (schattenGauge_sum_sum_ite_eq_smul_comp_comp_le p hP hPo hQ hQo a b hc T) _)

end TauCeti
