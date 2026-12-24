/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Scale
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Algebra.Star.Orthogonal
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Quasicommutator
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.InnerProductSpace.BorelCalculus.FiniteResolution
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Pinching
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Quasicommutator
import TauCeti.Analysis.SpecialFunctions.Bernstein

/-!
# Polynomial and finite-spectrum tests for Schatten estimates in Lipschitz functional calculus

For two bounded self-adjoint operators `A`, `B` and a bounded operator `V` between their
Hilbert spaces, a uniform Schatten bound on `q(A) V - V q(B)` for real polynomials whose
derivatives are bounded by `K` on a common spectral interval gives the same bound on
`f(A) V - V f(B)` for every `K`-Lipschitz function on that interval.

The Bernstein approximation theorem
`LipschitzOnWith.exists_polynomial_tendstoUniformlyOn_and_abs_derivative_le` preserves the
derivative bound. Continuous functional calculus then gives convergence in operator norm,
and `lowerSemicontinuous_schattenGauge` passes the estimate to the limit.
The converse follows from the mean value theorem,
so polynomial tests characterize the Lipschitz estimate with exactly the same constant.
The bound may be infinite; no Schatten membership of `V` is required.

The polynomial estimates in turn reduce to finite spectra. On finite resolutions of the identity
`(P x)_{x ∈ s}` and `(Q y)_{y ∈ t}` by orthogonal projections, the quasicommutator expansion of
`q` at `∑ x • P x` and `∑ y • Q y` is the Schur multiplier `T ↦ ∑ Dq(x, y) • P x T Q y` with the
divided difference `Dq` as symbol: the difference quotient off the diagonal and `q'` on it. The
diagonal part is a weighted pinching and costs at most `sup |q'|` times the gauge of `T`. Rounding
`A` and `B` to finite resolutions labelled by points of their spectra
(`IsSelfAdjoint.exists_seq_tendsto_sum_smul_cfc`) and passing to the limit in Schatten gauge
(`TauCeti.schattenGauge_aeval_comp_sub_comp_aeval_le_of_tendsto`) shows: a bound `C` on the
off-diagonal divided-difference Schur multipliers of all finite resolutions, applied to
`A V - V B`, gives `‖f(A) V - V f(B)‖_p ≤ C + K ‖A V - V B‖_p` for every `K`-Lipschitz `f`.

## Main results

* `TauCeti.schattenGauge_cfc_comp_sub_comp_cfc_le_iff_polynomial`: polynomial tests
  characterize the Lipschitz quasicommutator estimate on a spectral interval.
* `TauCeti.schattenGauge_quasicommutatorExpansion_sum_smul_sum_smul_le`: on finite resolutions
  the expansion is bounded by its off-diagonal divided-difference part plus `K ‖T‖_p`.
* `TauCeti.schattenGauge_aeval_comp_sub_comp_aeval_le_of_schur` and
  `TauCeti.schattenGauge_cfc_comp_sub_comp_cfc_le_of_schur`: off-diagonal divided-difference
  Schur bounds on finite spectra give the polynomial and the Lipschitz quasicommutator estimates
  for arbitrary bounded self-adjoint operators.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.4 and 5.7.
* D. Potapov and F. Sukochev, *Operator-Lipschitz functions in Schatten–von Neumann classes*,
  Acta Math. 207 (2011), 375–389.
-/

public noncomputable section

open Filter Polynomial
open scoped ENNReal Function NNReal StarRing Topology

namespace TauCeti

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {A : F →L[ℂ] F} {B : E →L[ℂ] E} {a b : ℝ} {K : ℝ≥0} {C : ℝ≥0∞}

/-- A uniform Schatten bound for real polynomials with derivative bounded by `K` on a common
spectral interval passes to every function that is `K`-Lipschitz on the interval, with the
same bound. The two self-adjoint operators may act on different Hilbert spaces. -/
theorem schattenGauge_cfc_comp_sub_comp_cfc_le_of_polynomial
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hσA : spectrum ℝ A ⊆ Set.Icc a b) (hσB : spectrum ℝ B ⊆ Set.Icc a b)
    (V : E →L[ℂ] F)
    (hpoly : ∀ q : ℝ[X], (∀ x ∈ Set.Icc a b, |q.derivative.eval x| ≤ K) →
      schattenGauge p (aeval A q ∘L V - V ∘L aeval B q) ≤ C)
    {f : ℝ → ℝ} (hf : LipschitzOnWith K f (Set.Icc a b)) :
    schattenGauge p (cfc f A ∘L V - V ∘L cfc f B) ≤ C := by
  obtain ⟨q, hq, hderiv⟩ := hf.exists_polynomial_tendstoUniformlyOn_and_abs_derivative_le
  have hlimA : Tendsto (fun n ↦ aeval A (q n)) atTop (𝓝 (cfc f A)) := by
    simpa only [cfc_polynomial _ A hA] using
      tendsto_cfc_fun (hq.mono hσA) (.of_forall fun n ↦ (q n).continuous.continuousOn)
  have hlimB : Tendsto (fun n ↦ aeval B (q n)) atTop (𝓝 (cfc f B)) := by
    simpa only [cfc_polynomial _ B hB] using
      tendsto_cfc_fun (hq.mono hσB) (.of_forall fun n ↦ (q n).continuous.continuousOn)
  have hcompA : Continuous (fun T : F →L[ℂ] F ↦ T ∘L V) :=
    continuous_id.clm_comp continuous_const
  have hcompB : Continuous (fun T : E →L[ℂ] E ↦ V ∘L T) :=
    continuous_const.clm_comp continuous_id
  exact ((lowerSemicontinuous_schattenGauge p).isClosed_preimage C).mem_of_tendsto
    ((hcompA.tendsto _ |>.comp hlimA).sub (hcompB.tendsto _ |>.comp hlimB))
    (.of_forall fun n ↦ hpoly (q n) (hderiv n))

/-- On a common spectral interval, a Schatten bound for all `K`-Lipschitz functions is
equivalent to the same bound for all real polynomials with derivative bounded by `K` there.
In particular, testing polynomials loses no constant in a Lipschitz quasicommutator estimate. -/
theorem schattenGauge_cfc_comp_sub_comp_cfc_le_iff_polynomial
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hσA : spectrum ℝ A ⊆ Set.Icc a b) (hσB : spectrum ℝ B ⊆ Set.Icc a b)
    (V : E →L[ℂ] F) :
    (∀ f : ℝ → ℝ, LipschitzOnWith K f (Set.Icc a b) →
      schattenGauge p (cfc f A ∘L V - V ∘L cfc f B) ≤ C) ↔
    ∀ q : ℝ[X], (∀ x ∈ Set.Icc a b, |q.derivative.eval x| ≤ K) →
      schattenGauge p (aeval A q ∘L V - V ∘L aeval B q) ≤ C := by
  constructor
  · intro h q hq
    have hLip : LipschitzOnWith K q.eval (Set.Icc a b) :=
      (convex_Icc a b).lipschitzOnWith_of_nnNorm_deriv_le
        (fun x _ ↦ q.differentiable.differentiableAt) (fun x hx ↦ by
          rw [← NNReal.coe_le_coe]
          simpa using hq x hx)
    simpa only [cfc_polynomial q A hA, cfc_polynomial q B hB] using h q.eval hLip
  · intro h f hf
    exact schattenGauge_cfc_comp_sub_comp_cfc_le_of_polynomial p hA hB hσA hσB V h hf

/-- **The polynomial quasicommutator expansion on finite spectra.** Let `(P x)_{x ∈ s}` on `F`
and `(Q y)_{y ∈ t}` on `E` be finite resolutions of the identity by orthogonal projections, and let
`q` be a real polynomial with `|q'| ≤ K` on `s ∩ t`. At `∑ x • P x` and `∑ y • Q y` the
quasicommutator expansion of `q` sends `T` to an operator of Schatten `p` gauge at most that of the
off-diagonal divided-difference Schur multiplier
`∑_{x ≠ y} (q(x) - q(y)) / (x - y) • P x T Q y`, plus `K ‖T‖_p`. -/
theorem schattenGauge_quasicommutatorExpansion_sum_smul_sum_smul_le {s t : Finset ℝ}
    {P : ℝ → F →L[ℂ] F} {Q : ℝ → E →L[ℂ] E} (hP : ∀ x ∈ s, IsStarProjection (P x))
    (hPo : (s : Set ℝ).Pairwise ((· ⋆⟂ ·) on P)) (hP1 : ∑ x ∈ s, P x = 1)
    (hQ : ∀ y ∈ t, IsStarProjection (Q y)) (hQo : (t : Set ℝ).Pairwise ((· ⋆⟂ ·) on Q))
    (hQ1 : ∑ y ∈ t, Q y = 1) (q : ℝ[X]) (hq : ∀ x ∈ s, x ∈ t → |q.derivative.eval x| ≤ K)
    (T : E →L[ℂ] F) :
    schattenGauge p ((q.map (algebraMap ℝ ℂ)).quasicommutatorExpansion
        (∑ x ∈ s, (x : ℂ) • P x) (∑ y ∈ t, (y : ℂ) • Q y) T) ≤
      schattenGauge p (∑ x ∈ s, ∑ y ∈ t, if x ≠ y then
        (((q.eval x - q.eval y) / (x - y) : ℝ) : ℂ) • P x ∘L T ∘L Q y else 0) +
      K * schattenGauge p T := by
  -- On the finite index types `s` and `t` the projections are complete orthogonal idempotents.
  have hPc : CompleteOrthogonalIdempotents fun x : s ↦ P x :=
    CompleteOrthogonalIdempotents.iff_ortho_complete.2 ⟨fun x y hxy ↦
      (hPo x.property y.property (Subtype.coe_injective.ne hxy)).mul_eq_zero'
        (hP y y.property).isSelfAdjoint,
      by rw [Finset.sum_coe_sort s P, hP1]⟩
  have hQc : CompleteOrthogonalIdempotents fun y : t ↦ Q y :=
    CompleteOrthogonalIdempotents.iff_ortho_complete.2 ⟨fun x y hxy ↦
      (hQo x.property y.property (Subtype.coe_injective.ne hxy)).mul_eq_zero'
        (hQ y y.property).isSelfAdjoint,
      by rw [Finset.sum_coe_sort t Q, hQ1]⟩
  -- The expansion is the Schur multiplier with the `dslope` symbol.
  have hexp := (q.map (algebraMap ℝ ℂ)).quasicommutatorExpansion_sum_smul_sum_smul_eq_dslope
    hPc hQc (fun x ↦ (x : ℂ)) (fun y ↦ (y : ℂ)) T
  beta_reduce at hexp
  have hsum : ∑ i : s, ∑ j : t, dslope (fun z ↦ (q.map (algebraMap ℝ ℂ)).eval z)
      (i : ℂ) (j : ℂ) • P i ∘L T ∘L Q j = ∑ x ∈ s, ∑ y ∈ t,
      dslope (fun z ↦ (q.map (algebraMap ℝ ℂ)).eval z) (x : ℂ) (y : ℂ) • P x ∘L T ∘L Q y := by
    rw [← Finset.sum_coe_sort s]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_coe_sort t fun y ↦
      dslope (fun z ↦ (q.map (algebraMap ℝ ℂ)).eval z) ((x : ℝ) : ℂ) (y : ℂ) • P x ∘L T ∘L Q y
  rw [Finset.sum_coe_sort s (fun x ↦ (x : ℂ) • P x), Finset.sum_coe_sort t (fun y ↦ (y : ℂ) • Q y),
    hsum] at hexp
  -- Split the symbol into its off-diagonal part and the weights `q'(x)` on the diagonal.
  set c : ℝ → ℂ := fun x ↦ if x ∈ t then ((q.derivative.eval x : ℝ) : ℂ) else 0
  have hsplit : ∑ x ∈ s, ∑ y ∈ t,
      dslope (fun z ↦ (q.map (algebraMap ℝ ℂ)).eval z) (x : ℂ) (y : ℂ) • P x ∘L T ∘L Q y =
      (∑ x ∈ s, ∑ y ∈ t, if x ≠ y then
        (((q.eval x - q.eval y) / (x - y) : ℝ) : ℂ) • P x ∘L T ∘L Q y else 0) +
      ∑ x ∈ s, ∑ y ∈ t, if x = y then c x • P x ∘L T ∘L Q y else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hD := dslope_eval_map_algebraMap (𝕜' := ℂ) q x y
    rw [Complex.coe_algebraMap] at hD
    rw [hD]
    by_cases h : x = y
    · subst h
      simp [c, hy, dslope_same, Polynomial.deriv]
    · rw [dslope_of_ne _ (Ne.symm h), slope_def_field, ← neg_div_neg_eq, neg_sub, neg_sub]
      simp [h]
  have hc : ∀ x ∈ s, ‖c x‖ ≤ K := fun x hx ↦ by
    by_cases hxt : x ∈ t
    · simpa [c, hxt] using hq x hx hxt
    · simp [c, hxt]
  rw [hexp, hsplit]
  exact (schattenGauge_add_le p _ _).trans (add_le_add_right
    (schattenGauge_sum_sum_ite_eq_smul_comp_comp_le p hP hPo hQ hQo (fun x ↦ x) (fun y ↦ y) hc T)
    _)

/-- **Reduction of a polynomial quasicommutator estimate to finite spectra.** Let `A` and `B` be
self-adjoint with spectra in `S` and `T`, and let `q` be a real polynomial with `|q'| ≤ K` on
`S ∩ T`. Suppose that for all finite resolutions of the identity `(P x)_{x ∈ s}` on `F` and
`(Q y)_{y ∈ t}` on `E` by orthogonal projections, labelled by points of `S` and `T`, the
off-diagonal divided-difference Schur multiplier
`∑_{x ≠ y} (q(x) - q(y)) / (x - y) • P x (A V - V B) Q y` has Schatten `p` gauge at most `C`.
Then `‖q(A) V - V q(B)‖_p ≤ C + K ‖A V - V B‖_p`. -/
theorem schattenGauge_aeval_comp_sub_comp_aeval_le_of_schur (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) {S T : Set ℝ} (hσA : spectrum ℝ A ⊆ S) (hσB : spectrum ℝ B ⊆ T)
    (V : E →L[ℂ] F) (q : ℝ[X]) (hq : ∀ x ∈ S ∩ T, |q.derivative.eval x| ≤ K)
    (hoff : ∀ (s : Finset ℝ) (P : ℝ → F →L[ℂ] F) (t : Finset ℝ) (Q : ℝ → E →L[ℂ] E),
      ↑s ⊆ S → (∀ x ∈ s, IsStarProjection (P x)) → (s : Set ℝ).Pairwise ((· ⋆⟂ ·) on P) →
      ∑ x ∈ s, P x = 1 →
      ↑t ⊆ T → (∀ y ∈ t, IsStarProjection (Q y)) → (t : Set ℝ).Pairwise ((· ⋆⟂ ·) on Q) →
      ∑ y ∈ t, Q y = 1 →
      schattenGauge p (∑ x ∈ s, ∑ y ∈ t, if x ≠ y then
        (((q.eval x - q.eval y) / (x - y) : ℝ) : ℂ) • P x ∘L (A ∘L V - V ∘L B) ∘L Q y
        else 0) ≤ C) :
    schattenGauge p (aeval A q ∘L V - V ∘L aeval B q) ≤
      C + K * schattenGauge p (A ∘L V - V ∘L B) := by
  -- Round `A` and `B` to finite resolutions `∑ x • P x` labelled by points of their spectra.
  obtain ⟨σA, PA, hσAmem, hPA, hPAo, hPA1, -, hlimA⟩ := hA.exists_seq_tendsto_sum_smul_cfc
  obtain ⟨σB, PB, hσBmem, hPB, hPBo, hPB1, -, hlimB⟩ := hB.exists_seq_tendsto_sum_smul_cfc
  have hAn : Tendsto (fun n ↦ ∑ x ∈ σA n, (x : ℂ) • PA n x) atTop (𝓝 A) := by
    simpa only [Complex.coe_smul, cfc_id' ℝ A hA] using hlimA (fun x ↦ x) continuousOn_id
  have hBn : Tendsto (fun n ↦ ∑ y ∈ σB n, (y : ℂ) • PB n y) atTop (𝓝 B) := by
    simpa only [Complex.coe_smul, cfc_id' ℝ B hB] using hlimB (fun x ↦ x) continuousOn_id
  rw [← aeval_map_algebraMap ℂ A q, ← aeval_map_algebraMap ℂ B q]
  refine schattenGauge_aeval_comp_sub_comp_aeval_le_of_tendsto p hAn hBn _ V
    (.of_forall fun n ↦ ?_)
  have hPo : (σA n : Set ℝ).Pairwise ((· ⋆⟂ ·) on PA n) := fun x _ y _ hxy ↦
    ((hPA n x).isSelfAdjoint.isStarOrtho_iff_mul_eq_zero (hPA n y).isSelfAdjoint).2 (hPAo n hxy)
  have hQo : (σB n : Set ℝ).Pairwise ((· ⋆⟂ ·) on PB n) := fun x _ y _ hxy ↦
    ((hPB n x).isSelfAdjoint.isStarOrtho_iff_mul_eq_zero (hPB n y).isSelfAdjoint).2 (hPBo n hxy)
  refine (schattenGauge_quasicommutatorExpansion_sum_smul_sum_smul_le p (fun x _ ↦ hPA n x) hPo
    (hPA1 n) (fun y _ ↦ hPB n y) hQo (hPB1 n) q
    (fun x hx hx' ↦ hq x ⟨hσA (hσAmem n x hx), hσB (hσBmem n x hx')⟩) _).trans
    (add_le_add_left ?_ _)
  exact hoff _ _ _ _ (fun x hx ↦ hσA (hσAmem n x hx)) (fun x _ ↦ hPA n x) hPo (hPA1 n)
    (fun y hy ↦ hσB (hσBmem n y hy)) (fun y _ ↦ hPB n y) hQo (hPB1 n)

/-- **Reduction of the Lipschitz quasicommutator estimate to finite spectra.** Let `A` and `B`
be self-adjoint with spectra in `[a, b]`. Suppose that for every `K`-Lipschitz `g : ℝ → ℝ` and
all finite resolutions of the identity `(P x)_{x ∈ s}` on `F` and `(Q y)_{y ∈ t}` on `E` by
orthogonal projections, labelled by points of `[a, b]`, the off-diagonal divided-difference Schur
multiplier `∑_{x ≠ y} (g(x) - g(y)) / (x - y) • P x (A V - V B) Q y` has Schatten `p` gauge at most
`C`. Then every function `f` that is `K`-Lipschitz on `[a, b]` satisfies
`‖f(A) V - V f(B)‖_p ≤ C + K ‖A V - V B‖_p`. -/
theorem schattenGauge_cfc_comp_sub_comp_cfc_le_of_schur (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (hσA : spectrum ℝ A ⊆ Set.Icc a b) (hσB : spectrum ℝ B ⊆ Set.Icc a b)
    (V : E →L[ℂ] F)
    (hoff : ∀ g : ℝ → ℝ, LipschitzWith K g →
      ∀ (s : Finset ℝ) (P : ℝ → F →L[ℂ] F) (t : Finset ℝ) (Q : ℝ → E →L[ℂ] E),
      ↑s ⊆ Set.Icc a b → (∀ x ∈ s, IsStarProjection (P x)) →
      (s : Set ℝ).Pairwise ((· ⋆⟂ ·) on P) → ∑ x ∈ s, P x = 1 →
      ↑t ⊆ Set.Icc a b → (∀ y ∈ t, IsStarProjection (Q y)) →
      (t : Set ℝ).Pairwise ((· ⋆⟂ ·) on Q) → ∑ y ∈ t, Q y = 1 →
      schattenGauge p (∑ x ∈ s, ∑ y ∈ t, if x ≠ y then
        (((g x - g y) / (x - y) : ℝ) : ℂ) • P x ∘L (A ∘L V - V ∘L B) ∘L Q y else 0) ≤ C)
    {f : ℝ → ℝ} (hf : LipschitzOnWith K f (Set.Icc a b)) :
    schattenGauge p (cfc f A ∘L V - V ∘L cfc f B) ≤
      C + K * schattenGauge p (A ∘L V - V ∘L B) := by
  refine schattenGauge_cfc_comp_sub_comp_cfc_le_of_polynomial p hA hB hσA hσB V
    (fun q hq ↦ ?_) hf
  -- Extend `q` from `[a, b]` to a `K`-Lipschitz function on the line.
  have hLip : LipschitzOnWith K q.eval (Set.Icc a b) :=
    (convex_Icc a b).lipschitzOnWith_of_nnNorm_deriv_le
      (fun x _ ↦ q.differentiable.differentiableAt) (fun x hx ↦ by
        rw [← NNReal.coe_le_coe]
        simpa using hq x hx)
  obtain ⟨g, hg, hgq⟩ := hLip.extend_real
  refine schattenGauge_aeval_comp_sub_comp_aeval_le_of_schur p hA hB hσA hσB V q
    (fun x hx ↦ hq x hx.1) fun s P t Q hs hP hPo hP1 ht hQ hQo hQ1 ↦ ?_
  refine le_of_eq_of_le ?_ (hoff g hg s P t Q hs hP hPo hP1 ht hQ hQo hQ1)
  refine congrArg _ (Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ ?_)
  have hgx : q.eval x = g x := hgq (hs hx)
  have hgy : q.eval y = g y := hgq (ht hy)
  rw [hgx, hgy]

end TauCeti
