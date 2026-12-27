/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Adaptive.ApproximationClass
public import TauCeti.NumericalAnalysis.Galerkin.Poisson

/-!
# Optimal marking and approximation rates for Poisson's equation

Consider a refinement on which the Galerkin solution changes by at most the estimator
on a set of coarse cells, up to a fixed factor (discrete reliability). With efficiency, any trial
function on the refinement that more than halves the squared error forces those cells to
carry a fixed fraction of the total squared estimator.

With efficiency, contraction, overlays and cumulative closure, this yields an error bound
in terms of the approximation class. The estimates on the indicators are hypotheses, so
the result is independent of the particular residual formula and refinement algorithm.

## References

* J. M. Cascón, C. Kreuzer, R. H. Nochetto and K. G. Siebert, *Quasi-optimal convergence rate
  for an adaptive finite element method*, SIAM J. Numer. Anal. 46 (2008), 2524–2550,
  §6 (optimal marking and Theorem 6.9, preprint numbering), for vanishing data oscillation.
-/

public section

open MeasureTheory TopologicalSpace Finset
open scoped ENNReal

namespace TauCeti

open PDE

/-- **Optimal marking.** Let `uh` be a coarse approximation and `uf` the Galerkin solution
in a space containing it. Assume efficiency with constant `B` and discrete reliability on
`S` with constant `D`, both for squared quantities. If a trial function more than halves
the squared error, `S` is nonempty and satisfies the Dörfler criterion for every `θ` with
`θ² B D ≤ 1/2`. Here `η` denotes squared indicators. -/
theorem IsGalerkinSolution.nonempty_and_mul_sum_le_sum_of_norm_gradient_sub_sq_lt
    {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ ι)} {f : Lp ℝ 2 (μ.restrict Ω)}
    {V : Submodule ℝ (W1p0 μ Ω 2)} {u uh uf v : W1p0 μ Ω 2}
    (huf : IsGalerkinSolution (fun _ ↦ 1) 0 0 f V uf)
    (hu : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u) (huh : uh ∈ V) (hv : v ∈ V)
    {η : α → ℝ} {S : Finset α} {B D θ : ℝ} (hD : 0 ≤ D) (hθ : θ ^ 2 * B * D ≤ 1 / 2)
    (heff : ∑ i, η i ≤ B * ‖W1p.gradient ((u : W1p μ Ω 2) - (uh : W1p μ Ω 2))‖ ^ 2)
    (hrel : ‖W1p.gradient ((uf : W1p μ Ω 2) - (uh : W1p μ Ω 2))‖ ^ 2 ≤ D * ∑ i ∈ S, η i)
    (hlt : ‖W1p.gradient ((u : W1p μ Ω 2) - (v : W1p μ Ω 2))‖ ^ 2 <
      ‖W1p.gradient ((u : W1p μ Ω 2) - (uh : W1p μ Ω 2))‖ ^ 2 / 2) :
    S.Nonempty ∧ θ ^ 2 * ∑ i, η i ≤ ∑ i ∈ S, η i := by
  set e := ‖W1p.gradient ((u : W1p μ Ω 2) - (uh : W1p μ Ω 2))‖ ^ 2
  have hjump : e / 2 < D * ∑ i ∈ S, η i := by
    rw [huf.norm_gradient_sub_sq_eq_add hu hv] at hlt
    linarith only [hlt, huf.norm_gradient_sub_sq_eq_add hu huh, hrel,
      sq_nonneg ‖W1p.gradient ((uf : W1p μ Ω 2) - (v : W1p μ Ω 2))‖]
  constructor
  · by_contra! h
    rw [h, sum_empty, mul_zero] at hjump
    exact hjump.not_ge (by positivity)
  · have hpos : 0 < D := hD.lt_of_ne fun h ↦ by
      rw [← h, zero_mul] at hjump
      exact hjump.not_ge (by positivity)
    apply (mul_le_mul_iff_right₀ hpos).mp
    calc D * (θ ^ 2 * ∑ i, η i) ≤ D * (θ ^ 2 * (B * e)) := by gcongr
      _ = θ ^ 2 * B * D * e := by ring
      _ ≤ 1 / 2 * e := by gcongr
      _ ≤ _ := by linarith only [hjump]

namespace SimplicialMesh

/-- **Approximation-class bound from discrete reliability and contraction.** Let `Q` be a
contracting squared quasi-error between the squared gradient error and `K` times that error.
Assume efficiency with constant `B` for the squared indicators `η`. On admissible refinements
`F n` assume discrete reliability with constant `D` on sets of cardinality at most the increase
in cell count. With the overlay and cumulative closure bounds, quasi-minimal marking gives
the rate `s` whenever `θ² B D ≤ 1/2`.

The overlay assumption only asks that the overlay retain the competitor's trial space.
The estimate includes the initial mesh, with weight one. -/
theorem exists_enorm_gradient_sub_le_mul_approxClassNorm_of_discrete_reliability
    {s ρ K B D θ : ℝ} (hs : 0 < s) (hρ : ρ < 1) (hD : 0 ≤ D)
    (hθ : θ ^ 2 * B * D ≤ 1 / 2) (cMark cRef : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
      (T : ℕ → SimplicialMesh d) (𝒯 : Set (SimplicialMesh d))
      (F : ℕ → Set (SimplicialMesh d)) (k : ℕ) (u : W1p0 volume Ω 2)
      (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (uh : ℕ → W1p0 volume Ω 2)
      (Q : ℕ → ℝ) (η : (n : ℕ) → Fin (T n).numCells → ℝ)
      (marked : (n : ℕ) → Finset (Fin (T n).numCells)),
      IsWeakSolutionDirichlet (ι := Fin d) (Omega := Ω) (fun _ ↦ 1) 0 0 f u →
      (∀ n, Q (n + 1) ≤ ρ * Q n) →
      (∀ n, ‖W1p.gradient ((u : W1p volume Ω 2) - (uh n : W1p volume Ω 2))‖ ^ 2 ≤ Q n) →
      (∀ n, Q n ≤ K * ‖W1p.gradient ((u : W1p volume Ω 2) - (uh n : W1p volume Ω 2))‖ ^ 2) →
      (∀ n, ∑ i, η n i ≤ B *
        ‖W1p.gradient ((u : W1p volume Ω 2) - (uh n : W1p volume Ω 2))‖ ^ 2) →
      (∀ n, ∀ M ∈ 𝒯, ∃ M' ∈ F n, M.lagrangeSubmoduleW1p0 k Ω 2 ≤
        M'.lagrangeSubmoduleW1p0 k Ω 2 ∧
        M'.numCells + (T 0).numCells ≤ (T n).numCells + M.numCells) →
      (∀ n, ∀ M ∈ F n, uh n ∈ M.lagrangeSubmoduleW1p0 k Ω 2 ∧
        ∃ (uf : W1p0 volume Ω 2) (S : Finset (Fin (T n).numCells)),
          IsGalerkinSolution (ι := Fin d) (Omega := Ω)
            (fun _ ↦ 1) 0 0 f (M.lagrangeSubmoduleW1p0 k Ω 2) uf ∧
          ‖W1p.gradient ((uf : W1p volume Ω 2) - (uh n : W1p volume Ω 2))‖ ^ 2 ≤
            D * ∑ i ∈ S, η n i ∧ S.card ≤ M.numCells - (T n).numCells) →
      (∀ n (S : Finset (Fin (T n).numCells)), θ ^ 2 * ∑ i, η n i ≤ ∑ i ∈ S, η n i →
        (marked n).card ≤ cMark * S.card) →
      (∀ n, (T (n + 1)).numCells ≤ (T 0).numCells +
        cRef * ∑ i ∈ range (n + 1), (marked i).card) →
      ∀ n, ‖W1p.gradient ((u : W1p volume Ω 2) - (uh n : W1p volume Ω 2))‖ₑ ≤
        C * (T 0).approxClassNorm 𝒯 k s u *
          ((((T n).numCells - (T 0).numCells : ℕ) : ℝ≥0∞) + 1) ^ (-s) := by
  have hr : ENNReal.ofReal √ρ < 1 := by
    rw [ENNReal.ofReal_lt_one]
    simpa using (Real.sqrt_lt_sqrt_iff_of_pos zero_lt_one).mpr hρ
  obtain ⟨C, hC, hcount⟩ := exists_le_mul_approxClassNorm_of_contraction hs hr cMark cRef
  let L := max K 1
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨ENNReal.ofReal √(2 * L) * C, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC, ?_⟩
  intro d Ω T 𝒯 F k u f uh Q η marked hu hcon hlo hhi heff hover hrel hmin hclose n
  let ε (i : ℕ) := ENNReal.ofReal √(Q i / (2 * L))
  have hε (i : ℕ) : ε (i + 1) ≤ ENNReal.ofReal √ρ * ε i := by
    have hQ := (sq_nonneg _).trans (hlo i)
    unfold ε
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul' _ (by positivity),
      ← mul_div_assoc]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (by gcongr; exact hcon i))
  have hrate := hcount T 𝒯 F k u ε η θ marked hε hover
  suffices h : ε n ≤ C * (T 0).approxClassNorm 𝒯 k s u *
      ((((T n).numCells - (T 0).numCells : ℕ) : ℝ≥0∞) + 1) ^ (-s) by
    simp only [mul_assoc] at h ⊢
    refine le_trans ?_ (mul_le_mul_right h _)
    unfold ε
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ← Real.sqrt_mul (by positivity), mul_div_cancel₀ _ (by positivity)]
    exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le (hlo n))
  refine hrate ?_ hmin hclose n
  intro i M hM v hv hlt
  obtain ⟨hmem, uf, S, huf, hdisc, hcard⟩ := hrel i M hM
  unfold ε at hlt
  rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _),
    Real.lt_sqrt (norm_nonneg _)] at hlt
  have hKL : K ≤ L := le_max_left _ _
  have hbound := (hhi i).trans (mul_le_mul_of_nonneg_right hKL (sq_nonneg _))
  have hsmall := hlt.trans_le (div_le_div_of_nonneg_right hbound (by positivity))
  rw [mul_comm 2 L, mul_div_mul_left _ _ hL.ne'] at hsmall
  obtain ⟨hne, hb⟩ := huf.nonempty_and_mul_sum_le_sum_of_norm_gradient_sub_sq_lt
    hu hmem hv hD hθ (heff i) hdisc hsmall
  exact ⟨S, hne, hb, hcard⟩

end SimplicialMesh

end TauCeti
