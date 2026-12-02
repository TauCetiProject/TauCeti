/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.InnerProductSpace.LinearPMap.ContinuousFamily
import TauCeti.Analysis.Normed.Operator.Banach

/-!
# Green operators and powers of continuous families of elliptic operators on a bundle

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density, and `E` a smooth complex vector bundle over `M` with finite-dimensional model fibre whose
fibres carry Hermitian inner products with continuous norms. Read the Sobolev spaces `H^s(M; E)`
through fixed chart and frame data whose chart cutoffs add up to `1`. Let `y ↦ P y : Γ(E) → Γ(E)`
be a family of operators of order `m ≥ 0` indexed by a topological space, for instance a compact
set of coefficients, whose realizations `A y` in `L²(E, μ)` with domain `H^m(M; E)`
(`TauCeti.sectionChartSobolevRealization`) are self-adjoint with compact resolvent and injective.

This file shows that the inverses of the `A y`, and their powers, depend continuously on `y` in the
operator topologies as soon as the operators themselves do.

* **Green operators.** If the extensions `H^m(M; E) → H⁰(M; E)` of the `P y`
  (`TauCeti.sectionChartSobolevExtension`) are continuous in `y` in the operator norm, so are the
  Green operators `G y = (A y)⁻¹` on `L²(E, μ)`
  (`TauCeti.continuous_greenOperator_sectionChartSobolevRealization`). If the `A y` are moreover
  strictly positive, then for every real `s ≥ 0` the spectral powers `(A y)^{-s} = (G y)^s`
  (`LinearPMap.negPow`) are continuous in `y` on `L²(E, μ)`
  (`TauCeti.continuous_negPow_sectionChartSobolevRealization`).
* **The Sobolev scale.** Suppose the `P y` are classical pseudodifferential operators whose
  extensions `H^r(M; E) → H^{r - m}(M; E)` are continuous in `y` for every real `r`, as for the
  continuous lifts of families of principal symbols
  (`TauCeti.exists_sectionClassicalPrincipalSymbol_eq_and_continuous_sectionChartSobolevExtension`).
  Then so are the extensions `H^r(M; E) → H^{r - k m}(M; E)` of the powers `(P y)^k`
  (`TauCeti.continuous_sectionChartSobolevExtension_pow`). If the `P y` are moreover elliptic and
  invertible at one order, `H^s(M; E) → H^{s - m}(M; E)` bijective (for instance when the `A y` are
  self-adjoint with compact resolvent and injective), then for every `k : ℕ` and every real `r` the
  extension of `(P y)^k` is an isomorphism `H^r(M; E) → H^{r - k m}(M; E)` whose inverse is
  continuous in `y`
  (`TauCeti.IsSectionClassicalElliptic.continuous_inverse_sectionChartSobolevExtension_pow`).
  For `r ≥ k m` and strictly positive `A y`, this inverse is the spectral power `(A y)^{-k}` read
  in `L²(E, μ)` through the inclusions `H^{r - k m}(M; E), H^r(M; E) → L²(E, μ)`
  (`TauCeti.IsSectionClassicalElliptic.negPow_natCast_sectionChartSobolevToLpSection`).

## The argument

The realization `A y` is the operator `ι x ↦ T y x` with domain the range of the injection
`ι : H^m(M; E) → L²(E, μ)`, where `T y` is the extension of `P y` to `H^m(M; E) → H⁰(M; E)` read
in `L²(E, μ)`. Its Green operator is `ι ∘ (T y)⁻¹`
(`ContinuousLinearMap.greenOperator_domainOperator`), and inversion is continuous on the invertible
operators (`ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse`). On the Sobolev scale,
the extension of `(P y)^k` is the composite of `k` extensions of `P y`
(`TauCeti.sectionChartSobolevExtension_comp_of_mem`), hence continuous in `y`, and it is bijective
(`TauCeti.IsSectionClassicalElliptic.sectionChartSobolevExtension_pow_bijective_of_bijective`). The
identification with `A^{-k}` uses that `A^k` is the realization of `P^k` with domain `H^{k m}(M; E)`
(`TauCeti.IsSectionClassicalElliptic.posPow_natCast_eq_sectionChartSobolevRealization_pow`).

The fractional powers `(A y)^{-s} : H^r(M; E) → H^{r + s m}(M; E)` for non-integer `s`, and families
in which the density `μ` or the Hermitian metric of `E` vary with `y`, are not treated here.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Chapter IV, §2 (continuity of the
  resolvent in the operator for a fixed domain).
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §10 (powers of an elliptic operator).
-/

public section

noncomputable section

open Bundle MeasureTheory Set OpenPartialHomeomorph
open scoped ENNReal NNReal ContDiff Manifold Distributions InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] {hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {b : Module.Basis κ ℂ V}
  {hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1}
  {hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1}
  {m : ℝ}

/-! ### Continuous families -/

variable {X : Type*} [TopologicalSpace X]
  {P : X → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {hm : 0 ≤ m}
  (hA : ∀ y, IsSelfAdjoint
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y) hm))
  (h : ∀ y, (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y)
    hm).HasCompactResolvent)
  (hker : ∀ y, (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y)
    hm).ker = ⊥)

include hker in
/-- **Continuity of the Green operator in a parameter.** On a compact manifold, let `y ↦ P y` be a
family of operators `Γ(E) → Γ(E)` whose extensions `H^m(M; E) → H⁰(M; E)` depend continuously on
`y` in the operator norm, and whose realizations `A y` in `L²(E, μ)`, with domain `H^m(M; E)`, are
self-adjoint with compact resolvent and injective. Then the Green operators `(A y)⁻¹` depend
continuously on `y` in the operator norm of `L²(E, μ)`. -/
theorem continuous_greenOperator_sectionChartSobolevRealization
    (hc : Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P y) m 0) :
    Continuous fun y ↦ (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ
      hρψ (P y) hm).greenOperator (hA y) (h y) := by
  -- The realization is the operator `ι x ↦ T y x` on the common domain `H^m(M; E)`; `simp` rewrites
  -- along `hdef` also inside the proofs `hA y` and `h y` on which the Green operator depends.
  have hdef (y : X) := sectionChartSobolevRealization_def hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ
    hρψ (P y) hm
  exact (ContinuousLinearMap.continuous_greenOperator_domainOperator
    (fun y ↦ hdef y ▸ hA y) (fun y ↦ hdef y ▸ h y) (fun y ↦ hdef y ▸ hker y)
    (continuous_const.clm_comp hc)).congr fun y ↦ by simp only [hdef]

include hker in
/-- **Continuity of the spectral powers in a parameter.** On a compact manifold, let `y ↦ P y` be a
family of operators `Γ(E) → Γ(E)` whose extensions `H^m(M; E) → H⁰(M; E)` depend continuously on
`y` in the operator norm, and whose realizations `A y` in `L²(E, μ)`, with domain `H^m(M; E)`, are
self-adjoint with compact resolvent and strictly positive. Then for every real `s ≥ 0` the spectral
power `(A y)^{-s}` depends continuously on `y` in the operator norm of `L²(E, μ)`. -/
theorem continuous_negPow_sectionChartSobolevRealization
    (hc : Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P y) m 0)
    (hpos : ∀ y (u : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
        (P y) hm).domain),
      0 ≤ RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
        (P y) hm u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)
    (s : ℝ≥0) :
    Continuous fun y ↦ (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ
      hρψ (P y) hm).negPow (hA y) (h y) s := by
  -- As for the Green operator, through the realization as an operator on a common domain.
  have hdef (y : X) := sectionChartSobolevRealization_def hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ
    hρψ (P y) hm
  exact (ContinuousLinearMap.continuous_negPow_domainOperator
    (fun y ↦ hdef y ▸ hA y) (fun y ↦ hdef y ▸ h y) (fun y ↦ hdef y ▸ hker y)
    (continuous_const.clm_comp hc) (fun y ↦ hdef y ▸ hpos y) s).congr fun y ↦ by simp only [hdef]

omit [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsFiniteMeasure μ] [ContinuousFiberNorm V E] in
variable (hψ hρψ) in
include hψ hρψ in
/-- **Continuity of the powers in a parameter.** Let `y ↦ P y` be a family of classical
pseudodifferential operators `Γ(E) → Γ(E)` of order `m` whose extensions
`H^r(M; E) → H^{r - m}(M; E)` depend continuously on `y` in the operator norm for every real `r`.
Then for every `k : ℕ` the extensions `H^r(M; E) → H^q(M; E)`, `q = r - k m`, of the powers
`(P y)^k` depend continuously on `y`. The target order is given by an equation `q = r - k m`, so
that orders written differently need no cast between Sobolev spaces. -/
theorem continuous_sectionChartSobolevExtension_pow
    (hP : ∀ y, P y ∈ sectionClassicalPseudodifferentialOperators m)
    (hc : ∀ r, Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P y) r
      (r - m)) (k : ℕ) (r q : ℝ) (hq : q = r - k * m) :
    Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P y ^ k) r q := by
  induction k generalizing r q with
  | zero =>
    simp_rw [pow_zero]
    exact continuous_const
  | succ k ih =>
    have hk (y : X) : sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P y ^ (k + 1)) r q =
        sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P y ^ k) (r - m) q ∘L
          sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P y) r (r - m) := by
      rw [pow_succ, Module.End.mul_eq_comp]
      exact (sectionChartSobolevExtension_comp_of_mem (hP y)
        (pow_mem_sectionClassicalPseudodifferentialOperators (hP y) k) hψ hρψ hψ hρψ le_rfl
        (by rw [hq]; push_cast; linarith)).symm
    simp_rw [hk]
    exact (ih (r - m) q (by rw [hq]; push_cast; ring)).clm_comp (hc r)

omit [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] [IsFiniteMeasure μ]
  [ContinuousFiberNorm V E] in
variable (hψ hρψ) in
include hψ hρψ in
/-- **Continuity of the negative integer powers on the Sobolev scale.** On a compact manifold, let
`y ↦ P y` be a family of elliptic classical pseudodifferential operators `Γ(E) → Γ(E)` of order `m`
whose extensions `H^r(M; E) → H^{r - m}(M; E)` depend continuously on `y` in the operator norm for
every real `r`, and are bijective for one real `r = s`. Then for every `k : ℕ` and every real `r`,
the extension of `(P y)^k` is an isomorphism `H^r(M; E) → H^{r - k m}(M; E)`, and its inverse
depends continuously on `y` in the operator norm. Bijectivity holds for instance when `m ≥ 0` and
the realizations `A y` in `L²(E, μ)` are self-adjoint with compact resolvent and injective
(`TauCeti.IsSectionClassicalElliptic.sectionChartSobolevExtension_pow_bijective`). When the `A y`
are moreover strictly positive and `r ≥ k m`, this inverse is the spectral power `(A y)^{-k}`
(`TauCeti.IsSectionClassicalElliptic.negPow_natCast_sectionChartSobolevToLpSection`). -/
theorem IsSectionClassicalElliptic.continuous_inverse_sectionChartSobolevExtension_pow
    (hP : ∀ y, P y ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : ∀ y, IsSectionClassicalElliptic m (P y))
    (hc : ∀ r, Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P y) r
      (r - m)) {s : ℝ}
    (hb : ∀ y, Function.Bijective
      (sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P y) s (s - m)))
    (k : ℕ) (r : ℝ) :
    Continuous fun y ↦ (sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P y ^ k) r
      (r - k * m)).inverse := by
  refine continuous_iff_continuousAt.2 fun y ↦ ?_
  have hinv := ContinuousLinearMap.isInvertible_iff_bijective.2
    ((hPe y).sectionChartSobolevExtension_pow_bijective_of_bijective (hP y) hψ hρψ (hb y) k r)
  exact ContinuousAt.comp (g := ContinuousLinearMap.inverse)
    (hinv.contDiffAt_map_inverse (n := 0)).continuousAt
    (continuous_sectionChartSobolevExtension_pow hψ hρψ hP hc k r _ rfl).continuousAt

end TauCeti
