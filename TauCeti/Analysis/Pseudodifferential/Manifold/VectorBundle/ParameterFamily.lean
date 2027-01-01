/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power
import TauCeti.Algebra.Group.Semiconj
import TauCeti.Analysis.InnerProductSpace.LinearPMap.ContinuousFamily
import TauCeti.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ComplexInterpolation.Basic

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
* **Relative comparison.** Let `m > 0`, let `P y₀` be elliptic with strictly positive `A y₀`, and
  let the extensions `H^{m/2}(M; E) → H^{m/2 - m}(M; E)` of the `P y` be continuous at `y₀`. This
  gives more than continuity in `L²(E, μ)`: for every `δ > 0`, the quadratic forms
  `q_y(x) = re ⟪P y x, x⟫` on `H^m(M; E)` satisfy `|q_y - q_{y₀}| ≤ δ q_{y₀}` for `y` near `y₀`
  (`TauCeti.IsSectionClassicalElliptic.eventually_abs_re_inner_sub_le`). If moreover every `A y`
  is self-adjoint with compact resolvent, then for `0 ≤ θ ≤ 1` and every `ε > 0`, for `y` near
  `y₀`
  `(1 - ε) A_{y₀}^{-θ} ≤ A_y^{-θ} ≤ (1 + ε) A_{y₀}^{-θ}` as positive operators
  (`TauCeti.IsSectionClassicalElliptic.eventually_smul_negPow_le_and_negPow_le_smul`), so the
  quadratic forms of the fractional powers `A_y^{-θ}` are continuous at `y₀` relative to the norm
  of `H^{-θ m / 2}(M; E)`
  (`TauCeti.IsSectionClassicalElliptic.exists_eventually_abs_re_inner_negPow_sub_le`).
* **The fractional powers on the Sobolev scale.** Let `m > 0`, let every `P y` be elliptic with a
  self-adjoint, strictly positive realization `A y` with compact resolvent, and let the extensions
  `H^r(M; E) → H^{r - m}(M; E)` of the `P y` be continuous in `y` for every real `r`. Then for all
  real `s ≥ 0` and `r`, the isomorphisms `A_y^{-s} : H^r(M; E) ≃ H^{r + s m}(M; E)` extending the
  spectral powers from smooth sections depend continuously on `y` in the operator norm
  (`continuous_of_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow` in the namespace
  `TauCeti.IsSectionClassicalElliptic`), and so do their inverses
  `A_y^s : H^{r + s m}(M; E) ≃ H^r(M; E)`
  (`continuous_of_toSectionChartSobolevSpace_eq_of_toLp_eq_posPow` in the same namespace). The
  existence of these isomorphisms and their continuity are combined in
  `TauCeti.IsSectionClassicalElliptic.exists_continuous_negPow_posPow`.

## The argument

The realization `A y` is the operator `ι x ↦ T y x` with domain the range of the injection
`ι : H^m(M; E) → L²(E, μ)`, where `T y` is the extension of `P y` to `H^m(M; E) → H⁰(M; E)` read
in `L²(E, μ)`. Its Green operator is `ι ∘ (T y)⁻¹`
(`ContinuousLinearMap.greenOperator_domainOperator`), and inversion is continuous on the invertible
operators (`Continuous.clm_inverse`). On the Sobolev scale,
the extension of `(P y)^k` is the composite of `k` extensions of `P y`
(`TauCeti.sectionChartSobolevExtension_comp_of_mem`), hence continuous in `y`, and it is bijective
(`TauCeti.IsSectionClassicalElliptic.sectionChartSobolevExtension_pow_bijective_of_bijective`). The
identification with `A^{-k}` uses that `A^k` is the realization of `P^k` with domain `H^{k m}(M; E)`
(`TauCeti.IsSectionClassicalElliptic.posPow_natCast_eq_sectionChartSobolevRealization_pow`).

For the relative comparison, write a smooth section `w` as `A_{y₀}^{-1/2} g`, where
`‖g‖² = q_{y₀}(w)` and `‖w‖_{H^{m/2}} ≤ C ‖g‖`. Then
`q_y(w) - q_{y₀}(w) = re ⟪A_{y₀}^{-1/2} (P y - P y₀) w, g⟫`, and `A_{y₀}^{-1/2}` is bounded from
`H^{-m/2}(M; E)` into `L²(E, μ)` (`TauCeti.IsSectionClassicalElliptic.exists_norm_negPow_toLp_le`),
so `|q_y(w) - q_{y₀}(w)| ≤ C' ‖P y - P y₀‖ q_{y₀}(w)` with the operator norm from `H^{m/2}(M; E)` to
`H^{-m/2}(M; E)`; smooth sections are dense in `H^m(M; E)`. Comparable quadratic forms have
comparable Green operators (`LinearPMap.inv_smul_greenOperator_le_greenOperator`), and the
Löwner–Heinz inequality passes the comparison to the powers of exponent at most `1`
(`LinearPMap.inv_rpow_smul_negPow_le_negPow`).

On the Sobolev scale, write `s = k + θ` with `k = ⌊s⌋`, so that `A_y^{-s} = A_y^{-θ} P_y^{-k}`,
where `P_y^{-k}` is continuous in `y`. For `0 ≤ θ ≤ 1`, the comparison
`-ε A_{y₀}^{-θ} ≤ A_y^{-θ} - A_{y₀}^{-θ} ≤ ε A_{y₀}^{-θ}` bounds the off-diagonal entries
`re ⟪g, (A_y^{-θ} - A_{y₀}^{-θ}) f⟫` by `ε (‖A_{y₀}^{-θ/2} g‖² + ‖A_{y₀}^{-θ/2} f‖²) / 2`
(`LinearMap.two_mul_abs_re_inner_le_of_isPositive_add_of_isPositive_sub`); applied to
`g = A_{y₀}^{θ/2} z` with `z = A_{y₀}^{θ/2} (A_y^{-θ} - A_{y₀}^{-θ}) f`, it gives
`‖z‖ ≤ √ε ‖A_{y₀}^{-θ/2} f‖` (`LinearPMap.norm_sq_le_of_smul_negPow_le`), that is, continuity of
`A_y^{-θ}` from `H^{-θ m / 2}(M; E)` to `H^{θ m / 2}(M; E)`. Conjugating by the powers `P_y^j`
gives continuity from `H^a(M; E)` to `H^{a + θ m}(M; E)` at the orders `a = -θ m / 2 + j m`,
`j ∈ ℤ`, since `A_y^{-θ}` commutes with `P_y^j` on smooth sections. Every real order lies between
two consecutive such orders, and the complex interpolation of operators on the Sobolev scale
(`TauCeti.exists_opNorm_le_mul_rpow_mul_rpow_of_toSectionChartSobolevSpace`) bounds the norm of
`A_y^{-θ} - A_{y₀}^{-θ}` there by its norms at those two orders.

Families that are continuous for the coefficient and remainder seminorms of their local symbols
satisfy the continuity assumption at every order
(`TauCeti.sectionClassicalPseudodifferentialOperators.continuous_sectionChartSobolevExtension`), and
the result for their powers is in
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ParameterFamily.Classical`. So do
families of differential operators `A_y` such that `A_y u` depends continuously on `y` in the `C^∞`
topology for every smooth section `u`, smooth families among them, by
`TauCeti.continuous_sectionChartSobolevExtension_of_mem_differentialOperators_of_continuous_apply`,
and the combined result for their powers is in
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ParameterFamily.DifferentialOperator`.
Families in which the density varies with `y` reduce to this case by a change of density
(`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ParameterFamily.Density`). Families
conjugated by invertible operators of order `0` are
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ParameterFamily.Conj`, and families in
which the Hermitian metric of `E` varies with `y` reduce to them
(`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ParameterFamily.Metric`).

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Chapter IV, §2 (continuity of the
  resolvent in the operator for a fixed domain).
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §10 (powers of an elliptic operator).
* E. Heinz, *Beiträge zur Störungstheorie der Spektralzerlegung*, Math. Ann. **123** (1951),
  415–438 (the Löwner–Heinz inequality).
* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223, Springer,
  1976, Theorem 4.1.2 (exact interpolation of operators by the complex method).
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

section Continuity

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
      (r - k * m)).inverse :=
  (continuous_sectionChartSobolevExtension_pow hψ hρψ hP hc k r _ rfl).clm_inverse fun y ↦
    ContinuousLinearMap.isInvertible_iff_bijective.2
      ((hPe y).sectionChartSobolevExtension_pow_bijective_of_bijective (hP y) hψ hρψ (hb y) k r)

end Continuity

/-! ### Relative comparison of the quadratic forms and of the fractional powers -/

section Relative

open Filter
open scoped Topology

variable (hm : 0 < m)

/-- The form of `Q - P` at a smooth section `w` is controlled by the form of `P`, for a strictly
positive elliptic `P` of order `m > 0` and `Q` of order `m`: writing `w = A^{-1/2} g` with
`‖g‖² = re ⟪P w, w⟫`, the pairing `⟪(Q - P) w, w⟫ = ⟪A^{-1/2} (Q - P) w, g⟫` is bounded through the
norm of `(Q - P) w` in `H^{m/2 - m}(M; E)`. -/
private theorem abs_re_inner_toLp_sub_le
    {P Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hA : IsSelfAdjoint
      (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm.le))
    (h : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm.le).HasCompactResolvent)
    (hpos : ∀ u : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
        P hm.le).domain,
      0 ≤ RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
        hm.le u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)
    (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm.le).ker = ⊥)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ‖(sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
          hm.le).negPow hA h (1 / 2) (ContMDiffSection.toLp 2 μ u)‖ ≤
        C * ‖toSectionChartSobolevSpace he ψ t ρ hρ b (((1 / 2 : ℝ≥0) : ℝ) * m - m) u‖)
    (L : LpSection ℂ V E 2 μ ≃L[ℂ]
      sectionChartSobolevSpace he ψ t ρ hρ b (((1 / 2 : ℝ≥0) : ℝ) * m))
    (hL : ∀ f, sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ
        (mul_nonneg (1 / 2 : ℝ≥0).coe_nonneg hm.le) (L f) =
      (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
        hm.le).negPow hA h (1 / 2) f)
    (w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    |RCLike.re ⟪ContMDiffSection.toLp 2 μ (Q w), ContMDiffSection.toLp 2 μ w⟫_ℂ -
        RCLike.re ⟪ContMDiffSection.toLp 2 μ (P w), ContMDiffSection.toLp 2 μ w⟫_ℂ| ≤
      C * ‖sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b Q (((1 / 2 : ℝ≥0) : ℝ) * m)
            (((1 / 2 : ℝ≥0) : ℝ) * m - m) -
          sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b P (((1 / 2 : ℝ≥0) : ℝ) * m)
            (((1 / 2 : ℝ≥0) : ℝ) * m - m)‖ * ‖L.toContinuousLinearMap‖ *
        RCLike.re ⟪ContMDiffSection.toLp 2 μ (P w), ContMDiffSection.toLp 2 μ w⟫_ℂ := by
  set A := sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm.le
  set R := A.negPow hA h (1 / 2)
  set D := sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b Q (((1 / 2 : ℝ≥0) : ℝ) * m)
      (((1 / 2 : ℝ≥0) : ℝ) * m - m) -
    sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b P (((1 / 2 : ℝ≥0) : ℝ) * m)
      (((1 / 2 : ℝ≥0) : ℝ) * m - m)
  -- `g = A^{-1/2} (P w)` satisfies `A^{-1/2} g = A^{-1} (P w) = w`.
  set g := R (ContMDiffSection.toLp 2 μ (P w))
  have hRR (f : LpSection ℂ V E 2 μ) : R (R f) = A.greenOperator hA h f := by
    rw [LinearPMap.negPow_half_apply_negPow_half_apply hpos, LinearPMap.negPow_one hpos]
  have hRg : R g = ContMDiffSection.toLp 2 μ w := by
    rw [hRR, ← sectionChartSobolevRealization_toLp hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm.le hP w]
    exact A.greenOperator_apply_apply_of_ker_eq_bot hA h hker _
  have hRs (f f' : LpSection ℂ V E 2 μ) : ⟪R f, f'⟫_ℂ = ⟪f, R f'⟫_ℂ :=
    (LinearPMap.isSelfAdjoint_negPow (hA := hA) (h := h) _).isSymmetric f f'
  -- `‖g‖² = re ⟪P w, w⟫`.
  have hg : ‖g‖ ^ 2 = RCLike.re ⟪ContMDiffSection.toLp 2 μ (P w), ContMDiffSection.toLp 2 μ w⟫_ℂ :=
    by rw [← LinearPMap.re_inner_negPow_apply_eq_norm_sq hpos, LinearPMap.negPow_one hpos, ← hRR,
      hRg, inner_re_symm]
  -- `‖w‖_{H^{m/2}} ≤ ‖L‖ ‖g‖`, since `w = A^{-1/2} g` is the image of `L g`.
  have hLg : L g = toSectionChartSobolevSpace he ψ t ρ hρ b (((1 / 2 : ℝ≥0) : ℝ) * m) w :=
    sectionChartSobolevToLpSection_injective he ψ t ρ hρ b hμ hψ hρψ
      (mul_nonneg (1 / 2 : ℝ≥0).coe_nonneg hm.le) <| by
      rw [hL, hRg, sectionChartSobolevToLpSection_toSectionChartSobolevSpace]
  have hw : ‖toSectionChartSobolevSpace he ψ t ρ hρ b (((1 / 2 : ℝ≥0) : ℝ) * m) w‖ ≤
      ‖L.toContinuousLinearMap‖ * ‖g‖ := hLg ▸ L.toContinuousLinearMap.le_opNorm g
  -- `(Q - P) w` read in `H^{m/2 - m}(M; E)` is `D` applied to `w` read in `H^{m/2}(M; E)`.
  have hD : toSectionChartSobolevSpace he ψ t ρ hρ b (((1 / 2 : ℝ≥0) : ℝ) * m - m) ((Q - P) w) =
      D (toSectionChartSobolevSpace he ψ t ρ hρ b (((1 / 2 : ℝ≥0) : ℝ) * m) w) := by
    simp only [D, _root_.sub_apply, LinearMap.sub_apply, map_sub,
      sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hQ hψ hρψ le_rfl,
      sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP hψ hρψ le_rfl]
  -- The pairing `⟪(Q - P) w, w⟫ = ⟪A^{-1/2} (Q - P) w, g⟫`.
  have hpair : RCLike.re ⟪ContMDiffSection.toLp 2 μ (Q w), ContMDiffSection.toLp 2 μ w⟫_ℂ -
      RCLike.re ⟪ContMDiffSection.toLp 2 μ (P w), ContMDiffSection.toLp 2 μ w⟫_ℂ =
      RCLike.re ⟪R (ContMDiffSection.toLp 2 μ ((Q - P) w)), g⟫_ℂ := by
    rw [hRs, hRg, LinearMap.sub_apply, map_sub, inner_sub_left, map_sub]
  rw [hpair]
  calc _ ≤ ‖⟪R (ContMDiffSection.toLp 2 μ ((Q - P) w)), g⟫_ℂ‖ := RCLike.abs_re_le_norm _
    _ ≤ ‖R (ContMDiffSection.toLp 2 μ ((Q - P) w))‖ * ‖g‖ := norm_inner_le_norm _ _
    _ ≤ C * (‖D‖ * (‖L.toContinuousLinearMap‖ * ‖g‖)) * ‖g‖ := by
        gcongr
        refine (hC _).trans (mul_le_mul_of_nonneg_left ?_ hC0)
        rw [hD]
        exact (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
    _ = _ := by rw [← hg]; ring

/-- On their common domain, the quadratic forms of the realizations of `P` and `Q` are those of
the extensions `H^m(M; E) → H⁰(M; E)` of `P` and `Q`. -/
private theorem exists_re_inner_sectionChartSobolevRealization_eq
    (P Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (u : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm.le).domain) :
    ∃ x : sectionChartSobolevSpace he ψ t ρ hρ b m,
      RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q hm.le
          (Submodule.inclusion (domain_sectionChartSobolevRealization_eq hμ he ψ t ρ hρ b hψ hρψ
            he ψ t ρ hρ b hψ hρψ P hm.le Q).le u),
          (u : LpSection ℂ V E 2 μ)⟫_ℂ =
        RCLike.re ⟪sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ
            (sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b Q m 0 x),
          sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hm.le x⟫_ℂ ∧
      RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm.le
          u, (u : LpSection ℂ V E 2 μ)⟫_ℂ =
        RCLike.re ⟪sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ
            (sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b P m 0 x),
          sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hm.le x⟫_ℂ := by
  obtain ⟨x, hx⟩ := (mem_domain_sectionChartSobolevRealization_iff hμ he ψ t ρ hρ b hψ hρψ he ψ
    t ρ hρ b hψ hρψ P hm.le).1 u.property
  exact ⟨x, by rw [sectionChartSobolevRealization_apply hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
    Q hm.le hx, ← hx], by rw [sectionChartSobolevRealization_apply hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ
    hρ b hψ hρψ P hm.le hx, ← hx]⟩

variable {X : Type*} [TopologicalSpace X]
  {P : X → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  (hA : ∀ y, IsSelfAdjoint
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y) hm.le))
  (h : ∀ y, (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y)
    hm.le).HasCompactResolvent)

/-- **The quadratic forms of a continuous family are relatively close.** On a compact manifold,
let `y ↦ P y` be a family of classical pseudodifferential operators `Γ(E) → Γ(E)` of order `m > 0`
whose extensions `H^{m/2}(M; E) → H^{m/2 - m}(M; E)` are continuous in `y` at `y₀` in the operator
norm, and such that `P y₀` is elliptic with a self-adjoint, strictly positive realization `A y₀` in
`L²(E, μ)` with compact resolvent. Then for every `δ > 0` and all `y` near `y₀`, the
quadratic forms `q_y(x) = re ⟪P y x, x⟫` on `H^m(M; E)` satisfy `|q_y - q_{y₀}| ≤ δ q_{y₀}`.

This is stronger than the continuity of `P y` from `H^m(M; E)` to `L²(E, μ)`, which only bounds
`|q_y - q_{y₀}|` by a multiple of `‖x‖_{H^m}²`: the comparison is with
`q_{y₀}(x) = ‖A_{y₀}^{1/2} x‖²`, which is comparable to `‖x‖_{H^{m/2}}²`
(`TauCeti.IsSectionClassicalElliptic.exists_norm_le_mul_norm_posPow`). -/
theorem IsSectionClassicalElliptic.eventually_abs_re_inner_sub_le
    (hP : ∀ y, P y ∈ sectionClassicalPseudodifferentialOperators m) {y₀ : X}
    (hPe : IsSectionClassicalElliptic m (P y₀))
    (hA₀ : IsSelfAdjoint
      (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y₀) hm.le))
    (h₀ : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y₀)
      hm.le).HasCompactResolvent)
    (hpos₀ : ∀ u : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
        (P y₀) hm.le).domain,
      0 ≤ RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
        (P y₀) hm.le u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)
    (hker₀ : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y₀)
      hm.le).ker = ⊥)
    (hc : ContinuousAt (fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P y)
      (((1 / 2 : ℝ≥0) : ℝ) * m) (((1 / 2 : ℝ≥0) : ℝ) * m - m)) y₀) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ y in 𝓝 y₀, ∀ x : sectionChartSobolevSpace he ψ t ρ hρ b m,
      |RCLike.re ⟪sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ
            (sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P y) m 0 x),
          sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hm.le x⟫_ℂ -
        RCLike.re ⟪sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ
            (sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P y₀) m 0 x),
          sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hm.le x⟫_ℂ| ≤
        δ * RCLike.re ⟪sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ
            (sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P y₀) m 0 x),
          sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hm.le x⟫_ℂ := by
  -- The constants of `A^{-1/2}` for `y₀`, from `H^{m/2 - m}(M; E)` and onto `H^{m/2}(M; E)`.
  have hm2 : 0 ≤ ((1 / 2 : ℝ≥0) : ℝ) * m - m + ((1 / 2 : ℝ≥0) : ℝ) * m :=
    le_of_eq (by push_cast; ring)
  obtain ⟨C, hC⟩ := hPe.exists_norm_negPow_toLp_le hm hA₀ h₀ hpos₀ hker₀ (hP y₀) (1 / 2) hm2
  obtain ⟨L, hL⟩ := hPe.exists_continuousLinearEquiv_sectionChartSobolevToLpSection_eq_negPow hA₀ h₀
    hpos₀ (hP y₀) hker₀ (1 / 2)
  -- The extensions `H^{m/2}(M; E) → H^{m/2 - m}(M; E)` of `P y` tend to that of `P y₀`.
  have hη : Tendsto (fun y ↦ ‖sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P y)
      (((1 / 2 : ℝ≥0) : ℝ) * m) (((1 / 2 : ℝ≥0) : ℝ) * m - m) -
        sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P y₀) (((1 / 2 : ℝ≥0) : ℝ) * m)
          (((1 / 2 : ℝ≥0) : ℝ) * m - m)‖) (𝓝 y₀) (𝓝 0) :=
    -- Naming `f` spares the unifier from unfolding the Sobolev spaces to match the norms.
    (tendsto_iff_norm_sub_tendsto_zero (f := fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he
      ψ t ρ hρ b (P y) (((1 / 2 : ℝ≥0) : ℝ) * m) (((1 / 2 : ℝ≥0) : ℝ) * m - m))).1 hc.tendsto
  have hev := ((hη.const_mul (max C 0)).mul_const ‖L.toContinuousLinearMap‖).eventually
    (gt_mem_nhds (by simpa using hδ))
  filter_upwards [hev] with y hy x
  -- Both sides are continuous in `x`, and smooth sections are dense in `H^m(M; E)`.
  refine (sectionChartReading he ψ t ρ hρ b m).denseRange_toRangeClosure.induction_on x
    (isClosed_le (by fun_prop) (by fun_prop)) fun w ↦ ?_
  have hw (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) :
      sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ
        (sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b Q m 0
          (toSectionChartSobolevSpace he ψ t ρ hρ b m w)) = ContMDiffSection.toLp 2 μ (Q w) := by
    rw [sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hQ hψ hρψ (by linarith),
      sectionChartSobolevSpaceZeroEquivLpSection_toSectionChartSobolevSpace]
  have hP₀ : 0 ≤ RCLike.re ⟪ContMDiffSection.toLp 2 μ (P y₀ w), ContMDiffSection.toLp 2 μ w⟫_ℂ := by
    have := hpos₀ ⟨_, toLp_mem_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ
      t ρ hρ b hψ hρψ (P y₀) hm.le w⟩
    rwa [sectionChartSobolevRealization_toLp hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y₀)
      hm.le (hP y₀)] at this
  rw [hw _ (hP y), hw _ (hP y₀), sectionChartSobolevToLpSection_toSectionChartSobolevSpace]
  refine (abs_re_inner_toLp_sub_le hm hA₀ h₀ hpos₀ hker₀ (hP y₀) (hP y)
    (le_max_right C 0) (fun u ↦ (hC u).trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
      (norm_nonneg _))) L hL w).trans (mul_le_mul_of_nonneg_right hy.le hP₀)

include hA h in
/-- **Relative continuity of the fractional powers in a parameter.** On a compact manifold, let
`y ↦ P y` be a family of classical pseudodifferential operators `Γ(E) → Γ(E)` of order `m > 0`
whose realizations `A y` in `L²(E, μ)` are self-adjoint with compact resolvent, with `P y₀`
elliptic, `A y₀` strictly positive and the extensions `H^{m/2}(M; E) → H^{m/2 - m}(M; E)` of the
`P y` continuous in `y` at `y₀` in the operator norm. Then for `0 ≤ θ ≤ 1` and every `ε > 0`, for
all `y` near `y₀`,

`(1 - ε) A_{y₀}^{-θ} ≤ A_y^{-θ} ≤ (1 + ε) A_{y₀}^{-θ}`

in the order of positive operators on `L²(E, μ)`. It makes the quadratic forms of the spectral
powers `A_y^{-θ}` continuous at `y₀` relative to the norm of `H^{-θ m / 2}(M; E)`
(`TauCeti.IsSectionClassicalElliptic.exists_eventually_abs_re_inner_negPow_sub_le`), a statement on
the Sobolev scale that the continuity of `A_y^{-θ}` in the operator norm of `L²(E, μ)`
(`TauCeti.continuous_negPow_sectionChartSobolevRealization`) does not give. -/
theorem IsSectionClassicalElliptic.eventually_smul_negPow_le_and_negPow_le_smul
    (hP : ∀ y, P y ∈ sectionClassicalPseudodifferentialOperators m) {y₀ : X}
    (hPe : IsSectionClassicalElliptic m (P y₀))
    (hpos₀ : ∀ u : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
        (P y₀) hm.le).domain,
      0 ≤ RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
        (P y₀) hm.le u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)
    (hker₀ : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y₀)
      hm.le).ker = ⊥)
    (hc : ContinuousAt (fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P y)
      (((1 / 2 : ℝ≥0) : ℝ) * m) (((1 / 2 : ℝ≥0) : ℝ) * m - m)) y₀) {θ : ℝ≥0} (hθ : θ ≤ 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 y₀,
      (1 - ε) • (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y₀)
          hm.le).negPow (hA y₀) (h y₀) θ ≤
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y)
          hm.le).negPow (hA y) (h y) θ ∧
      (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y)
          hm.le).negPow (hA y) (h y) θ ≤
        (1 + ε) • (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
          (P y₀) hm.le).negPow (hA y₀) (h y₀) θ := by
  -- Compare the quadratic forms with `δ = min (ε / 2) (1 / 2)`.
  set δ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) one_half_pos
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt one_half_lt_one
  obtain ⟨hk₁, hk₂⟩ := Real.one_sub_le_inv_rpow_and_inv_rpow_le hδ (min_le_right _ _)
    (min_le_left _ _) (θ := θ) (mod_cast hθ)
  filter_upwards [hPe.eventually_abs_re_inner_sub_le hm hP (hA y₀) (h y₀) hpos₀ hker₀ hc hδ]
    with y hy
  -- `(1 - δ) A_{y₀} ≤ A_y` as forms on the common domain `H^m(M; E)`.
  have hle (u : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y)
      hm.le).domain) :
      (1 - δ) * RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ
          hρψ (P y₀) hm.le (Submodule.inclusion (domain_sectionChartSobolevRealization_eq hμ he ψ t
            ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y) hm.le (P y₀)).le u),
          (u : LpSection ℂ V E 2 μ)⟫_ℂ ≤
        RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y)
          hm.le u, (u : LpSection ℂ V E 2 μ)⟫_ℂ := by
    obtain ⟨x, hx₁, hx₂⟩ := exists_re_inner_sectionChartSobolevRealization_eq hm (P y) (P y₀) u
    rw [hx₁, hx₂]
    linarith [(abs_le.1 (hy x)).1]
  -- Hence `A_y` is strictly positive, and `A_y ≤ (1 + δ) A_{y₀}` and `(1 - δ) A_{y₀} ≤ A_y` give
  -- the comparison of the powers.
  have h₁ := LinearPMap.inv_rpow_smul_negPow_le_negPow (hA := hA y₀) (h := h y₀) (hB := hA y)
    (hBc := h y) (fun u ↦ (mul_nonneg (sub_pos.2 hδ1).le (hpos₀ _)).trans (hle u))
    ((hA y₀).isFormalAdjoint.ker_eq_bot_of_mul_re_inner_le (hA y₀).dense_domain hpos₀ hker₀ _
      (sub_pos.2 hδ1) hle)
    (domain_sectionChartSobolevRealization_eq
      hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y₀) hm.le (P y)).le (c := 1 + δ)
    (by positivity) (fun u ↦ by
      obtain ⟨x, hx₁, hx₂⟩ := exists_re_inner_sectionChartSobolevRealization_eq hm (P y₀) (P y) u
      rw [hx₁, hx₂]
      linarith [(abs_le.1 (hy x)).2]) hθ
  have h₂ := LinearPMap.inv_rpow_smul_negPow_le_negPow (hA := hA y) (h := h y) (hB := hA y₀)
    (hBc := h y₀) hpos₀ hker₀ (domain_sectionChartSobolevRealization_eq
      hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y) hm.le (P y₀)).le (c := (1 - δ)⁻¹)
    (inv_pos.2 (sub_pos.2 hδ1)) (fun u ↦ (le_inv_mul_iff₀ (sub_pos.2 hδ1)).2 (hle u)) hθ
  rw [inv_inv] at h₂
  have hk₀ : 0 < (1 - δ) ^ (θ : ℝ) := Real.rpow_pos_of_pos (sub_pos.2 hδ1) _
  refine ⟨(smul_le_smul_of_nonneg_right hk₁ (LinearPMap.negPow_nonneg _)).trans h₁, ?_⟩
  -- Divide `(1 - δ) ^ θ A_y^{-θ} ≤ A_{y₀}^{-θ}` by `(1 - δ) ^ θ`.
  calc _ = ((1 - δ) ^ (θ : ℝ))⁻¹ • ((1 - δ) ^ (θ : ℝ) •
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y)
          hm.le).negPow (hA y) (h y) θ) := by rw [smul_smul, inv_mul_cancel₀ hk₀.ne', one_smul]
    _ ≤ ((1 - δ) ^ (θ : ℝ))⁻¹ • (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ
          hρ b hψ hρψ (P y₀) hm.le).negPow (hA y₀) (h y₀) θ :=
        smul_le_smul_of_nonneg_left h₂ (inv_nonneg.2 hk₀.le)
    _ ≤ _ := smul_le_smul_of_nonneg_right hk₂ (LinearPMap.negPow_nonneg _)

include hA h in
/-- **Continuity of the fractional powers relative to a negative Sobolev norm.** Under the
hypotheses of
`TauCeti.IsSectionClassicalElliptic.eventually_smul_negPow_le_and_negPow_le_smul`, for `0 ≤ θ ≤ 1`
there is `C` such that for every `ε > 0`, for all `y` near `y₀` and all smooth sections `u`,

`|re ⟪A_y^{-θ} u, u⟫ - re ⟪A_{y₀}^{-θ} u, u⟫| ≤ ε C ‖u‖²_{H^{-θ m / 2}}`. -/
theorem IsSectionClassicalElliptic.exists_eventually_abs_re_inner_negPow_sub_le
    (hP : ∀ y, P y ∈ sectionClassicalPseudodifferentialOperators m) {y₀ : X}
    (hPe : IsSectionClassicalElliptic m (P y₀))
    (hpos₀ : ∀ u : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
        (P y₀) hm.le).domain,
      0 ≤ RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
        (P y₀) hm.le u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)
    (hker₀ : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y₀)
      hm.le).ker = ⊥)
    (hc : ContinuousAt (fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P y)
      (((1 / 2 : ℝ≥0) : ℝ) * m) (((1 / 2 : ℝ≥0) : ℝ) * m - m)) y₀) {θ : ℝ≥0} (hθ : θ ≤ 1) :
    ∃ C, ∀ ε > 0, ∀ᶠ y in 𝓝 y₀, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      |RCLike.re ⟪(sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
            (P y) hm.le).negPow (hA y) (h y) θ (ContMDiffSection.toLp 2 μ u),
          ContMDiffSection.toLp 2 μ u⟫_ℂ -
        RCLike.re ⟪(sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
            (P y₀) hm.le).negPow (hA y₀) (h y₀) θ (ContMDiffSection.toLp 2 μ u),
          ContMDiffSection.toLp 2 μ u⟫_ℂ| ≤
        ε * C * ‖toSectionChartSobolevSpace he ψ t ρ hρ b (-(((θ / 2 : ℝ≥0) : ℝ) * m)) u‖ ^ 2 := by
  set A₀ := sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y₀) hm.le
  obtain ⟨C, hC⟩ := hPe.exists_norm_negPow_toLp_le hm (hA y₀) (h y₀) hpos₀ hker₀ (hP y₀)
    (θ / 2) (r := -(((θ / 2 : ℝ≥0) : ℝ) * m)) (by simp)
  refine ⟨C ^ 2, fun ε hε ↦ ?_⟩
  filter_upwards [hPe.eventually_smul_negPow_le_and_negPow_le_smul hm hA h hP hpos₀ hker₀ hc hθ
    hε] with y hy u
  set f := ContMDiffSection.toLp 2 μ u
  -- `re ⟪A_{y₀}^{-θ} f, f⟫ = ‖A_{y₀}^{-θ/2} f‖² ≤ C² ‖u‖²_{H^{-θ m / 2}}`.
  have hS : RCLike.re ⟪A₀.negPow (hA y₀) (h y₀) θ f, f⟫_ℂ =
      ‖A₀.negPow (hA y₀) (h y₀) (θ / 2) f‖ ^ 2 :=
    LinearPMap.re_inner_negPow_apply_eq_norm_sq hpos₀ θ f
  have hSC : RCLike.re ⟪A₀.negPow (hA y₀) (h y₀) θ f, f⟫_ℂ ≤
      C ^ 2 * ‖toSectionChartSobolevSpace he ψ t ρ hρ b (-(((θ / 2 : ℝ≥0) : ℝ) * m)) u‖ ^ 2 := by
    rw [hS, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC u) 2
  -- The operator inequalities bound the quadratic forms.
  have hform (U W : LpSection ℂ V E 2 μ →L[ℂ] LpSection ℂ V E 2 μ) (hUW : U ≤ W) :
      RCLike.re ⟪(W - U) f, f⟫_ℂ = RCLike.re ⟪W f, f⟫_ℂ - RCLike.re ⟪U f, f⟫_ℂ ∧
        0 ≤ RCLike.re ⟪(W - U) f, f⟫_ℂ := by
    refine ⟨by rw [_root_.sub_apply, inner_sub_left, map_sub], ?_⟩
    exact (ContinuousLinearMap.le_def.1 hUW).re_inner_nonneg_left f
  obtain ⟨h₁e, h₁⟩ := hform _ _ hy.1
  obtain ⟨h₂e, h₂⟩ := hform _ _ hy.2
  rw [h₁e] at h₁
  rw [h₂e] at h₂
  simp only [_root_.smul_apply, inner_smul_left_eq_smul, RCLike.smul_re] at h₁ h₂
  rw [abs_le]
  constructor <;> nlinarith [hSC]

end Relative

/-! ### Continuity of the fractional powers on the Sobolev scale -/

section SobolevScale

open Filter
open scoped Topology

variable (hm : 0 < m) {X : Type*} [TopologicalSpace X]
  {P : X → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  (hA : ∀ y, IsSelfAdjoint
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y) hm.le))
  (h : ∀ y, (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y)
    hm.le).HasCompactResolvent)
  (hpos : ∀ y (u : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (P y) hm.le).domain),
    0 ≤ RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (P y) hm.le u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)
  (hker : ∀ y, (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y)
    hm.le).ker = ⊥)
  (hP : ∀ y, P y ∈ sectionClassicalPseudodifferentialOperators m)
  (hPe : ∀ y, IsSectionClassicalElliptic m (P y))

include hA h hpos hker hP hPe in
/-- At the order `-θ m / 2`, for `0 ≤ θ ≤ 1`, the spectral powers `A_y^{-θ}` of smooth sections
are close to `A_{y₀}^{-θ}` in `H^{θ m / 2}(M; E)`, relative to the norm of `H^{-θ m / 2}(M; E)`:
there is `C` such that for every `ε > 0` and all `y` near `y₀`, if `v = A_y^{-θ} u` and
`w = A_{y₀}^{-θ} u` for smooth sections, then `‖v - w‖_{H^{θ m / 2}} ≤ ε C ‖u‖_{H^{-θ m / 2}}`. -/
private theorem exists_eventually_norm_toSectionChartSobolevSpace_sub_le {y₀ : X}
    (hc : ContinuousAt (fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P y)
      (((1 / 2 : ℝ≥0) : ℝ) * m) (((1 / 2 : ℝ≥0) : ℝ) * m - m)) y₀) {θ : ℝ≥0} (hθ : θ ≤ 1)
    {c : ℝ} (hc' : c = ((θ / 2 : ℝ≥0) : ℝ) * m) :
    ∃ C, ∀ ε > 0, ∀ᶠ y in 𝓝 y₀, ∀ u v w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ContMDiffSection.toLp 2 μ v =
          (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y)
            hm.le).negPow (hA y) (h y) θ (ContMDiffSection.toLp 2 μ u) →
        ContMDiffSection.toLp 2 μ w =
          (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y₀)
            hm.le).negPow (hA y₀) (h y₀) θ (ContMDiffSection.toLp 2 μ u) →
        ‖toSectionChartSobolevSpace he ψ t ρ hρ b c (v - w)‖ ≤
          ε * C * ‖toSectionChartSobolevSpace he ψ t ρ hρ b (-(((θ / 2 : ℝ≥0) : ℝ) * m)) u‖ := by
  subst hc'
  set A₀ := sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y₀) hm.le
  obtain ⟨C₁, hC₁⟩ := (hPe y₀).exists_norm_le_mul_norm_posPow (hA y₀) (h y₀) (hpos y₀) (hP y₀)
    (hker y₀) (θ / 2)
  obtain ⟨C₂, hC₂⟩ := (hPe y₀).exists_norm_negPow_toLp_le hm (hA y₀) (h y₀) (hpos y₀) (hker y₀)
    (hP y₀) (θ / 2) (r := -(((θ / 2 : ℝ≥0) : ℝ) * m)) (by simp)
  refine ⟨max C₁ 0 * max C₂ 0, fun ε hε ↦ ?_⟩
  set ε' := min (ε ^ 2) 1
  have hε' : 0 < ε' := lt_min (by positivity) one_pos
  filter_upwards [(hPe y₀).eventually_smul_negPow_le_and_negPow_le_smul hm hA h hP (hpos y₀)
    (hker y₀) hc hθ hε'] with y hy u v w hv hw
  set f := ContMDiffSection.toLp 2 μ u
  set N := (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y)
    hm.le).negPow (hA y) (h y) θ
  set N₀ := A₀.negPow (hA y₀) (h y₀) θ
  have hBf : (N - N₀) f = ContMDiffSection.toLp 2 μ (v - w) := by
    rw [map_sub, hv, hw, _root_.sub_apply]
  -- `z = A_{y₀}^{θ/2} (v - w)` is smooth, and controls the norm of `v - w` in `H^{θ m / 2}`.
  obtain ⟨z, hz⟩ := (hPe y₀).exists_toLp_eq_posPow_sectionChartSobolevRealization_toLp hm (hA y₀)
    (h y₀) (hpos y₀) (hker y₀) (hP y₀) (θ / 2) (v - w)
  have h₁ : ‖toSectionChartSobolevSpace he ψ t ρ hρ b (((θ / 2 : ℝ≥0) : ℝ) * m) (v - w)‖ ≤
      C₁ * ‖ContMDiffSection.toLp 2 μ z‖ := by
    -- Both sides apply `A_{y₀}^{θ/2}` to the class of `v - w`, with different proofs that it lies
    -- in the domain, so they agree by `Subtype.ext`.
    refine (hC₁ _).1.trans_eq ?_
    rw [hz]
    exact congrArg _ (congrArg _ (congrArg _ (Subtype.ext
      (sectionChartSobolevToLpSection_toSectionChartSobolevSpace ..))))
  -- `S z = (N - N₀) f`, where `S = A_{y₀}^{-θ/2}`, so `‖z‖ ≤ ε ‖S f‖`.
  have hSz : A₀.negPow (hA y₀) (h y₀) (θ / 2) (ContMDiffSection.toLp 2 μ z) = (N - N₀) f := by
    rw [hz, LinearPMap.negPow_posPow (hpos y₀) (hker y₀), hBf]
  have hzε : ‖ContMDiffSection.toLp 2 μ z‖ ≤ ε * ‖A₀.negPow (hA y₀) (h y₀) (θ / 2) f‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    refine (LinearPMap.norm_sq_le_of_smul_negPow_le (hpos y₀) (hker y₀) (min_le_right _ _) hy.1
      hy.2 ((hA y₀).toLp_mem_domain_posPow_sectionChartSobolevRealization (h y₀) (hpos y₀)
        (hP y₀) (hker y₀) (θ / 2) z) hSz).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  calc _ ≤ max C₁ 0 * ‖ContMDiffSection.toLp 2 μ z‖ :=
        h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    _ ≤ max C₁ 0 * (ε * (max C₂ 0 *
          ‖toSectionChartSobolevSpace he ψ t ρ hρ b (-(((θ / 2 : ℝ≥0) : ℝ) * m)) u‖)) := by
        gcongr
        exact hzε.trans (mul_le_mul_of_nonneg_left ((hC₂ u).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) hε.le)
    _ = _ := by ring

include hA h hpos hker hP hPe in
/-- At the order `a = -θ m / 2`, for `0 ≤ θ ≤ 1`, a family of operators
`L y : H^a(M; E) → H^{a + θ m}(M; E)` extending the spectral powers `A_y^{-θ}` from smooth sections
is continuous in the operator norm. -/
private theorem tendsto_of_eq_neg_half_mul
    (hc : ∀ r, Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P y) r
      (r - m)) {θ : ℝ≥0} (hθ : θ ≤ 1) {a c : ℝ} (ha : a = -(((θ / 2 : ℝ≥0) : ℝ) * m))
    (hc' : c = a + θ * m)
    (L : X →
      sectionChartSobolevSpace he ψ t ρ hρ b a →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b c)
    (hL : ∀ y, ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ContMDiffSection.toLp 2 μ v =
          (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y)
            hm.le).negPow (hA y) (h y) θ (ContMDiffSection.toLp 2 μ u) →
        L y (toSectionChartSobolevSpace he ψ t ρ hρ b a u) =
          toSectionChartSobolevSpace he ψ t ρ hρ b c v) (y₀ : X) :
    Tendsto L (𝓝 y₀) (𝓝 (L y₀)) := by
  have hcq : c = ((θ / 2 : ℝ≥0) : ℝ) * m := by
    rw [hc', ha]
    push_cast
    ring
  obtain ⟨C, hC⟩ := exists_eventually_norm_toSectionChartSobolevSpace_sub_le hm hA h hpos hker hP
    hPe (hc _).continuousAt hθ hcq (y₀ := y₀)
  subst ha
  -- `‖L y - L y₀‖ ≤ ε C` for `y` near `y₀`, by density of the smooth sections.
  have key (ε : ℝ) (hε : 0 < ε) : ∀ᶠ y in 𝓝 y₀, ‖L y - L y₀‖ ≤ ε * max C 0 := by
    filter_upwards [hC ε hε] with y hy
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    refine (sectionChartReading he ψ t ρ hρ b _).denseRange_toRangeClosure.induction_on x
      (isClosed_le (by fun_prop) (by fun_prop)) fun u ↦ ?_
    obtain ⟨v, hv⟩ := (hPe y).exists_toLp_eq_negPow_sectionChartSobolevRealization_toLp hm (hA y)
      (h y) (hP y) θ u
    obtain ⟨w, hw⟩ := (hPe y₀).exists_toLp_eq_negPow_sectionChartSobolevRealization_toLp hm (hA y₀)
      (h y₀) (hP y₀) θ u
    rw [_root_.sub_apply, hL y u v hv, hL y₀ u w hw, ← map_sub]
    exact (hy u v w hv hw).trans (by gcongr; exact le_max_left _ _)
  refine (tendsto_iff_norm_sub_tendsto_zero (f := L)).2 (Metric.tendsto_nhds.2 fun δ hδ ↦ ?_)
  have hM : 0 ≤ max C 0 := le_max_right _ _
  filter_upwards [key (δ / (2 * (max C 0 + 1))) (by positivity)] with y hy
  rw [dist_zero_right, norm_norm]
  refine hy.trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

omit [TopologicalSpace X] in
include hA h hpos hker hP hPe in
/-- If `L y`, `L' y` extend the spectral powers `A_y^{-s}` from smooth sections, at orders `a` and
`a + k m`, then `L' y = P_y^{-k} ∘ L y ∘ P_y^k`. -/
private theorem eq_inverse_comp_comp_sectionChartSobolevExtension_pow (s : ℝ≥0) (k : ℕ)
    {a c a' c' : ℝ} (ha' : a' = a + k * m) (hc' : c' = c + k * m)
    {L : X →
      sectionChartSobolevSpace he ψ t ρ hρ b a →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b c}
    (hL : ∀ y, ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ContMDiffSection.toLp 2 μ v =
          (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y)
            hm.le).negPow (hA y) (h y) s (ContMDiffSection.toLp 2 μ u) →
        L y (toSectionChartSobolevSpace he ψ t ρ hρ b a u) =
          toSectionChartSobolevSpace he ψ t ρ hρ b c v)
    {L' : X →
      sectionChartSobolevSpace he ψ t ρ hρ b a' →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b c'}
    (hL' : ∀ y, ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ContMDiffSection.toLp 2 μ v =
          (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y)
            hm.le).negPow (hA y) (h y) s (ContMDiffSection.toLp 2 μ u) →
        L' y (toSectionChartSobolevSpace he ψ t ρ hρ b a' u) =
          toSectionChartSobolevSpace he ψ t ρ hρ b c' v) (y : X)
    (hinv :
      (sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P y ^ k) c' c).IsInvertible) :
    L' y = (sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P y ^ k) c' c).inverse ∘L
      L y ∘L sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P y ^ k) a' a := by
  have hPk := pow_mem_sectionClassicalPseudodifferentialOperators (hP y) k
  refine LinearMap.rangeClosure_ext _ fun u ↦ ?_
  obtain ⟨v, hv⟩ := (hPe y).exists_toLp_eq_negPow_sectionChartSobolevRealization_toLp hm (hA y)
    (h y) (hP y) s u
  obtain ⟨w, hw⟩ := (hPe y).exists_toLp_eq_negPow_sectionChartSobolevRealization_toLp hm (hA y)
    (h y) (hP y) s ((P y ^ k) u)
  -- `P^k v = w`, since `A^{-k} w = A^{-s} A^{-k} P^k u = A^{-s} u = v`.
  have hvw : (P y ^ k) v = w :=
    pow_apply_eq_of_contMDiffSectionToLp_eq_negPow_natCast (hP y) hm.le (hA y) (h y)
      (hpos y) (hker y) k <| by
        rw [hw, (LinearPMap.commute_negPow_negPow (hpos y) _ _).apply_apply,
          negPow_natCast_contMDiffSectionToLp_pow_apply (hP y) hm.le (hA y) (h y) (hpos y)
            (hker y), hv]
  rw [hL' y u v hv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hPk hψ hρψ
      (by rw [ha']; linarith) u, hL y _ w hw, eq_comm, hinv.inverse_apply_eq,
    sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hPk hψ hρψ
      (by rw [hc']; linarith) v, hvw]

omit [TopologicalSpace X] in
include hA h hpos hker hP hPe in
/-- If `L y`, `L' y` extend the spectral powers `A_y^{-s}` from smooth sections, at orders `a` and
`a - k m`, then `L' y = P_y^k ∘ L y ∘ P_y^{-k}`. -/
private theorem eq_comp_comp_inverse_sectionChartSobolevExtension_pow (s : ℝ≥0) (k : ℕ)
    {a c a' c' : ℝ} (ha' : a' = a - k * m) (hc' : c' = c - k * m)
    {L : X →
      sectionChartSobolevSpace he ψ t ρ hρ b a →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b c}
    (hL : ∀ y, ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ContMDiffSection.toLp 2 μ v =
          (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y)
            hm.le).negPow (hA y) (h y) s (ContMDiffSection.toLp 2 μ u) →
        L y (toSectionChartSobolevSpace he ψ t ρ hρ b a u) =
          toSectionChartSobolevSpace he ψ t ρ hρ b c v)
    {L' : X →
      sectionChartSobolevSpace he ψ t ρ hρ b a' →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b c'}
    (hL' : ∀ y, ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ContMDiffSection.toLp 2 μ v =
          (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y)
            hm.le).negPow (hA y) (h y) s (ContMDiffSection.toLp 2 μ u) →
        L' y (toSectionChartSobolevSpace he ψ t ρ hρ b a' u) =
          toSectionChartSobolevSpace he ψ t ρ hρ b c' v) (y : X)
    (hinv :
      (sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P y ^ k) a a').IsInvertible) :
    L' y = sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P y ^ k) c c' ∘L L y ∘L
      (sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P y ^ k) a a').inverse := by
  have hPk := pow_mem_sectionClassicalPseudodifferentialOperators (hP y) k
  refine LinearMap.rangeClosure_ext _ fun u ↦ ?_
  obtain ⟨v, hv⟩ := (hPe y).exists_toLp_eq_negPow_sectionChartSobolevRealization_toLp hm (hA y)
    (h y) (hP y) s u
  -- `u = P^k w₀` with `w₀ = A^{-k} u`, and `L y w₀ = w₁` with `w₁ = A^{-s} w₀ = A^{-k} v`.
  obtain ⟨w₀, hw₀⟩ := (hPe y).exists_toLp_eq_negPow_sectionChartSobolevRealization_toLp hm (hA y)
    (h y) (hP y) k u
  obtain ⟨w₁, hw₁⟩ := (hPe y).exists_toLp_eq_negPow_sectionChartSobolevRealization_toLp hm (hA y)
    (h y) (hP y) s w₀
  have hw₀u : (P y ^ k) w₀ = u :=
    pow_apply_eq_of_contMDiffSectionToLp_eq_negPow_natCast (hP y) hm.le (hA y) (h y)
      (hpos y) (hker y) k hw₀
  have hw₁v : (P y ^ k) w₁ = v :=
    pow_apply_eq_of_contMDiffSectionToLp_eq_negPow_natCast (hP y) hm.le (hA y) (h y)
      (hpos y) (hker y) k <| by
        rw [hw₁, hw₀, (LinearPMap.commute_negPow_negPow (hpos y) _ _).apply_apply, ← hv]
  have hinvu : (sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P y ^ k) a a').inverse
      (toSectionChartSobolevSpace he ψ t ρ hρ b a' u) =
        toSectionChartSobolevSpace he ψ t ρ hρ b a w₀ := by
    rw [hinv.inverse_apply_eq, sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hPk hψ
      hρψ (by rw [ha']) w₀, hw₀u]
  rw [hL' y u v hv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hinvu,
    hL y _ w₁ hw₁, sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hPk hψ hρψ
      (by rw [hc']) w₁, hw₁v]

include hA h hpos hker hP hPe in
/-- At the orders `a = -θ m / 2 + j m`, `j ∈ ℤ`, for `0 ≤ θ ≤ 1`, a family of operators
`L y : H^a(M; E) → H^{a + θ m}(M; E)` extending the spectral powers `A_y^{-θ}` from smooth sections
is continuous in the operator norm: conjugate the family at `-θ m / 2` by the powers of `P_y`. -/
private theorem continuousAt_of_eq_neg_half_mul_add_intCast_mul
    (hc : ∀ r, Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P y) r
      (r - m)) {θ : ℝ≥0} (hθ : θ ≤ 1) (j : ℤ) {a c : ℝ}
    (ha : a = -(((θ / 2 : ℝ≥0) : ℝ) * m) + j * m) (hc' : c = a + θ * m)
    {L : X →
      sectionChartSobolevSpace he ψ t ρ hρ b a →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b c}
    (hL : ∀ y, ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ContMDiffSection.toLp 2 μ v =
          (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y)
            hm.le).negPow (hA y) (h y) θ (ContMDiffSection.toLp 2 μ u) →
        L y (toSectionChartSobolevSpace he ψ t ρ hρ b a u) =
          toSectionChartSobolevSpace he ψ t ρ hρ b c v) (y₀ : X) :
    ContinuousAt L y₀ := by
  set a₀ := -(((θ / 2 : ℝ≥0) : ℝ) * m)
  choose L₀ hL₀ using fun y ↦
    (hPe y).exists_continuousLinearEquiv_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow hm (hA y)
      (h y) (hpos y) (hker y) (hP y) θ a₀
  set D₀ := fun y ↦ (L₀ y : sectionChartSobolevSpace he ψ t ρ hρ b a₀ →L[ℂ]
      sectionChartSobolevSpace he ψ t ρ hρ b (a₀ + θ * m))
  have h₀ : ContinuousAt D₀ y₀ :=
    tendsto_of_eq_neg_half_mul hm hA h hpos hker hP hPe hc hθ rfl rfl D₀ (fun y ↦ hL₀ y) y₀
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · have ha' : a = a₀ + k * m := by rw [ha]; push_cast; ring
    have hc'' : c = a₀ + θ * m + k * m := by rw [hc', ha']; ring
    have hF := continuous_sectionChartSobolevExtension_pow hψ hρψ hP hc k a a₀ (by rw [ha']; ring)
    have hG := (continuous_sectionChartSobolevExtension_pow hψ hρψ hP hc k c (a₀ + θ * m)
      (by rw [hc'']; ring)).clm_inverse fun y ↦
        (hPe y).isInvertible_sectionChartSobolevExtension_pow (hP y) hm.le (hA y) (h y) (hker y) k
          (by rw [hc'']; ring)
    exact (hG.continuousAt.clm_comp (h₀.clm_comp hF.continuousAt)).congr
      (Eventually.of_forall fun y ↦ (eq_inverse_comp_comp_sectionChartSobolevExtension_pow hm hA h
        hpos hker hP hPe θ k ha' hc'' (L := D₀) (fun y ↦ hL₀ y) hL y
        ((hPe y).isInvertible_sectionChartSobolevExtension_pow (hP y) hm.le (hA y) (h y) (hker y) k
          (by rw [hc'']; ring))).symm)
  · have ha' : a = a₀ - k * m := by rw [ha]; push_cast; ring
    have hc'' : c = a₀ + θ * m - k * m := by rw [hc', ha']; ring
    have hF := (continuous_sectionChartSobolevExtension_pow hψ hρψ hP hc k a₀ a
      (by rw [ha'])).clm_inverse fun y ↦
        (hPe y).isInvertible_sectionChartSobolevExtension_pow (hP y) hm.le (hA y) (h y) (hker y) k
          (by rw [ha'])
    have hG := continuous_sectionChartSobolevExtension_pow hψ hρψ hP hc k (a₀ + θ * m) c
      (by rw [hc''])
    exact (hG.continuousAt.clm_comp (h₀.clm_comp hF.continuousAt)).congr
      (Eventually.of_forall fun y ↦ (eq_comp_comp_inverse_sectionChartSobolevExtension_pow hm hA h
        hpos hker hP hPe θ k ha' hc'' (L := D₀) (fun y ↦ hL₀ y) hL y
        ((hPe y).isInvertible_sectionChartSobolevExtension_pow (hP y) hm.le (hA y) (h y) (hker y) k
          (by rw [ha']))).symm)

include hA h hP hPe in
/-- **Interpolation of the continuity.** Let `0 ≤ l ≤ 1`, `a = (1 - l) a₀ + l a₁` and
`c = (1 - l) c₀ + l c₁`. If families of operators `L₀ y : H^{a₀}(M; E) → H^{c₀}(M; E)`,
`L₁ y : H^{a₁}(M; E) → H^{c₁}(M; E)` and `L y : H^a(M; E) → H^c(M; E)` extend the spectral powers
`A_y^{-s}` from smooth sections, and `L₀`, `L₁` are continuous at `y₀` in the operator norm, then so
is `L`. -/
private theorem continuousAt_of_continuousAt_of_continuousAt (s : ℝ≥0) {a₀ a₁ a c₀ c₁ c l : ℝ}
    (hl : l ∈ Icc (0 : ℝ) 1) (ha : a = (1 - l) * a₀ + l * a₁)
    (hc : c = (1 - l) * c₀ + l * c₁)
    {L₀ : X →
      sectionChartSobolevSpace he ψ t ρ hρ b a₀ →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b c₀}
    (hL₀ : ∀ y, ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ContMDiffSection.toLp 2 μ v =
          (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y)
            hm.le).negPow (hA y) (h y) s (ContMDiffSection.toLp 2 μ u) →
        L₀ y (toSectionChartSobolevSpace he ψ t ρ hρ b a₀ u) =
          toSectionChartSobolevSpace he ψ t ρ hρ b c₀ v)
    {L₁ : X →
      sectionChartSobolevSpace he ψ t ρ hρ b a₁ →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b c₁}
    (hL₁ : ∀ y, ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ContMDiffSection.toLp 2 μ v =
          (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y)
            hm.le).negPow (hA y) (h y) s (ContMDiffSection.toLp 2 μ u) →
        L₁ y (toSectionChartSobolevSpace he ψ t ρ hρ b a₁ u) =
          toSectionChartSobolevSpace he ψ t ρ hρ b c₁ v)
    {L : X →
      sectionChartSobolevSpace he ψ t ρ hρ b a →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b c}
    (hL : ∀ y, ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ContMDiffSection.toLp 2 μ v =
          (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y)
            hm.le).negPow (hA y) (h y) s (ContMDiffSection.toLp 2 μ u) →
        L y (toSectionChartSobolevSpace he ψ t ρ hρ b a u) =
          toSectionChartSobolevSpace he ψ t ρ hρ b c v)
    {y₀ : X} (h₀ : ContinuousAt L₀ y₀) (h₁ : ContinuousAt L₁ y₀) :
    ContinuousAt L y₀ := by
  -- Interpolate the differences `L y - L y₀` between the orders `a₀` and `a₁`.
  obtain ⟨C, hC⟩ := exists_opNorm_le_mul_rpow_mul_rpow_of_toSectionChartSobolevSpace he ψ t ρ hρ b
    hψ hρψ hl ha hc
  have hD (y : X) : ‖L y - L y₀‖ ≤ max C 0 *
      ((1 - l) * ‖L₀ y - L₀ y₀‖ + l * ‖L₁ y - L₁ y₀‖) := by
    refine (hC (L₀ y - L₀ y₀) (L₁ y - L₁ y₀) (L y - L y₀) ?_ ?_).trans ?_
    pick_goal 3
    · refine (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)).trans ?_
      gcongr
      exact Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 hl.2) hl.1
        (norm_nonneg (L₀ y - L₀ y₀)) (norm_nonneg (L₁ y - L₁ y₀)) (sub_add_cancel 1 l)
    -- On a smooth section `u`, all three differences give `v - w`, `v = A_y^{-s} u`,
    -- `w = A_{y₀}^{-s} u`.
    all_goals
      intro u
      obtain ⟨v, hv⟩ := (hPe y).exists_toLp_eq_negPow_sectionChartSobolevRealization_toLp hm (hA y)
        (h y) (hP y) s u
      obtain ⟨w, hw⟩ := (hPe y₀).exists_toLp_eq_negPow_sectionChartSobolevRealization_toLp hm
        (hA y₀) (h y₀) (hP y₀) s u
      simp [hL₀ y u v hv, hL₀ y₀ u w hw, hL₁ y u v hv, hL₁ y₀ u w hw, hL y u v hv, hL y₀ u w hw]
  refine (tendsto_iff_norm_sub_tendsto_zero (f := L)).2
    (squeeze_zero (f := fun y ↦ ‖L y - L y₀‖) (fun y ↦ norm_nonneg (L y - L y₀)) hD ?_)
  simpa using ((((tendsto_iff_norm_sub_tendsto_zero (f := L₀)).1 h₀).const_mul (1 - l)).add
    (((tendsto_iff_norm_sub_tendsto_zero (f := L₁)).1 h₁).const_mul l)).const_mul (max C 0)

include hA h hpos hker hP hPe in
/-- For `0 ≤ θ ≤ 1` and every real order `a`, a family of operators
`L y : H^a(M; E) → H^{a + θ m}(M; E)` extending the spectral powers `A_y^{-θ}` from smooth sections
is continuous in the operator norm: interpolate between the neighbouring orders
`-θ m / 2 + j m ≤ a ≤ -θ m / 2 + (j + 1) m`. -/
private theorem continuousAt_of_le_one
    (hc : ∀ r, Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P y) r
      (r - m)) {θ : ℝ≥0} (hθ : θ ≤ 1) {a c : ℝ} (hc' : c = a + θ * m)
    {L : X →
      sectionChartSobolevSpace he ψ t ρ hρ b a →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b c}
    (hL : ∀ y, ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ContMDiffSection.toLp 2 μ v =
          (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y)
            hm.le).negPow (hA y) (h y) θ (ContMDiffSection.toLp 2 μ u) →
        L y (toSectionChartSobolevSpace he ψ t ρ hρ b a u) =
          toSectionChartSobolevSpace he ψ t ρ hρ b c v) (y₀ : X) :
    ContinuousAt L y₀ := by
  -- The neighbouring orders `a₀ ≤ a ≤ a₁ = a₀ + m` of the form `-θ m / 2 + j m`.
  set q := ((θ / 2 : ℝ≥0) : ℝ) * m
  set j := ⌊(a + q) / m⌋
  set a₀ := -q + j * m
  set a₁ := -q + ((j + 1 : ℤ) : ℝ) * m
  set l := (a - a₀) / m
  have hj₁ := (le_div_iff₀ hm).1 (Int.floor_le ((a + q) / m))
  have hj₂ := (div_lt_iff₀ hm).1 (Int.lt_floor_add_one ((a + q) / m))
  have hl : l ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by simp only [a₀]; linarith) hm.le,
    (div_le_one hm).2 (by simp only [a₀]; linarith)⟩
  have ha : a = (1 - l) * a₀ + l * a₁ := by
    simp only [l, a₀, a₁]
    push_cast
    field_simp
    ring
  -- The families at the orders `a₀` and `a₁` are continuous.
  choose L₀ hL₀ using fun y ↦
    (hPe y).exists_continuousLinearEquiv_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow hm (hA y)
      (h y) (hpos y) (hker y) (hP y) θ a₀
  choose L₁ hL₁ using fun y ↦
    (hPe y).exists_continuousLinearEquiv_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow hm (hA y)
      (h y) (hpos y) (hker y) (hP y) θ a₁
  set D₀ := fun y ↦ (L₀ y : sectionChartSobolevSpace he ψ t ρ hρ b a₀ →L[ℂ]
      sectionChartSobolevSpace he ψ t ρ hρ b (a₀ + θ * m))
  set D₁ := fun y ↦ (L₁ y : sectionChartSobolevSpace he ψ t ρ hρ b a₁ →L[ℂ]
      sectionChartSobolevSpace he ψ t ρ hρ b (a₁ + θ * m))
  exact continuousAt_of_continuousAt_of_continuousAt hm hA h hP hPe θ hl ha
    (by rw [hc']; linear_combination ha)
    (L₀ := D₀) (fun y ↦ hL₀ y) (L₁ := D₁) (fun y ↦ hL₁ y) hL
    (continuousAt_of_eq_neg_half_mul_add_intCast_mul hm hA h hpos hker hP hPe hc hθ j rfl rfl
      (L := D₀) (fun y ↦ hL₀ y) y₀)
    (continuousAt_of_eq_neg_half_mul_add_intCast_mul hm hA h hpos hker hP hPe hc hθ (j + 1) rfl rfl
      (L := D₁) (fun y ↦ hL₁ y) y₀)

include hA h hpos hker hP hPe in
/-- **Continuity of the fractional powers on the Sobolev scale in a parameter.** On a compact
manifold, let `y ↦ P y` be a family of elliptic classical pseudodifferential operators
`Γ(E) → Γ(E)` of order `m > 0` whose extensions `H^r(M; E) → H^{r - m}(M; E)` depend continuously
on `y` in the operator norm for every real `r`, and whose realizations `A y` in `L²(E, μ)` are
self-adjoint with compact resolvent and strictly positive. Let `s ≥ 0` and `r` be real, and let
`L y : H^r(M; E) → H^{r + s m}(M; E)` extend the spectral power `A_y^{-s}` from smooth sections:
if `u` and `v` are smooth and `A_y^{-s} u = v`, then `L y u = v`. Then `L y` depends continuously
on `y` in the operator norm. Such an `L y` exists, is unique and is an isomorphism
(`existsUnique_continuousLinearEquiv_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow` in the
namespace `TauCeti.IsSectionClassicalElliptic`). -/
theorem IsSectionClassicalElliptic.continuous_of_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow
    (hc : ∀ r, Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P y) r
      (r - m)) (s : ℝ≥0) (r : ℝ)
    (L : X → sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ]
      sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m))
    (hL : ∀ y, ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ContMDiffSection.toLp 2 μ v =
          (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y)
            hm.le).negPow (hA y) (h y) s (ContMDiffSection.toLp 2 μ u) →
        L y (toSectionChartSobolevSpace he ψ t ρ hρ b r u) =
          toSectionChartSobolevSpace he ψ t ρ hρ b (r + s * m) v) :
    Continuous L := by
  -- Write `s = k + θ` with `k = ⌊s⌋` and `0 ≤ θ ≤ 1`, so that `L y = A_y^{-θ} ∘ P_y^{-k}`.
  set k := ⌊s⌋₊
  set θ := s - k
  have hθ : θ ≤ 1 := tsub_le_iff_right.2 (by rw [add_comm]; exact (Nat.lt_floor_add_one s).le)
  have hs : θ + k = s := tsub_add_cancel_of_le (Nat.floor_le (by positivity))
  -- `A_y^{-θ}` extends to `H^{r + k m}(M; E) ≃ H^{c}(M; E)` for `c = r + k m + θ m`. The Sobolev
  -- space depends on its order, and `r + k m + θ m` equals `r + s m` only propositionally, so the
  -- target order is a variable `c` that can be substituted.
  have hLθ' (y : X) (c : ℝ) (hc : c = r + k * m + θ * m) :
      ∃ L : sectionChartSobolevSpace he ψ t ρ hρ b (r + k * m) ≃L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b c,
        ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
          ContMDiffSection.toLp 2 μ v =
              (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y)
                hm.le).negPow (hA y) (h y) θ (ContMDiffSection.toLp 2 μ u) →
            L (toSectionChartSobolevSpace he ψ t ρ hρ b (r + k * m) u) =
              toSectionChartSobolevSpace he ψ t ρ hρ b c v := by
    subst hc
    exact (hPe y).exists_continuousLinearEquiv_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow hm
      (hA y) (h y) (hpos y) (hker y) (hP y) θ (r + k * m)
  choose Lθ hLθ using fun y ↦ hLθ' y (r + s * m) (by rw [← hs]; push_cast; ring)
  have hθc : Continuous fun y ↦ (Lθ y : sectionChartSobolevSpace he ψ t ρ hρ b (r + k * m) →L[ℂ]
      sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m)) :=
    continuous_iff_continuousAt.2 fun y₀ ↦ continuousAt_of_le_one hm hA h hpos hker hP hPe hc hθ
      (by rw [← hs]; push_cast; ring) (fun y ↦ hLθ y) y₀
  have hinv (y : X) := (hPe y).isInvertible_sectionChartSobolevExtension_pow (hP y) hm.le (hA y)
    (h y) (hker y) k (p := r + k * m) (q := r) (by ring)
  have hG := (continuous_sectionChartSobolevExtension_pow hψ hρψ hP hc k (r + k * m) r
    (by ring)).clm_inverse hinv
  refine (hθc.clm_comp hG).congr fun y ↦ (LinearMap.rangeClosure_ext _ fun u ↦ ?_)
  -- On a smooth section `u`, `P_y^{-k} u = w₀ = A_y^{-k} u` and `A_y^{-θ} w₀ = A_y^{-s} u`.
  have hPk := pow_mem_sectionClassicalPseudodifferentialOperators (hP y) k
  obtain ⟨w₀, hw₀⟩ := (hPe y).exists_toLp_eq_negPow_sectionChartSobolevRealization_toLp hm (hA y)
    (h y) (hP y) k u
  obtain ⟨w₁, hw₁⟩ := (hPe y).exists_toLp_eq_negPow_sectionChartSobolevRealization_toLp hm (hA y)
    (h y) (hP y) θ w₀
  have hG₀ : (sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P y ^ k) (r + k * m)
      r).inverse (toSectionChartSobolevSpace he ψ t ρ hρ b r u) =
        toSectionChartSobolevSpace he ψ t ρ hρ b (r + k * m) w₀ := by
    rw [(hinv y).inverse_apply_eq, sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem
      hPk hψ hρψ (by linarith) w₀,
      pow_apply_eq_of_contMDiffSectionToLp_eq_negPow_natCast (hP y) hm.le (hA y) (h y)
        (hpos y) (hker y) k hw₀]
  rw [ContinuousLinearMap.comp_apply, hG₀, ContinuousLinearEquiv.coe_coe, hLθ y w₀ w₁ hw₁,
    hL y u w₁ (by rw [hw₁, hw₀, ← mul_apply_eq_comp, ← LinearPMap.negPow_add (hpos y), hs])]

include hA h hpos hker hP hPe in
/-- **Continuity of the positive fractional powers on the Sobolev scale in a parameter.** On a
compact manifold, let `y ↦ P y` be a family of elliptic classical pseudodifferential operators
`Γ(E) → Γ(E)` of order `m > 0` whose extensions `H^r(M; E) → H^{r - m}(M; E)` depend continuously
on `y` in the operator norm for every real `r`, and whose realizations `A y` in `L²(E, μ)` are
self-adjoint with compact resolvent and strictly positive. Let `s ≥ 0` and `r` be real, and let
`L y : H^{r + s m}(M; E) → H^r(M; E)` extend the spectral power `A_y^s` from smooth sections:
if `u` and `v` are smooth and `A_y^s u = v`, then `L y u = v`. Then `L y` depends continuously on
`y` in the operator norm. -/
theorem IsSectionClassicalElliptic.continuous_of_toSectionChartSobolevSpace_eq_of_toLp_eq_posPow
    (hc : ∀ r, Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P y) r
      (r - m)) (s : ℝ≥0) (r : ℝ)
    (L : X → sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m) →L[ℂ]
      sectionChartSobolevSpace he ψ t ρ hρ b r)
    (hL : ∀ y, ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y)
          hm.le).posPow (hA y) (h y) s
          ⟨_, (hA y).toLp_mem_domain_posPow_sectionChartSobolevRealization (h y) (hpos y) (hP y)
            (hker y) s u⟩ = ContMDiffSection.toLp 2 μ v →
        L y (toSectionChartSobolevSpace he ψ t ρ hρ b (r + s * m) u) =
          toSectionChartSobolevSpace he ψ t ρ hρ b r v) :
    Continuous L := by
  -- `L y` is the inverse of the isomorphism `N y` extending `A_y^{-s}`, which is continuous in `y`.
  choose N hN _ using fun y ↦
    (hPe y).existsUnique_continuousLinearEquiv_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow hm
      (hA y) (h y) (hpos y) (hker y) (hP y) s r
  have hNc := continuous_of_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow hm hA h hpos hker hP
    hPe hc s r (fun y ↦ (N y).toContinuousLinearMap) fun y ↦ (hN y).1
  refine (hNc.clm_inverse fun y ↦ ContinuousLinearMap.isInvertible_equiv).congr fun y ↦
    LinearMap.rangeClosure_ext _ fun u ↦ ?_
  obtain ⟨v, hv⟩ := (hPe y).exists_toLp_eq_posPow_sectionChartSobolevRealization_toLp hm (hA y)
    (h y) (hpos y) (hker y) (hP y) s u
  rw [ContinuousLinearMap.inverse_equiv, hL y u v hv.symm]
  exact (hN y).2 u v hv.symm

include hP hPe in
/-- **The powers of a continuous family of elliptic operators, on the Sobolev scale.** On a compact
manifold, let `y ↦ P y` be a family of elliptic classical pseudodifferential operators
`Γ(E) → Γ(E)` of order `m > 0` whose extensions `H^r(M; E) → H^{r - m}(M; E)` depend continuously
on `y` in the operator norm for every real `r`, and whose realizations `A y` in `L²(E, μ)` are
self-adjoint with compact resolvent and strictly positive. For all real `s ≥ 0` and `r` there are
isomorphisms `L y : H^r(M; E) ≃ H^{r + s m}(M; E)` that extend the spectral powers `A_y^{-s}` from
smooth sections and whose inverses extend `A_y^s`, and both `L y` and `(L y)⁻¹` depend continuously
on `y` in the operator norm. -/
theorem IsSectionClassicalElliptic.exists_continuous_negPow_posPow
    (hc : ∀ r, Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P y) r
      (r - m)) (s : ℝ≥0) (r : ℝ) :
    ∃ L : X → sectionChartSobolevSpace he ψ t ρ hρ b r ≃L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m),
      (∀ y, ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
        ContMDiffSection.toLp 2 μ v =
            (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y)
              hm.le).negPow (hA y) (h y) s (ContMDiffSection.toLp 2 μ u) →
          L y (toSectionChartSobolevSpace he ψ t ρ hρ b r u) =
            toSectionChartSobolevSpace he ψ t ρ hρ b (r + s * m) v) ∧
      (∀ y, ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y)
            hm.le).posPow (hA y) (h y) s
            ⟨_, (hA y).toLp_mem_domain_posPow_sectionChartSobolevRealization (h y) (hpos y) (hP y)
              (hker y) s u⟩ = ContMDiffSection.toLp 2 μ v →
          (L y).symm (toSectionChartSobolevSpace he ψ t ρ hρ b (r + s * m) u) =
            toSectionChartSobolevSpace he ψ t ρ hρ b r v) ∧
      Continuous (fun y ↦ (L y : sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m))) ∧
      Continuous fun y ↦ ((L y).symm : sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m) →L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b r) := by
  choose L hL _ using fun y ↦
    (hPe y).existsUnique_continuousLinearEquiv_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow hm
      (hA y) (h y) (hpos y) (hker y) (hP y) s r
  exact ⟨L, fun y ↦ (hL y).1, fun y ↦ (hL y).2,
    continuous_of_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow hm hA h hpos hker hP hPe hc s
      r _ fun y ↦ (hL y).1,
    continuous_of_toSectionChartSobolevSpace_eq_of_toLp_eq_posPow hm hA h hpos hker hP hPe hc s
      r _ fun y ↦ (hL y).2⟩

end SobolevScale

end TauCeti
