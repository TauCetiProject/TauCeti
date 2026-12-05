/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power
import TauCeti.Analysis.InnerProductSpace.LinearPMap.ContinuousFamily
import TauCeti.Analysis.Normed.Module.ContinuousInverse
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
* **Relative comparison.** Let `m > 0`, let `P y₀` be elliptic with strictly positive `A y₀`, and
  let the extensions `H^{m/2}(M; E) → H^{m/2 - m}(M; E)` of the `P y` be continuous at `y₀`. This
  gives more than continuity in `L²(E, μ)`: for every `δ > 0`, the quadratic forms
  `q_y(x) = re ⟪P y x, x⟫` on `H^m(M; E)` satisfy `|q_y - q_{y₀}| ≤ δ q_{y₀}` for `y` near `y₀`
  (`TauCeti.IsSectionClassicalElliptic.eventually_abs_re_inner_sub_le`). If moreover every `A y`
  is self-adjoint with compact resolvent, then `A y` is strictly positive for `y` near `y₀`, and
  for `0 ≤ θ ≤ 1` and every `ε > 0`, for `y` near `y₀`
  `(1 - ε) A_{y₀}^{-θ} ≤ A_y^{-θ} ≤ (1 + ε) A_{y₀}^{-θ}` as positive operators
  (`TauCeti.IsSectionClassicalElliptic.eventually_smul_negPow_le_and_negPow_le_smul`), so the
  quadratic forms of the fractional powers `A_y^{-θ}` are continuous at `y₀` relative to the norm
  of `H^{-θ m / 2}(M; E)`
  (`TauCeti.IsSectionClassicalElliptic.exists_eventually_abs_re_inner_negPow_sub_le`).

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

The continuity of the fractional powers `(A y)^{-s} : H^r(M; E) → H^{r + s m}(M; E)` in the
operator norm for non-integer `s`, and families in which the density `μ` or the Hermitian metric
of `E` vary with `y`, are not treated here.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Chapter IV, §2 (continuity of the
  resolvent in the operator for a fixed domain).
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §10 (powers of an elliptic operator).
* E. Heinz, *Beiträge zur Störungstheorie der Spektralzerlegung*, Math. Ann. **123** (1951),
  415–438 (the Löwner–Heinz inequality).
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

omit hm in
/-- The scalars of the relative comparison: for `0 < δ ≤ 1 / 2`, `δ ≤ ε / 2` and `θ ≤ 1`,
`1 - ε ≤ (1 + δ)⁻¹ ^ θ` and `((1 - δ) ^ θ)⁻¹ ≤ 1 + ε`. -/
private theorem one_sub_le_inv_rpow_and_inv_rpow_le {δ ε θ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hδε : δ ≤ ε / 2) (hθ : θ ≤ 1) :
    1 - ε ≤ (1 + δ)⁻¹ ^ θ ∧ ((1 - δ) ^ θ)⁻¹ ≤ 1 + ε := by
  have hδ1 : 0 < 1 - δ := by linarith
  constructor
  · calc 1 - ε ≤ (1 + δ)⁻¹ := by
          rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
          nlinarith
      _ = (1 + δ)⁻¹ ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (by positivity)
          (inv_le_one_of_one_le₀ (by linarith)) hθ
  · calc ((1 - δ) ^ θ)⁻¹ ≤ (1 - δ)⁻¹ := by
          refine inv_anti₀ hδ1 ?_
          calc 1 - δ = (1 - δ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hδ1 (by linarith) hθ
      _ ≤ 1 + ε := by
          rw [inv_eq_one_div, div_le_iff₀ hδ1]
          nlinarith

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
`P y` continuous in `y` at `y₀` in the operator norm. Then `A y` is strictly positive for `y` near
`y₀`, and for `0 ≤ θ ≤ 1` and every `ε > 0`, for all `y` near `y₀`,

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
  obtain ⟨hk₁, hk₂⟩ := one_sub_le_inv_rpow_and_inv_rpow_le hδ (min_le_right _ _) (min_le_left _ _)
    (θ := θ) (mod_cast hθ)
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

end TauCeti
