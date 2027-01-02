/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Solution.SupportLimit
public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Solution.ZeroChargeLimit
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.LimitCycle
import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Solution.PositiveLimit
import TauCeti.Geometry.Manifold.Current.Positive.Basic
import TauCeti.Geometry.Manifold.PartitionOfUnity.Separated
import TauCeti.Topology.MetricSpace.Closeds
import TauCeti.Topology.MetricSpace.SetConvergence
import TauCeti.Topology.VectorBundle.ZeroSection

/-!
# Limits of large-parameter solutions constrained at marked points

On a closed symplectic four-manifold `(M, ω)` with a compatible almost complex structure `j`, take
solutions `(χ, θ)` of the Seiberg–Witten equations perturbed by `r ω`, with bounded forcing
(`TauCeti.SeibergWitten.IsLargeParameterSolution`). Their components on the canonical line are
sections `α` of a Hermitian line `L` (`TauCeti.SeibergWitten.IsCanonicalLineInclusion`). In Taubes's
comparison of the Seiberg–Witten invariants with counts of curves, the solutions are constrained by
the vanishing of `α` at marked points `y p`, and the curves are required to pass through these
points. After a small perturbation of the constraint `α` is only small at the `y p`. This file
proves that the constraint passes to the limit `r → ∞`, already under the bound `|α (y p)|² ≤ s`
with a fixed `s < 1`.

* **Support.** If the zero sets of solutions with `r → ∞` converge to `Z₀`, and `|α|² ≤ s` at points
  converging to `x`, then `x ∈ Z₀`, since the sets `{|α|² ≤ s}` have the same limit as the zero
  sets. So the support of the limit current contains the marked points.
* **Uniformity.** Compactness gives a statement about single solutions: for `r` large, a solution
  constrained at the marked points is close to a closed positive current whose support contains
  them, both as a curvature current on given test forms and in its zero set. The threshold for `r`
  does not depend on the solution, and no transversality of the zeros or of the constraint is used.
* **Number of points.** The limit current takes a value at least `a σ²` on a cutoff of `ω` near each
  point of its support, for `σ ≤ σ₀`. Cutoffs about separated points add up to at most one, and a
  positive current is superadditive over them. So for `0 < σ ≤ σ₀`, and for `r` large depending on
  `s` and `σ`, the degree of `L` is at least `N a σ²` if `|α|² ≤ s` at `N` points with pairwise
  distances at least `8 σ`.
* **Curves.** If the support of the limit current lies in a finite disjoint union of embedded
  `j`-holomorphic curves, and the limit charges are positive on `j`-holomorphic discs, then the
  support is the union of a configuration of embedded curves in the class Poincaré dual to `c₁(L)`
  which pass through the marked points. These configurations are the ones over which
  `TauCeti.SmoothAlmostComplexStructure.taubesCount` runs. The two hypotheses are not proved here.

## Main results

* `TauCeti.SeibergWitten.`
  `mem_of_tendsto_of_frequently_norm_sq_le_of_isLargeParameterSolution`: limits of points where `α`
  stays small lie on the limit of the zero sets.
* `TauCeti.SeibergWitten.exists_forall_exists_isPositive_dsupport_of_isLargeParameterSolution`: the
  uniform approximation of constrained solutions by closed positive currents.
* `TauCeti.SeibergWitten.exists_forall_card_mul_sq_le_of_isLargeParameterSolution`: for
  small radii `σ`, and `r` large depending on `σ` and the bound `s` on `|α|²`, the degree bounds the
  number of `8 σ`-separated points where `α` is small.
* `TauCeti.SeibergWitten.`
  `exists_strictMono_exists_mem_pointConfigurations_of_isLargeParameterSolution`: the limit cycle of
  a sequence of constrained solutions is a configuration of curves through the marked points.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Theorem 1.3 (for the closed sets `Ω_i` taken to be points)
  and Section 5.
-/

public section

noncomputable section

open Bundle CliffordAlgebra Filter Function Module MeasureTheory Metric TauCeti.Manifold
  CovariantDerivative Set TopologicalSpace Topology
open scoped Complex.UnitDisc ContDiff InnerProductSpace Manifold NNReal Real RealInnerProductSpace

namespace TauCeti.SeibergWitten

section General

attribute [local instance] finiteDimensional_of_finrank_four

-- The Riemannian volume is defined for a continuous metric, which the smooth one is.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Fact (finrank ℝ U = 4)]
  {Q : QuadraticForm ℝ U} (o : Orientation ℝ U (Fin 4))
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V x} {J P : Π x : M, V x →L[ℝ] V x}
  {cov : _root_.CovariantDerivative I F V}
  {j : SmoothAlmostComplexStructure I M} {oM : Manifold.Orientation I M (Fin (2 + 2))}
  [CompactSpace M] [I.Boundaryless] [IsRiemannianManifold I M] [ContMDiffCovariantDerivative cov ∞]
  -- The reference connection, and the frames in which the Clifford module is read.
  (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hcov : cov.IsMetricCompatible)
  (hcomp : ∀ x, cov.IsCliffordCompatibleAt (leviCivitaConnection I M) c x)
  (hcd : ∀ {x : M} {Y : Π y : M, TangentSpace I y} {s : Π y : M, V y}, MDiffAt (T% Y) x →
    MDiffAt (T% s) x → MDiffAt (T% (fun y ↦ c y (Y y) (s y))) x)
  (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)))
  (hJp : ∀ x, cov.hom cov J x = 0) {τ : Π x : M, TangentSpace I x ≃ₗᵢ[ℝ] U}
  (hτo : ∀ x, Orientation.map (Fin (2 + 2)) (τ x).toLinearEquiv (oM.orientationAt x) = o)
  {κ : Π x : M, V x ≃ₗᵢ[ℝ] W} (hκc : ∀ x v s, κ x (c x v s) = ρ (ι Q (τ x v)) (κ x s))
  (hκJ : ∀ x s, κ x (J x s) = Complex.I • κ x s)
  -- The projection to the canonical line.
  (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (P x)))
  (hPadj : ∀ x u v, ⟪P x u, v⟫_ℝ = ⟪u, P x v⟫_ℝ) (hPP : ∀ x s, P x (P x s) = P x s)
  (hPJ : ∀ x, (P x).comp (J x) = (J x).comp (P x))
  -- The symplectic form, read in the frames.
  (hjo : j.IsCompatibleOrientation oM) (hω : (j.kahlerTwoForm hjo.inner_apply_apply).IsClosed)
  {Ω : M → ⋀[ℝ]^2 U}
  (hΩω : ∀ x u w, ⟪Ω x, exteriorPower.ιMulti ℝ 2 ![τ x u, τ x w]⟫_ℝ =
    (j.kahlerTwoForm hjo.inner_apply_apply).val x ![u, w])
  (hPκ : ∀ x (s : V x) (ψ : positiveHalfSpinors o ρ), κ x s = ψ →
    κ x (P x s) = cliffordProjection o ρ (Ω x) ψ)

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {L : M → Type*} [TopologicalSpace (TotalSpace F' L)]
  [∀ x, NormedAddCommGroup (L x)] [∀ x, InnerProductSpace ℝ (L x)]
  [FiberBundle F' L] [VectorBundle ℝ F' L] [ContMDiffVectorBundle ∞ F' L I]
  [IsContMDiffRiemannianBundle I ∞ F' L]
  {JL : Π x : M, L x →L[ℝ] L x} {ν : Π x : M, L x →L[ℝ] V x}
  {covL : _root_.CovariantDerivative I F' L}
  -- The Hermitian line whose tensor product with the canonical line is `P V`.
  (hL : covL.IsHermitianLine JL) (hν : IsCanonicalLineInclusion o ρ cov covL J P JL κ ν)

include hQ hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hω hΩω hPκ hL hν

variable [ContMDiffCovariantDerivative covL ∞]

/-! ### Marked points lie on the limit of the zero sets -/

/-- **Limits of points where the canonical component stays small lie on the limit of the zeros.** On
a closed symplectic four-manifold with a compatible metric, take solutions with forcing bounded by
`Λ` along a filter with `r → ∞`, and let the zero sets of their canonical components `α n` converge
to `Z₀` in the sense of Kuratowski. If `y n → x`, and `|α n (y n)|² ≤ s` frequently, for some
`s < 1`, then `x ∈ Z₀`. For a constant sequence `y` this applies to solutions constrained to have
`α n` small at a marked point. -/
theorem mem_of_tendsto_of_frequently_norm_sq_le_of_isLargeParameterSolution {Λ s : ℝ} (hΛ : 0 ≤ Λ)
    (hs : s < 1) {ι : Type*} {l : Filter ι} {r : ι → ℝ} (hr : Tendsto r l atTop)
    {θ : ι → SmoothForm I M ℝ 1} {η : ι → SmoothForm I M ℝ 2} {χ : ι → Π y : M, V y}
    (h : ∀ n, IsLargeParameterSolution o ρ oM cov c J κ
      (j.kahlerTwoForm hjo.inner_apply_apply) (r n) Λ (θ n) (η n) (χ n))
    {α : ι → Π y : M, L y} (hα : ∀ n, CMDiff ∞ (T% (α n)))
    (hαχ : ∀ n y, ν y (α n y) = P y (χ n y)) {Z₀ : Set M}
    (hZ : IsKuratowskiLimit l (fun n ↦ {x | α n x = 0}) Z₀) {y : ι → M} {x : M}
    (hy : Tendsto y l (𝓝 x)) (hys : ∃ᶠ n in l, ‖α n (y n)‖ ^ 2 ≤ s) : x ∈ Z₀ := by
  have hs₀ : 0 ≤ s := by
    obtain ⟨n, hn⟩ := hys.exists
    exact (sq_nonneg _).trans hn
  have : (l ⊓ 𝓟 {n | ‖α n (y n)‖ ^ 2 ≤ s}).NeBot := frequently_mem_iff_neBot.1 hys
  have hmem : ∀ᶠ n in l ⊓ 𝓟 {n | ‖α n (y n)‖ ^ 2 ≤ s}, y n ∈ {x | ‖α n x‖ ^ 2 ≤ s} :=
    eventually_inf_principal.2 (.of_forall fun _ hn ↦ hn)
  exact ((isKuratowskiLimit_setOf_norm_sq_le_of_isLargeParameterSolution o hQ hρ h₂ hcov hcomp hcd
    hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν hΛ hs₀ hs hr h hα hαχ hZ).comp
      (tendsto_id.mono_left inf_le_left)).mem_of_tendsto hmem
    (hy.mono_left inf_le_left)

/-! ### Uniform extraction of the limit current -/

/-- A sequence of solutions with `r → ∞` has a subsequence whose curvature currents converge to a
closed positive current `T`, such that the sets `{|α|² ≤ σ}` with `0 ≤ σ < 1`, and so the zero sets,
converge to the support of `T`, and such that this support contains every point where `|α n|² ≤ s`
for all `n`. -/
private theorem exists_strictMono_isKuratowskiLimit_dsupport_and_mem_dsupport {Λ s : ℝ}
    (hΛ : 0 ≤ Λ) (hs : s < 1) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {θ : ℕ → SmoothForm I M ℝ 1} {η : ℕ → SmoothForm I M ℝ 2} {χ : ℕ → Π y : M, V y}
    (h : ∀ n, IsLargeParameterSolution o ρ oM cov c J κ
      (j.kahlerTwoForm hjo.inner_apply_apply) (r n) Λ (θ n) (η n) (χ n))
    {α : ℕ → Π y : M, L y} (hα : ∀ n, CMDiff ∞ (T% (α n)))
    (hαχ : ∀ n y, ν y (α n y) = P y (χ n y)) :
    haveI := fun n ↦ contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (inferInstance : ContMDiffCovariantDerivative covL ∞) (θ n) hL.contMDiff
    ∃ (φ : ℕ → ℕ) (T : Current I M 2), StrictMono φ ∧
      (∀ ζ, Tendsto (fun n ↦ ((2 * π)⁻¹ • oM.formCurrent
        (-(covL.addOneForm (smulRightOneForm (θ (φ n)) JL)).lineCurvatureForm JL)) ζ)
          atTop (𝓝 (T ζ))) ∧
      Current.boundaryCLM T = 0 ∧ Current.IsPositive j T ∧
      (∀ σ, 0 ≤ σ → σ < 1 →
        IsKuratowskiLimit atTop (fun n ↦ {x | ‖α (φ n) x‖ ^ 2 ≤ σ}) (BundleTest.dsupport T)) ∧
      IsKuratowskiLimit atTop (fun n ↦ {x | α (φ n) x = 0}) (BundleTest.dsupport T) ∧
      ∀ x, (∀ n, ‖α n x‖ ^ 2 ≤ s) → x ∈ BundleTest.dsupport T := by
  obtain ⟨φ, T, hφ, hlim, hT₀, hT₁, hZ⟩ :=
    exists_strictMono_isKuratowskiLimit_dsupport_of_isLargeParameterSolution o hQ hρ h₂ hcov hcomp
      hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν hΛ hr h hα hαχ
  have hZ₀ : IsKuratowskiLimit atTop (fun n ↦ {x | α (φ n) x = 0}) (BundleTest.dsupport T) := by
    simpa [sq_nonpos_iff] using hZ 0 le_rfl one_pos
  refine ⟨φ, T, hφ, hlim, hT₀, hT₁, hZ, hZ₀, fun x hx ↦ ?_⟩
  exact mem_of_tendsto_of_frequently_norm_sq_le_of_isLargeParameterSolution o hQ hρ h₂ hcov hcomp
    hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν hΛ hs (hr.comp hφ.tendsto_atTop)
    (fun n ↦ h (φ n)) (fun n ↦ hα (φ n)) (fun n ↦ hαχ (φ n)) hZ₀ tendsto_const_nhds
    (Eventually.of_forall fun n ↦ hx (φ n)).frequently

variable [MeasurableSpace M] [BorelSpace M]

/-- **Uniform approximation of solutions by closed positive currents through marked points.** On a
closed symplectic four-manifold `(M, ω)` with a compatible almost complex structure `j`, for every
`Λ ≥ 0` there are `a > 0`, `σ₀ > 0` and `C` with the following property. Fix a bound `s < 1`, a
tolerance `ε > 0`, finitely many test forms and a set `Y` of marked points. Every solution with
forcing bounded by `Λ`, at a parameter `r ≥ r₀`, whose canonical component `α` satisfies
`|α|² ≤ s` at all marked points, has a closed positive current `T` such that

* the support of `T` contains every marked point;
* `T(ω) = -(2π)⁻¹ ∫ f ∧ ω` for the curvature form `f` of the line `L`, and the mass of `T` is at
  most `C T(ω)`;
* `T (f ω) ≥ a σ²` for the cutoffs `f` of the ball of radius `2 σ` about a point of the support of
  `T`, if `σ ≤ σ₀`;
* the curvature current `ζ ↦ ∫ (i F_a / 2π) ∧ ζ` is within `ε` of `T` on the given test forms;
* `{|α|² ≤ s}` lies in the `ε`-neighbourhood of the support of `T`, which lies in the
  `ε`-neighbourhood of the zeros of `α`.

The threshold `r₀` depends on `s`, `ε`, the test forms and the marked points, but not on the
solution, and no regularity of the zero set is assumed. -/
theorem exists_forall_exists_isPositive_dsupport_of_isLargeParameterSolution {Λ : ℝ}
    (hΛ : 0 ≤ Λ) :
    ∃ a > 0, ∃ σ₀ > 0, ∃ C : ℝ≥0, ∀ {s ε : ℝ}, s < 1 → 0 < ε → ∀ (Ξ : Finset (TestForm I M 2))
      (Y : Set M), ∃ r₀ : ℝ, ∀ r, r₀ ≤ r → ∀ {θ : SmoothForm I M ℝ 1}
      {η : SmoothForm I M ℝ 2} {χ : Π y : M, V y}, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) r Λ θ η χ →
      ∀ {α : Π y : M, L y}, CMDiff ∞ (T% α) → (∀ y, ν y (α y) = P y (χ y)) →
      (∀ x ∈ Y, ‖α x‖ ^ 2 ≤ s) →
      haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
        (inferInstance : ContMDiffCovariantDerivative covL ∞) θ hL.contMDiff
      letI ω₀ : TestForm I M 2 := TestForm.ofSmoothForm (j.kahlerTwoForm hjo.inner_apply_apply)
        (isClosed_tsupport _).isCompact
      ∃ T : Current I M 2, Current.boundaryCLM T = 0 ∧ Current.IsPositive j T ∧
        Y ⊆ BundleTest.dsupport T ∧
        T ω₀ = -((2 * π)⁻¹ * integralTopForm oM
          ((covL.lineCurvatureForm JL).wedge (j.kahlerTwoForm hjo.inner_apply_apply).val)) ∧
        Current.mass T ≤ C * ENNReal.ofReal (T ω₀) ∧
        (∀ x ∈ BundleTest.dsupport T, ∀ σ, 0 < σ → σ ≤ σ₀ → ∀ {f : C^∞⟮I, M; ℝ⟯},
          (∀ y, f y ∈ Icc (0 : ℝ) 1) → EqOn f 1 (closedBall x (2 * σ)) →
          EqOn f 0 (closedBall x (3 * σ))ᶜ → a * σ ^ 2 ≤ T (BundleTest.smulLeftCLM f ω₀)) ∧
        (∀ ζ ∈ Ξ, |((2 * π)⁻¹ • oM.formCurrent
          (-(covL.addOneForm (smulRightOneForm θ JL)).lineCurvatureForm JL)) ζ - T ζ| < ε) ∧
        {x | ‖α x‖ ^ 2 ≤ s} ⊆ thickening ε (BundleTest.dsupport T) ∧
        BundleTest.dsupport T ⊆ thickening ε {x | α x = 0} := by
  obtain ⟨a, ha, σ₀, hσ₀, hlow⟩ :=
    exists_forall_mul_sq_le_apply_smulLeftCLM_of_mapClusterPt_formCurrent_lineCurvatureForm o hQ hρ
      h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν hΛ
  obtain ⟨C, hC⟩ := exists_forall_isPositive_of_mapClusterPt_formCurrent_lineCurvatureForm o hQ
    hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν
  refine ⟨a, ha, σ₀, hσ₀, C, fun {s ε} hs hε Ξ Y ↦ ?_⟩
  -- Otherwise there are counterexamples at parameters `r n ≥ n`, and a subsequence converges.
  by_contra! H
  choose r hr θ η χ h α hα hαχ hy hT using fun n : ℕ ↦ H n
  have hr' : Tendsto r atTop atTop := tendsto_atTop_mono hr tendsto_natCast_atTop_atTop
  obtain ⟨φ, T, hφ, hlim, hT₀, hT₁, hZ, hZ₀, hmem⟩ :=
    exists_strictMono_isKuratowskiLimit_dsupport_and_mem_dsupport o hQ hρ h₂ hcov hcomp
      hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν hΛ hs hr' h hα hαχ
  have hrφ := hr'.comp hφ.tendsto_atTop
  have hTc := (tendsto_pi_nhds.2 hlim).mapClusterPt
  obtain ⟨-, -, hTω, hTm⟩ := hC hΛ hrφ (fun n ↦ h (φ n)) hTc
  -- The sublevel sets are eventually close to the support of `T`, and conversely.
  have hsub : ∀ᶠ n in atTop, {x | ‖α (φ n) x‖ ^ 2 ≤ s} ⊆ thickening ε (BundleTest.dsupport T) := by
    rcases lt_or_ge s 0 with hs₀ | hs₀
    · exact .of_forall fun n x hx ↦ absurd ((sq_nonneg _).trans hx) hs₀.not_ge
    obtain ⟨U, hU, hUZ⟩ := (hZ s hs₀ hs).exists_mem_nhdsSet_eventually_disjoint
      (K := (thickening ε (BundleTest.dsupport T))ᶜ) isOpen_thickening.isClosed_compl.isCompact
      (disjoint_compl_left_iff_subset.2 (self_subset_thickening hε _))
    filter_upwards [hUZ] with n hn
    exact disjoint_compl_right_iff_subset.1 (hn.mono_right (subset_of_mem_nhdsSet hU))
  have hsup : ∀ᶠ n in atTop, BundleTest.dsupport T ⊆ thickening ε {x | α (φ n) x = 0} :=
    (BundleTest.isClosed_dsupport T).isCompact.totallyBounded
      |>.eventually_subset_thickening_of_subset_innerLimit
        (isKuratowskiLimit_iff_outerLimit_subset_and_subset_innerLimit.1 hZ₀).2 hε
  have hζ : ∀ᶠ n in atTop, ∀ ζ ∈ Ξ, |_ - T ζ| < ε := (Finset.eventually_all Ξ).2 fun ζ _ ↦
    (Metric.tendsto_nhds.1 (hlim ζ) ε hε).mono fun n hn ↦ by rwa [Real.dist_eq] at hn
  obtain ⟨n, hn₁, hn₂, hn₃⟩ := (hsub.and (hsup.and hζ)).exists
  exact hT (φ n) T hT₀ hT₁ (fun x hx ↦ hmem x fun n ↦ hy n x hx) hTω (hTω ▸ hTm)
    (fun x hx σ hσ hσ' f ↦ hlow hrφ (fun n ↦ h (φ n)) (fun n ↦ hαχ (φ n)) hZ₀ hTc x hx σ hσ hσ')
    hn₃ hn₁ hn₂

/-- **Separated points where the canonical component is small bound the degree from below.** On a
closed symplectic four-manifold `(M, ω)` with a compatible almost complex structure, for every
`Λ ≥ 0` there are `a > 0` and `σ₀ > 0` with the following property. Let `s < 1` and `0 < σ ≤ σ₀`.
For every solution with forcing bounded by `Λ` at a parameter `r ≥ r₀(s, σ)`, with canonical
component `α`, a set of `N` points at pairwise distance at least `8 σ` where `|α|² ≤ s` satisfies
`N a σ² ≤ -(2π)⁻¹ ∫ f ∧ ω`, where `f` is the curvature form of the line `L`.

So solutions with `α` small at a single point exist at large parameters only if `L` has positive
degree, and the degree bounds the number of separated points. -/
theorem exists_forall_card_mul_sq_le_of_isLargeParameterSolution {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ a > 0, ∃ σ₀ > 0, ∀ {s σ : ℝ}, s < 1 → 0 < σ → σ ≤ σ₀ → ∃ r₀ : ℝ, ∀ r, r₀ ≤ r →
      ∀ {θ : SmoothForm I M ℝ 1} {η : SmoothForm I M ℝ 2} {χ : Π y : M, V y},
      IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) r Λ θ η χ →
      ∀ {α : Π y : M, L y}, CMDiff ∞ (T% α) → (∀ y, ν y (α y) = P y (χ y)) →
      ∀ S : Finset M, (S : Set M).Pairwise (fun x y ↦ 8 * σ ≤ dist x y) →
        (∀ x ∈ S, ‖α x‖ ^ 2 ≤ s) →
        S.card * (a * σ ^ 2) ≤ -((2 * π)⁻¹ * integralTopForm oM
          ((covL.lineCurvatureForm JL).wedge (j.kahlerTwoForm hjo.inner_apply_apply).val)) := by
  obtain ⟨a, ha, σ₀, hσ₀, _, hT⟩ :=
    exists_forall_exists_isPositive_dsupport_of_isLargeParameterSolution o hQ hρ h₂ hcov hcomp hcd
      hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν hΛ
  refine ⟨a, ha, σ₀, hσ₀, fun {s σ} hs hσ hσσ₀ ↦ ?_⟩
  obtain ⟨r₀, hr₀⟩ := hT hs hσ ∅ ∅
  refine ⟨r₀, fun r hr {θ η χ} h {α} hα hαχ S hS hSα ↦ ?_⟩
  obtain ⟨T, -, hpos, -, hTω, -, hlow, -, hsub, -⟩ := hr₀ r hr h hα hαχ nofun
  -- Each point of `S` lies within `σ` of a point of the support of `T`.
  choose! z hzT hz using fun x (hx : x ∈ S) ↦ mem_thickening_iff.1 (hsub (hSα x hx))
  obtain ⟨f, hf, hf₁, hf₀, hfS⟩ := exists_contMDiffMap_cutoffs_sum_le_one_of_pairwise_le_dist I
    (n := ⊤) (r := 2 * σ) (R := 3 * σ) (by linarith) S (z := z) fun x hx y hy hxy ↦ by
      linarith [hS hx hy hxy, hz x hx, hz y hy, dist_triangle4_right x y (z x) (z y)]
  rw [← hTω, ← nsmul_eq_mul, ← Finset.sum_const]
  refine (Finset.sum_le_sum fun x hx ↦
    hlow (z x) (hzT x hx) σ hσ hσσ₀ (hf x) (hf₁ x)
      ((hf₀ x).mono (compl_subset_compl.2 ball_subset_closedBall))).trans
    (hpos.sum_apply_smulLeftCLM_le S hfS fun x v ↦ ?_)
  rw [TestForm.coe_formEquiv_ofSmoothForm, j.kahlerTwoForm_apply_two]
  exact real_inner_self_nonneg

end General

section Cycle

/-! ### The limit cycle through the marked points -/

attribute [local instance] finiteDimensional_of_finrank_four

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Fact (finrank ℝ U = 4)]
  {Q : QuadraticForm ℝ U} (o : Orientation ℝ U (Fin 4))
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [MetricSpace M] [ChartedSpace E M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V x} {J P : Π x : M, V x →L[ℝ] V x}
  {cov : _root_.CovariantDerivative I F V}
  {j : SmoothAlmostComplexStructure I M} {oM : Manifold.Orientation I M (Fin (2 + 2))}
  [CompactSpace M] [I.Boundaryless] [IsRiemannianManifold I M] [ContMDiffCovariantDerivative cov ∞]
  -- The reference connection, and the frames in which the Clifford module is read.
  (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hcov : cov.IsMetricCompatible)
  (hcomp : ∀ x, cov.IsCliffordCompatibleAt (leviCivitaConnection I M) c x)
  (hcd : ∀ {x : M} {Y : Π y : M, TangentSpace I y} {s : Π y : M, V y}, MDiffAt (T% Y) x →
    MDiffAt (T% s) x → MDiffAt (T% (fun y ↦ c y (Y y) (s y))) x)
  (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)))
  (hJp : ∀ x, cov.hom cov J x = 0) {τ : Π x : M, TangentSpace I x ≃ₗᵢ[ℝ] U}
  (hτo : ∀ x, Orientation.map (Fin (2 + 2)) (τ x).toLinearEquiv (oM.orientationAt x) = o)
  {κ : Π x : M, V x ≃ₗᵢ[ℝ] W} (hκc : ∀ x v s, κ x (c x v s) = ρ (ι Q (τ x v)) (κ x s))
  (hκJ : ∀ x s, κ x (J x s) = Complex.I • κ x s)
  -- The projection to the canonical line.
  (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (P x)))
  (hPadj : ∀ x u v, ⟪P x u, v⟫_ℝ = ⟪u, P x v⟫_ℝ) (hPP : ∀ x s, P x (P x s) = P x s)
  (hPJ : ∀ x, (P x).comp (J x) = (J x).comp (P x))
  -- The symplectic form, read in the frames.
  (hjo : j.IsCompatibleOrientation oM) (hω : (j.kahlerTwoForm hjo.inner_apply_apply).IsClosed)
  {Ω : M → ⋀[ℝ]^2 U}
  (hΩω : ∀ x u w, ⟪Ω x, exteriorPower.ιMulti ℝ 2 ![τ x u, τ x w]⟫_ℝ =
    (j.kahlerTwoForm hjo.inner_apply_apply).val x ![u, w])
  (hPκ : ∀ x (s : V x) (ψ : positiveHalfSpinors o ρ), κ x s = ψ →
    κ x (P x s) = cliffordProjection o ρ (Ω x) ψ)
  {L : M → Type} [TopologicalSpace (TotalSpace ℂ L)]
  [∀ x, NormedAddCommGroup (L x)] [∀ x, InnerProductSpace ℝ (L x)] [∀ x, Module ℂ (L x)]
  [∀ x, IsScalarTower ℝ ℂ (L x)] [∀ x, ContinuousSMul ℂ (L x)]
  [FiberBundle ℂ L] [VectorBundle ℝ ℂ L] [VectorBundle ℂ ℂ L] [ContMDiffVectorBundle ∞ ℂ L I]
  [IsContMDiffRiemannianBundle I ∞ ℂ L]
  {JL : Π x : M, L x →L[ℝ] L x} {ν : Π x : M, L x →L[ℝ] V x}
  {covL : _root_.CovariantDerivative I ℂ L} [ContMDiffCovariantDerivative covL ∞]
  -- The complex line whose tensor product with the canonical line is `P V`.
  (hL : covL.IsHermitianLine JL) (hJL : ∀ x a, JL x a = Complex.I • a)
  (hν : IsCanonicalLineInclusion o ρ cov covL J P JL κ ν) [MeasurableSpace M] [BorelSpace M]

include hQ hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hω hΩω hPκ hL hJL hν

/-- **Limits of solutions constrained at marked points.** Let `(M, ω)` be a closed symplectic
four-manifold with a compatible almost complex structure `j`, and let `y p` be finitely many marked
points. Take a sequence of solutions with forcing bounded by `Λ` and `r → ∞`, and the sections `α n`
of the Hermitian line `L` with `ν α = P χ`. Suppose that `|α n (y p)|² ≤ s` at all marked points,
for some `s < 1`. Then there are a subsequence and a closed positive current `T`, whose support
contains every marked point, such that

* the currents `ζ ↦ ∫ (i F_a / 2π) ∧ ζ` converge to `T` on every test form;
* the zero sets of the `α n` converge to the support of `T` in the sense of Kuratowski, and the
  `α n` are a section zero-charge limit with this support;
* if the support of `T` lies in a finite disjoint union of embedded `j`-holomorphic curves, and the
  limit charges are positive on the nonconstant `j`-holomorphic discs which meet it in a compact
  set, then it is the union of the curves of a configuration in the class Poincaré dual to `c₁(L)`
  whose curves pass through all the marked points.

The configurations in the last item are those over which Taubes's count of embedded curves through
the marked points runs (`TauCeti.SmoothAlmostComplexStructure.taubesCount`). The two hypotheses of
that item, on the structure of the support and on the limit charges, are not proved here. -/
theorem exists_strictMono_exists_mem_pointConfigurations_of_isLargeParameterSolution {Λ s : ℝ}
    (hΛ : 0 ≤ Λ) (hs : s < 1) {p : Type*} [Finite p] {y : p → M} {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop)
    {θ : ℕ → SmoothForm I M ℝ 1} {η : ℕ → SmoothForm I M ℝ 2} {χ : ℕ → Π y : M, V y}
    (h : ∀ n, IsLargeParameterSolution o ρ oM cov c J κ
      (j.kahlerTwoForm hjo.inner_apply_apply) (r n) Λ (θ n) (η n) (χ n))
    {α : ℕ → Π y : M, L y} (hα : ∀ n, ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞
      fun x ↦ TotalSpace.mk' ℂ (E := L) x (α n x))
    (hαχ : ∀ n y, ν y (α n y) = P y (χ n y)) (hy : ∀ n i, ‖α n (y i)‖ ^ 2 ≤ s)
    (hE : finrank ℝ E = 4) :
    haveI := fun n ↦ contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (inferInstance : ContMDiffCovariantDerivative covL ∞) (θ n) hL.contMDiff
    ∃ (φ : ℕ → ℕ) (T : Current I M 2), StrictMono φ ∧
      Current.boundaryCLM T = 0 ∧ Current.IsPositive j T ∧
      (∀ i, y i ∈ BundleTest.dsupport T) ∧
      (∀ ζ, Tendsto (fun n ↦ ((2 * π)⁻¹ • oM.formCurrent
        (-(covL.addOneForm (smulRightOneForm (θ (φ n)) JL)).lineCurvatureForm JL)) ζ)
          atTop (𝓝 (T ζ))) ∧
      IsKuratowskiLimit atTop (fun n ↦ {x | α (φ n) x = 0}) (BundleTest.dsupport T) ∧
      IsSectionZeroChargeLimit atTop
        (fun n ↦ ⟨fun x ↦ TotalSpace.mk' ℂ x (α (φ n) x), (hα (φ n)).continuous⟩)
        (BundleTest.dsupport T) ∧
      ∀ {ι : Type*} [Finite ι] {C : ι → EmbeddedPseudoholomorphicCurve j},
        Pairwise (Disjoint on fun i ↦ range (C i).toFun) →
        BundleTest.dsupport T ⊆ ⋃ i, range (C i).toFun →
        (∀ (σ : C(𝔻, M)), IsCompact (σ ⁻¹' BundleTest.dsupport T) →
          ∀ u : ℂ → M, (∀ z : 𝔻, u z = σ z) →
          IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth j u
            (ball 0 1) → (∃ z w, σ z ≠ σ w) → (∃ z, σ z ∈ BundleTest.dsupport T) →
            0 < limitSectionZeroCharge atTop
              (fun n ↦ ⟨fun x ↦ TotalSpace.mk' ℂ x (α (φ n) x), (hα (φ n)).continuous⟩)
              (BundleTest.dsupport T) σ) →
        ∃ c ∈ pointConfigurations Disjoint (embeddedCurveClass j)
          (fun S ↦ (toFinite {i | y i ∈ S}).toFinset) {S | IsEmbeddedPseudoholomorphicImage j S}
          (((j.orientation hE).toHomologicalOrientation hE).secondPoincareDualEquiv hE rfl
            (TopCat.uliftIntegralCohomologyEquiv (TopCat.of M) 2
              (lineFirstChernClass ℂ L (finrank_self ℂ)))),
          ⋃ S ∈ c.support, S = BundleTest.dsupport T := by
  have := fun n ↦ contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative covL ∞) (θ n) hL.contMDiff
  obtain ⟨φ, T, hφ, hlim, hT₀, hT₁, -, hZ₀, hmem⟩ :=
    exists_strictMono_isKuratowskiLimit_dsupport_and_mem_dsupport o hQ hρ h₂ hcov hcomp
      hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν hΛ hs hr h hα hαχ
  have hrφ := hr.comp hφ.tendsto_atTop
  have hyT (i : p) : y i ∈ BundleTest.dsupport T := hmem _ fun n ↦ hy n i
  -- On a compact space Kuratowski convergence is convergence in the Hausdorff distance.
  have hcl (n : ℕ) : IsClosed {x | α n x = 0} := (hα n).continuous.isClosed_setOf_snd_eq_zero ℂ
  have hlimit := isSectionZeroChargeLimit_of_tendsto_of_isLargeParameterSolution o hQ hρ h₂ hcov
    hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hJL hν hΛ hrφ
    (fun n ↦ h (φ n)) (fun n ↦ hα (φ n)) (fun n ↦ hαχ (φ n)) (Z := fun n ↦ ⟨_, hcl (φ n)⟩)
    (Z₀ := ⟨_, BundleTest.isClosed_dsupport T⟩) (.of_forall fun _ ↦ subset_rfl)
    (isKuratowskiLimit_iff_tendsto.1 hZ₀) hlim
  refine ⟨φ, T, hφ, hT₀, hT₁, hyT, hlim, hZ₀, hlimit, fun hC hCT hpos ↦ ?_⟩
  -- The general theorem reads `c₁(L)` with the real structures restricted from the complex ones.
  rw [lineFirstChernClass_eq_complexToReal]
  exact hlimit.exists_mem_pointConfigurations_biUnion_support_eq hE hC hCT
    (BundleTest.isClosed_dsupport T) hpos hyT

end Cycle

end TauCeti.SeibergWitten
