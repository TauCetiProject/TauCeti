/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Solution.PositiveLimit
import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Solution.CanonicalLine
import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Defect.ExponentialDecay
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Kato
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.MetricAdjoint

/-!
# Exponential decay of large-parameter solutions away from the zeros

On a closed symplectic four-manifold `(M, ω)` with a compatible almost complex structure `j`, take a
solution `(χ, θ)` of the Seiberg–Witten equations perturbed by `r ω`, with bounded forcing
(`TauCeti.SeibergWitten.IsLargeParameterSolution`). Its component `P χ` on the canonical line is a
section `α` of a Hermitian line `(L, J_L, ∇^L)`
(`TauCeti.SeibergWitten.IsCanonicalLineInclusion`), on which the solution defines the connection
`∇ᵃ = ∇^L + θ ⊗ J_L`. Let `β = χ - P χ`, let `F_a` be the curvature of `∇ᵃ`, and let `∇ᴾ` be the
connection which `∇ + θ ⊗ J` induces on the image of `P` and its complement.

This file proves Taubes's exponential decay estimates. If `z` has distance at least `R` from the
zeros of `α`, then with `ε = C (1 / r + exp (-c √r R))` the following hold at `z`:

* `|1 - |α|²| ≤ ε` and `r |β|² ≤ ε`;
* `|∇ᵃα|² ≤ r ε`, `|∇ᴾβ|² ≤ ε` and `|∂bar α|² ≤ ε`;
* `|F_a| ≤ r ε`.

The constants `C`, `c` depend on the background and on the bound for the forcing, but not on `r`,
on the solution, on `z` or on `R`. In particular, every point at which `|α|² ≤ σ < 1` lies within a
fixed multiple of `r^(-1/2)` of a zero of `α`, and for a solution whose `α` has no zeros the
estimates hold everywhere with `ε = C / r`. Conversely `|α|` is bounded below at distance at least
`c₀ r^(-1/2)` from the zeros, for every `c₀ > 0`.

The list of estimates is the predicate `TauCeti.SeibergWitten.IsNearVacuumAt`. It is used for three
values of `ε`: the one above, the value `C / r` for solutions without zeros, and the value
`C (w₊ + 1 / r)`, with `w₊ = max (1 - |α|²) 0`, for which it holds at every point.

## The argument

1. The uniform estimates for solutions bound all the fields by the vacuum defect `w₊`: the list
   holds at every point with `ε = C (w₊ + 1 / r)`
   (`TauCeti.SeibergWitten.exists_forall_isNearVacuumAt_max_add`).
2. The section `α` satisfies the hypotheses of the decay theorem for sections of Hermitian lines,
   `TauCeti.SeibergWitten.exists_forall_max_one_sub_norm_sq_le_div_add_mul_exp_of_le_inner`. The
   coarse estimates for `F_a` come from those for `dθ`, since the curvature form of `∇ᵃ` is
   `f₀ + dθ` with `f₀` the fixed curvature form of `∇^L`. The hypothesis on `⟪∇*∇α, α⟫` is the
   Weitzenböck inequality for `|P χ|²`, since `⟪∇*∇α, α⟫ = -Δ|α|² / 2 + |∇α|²`. So `w₊` decays
   exponentially away from the zeros.

## Main definitions

* `TauCeti.SeibergWitten.IsNearVacuumAt`: the fields of a solution are within `ε` of the vacuum.

## Main results

* `TauCeti.SeibergWitten.exists_forall_isCoarselyBounded_lineCurvatureForm`: Taubes's coarse
  estimates for the curvature of `∇ᵃ`.
* `TauCeti.SeibergWitten.exists_forall_isNearVacuumAt_max_add`: the fields of a solution are
  bounded by the vacuum defect.
* `TauCeti.SeibergWitten.exists_forall_isNearVacuumAt_of_forall_le_dist`: the exponential decay.
* `TauCeti.SeibergWitten.exists_forall_isNearVacuumAt_of_forall_ne_zero`: solutions without zeros.
* `TauCeti.SeibergWitten.exists_forall_exists_eq_zero_dist_le_of_isLargeParameterSolution`: the
  localization of the zeros at every threshold below one.
* `TauCeti.SeibergWitten.exists_forall_exists_eq_zero_dist_lt_of_isLargeParameterSolution`: the
  localization of the zeros at every distance of order `r^(-1/2)`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 4 (Proposition 4.4).
-/

public section

noncomputable section

open Bundle CliffordAlgebra Filter Module MeasureTheory Metric TauCeti.Manifold CovariantDerivative
  Set
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace TauCeti.SeibergWitten

/-! ### The estimates near the vacuum -/

section NearVacuum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {L : M → Type*} [TopologicalSpace (TotalSpace F' L)]
  [∀ x, NormedAddCommGroup (L x)] [∀ x, InnerProductSpace ℝ (L x)]
  [FiberBundle F' L] [VectorBundle ℝ F' L] [ContMDiffVectorBundle ∞ F' L I]

/-- **The fields of a solution are within `ε` of the vacuum at `x`**, at parameter `r`. Here `χ` is
the spinor, a section of a bundle with connection `∇'`, `P` is the projection to the canonical line,
and `α` is the component of `χ` on the canonical line, a section of a line with complex structure
`J_L` and connection `∇ᵃ` with curvature `F_a`. With `β = χ - P χ`, the estimates are
`|1 - |α|²| ≤ ε`, `r |β|² ≤ ε`, `|∇ᵃα|² ≤ r ε`, `|∇ᴾβ|² ≤ ε`, `|∂bar α|² ≤ ε` and `|F_a| ≤ r ε`. In
the vacuum `|α| = 1`, `β = 0`, `∇ᵃα = 0` all the left sides vanish. -/
structure IsNearVacuumAt (cov : _root_.CovariantDerivative I F V)
    (covL : _root_.CovariantDerivative I F' L) [ContMDiffCovariantDerivative covL ∞]
    (P : Π x : M, V x →L[ℝ] V x) (JL : Π x : M, L x →L[ℝ] L x)
    (j : SmoothAlmostComplexStructure I M) (χ : Π x : M, V x) (α : Π x : M, L x) (r ε : ℝ)
    (x : M) : Prop where
  /-- The component on the canonical line has almost unit length. -/
  abs_one_sub_norm_sq_le : |1 - ‖α x‖ ^ 2| ≤ ε
  /-- The component off the canonical line is small. -/
  mul_norm_sub_sq_le : r * ‖χ x - P x (χ x)‖ ^ 2 ≤ ε
  /-- The covariant derivative of the component on the canonical line. -/
  norm_covariantDerivative_sq_le : ‖covL α x‖ ^ 2 ≤ r * ε
  /-- The covariant derivative of the component off the canonical line, for the projected
  connection, in the Hilbert–Schmidt norm. -/
  innerCovariantDerivative_le : (cov.projected P).innerCovariantDerivative
    (fun y ↦ χ y - P y (χ y)) (fun y ↦ χ y - P y (χ y)) x ≤ ε
  /-- The antilinear part of the covariant derivative. -/
  norm_covariantDBar_sq_le : ‖covL.covariantDBar JL j α x‖ ^ 2 ≤ ε
  /-- The curvature. -/
  norm_lineCurvatureForm_le : ‖covL.lineCurvatureForm JL x‖ ≤ r * ε

/-- The bound in `TauCeti.SeibergWitten.IsNearVacuumAt` can be enlarged. -/
theorem IsNearVacuumAt.mono {cov : _root_.CovariantDerivative I F V}
    {covL : _root_.CovariantDerivative I F' L} [ContMDiffCovariantDerivative covL ∞]
    {P : Π x : M, V x →L[ℝ] V x} {JL : Π x : M, L x →L[ℝ] L x}
    {j : SmoothAlmostComplexStructure I M} {χ : Π x : M, V x} {α : Π x : M, L x} {r ε ε' : ℝ}
    {x : M} (h : IsNearVacuumAt cov covL P JL j χ α r ε x) (hr : 0 ≤ r) (hε : ε ≤ ε') :
    IsNearVacuumAt cov covL P JL j χ α r ε' x where
  abs_one_sub_norm_sq_le := h.abs_one_sub_norm_sq_le.trans hε
  mul_norm_sub_sq_le := h.mul_norm_sub_sq_le.trans hε
  norm_covariantDerivative_sq_le := h.norm_covariantDerivative_sq_le.trans (by gcongr)
  innerCovariantDerivative_le := h.innerCovariantDerivative_le.trans hε
  norm_covariantDBar_sq_le := h.norm_covariantDBar_sq_le.trans hε
  norm_lineCurvatureForm_le := h.norm_lineCurvatureForm_le.trans (by gcongr)

end NearVacuum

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
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {L : M → Type*} [TopologicalSpace (TotalSpace F' L)]
  [∀ x, NormedAddCommGroup (L x)] [∀ x, InnerProductSpace ℝ (L x)]
  [FiberBundle F' L] [VectorBundle ℝ F' L] [ContMDiffVectorBundle ∞ F' L I]
  [IsContMDiffRiemannianBundle I ∞ F' L]
  {c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V x} {J P : Π x : M, V x →L[ℝ] V x}
  {JL : Π x : M, L x →L[ℝ] L x} {ν : Π x : M, L x →L[ℝ] V x}
  {cov : _root_.CovariantDerivative I F V} {covL : _root_.CovariantDerivative I F' L}
  {j : SmoothAlmostComplexStructure I M} {oM : Manifold.Orientation I M (Fin (2 + 2))}

/-! ### The Weitzenböck inequality on the line -/

/-- The arithmetic for the Weitzenböck inequality. Here `a = |α|`, `b = |β|`, `t = |∇ᴾβ|` and `p` is
`-Δ|α|² / 2 + |∇α|²`. -/
private theorem weitzenbock_le {r K a b t p : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a) (ht : t ≤ K)
    (ha' : a ≤ K) (hb : b ≤ K)
    (h : -(K * a * (t + a + b)) ≤ p + r / 4 * (a ^ 2 + b ^ 2 - 1) * a ^ 2) :
    r / 4 * (1 - a ^ 2 - b ^ 2) * a ^ 2 - 3 * K ^ 2 * a ≤ p := by
  have h₁ : K * a * (t + a + b) ≤ K * a * (K + K + K) := by gcongr
  linarith

/-- The coarse estimate `a² + b² ≤ 1 + K / r` bounds `a = |α|` and `b = |β|`. -/
private theorem le_and_le_of_sq_add_sq_le {r K K' a b : ℝ} (hr : 1 ≤ r) (hK : 0 ≤ K)
    (hK' : 0 ≤ K') (h : a ^ 2 + b ^ 2 ≤ 1 + K / r) : a ≤ K' + 1 + K ∧ b ≤ K' + 1 + K := by
  have hKr : K / r ≤ K := div_le_self hK hr
  have hN : 0 ≤ K' + 1 + K := by positivity
  constructor <;> refine le_of_sq_le_sq (?_ : _ ≤ (K' + 1 + K) ^ 2) hN <;>
    nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg hK' hK]

/-! ### The estimates of a solution -/

variable [CompactSpace M] [I.Boundaryless] [IsRiemannianManifold I M]
  [ContMDiffCovariantDerivative cov ∞]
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
  -- The Hermitian line whose tensor product with the canonical line is `P V`.
  (hL : covL.IsHermitianLine JL) (hν : IsCanonicalLineInclusion o ρ cov covL J P JL κ ν)

include hQ hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hω hΩω hPκ hL hν

variable [ContMDiffCovariantDerivative covL ∞]

/-- **The curvature of the line satisfies Taubes's coarse estimates.** On a closed symplectic
four-manifold with a compatible metric, for every `Λ ≥ 0` there are constants `K` and `r₀` such that
for `r ≥ r₀`, for every solution `(χ, θ)` with forcing bounded by `Λ` and the section `α` of the
Hermitian line `L` with `ν α = P χ`, the curvature `i F_a` of `∇^L + θ ⊗ J_L` satisfies Taubes's
coarse estimates with `|α|` and `|β| = |χ - P χ|`, and the total defect energy is at most `K`. -/
theorem exists_forall_isCoarselyBounded_lineCurvatureForm [MeasurableSpace M] [BorelSpace M]
    {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ K ≥ 0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r → ∀ {θ : SmoothForm I M ℝ 1} {η : SmoothForm I M ℝ 2}
      {χ : Π y : M, V y}, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) r Λ θ η χ →
      ∀ {α : Π y : M, L y}, (∀ y, ν y (α y) = P y (χ y)) →
      haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
        (inferInstance : ContMDiffCovariantDerivative covL ∞) θ hL.contMDiff
      ∃ Φ : SmoothForm I M ℝ 2,
        (∀ y, Φ.val y = -(covL.addOneForm (smulRightOneForm θ JL)).lineCurvatureForm JL y) ∧
        IsCoarselyBounded hjo Φ (fun y ↦ ‖α y‖) (fun y ↦ ‖χ y - P y (χ y)‖) r K ∧
        defectMeasure (riemannianVolume I M) r (fun y ↦ ‖α y‖) (fun y ↦ ‖χ y - P y (χ y)‖) univ ≤
          ENNReal.ofReal K := by
  obtain ⟨K, hK, r₀, hr₀, hsol⟩ := exists_forall_isCoarselyBounded_of_isLargeParameterSolution o
    hQ hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hΛ
  obtain ⟨B, hB, htw⟩ := exists_forall_isCoarselyBounded_neg_lineCurvatureForm_addOneForm hL hjo
  refine ⟨K + B, by positivity, r₀, hr₀, fun r hr θ η χ h α hαχ ↦ ?_⟩
  have hαn (x : M) : ‖α x‖ = ‖P x (χ x)‖ := by rw [← hαχ, hν.norm_apply]
  obtain ⟨hcb, -, hdef⟩ := hsol r hr h
  simp only [← hαn] at hcb hdef
  obtain ⟨Φ, hΦ, hcbΦ⟩ := htw (by linarith) hcb
  exact ⟨Φ, hΦ, hcbΦ, hdef.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩

/-- The section `α` of the Hermitian line satisfies the hypotheses of the decay theorems of
`TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Defect.ExponentialDecay`, with one constant for all
solutions with `r ≥ r₀`. -/
private theorem exists_forall_decay_hypotheses [MeasurableSpace M] [BorelSpace M] {Λ : ℝ}
    (hΛ : 0 ≤ Λ) :
    ∃ K ≥ 0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r → ∀ {θ : SmoothForm I M ℝ 1} {η : SmoothForm I M ℝ 2}
      {χ : Π y : M, V y}, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) r Λ θ η χ →
      ∀ {α : Π y : M, L y}, CMDiff ∞ (T% α) → (∀ y, ν y (α y) = P y (χ y)) →
      haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
        (inferInstance : ContMDiffCovariantDerivative covL ∞) θ hL.contMDiff
      ∃ Φ : SmoothForm I M ℝ 2,
        (∀ y, Φ.val y = -(covL.addOneForm (smulRightOneForm θ JL)).lineCurvatureForm JL y) ∧
        IsCoarselyBounded hjo Φ (fun y ↦ ‖α y‖) (fun y ↦ ‖χ y - P y (χ y)‖) r K ∧
        (∀ y, ‖covL.addOneForm (smulRightOneForm θ JL) α y‖ ^ 2 ≤
          K * (r * max (1 - ‖α y‖ ^ 2) 0 + 1)) ∧
        (∀ y, ‖(covL.addOneForm (smulRightOneForm θ JL)).covariantDBar JL j α y‖ ≤ K) ∧
        (∀ y, r / 4 * (1 - ‖α y‖ ^ 2 - ‖‖χ y - P y (χ y)‖‖ ^ 2) * ‖α y‖ ^ 2 - K * ‖α y‖ ≤
          ⟪(covL.addOneForm (smulRightOneForm θ JL)).roughLaplacian (leviCivitaConnection I M) α y,
            α y⟫_ℝ) ∧
        defectMeasure (riemannianVolume I M) r (fun y ↦ ‖α y‖) (fun y ↦ ‖χ y - P y (χ y)‖) univ ≤
          ENNReal.ofReal K := by
  obtain ⟨K₁, hK₁, r₁, hr₁, hsol⟩ := exists_forall_isCoarselyBounded_lineCurvatureForm o hQ hρ h₂
    hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν hΛ
  obtain ⟨K₂, hK₂, r₂, -, hbd⟩ :=
    exists_forall_canonicalComponent_bounds_of_isLargeParameterSolution o hQ hρ h₂ hcov hcomp hcd
      hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν hΛ
  obtain ⟨K₃, hK₃, r₃, -, hproj⟩ := exists_forall_projected_estimates o hQ hρ h₂ hcov hcomp hcd hJs
    hJp hτo hκc hκJ hjo hω hΩω hP hPadj hPP hPJ hPκ hΛ
  set N := K₃ + 1 + K₁
  have hN : 0 ≤ N := by positivity
  refine ⟨K₁ + (1 + 2 * K₂) + 3 * N ^ 2, by positivity, max r₁ (max r₂ r₃),
    le_max_of_le_left hr₁, fun r hr θ η χ h α hα hαχ ↦ ?_⟩
  obtain ⟨hr₁', hr₂', hr₃'⟩ := by simpa only [max_le_iff] using hr
  have hr1 : 1 ≤ r := hr₁.trans hr₁'
  have hr0 : 0 < r := by linarith
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative covL ∞) θ hL.contMDiff
  have hN₂ : 0 ≤ 3 * N ^ 2 := by positivity
  obtain ⟨Φ, hΦ, hcb, hdef⟩ := hsol r hr₁' h hαχ
  obtain ⟨-, hdα, hdbar, -⟩ := hbd r hr₂' h hα hαχ
  obtain ⟨-, -, ht, -, -, hW⟩ := hproj r hr₃' h
  refine ⟨Φ, hΦ, hcb.mono hr0.le (by linarith), fun y ↦ (hdα y).trans (by gcongr; linarith),
    fun y ↦ ?_, fun y ↦ ?_, hdef.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩
  · have hw : max (1 - ‖α y‖ ^ 2) 0 ≤ 1 := max_le (by linarith [sq_nonneg ‖α y‖]) zero_le_one
    have hr' : 1 / r ≤ 1 := (div_le_one hr0).2 hr1
    have h₁ := (hdbar y).trans (by nlinarith : _ ≤ 2 * K₂)
    nlinarith [sq_nonneg (‖(covL.addOneForm (smulRightOneForm θ JL)).covariantDBar JL j α y‖ - 1)]
  · -- Read everything in terms of `P χ = ν α`, which has the norm of `α`.
    have hαn (x : M) : ‖α x‖ = ‖P x (χ x)‖ := by rw [← hαχ, hν.norm_apply]
    obtain ⟨ha, hb⟩ := le_and_le_of_sq_add_sq_le hr1 hK₁ hK₃ (hcb.norm_sq_add_norm_sq_le y)
    rw [(hL.addOneForm_smulRightOneForm θ).isMetricCompatible.inner_roughLaplacian_self hα y,
      hν.innerCovariantDerivative_eq θ hαχ (hP.mdifferentiableAt (by simp))
        (h.contMDiff.mdifferentiableAt (by simp)) (hα.mdifferentiableAt (by simp))]
    simp only [hαn, norm_norm] at ha hb ⊢
    -- The constants of the Weitzenböck inequality and of the goal are compared with `N`.
    have hK₃N : K₃ ≤ N := by linarith
    have hNK : 3 * N ^ 2 ≤ K₁ + (1 + 2 * K₂) + 3 * N ^ 2 := by linarith
    exact le_trans (by gcongr) (weitzenbock_le hN (norm_nonneg _) ((ht y).trans hK₃N) ha
      hb ((neg_le_neg (by gcongr)).trans (hW y)))

omit hL hν in
/-- The bounds for the component `χ - P χ` and its derivative by the vacuum defect. -/
private theorem exists_forall_sub_projected_le {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ K ≥ 0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r → ∀ {θ : SmoothForm I M ℝ 1} {η : SmoothForm I M ℝ 2}
      {χ : Π y : M, V y}, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) r Λ θ η χ →
      ∀ x, r * ‖χ x - P x (χ x)‖ ^ 2 ≤ K * (max (1 - ‖P x (χ x)‖ ^ 2) 0 + 1 / r) ∧
        ((cov.addOneForm (smulRightOneForm θ J)).projected P).innerCovariantDerivative
          (fun y ↦ χ y - P y (χ y)) (fun y ↦ χ y - P y (χ y)) x ≤
            K * (max (1 - ‖P x (χ x)‖ ^ 2) 0 + 1 / r) := by
  obtain ⟨K, hK, r₀, hr₀, hproj⟩ := exists_forall_projected_estimates o hQ hρ h₂ hcov hcomp hcd hJs
    hJp hτo hκc hκJ hjo hω hΩω hP hPadj hPP hPJ hPκ hΛ
  refine ⟨K, hK, r₀, hr₀, fun r hr θ η χ h x ↦ ?_⟩
  have hr0 : 0 < r := by linarith
  obtain ⟨-, -, -, hβ, hgrad, -⟩ := hproj r hr h
  replace hβ := hβ x
  replace hgrad := hgrad x
  rw [Real.sq_sqrt (innerCovariantDerivative_self_nonneg _ _ x)] at hgrad
  have hG := innerCovariantDerivative_self_nonneg
    ((cov.addOneForm (smulRightOneForm θ J)).projected P) (fun y ↦ P y (χ y)) x
  set w := max (1 - ‖P x (χ x)‖ ^ 2) 0
  constructor
  · calc r * ‖χ x - P x (χ x)‖ ^ 2 ≤ r * (K / r * w + K / r ^ 2) := by gcongr
      _ = K * (w + 1 / r) := by field_simp
  · refine le_of_mul_le_mul_left ?_ hr0
    calc _ ≤ K * r * w + K := by linarith
      _ = r * (K * (w + 1 / r)) := by field_simp

/-- **The fields of a solution are bounded by the vacuum defect.** On a closed symplectic
four-manifold with a compatible metric, for every `Λ ≥ 0` there are constants `C` and `r₀` such that
for `r ≥ r₀`, for every solution `(χ, θ)` with forcing bounded by `Λ` and the section `α` of the
Hermitian line `L` with `ν α = P χ`, the estimates of `TauCeti.SeibergWitten.IsNearVacuumAt` hold at
every point with `ε = C (max (1 - |α|²) 0 + 1 / r)`. -/
theorem exists_forall_isNearVacuumAt_max_add {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ C > 0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r → ∀ {θ : SmoothForm I M ℝ 1} {η : SmoothForm I M ℝ 2}
      {χ : Π y : M, V y}, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) r Λ θ η χ →
      ∀ {α : Π y : M, L y}, CMDiff ∞ (T% α) → (∀ y, ν y (α y) = P y (χ y)) →
      haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
        (inferInstance : ContMDiffCovariantDerivative covL ∞) θ hL.contMDiff
      ∀ x, IsNearVacuumAt (cov.addOneForm (smulRightOneForm θ J))
        (covL.addOneForm (smulRightOneForm θ JL)) P JL j χ α r
          (C * (max (1 - ‖α x‖ ^ 2) 0 + 1 / r)) x := by
  borelize M
  obtain ⟨K₁, hK₁, r₁, hr₁, hdec⟩ := exists_forall_decay_hypotheses o hQ hρ h₂ hcov hcomp hcd hJs
    hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν hΛ
  obtain ⟨K₂, hK₂, r₂, -, hbd⟩ :=
    exists_forall_canonicalComponent_bounds_of_isLargeParameterSolution o hQ hρ h₂ hcov hcomp hcd
      hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν hΛ
  obtain ⟨K₃, hK₃, r₃, -, hproj⟩ := exists_forall_sub_projected_le o hQ hρ h₂ hcov hcomp hcd hJs
    hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hΛ
  set C := 2 + 2 * K₁ + K₂ + K₃
  refine ⟨C, by positivity, max r₁ (max r₂ r₃), le_max_of_le_left hr₁,
    fun r hr θ η χ h α hα hαχ x ↦ ?_⟩
  obtain ⟨hr₁', hr₂', hr₃'⟩ := by simpa only [max_le_iff] using hr
  have hr1 : 1 ≤ r := hr₁.trans hr₁'
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative covL ∞) θ hL.contMDiff
  have hαn : ‖α x‖ = ‖P x (χ x)‖ := by rw [← hαχ, hν.norm_apply]
  obtain ⟨Φ, hΦ, hcb, -⟩ := hdec r hr₁' h hα hαχ
  obtain ⟨hα₁, hdα, hdbar, -⟩ := hbd r hr₂' h hα hαχ
  obtain ⟨hβ, hgrad⟩ := hproj r hr₃' h x
  rw [← hαn] at hβ hgrad
  have hF : ‖(covL.addOneForm (smulRightOneForm θ JL)).lineCurvatureForm JL x‖ = ‖Φ.val x‖ := by
    rw [hΦ]
    exact (norm_neg ((covL.addOneForm (smulRightOneForm θ JL)).lineCurvatureForm JL x)).symm
  have hFle := hcb.norm_le hr1 hK₁ x
  rw [norm_norm] at hFle
  have hle : 1 - ‖α x‖ ^ 2 ≤ max (1 - ‖α x‖ ^ 2) 0 := le_max_left _ _
  set w := max (1 - ‖α x‖ ^ 2) 0
  have hw : 0 ≤ w := le_max_right _ _
  have hr' : 0 < 1 / r := by positivity
  have hmono {K : ℝ} (hK : K ≤ C) : K * (w + 1 / r) ≤ C * (w + 1 / r) := by gcongr
  have hrε : r * (C * (w + 1 / r)) = C * (r * w + 1) := by field_simp
  refine ⟨?_, hβ.trans (hmono (by linarith)), ?_, hgrad.trans (hmono (by linarith)),
    (hdbar x).trans (hmono (by linarith)), ?_⟩
  · refine le_trans ?_ (hmono (by linarith : 1 + K₂ ≤ C))
    have h₁ := hα₁ x
    rw [← mul_one_div] at h₁
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hK₂.le hw]
  · rw [hrε]
    exact (hdα x).trans (by gcongr; linarith)
  · rw [hF, hrε]
    refine hFle.trans ?_
    have hrw : 0 ≤ r * w := by positivity
    nlinarith [mul_nonneg hK₁ hrw, mul_nonneg hK₂.le hrw, mul_nonneg hK₃ hrw]

/-- **Exponential decay of a solution away from the zeros** (Taubes). On a closed symplectic
four-manifold with a compatible metric, for every `Λ ≥ 0` there are constants `C, c > 0` and `r₀`
such that for `r ≥ r₀`, for every solution `(χ, θ)` with forcing bounded by `Λ` and the section `α`
of the Hermitian line `L` with `ν α = P χ`, the estimates of
`TauCeti.SeibergWitten.IsNearVacuumAt` hold with `ε = C (1 / r + exp (-c √r R))` at every point `z`
at distance at least `R` from the zeros of `α`. The constants do not depend on `r`, on the solution,
on `z` or on `R`. -/
theorem exists_forall_isNearVacuumAt_of_forall_le_dist {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ C > 0, ∃ c' > 0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r → ∀ {θ : SmoothForm I M ℝ 1}
      {η : SmoothForm I M ℝ 2} {χ : Π y : M, V y}, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) r Λ θ η χ →
      ∀ {α : Π y : M, L y}, CMDiff ∞ (T% α) → (∀ y, ν y (α y) = P y (χ y)) →
      haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
        (inferInstance : ContMDiffCovariantDerivative covL ∞) θ hL.contMDiff
      ∀ z R, (∀ y, α y = 0 → R ≤ dist z y) →
        IsNearVacuumAt (cov.addOneForm (smulRightOneForm θ J))
          (covL.addOneForm (smulRightOneForm θ JL)) P JL j χ α r
            (C * (1 / r + Real.exp (-(c' * √r * R)))) z := by
  borelize M
  obtain ⟨K, hK, r₁, hr₁, hdec⟩ := exists_forall_decay_hypotheses o hQ hρ h₂ hcov hcomp hcd hJs
    hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν hΛ
  obtain ⟨A, hA, r₂, -, hvac⟩ := exists_forall_isNearVacuumAt_max_add o hQ hρ h₂ hcov hcomp hcd hJs
    hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν hΛ
  obtain ⟨C, hC, c', hc', r₃, -, hexp⟩ :=
    exists_forall_max_one_sub_norm_sq_le_div_add_mul_exp_of_le_inner (F := F') (V := L) (G := ℝ) hjo
      hω JL hK hK
  refine ⟨A * (C + 1), by positivity, c', hc', max r₁ (max r₂ r₃), le_max_of_le_left hr₁,
    fun r hr θ η χ h α hα hαχ z R hR ↦ ?_⟩
  obtain ⟨hr₁', hr₂', hr₃'⟩ := by simpa only [max_le_iff] using hr
  have hr0 : 0 < r := by linarith
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative covL ∞) θ hL.contMDiff
  obtain ⟨Φ, hΦ, hcb, hdα, hdbar, hW, hdef⟩ := hdec r hr₁' h hα hαχ
  refine (hvac r hr₂' h hα hαχ z).mono hr0.le ?_
  have hw := hexp r hr₃' _ (hL.addOneForm_smulRightOneForm θ) Φ hΦ α _ hα hcb hdα hdbar hW hdef z R
    hR
  rw [mul_assoc]
  gcongr
  rw [← mul_one_div] at hw
  linarith [Real.exp_pos (-(c' * √r * R))]

/-- **Solutions without zeros are within `C / r` of the vacuum.** On a closed symplectic
four-manifold with a compatible metric, for every `Λ ≥ 0` there are constants `C` and `r₀` such that
for `r ≥ r₀`, for every solution with forcing bounded by `Λ` whose canonical component `α` vanishes
nowhere, the estimates of `TauCeti.SeibergWitten.IsNearVacuumAt` hold at every point with
`ε = C / r`. In particular the curvature `F_a` and the derivative `∇ᵃα` are bounded by a constant
independent of `r`. -/
theorem exists_forall_isNearVacuumAt_of_forall_ne_zero {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ C > 0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r → ∀ {θ : SmoothForm I M ℝ 1} {η : SmoothForm I M ℝ 2}
      {χ : Π y : M, V y}, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) r Λ θ η χ →
      ∀ {α : Π y : M, L y}, CMDiff ∞ (T% α) → (∀ y, ν y (α y) = P y (χ y)) → (∀ y, α y ≠ 0) →
      haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
        (inferInstance : ContMDiffCovariantDerivative covL ∞) θ hL.contMDiff
      ∀ z, IsNearVacuumAt (cov.addOneForm (smulRightOneForm θ J))
        (covL.addOneForm (smulRightOneForm θ JL)) P JL j χ α r (C / r) z := by
  borelize M
  obtain ⟨K, hK, r₁, hr₁, hdec⟩ := exists_forall_decay_hypotheses o hQ hρ h₂ hcov hcomp hcd hJs
    hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν hΛ
  obtain ⟨A, hA, r₂, -, hvac⟩ := exists_forall_isNearVacuumAt_max_add o hQ hρ h₂ hcov hcomp hcd hJs
    hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν hΛ
  obtain ⟨C, hC, r₃, -, hle⟩ := exists_forall_max_one_sub_norm_sq_le_div_of_forall_ne_zero
    (F := F') (V := L) (G := ℝ) hjo hω JL hK hK
  refine ⟨A * (C + 1), by positivity, max r₁ (max r₂ r₃), le_max_of_le_left hr₁,
    fun r hr θ η χ h α hα hαχ hne z ↦ ?_⟩
  obtain ⟨hr₁', hr₂', hr₃'⟩ := by simpa only [max_le_iff] using hr
  have hr0 : 0 < r := by linarith
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative covL ∞) θ hL.contMDiff
  obtain ⟨Φ, hΦ, hcb, hdα, hdbar, hW, hdef⟩ := hdec r hr₁' h hα hαχ
  refine (hvac r hr₂' h hα hαχ z).mono hr0.le ?_
  have hw := hle r hr₃' _ (hL.addOneForm_smulRightOneForm θ) Φ hΦ α _ hα hcb hdα hdbar hW hdef hne z
  calc A * (max (1 - ‖α z‖ ^ 2) 0 + 1 / r) ≤ A * (C / r + 1 / r) := by gcongr
    _ = _ := by ring

/-- **Taubes's zero localization for solutions, at every threshold below one.** On a closed
symplectic four-manifold with a compatible metric, let `Λ ≥ 0` and `σ < 1`. There are constants `A`
and `r₀` such that for `r ≥ r₀` and every solution with forcing bounded by `Λ`, every point `z` at
which the canonical component `α` satisfies `|α(z)|² ≤ σ` has a zero of `α` at distance at most
`A / √r`. For `σ = 1 / 2` this covers the support of the cutoff current. For small thresholds the
distance can be made less than `ε / √r` for any `ε > 0`, see
`TauCeti.SeibergWitten.exists_forall_exists_eq_zero_dist_lt_of_isLargeParameterSolution`. -/
theorem exists_forall_exists_eq_zero_dist_le_of_isLargeParameterSolution {Λ σ : ℝ} (hΛ : 0 ≤ Λ)
    (hσ : σ < 1) :
    ∃ A, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r → ∀ {θ : SmoothForm I M ℝ 1} {η : SmoothForm I M ℝ 2}
      {χ : Π y : M, V y}, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) r Λ θ η χ →
      ∀ {α : Π y : M, L y}, CMDiff ∞ (T% α) → (∀ y, ν y (α y) = P y (χ y)) →
      ∀ z, ‖α z‖ ^ 2 ≤ σ → ∃ y, α y = 0 ∧ dist z y ≤ A / √r := by
  borelize M
  obtain ⟨K, hK, r₁, hr₁, hdec⟩ := exists_forall_decay_hypotheses o hQ hρ h₂ hcov hcomp hcd hJs
    hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν hΛ
  obtain ⟨A, r₂, -, hloc⟩ := exists_forall_exists_eq_zero_dist_le_of_norm_sq_le (F := F') (V := L)
    (G := ℝ) hjo hω JL hK hK hσ
  refine ⟨A, max r₁ r₂, le_max_of_le_left hr₁, fun r hr θ η χ h α hα hαχ ↦ ?_⟩
  obtain ⟨hr₁', hr₂'⟩ := max_le_iff.1 hr
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative covL ∞) θ hL.contMDiff
  obtain ⟨Φ, hΦ, hcb, hdα, hdbar, hW, hdef⟩ := hdec r hr₁' h hα hαχ
  exact hloc r hr₂' _ (hL.addOneForm_smulRightOneForm θ) Φ hΦ α _ hα hcb hdα hdbar hW hdef

omit [ContMDiffCovariantDerivative covL ∞] hP hPP hPJ in
/-- **Taubes's zero localization for solutions, at every distance.** On a closed symplectic
four-manifold with a compatible metric, let `Λ ≥ 0` and `ε > 0`. There are constants `δ > 0` and
`r₀` such that for `r ≥ r₀` and every solution with forcing bounded by `Λ`, every point `z` at which
the canonical component `α` satisfies `|α(z)| ≤ δ` has a zero of `α` at distance less than
`ε / √r`. So `|α| > δ` at distance at least `ε / √r` from the zeros. -/
theorem exists_forall_exists_eq_zero_dist_lt_of_isLargeParameterSolution {Λ ε : ℝ} (hΛ : 0 ≤ Λ)
    (hε : 0 < ε) :
    ∃ δ > 0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r → ∀ {θ : SmoothForm I M ℝ 1} {η : SmoothForm I M ℝ 2}
      {χ : Π y : M, V y}, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) r Λ θ η χ →
      ∀ {α : Π y : M, L y}, (∀ y, ν y (α y) = P y (χ y)) →
      ∀ z, ‖α z‖ ≤ δ → ∃ y, α y = 0 ∧ dist y z < ε / √r := by
  -- The projection `q` of `V` to `L` is the adjoint of the inclusion `ν`.
  let gL := ContMDiffRiemannianMetric.ofInnerProductSpace I ∞ F' L
  let gV := ContMDiffRiemannianMetric.ofInnerProductSpace I ∞ F V
  let q (x : M) : V x →L[ℝ] L x := gL.adjoint gV x (ν x)
  have hq : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F')) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F') (E := fun y ↦ V y →L[ℝ] L y) x (q x)) :=
    (gL.contMDiff_adjoint gV).clm_bundle_apply hν.contMDiff
  have hadj (x : M) (a : L x) (s : V x) : ⟪ν x a, s⟫_ℝ = ⟪a, q x s⟫_ℝ := by
    have h := gL.inner_adjoint_apply gV x (ν x) s a
    rw [ContMDiffRiemannianMetric.ofInnerProductSpace_inner,
      ContMDiffRiemannianMetric.ofInnerProductSpace_inner] at h
    rw [real_inner_comm, ← h, real_inner_comm]
  have hqν (x : M) (a : L x) : q x (ν x a) = a := ext_inner_left ℝ fun b ↦ by
    rw [← hadj, hν.inner_apply_apply]
  have hqP (x : M) (s : V x) : q x (P x s) = q x s := ext_inner_left ℝ fun b ↦ by
    rw [← hadj, ← hadj, ← hPadj, hν.proj_apply]
  have hqκ (x : M) (s : V x) (ψ : positiveHalfSpinors o ρ) (hs : κ x s = ψ) :
      κ x (ν x (q x s)) = cliffordProjection o ρ (Ω x) ψ := by
    obtain ⟨a, ha⟩ := hν.exists_apply_eq hQ hρ h₂ (Fact.out : finrank ℝ U = 4).symm
      (fun y ↦ hjo.hodgeStar_eq_self_of_inner_eq_kahlerTwoForm o (hτo y) (hΩω y)) hκJ hPκ hL
      (hs ▸ ψ.property)
    rw [← hqP, ← ha, hqν, ha, hPκ x s ψ hs]
  obtain ⟨δ, hδ, r₀, hr₀, hloc⟩ :=
    exists_forall_exists_apply_eq_zero_dist_lt_of_isLargeParameterSolution o hQ hρ h₂ hcov hcomp hcd
      hJs hJp hτo hκc hκJ hjo hω hΩω hν.contMDiff hq hqν hadj hν.mem_positiveHalfSpinors hqκ hΛ hε
  refine ⟨δ, hδ, r₀, hr₀, fun r hr θ η χ h α hαχ z hz ↦ ?_⟩
  have hqα (y : M) : q y (χ y) = α y := by rw [← hqP, ← hαχ, hqν]
  simpa only [hqα] using hloc r hr h z (by rwa [hqα])

end TauCeti.SeibergWitten
