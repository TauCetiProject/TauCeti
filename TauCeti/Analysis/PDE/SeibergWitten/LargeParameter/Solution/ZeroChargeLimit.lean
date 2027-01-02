/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Canonical.Line.Inclusion
public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Solution.Symplectic
public import TauCeti.Geometry.Manifold.Current.FormCurrent
public import TauCeti.Geometry.Manifold.Current.Mass
public import TauCeti.Geometry.Manifold.Current.Positive.ConeDefect
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Support
public import TauCeti.Geometry.Symplectic.Manifold.LimitZeroCharge
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.MetricSpace.Closeds
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.CutoffCurrent
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DiscCharge.Limit
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DiscCharge.Positivity
import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Solution.CanonicalLine
import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Solution.PositiveLimit
import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Solution.SupportLimit
import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Solution.WeakLimit
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.SmoothTransition.Step
import TauCeti.Geometry.Manifold.Current.Coefficients
import TauCeti.Geometry.Manifold.Current.Mass.SequentialCompactness
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.MetricAdjoint
import TauCeti.Topology.MapClusterPt
import TauCeti.Topology.MetricSpace.Closeds

/-!
# Limits of the zero sets and of the disc charges of large-parameter solutions

On a closed symplectic four-manifold `(M, ω)` with a compatible almost complex structure `j`, take
solutions `(χ n, θ n)` of the Seiberg–Witten equations perturbed by `r n ω`, with bounded forcing
(`TauCeti.SeibergWitten.IsLargeParameterSolution`) and `r n → ∞`. Their components in the canonical
line are sections `α n` of a Hermitian line `L`, with `ν α = P χ` for the inclusion `ν` of `L` as
the canonical line (`TauCeti.SeibergWitten.IsCanonicalLineInclusion`), and `L` carries the
connections `∇^L + θ n ⊗ J_L`, of curvature `F_a`. Let the zero sets of `α n` converge to a closed
set `Z₀` in the Hausdorff distance.

* **Vacuum.** A point with `|α n| ≤ δ` lies within `1 / √(r n)` of a zero of `α n`, for one
  `δ > 0`. So `|α n| > δ` eventually, on every compact set which misses `Z₀`.
* **Support of the limit current.** Take a cutoff `ψ` with `ψ = 1` on `[δ², ∞)`. The current of
  `Θ = i F_a + d(ψ(|α|²) τ)` has the same weak limits as that of `i F_a`, and it vanishes where
  `|α| > δ`. So every weak limit `T` of the currents `ζ ↦ ∫ (i F_a / 2π) ∧ ζ` has support in `Z₀`.
* **Zero charges.** If the currents converge on test forms, then the coefficients of `Θ` converge as
  distributions in the charts
  (`TauCeti.Manifold.Orientation.exists_tendsto_integral_mul_inChartAt`).
  The framed charge of a disc is the integral of `Θ` over it, up to `2π`. It is an integer, so it
  stabilizes, and the `α n` are a section zero-charge limit with support `Z₀`
  (`TauCeti.IsSectionZeroChargeLimit`).

* **Positivity.** In the same situation, `Z₀` is the support of `T`. The cone defects of `Θ` tend to
  zero in `L¹`, so near a `j`-holomorphic disc through a point of `Z₀` there are `j`-holomorphic
  discs on which `Θ` has positive integral. Therefore the limit zero charge of a `j`-holomorphic
  disc whose preimage of `Z₀` is nonempty, compact and countable is positive.

Here `Z₀` is a closed set of finite two-dimensional Hausdorff measure. It is not shown to be a
`j`-holomorphic curve, and the limit charges are not shown to be positive on `j`-holomorphic discs
whose preimage of `Z₀` is uncountable.

## Main results

* `TauCeti.SeibergWitten.`
  `exists_forall_eventually_lt_norm_of_tendsto_of_isLargeParameterSolution`: the vacuum off `Z₀`.
* `TauCeti.SeibergWitten.dsupport_subset_of_mapClusterPt_of_tendsto_of_isLargeParameterSolution`:
  the support of the limit current.
* `TauCeti.SeibergWitten.isSectionZeroChargeLimit_of_tendsto_of_isLargeParameterSolution`: the
  stabilization of the zero charges.
* `TauCeti.SeibergWitten.limitSectionZeroCharge_pos_of_tendsto_of_isLargeParameterSolution`: the
  positivity of the limit charges.
* `TauCeti.SeibergWitten.`
  `exists_forall_exists_strictMono_isSectionZeroChargeLimit_of_isLargeParameterSolution`: a
  subsequence along which the currents, the zero sets and the zero charges all converge.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Sections 5 and 6.
-/

public section

noncomputable section

open Bundle CliffordAlgebra Filter Module MeasureTheory Metric TauCeti.Manifold CovariantDerivative
  Set TopologicalSpace Topology
open scoped Complex.UnitDisc ContDiff InnerProductSpace Manifold NNReal Real RealInnerProductSpace

namespace TauCeti.SeibergWitten

/-- A smooth step which vanishes near `0` and is `1` from `min (δ ^ 2) 1` on. As a function of
`‖α‖ ^ 2`, it is `1` wherever `δ ≤ ‖α‖`. -/
private theorem exists_vacuum_cutoff {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ Monotone ψ ∧ (∀ s, ψ s ∈ Icc (0 : ℝ) 1) ∧ ψ =ᶠ[𝓝 0] 0 ∧
      ψ 1 = 1 ∧ ∀ s, min (δ ^ 2) 1 ≤ s → ψ s = 1 := by
  have hab : min (δ ^ 2) 1 / 2 < min (δ ^ 2) 1 := half_lt_self (by positivity)
  exact ⟨smoothStep (min (δ ^ 2) 1 / 2) (min (δ ^ 2) 1), contDiff_smoothStep _ _,
    monotone_smoothStep hab.le, smoothStep_mem_Icc _ _,
    (gt_mem_nhds (by positivity)).mono fun s hs ↦ smoothStep_of_le_left hab.le hs.le,
    smoothStep_of_right_le hab (min_le_right _ _), fun s hs ↦ smoothStep_of_right_le hab hs⟩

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

section Line

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {L : M → Type*} [TopologicalSpace (TotalSpace F' L)]
  [∀ x, NormedAddCommGroup (L x)] [∀ x, InnerProductSpace ℝ (L x)]
  [FiberBundle F' L] [VectorBundle ℝ F' L] [ContMDiffVectorBundle ∞ F' L I]
  [IsContMDiffRiemannianBundle I ∞ F' L]
  {JL : Π x : M, L x →L[ℝ] L x} {ν : Π x : M, L x →L[ℝ] V x}
  {covL : _root_.CovariantDerivative I F' L}
  -- The Hermitian line whose tensor product with the canonical line is `P V`.
  (hL : covL.IsHermitianLine JL) (hν : IsCanonicalLineInclusion o ρ cov covL J P JL κ ν)

/-! ### The vacuum off the limit of the zero sets -/

include hQ hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hω hΩω hPκ hL hν

omit hP hPP hPJ in
/-- **The vacuum off the limit of the zero sets.** On a closed symplectic four-manifold with a
compatible metric, for every `Λ ≥ 0` there is a threshold `δ > 0` with the following property. Take
solutions with forcing bounded by `Λ` along a filter with `r → ∞`, and let `α` be the sections of
the Hermitian line `L` with `ν α = P χ`. If closed sets `Z n` containing the zeros of `α n` converge
to `Z₀` in the Hausdorff distance, then `|α n| > δ` eventually, on every compact set which
misses `Z₀`. The threshold does not depend on the solutions or on `Z₀`. -/
theorem exists_forall_eventually_lt_norm_of_tendsto_of_isLargeParameterSolution {Λ : ℝ}
    (hΛ : 0 ≤ Λ) :
    ∃ δ > 0, ∀ {ι : Type*} {l : Filter ι} {r : ι → ℝ} {θ : ι → SmoothForm I M ℝ 1}
      {η : ι → SmoothForm I M ℝ 2} {χ : ι → Π y : M, V y} {α : ι → Π y : M, L y}
      {Z : ι → Closeds M} {Z₀ : Closeds M}, Tendsto r l atTop →
      (∀ᶠ n in l, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) (r n) Λ (θ n) (η n) (χ n)) →
      (∀ᶠ n in l, ∀ y, ν y (α n y) = P y (χ n y)) →
      (∀ᶠ n in l, {y | α n y = 0} ⊆ Z n) → Tendsto Z l (𝓝 Z₀) →
      ∀ K, IsCompact K → Disjoint K (Z₀ : Set M) → ∀ᶠ n in l, ∀ y ∈ K, δ < ‖α n y‖ := by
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
  obtain ⟨δ, hδ, r₀, -, hloc⟩ :=
    exists_forall_exists_apply_eq_zero_dist_lt_of_isLargeParameterSolution o hQ hρ h₂ hcov hcomp hcd
      hJs hJp hτo hκc hκJ hjo hω hΩω hν.contMDiff hq hqν hadj hν.mem_positiveHalfSpinors hqκ hΛ
      one_pos
  refine ⟨δ, hδ, fun {ι l r θ η χ α Z Z₀} hr h hαχ hZ hlim K hK hKZ ↦ ?_⟩
  obtain ⟨ε, hε, hsep⟩ := hK.exists_pos_eventually_le_dist_of_isKuratowskiLimit
    hlim.isKuratowskiLimit hKZ
  -- A point of `K` with `|α n| ≤ δ` would be close to a zero of `α n`, and so to `Z n`.
  have hr' : ∀ᶠ n in l, 1 / √(r n) < ε :=
    ((Real.tendsto_div_sqrt_atTop 1).comp hr).eventually_lt_const hε
  filter_upwards [h, hαχ, hZ, hr', hsep, hr.eventually_ge_atTop r₀]
    with n hn hαn hZn hrn hsepn hr₀n y hy
  by_contra! hle
  have hqα (y : M) : q y (χ n y) = α n y := by rw [← hqP, ← hαn, hqν]
  obtain ⟨z, hz, hzy⟩ := hloc (r n) hr₀n hn y (by rwa [hqα])
  linarith [hsepn y hy z (hZn (show α n z = 0 by rw [← hqα, hz])), dist_comm y z]

/-! ### The limit current -/

variable [MeasurableSpace M] [BorelSpace M] [ContMDiffCovariantDerivative covL ∞]

/-- If the normalized curvature currents of solutions converge to `T`, then their cutoff currents
converge to `2π T`: they have bounded mass, and the same weak cluster points up to that factor. -/
private theorem tendsto_formCurrent_cutoffCurrent {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψm : Monotone ψ) (hψI : ∀ s, ψ s ∈ Icc (0 : ℝ) 1) (hψ₁ : ψ 1 = 1) (hψ₀ : ψ =ᶠ[𝓝 0] 0)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) {ι : Type*} {l : Filter ι} {r : ι → ℝ} (hr : Tendsto r l atTop)
    {θ : ι → SmoothForm I M ℝ 1} {η : ι → SmoothForm I M ℝ 2} {χ : ι → Π y : M, V y}
    (h : ∀ n, IsLargeParameterSolution o ρ oM cov c J κ
      (j.kahlerTwoForm hjo.inner_apply_apply) (r n) Λ (θ n) (η n) (χ n))
    {α : ι → Π y : M, L y} (hα : ∀ n, CMDiff ∞ (T% (α n)))
    (hαχ : ∀ n y, ν y (α n y) = P y (χ n y)) {T : Current I M 2}
    (hT :
      haveI := fun n ↦ contMDiffCovariantDerivative_addOneForm_smulRightOneForm
        (inferInstance : ContMDiffCovariantDerivative covL ∞) (θ n) hL.contMDiff
      ∀ ζ, Tendsto (fun n ↦ ((2 * π)⁻¹ • oM.formCurrent
        (-(covL.addOneForm (smulRightOneForm (θ n) JL)).lineCurvatureForm JL)) ζ) l (𝓝 (T ζ)))
    (ζ : TestForm I M 2) :
    haveI := fun n ↦ contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (inferInstance : ContMDiffCovariantDerivative covL ∞) (θ n) hL.contMDiff
    Tendsto (fun n ↦ oM.formCurrent (j := 2) (l := 2)
      ((covL.addOneForm (smulRightOneForm (θ n) JL)).cutoffCurrent JL ψ (α n)) ζ) l
        (𝓝 (2 * π * T ζ)) := by
  have := fun n ↦ contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative covL ∞) (θ n) hL.contMDiff
  obtain ⟨C, r₀, -, hC⟩ :=
    exists_forall_lintegral_coneDefect_cutoffCurrent_le_and_mass_le_of_isLargeParameterSolution o hQ
      hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν hψ hψm hψI hψ₁
      hψ₀ hΛ
  have hπ : (2 * π)⁻¹ ≠ 0 := by positivity
  refine (tendsto_pi_nhds (g := fun ζ ↦ 2 * π * T ζ)).1
    ((Current.isCompact_image_coe_mass_le C).tendsto_nhds_of_unique_mapClusterPt
      ((hr.eventually_ge_atTop r₀).mono fun n hn ↦
        mem_image_of_mem _ (hC (r n) hn (h n) (hα n) (hαχ n)).2) fun S _ hS ↦ ?_) ζ
  have hS' := (mapClusterPt_formCurrent_cutoffCurrent_iff_of_isLargeParameterSolution o hQ hρ h₂
    hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν hψ hψm hψI hψ₁ hψ₀ hΛ
    hr h hα hαχ (S := (2 * π)⁻¹ • S)).1 (by
      simp only [FunLike.coe_smul]
      exact (mapClusterPt_const_smul_iff₀ hπ).2 hS)
  -- The curvature currents converge to `T`, so `T` is their only cluster point.
  have hST : (2 * π)⁻¹ • S = ⇑T := by
    obtain ⟨U, hU, hUS⟩ := mapClusterPt_iff_ultrafilter.1 hS'
    exact tendsto_nhds_unique hUS ((tendsto_pi_nhds.2 hT).mono_left hU)
  ext ζ
  rw [← hST, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (by positivity)]

/-- **The limit current is supported in the limit of the zero sets.** Take solutions with forcing
bounded by `Λ` along a filter with `r → ∞`, and let `α` be the sections of the Hermitian line `L`
with `ν α = P χ`. If closed sets `Z n` containing the zeros of `α n` converge to `Z₀` in the
Hausdorff distance, then every weak cluster point `T` of the currents `ζ ↦ ∫ (i F_a / 2π) ∧ ζ` has
support in `Z₀`. -/
theorem dsupport_subset_of_mapClusterPt_of_tendsto_of_isLargeParameterSolution {Λ : ℝ}
    (hΛ : 0 ≤ Λ) {ι : Type*} {l : Filter ι} {r : ι → ℝ} (hr : Tendsto r l atTop)
    {θ : ι → SmoothForm I M ℝ 1} {η : ι → SmoothForm I M ℝ 2} {χ : ι → Π y : M, V y}
    (h : ∀ n, IsLargeParameterSolution o ρ oM cov c J κ
      (j.kahlerTwoForm hjo.inner_apply_apply) (r n) Λ (θ n) (η n) (χ n))
    {α : ι → Π y : M, L y} (hα : ∀ n, CMDiff ∞ (T% (α n)))
    (hαχ : ∀ n y, ν y (α n y) = P y (χ n y)) {Z : ι → Closeds M} {Z₀ : Closeds M}
    (hZ : ∀ᶠ n in l, {y | α n y = 0} ⊆ Z n) (hlim : Tendsto Z l (𝓝 Z₀)) {T : Current I M 2}
    (hT :
      haveI := fun n ↦ contMDiffCovariantDerivative_addOneForm_smulRightOneForm
        (inferInstance : ContMDiffCovariantDerivative covL ∞) (θ n) hL.contMDiff
      MapClusterPt (⇑T) l (fun n ↦ ⇑((2 * π)⁻¹ • oM.formCurrent
        (-(covL.addOneForm (smulRightOneForm (θ n) JL)).lineCurvatureForm JL)))) :
    BundleTest.dsupport T ⊆ Z₀ := by
  have := fun n ↦ contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative covL ∞) (θ n) hL.contMDiff
  obtain ⟨δ, hδ, hvac⟩ := exists_forall_eventually_lt_norm_of_tendsto_of_isLargeParameterSolution o
    hQ hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hPadj hjo hω hΩω hPκ hL hν hΛ
  obtain ⟨ψ, hψ, hψm, hψI, hψ₀, hψ₁, hψδ⟩ := exists_vacuum_cutoff hδ
  obtain ⟨U, hU, hUT⟩ := mapClusterPt_iff_ultrafilter.1 hT
  suffices hv : BundleTest.IsVanishingOn T (Z₀ : Set M)ᶜ from
    disjoint_compl_left_iff_subset.1 (hv.disjoint_dsupport Z₀.isClosed.isOpen_compl)
  refine BundleTest.isVanishingOn_iff.2 fun ζ hζ ↦ ?_
  -- The cutoff currents vanish on `ζ` as soon as the support of `ζ` lies in the vacuum.
  have hzero : ∀ᶠ n in (U : Filter ι), oM.formCurrent (j := 2) (l := 2)
      ((covL.addOneForm (smulRightOneForm (θ n) JL)).cutoffCurrent JL ψ (α n)) ζ = 0 := by
    filter_upwards [hU (hvac hr (.of_forall h) (.of_forall hαχ) hZ hlim _ ζ.isCompact_tsupport
      (subset_compl_iff_disjoint_right.1 hζ))] with n hn
    have hLθ := hL.addOneForm_smulRightOneForm (θ n)
    rw [Manifold.Orientation.formCurrent_apply oM ((isSmoothForm_def ∞ _).1
      (hLθ.isSmoothForm_cutoffCurrent (hα n) hψ hψ₀)).continuous]
    refine (congrArg _ (funext fun x ↦ ?_)).trans (integralTopForm_zero oM)
    rw [RoughForm.wedge_def, RoughForm.wedgeWith_apply']
    by_cases hx : x ∈ closure {x | ζ x ≠ 0}
    · have hδx : min (δ ^ 2) 1 < ‖α n x‖ ^ 2 :=
        (min_le_left _ _).trans_lt (pow_lt_pow_left₀ (hn x hx) hδ.le two_ne_zero)
      rw [hLθ.cutoffCurrent_eq_zero (hα n) (norm_pos_iff.1 (hδ.trans (hn x hx)))
        ((lt_mem_nhds hδx).mono fun s hs ↦ hψδ s hs.le)]
      exact ContinuousAlternatingMap.pairedWedge_zero_left _ _ _
    · rw [show TestForm.formEquiv ζ x = 0 from TestForm.formEquiv_apply_eq_zero_iff.2
        (not_not.1 fun h ↦ hx (subset_closure h))]
      exact ContinuousAlternatingMap.pairedWedge_zero_right _ _ _
  have h₁ := tendsto_formCurrent_cutoffCurrent o hQ hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP
    hPadj hPP hPJ hjo hω hΩω hPκ hL hν hψ hψm hψI hψ₁ hψ₀ hΛ (hr.mono_left hU) h hα hαχ
    (tendsto_pi_nhds.1 hUT) ζ
  have h₂ := tendsto_nhds_unique (tendsto_const_nhds.congr' (hzero.mono fun n hn ↦ hn.symm)) h₁
  exact (mul_eq_zero.1 h₂.symm).resolve_left (by positivity)

end Line

/-! ### The zero charges of discs -/

section Complex

variable {L : M → Type*} [TopologicalSpace (TotalSpace ℂ L)]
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

/-- **The zero charges of the canonical components stabilize.** Take solutions with forcing bounded
by `Λ` along a filter with `r → ∞`, and let `α` be the sections of the Hermitian line `L` with
`ν α = P χ`. If the currents `ζ ↦ ∫ (i F_a / 2π) ∧ ζ` converge on every test form, and closed sets
`Z n` containing the zeros of `α n` converge to `Z₀` in the Hausdorff distance, then the `α n` are a
section zero-charge limit with support `Z₀`: they eventually vanish nowhere on every compact set
which misses `Z₀`, and the zero charges of a disc which meets `Z₀` only away from its boundary are
eventually constant. -/
theorem isSectionZeroChargeLimit_of_tendsto_of_isLargeParameterSolution {Λ : ℝ} (hΛ : 0 ≤ Λ)
    {ι : Type*} {l : Filter ι} {r : ι → ℝ} (hr : Tendsto r l atTop)
    {θ : ι → SmoothForm I M ℝ 1} {η : ι → SmoothForm I M ℝ 2} {χ : ι → Π y : M, V y}
    (h : ∀ n, IsLargeParameterSolution o ρ oM cov c J κ
      (j.kahlerTwoForm hjo.inner_apply_apply) (r n) Λ (θ n) (η n) (χ n))
    {α : ι → Π y : M, L y} (hα : ∀ n, ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞
      fun x ↦ TotalSpace.mk' ℂ (E := L) x (α n x))
    (hαχ : ∀ n y, ν y (α n y) = P y (χ n y)) {Z : ι → Closeds M} {Z₀ : Closeds M}
    (hZ : ∀ᶠ n in l, {y | α n y = 0} ⊆ Z n) (hlim : Tendsto Z l (𝓝 Z₀)) {T : Current I M 2}
    (hT :
      haveI := fun n ↦ contMDiffCovariantDerivative_addOneForm_smulRightOneForm
        (inferInstance : ContMDiffCovariantDerivative covL ∞) (θ n) hL.contMDiff
      ∀ ζ, Tendsto (fun n ↦ ((2 * π)⁻¹ • oM.formCurrent
        (-(covL.addOneForm (smulRightOneForm (θ n) JL)).lineCurvatureForm JL)) ζ) l (𝓝 (T ζ))) :
    IsSectionZeroChargeLimit l
      (fun n ↦ ⟨fun x ↦ TotalSpace.mk' ℂ x (α n x), (hα n).continuous⟩) Z₀ := by
  have := fun n ↦ contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative covL ∞) (θ n) hL.contMDiff
  obtain ⟨δ, hδ, hvac⟩ := exists_forall_eventually_lt_norm_of_tendsto_of_isLargeParameterSolution o
    hQ hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hPadj hjo hω hΩω hPκ hL hν hΛ
  obtain ⟨ψ, hψ, hψm, hψI, hψ₀, hψ₁, hψδ⟩ := exists_vacuum_cutoff hδ
  have hLθ (n : ι) := hL.addOneForm_smulRightOneForm (θ n)
  borelize E
  refine CovariantDerivative.IsHermitianLine.isSectionZeroChargeLimit_of_tendsto hLθ hJL hα hψ hψ₀
    (ν := (finBasis ℝ E).addHaar) (fun y φ hφ hφc hφs m ↦
      oM.exists_tendsto_integral_mul_inChartAt (fun n ↦ ((isSmoothForm_def ∞ _).1
        ((hLθ n).isSmoothForm_cutoffCurrent (hα n) hψ hψ₀)).continuous)
        (fun ζ ↦ ⟨_, tendsto_formCurrent_cutoffCurrent o hQ hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ
          hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν hψ hψm hψI hψ₁ hψ₀ hΛ hr h hα hαχ hT ζ⟩)
        _ y hφ hφc hφs m) fun y hy ↦ ?_
  -- A compact neighbourhood of `y` which misses `Z₀` is eventually in the vacuum.
  obtain ⟨K, hKy, hKZ, hK⟩ := local_compact_nhds (Z₀.isClosed.isOpen_compl.mem_nhds hy)
  refine ⟨K, hKy, ?_⟩
  filter_upwards [hvac hr (.of_forall h) (.of_forall hαχ) hZ hlim K hK
    (subset_compl_iff_disjoint_right.1 hKZ)] with n hn x hx
  exact hψδ _ ((min_le_left _ _).trans (pow_le_pow_left₀ hδ.le (hn x hx).le 2))

/-- **The limit charges of large-parameter solutions are positive.** Take solutions with forcing
bounded by `Λ` along a filter with `r → ∞`, and let `α` be the sections of the Hermitian line `L`
with `ν α = P χ`. Suppose that the currents `ζ ↦ ∫ (i F_a / 2π) ∧ ζ` converge on every test form,
and that the zero sets `Z n` of `α n` converge to `Z₀` in the Hausdorff distance. Let `σ` be a
`j`-holomorphic disc whose preimage of `Z₀` is compact, countable and nonempty. Then the limit zero
charge of `σ` is positive. -/
theorem limitSectionZeroCharge_pos_of_tendsto_of_isLargeParameterSolution {Λ : ℝ} (hΛ : 0 ≤ Λ)
    {ι : Type*} {l : Filter ι} [l.NeBot] {r : ι → ℝ} (hr : Tendsto r l atTop)
    {θ : ι → SmoothForm I M ℝ 1} {η : ι → SmoothForm I M ℝ 2} {χ : ι → Π y : M, V y}
    (h : ∀ n, IsLargeParameterSolution o ρ oM cov c J κ
      (j.kahlerTwoForm hjo.inner_apply_apply) (r n) Λ (θ n) (η n) (χ n))
    {α : ι → Π y : M, L y} (hα : ∀ n, ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞
      fun x ↦ TotalSpace.mk' ℂ (E := L) x (α n x))
    (hαχ : ∀ n y, ν y (α n y) = P y (χ n y)) {Z : ι → Closeds M} {Z₀ : Closeds M}
    (hZ : ∀ n, (Z n : Set M) = {y | α n y = 0}) (hlim : Tendsto Z l (𝓝 Z₀)) {T : Current I M 2}
    (hT :
      haveI := fun n ↦ contMDiffCovariantDerivative_addOneForm_smulRightOneForm
        (inferInstance : ContMDiffCovariantDerivative covL ∞) (θ n) hL.contMDiff
      ∀ ζ, Tendsto (fun n ↦ ((2 * π)⁻¹ • oM.formCurrent
        (-(covL.addOneForm (smulRightOneForm (θ n) JL)).lineCurvatureForm JL)) ζ) l (𝓝 (T ζ)))
    {σ : C(𝔻, M)} {u : ℂ → M} (hσu : ∀ z : 𝔻, u z = σ z)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 1 u (ball 0 1))
    (hju : IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth j u
      (ball 0 1)) (hσ : IsCompact (σ ⁻¹' Z₀)) (hcount : (σ ⁻¹' Z₀).Countable)
    (hne : (σ ⁻¹' Z₀).Nonempty) :
    0 < limitSectionZeroCharge l
      (fun n ↦ ⟨fun x ↦ TotalSpace.mk' ℂ x (α n x), (hα n).continuous⟩) Z₀ σ := by
  have := fun n ↦ contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative covL ∞) (θ n) hL.contMDiff
  have hZ' : ∀ᶠ n in l, {y | α n y = 0} ⊆ Z n := .of_forall fun n ↦ (hZ n).ge
  obtain ⟨δ, hδ, hvac⟩ := exists_forall_eventually_lt_norm_of_tendsto_of_isLargeParameterSolution o
    hQ hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hPadj hjo hω hΩω hPκ hL hν hΛ
  obtain ⟨ψ, hψ, hψm, hψI, hψ₀, hψ₁, hψδ⟩ := exists_vacuum_cutoff hδ
  obtain ⟨C, r₀, -, hC⟩ :=
    exists_forall_lintegral_coneDefect_cutoffCurrent_le_and_mass_le_of_isLargeParameterSolution o hQ
      hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν hψ hψm hψI hψ₁
      hψ₀ hΛ
  have hdef := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ENNReal.tendsto_ofReal ((Real.tendsto_div_sqrt_atTop (C : ℝ)).comp hr))
    (.of_forall fun _ ↦ zero_le) ((hr.eventually_ge_atTop r₀).mono fun n hn ↦
      (hC (r n) hn (h n) (hα n) (hαχ n)).1)
  have hsupp : BundleTest.dsupport T = Z₀ :=
    dsupport_eq_of_mapClusterPt_formCurrent_lineCurvatureForm o hQ hρ h₂ hcov hcomp hcd hJs hJp hτo
      hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν hΛ hr h hα hαχ
      (by simpa only [← hZ] using hlim.isKuratowskiLimit) (tendsto_pi_nhds.2 hT).mapClusterPt
  refine CovariantDerivative.IsHermitianLine.limitSectionZeroCharge_pos_of_countable
    (fun n ↦ hL.addOneForm_smulRightOneForm (θ n)) hJL hα hψ hψ₀ Z₀.isClosed (fun K hK hKZ ↦ ?_)
    (isSectionZeroChargeLimit_of_tendsto_of_isLargeParameterSolution o hQ hρ h₂ hcov hcomp hcd
      hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hJL hν hΛ hr h hα hαχ hZ' hlim hT) hjo
    (fun K _ ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdef
      (fun _ ↦ zero_le) fun n ↦ setLIntegral_le_lintegral _ _)
    (T := (2 * π) • T) (tendsto_formCurrent_cutoffCurrent o hQ hρ h₂ hcov hcomp hcd hJs hJp hτo hκc
      hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν hψ hψm hψI hψ₁ hψ₀ hΛ hr h hα hαχ hT)
    hσu hu hju hσ hcount hne ?_
  · filter_upwards [hvac hr (.of_forall h) (.of_forall hαχ) hZ' hlim K hK hKZ] with n hn y hy
    have hδy : min (δ ^ 2) 1 < ‖α n y‖ ^ 2 :=
      (min_le_left _ _).trans_lt (pow_lt_pow_left₀ (hn y hy) hδ.le two_ne_zero)
    exact ⟨norm_pos_iff.1 (hδ.trans (hn y hy)),
      (lt_mem_nhds hδy).mono fun s hs ↦ hψδ s hs.le⟩
  · -- The current `2π T` has the same support as `T`.
    rw [← hsupp]
    refine BundleTest.dsupport_subset_dsupport fun U _ hU ↦ BundleTest.isVanishingOn_iff.2
      fun ζ hζ ↦ ?_
    have h1 := BundleTest.isVanishingOn_iff.1 hU ζ hζ
    rw [_root_.smul_apply, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left (by positivity)

/-- **Limits of large-parameter solutions with their zero charges.** On a closed symplectic
four-manifold `(M, ω)` with a compatible almost complex structure `j`, take a sequence of solutions
with forcing bounded by `Λ` and `r → ∞`, the sections `α n` of the Hermitian line `L` with
`ν α = P χ`, and their zero sets `Z n`. Along a subsequence

* the currents `ζ ↦ ∫ (i F_a / 2π) ∧ ζ` converge on every test form to a closed current `T`, which
  is positive for `j`, with `T(ω) = -(2π)⁻¹ ∫ f ∧ ω` for the curvature form `f` of `L`;
* the zero sets converge in the Hausdorff distance to a closed set `Z₀`, which contains the support
  of `T`;
* the `α n` are a section zero-charge limit with support `Z₀`.

The mass of `T` and the two-dimensional Hausdorff measure of `Z₀` are at most `N`, which does not
depend on the sequence. -/
theorem exists_forall_exists_strictMono_isSectionZeroChargeLimit_of_isLargeParameterSolution {Λ : ℝ}
    (hΛ : 0 ≤ Λ) :
    ∃ N : ℝ≥0, ∀ {r : ℕ → ℝ} {θ : ℕ → SmoothForm I M ℝ 1} {η : ℕ → SmoothForm I M ℝ 2}
      {χ : ℕ → Π y : M, V y} {α : ℕ → Π y : M, L y} {Z : ℕ → Closeds M}, Tendsto r atTop atTop →
      (∀ n, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) (r n) Λ (θ n) (η n) (χ n)) →
      ∀ hα : ∀ n, ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun x ↦ TotalSpace.mk' ℂ (E := L) x (α n x),
      (∀ n y, ν y (α n y) = P y (χ n y)) →
      (∀ n, (Z n : Set M) = {y | α n y = 0}) →
      haveI := fun n ↦ contMDiffCovariantDerivative_addOneForm_smulRightOneForm
        (inferInstance : ContMDiffCovariantDerivative covL ∞) (θ n) hL.contMDiff
      ∃ (φ : ℕ → ℕ) (T : Current I M 2) (Z₀ : Closeds M), StrictMono φ ∧
        (∀ ζ, Tendsto (fun n ↦ ((2 * π)⁻¹ • oM.formCurrent
          (-(covL.addOneForm (smulRightOneForm (θ (φ n)) JL)).lineCurvatureForm JL)) ζ) atTop
            (𝓝 (T ζ))) ∧
        Tendsto (fun n ↦ Z (φ n)) atTop (𝓝 Z₀) ∧
        Current.boundaryCLM T = 0 ∧ Current.IsPositive j T ∧
        T (TestForm.ofSmoothForm (j.kahlerTwoForm hjo.inner_apply_apply)
          (isClosed_tsupport _).isCompact) = -((2 * π)⁻¹ * integralTopForm oM
            ((covL.lineCurvatureForm JL).wedge (j.kahlerTwoForm hjo.inner_apply_apply).val)) ∧
        BundleTest.dsupport T ⊆ Z₀ ∧ Current.mass T ≤ N ∧ μH[2] (Z₀ : Set M) ≤ N ∧
        IsSectionZeroChargeLimit atTop
          (fun n ↦ ⟨fun x ↦ TotalSpace.mk' ℂ x (α (φ n) x), (hα (φ n)).continuous⟩) Z₀ := by
  obtain ⟨C, r₀, -, hC⟩ :=
    exists_forall_mass_formCurrent_lineCurvatureForm_le_of_isLargeParameterSolution o hQ hρ h₂ hcov
      hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hΛ
  obtain ⟨N, hN⟩ := exists_forall_hausdorffMeasure_le_of_tendsto_of_isLargeParameterSolution o hQ hρ
    h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hΛ zero_lt_one
  obtain ⟨_, hpos⟩ := exists_forall_isPositive_of_mapClusterPt_formCurrent_lineCurvatureForm o hQ hρ
    h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν
  refine ⟨max C N, fun {r θ η χ α Z} hr h hα hαχ hZ ↦ ?_⟩
  -- From some index `m` on, the currents have mass at most `C`.
  obtain ⟨m, hm⟩ := eventually_atTop.1 (hr.eventually_ge_atTop r₀)
  obtain ⟨T, φ₁, hTC, hφ₁, hT⟩ := Current.exists_strictMono_tendsto_of_mass_le
    fun n ↦ hC (r (n + m)) (hm _ (Nat.le_add_left m n)) (h (n + m))
  obtain ⟨Z₀, φ₂, hφ₂, hlim⟩ := CompactSpace.tendsto_subseq fun n ↦ Z (φ₁ n + m)
  have hφ : StrictMono fun n ↦ φ₁ (φ₂ n) + m := (hφ₁.comp hφ₂).add_const m
  have hrφ := hr.comp hφ.tendsto_atTop
  have hTφ := fun ζ ↦ (hT ζ).comp hφ₂.tendsto_atTop
  have hTc := (tendsto_pi_nhds.2 hTφ).mapClusterPt
  obtain ⟨hbd, hpT, hTω, -⟩ := hpos hΛ hrφ (fun n ↦ h _) hTc
  refine ⟨_, T, Z₀, hφ, hTφ, hlim, hbd, hpT, hTω, ?_, hTC.trans (by simp), ?_, ?_⟩
  · exact dsupport_subset_of_mapClusterPt_of_tendsto_of_isLargeParameterSolution o hQ hρ h₂ hcov
      hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν hΛ hrφ (fun n ↦ h _)
      (fun n ↦ hα _) (fun n ↦ hαχ _) (.of_forall fun n ↦ (hZ _).ge) hlim hTc
  · refine (hN hrφ (.of_forall fun n ↦ h _) (.of_forall fun n z hz ↦ ?_) hlim).trans (by simp)
    have hz' : α (φ₁ (φ₂ n) + m) z = 0 := by simpa [hZ] using hz
    simp [← hαχ, hz']
  · exact isSectionZeroChargeLimit_of_tendsto_of_isLargeParameterSolution o hQ hρ h₂ hcov hcomp hcd
      hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hJL hν hΛ hrφ (fun n ↦ h _)
      (fun n ↦ hα _) (fun n ↦ hαχ _) (.of_forall fun n ↦ (hZ _).ge) hlim hTφ

end Complex

end TauCeti.SeibergWitten
