/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DiscCharge.SliceMeasure
public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Solution.PositiveLimit
public import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Normal.Embedding
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DiscCharge.NormalSlice
import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Solution.Decay
import TauCeti.Geometry.Manifold.Riemannian.FormMetric

/-!
# Slices of large-parameter solutions by pseudoholomorphic normal discs

On a closed symplectic four-manifold `(M, ω)` with a compatible almost complex structure `j`, take a
solution `(χ, θ)` of the Seiberg–Witten equations perturbed by `r ω`, with bounded forcing
(`TauCeti.SeibergWitten.IsLargeParameterSolution`). Its component `P χ` on the canonical line is a
section `α` of a Hermitian line `(L, J_L, ∇^L)`
(`TauCeti.SeibergWitten.IsCanonicalLineInclusion`), on which the solution defines the connection
`∇ᵃ = ∇^L + θ ⊗ J_L`. Let `f` be its curvature form, so that `i F_a = -f`, and let
`Θ = i F_a + d(ψ(|α|²) τ)` be the cutoff current (`CovariantDerivative.cutoffCurrent`) for a smooth
nondecreasing cutoff `ψ` which is `0` near `0` and `1` on `[σ, ∞)`, for some `σ < 1`.

Let `Σ` be a compact embedded surface in `M` with `j`-invariant tangent spaces, and `Ψ` a tube of
pseudoholomorphic normal discs of radius `R` around it
(`TauCeti.SmoothEmbedding.IsNormalDiscTube`). This file bounds the slices of `Θ` by the dilated
discs `w ↦ Ψ(a w s)`, for `s` a unit normal class and `a > 0`. If no zero of `α` lies within
`A / √r` of the image of an annulus `ρ ≤ |w| < b`, then the normalized slice on `|w| ≤ ρ` is a
signed measure with mass an integer `m`, negative mass at most `C (a ρ)² / 2` and `k`-th moment at
most `(m + C (a ρ)²) ρᵏ`. The constants `A` and `C` do not depend on `r`, on the solution, on the
disc or on the scale `a`. So on discs of small radius the slices are positive measures of integer
mass, up to an error bounded by the square of the radius. The integer `m` may depend on the disc.

## The argument

The general bound `TauCeti.SmoothEmbedding.IsNormalDiscTube.exists_forall_exists_int_sliceMeasure`
needs an upper bound for `f(v, j v)`, a bound for `∂bar α`, and `ψ = 1` near `|α|²` on the annulus.

* The curvature form is `f = f₀ + dθ` for the fixed curvature form `f₀` of `∇^L`, which is bounded,
  and Taubes's Hermitian curvature theorem bounds `dθ(v, j v)` by `C |v|²`, although `dθ` is of
  size `r`.
* The Dirac equation gives `|∂bar α|² ≤ C (max (1 - |α|²) 0 + 1 / r) ≤ 2 C`.
* Where `|α|² ≤ σ` there is a zero of `α` at distance at most `A / √r`. So `|α|² > σ` on the
  annulus.

## Main results

* `TauCeti.SeibergWitten.`
  `exists_forall_lineCurvatureForm_apply_vecCons_self_apply_le_of_isLargeParameterSolution`:
  the Hermitian curvature theorem for the connection `∇ᵃ` on the line.
* `TauCeti.SeibergWitten.exists_forall_exists_int_sliceMeasure_of_isLargeParameterSolution`: mass,
  negative mass and moments of the slices by dilated normal discs.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Sections 3–5.
-/

public section

noncomputable section

open Bundle CliffordAlgebra Complex Filter Module MeasureTheory Metric TauCeti.Manifold
  CovariantDerivative Set
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace TauCeti.SeibergWitten

/-- A smooth nondecreasing cutoff which is `0` near `0`, `1` on `[σ, ∞)` and has values in `[0, 1]`
has bounded derivative. -/
private theorem exists_forall_deriv_mem_Icc {ψ : ℝ → ℝ} {σ : ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψm : Monotone ψ) (hψI : ∀ s, ψ s ∈ Icc (0 : ℝ) 1) (hψ₀ : ψ =ᶠ[𝓝 0] 0)
    (hψ₁ : ∀ s, σ ≤ s → ψ s = 1) : ∃ K, ∀ s, deriv ψ s ∈ Icc 0 K := by
  have hc : HasCompactSupport (deriv ψ) := by
    refine .intro (isCompact_Icc (a := (0 : ℝ)) (b := σ)) fun s hs ↦ ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at hs
    rcases hs with hs | hs
    · have h : ψ =ᶠ[𝓝 s] fun _ ↦ 0 := by
        filter_upwards [Iio_mem_nhds hs] with t ht
        exact le_antisymm ((hψm (le_of_lt ht)).trans_eq hψ₀.eq_of_nhds) (hψI t).1
      rw [h.deriv_eq, deriv_const]
    · have h : ψ =ᶠ[𝓝 s] fun _ ↦ 1 := by
        filter_upwards [Ioi_mem_nhds hs] with t ht using hψ₁ t (le_of_lt ht)
      rw [h.deriv_eq, deriv_const]
  obtain ⟨K, hK⟩ := hc.exists_bound_of_continuous (hψ.continuous_deriv (by simp))
  exact ⟨K, fun s ↦ ⟨hψm.deriv_nonneg, (Real.le_norm_self _).trans (hK s)⟩⟩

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

/-! ### The curvature -/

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

omit hν in
/-- **Taubes's Hermitian curvature theorem for the line of a solution.** On a closed symplectic
four-manifold with a compatible metric, for every `Λ ≥ 0` there are constants `C` and `r₀` such that
for `r ≥ r₀` and every solution `(χ, θ)` with forcing bounded by `Λ`, the curvature form `f` of the
connection `∇^L + θ ⊗ J_L` satisfies `f(v, j v) ≤ C |v|²` for every tangent vector `v`. Since
`i F_a = -f`, this bounds the Hermitian part of `i F_a` below. -/
theorem exists_forall_lineCurvatureForm_apply_vecCons_self_apply_le_of_isLargeParameterSolution
    {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ C > 0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r → ∀ {θ : SmoothForm I M ℝ 1} {η : SmoothForm I M ℝ 2}
      {χ : Π y : M, V y}, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) r Λ θ η χ →
      haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
        (inferInstance : ContMDiffCovariantDerivative covL ∞) θ hL.contMDiff
      ∀ x (v : TangentSpace I x),
        (covL.addOneForm (smulRightOneForm θ JL)).lineCurvatureForm JL x ![v, j x v] ≤
          C * ‖v‖ ^ 2 := by
  obtain ⟨C, hC, r₀, hr₀, hH⟩ :=
    exists_forall_apply_vecCons_self_apply_le_of_isLargeParameterSolution o hQ hρ h₂ hcov hcomp hcd
      hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hΛ
  let f₀ : SmoothForm I M ℝ 2 := ⟨_, hL.isSmoothForm_lineCurvatureForm.mem_smoothBundleForms⟩
  obtain ⟨B, hB, hf₀⟩ := SmoothForm.exists_forall_abs_apply_le f₀
  refine ⟨C + B, by positivity, r₀, hr₀, fun r hr θ η χ h x v ↦ ?_⟩
  have hv : ‖j x v‖ = ‖v‖ := j.norm_apply hjo.inner_apply_apply x v
  have h₀ : covL.lineCurvatureForm JL x ![v, j x v] ≤ B * ‖v‖ ^ 2 :=
    (le_abs_self _).trans ((hf₀ x v (j x v)).trans_eq (by rw [hv]; ring))
  have h₁ := hH r hr h x v
  rw [mextDerivₗ_apply] at h₁
  rw [hL.lineCurvatureForm_addOneForm_smulRightOneForm θ, Pi.add_apply, _root_.add_apply]
  linarith

/-! ### The slices -/

section Slice

variable {E' P' H' S : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup P'] [NormedSpace ℝ P'] [FiniteDimensional ℝ P']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace S] [ChartedSpace H' S] [IsManifold I' ∞ S] [CompactSpace S]
  [Fact (finrank ℝ P' = 2 * finrank ℂ ℂ)]
  {u : SmoothEmbedding I' I ∞ S M}
  {hn : (∞ : ℕ∞ω) ≠ 0} {hdim : finrank ℝ P' = finrank ℝ E - finrank ℝ E'}
  {hj : ∀ x, MapsTo (j (u x)) (u.isImmersion.tangentRange x hn) (u.isImmersion.tangentRange x hn)}

/-- The complex structure `j_N` induced by `j` on the normal bundle of `u`. -/
local notation "JN" => (u.normalComplexStructure hn j hdim hj)

/-- **The slices of a solution by pseudoholomorphic normal discs.** On a closed symplectic
four-manifold with a compatible metric, let `Ψ` be a tube of pseudoholomorphic normal discs of
radius `R` around a compact embedded surface with `j`-invariant tangent spaces, let `R' < R`, and
let `ψ` be a smooth nondecreasing cutoff with values in `[0, 1]` which is `0` near `0` and `1` on
`[σ, ∞)`, for some `σ < 1`. For every `Λ ≥ 0` there are constants `C ≥ 0`, `A` and `r₀` with the
following property. Let `r ≥ r₀`, let `(χ, θ)` be a solution with forcing bounded by `Λ`, and `α`
the section of the Hermitian line `L` with `ν α = P χ`. Let `s` be a unit normal class at `x`, and
let `a > 0` and `0 < t < b` satisfy `a t ≤ R'` and `a b ≤ R`. If every zero of `α` has distance more
than `A / √r` from the points `Ψ(a w s)` with `t ≤ |w| < b`, then the normalized slice of the cutoff
current of `α` by `w ↦ Ψ(a w s)` on the closed disc of radius `t` has

* mass an integer `m`;
* negative mass at most `C (a t)² / 2`;
* `k`-th moment at most `(m + C (a t)²) tᵏ`. -/
theorem exists_forall_exists_int_sliceMeasure_of_isLargeParameterSolution
    {Ψ : letI := u.normalSpaceFiberBundle hn hdim
      letI := u.normalSpaceVectorBundle hn hdim
      TotalSpace ℂ (JN).Fiber → M} {R R' : ℝ}
    (hΨ : SmoothEmbedding.IsNormalDiscTube u j hn hdim hj Ψ R) (hR' : R' < R)
    {ψ : ℝ → ℝ} {σ : ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψm : Monotone ψ)
    (hψI : ∀ s, ψ s ∈ Icc (0 : ℝ) 1) (hψ₀ : ψ =ᶠ[𝓝 0] 0) (hσ : σ < 1)
    (hψ₁ : ∀ s, σ ≤ s → ψ s = 1) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    letI := u.normalSpaceFiberBundle hn hdim
    letI := u.normalSpaceVectorBundle hn hdim
    ∃ C ≥ 0, ∃ A, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r → ∀ {θ : SmoothForm I M ℝ 1} {η : SmoothForm I M ℝ 2}
      {χ : Π y : M, V y}, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) r Λ θ η χ →
      ∀ {α : Π y : M, L y}, CMDiff ∞ (T% α) → (∀ y, ν y (α y) = P y (χ y)) →
      haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
        (inferInstance : ContMDiffCovariantDerivative covL ∞) θ hL.contMDiff
      ∀ x (s : (JN).Fiber x), ‖u.normalRepresentative x hn ((JN).fiberEquiv x s)‖ = 1 →
      ∀ {a t b : ℝ}, 0 < a → 0 < t → t < b → a * t ≤ R' → a * b ≤ R →
      (∀ w ∈ ball (0 : ℂ) b, t ≤ ‖w‖ → ∀ y, α y = 0 → A / √r < dist (Ψ ⟨x, (a • w) • s⟩) y) →
      let μ := (covL.addOneForm (smulRightOneForm θ JL)).sliceDensity JL ψ α
        fun w ↦ Ψ ⟨x, (a • w) • s⟩
      ∃ m : ℤ, (posSliceMeasure μ t).real univ - (negSliceMeasure μ t).real univ = m ∧
        (negSliceMeasure μ t).real univ ≤ C * (a * t) ^ 2 / 2 ∧
        ∀ k : ℕ, ‖∫ w, w ^ k ∂posSliceMeasure μ t - ∫ w, w ^ k ∂negSliceMeasure μ t‖ ≤
          (m + C * (a * t) ^ 2) * t ^ k := by
  -- One of the bounds for `α` is an integral, for which `M` gets its Borel σ-algebra.
  borelize M
  have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    .of_le (n := ∞) (by simp)
  obtain ⟨K, hK⟩ := exists_forall_deriv_mem_Icc hψ hψm hψI hψ₀ hψ₁
  obtain ⟨B, hB, r₁, hr₁, hcurv⟩ :=
    exists_forall_lineCurvatureForm_apply_vecCons_self_apply_le_of_isLargeParameterSolution o hQ hρ
      h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hΛ
  obtain ⟨C, hC, r₂, hr₂, hbd⟩ :=
    exists_forall_canonicalComponent_bounds_of_isLargeParameterSolution o hQ hρ h₂ hcov hcomp hcd hJs
      hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν hΛ
  obtain ⟨A, r₃, -, hloc⟩ :=
    exists_forall_exists_eq_zero_dist_le_of_isLargeParameterSolution o hQ hρ h₂ hcov hcomp hcd hJs
      hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν hΛ hσ
  obtain ⟨N, -, hN⟩ := hΨ.exists_forall_exists_int_sliceMeasure
    (fun x ↦ hjo.inner_apply_apply (u x)) hR'
  have hK₀ : 0 ≤ K := (hK 0).1.trans (hK 0).2
  refine ⟨(B + 2 * K * √(C * 2) ^ 2) * N ^ 2, by positivity, A, max r₁ (max r₂ r₃), le_max_of_le_left hr₁,
    fun r hr θ η χ h α hα hαχ x s hs a t b ha ht htb htR hbR hzero ↦ ?_⟩
  obtain ⟨hr₁', hr₂', hr₃'⟩ := by simpa only [max_le_iff] using hr
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative covL ∞) θ hL.contMDiff
  have hdbar (y : M) :
      ‖(covL.addOneForm (smulRightOneForm θ JL)).covariantDBar JL j α y‖ ≤ √(C * 2) := by
    refine Real.le_sqrt_of_sq_le (((hbd r hr₂' h hα hαχ).2.2.1 y).trans ?_)
    have h₁ : max (1 - ‖α y‖ ^ 2) 0 ≤ 1 := max_le (by linarith [sq_nonneg ‖α y‖]) zero_le_one
    have h₂ : 1 / r ≤ 1 := div_le_one_of_le₀ (hr₂.trans hr₂') (by linarith)
    gcongr
    linarith
  refine hN (covL.addOneForm (smulRightOneForm θ JL)) (hL.addOneForm_smulRightOneForm θ) hα hψ hψ₀
    hψI hK hB.le (fun y _ v ↦ hcurv r hr₁' h y v) (fun y _ ↦ hdbar y) x s hs ha ht
    htb htR hbR fun w hw htw ↦ ?_
  -- A point with `|α|² ≤ σ` would have a zero of `α` nearby.
  have hlt : σ < ‖α (Ψ ⟨x, (a • w) • s⟩)‖ ^ 2 := by
    by_contra! hle
    obtain ⟨y, hy, hd⟩ := hloc r hr₃' h hα hαχ _ hle
    exact (hzero w hw htw y hy).not_ge hd
  filter_upwards [Ioi_mem_nhds hlt] with q hq using hψ₁ q (le_of_lt hq)

end Slice

end TauCeti.SeibergWitten
