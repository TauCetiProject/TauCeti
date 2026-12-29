/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.DefectBound
public import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Basic
public import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.CliffordTwoForm
import TauCeti.Analysis.InnerProductSpace.Comass
import TauCeti.Analysis.InnerProductSpace.Covector
import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.CoarseAntiSelfDual
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bound
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.DifferentialOperator
import TauCeti.LinearAlgebra.CliffordAlgebra.Hermitian.Basic
import TauCeti.Topology.VectorBundle.ContinuousSection
import TauCeti.Topology.VectorBundle.Riemannian.OperatorNorm

/-!
# The coarse bounds for solutions of the Seiberg–Witten equations of two-forms

On a closed symplectic four-manifold, Taubes studies the Seiberg–Witten equations perturbed by
`r ω` for large `r`. A solution is a connection together with a spinor `√r χ`. Relative to a
reference connection `∇` the connection is `∇' = ∇ + θ ⊗ J`, for a real one-form `θ` and the complex
structure `J` of the spinor bundle, and the equations are the Dirac equation `D' χ = 0` and the
equation of two-forms

`dθ + ⋆dθ = (r / 4) (σ_χ - ω) + η`.

Here `σ_χ` is the Clifford two-form of `χ` (`TauCeti.cliffordTwoForm`) and `η` is a fixed forcing,
which collects the curvature of `∇` and the part of the perturbation that does not grow with `r`.
This file proves Taubes's coarse bounds for the solutions of these two equations, with constants
that depend neither on `r` nor on the solution. The last of them is

`|F⁻| ≤ (r / (4 √2)) (1 + C / √r) max (1 - |P χ|²) 0 + C`,

where `F⁻` is the anti-self-dual part of `F = dθ` and `P` is the projection to the canonical line.
It is an input of the monotonicity inequality for the energy of `χ` in small balls.

## The argument

The bounds `|χ|² ≤ 2` and `r ∫ |1 - |χ|²| ≤ A` and the vector equation for `∇'*∇'χ` are proved in
`TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Solution.Bounds` and
`TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.DefectBound` for a curvature equation between
two-vectors of a model space `U`, read in Clifford frames: isometries `τ` from the tangent space to
`U` and `κ` from the fibre of the spinor bundle to a model Clifford module. An oriented isometry
carries the Hodge star of `M` to that of `U`, and `σ_χ` to `4 q(χ₀)`, where `q` is the quadratic map
of the Seiberg–Witten equations and `χ₀` is `χ` read in the frame. So the equation of two-forms
becomes `G + ⋆G = r q(χ₀) - (r / 4) Ω + η'` in the frame
(`TauCeti.SeibergWitten.exists_add_hodgeStar_eq`), which is the form used there.

The coarse bound on `F⁻` of `TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.CoarseAntiSelfDual`
takes the three facts above as hypotheses, and asks that `ζ = η - (r / 4) ω` and `d d* ζ` be of size
`r`. The first holds because `|ω| = √2`. The second holds because `ω` is coclosed, so that
`d d* ζ = d d* η`.

The frames are taken at each point separately, and need not depend continuously on the point.

## Main results

* `TauCeti.SeibergWitten.exists_add_hodgeStar_eq`: the equation of two-forms, read in a Clifford
  frame.
* `TauCeti.SeibergWitten.add_hodgeStar_apply_eq_add_sub_smul`: the equation of two-forms, as
  `F + ⋆F = (r / 4) σ_χ + ζ` with `ζ = η - (r / 4) ω`.
* `TauCeti.SeibergWitten.coarse_bounds_of_diracOperator_eq_zero`: the bounds on `χ` and on its
  component `χ - P χ`, the vector equation as an estimate, the `L¹` bound on `1 - |χ|²`, and the
  bounds on `F⁺` and on the `ω`-component of `F`, with explicit constants.
* `TauCeti.SeibergWitten.exists_forall_coarse_bounds_of_diracOperator_eq_zero`: the same bounds,
  with constants depending only on the background and the bound on the forcing.
* `TauCeti.SeibergWitten.`
  `exists_forall_sqrt_alternatingFormInner_antiSelfDualPart_le_of_diracOperator_eq_zero`: the coarse
  bound on `|F⁻|` for solutions of the two equations.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2.
-/

public section

noncomputable section

open Bundle CliffordAlgebra Module MeasureTheory TauCeti.Manifold CovariantDerivative
open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace

namespace TauCeti.SeibergWitten

attribute [local instance] finiteDimensional_of_finrank_four

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Fact (finrank ℝ U = 4)]
  {Q : QuadraticForm ℝ U} (o : Orientation ℝ U (Fin 4))
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V x} {J : Π x : M, V x →L[ℝ] V x}
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]

/-- **The curvature equation in a Clifford frame.** Let `Ω` be the two-vector representing `ω₀ x` in
an oriented isometric frame, and `χ₀` the spinor `χ x` read in the frame. If
`α + ⋆α = (r / 4) (σ_χ - ω₀) + η` as two-forms at `x`, then there are two-vectors `G`, which
represents `α x` in the frame, and `η'`, which represents `η x` and whose norm is the norm `|η|` of
the two-form `η` at `x`, such that `G + ⋆G = r q(χ₀) - (r / 4) Ω + η'`. -/
theorem exists_add_hodgeStar_eq (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hkl : 2 + 2 = finrank ℝ U)
    (oM : Manifold.Orientation I M (Fin (2 + 2))) {x : M} {τ : TangentSpace I x ≃ₗᵢ[ℝ] U}
    (hτo : Orientation.map (Fin (2 + 2)) τ.toLinearEquiv (oM.orientationAt x) = o)
    {κ : V x →ₗᵢ[ℝ] W} (hκc : ∀ v s, κ (c x v s) = ρ (ι Q (τ v)) (κ s))
    (hκJ : ∀ s, κ (J x s) = Complex.I • κ s) {χ : Π y : M, V y}
    {χ₀ : positiveHalfSpinors o ρ} (hχ₀ : κ (χ x) = χ₀) {ω₀ η α : RoughForm I M ℝ 2} {r : ℝ}
    {Ω : ⋀[ℝ]^2 U}
    (hΩ : ∀ u w, ⟪Ω, exteriorPower.ιMulti ℝ 2 ![τ u, τ w]⟫_ℝ = ω₀ x ![u, w])
    (hF : ∀ u w : TangentSpace I x, α x ![u, w] + RoughForm.hodgeStar oM rfl α x ![u, w] =
      r / 4 * (cliffordTwoForm c J χ x u w - ω₀ x ![u, w]) + η x ![u, w]) :
    ∃ G η' : ⋀[ℝ]^2 U,
      (∀ u w, ⟪G, exteriorPower.ιMulti ℝ 2 ![τ u, τ w]⟫_ℝ = α x ![u, w]) ∧
      (∀ u w, ⟪η', exteriorPower.ιMulti ℝ 2 ![τ u, τ w]⟫_ℝ = η x ![u, w]) ∧
      ‖η'‖ = √(alternatingFormInner (TangentSpace I x) 2 (η x) (η x)) ∧
      G + o.hodgeStar hkl G =
        r • (quadraticTwoForm o ρ hkl χ₀ : ⋀[ℝ]^2 U) - (r / 4) • Ω + η' := by
  obtain ⟨G, hG, hG', -⟩ := RoughForm.exists_inner_ιMulti_eq o hkl oM τ hτo α
  obtain ⟨η', hη, -, hη'⟩ := RoughForm.exists_inner_ιMulti_eq o hkl oM τ hτo η
  -- The representations, read on pairs of tangent vectors.
  have hG₂ := forall_inner_ιMulti_two_comp_iff.1 hG
  have hG₂' := forall_inner_ιMulti_two_comp_iff.1 hG'
  have hη₂ := forall_inner_ιMulti_two_comp_iff.1 hη
  refine ⟨G, η', hG₂, hη₂, hη', exteriorPower.ext_inner_ιMulti_two fun u w ↦ ?_⟩
  obtain ⟨u, rfl⟩ := τ.surjective u
  obtain ⟨w, rfl⟩ := τ.surjective w
  have hσ := inner_apply_apply_eq_four_mul_inner_quadraticTwoForm hQ hkl hκc hκJ hχ₀ u w
  rw [← cliffordTwoForm_apply] at hσ
  rw [inner_add_left, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    hG₂, hG₂', hη₂, hΩ, hF, hσ]
  ring

/-- **The curvature equation with the terms without `χ` collected.** If
`G + ⋆G = (r / 4) (σ_χ - ω₀) + η` on a pair of tangent vectors, then `G + ⋆G = (r / 4) σ_χ + ζ`
there, with `ζ = η - (r / 4) ω₀`. -/
theorem add_hodgeStar_apply_eq_add_sub_smul
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {oM : Manifold.Orientation I M (Fin (2 + 2))} {ω₀ η G : SmoothForm I M ℝ 2} {r : ℝ}
    {χ : Π y : M, V y} {x : M} {u w : TangentSpace I x}
    (hF : (G + SmoothForm.hodgeStar oM rfl G).val x ![u, w] =
      r / 4 * (cliffordTwoForm c J χ x u w - ω₀.val x ![u, w]) + η.val x ![u, w]) :
    (G + SmoothForm.hodgeStar oM rfl G).val x ![u, w] =
      r / 4 * cliffordTwoForm c J χ x u w + (η - (r / 4) • ω₀).val x ![u, w] := by
  rw [hF]
  simp only [AddSubgroupClass.coe_sub, SetLike.val_smul, Pi.sub_apply, Pi.smul_apply, sub_apply,
    smul_apply, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] in
/-- The terms `ζ = η - (r / 4) ω₀` of the curvature equation without `χ` are of size `r`, if `η` is
bounded by `Λ` and `ω₀` is represented by two-vectors of norm `√2`. -/
theorem abs_sub_smul_apply_le {x : M} {τ : TangentSpace I x ≃ₗᵢ[ℝ] U} {ω₀ : SmoothForm I M ℝ 2}
    {Ω : ⋀[ℝ]^2 U}
    (hΩω : ∀ u w, ⟪Ω, exteriorPower.ιMulti ℝ 2 ![τ u, τ w]⟫_ℝ = ω₀.val x ![u, w])
    (hΩ₂ : ‖Ω‖ ^ 2 = 2) {Λ r : ℝ} (hr : 1 ≤ r) {η : SmoothForm I M ℝ 2}
    {u w : TangentSpace I x} (hη : |η.val x ![u, w]| ≤ Λ * ‖u‖ * ‖w‖) :
    |(η - (r / 4) • ω₀).val x ![u, w]| ≤ (Λ + 1) * r * ‖u‖ * ‖w‖ := by
  have hω : |ω₀.val x ![u, w]| ≤ 2 * (‖u‖ * ‖w‖) := by
    have hΩ₃ : ‖Ω‖ ≤ 2 := by nlinarith [norm_nonneg Ω]
    have h := exteriorPower.norm_ιMulti_two_le (τ u) (τ w)
    rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map] at h
    rw [← hΩω]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hΩ₃ h (norm_nonneg _) zero_le_two)
  have hsub : (η - (r / 4) • ω₀).val x ![u, w] = η.val x ![u, w] - r / 4 * ω₀.val x ![u, w] := by
    simp
  have h₁ := abs_sub (η.val x ![u, w]) (r / 4 * ω₀.val x ![u, w])
  rw [abs_mul, abs_of_pos (by linarith : 0 < r / 4)] at h₁
  have h₂ : r / 4 * |ω₀.val x ![u, w]| ≤ r / 4 * (2 * (‖u‖ * ‖w‖)) := by gcongr
  have h₃ : Λ * (‖u‖ * ‖w‖) ≤ Λ * r * (‖u‖ * ‖w‖) := by
    have h₀ : 0 ≤ Λ * (‖u‖ * ‖w‖) := by linarith [abs_nonneg (η.val x ![u, w])]
    nlinarith
  have h₄ : 0 ≤ r / 2 * (‖u‖ * ‖w‖) := by positivity
  rw [hsub]
  linarith

end Pointwise

section Closed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V x} {J : Π x : M, V x →L[ℝ] V x}
  -- The reference connection, and the frames in which the Clifford module is read.
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
  (oM : Manifold.Orientation I M (Fin (2 + 2))) (hcov : cov.IsMetricCompatible)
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
  {P : Π x : M, V x →L[ℝ] V x}
  (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (P x)))
  (hPadj : ∀ x u v, ⟪P x u, v⟫_ℝ = ⟪u, P x v⟫_ℝ) (hPP : ∀ x s, P x (P x s) = P x s)
  (hPJ : ∀ x, (P x).comp (J x) = (J x).comp (P x))
  -- The symplectic form, a coclosed self-dual form of norm `√2`.
  {ω₀ : SmoothForm I M ℝ 2} {Ω : M → ⋀[ℝ]^2 U}
  (hδ : SmoothForm.codifferential oM (show 1 + 1 + 2 = 2 + 2 from rfl) ω₀ = 0)
  (hΩω : ∀ x u w, ⟪Ω x, exteriorPower.ιMulti ℝ 2 ![τ x u, τ x w]⟫_ℝ = ω₀.val x ![u, w])
  (hΩ : ∀ x, o.hodgeStar (Fact.out : finrank ℝ U = 4).symm (Ω x) = Ω x)
  (hΩ₂ : ∀ x, ‖Ω x‖ ^ 2 = 2)
  (hPκ : ∀ x (s : V x) (ψ : positiveHalfSpinors o ρ), κ x s = ψ →
    κ x (P x s) = cliffordProjection o ρ (Ω x) ψ)
  {c₁ c₂ : ℝ} (hP₁ : ∀ x, ‖cov.hom cov P x‖ ≤ c₁)
  (hP₂ : ∀ x, ‖(cov.hom cov).roughLaplacian (leviCivitaConnection I M) P x‖ ≤ c₂)

-- The Riemannian volume is defined for a continuous metric, which the smooth one is.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

omit [Fact (finrank ℝ U = 4)] [I.Boundaryless] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ F V] in
/-- The curvature term `(1 / 2) ∑ᵢⱼ c(eᵢ) c(eⱼ) R(eᵢ, eⱼ)` of the Weitzenböck formula is bounded by
`8 C_V` in dimension four, if the curvature `R` is bounded by `C_V`. -/
private theorem norm_inv_two_smul_sum_sum_curvatureTensor_le_of_isometry
    (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) {x : M}
    (hdim : finrank ℝ (TangentSpace I x) = 4) {τ : TangentSpace I x ≃ₗᵢ[ℝ] U} {κ : V x ≃ₗᵢ[ℝ] W}
    (hκc : ∀ v s, κ (c x v s) = ρ (ι Q (τ v)) (κ s)) {C_V : ℝ}
    (hC_V : ∀ (u w : TangentSpace I x) (s : V x),
      ‖cov.curvatureTensor x u w s‖ ≤ C_V * ‖u‖ * ‖w‖ * ‖s‖) (s : V x) :
    ‖(2 : ℝ)⁻¹ • ∑ i, ∑ j,
      c x (stdOrthonormalBasis ℝ (TangentSpace I x) i)
        (c x (stdOrthonormalBasis ℝ (TangentSpace I x) j)
          (cov.curvatureTensor x (stdOrthonormalBasis ℝ (TangentSpace I x) i)
            (stdOrthonormalBasis ℝ (TangentSpace I x) j) s))‖ ≤ 8 * C_V * ‖s‖ := by
  refine (cov.norm_inv_two_smul_sum_sum_curvatureTensor_le
    (fun v t ↦ (norm_apply_apply_of_isometry hQ hρ (τ := τ.toLinearIsometry)
      (κ := κ.toLinearIsometry) hκc v t).le) hC_V _ s).trans_eq ?_
  rw [Fintype.card_fin, hdim]
  norm_num

include hQ hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hδ hΩω hΩ hΩ₂ hPκ

include hP₁ hP₂ in
/-- **The coarse bounds for solutions of the equations of two-forms.** Let `C_V` bound the curvature
of the reference connection `∇`, and let `c₁` and `c₂` bound `∇P` and `∇*∇P`. If `χ` solves the
Dirac equation for `∇' = ∇ + θ ⊗ J` and `dθ + ⋆dθ = (r / 4) (σ_χ - ω₀) + η` with `|η| ≤ Λ`, for a
forcing `η` of which no regularity is assumed, then for
every `C ≥ 2 n c₁ + c₂ + 8 C_V + (√2 / 2) √6 Λ` and `r > 0`, where `n = dim M`, and with
`C' = 64 (C + 1)⁶` and `w₊ = max (1 - |P χ|²) 0`:

* `|χ|² ≤ 1 + (C² + 8 C) / r`;
* `|χ - P χ|² ≤ (C' / r) w₊ + C' / r²` if `r ≥ max 1 (max (32 C) (C² + 8 C))`;
* `|∇'*∇'χ + (r / 4) (|χ|² - 1) χ + (r / 2) (χ - P χ)| ≤ (8 C_V + (√2 / 2) √6 Λ) |χ|`;
* `r ∫ |1 - |χ|²| ≤ (2 (C² + 8 C) + 2 √2 √6 Λ) Vol(M)`;
* `|F⁺| ≤ (r / (4 √2)) w₊ + (C' + 1) / (2 √2) + √6 Λ / 2` and
  `|⟨F, ω₀⟩ / 2 + (r / 8) w₊| ≤ C' / 4 + √2 √6 Λ / 4`, for `F = dθ` and its self-dual part `F⁺`, if
  `r ≥ max 1 (max (32 C) (C² + 8 C))`. -/
theorem coarse_bounds_of_diracOperator_eq_zero {C_V Λ C r : ℝ}
    (hC_V : ∀ x (u w : TangentSpace I x) (s : V x),
      ‖cov.curvatureTensor x u w s‖ ≤ C_V * ‖u‖ * ‖w‖ * ‖s‖)
    (hC : 2 * finrank ℝ E * c₁ + c₂ + (8 * C_V + √2 / 2 * (√6 * Λ)) ≤ C) (hr : 0 < r)
    {θ : SmoothForm I M ℝ 1} {η : RoughForm I M ℝ 2} {χ : Π y : M, V y} (hχ : CMDiff ∞ (T% χ))
    (hχ₀ : ∀ x, κ x (χ x) ∈ positiveHalfSpinors o ρ)
    (hD : ∀ x, (cov.addOneForm (smulRightOneForm θ J)).diracOperator c χ x = 0)
    (hF : ∀ x (u w : TangentSpace I x),
      (mextDerivₗ I 1 θ + SmoothForm.hodgeStar oM rfl (mextDerivₗ I 1 θ)).val x ![u, w] =
        r / 4 * (cliffordTwoForm c J χ x u w - ω₀.val x ![u, w]) + η x ![u, w])
    (hη : ∀ x (u w : TangentSpace I x), |η x ![u, w]| ≤ Λ * ‖u‖ * ‖w‖) :
    haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
    (∀ x, ‖χ x‖ ^ 2 ≤ 1 + (C ^ 2 + 8 * C) / r) ∧
    (1 ≤ r → 32 * C ≤ r → C ^ 2 + 8 * C ≤ r → ∀ x, ‖χ x - P x (χ x)‖ ^ 2 ≤
      64 * (C + 1) ^ 6 / r * max (1 - ‖P x (χ x)‖ ^ 2) 0 + 64 * (C + 1) ^ 6 / r ^ 2) ∧
    (∀ x, ‖(cov.addOneForm (smulRightOneForm θ J)).roughLaplacian (leviCivitaConnection I M) χ x +
        (r / 4 * (‖χ x‖ ^ 2 - 1)) • χ x + (r / 2) • (χ x - P x (χ x))‖ ≤
      (8 * C_V + √2 / 2 * (√6 * Λ)) * ‖χ x‖) ∧
    r * ∫ x, |1 - ‖χ x‖ ^ 2| ∂riemannianVolume I M ≤
      (2 * (C ^ 2 + 8 * C) + 2 * √2 * (√6 * Λ)) * riemannianTotalVolume I M ∧
    (1 ≤ r → 32 * C ≤ r → C ^ 2 + 8 * C ≤ r → ∀ x,
      √(alternatingFormInner (TangentSpace I x) 2
          ((SmoothForm.selfDualPart oM (mextDerivₗ I 1 θ)).val x)
          ((SmoothForm.selfDualPart oM (mextDerivₗ I 1 θ)).val x)) ≤
        r / (4 * √2) * max (1 - ‖P x (χ x)‖ ^ 2) 0 + (64 * (C + 1) ^ 6 + 1) / (2 * √2) +
          √6 * Λ / 2 ∧
      |alternatingFormInner (TangentSpace I x) 2 ((mextDerivₗ I 1 θ).val x) (ω₀.val x) / 2 +
          r / 8 * max (1 - ‖P x (χ x)‖ ^ 2) 0| ≤
        64 * (C + 1) ^ 6 / 4 + √2 * (√6 * Λ) / 4) := by
  -- Read the curvature equation in the frames.
  have hkl : 2 + 2 = finrank ℝ U := (Fact.out : finrank ℝ U = 4).symm
  choose G η' hG _ hη' hF' using fun x ↦ exists_add_hodgeStar_eq (η := η)
    (α := (mextDerivₗ I 1 θ).val) (κ := (κ x).toLinearIsometry) (χ₀ := ⟨κ x (χ x), hχ₀ x⟩)
    o hQ hkl oM (hτo x) (hκc x) (hκJ x) rfl (hΩω x)
    fun u w ↦ by
      rw [← hF x u w, Submodule.coe_add, SmoothForm.coe_hodgeStar, Pi.add_apply, _root_.add_apply]
  simp only [mextDerivₗ_apply] at hG
  have hdim (x : M) : finrank ℝ (TangentSpace I x) = 4 := (oM.fact_finrank_tangentSpace x).out
  have hη'' (x : M) : ‖η' x‖ ≤ √6 * Λ := (hη' x).trans_le <|
    ContinuousAlternatingMap.sqrt_alternatingFormInner_self_le_sqrt_six_mul (hdim x) (hη x)
  have hcl (x : M) := apply_apply_self_eq_neg_inner_smul_of_isometry hQ
    (τ := (τ x).toLinearIsometry) (κ := (κ x).toLinearIsometry) (hκc x)
  have hJc (x : M) := apply_apply_comm_of_isometry (κ := (κ x).toLinearIsometry) (hκc x) (hκJ x)
  have hR (x : M) := norm_inv_two_smul_sum_sum_curvatureTensor_le_of_isometry hQ hρ (hdim x)
    (hκc x) (hC_V x)
  have hcd' {v : Π y : M, TangentSpace I y} {s : Π y : M, V y} (hv : CMDiff ∞ (T% v))
      (hs : CMDiff ∞ (T% s)) : MDiff (T% (fun y ↦ c y (v y) (s y))) := fun x ↦
    hcd ((hv x).mdifferentiableAt (by simp)) ((hs x).mdifferentiableAt (by simp))
  have hcomp' {v : Π y : M, TangentSpace I y} {s : Π y : M, V y} (hv : CMDiff ∞ (T% v))
      (hs : CMDiff ∞ (T% s)) (x : M) (w : TangentSpace I x) :
      cov (fun y ↦ c y (v y) (s y)) x w =
        c x (leviCivitaConnection I M v x w) (s x) + c x (v x) (cov s x w) :=
    (isCliffordCompatibleAt_iff _ _ _).1 (hcomp x) ((hv x).mdifferentiableAt (by simp))
      ((hs x).mdifferentiableAt (by simp)) w
  have hPκ' (x : M) := hPκ x (χ x) ⟨κ x (χ x), hχ₀ x⟩ rfl
  refine ⟨norm_sq_le_one_add_div_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov θ hJs hJp hcl hcd' hJc
      hcomp' τ κ hκc hκJ hG hχ (fun _ ↦ rfl) hF' hP hPadj hPP hPJ hPκ' hP₁ hP₂ hR hη'' hD hC hr,
    norm_sub_sq_le_div_mul_max_add_div_sq_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov θ hJs hJp hcl
      hcd' hJc hcomp' τ κ hκc hκJ hG hχ (fun _ ↦ rfl) hF' hP hPadj hPP hPJ hPκ' hP₁ hP₂ hR hη'' hD
      hC,
    forall_norm_roughLaplacian_add_smul_add_smul_le o hQ hkl hρ h₂ θ hJs hJp hcl hcd' hJc hcomp' τ κ
      hκc hκJ hG hχ (fun _ ↦ rfl) hF' hPκ' hR hη'' hD,
    mul_integral_abs_one_sub_norm_sq_le_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov θ hJs hJp hcl
      hcd' hJc hcomp' τ κ hκc hκJ hG hχ (fun _ ↦ rfl) hF' hP hPadj hPP hPJ hPκ' hP₁ hP₂ hR hη'' hD
      hΩ hΩ₂ oM hδ hΩω hC hr,
    fun hr1 hr32 hrC x ↦ ⟨?_, ?_⟩⟩
  · rw [SmoothForm.coe_selfDualPart, mextDerivₗ_apply,
      RoughForm.alternatingFormInner_selfDualPart_of_inner_eq (k := 2) o oM (hτo x)
        (forall_inner_ιMulti_two_comp_iff.2 (hG x)),
      Real.sqrt_sq (norm_nonneg _)]
    exact norm_smul_add_hodgeStar_le_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov θ hJs hJp hcl
      hcd' hJc hcomp' τ κ hκc hκJ hG hχ (fun _ ↦ rfl) hF' hP hPadj hPP hPJ hPκ' hP₁ hP₂ hR hη'' hD
      hΩ hΩ₂ hC hr1 hr32 hrC x
  · rw [alternatingFormInner_comm, mextDerivₗ_apply,
      ← (τ x).inner_eq_alternatingFormInner_of_inner_ιMulti_eq
        (forall_inner_ιMulti_two_comp_iff.2 (hΩω x)) (forall_inner_ιMulti_two_comp_iff.2 (hG x))]
    exact abs_inner_div_two_add_le_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov θ hJs hJp hcl
      hcd' hJc hcomp' τ κ hκc hκJ hG hχ (fun _ ↦ rfl) hF' hP hPadj hPP hPJ hPκ' hP₁ hP₂ hR hη'' hD
      hΩ hΩ₂ hC hr1 hr32 hrC x

/-- **The coarse bounds, with constants for all solutions.** On the compact manifold `M` the
derivatives `∇P` and `∇*∇P` of the projection field and the curvature of the reference connection
are bounded, so the constants of `TauCeti.SeibergWitten.coarse_bounds_of_diracOperator_eq_zero`
depend only on the background and on the bound `Λ` on the forcing. For every `Λ ≥ 0` there are
constants `B`, `D`, `S` and `r₀` such that for `r ≥ r₀` every solution of the two equations with
`|η| ≤ Λ` satisfies, with `w₊ = max (1 - |P χ|²) 0` and `F = dθ`:

* `|χ|² ≤ 1 + B / r` and `|χ - P χ|² ≤ (D / r) w₊ + D / r²`;
* `|∇'*∇'χ + (r / 4) (|χ|² - 1) χ + (r / 2) (χ - P χ)| ≤ S |χ|`;
* `r ∫ |1 - |χ|²| ≤ S`;
* `|F⁺| ≤ (r / (4 √2)) w₊ + S` and `|⟨F, ω₀⟩ / 2 + (r / 8) w₊| ≤ S`. -/
theorem exists_forall_coarse_bounds_of_diracOperator_eq_zero {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ B ≥ 0, ∃ D ≥ 0, ∃ S ≥ 0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r →
      ∀ (θ : SmoothForm I M ℝ 1) (η : RoughForm I M ℝ 2) (χ : Π y : M, V y),
      CMDiff ∞ (T% χ) → (∀ x, κ x (χ x) ∈ positiveHalfSpinors o ρ) →
      (∀ x, (cov.addOneForm (smulRightOneForm θ J)).diracOperator c χ x = 0) →
      (∀ x (u w : TangentSpace I x),
        (mextDerivₗ I 1 θ + SmoothForm.hodgeStar oM rfl (mextDerivₗ I 1 θ)).val x ![u, w] =
          r / 4 * (cliffordTwoForm c J χ x u w - ω₀.val x ![u, w]) + η x ![u, w]) →
      (∀ x (u w : TangentSpace I x), |η x ![u, w]| ≤ Λ * ‖u‖ * ‖w‖) →
      haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
        (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
      (∀ x, ‖χ x‖ ^ 2 ≤ 1 + B / r) ∧
      (∀ x, ‖χ x - P x (χ x)‖ ^ 2 ≤ D / r * max (1 - ‖P x (χ x)‖ ^ 2) 0 + D / r ^ 2) ∧
      (∀ x, ‖(cov.addOneForm (smulRightOneForm θ J)).roughLaplacian (leviCivitaConnection I M) χ x +
          (r / 4 * (‖χ x‖ ^ 2 - 1)) • χ x + (r / 2) • (χ x - P x (χ x))‖ ≤ S * ‖χ x‖) ∧
      r * ∫ x, |1 - ‖χ x‖ ^ 2| ∂riemannianVolume I M ≤ S ∧
      ∀ x, √(alternatingFormInner (TangentSpace I x) 2
            ((SmoothForm.selfDualPart oM (mextDerivₗ I 1 θ)).val x)
            ((SmoothForm.selfDualPart oM (mextDerivₗ I 1 θ)).val x)) ≤
          r / (4 * √2) * max (1 - ‖P x (χ x)‖ ^ 2) 0 + S ∧
        |alternatingFormInner (TangentSpace I x) 2 ((mextDerivₗ I 1 θ).val x) (ω₀.val x) / 2 +
          r / 8 * max (1 - ‖P x (χ x)‖ ^ 2) 0| ≤ S := by
  have : IsContinuousRiemannianBundle F V :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  -- On the compact `M` the derivatives of the projection field `P` are bounded.
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  obtain ⟨p₁, _, hP₁⟩ := isCompact_univ.exists_forall_norm_section_le
    ((cov.hom cov).contMDiff_covariantDerivative (n := ∞)
      (by simpa using hP)).continuous.continuousOn
  obtain ⟨p₂, _, hP₂⟩ := isCompact_univ.exists_forall_norm_section_le
    ((cov.hom cov).contMDiff_roughLaplacian (leviCivitaConnection I M) P).continuous.continuousOn
  obtain ⟨C_V, hC_V₀, hC_V⟩ := cov.exists_norm_curvatureTensor_le_of_isCompact isCompact_univ
  set L := 8 * C_V + √2 / 2 * (√6 * Λ)
  have hL : 0 ≤ L := by positivity
  set C := 2 * finrank ℝ E * p₁ + p₂ + L
  have : 0 ≤ C := by positivity
  set S₁ := (64 * (C + 1) ^ 6 + 1) / (2 * √2) + √6 * Λ / 2
  set S₂ := 64 * (C + 1) ^ 6 / 4 + √2 * (√6 * Λ) / 4
  set A := (2 * (C ^ 2 + 8 * C) + 2 * √2 * (√6 * Λ)) * riemannianTotalVolume I M
  have hS₁ : 0 ≤ S₁ := by positivity
  have hS₂ : 0 ≤ S₂ := by positivity
  have hA : 0 ≤ A := mul_nonneg (by positivity) riemannianTotalVolume_nonneg
  refine ⟨C ^ 2 + 8 * C, by positivity, 64 * (C + 1) ^ 6, by positivity, L + A + S₁ + S₂,
    by positivity, max 1 (max (32 * C) (C ^ 2 + 8 * C)), le_max_left _ _,
    fun r hr θ η χ hχ hχ₀ hD hF hη ↦ ?_⟩
  obtain ⟨hr1, hr32, hrC⟩ := by simpa only [max_le_iff] using hr
  obtain ⟨hχ₁, hβ, hW, hint, hF⟩ := coarse_bounds_of_diracOperator_eq_zero o hQ hρ h₂ oM hcov
    hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hδ hΩω hΩ hΩ₂ hPκ
    (fun x ↦ hP₁ x (Set.mem_univ x)) (fun x ↦ hP₂ x (Set.mem_univ x))
    (fun x ↦ hC_V x (Set.mem_univ x)) le_rfl (zero_lt_one.trans_le hr1) hχ hχ₀ hD hF hη
  have hLS : L ≤ L + A + S₁ + S₂ := by linarith
  have hAS : A ≤ L + A + S₁ + S₂ := by linarith
  have hS₁S : S₁ ≤ L + A + S₁ + S₂ := by linarith
  have hS₂S : S₂ ≤ L + A + S₁ + S₂ := by linarith
  refine ⟨hχ₁, hβ hr1 hr32 hrC,
    fun x ↦ (hW x).trans (mul_le_mul_of_nonneg_right hLS (norm_nonneg _)), hint.trans hAS,
    fun x ↦ ⟨(hF hr1 hr32 hrC x).1.trans ?_, (hF hr1 hr32 hrC x).2.trans hS₂S⟩⟩
  rw [add_assoc]
  exact add_le_add_right hS₁S _

end Closed

/-! ### The anti-self-dual part

This bound uses the Riemannian distance, so here `M` is a metric space. -/

section AntiSelfDual

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V x} {J : Π x : M, V x →L[ℝ] V x}
  -- The reference connection, and the frames in which the Clifford module is read.
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
  (oM : Manifold.Orientation I M (Fin (2 + 2))) (hcov : cov.IsMetricCompatible)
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
  {P : Π x : M, V x →L[ℝ] V x}
  (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (P x)))
  (hPadj : ∀ x u v, ⟪P x u, v⟫_ℝ = ⟪u, P x v⟫_ℝ) (hPP : ∀ x s, P x (P x s) = P x s)
  (hPJ : ∀ x, (P x).comp (J x) = (J x).comp (P x))
  -- The symplectic form, a coclosed self-dual form of norm `√2`.
  {ω₀ : SmoothForm I M ℝ 2} {Ω : M → ⋀[ℝ]^2 U}
  (hδ : SmoothForm.codifferential oM (show 1 + 1 + 2 = 2 + 2 from rfl) ω₀ = 0)
  (hΩω : ∀ x u w, ⟪Ω x, exteriorPower.ιMulti ℝ 2 ![τ x u, τ x w]⟫_ℝ = ω₀.val x ![u, w])
  (hΩ : ∀ x, o.hodgeStar (Fact.out : finrank ℝ U = 4).symm (Ω x) = Ω x)
  (hΩ₂ : ∀ x, ‖Ω x‖ ^ 2 = 2)
  (hPκ : ∀ x (s : V x) (ψ : positiveHalfSpinors o ρ), κ x s = ψ →
    κ x (P x s) = cliffordProjection o ρ (Ω x) ψ)

-- The Riemannian volume is defined for a continuous metric, which the smooth one is.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

include hQ hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hδ hΩω hΩ hΩ₂ hPκ

/-- **Taubes's coarse bound on the anti-self-dual curvature, for solutions.** Let `M` be a closed
oriented Riemannian four-manifold with a coclosed self-dual two-form `ω₀` of norm `√2`, such as the
symplectic form for a compatible metric. Let `V` be a bundle of Clifford modules over `M` with a
smooth metric connection `∇` compatible with the Clifford multiplication and a parallel complex
structure `J`, and let `P` be a smooth field of orthogonal projections which on positive spinors is
the Clifford projection of `ω₀`, the projection to the canonical line. For every `Λ ≥ 0` there are
constants `C` and `r₀` such that for `r ≥ r₀` every smooth positive spinor `χ` and one-form `θ` with

`D' χ = 0`,   `dθ + ⋆dθ = (r / 4) (σ_χ - ω₀) + η`,   `|η| ≤ Λ`,   `|d d* η| ≤ Λ`,

where `D'` is the Dirac operator of `∇ + θ ⊗ J`, satisfy

`|F⁻| ≤ (r / (4 √2)) (1 + C / √r) max (1 - |P χ|²) 0 + C` on all of `M`, for `F = dθ`.

The constants do not depend on `r`, `θ`, `η` and `χ`. -/
theorem exists_forall_sqrt_alternatingFormInner_antiSelfDualPart_le_of_diracOperator_eq_zero
    [IsRiemannianManifold I M] {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ C > 0, ∃ r₀ > 0, ∀ r, r₀ ≤ r →
      ∀ (θ : SmoothForm I M ℝ 1) (η : SmoothForm I M ℝ 2) (χ : Π y : M, V y),
      CMDiff ∞ (T% χ) → (∀ x, κ x (χ x) ∈ positiveHalfSpinors o ρ) →
      (∀ x, (cov.addOneForm (smulRightOneForm θ J)).diracOperator c χ x = 0) →
      (∀ x (u w : TangentSpace I x),
        (mextDerivₗ I 1 θ + SmoothForm.hodgeStar oM rfl (mextDerivₗ I 1 θ)).val x ![u, w] =
          r / 4 * (cliffordTwoForm c J χ x u w - ω₀.val x ![u, w]) + η.val x ![u, w]) →
      (∀ x (u w : TangentSpace I x), |η.val x ![u, w]| ≤ Λ * ‖u‖ * ‖w‖) →
      (∀ x (u w : TangentSpace I x),
        |(mextDerivₗ I 1 (SmoothForm.codifferential oM rfl η)).val x ![u, w]| ≤ Λ * ‖u‖ * ‖w‖) →
      ∀ x, √(alternatingFormInner (TangentSpace I x) 2
          ((SmoothForm.antiSelfDualPart oM (mextDerivₗ I 1 θ)).val x)
          ((SmoothForm.antiSelfDualPart oM (mextDerivₗ I 1 θ)).val x)) ≤
        r / (4 * √2) * (1 + C / √r) * max (1 - ‖P x (χ x)‖ ^ 2) 0 + C := by
  obtain ⟨B, -, D, -, S, hS, r₁, hr₁, hcoarse⟩ :=
    exists_forall_coarse_bounds_of_diracOperator_eq_zero o hQ hρ h₂ oM hcov hcomp hcd hJs hJp hτo
      hκc hκJ hP hPadj hPP hPJ hδ hΩω hΩ hΩ₂ hPκ hΛ
  obtain ⟨C', hC', r₀, hr₀, hbound⟩ :=
    exists_forall_sqrt_alternatingFormInner_antiSelfDualPart_le_of_integral_le (P := P) oM hcov
      hcomp hcd
      (fun x ↦ inner_apply_apply_eq_neg_inner_apply_apply_of_isometry hρ
        (κ := (κ x).toLinearIsometry) (hκc x))
      (fun x ↦ apply_apply_self_eq_neg_inner_smul_of_isometry hQ (τ := (τ x).toLinearIsometry)
        (κ := (κ x).toLinearIsometry) (hκc x))
      (fun x ↦ inner_apply_eq_neg_inner_apply_of_isometry (κ x).toLinearIsometry (hκJ x))
      (fun x ↦ apply_apply_eq_neg_of_isometry (κ x).toLinearIsometry (hκJ x))
      (fun x ↦ apply_apply_comm_of_isometry (κ := (κ x).toLinearIsometry) (hκc x) (hκJ x))
      hJs hJp hPadj hPP (A := S) (Λ := Λ + 1 + S) (by positivity)
  refine ⟨C', hC', max (max r₀ r₁) B, lt_max_of_lt_left (lt_max_of_lt_left hr₀),
    fun r hr θ η χ hχ hχ₀ hD hF hη hdη ↦ ?_⟩
  obtain ⟨⟨hr₀', hr₁'⟩, hrB⟩ := by simpa only [max_le_iff] using hr
  have hr1 : 1 ≤ r := hr₁.trans hr₁'
  obtain ⟨hχ₁, -, hW, hint, -⟩ := hcoarse r hr₁' θ η.val χ hχ hχ₀ hD hF hη
  have hχ₂ (x : M) : ‖χ x‖ ^ 2 ≤ 2 := by
    linarith [hχ₁ x, (div_le_one (zero_lt_one.trans_le hr1)).2 hrB]
  -- The terms of the curvature equation without `χ` form `ζ = η - (r / 4) ω₀`.
  refine hbound r hr₀' θ (η - (r / 4) • ω₀) χ hχ
    hD (fun x u w ↦ ?_) (fun x u w ↦ ?_) (fun x u w ↦ ?_) hχ₂
    (fun x ↦ (hW x).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
      (norm_nonneg _))) hint
  · simpa only [cliffordTwoForm_apply] using add_hodgeStar_apply_eq_add_sub_smul (hF x u w)
  · refine (abs_sub_smul_apply_le (hΩω x) (hΩ₂ x) hr1 (hη x u w)).trans ?_
    gcongr ?_ * _ * _ * _
    exact le_add_of_nonneg_right hS
  · -- `ω₀` is coclosed, so `d d* ζ = d d* η`.
    rw [map_sub, map_smul, hδ, smul_zero, sub_zero]
    refine (hdη x u w).trans ?_
    gcongr
    nlinarith

end AntiSelfDual

end TauCeti.SeibergWitten
