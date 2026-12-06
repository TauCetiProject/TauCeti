/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.CoarseBounds
public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.SolutionBounds
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
import TauCeti.Analysis.InnerProductSpace.Covector
import TauCeti.Analysis.InnerProductSpace.Symmetric.Projection
import TauCeti.Analysis.Normed.Module.Alternating.Bilinear
import TauCeti.Geometry.Manifold.DeRham.Harmonic
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Energy
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Measure

/-!
# Taubes's `L¹` defect bound for solutions of the large-parameter equations

On a closed symplectic four-manifold Taubes writes a solution of the Seiberg–Witten equations
perturbed by `r ω` through its normalized spinor `χ = φ + β`, with `φ` on the canonical line and
`β` on its orthogonal complement. Among his coarse estimates is the `L¹` bound on the defect

`r ∫ |1 - |χ|²| ≤ C`,

with `C` independent of `r` and of the solution. This file derives it for the solutions of
`TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.SolutionBounds`: a Clifford module bundle with
a reference connection `∇`, twisted by a real one-form `θ` to `∇' = ∇ + θ ⊗ J`, whose curvature
two-form `dθ` is read in the frames `τ` as `G : M → ⋀² U`, and a field `Ω` of self-dual
two-vectors of norm `√2`, read in the same frames.

**The pointwise bound.** At every point the density of the defect is controlled by the
`Ω`-component of the curvature,
`(r / 4) |1 - |χ|²| ≤ -⟪Ω, G⟫ + (C² + 8 C) / 2 + √2 K_η / 2`
(`TauCeti.SeibergWitten.div_mul_abs_one_sub_norm_sq_le_of_diracOperator_eq_zero`).

**The Chern identity.** Suppose that `Ω` is read in the frames from a coclosed two-form `ω₀` of
`M`; a closed self-dual form is coclosed
(`TauCeti.SmoothForm.codifferential_eq_zero_iff_mextDeriv_eq_zero_of_mem_selfDualForms`), so this
covers the symplectic form of a compatible metric. The frames are isometries, so `⟪Ω, G⟫` is the
pointwise inner product `⟨dθ, ω₀⟩` of the two-forms of `M`
(`LinearIsometryEquiv.alternatingFormInner_compContinuousLinearMap`). Coclosed forms are
`L²`-orthogonal to exact forms
(`TauCeti.SmoothForm.integralTopForm_inner_mextDeriv_eq_zero_of_codifferential_eq_zero`), so
`∫_M ⟪Ω, G⟫ = 0` (`TauCeti.SeibergWitten.integral_inner_eq_zero_of_codifferential_eq_zero`).
The curvature of the reference connection, which carries the topology of the twisting line, enters
only through the bound `K` on its Clifford contraction.

Integrating the pointwise bound therefore gives

`r ∫ |1 - |χ|²| ≤ (2 (C² + 8 C) + 2 √2 K_η) Vol(M)`

for every `r > 0`
(`TauCeti.SeibergWitten.mul_integral_abs_one_sub_norm_sq_le_of_diracOperator_eq_zero`).

**The energy of the curvature.** The same argument, with the exact form `dθ` against itself,
compares the parts `G± = (G ± ⋆G) / 2` of the curvature. When the frames carry the orientation of
`M` to the orientation `o` of the model, they carry the Hodge star of `M` to that of `o`
(`Orientation.formHodgeStar_compContinuousLinearMap`), so `G±` represent the self-dual and
anti-self-dual parts of `dθ`. These have equal energy, since `∫_M dθ ∧ dθ = 0`
(`TauCeti.SmoothForm.integralTopForm_inner_selfDualPart_eq_inner_antiSelfDualPart`); hence
`∫_M |G⁻|² = ∫_M |G⁺|²`
(`TauCeti.SeibergWitten.`
`integral_norm_smul_sub_hodgeStar_sq_eq_integral_norm_smul_add_hodgeStar_sq`) and
`∫_M |G|² = 2 ∫_M |G⁺|²`
(`TauCeti.SeibergWitten.integral_norm_sq_eq_two_mul_integral_norm_smul_add_hodgeStar_sq`). The
curvature equation prescribes `G⁺` alone, and these identities pass its bounds to the whole
curvature.

**Consequences.** Together with the pointwise bound `|β|² ≤ (C' / r) w₊ + C' / r²`,
`w₊ = max (1 - |φ|²) 0`, the `L¹` bound is the input of the coarse bounds of
`TauCeti.Analysis.PDE.SeibergWitten.CoarseBounds`. For a constant `C₀` dominating both constants
and `r ≥ max 1 (8 C₀)`, the solutions satisfy

* `Vol {|φ|² ≤ 1 / 2} ≤ 4 C₀ / r`
  (`TauCeti.SeibergWitten.measureReal_setOf_norm_sq_le_le_of_diracOperator_eq_zero`), the region
  that contains the support of Taubes's cutoff current;
* `∫ |β|² ≤ 2 C₀ (C₀ + Vol(M)) / r²`, so `‖β‖₂ = O(r⁻¹)`
  (`TauCeti.SeibergWitten.integral_norm_sub_sq_le_div_sq_of_diracOperator_eq_zero`).

## Main results

* `TauCeti.SeibergWitten.integral_inner_eq_zero_of_codifferential_eq_zero`: the `Ω`-component of
  the curvature of the twist integrates to zero.
* `TauCeti.SeibergWitten.`
  `integral_norm_smul_sub_hodgeStar_sq_eq_integral_norm_smul_add_hodgeStar_sq`,
  `TauCeti.SeibergWitten.integral_norm_sq_eq_two_mul_integral_norm_smul_add_hodgeStar_sq`: the
  anti-self-dual part of the curvature of the twist has the energy of its self-dual part.
* `TauCeti.SeibergWitten.mul_integral_abs_one_sub_norm_sq_le_of_diracOperator_eq_zero`: the `L¹`
  defect bound for solutions.
* `TauCeti.SeibergWitten.measureReal_setOf_norm_sq_le_le_of_diracOperator_eq_zero`: the volume of
  the region `|φ|² ≤ 1 / 2`.
* `TauCeti.SeibergWitten.integral_norm_sub_sq_le_div_sq_of_diracOperator_eq_zero`: the `L²` bound
  `‖β‖₂² = O(r⁻²)`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2 (Lemma 2.6).
* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1 (1994),
  809–822.
-/

public section

noncomputable section

open Bundle CliffordAlgebra Module MeasureTheory TauCeti.Manifold CovariantDerivative
open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Topology

namespace TauCeti.SeibergWitten

attribute [local instance] finiteDimensional_of_finrank_four

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Fact (finrank ℝ U = 4)]
  {Q : QuadraticForm ℝ U} (o : Orientation ℝ U (Fin 4))
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V x} {J : Π x : M, V x →L[ℝ] V x}
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsManifold I ∞ M] [T2Space M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]

/-- The Riemannian volume measure needs only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceDefectBound :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := 1) (F := E) (V := fun x : M ↦ TangentSpace I x)

/-! ### The `Ω`-component of the curvature integrates to zero -/

section Chern

variable (τ : Π x : M, TangentSpace I x ≃ₗᵢ[ℝ] U) (θ : SmoothForm I M ℝ 1) {G Ω : M → ⋀[ℝ]^2 U}
  {ω₀ : SmoothForm I M ℝ 2}

/-- A two-form `α` on a real inner product space `T`, represented in an isometric frame
`e : T ≃ U` by the two-vector `a`, is the pullback along `e` of the form of `a`: a two-form is
determined by its values on pairs, and `e` carries a pair `v` to the pair `e ∘ v`. -/
private theorem eq_compContinuousLinearMap_alternatingFormEquiv {T : Type*}
    [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T] (e : T ≃ₗᵢ[ℝ] U)
    (a : ⋀[ℝ]^2 U) (α : T [⋀^Fin 2]→L[ℝ] ℝ)
    (ha : ∀ u v, ⟪a, exteriorPower.ιMulti ℝ 2 ![e u, e v]⟫ = α ![u, v]) :
    α = (alternatingFormEquiv U 2 a).compContinuousLinearMap e.toContinuousLinearMap := by
  ext v
  have hv : v = ![v 0, v 1] := by
    ext i
    fin_cases i <;> rfl
  rw [hv, ContinuousAlternatingMap.compContinuousLinearMap_apply_vecCons_two,
    alternatingFormEquiv_apply]
  exact (ha _ _).symm

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] in
/-- In the frames `τ`, the inner product of the two-vectors `Ω` and `G` representing `ω₀` and `dθ`
is the pointwise inner product `⟨dθ, ω₀⟩` of the two-forms. -/
private theorem inner_eq_alternatingFormInner
    (hG : ∀ x u v, ⟪G x, exteriorPower.ιMulti ℝ 2 ![τ x u, τ x v]⟫ = mextDeriv θ.val x ![u, v])
    (hΩω : ∀ x u v, ⟪Ω x, exteriorPower.ιMulti ℝ 2 ![τ x u, τ x v]⟫ = ω₀.val x ![u, v]) (x : M) :
    ⟪Ω x, G x⟫ = alternatingFormInner (TangentSpace I x) 2
      ((mextDerivₗ I (F := ℝ) 1 θ).val x) (ω₀.val x) := by
  rw [mextDerivₗ_apply, eq_compContinuousLinearMap_alternatingFormEquiv _ _ _ (hG x),
    eq_compContinuousLinearMap_alternatingFormEquiv _ _ _ (hΩω x),
    LinearIsometryEquiv.alternatingFormInner_compContinuousLinearMap,
    alternatingFormInner_alternatingFormEquiv, real_inner_comm]

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- The pointwise inner product `⟨dθ, ω₀⟩` of the two-forms is continuous. -/
private theorem continuous_alternatingFormInner_mextDerivₗ (ω₀ : SmoothForm I M ℝ 2) :
    Continuous fun x ↦ alternatingFormInner (TangentSpace I x) 2
      ((mextDerivₗ I (F := ℝ) 1 θ).val x) (ω₀.val x) :=
  ((mextDerivₗ I (F := ℝ) 1 θ).isSmoothForm.of_le bot_le).continuous_alternatingFormInner
    (ω₀.isSmoothForm.of_le bot_le)

/-- **The `Ω`-component of the curvature of a twist integrates to zero.** On a closed oriented
Riemannian four-manifold, let `θ` be a real one-form and `ω₀` a coclosed two-form, and let the
two-vectors `G x` and `Ω x` represent `dθ` and `ω₀` in isometric frames `τ x : T_x M ≃ U`. Then
`∫_M ⟪Ω, G⟫ vol = 0`: the exact form `dθ` is orthogonal to the coclosed form `ω₀`. A self-dual
two-form is coclosed exactly when it is closed
(`TauCeti.SmoothForm.codifferential_eq_zero_iff_mextDeriv_eq_zero_of_mem_selfDualForms`). -/
theorem integral_inner_eq_zero_of_codifferential_eq_zero [CompactSpace M]
    [BoundarylessManifold I M] (oM : Manifold.Orientation I M (Fin (2 + 2)))
    (hδ : SmoothForm.codifferential oM (show 1 + 1 + 2 = 2 + 2 from rfl) ω₀ = 0)
    (hG : ∀ x u v, ⟪G x, exteriorPower.ιMulti ℝ 2 ![τ x u, τ x v]⟫ = mextDeriv θ.val x ![u, v])
    (hΩω : ∀ x u v, ⟪Ω x, exteriorPower.ιMulti ℝ 2 ![τ x u, τ x v]⟫ = ω₀.val x ![u, v]) :
    ∫ x, ⟪Ω x, G x⟫ ∂riemannianVolume I M = 0 := by
  have h := SmoothForm.integralTopForm_inner_mextDeriv_eq_zero_of_codifferential_eq_zero oM _ θ
    hδ (.inl (by simp [compactlySupportedForms_eq_top]))
  rw [integralTopForm_smul_riemannianVolumeForm oM (continuous_alternatingFormInner_mextDerivₗ θ ω₀)
    (HasCompactSupport.of_compactSpace _)] at h
  simpa only [inner_eq_alternatingFormInner τ θ hG hΩω] using h

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] in
/-- In frames `τ x` carrying the orientation of `T_x M` to `o`, the two-vector `⋆G x` represents
`⋆dθ`, so the two-form `a dθ + b ⋆dθ` has pointwise norm `|a G + b ⋆G|`. -/
private theorem alternatingFormInner_smul_add_smul_hodgeStar (hkl : 2 + 2 = finrank ℝ U)
    (oM : Manifold.Orientation I M (Fin (2 + 2)))
    (hτo : ∀ x, Orientation.map (Fin (2 + 2)) (τ x).toLinearEquiv (oM.orientationAt x) = o)
    (hG : ∀ x u v, ⟪G x, exteriorPower.ιMulti ℝ 2 ![τ x u, τ x v]⟫ = mextDeriv θ.val x ![u, v])
    (a b : ℝ) (x : M) :
    alternatingFormInner (TangentSpace I x) 2
        (a • mextDeriv θ.val x + b • RoughForm.hodgeStar oM rfl (mextDeriv θ.val) x)
        (a • mextDeriv θ.val x + b • RoughForm.hodgeStar oM rfl (mextDeriv θ.val) x) =
      ‖a • G x + b • o.hodgeStar hkl (G x)‖ ^ 2 := by
  let := oM.fact_finrank_tangentSpace x
  have hα := eq_compContinuousLinearMap_alternatingFormEquiv (τ x) (G x) _ (hG x)
  -- The Hodge star commutes with the pullback along the oriented isometry `τ x`.
  have hstar : RoughForm.hodgeStar oM rfl (mextDeriv θ.val) x =
      (alternatingFormEquiv U 2 (o.hodgeStar hkl (G x))).compContinuousLinearMap
        (τ x).toContinuousLinearMap := by
    have h := (oM.orientationAt x).formHodgeStar_compContinuousLinearMap (τ x)
      (oM.fact_finrank_tangentSpace x).out.symm hkl (alternatingFormEquiv U 2 (G x))
    rw [hτo x, Orientation.formHodgeStar_alternatingFormEquiv] at h
    rw [RoughForm.hodgeStar_apply, hα]
    exact h.symm
  have hcomb : a • mextDeriv θ.val x + b • RoughForm.hodgeStar oM rfl (mextDeriv θ.val) x =
      (alternatingFormEquiv U 2 (a • G x + b • o.hodgeStar hkl (G x))).compContinuousLinearMap
        (τ x).toContinuousLinearMap := by
    rw [hstar, hα]
    ext v
    simp
  rw [hcomb, LinearIsometryEquiv.alternatingFormInner_compContinuousLinearMap,
    alternatingFormInner_alternatingFormEquiv, real_inner_self_eq_norm_sq]

/-! ### The anti-self-dual part of the curvature has the energy of the self-dual part -/

section Energy

variable (hkl : 2 + 2 = finrank ℝ U) (oM : Manifold.Orientation I M (Fin (2 + 2)))
  (hτo : ∀ x, Orientation.map (Fin (2 + 2)) (τ x).toLinearEquiv (oM.orientationAt x) = o)
  (hG : ∀ x u v, ⟪G x, exteriorPower.ιMulti ℝ 2 ![τ x u, τ x v]⟫ = mextDeriv θ.val x ![u, v])

omit [T2Space M] in
/-- On a compact manifold, `∫_M ⟨β, β⟩ vol` for a smooth two-form `β` is the integral of the
continuous function `⟨β, β⟩` against the Riemannian volume. -/
private theorem integralTopForm_inner_self_smul_eq_integral [CompactSpace M]
    (β : SmoothForm I M ℝ 2) :
    integralTopForm oM (fun x ↦ alternatingFormInner (TangentSpace I x) 2 (β.val x) (β.val x) •
        riemannianVolumeForm oM x) =
      ∫ x, alternatingFormInner (TangentSpace I x) 2 (β.val x) (β.val x) ∂riemannianVolume I M :=
  integralTopForm_smul_riemannianVolumeForm oM
    ((β.isSmoothForm.of_le bot_le).continuous_alternatingFormInner (β.isSmoothForm.of_le bot_le))
    (HasCompactSupport.of_compactSpace _)

include hkl hτo hG

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- In frames `τ x` carrying the orientation of `T_x M` to `o`, the self-dual part of `dθ` has
pointwise norm `|G⁺|` for `G⁺ = (G + ⋆G) / 2`. -/
private theorem alternatingFormInner_selfDualPart_mextDerivₗ (x : M) :
    alternatingFormInner (TangentSpace I x) 2
        ((SmoothForm.selfDualPart oM (mextDerivₗ I (F := ℝ) 1 θ)).val x)
        ((SmoothForm.selfDualPart oM (mextDerivₗ I (F := ℝ) 1 θ)).val x) =
      ‖(2⁻¹ : ℝ) • (G x + o.hodgeStar hkl (G x))‖ ^ 2 := by
  have h := alternatingFormInner_smul_add_smul_hodgeStar o τ θ hkl oM hτo hG 2⁻¹ 2⁻¹ x
  rw [← smul_add, ← smul_add] at h
  simpa only [SmoothForm.coe_selfDualPart, RoughForm.selfDualPart_apply, mextDerivₗ_apply,
    Pi.smul_apply, Pi.add_apply] using h

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- In frames `τ x` carrying the orientation of `T_x M` to `o`, the anti-self-dual part of `dθ` has
pointwise norm `|G⁻|` for `G⁻ = (G - ⋆G) / 2`. -/
private theorem alternatingFormInner_antiSelfDualPart_mextDerivₗ (x : M) :
    alternatingFormInner (TangentSpace I x) 2
        ((SmoothForm.antiSelfDualPart oM (mextDerivₗ I (F := ℝ) 1 θ)).val x)
        ((SmoothForm.antiSelfDualPart oM (mextDerivₗ I (F := ℝ) 1 θ)).val x) =
      ‖(2⁻¹ : ℝ) • (G x - o.hodgeStar hkl (G x))‖ ^ 2 := by
  have h := alternatingFormInner_smul_add_smul_hodgeStar o τ θ hkl oM hτo hG 2⁻¹ (-2⁻¹) x
  simp only [SmoothForm.coe_antiSelfDualPart, RoughForm.antiSelfDualPart_apply, mextDerivₗ_apply,
    Pi.smul_apply, Pi.sub_apply]
  rw [smul_sub, sub_eq_add_neg, ← neg_smul, smul_sub, sub_eq_add_neg, ← neg_smul]
  exact h

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] in
/-- In frames `τ x` carrying the orientation of `T_x M` to `o`, the two-form `dθ` has pointwise
norm `|G|`. -/
private theorem alternatingFormInner_mextDerivₗ (x : M) :
    alternatingFormInner (TangentSpace I x) 2 ((mextDerivₗ I (F := ℝ) 1 θ).val x)
      ((mextDerivₗ I (F := ℝ) 1 θ).val x) = ‖G x‖ ^ 2 := by
  simpa only [one_smul, zero_smul, add_zero, mextDerivₗ_apply] using
    alternatingFormInner_smul_add_smul_hodgeStar o τ θ hkl oM hτo hG 1 0 x

/-- **The self-dual and anti-self-dual parts of the curvature of a twist have equal energy.** On a
closed oriented Riemannian four-manifold, let `θ` be a real one-form, and let the two-vectors `G x`
represent `dθ` in isometric frames `τ x : T_x M ≃ U` carrying the orientation `oM` of `M` to the
orientation `o` of `U`. Then the parts `G± = (G ± ⋆G) / 2` satisfy `∫_M |G⁻|² vol = ∫_M |G⁺|² vol`:
the integrand `|G⁺|² - |G⁻|² = ⟪G, ⋆G⟫` is the density of `dθ ∧ dθ = d (θ ∧ dθ)`. -/
theorem integral_norm_smul_sub_hodgeStar_sq_eq_integral_norm_smul_add_hodgeStar_sq
    [CompactSpace M] [BoundarylessManifold I M] :
    ∫ x, ‖(2⁻¹ : ℝ) • (G x - o.hodgeStar hkl (G x))‖ ^ 2 ∂riemannianVolume I M =
      ∫ x, ‖(2⁻¹ : ℝ) • (G x + o.hodgeStar hkl (G x))‖ ^ 2 ∂riemannianVolume I M := by
  have h := SmoothForm.integralTopForm_inner_selfDualPart_eq_inner_antiSelfDualPart oM
    (β := mextDerivₗ I (F := ℝ) 1 θ) (by rw [exactForms_succ]; exact LinearMap.mem_range_self _ θ)
    (by simp [compactlySupportedForms_eq_top])
  rw [integralTopForm_inner_self_smul_eq_integral oM,
    integralTopForm_inner_self_smul_eq_integral oM] at h
  simp only [alternatingFormInner_selfDualPart_mextDerivₗ o τ θ hkl oM hτo hG,
    alternatingFormInner_antiSelfDualPart_mextDerivₗ o τ θ hkl oM hτo hG] at h
  exact h.symm

/-- **The energy of the curvature of a twist is twice its self-dual energy.** Under the hypotheses
of `TauCeti.SeibergWitten.`
`integral_norm_smul_sub_hodgeStar_sq_eq_integral_norm_smul_add_hodgeStar_sq`,
`∫_M |G|² vol = 2 ∫_M |G⁺|² vol` for `G⁺ = (G + ⋆G) / 2`. So a bound on the self-dual part of the
curvature, which the curvature equation prescribes, bounds its whole `L²` norm. -/
theorem integral_norm_sq_eq_two_mul_integral_norm_smul_add_hodgeStar_sq [CompactSpace M]
    [BoundarylessManifold I M] :
    ∫ x, ‖G x‖ ^ 2 ∂riemannianVolume I M =
      2 * ∫ x, ‖(2⁻¹ : ℝ) • (G x + o.hodgeStar hkl (G x))‖ ^ 2 ∂riemannianVolume I M := by
  have h := SmoothForm.integralTopForm_inner_self_smul_riemannianVolumeForm_eq_add oM
    (α := mextDerivₗ I (F := ℝ) 1 θ) (by simp [compactlySupportedForms_eq_top])
  rw [integralTopForm_inner_self_smul_eq_integral oM,
    integralTopForm_inner_self_smul_eq_integral oM,
    integralTopForm_inner_self_smul_eq_integral oM] at h
  simp only [alternatingFormInner_mextDerivₗ o τ θ hkl oM hτo hG,
    alternatingFormInner_selfDualPart_mextDerivₗ o τ θ hkl oM hτo hG,
    alternatingFormInner_antiSelfDualPart_mextDerivₗ o τ θ hkl oM hτo hG] at h
  rw [h, integral_norm_smul_sub_hodgeStar_sq_eq_integral_norm_smul_add_hodgeStar_sq o τ θ hkl oM
    hτo hG, two_mul]

end Energy

end Chern

/-! ### The `L¹` defect bound for solutions and its consequences -/

/-- The thresholds `32 C ≤ r` and `C² + 8 C ≤ r` of the pointwise bounds of
`TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.SolutionBounds` hold once `r ≥ 1` and
`r ≥ 64 (C + 1)⁶`. -/
private theorem le_of_mul_pow_six_le {C r : ℝ} (hr1 : 1 ≤ r) (h : 64 * (C + 1) ^ 6 ≤ r) :
    32 * C ≤ r ∧ C ^ 2 + 8 * C ≤ r := by
  -- Where `|C + 1| ≥ 1`, `(C + 1)² ≤ (C + 1)⁶`; otherwise `-2 < C < 0` and both sides are small.
  have hsq (h1 : 1 ≤ (C + 1) ^ 2) : (C + 1) ^ 2 ≤ (C + 1) ^ 6 := by
    simpa [← pow_mul] using pow_le_pow_right₀ h1 (show 1 ≤ 3 by norm_num)
  rcases le_or_gt 0 C with hC | hC
  · have := hsq (by nlinarith)
    constructor <;> nlinarith
  · refine ⟨by linarith, ?_⟩
    rcases le_or_gt (-8) C with h8 | h8
    · nlinarith
    · have := hsq (by nlinarith)
      nlinarith

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [T2Space M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M]
  [BorelSpace M] in
/-- The squared fibre norm of a smooth section of a smooth Riemannian bundle is continuous. -/
private theorem continuous_norm_sq [IsContMDiffRiemannianBundle I ∞ F V] {σ : Π y : M, V y}
    (hσ : CMDiff ∞ (T% σ)) : Continuous fun x ↦ ‖σ x‖ ^ 2 :=
  ((contMDiff_norm_sq_bundle I ∞ F V).comp hσ).continuous

section Solutions

variable [IsContMDiffRiemannianBundle I ∞ F V]
  (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hkl : 2 + 2 = finrank ℝ U)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  (hcov : cov.IsMetricCompatible) (θ : SmoothForm I M ℝ 1)
  (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
  (hJp : ∀ x, cov.hom cov J x = 0)
  (hcl : ∀ x (v : TangentSpace I x) (s : V x), c x v (c x v s) = -⟪v, v⟫ • s)
  (hcd : ∀ {v : Π y : M, TangentSpace I y} {s : Π y : M, V y}, CMDiff ∞ (T% v) →
    CMDiff ∞ (T% s) → MDiff (T% (fun y ↦ c y (v y) (s y))))
  (hJc : ∀ x (v : TangentSpace I x) (s : V x), J x (c x v s) = c x v (J x s))
  (hcomp : ∀ {v : Π y : M, TangentSpace I y} {s : Π y : M, V y}, CMDiff ∞ (T% v) →
    CMDiff ∞ (T% s) → ∀ x w, cov (fun y ↦ c y (v y) (s y)) x w =
      c x (leviCivitaConnection I M v x w) (s x) + c x (v x) (cov s x w))
  (τ : Π x : M, TangentSpace I x ≃ₗᵢ[ℝ] U) (κ : Π x : M, V x ≃ₗᵢ[ℝ] W)
  (hκc : ∀ x v s, κ x (c x v s) = ρ (ι Q (τ x v)) (κ x s))
  (hκJ : ∀ x s, κ x (J x s) = Complex.I • κ x s) {G : M → ⋀[ℝ]^2 U}
  (hG : ∀ x u v, ⟪G x, exteriorPower.ιMulti ℝ 2 ![τ x u, τ x v]⟫ = mextDeriv θ.val x ![u, v])
  {σ : Π y : M, V y} (hσ : CMDiff ∞ (T% σ))
  {χ₀ : M → positiveHalfSpinors o ρ} (hχ₀ : ∀ x, κ x (σ x) = χ₀ x) {r : ℝ}
  {Ω η : M → ⋀[ℝ]^2 U}
  (hF : ∀ x, G x + o.hodgeStar hkl (G x) =
    r • (quadraticTwoForm o ρ hkl (χ₀ x) : ⋀[ℝ]^2 U) - (r / 4) • Ω x + η x)
  {P : Π x : M, V x →L[ℝ] V x}
  (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (P x)))
  (hPadj : ∀ x u v, ⟪P x u, v⟫ = ⟪u, P x v⟫) (hPP : ∀ x s, P x (P x s) = P x s)
  (hPJ : ∀ x, (P x).comp (J x) = (J x).comp (P x))
  (hPκ : ∀ x, κ x (P x (σ x)) = cliffordProjection o ρ (Ω x) (χ₀ x))
  {c₁ c₂ K Kη : ℝ} (hP₁ : ∀ x, ‖cov.hom cov P x‖ ≤ c₁)
  (hP₂ : ∀ x, ‖(cov.hom cov).roughLaplacian (leviCivitaConnection I M) P x‖ ≤ c₂)
  (hR : ∀ x (s : V x), ‖(2 : ℝ)⁻¹ • ∑ i, ∑ j,
    c x (stdOrthonormalBasis ℝ (TangentSpace I x) i)
      (c x (stdOrthonormalBasis ℝ (TangentSpace I x) j)
        (cov.curvatureTensor x (stdOrthonormalBasis ℝ (TangentSpace I x) i)
          (stdOrthonormalBasis ℝ (TangentSpace I x) j) s))‖ ≤ K * ‖s‖)
  (hη : ∀ x, ‖η x‖ ≤ Kη)
  (hD : ∀ x, (cov.addOneForm (smulRightOneForm θ J)).diracOperator c σ x = 0)
  (hΩ : ∀ x, o.hodgeStar hkl (Ω x) = Ω x) (hΩ₂ : ∀ x, ‖Ω x‖ ^ 2 = 2)
  (oM : Manifold.Orientation I M (Fin (2 + 2))) {ω₀ : SmoothForm I M ℝ 2}
  (hδ : SmoothForm.codifferential oM (show 1 + 1 + 2 = 2 + 2 from rfl) ω₀ = 0)
  (hΩω : ∀ x u v, ⟪Ω x, exteriorPower.ιMulti ℝ 2 ![τ x u, τ x v]⟫ = ω₀.val x ![u, v])
include hQ hkl hρ h₂ hcov hJs hJp hcl hcd hJc hcomp hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁
  hP₂ hR hη hD hΩ hΩ₂ hδ hΩω

/-- **Taubes's `L¹` defect bound for solutions.** In the setting of
`TauCeti.SeibergWitten.div_mul_abs_one_sub_norm_sq_le_of_diracOperator_eq_zero`, on a closed
manifold with orientation `oM`, suppose that the frames read `Ω` from a coclosed two-form `ω₀` of
`M`, such as a closed self-dual form. Then for every `r > 0` the spinor `χ` of a solution satisfies

`r ∫ |1 - |χ|²| ≤ (2 (C² + 8 C) + 2 √2 K_η) Vol(M)`,

with `C ≥ 2 n c₁ + c₂ + K + (√2 / 2) K_η`: the bound depends on the geometry and the size of the
forcing, not on `r` or on the solution. -/
theorem mul_integral_abs_one_sub_norm_sq_le_of_diracOperator_eq_zero [CompactSpace M]
    [I.Boundaryless] {C : ℝ} (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C)
    (hr : 0 < r) :
    r * ∫ x, |1 - ‖σ x‖ ^ 2| ∂riemannianVolume I M ≤
      (2 * (C ^ 2 + 8 * C) + 2 * √2 * Kη) * riemannianTotalVolume I M := by
  have hpt := div_mul_abs_one_sub_norm_sq_le_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov θ hJs
    hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD hΩ hΩ₂ hC
    hr
  have hσc := continuous_norm_sq hσ
  have hGc : Continuous fun x ↦ ⟪Ω x, G x⟫ := by
    simpa only [inner_eq_alternatingFormInner τ θ hG hΩω] using
      continuous_alternatingFormInner_mextDerivₗ θ ω₀
  have hint {f : M → ℝ} (hf : Continuous f) : Integrable f (riemannianVolume I M) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hf : Continuous fun x ↦ r / 4 * |1 - ‖σ x‖ ^ 2| :=
    continuous_const.mul (continuous_const.sub hσc).abs
  have hg : Continuous fun x ↦ -⟪Ω x, G x⟫ := hGc.neg
  calc r * ∫ x, |1 - ‖σ x‖ ^ 2| ∂riemannianVolume I M
      = 4 * ∫ x, r / 4 * |1 - ‖σ x‖ ^ 2| ∂riemannianVolume I M := by
        rw [integral_const_mul]
        ring
    _ ≤ 4 * ∫ x, (-⟪Ω x, G x⟫ + ((C ^ 2 + 8 * C) / 2 + √2 * Kη / 2)) ∂riemannianVolume I M :=
        mul_le_mul_of_nonneg_left (integral_mono (hint hf) (hint (hg.add continuous_const))
          fun x ↦ (hpt x).trans_eq (add_assoc _ _ _)) (by norm_num)
    _ = _ := by
        rw [integral_add (hint hg) (integrable_const _), integral_neg,
          integral_inner_eq_zero_of_codifferential_eq_zero τ θ oM hδ hG hΩω,
          integral_const_riemannianVolume]
        ring

/-- The coarse bounds of `TauCeti.Analysis.PDE.SeibergWitten.CoarseBounds` at a solution, with
`α = |φ|`, `β = |χ - φ|` and one constant `C₀` dominating the `L¹` defect constant and the constant
`64 (C + 1)⁶` of the pointwise bound on `β`: the defect `1 - |φ|² - |β|²` is integrable, its `L¹`
norm times `r` is at most `C₀`, and `|β|² ≤ (C₀ / r) max (1 - |φ|²) 0 + C₀ / r²`. -/
private theorem coarse_inputs [CompactSpace M] [I.Boundaryless] {C C₀ : ℝ}
    (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C)
    (hL : (2 * (C ^ 2 + 8 * C) + 2 * √2 * Kη) * riemannianTotalVolume I M ≤ C₀)
    (hC₀ : 64 * (C + 1) ^ 6 ≤ C₀) (hr1 : 1 ≤ r) (hr : 2 * C₀ ≤ r) :
    Integrable (fun x ↦ 1 - ‖P x (σ x)‖ ^ 2 - ‖σ x - P x (σ x)‖ ^ 2) (riemannianVolume I M) ∧
      r * ∫ x, |1 - ‖P x (σ x)‖ ^ 2 - ‖σ x - P x (σ x)‖ ^ 2| ∂riemannianVolume I M ≤ C₀ ∧
      ∀ x, ‖σ x - P x (σ x)‖ ^ 2 ≤
        C₀ / r * max (1 - ‖P x (σ x)‖ ^ 2) 0 + C₀ / r ^ 2 := by
  have hr0 : 0 < r := by linarith
  -- `P x` is a symmetric projection, so `|χ|² = |φ|² + |β|²`.
  have hsplit (x : M) : 1 - ‖P x (σ x)‖ ^ 2 - ‖σ x - P x (σ x)‖ ^ 2 = 1 - ‖σ x‖ ^ 2 := by
    have hp : (P x : V x →ₗ[ℝ] V x).IsSymmetricProjection :=
      ⟨LinearMap.ext fun s ↦ hPP x s, fun u v ↦ hPadj x u v⟩
    rw [hp.norm_sq_eq_add_norm_sq (σ x)]
    simp only [ContinuousLinearMap.coe_coe, LinearMap.sub_apply, Module.End.one_eq_id,
      LinearMap.id_apply]
    ring
  have hσc := continuous_norm_sq hσ
  -- The constants of `SolutionBounds` are dominated by `r`.
  have : 0 ≤ 64 * (C + 1) ^ 6 := by positivity
  obtain ⟨hr32, hrK⟩ := le_of_mul_pow_six_le (C := C) hr1 (by linarith)
  refine ⟨?_, ?_, fun x ↦ ?_⟩
  · simp only [hsplit]
    exact (continuous_const.sub hσc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · simp only [hsplit]
    exact (mul_integral_abs_one_sub_norm_sq_le_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov θ hJs
      hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD hΩ hΩ₂
      oM hδ hΩω hC hr0).trans hL
  · refine (norm_sub_sq_le_div_mul_max_add_div_sq_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov θ
      hJs hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD hC
      hr1 hr32 hrK x).trans ?_
    gcongr

/-- **The region `|φ|² ≤ 1 / 2` of a solution has volume `O(r⁻¹)`.** Under the hypotheses of
`TauCeti.SeibergWitten.mul_integral_abs_one_sub_norm_sq_le_of_diracOperator_eq_zero`, let `C₀`
dominate both the `L¹` defect constant `(2 (C² + 8 C) + 2 √2 K_η) Vol(M)` and the constant
`64 (C + 1)⁶` of the pointwise bound on `β`. Then for `r ≥ max 1 (8 C₀)` the component `φ = P χ`
of a solution satisfies `Vol {|φ|² ≤ 1 / 2} ≤ 4 C₀ / r`. -/
theorem measureReal_setOf_norm_sq_le_le_of_diracOperator_eq_zero [CompactSpace M]
    [I.Boundaryless] {C C₀ : ℝ} (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C)
    (hL : (2 * (C ^ 2 + 8 * C) + 2 * √2 * Kη) * riemannianTotalVolume I M ≤ C₀)
    (hC₀ : 64 * (C + 1) ^ 6 ≤ C₀) (hr1 : 1 ≤ r) (hr : 8 * C₀ ≤ r) :
    (riemannianVolume I M).real {x | ‖P x (σ x)‖ ^ 2 ≤ 1 / 2} ≤ 4 * C₀ / r := by
  have hC₀0 : 0 ≤ C₀ := le_trans (by positivity) hC₀
  obtain ⟨hint, hL1, hβ⟩ := coarse_inputs o hQ hkl hρ h₂ hcov θ hJs hJp hcl hcd hJc hcomp τ κ hκc
    hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD hΩ hΩ₂ oM hδ hΩω hC hL hC₀ hr1
    (by linarith)
  simpa only [norm_norm] using measureReal_setOf_norm_sq_le_le (α := fun x ↦ ‖P x (σ x)‖)
    (β := fun x ↦ ‖σ x - P x (σ x)‖) hr1 hC₀0 hr (by simpa only [norm_norm] using hint)
    (by simpa only [norm_norm] using hL1) (.of_forall fun x ↦ by simpa only [norm_norm] using hβ x)

/-- **Taubes's `L²` bound `‖β‖₂ = O(r⁻¹)` for solutions.** Under the hypotheses of
`TauCeti.SeibergWitten.measureReal_setOf_norm_sq_le_le_of_diracOperator_eq_zero`, for
`r ≥ max 1 (2 C₀)` the component `β = χ - P χ` of a solution satisfies
`∫ |β|² ≤ 2 C₀ (C₀ + Vol(M)) / r²`. -/
theorem integral_norm_sub_sq_le_div_sq_of_diracOperator_eq_zero [CompactSpace M]
    [I.Boundaryless] {C C₀ : ℝ} (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C)
    (hL : (2 * (C ^ 2 + 8 * C) + 2 * √2 * Kη) * riemannianTotalVolume I M ≤ C₀)
    (hC₀ : 64 * (C + 1) ^ 6 ≤ C₀) (hr1 : 1 ≤ r) (hr : 2 * C₀ ≤ r) :
    ∫ x, ‖σ x - P x (σ x)‖ ^ 2 ∂riemannianVolume I M ≤
      2 * C₀ * (C₀ + riemannianTotalVolume I M) / r ^ 2 := by
  have hC₀0 : 0 ≤ C₀ := le_trans (by positivity) hC₀
  obtain ⟨hint, hL1, hβ⟩ := coarse_inputs o hQ hkl hρ h₂ hcov θ hJs hJp hcl hcd hJc hcomp τ κ hκc
    hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD hΩ hΩ₂ oM hδ hΩω hC hL hC₀ hr1 hr
  rw [riemannianTotalVolume_def]
  simpa only [norm_norm] using integral_norm_sq_le_div_sq (α := fun x ↦ ‖P x (σ x)‖)
    (β := fun x ↦ ‖σ x - P x (σ x)‖) (by linarith) hC₀0 hr
    (by simpa only [norm_norm] using hint) (by simpa only [norm_norm] using hL1)
    (.of_forall fun x ↦ by simpa only [norm_norm] using hβ x)

end Solutions

end TauCeti.SeibergWitten
