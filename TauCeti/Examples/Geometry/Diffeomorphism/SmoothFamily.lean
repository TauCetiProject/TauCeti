/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Circle.Basic
public import TauCeti.Geometry.Diffeomorphism.LieGroup
public import TauCeti.Geometry.Diffeomorphism.SmoothFamily
public import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Differential
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

/-!
# Families of diffeomorphisms of the circle

Two families of rotations of the circle show that smooth families of diffeomorphisms
(`Diffeomorph.SmoothFamily`) differ from continuous ones, and that their two topologies differ.

* The family `(t, z) ↦ exp (i |t|) z` over `ℝ` is continuous but not smooth
  (`TauCeti.absRotationFamily`).
* The smooth families `F_k : (θ, z) ↦ exp (i sin ((k + 1) θ) / (k + 1)) z` over the circle
  (`TauCeti.oscillatingRotationFamily`) tend to the constant family of the identity in the
  compact-open topology, but their derivative in `θ` at `θ = 0` is `i z` for all `k`. So they do not
  tend to it in the joint weak Whitney topology, which is strictly finer.

The strict comparison is not asserted for arbitrary manifolds. For compact zero-dimensional
parameter and source manifolds, the product is finite and discrete, all positive derivatives
vanish, and the two topologies agree.

## Main declarations

* `TauCeti.absRotationFamily`: the continuous family `(t, z) ↦ exp (i |t|) z`.
* `TauCeti.not_contMDiff_absRotationFamily`,
  `TauCeti.absRotationFamily_notMem_range_toContinuousMap`: it is not smooth.
* `TauCeti.oscillatingRotationFamily`: the smooth families `F_k`.
* `TauCeti.tendsto_toContinuousMap_oscillatingRotationFamily`: they tend to the identity in the
  compact-open topology.
* `TauCeti.hasDerivAt_oscillatingRotationFamily_zero`: their derivative in `θ` at `0` is `i z`.
* `TauCeti.not_continuous_adjoint_compactOpenTopology_circle`,
  `TauCeti.jointWeakWhitneyTopology_lt_compactOpenTopology_circle`: the adjoint is not continuous
  for the compact-open topology, and the joint weak Whitney topology is strictly finer.
-/

public section

open Set Filter Topology
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney TauCeti.DiffeomorphWeakWhitney

namespace TauCeti

attribute [local instance] finrank_real_complex_fact'

/-- The action of the circle on itself by rotations, as a continuous map to the diffeomorphisms. -/
private noncomputable abbrev circleRotation : C(Circle, Diff (𝓡 1) Circle ∞) :=
  (Diffeomorph.smulContinuousMonoidHom (𝓡 1) (𝓡 1) ∞ Circle Circle).toContinuousMap

private theorem circleRotation_apply (a z : Circle) : circleRotation a z = a * z :=
  -- The value of the continuous map is by definition that of the homomorphism.
  (Diffeomorph.smulContinuousMonoidHom_apply_apply a z).trans (smul_eq_mul a z)

/-! ### A continuous family that is not smooth -/

/-- The continuous family of rotations `(t, z) ↦ exp (i |t|) z` of the circle. -/
noncomputable def absRotationFamily : C(ℝ, Diff (𝓡 1) Circle ∞) :=
  circleRotation.comp (Circle.exp.comp ⟨abs, continuous_abs⟩)

/-- The values of the family `absRotationFamily`. -/
@[simp]
theorem absRotationFamily_apply (t : ℝ) (z : Circle) :
    absRotationFamily t z = Circle.exp |t| * z := by
  rw [absRotationFamily, ContinuousMap.comp_apply, circleRotation_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk abs]

/-- The continuous family `(t, z) ↦ exp (i |t|) z` is not jointly smooth. -/
theorem not_contMDiff_absRotationFamily :
    ¬ ContMDiff (𝓘(ℝ).prod (𝓡 1)) (𝓡 1) ∞
      fun z : ℝ × Circle ↦ absRotationFamily z.1 z.2 := by
  intro hjoint
  -- Evaluation at `z = 1` would make `t ↦ exp (i |t|)` smooth at zero.
  have hcircle : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ (Circle.exp ∘ abs) :=
    (hjoint.comp (contMDiff_id.prodMk (contMDiff_const (c := (1 : Circle))))).congr fun t ↦ by simp
  -- The circle exponential is a local diffeomorphism, so `|t|` would be smooth.
  have hexp : IsLocalDiffeomorph 𝓘(ℝ) (𝓡 1) ∞ Circle.exp := fun t ↦ isLocalDiffeomorphAt_circleExp t
  exact not_differentiableAt_abs_zero
    (((hexp.comp_contMDiff_iff continuous_abs).1 hcircle).contDiff.differentiable (by simp) 0)

/-- The continuous family `(t, z) ↦ exp (i |t|) z` does not come from a smooth family. So not every
continuous family of diffeomorphisms of a compact manifold is smooth. -/
theorem absRotationFamily_notMem_range_toContinuousMap :
    absRotationFamily ∉ Set.range (Diffeomorph.SmoothFamily.toContinuousMap :
      Diffeomorph.SmoothFamily 𝓘(ℝ) (𝓡 1) (𝓡 1) ∞ ℝ Circle Circle → C(ℝ, Diff (𝓡 1) Circle ∞)) := by
  rintro ⟨f, hf⟩
  refine not_contMDiff_absRotationFamily (f.contMDiff.congr fun z ↦ ?_)
  rw [← hf, Diffeomorph.SmoothFamily.toContinuousMap_apply]

/-! ### The oscillating families -/

/-- The smooth phase `sin ((k+1)θ) / (k+1)`, represented on the whole circle by the imaginary
part of `θ^(k+1)` divided by `k+1`. -/
noncomputable def oscillatingPhase (k : ℕ) (θ : Circle) : ℝ :=
  ((θ ^ (k + 1) : Circle) : ℂ).im / ((k + 1 : ℕ) : ℝ)

/-- The phase `oscillatingPhase k` is smooth on the circle. -/
theorem contMDiff_oscillatingPhase (k : ℕ) :
    ContMDiff (𝓡 1) 𝓘(ℝ) ∞ (oscillatingPhase k) := by
  have hpow : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun θ : Circle ↦ θ ^ (k + 1)) := contMDiff_pow _
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞
      (fun θ : Circle ↦ ((θ ^ (k + 1) : Circle) : ℂ)) :=
    (contMDiff_coe_sphere (E := ℂ) (n := 1)).comp hpow
  exact (Complex.imCLM.contDiff.contMDiff.comp hcoe).div_const _

/-- In exponential coordinates, `oscillatingPhase k` is `t ↦ sin ((k + 1) t) / (k + 1)`. -/
theorem oscillatingPhase_exp (k : ℕ) (t : ℝ) :
    oscillatingPhase k (Circle.exp t) =
      Real.sin (((k + 1 : ℕ) : ℝ) * t) / ((k + 1 : ℕ) : ℝ) := by
  rw [oscillatingPhase, ← Circle.exp_natCast_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- The smooth family `F_k : (θ, z) ↦ exp (i sin ((k + 1) θ) / (k + 1)) z` of rotations of the
circle over the circle. -/
noncomputable def oscillatingRotationFamily (k : ℕ) :
    Diffeomorph.SmoothFamily (𝓡 1) (𝓡 1) (𝓡 1) ∞ Circle Circle Circle where
  toFun θ := circleRotation (Circle.exp (oscillatingPhase k θ))
  contMDiff_toFun :=
    ((contMDiff_circleExp.comp ((contMDiff_oscillatingPhase k).comp contMDiff_fst)).mul
      contMDiff_snd).congr fun z ↦ by
        simp only [circleRotation_apply, Pi.mul_apply, Function.comp_apply]

/-- The values of the family `oscillatingRotationFamily k`. -/
@[simp]
theorem oscillatingRotationFamily_apply (k : ℕ) (θ z : Circle) :
    oscillatingRotationFamily k θ z = Circle.exp (oscillatingPhase k θ) * z := by
  rw [oscillatingRotationFamily, Diffeomorph.SmoothFamily.coe_mk, circleRotation_apply]

private theorem abs_oscillatingPhase_le (k : ℕ) (θ : Circle) :
    |oscillatingPhase k θ| ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
  rw [oscillatingPhase, abs_div, abs_of_pos (by positivity : 0 < ((k + 1 : ℕ) : ℝ))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (Complex.abs_im_le_norm _).trans_eq (Circle.norm_coe _)

/-- The oscillating families tend to the constant family of the identity in the compact-open
topology on `C(Circle, Diff(Circle))`. -/
theorem tendsto_toContinuousMap_oscillatingRotationFamily :
    Tendsto (fun k ↦ (oscillatingRotationFamily k).toContinuousMap) atTop
      (𝓝 (ContinuousMap.const Circle (Diffeomorph.refl (𝓡 1) Circle ∞))) := by
  -- The phases tend uniformly to zero.
  let P (k : ℕ) : C(Circle, ℝ) := ⟨oscillatingPhase k, (contMDiff_oscillatingPhase k).continuous⟩
  have hP : Tendsto P atTop (𝓝 0) :=
    squeeze_zero_norm (fun k ↦ (ContinuousMap.norm_le _ (by positivity)).2 fun θ ↦ by
      simpa only [P, ContinuousMap.coe_mk, Real.norm_eq_abs, Nat.cast_add, Nat.cast_one]
        using abs_oscillatingPhase_le k θ)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have h := ((ContinuousMap.continuous_postcomp (circleRotation.comp Circle.exp)).tendsto 0).comp hP
  have h₀ : (circleRotation.comp Circle.exp).comp (0 : C(Circle, ℝ)) =
      ContinuousMap.const Circle (Diffeomorph.refl (𝓡 1) Circle ∞) :=
    ContinuousMap.ext fun θ ↦ Diffeomorph.ext fun z ↦ by
      rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, circleRotation_apply,
        ContinuousMap.zero_apply, Circle.exp_zero, one_mul, ContinuousMap.const_apply,
        Diffeomorph.coe_refl, id_eq]
  rw [h₀] at h
  refine h.congr fun k ↦ ContinuousMap.ext fun θ ↦ Diffeomorph.ext fun z ↦ ?_
  rw [Function.comp_apply, ContinuousMap.comp_apply, ContinuousMap.comp_apply, circleRotation_apply,
    Diffeomorph.SmoothFamily.toContinuousMap_apply, oscillatingRotationFamily_apply,
    ContinuousMap.coe_mk (oscillatingPhase k)]

private theorem hasDerivAt_oscillatingPhase_exp_zero (k : ℕ) :
    HasDerivAt (fun t : ℝ ↦ oscillatingPhase k (Circle.exp t)) 1 0 := by
  have hmul : HasDerivAt (fun t : ℝ ↦ (((k + 1 : ℕ) : ℝ) * t))
      (((k + 1 : ℕ) : ℝ)) 0 := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul (((k + 1 : ℕ) : ℝ))
  have h := ((Real.hasDerivAt_sin (((k + 1 : ℕ) : ℝ) * 0)).comp (0 : ℝ) hmul).div_const
    (((k + 1 : ℕ) : ℝ))
  have hder : Real.cos (((k + 1 : ℕ) : ℝ) * 0) * ((k + 1 : ℕ) : ℝ) /
      ((k + 1 : ℕ) : ℝ) = 1 := by
    rw [mul_zero, Real.cos_zero, one_mul, div_self (show ((k + 1 : ℕ) : ℝ) ≠ 0 by positivity)]
  have h' := h.congr_deriv hder
  exact h'.congr_of_eventuallyEq (.of_forall fun t ↦ oscillatingPhase_exp k t)

private theorem oscillatingPhase_one (k : ℕ) : oscillatingPhase k 1 = 0 := by
  simp [oscillatingPhase]

/-- In exponential coordinates, the derivative of `θ ↦ F_k (θ, z)` at `θ = 0` is `i z` for every
`k`. -/
theorem hasDerivAt_oscillatingRotationFamily_zero (k : ℕ) (z : Circle) :
    HasDerivAt (fun t : ℝ ↦ ((oscillatingRotationFamily k (Circle.exp t) z : Circle) : ℂ))
      (Complex.I * (z : ℂ)) 0 := by
  have h₀ := (TauCeti.hasDerivAt_coe_circleExp (oscillatingPhase k (Circle.exp 0))).scomp
    (0 : ℝ) (hasDerivAt_oscillatingPhase_exp_zero k)
  have h₁ : HasDerivAt (fun t : ℝ ↦
      ((Circle.exp (oscillatingPhase k (Circle.exp t)) : Circle) : ℂ)) Complex.I 0 := by
    simpa [Function.comp_def, oscillatingPhase_one] using h₀
  simpa only [oscillatingRotationFamily_apply, Circle.coe_mul] using h₁.mul_const (z : ℂ)

/-! ### Comparison of the topologies -/

/-- The constant family of the identity of the circle. -/
private noncomputable def circleIdentitySmoothFamily :
    Diffeomorph.SmoothFamily (𝓡 1) (𝓡 1) (𝓡 1) ∞ Circle Circle Circle where
  toFun _ := Diffeomorph.refl (𝓡 1) Circle ∞
  contMDiff_toFun := contMDiff_snd.congr fun z ↦ by rw [Diffeomorph.coe_refl, id_eq]

private theorem circleIdentitySmoothFamily_apply (θ z : Circle) :
    circleIdentitySmoothFamily θ z = z := by
  rw [circleIdentitySmoothFamily, Diffeomorph.SmoothFamily.coe_mk, Diffeomorph.coe_refl, id_eq]

private theorem toContinuousMap_circleIdentitySmoothFamily :
    circleIdentitySmoothFamily.toContinuousMap =
      ContinuousMap.const Circle (Diffeomorph.refl (𝓡 1) Circle ∞) :=
  ContinuousMap.ext fun θ ↦ Diffeomorph.ext fun z ↦ by
    rw [Diffeomorph.SmoothFamily.toContinuousMap_apply, circleIdentitySmoothFamily_apply,
      ContinuousMap.const_apply, Diffeomorph.coe_refl, id_eq]

private noncomputable def circleTestCurve :
    C^∞⟮𝓘(ℝ), ℝ; (𝓡 1).prod (𝓡 1), Circle × Circle⟯ :=
  ⟨fun t ↦ (Circle.exp t, 1), contMDiff_circleExp.prodMk contMDiff_const⟩

/-- The scalar test of a map on the product along `t ↦ (exp (it), 1)`. -/
private noncomputable def scalarTest
    (f : C^∞⟮(𝓡 1).prod (𝓡 1), Circle × Circle; 𝓡 1, Circle⟯) :
    C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ((coeSphereMap (E := ℂ) (n := 1) (m := ∞)).comp f).comp circleTestCurve

private theorem scalarTest_apply
    (f : C^∞⟮(𝓡 1).prod (𝓡 1), Circle × Circle; 𝓡 1, Circle⟯) (t : ℝ) :
    scalarTest f t = ((f (Circle.exp t, 1) : Circle) : ℂ) := by
  have h : circleTestCurve t = (Circle.exp t, 1) := by
    rw [circleTestCurve, ContMDiffMap.coeFn_mk]
  rw [scalarTest, ContMDiffMap.comp_apply, h]
  -- `Circle` is by definition the unit sphere of `ℂ`, for which `coeSphereMap` is stated.
  exact coeSphereMap_apply _

private theorem continuous_scalarTest :
    Continuous (scalarTest : C^∞⟮(𝓡 1).prod (𝓡 1), Circle × Circle; 𝓡 1, Circle⟯ →
      C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ, ℂ), ℂ⟯) := by
  have h₁ : Continuous (fun f :
      C^∞⟮(𝓡 1).prod (𝓡 1), Circle × Circle; 𝓡 1, Circle⟯ ↦
      (coeSphereMap (E := ℂ) (n := 1) (m := ∞)).comp f) :=
    ContMDiffMap.continuous_postcomp_manifoldWeakWhitney coeSphereMap
  have h₂ : Continuous (fun f :
      C^∞⟮(𝓡 1).prod (𝓡 1), Circle × Circle; 𝓘(ℝ, ℂ), ℂ⟯ ↦
      f.comp circleTestCurve) := by
    simpa only [Function.comp_def, id_eq] using
      (ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
        (continuous_id.prodMk continuous_const))
  exact h₂.comp h₁

/-- The adjoint of a smooth family of diffeomorphisms of the circle over the circle does not depend
continuously on the family, from the compact-open to the weak Whitney topology. -/
theorem not_continuous_adjoint_compactOpenTopology_circle :
    ¬ @Continuous (Diffeomorph.SmoothFamily (𝓡 1) (𝓡 1) (𝓡 1) ∞ Circle Circle Circle)
      C^∞⟮(𝓡 1).prod (𝓡 1), Circle × Circle; 𝓡 1, Circle⟯
      Diffeomorph.SmoothFamily.compactOpenTopology ContMDiffMap.manifoldWeakWhitneyTopology
      Diffeomorph.SmoothFamily.adjoint := by
  intro hcont
  let _ : TopologicalSpace (Diffeomorph.SmoothFamily (𝓡 1) (𝓡 1) (𝓡 1) ∞ Circle Circle Circle) :=
    Diffeomorph.SmoothFamily.compactOpenTopology
  have hlim : Tendsto oscillatingRotationFamily atTop (𝓝 circleIdentitySmoothFamily) := by
    rw [Diffeomorph.SmoothFamily.isEmbedding_toContinuousMap.isInducing.tendsto_nhds_iff,
      toContinuousMap_circleIdentitySmoothFamily]
    exact tendsto_toContinuousMap_oscillatingRotationFamily
  -- Test the adjoints with the derivative along `t ↦ (exp (it), 1)` at zero.
  have hD : Continuous fun f : Diffeomorph.SmoothFamily (𝓡 1) (𝓡 1) (𝓡 1) ∞ Circle Circle Circle ↦
      fderiv ℝ (scalarTest f.adjoint) 0 1 :=
    ((ContMDiffMap.continuous_fderiv_manifoldWeakWhitney (by simp) 0).comp
      (continuous_scalarTest.comp hcont)).clm_apply continuous_const
  have hk (k : ℕ) : fderiv ℝ (scalarTest (oscillatingRotationFamily k).adjoint) 0 1 =
      Complex.I := by
    have h := hasDerivAt_oscillatingRotationFamily_zero k 1
    rw [Circle.coe_one, mul_one] at h
    rw [fderiv_apply_one_eq_deriv, ← h.deriv]
    congr 1
    funext t
    rw [scalarTest_apply, Diffeomorph.SmoothFamily.adjoint_apply]
  have h₀ : fderiv ℝ (scalarTest circleIdentitySmoothFamily.adjoint) 0 1 = 0 := by
    have h : ⇑(scalarTest circleIdentitySmoothFamily.adjoint) = fun _ ↦ (1 : ℂ) := by
      funext t
      rw [scalarTest_apply, Diffeomorph.SmoothFamily.adjoint_apply,
        circleIdentitySmoothFamily_apply, Circle.coe_one]
    rw [fderiv_apply_one_eq_deriv, h, deriv_const]
  have hconst := (hD.tendsto circleIdentitySmoothFamily).comp hlim
  simp only [Function.comp_def, hk, h₀] at hconst
  exact Complex.I_ne_zero (tendsto_const_nhds_iff.mp hconst)

/-- **The joint weak Whitney topology is strictly finer than the compact-open topology** on the
smooth families of diffeomorphisms of the circle over the circle. -/
theorem jointWeakWhitneyTopology_lt_compactOpenTopology_circle :
    Diffeomorph.SmoothFamily.jointWeakWhitneyTopology <
      (Diffeomorph.SmoothFamily.compactOpenTopology : TopologicalSpace
        (Diffeomorph.SmoothFamily (𝓡 1) (𝓡 1) (𝓡 1) ∞ Circle Circle Circle)) := by
  refine lt_of_le_of_ne
    Diffeomorph.SmoothFamily.jointWeakWhitneyTopology_le_compactOpenTopology fun heq ↦ ?_
  apply not_continuous_adjoint_compactOpenTopology_circle
  rw [← heq]
  let _ := Diffeomorph.SmoothFamily.jointWeakWhitneyTopology (I' := 𝓡 1) (I := 𝓡 1) (J := 𝓡 1)
    (n := ∞) (P := Circle) (M := Circle) (N := Circle)
  exact Diffeomorph.SmoothFamily.isEmbedding_adjoint.continuous

end TauCeti
