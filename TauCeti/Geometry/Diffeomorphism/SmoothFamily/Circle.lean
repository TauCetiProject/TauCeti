/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Circle.Basic
public import TauCeti.Geometry.Diffeomorphism.SmoothFamily.Basic
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp
public import TauCeti.Geometry.Manifold.ContMDiffMap.WeakWhitney.Evaluation
public import TauCeti.KnotTheory.SmoothCircle
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Circle counterexamples for smooth families of diffeomorphisms

The absolute-value rotation family `TauCeti.absRotationFamily` is continuous into the
diffeomorphism group but has no jointly smooth adjoint. The oscillating rotation families show
that the joint weak Whitney topology on smooth families is strictly finer than the compact-open
topology on the circle.

The strict comparison is not asserted for arbitrary manifolds. For compact zero-dimensional
parameter and source manifolds, the product is finite and discrete, all positive derivatives
vanish, and the two topologies agree.

## Main declarations

* `TauCeti.continuousCircleRotationHom`: circle rotations as a continuous diffeomorphism family.
* `TauCeti.absRotationFamily`: the continuous family `(t, z) ↦ exp (i |t|) z`.
* `TauCeti.absRotationFamily_notMem_range_ofSmoothFamily`: it has no jointly smooth adjoint.
* `TauCeti.not_continuous_adjoint_compactOpen_circle`: the inverse comparison is discontinuous.
* `TauCeti.jointWeakWhitney_lt_compactOpen_circle`: strictness of the topology comparison.
-/

public section

open Set Filter Topology
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney TauCeti.DiffeomorphWeakWhitney

namespace TauCeti

attribute [local instance] finrank_real_complex_fact'

/-- The rotation action of the circle on itself, as a continuous family for the weak Whitney
topology. -/
noncomputable def continuousCircleRotationHom : C(Circle, Diff (𝓡 1) Circle ∞) :=
  Diffeomorph.ofSmoothFamily circleRotationHom (by
    simpa only [circleRotationHom_apply_apply] using (contMDiff_mul (I := 𝓡 1) (n := ∞)))

/-- The continuous rotation family acts by circle multiplication. -/
@[simp]
theorem continuousCircleRotationHom_apply (a z : Circle) :
    continuousCircleRotationHom a z = a * z := by
  rw [continuousCircleRotationHom, Diffeomorph.ofSmoothFamily_apply, circleRotationHom_apply_apply]

/-- The angle `|t|`, as a continuous circle-valued map. -/
private noncomputable def absPhase : C(ℝ, Circle) :=
  Circle.exp.comp ⟨abs, continuous_abs⟩

/-- The continuous rotation family `(t,z) ↦ exp (i |t|) z` on the circle. -/
noncomputable def absRotationFamily : C(ℝ, Diff (𝓡 1) Circle ∞) :=
  continuousCircleRotationHom.comp absPhase

/-- The absolute-value rotation family has the prescribed formula. -/
@[simp]
theorem absRotationFamily_apply (t : ℝ) (z : Circle) :
    absRotationFamily t z = Circle.exp |t| * z := by
  rw [absRotationFamily, ContinuousMap.comp_apply, continuousCircleRotationHom_apply]
  -- The remaining equality is the definition of the absolute-value phase.
  rfl

/-- The absolute-value rotation family is not in the image of `ofSmoothFamily`: if its adjoint
were jointly smooth, evaluation at `z = 1` would make `t ↦ exp (i |t|)` smooth at zero. -/
theorem absRotationFamily_notMem_range_ofSmoothFamily :
    ¬ ∃ (f : ℝ → Diff (𝓡 1) Circle ∞)
      (hf : ContMDiff (𝓘(ℝ).prod (𝓡 1)) (𝓡 1) ∞ fun z : ℝ × Circle ↦ f z.1 z.2),
      Diffeomorph.ofSmoothFamily f hf = absRotationFamily := by
  rintro ⟨f, hf, heq⟩
  have hval (z : ℝ × Circle) : f z.1 z.2 = absRotationFamily z.1 z.2 := by
    have h := congrArg (fun g : C(ℝ, Diff (𝓡 1) Circle ∞) ↦ g z.1 z.2) heq
    simpa only [Diffeomorph.ofSmoothFamily_apply] using h
  have hjoint : ContMDiff (𝓘(ℝ).prod (𝓡 1)) (𝓡 1) ∞
      (fun z : ℝ × Circle ↦ absRotationFamily z.1 z.2) := hf.congr fun z ↦ (hval z).symm
  have hcircle : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ (fun t ↦ absRotationFamily t 1) :=
    hjoint.comp (contMDiff_id.prodMk contMDiff_const)
  have hcomplex : ContDiff ℝ ∞ (fun t : ℝ ↦ ((Circle.exp |t| : Circle) : ℂ)) := by
    have h := (contMDiff_coe_sphere (E := ℂ) (n := 1)).comp hcircle
    rw [contDiff_iff_contDiffAt]
    intro t
    exact h.contDiff.contDiffAt.congr_of_eventuallyEq (.of_forall fun s ↦ by
      simp only [absRotationFamily_apply, mul_one]
      -- Circle multiplication is multiplication of the underlying complex numbers.
      rfl)
  let g : ℝ → ℂ := fun t ↦ ((Circle.exp |t| : Circle) : ℂ)
  have hd : HasDerivAt g (deriv g 0) 0 := (hcomplex.differentiable (by simp) 0).hasDerivAt
  have hright : HasDerivWithinAt g Complex.I (Ici 0) 0 := by
    have h := (TauCeti.hasDerivAt_coe_circleExp 0).hasDerivWithinAt (s := Ici 0)
    have h' : HasDerivWithinAt g (Complex.I * ↑(Circle.exp 0)) (Ici 0) 0 :=
      h.congr_of_mem (fun x hx ↦ by simp [g, abs_of_nonneg hx, Circle.coe_exp]) self_mem_Ici
    simpa only [g, Circle.exp_zero, Circle.coe_one, mul_one] using h'
  have hleft : HasDerivWithinAt g (-Complex.I) (Iic 0) 0 := by
    have h₀ := (TauCeti.hasDerivAt_coe_circleExp (-0)).scomp (0 : ℝ)
      (hasDerivAt_neg (x := (0 : ℝ)))
    have h₁ : HasDerivAt (fun t : ℝ ↦ ((Circle.exp (-t) : Circle) : ℂ)) (-Complex.I) 0 := by
      simpa only [Function.comp_def, neg_zero, Circle.exp_zero, Circle.coe_one, mul_one,
        mul_neg, neg_one_smul] using h₀
    have h₂ := h₁.hasDerivWithinAt (s := Iic 0)
    exact h₂.congr_of_mem (fun x hx ↦ by simp [g, abs_of_nonpos hx, Complex.exp_neg])
      self_mem_Iic
  have hri : deriv g 0 = Complex.I :=
    (uniqueDiffWithinAt_Ici 0).eq_deriv (Ici 0) hd.hasDerivWithinAt hright
  have hli : deriv g 0 = -Complex.I :=
    (uniqueDiffWithinAt_Iic 0).eq_deriv (Iic 0) hd.hasDerivWithinAt hleft
  have him := congrArg Complex.im (hri.symm.trans hli)
  norm_num at him

/-- The smooth phase `sin ((k+1)θ) / (k+1)`, represented on the whole circle by the imaginary
part of `θ^(k+1)` divided by `k+1`. -/
private noncomputable def oscillatingPhase (k : ℕ) (θ : Circle) : ℝ :=
  ((θ ^ (k + 1) : Circle) : ℂ).im / ((k + 1 : ℕ) : ℝ)

private theorem contMDiff_oscillatingPhase (k : ℕ) :
    ContMDiff (𝓡 1) 𝓘(ℝ) ∞ (oscillatingPhase k) := by
  have hpow : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun θ : Circle ↦ θ ^ (k + 1)) := contMDiff_pow _
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞
      (fun θ : Circle ↦ ((θ ^ (k + 1) : Circle) : ℂ)) :=
    (contMDiff_coe_sphere (E := ℂ) (n := 1)).comp hpow
  exact (Complex.imCLM.contDiff.contMDiff.comp hcoe).div_const _

/-- The phase in exponential coordinates. -/
private theorem oscillatingPhase_exp (k : ℕ) (t : ℝ) :
    oscillatingPhase k (Circle.exp t) =
      Real.sin (((k + 1 : ℕ) : ℝ) * t) / ((k + 1 : ℕ) : ℝ) := by
  rw [oscillatingPhase, ← Circle.exp_natCast_mul]
  simp only [Circle.coe_exp, Complex.exp_mul_I, Complex.add_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_add]

/-- The oscillating family `(θ,z) ↦ exp (i sin ((k+1)θ) / (k+1)) z`. -/
private noncomputable def oscillatingRotationFamily (k : ℕ) :
    Diffeomorph.SmoothFamily (I := 𝓡 1) (I' := 𝓡 1) (J := 𝓡 1)
      (P := Circle) (M := Circle) (N := Circle) (n := ∞) where
  val θ := circleRotationHom (Circle.exp (oscillatingPhase k θ))
  property := by
    have hexp : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 1) ∞ (fun z : Circle × Circle ↦
        Circle.exp (oscillatingPhase k z.1)) :=
      contMDiff_circleExp.comp ((contMDiff_oscillatingPhase k).comp contMDiff_fst)
    have h := hexp.mul contMDiff_snd
    exact h.congr fun z ↦ by simp only [circleRotationHom_apply_apply, Pi.mul_apply]

/-- The oscillating rotation family has the prescribed formula. -/
@[simp]
private theorem oscillatingRotationFamily_apply (k : ℕ) (θ z : Circle) :
    (oscillatingRotationFamily k).val θ z = Circle.exp (oscillatingPhase k θ) * z := by
  -- The family is defined by rotating through the oscillating phase.
  change circleRotationHom (Circle.exp (oscillatingPhase k θ)) z = _
  rw [circleRotationHom_apply_apply]

private theorem abs_oscillatingPhase_le (k : ℕ) (θ : Circle) :
    |oscillatingPhase k θ| ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
  rw [oscillatingPhase, abs_div, abs_of_pos (by positivity : 0 < ((k + 1 : ℕ) : ℝ))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (Complex.abs_im_le_norm _).trans_eq (Circle.norm_coe _)

private noncomputable def oscillatingPhaseMap (k : ℕ) : C(Circle, Circle) :=
  Circle.exp.comp ⟨oscillatingPhase k, (contMDiff_oscillatingPhase k).continuous⟩

/-- The constant identity smooth family on the circle. -/
private noncomputable def circleIdentitySmoothFamily :
    Diffeomorph.SmoothFamily (I := 𝓡 1) (I' := 𝓡 1) (J := 𝓡 1)
      (P := Circle) (M := Circle) (N := Circle) (n := ∞) where
  val _ := Diffeomorph.refl (𝓡 1) Circle ∞
  property := contMDiff_snd

private theorem ofSmoothFamily_oscillating (k : ℕ) :
    (oscillatingRotationFamily k).ofSmoothFamily =
      continuousCircleRotationHom.comp (oscillatingPhaseMap k) := by
  apply ContinuousMap.ext
  intro θ
  apply Diffeomorph.ext
  intro z
  simp [oscillatingPhaseMap]

private theorem ofSmoothFamily_circleIdentity :
    circleIdentitySmoothFamily.ofSmoothFamily =
      ContinuousMap.const Circle (Diffeomorph.refl (𝓡 1) Circle ∞) := by
  apply ContinuousMap.ext
  intro θ
  apply Diffeomorph.ext
  intro z
  rw [Diffeomorph.SmoothFamily.ofSmoothFamily_apply]
  -- The identity family is constantly the identity diffeomorphism.
  rfl

private theorem dist_exp_zero_exp_phase_le (a : ℝ) :
    dist (Circle.exp 0) (Circle.exp a) ≤ |a| := by
  rw [Circle.exp_zero]
  -- The circle metric is the metric on the underlying complex numbers.
  change dist ((1 : Circle) : ℂ) ((Circle.exp a : Circle) : ℂ) ≤ |a|
  rw [Circle.coe_one, Circle.coe_exp, dist_comm, dist_eq_norm]
  simpa only [mul_comm, Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := a)

private theorem tendsto_oscillatingPhaseMap :
    Tendsto (fun k ↦ oscillatingPhaseMap k) atTop (𝓝 (ContinuousMap.const Circle 1)) := by
  let _ : UniformSpace Circle := PseudoMetricSpace.toUniformSpace
  rw [ContinuousMap.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff]
  intro ε hε
  have hsmall : ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) < ε :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (Iio_mem_nhds hε)
  filter_upwards [hsmall] with k hk θ
  simp only [ContinuousMap.const_apply, oscillatingPhaseMap, ContinuousMap.comp_apply]
  rw [← Circle.exp_zero]
  have hk' : 1 / ((k + 1 : ℕ) : ℝ) < ε := by
    simpa only [Nat.cast_add, Nat.cast_one] using hk
  exact (dist_exp_zero_exp_phase_le _).trans_lt ((abs_oscillatingPhase_le k θ).trans_lt hk')

/-- The oscillating families tend to the identity in the compact-open topology on
`C(Circle, Diff(Circle))`. -/
private theorem tendsto_ofSmoothFamily_oscillating :
    Tendsto (fun k ↦ (oscillatingRotationFamily k).ofSmoothFamily) atTop
      (𝓝 circleIdentitySmoothFamily.ofSmoothFamily) := by
  have h :=
    (ContinuousMap.continuous_postcomp continuousCircleRotationHom).continuousAt.tendsto.comp
      tendsto_oscillatingPhaseMap
  have hR : continuousCircleRotationHom.comp (ContinuousMap.const Circle 1) =
      ContinuousMap.const Circle (Diffeomorph.refl (𝓡 1) Circle ∞) := by
    apply ContinuousMap.ext
    intro θ
    apply Diffeomorph.ext
    intro z
    simp
  rw [hR] at h
  simpa only [Function.comp_def, ofSmoothFamily_oscillating, ofSmoothFamily_circleIdentity] using h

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

/-- In exponential coordinates, the derivative of the oscillating family at zero is `i z` for
every `k`. -/
private theorem hasDerivAt_oscillatingRotationFamily_zero (k : ℕ) (z : Circle) :
    HasDerivAt (fun t : ℝ ↦
      (((oscillatingRotationFamily k).val (Circle.exp t) z : Circle) : ℂ))
      (Complex.I * (z : ℂ)) 0 := by
  have h₀ := (TauCeti.hasDerivAt_coe_circleExp (oscillatingPhase k (Circle.exp 0))).scomp
    (0 : ℝ) (hasDerivAt_oscillatingPhase_exp_zero k)
  have h₁ : HasDerivAt (fun t : ℝ ↦
      ((Circle.exp (oscillatingPhase k (Circle.exp t)) : Circle) : ℂ)) Complex.I 0 := by
    -- The scalar derivative is the derivative of the phase, followed by complex exponentiation.
    convert h₀ using 1
    · funext t
      -- Function composition is the only identification in this step.
      rfl
    · simp [oscillatingPhase_one]
  convert h₁.mul_const (z : ℂ) using 1
  simp [oscillatingRotationFamily_apply]

private noncomputable def circleTestCurve :
    C^∞⟮𝓘(ℝ), ℝ; (𝓡 1).prod (𝓡 1), Circle × Circle⟯ :=
  ⟨fun t ↦ (Circle.exp t, 1), contMDiff_circleExp.prodMk contMDiff_const⟩

private noncomputable def circleCoe : C^∞⟮𝓡 1, Circle; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ⟨Subtype.val, contMDiff_coe_sphere⟩

/-- The scalar test of a map on the product along `t ↦ (exp (it), 1)`. -/
private noncomputable def scalarTest
    (f : C^∞⟮(𝓡 1).prod (𝓡 1), Circle × Circle; 𝓡 1, Circle⟯) :
    C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ, ℂ), ℂ⟯ :=
  (circleCoe.comp f).comp circleTestCurve

/-- The scalar test of an adjoint along `t ↦ (exp (it), 1)`. -/
private noncomputable def adjointTest
    (f : Diffeomorph.SmoothFamily (I := 𝓡 1) (I' := 𝓡 1) (J := 𝓡 1)
      (P := Circle) (M := Circle) (N := Circle) (n := ∞)) :
    C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ, ℂ), ℂ⟯ :=
  scalarTest f.adjoint

private theorem continuous_scalarTest :
    Continuous (scalarTest : C^∞⟮(𝓡 1).prod (𝓡 1), Circle × Circle; 𝓡 1, Circle⟯ →
      C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ, ℂ), ℂ⟯) := by
  have h₁ : Continuous (fun f :
      C^∞⟮(𝓡 1).prod (𝓡 1), Circle × Circle; 𝓡 1, Circle⟯ ↦ circleCoe.comp f) :=
    ContMDiffMap.continuous_postcomp_manifoldWeakWhitney circleCoe
  have h₂ : Continuous (fun f :
      C^∞⟮(𝓡 1).prod (𝓡 1), Circle × Circle; 𝓘(ℝ, ℂ), ℂ⟯ ↦
      f.comp circleTestCurve) := by
    simpa only [Function.comp_def, id_eq] using
      (ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
        (continuous_id.prodMk continuous_const))
  exact h₂.comp h₁

attribute [local instance] Diffeomorph.SmoothFamily.jointWeakWhitneyTopology

private theorem continuous_adjointTest :
    @Continuous (Diffeomorph.SmoothFamily (I := 𝓡 1) (I' := 𝓡 1) (J := 𝓡 1)
      (P := Circle) (M := Circle) (N := Circle) (n := ∞))
      C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ, ℂ), ℂ⟯
      Diffeomorph.SmoothFamily.jointWeakWhitneyTopology
      ContMDiffMap.manifoldWeakWhitneyTopology adjointTest := by
  exact continuous_scalarTest.comp Diffeomorph.SmoothFamily.isInducing_adjoint.continuous

private theorem adjointTest_oscillating_deriv (k : ℕ) :
    fderiv ℝ (adjointTest (oscillatingRotationFamily k)) 0 1 = Complex.I := by
  have h := hasDerivAt_oscillatingRotationFamily_zero k 1
  have h' : HasDerivAt (adjointTest (oscillatingRotationFamily k)) Complex.I 0 := by
    -- The adjoint test restricts the family to the curve and coerces its values to `ℂ`.
    convert h using 1
    · funext t
      -- Evaluate the two compositions, then identify the adjoint.
      change circleCoe ((oscillatingRotationFamily k).adjoint (Circle.exp t, 1)) = _
      rw [Diffeomorph.SmoothFamily.adjoint_apply]
      rfl
    · simp
  simp only [fderiv_eq_smul_deriv, h'.deriv, one_smul]

private theorem adjointTest_identity_deriv :
    fderiv ℝ (adjointTest circleIdentitySmoothFamily) 0 1 = 0 := by
  have h : HasDerivAt (adjointTest circleIdentitySmoothFamily) 0 0 := by
    -- The identity adjoint test is the constant complex-valued function `1`.
    convert (hasDerivAt_const (0 : ℝ) (1 : ℂ)) using 1
    funext t
    -- Evaluate the identity adjoint on the test curve.
    change circleCoe (circleIdentitySmoothFamily.adjoint (Circle.exp t, 1)) = 1
    rw [Diffeomorph.SmoothFamily.adjoint_apply]
    rfl
  simp only [fderiv_eq_smul_deriv, h.deriv, smul_zero]

/-- Smooth families of self-diffeomorphisms of the circle. -/
private abbrev CircleSmoothFamily :=
  Diffeomorph.SmoothFamily (I := 𝓡 1) (I' := 𝓡 1) (J := 𝓡 1)
    (P := Circle) (M := Circle) (N := Circle) (n := ∞)

private theorem tendsto_oscillating_compactOpen :
    @Tendsto ℕ CircleSmoothFamily (fun k ↦ oscillatingRotationFamily k) atTop
      (@nhds _ Diffeomorph.SmoothFamily.compactOpenTopology circleIdentitySmoothFamily) := by
  let _ : TopologicalSpace CircleSmoothFamily := Diffeomorph.SmoothFamily.compactOpenTopology
  exact Diffeomorph.SmoothFamily.isInducing_ofSmoothFamily.tendsto_nhds_iff.mpr
    tendsto_ofSmoothFamily_oscillating

/-- The inverse comparison from compact-open families to joint weak Whitney adjoints is not
continuous on the circle. -/
theorem not_continuous_adjoint_compactOpen_circle :
    ¬ @Continuous (Diffeomorph.SmoothFamily (I := 𝓡 1) (I' := 𝓡 1) (J := 𝓡 1)
      (P := Circle) (M := Circle) (N := Circle) (n := ∞))
      C^∞⟮(𝓡 1).prod (𝓡 1), Circle × Circle; 𝓡 1, Circle⟯
      Diffeomorph.SmoothFamily.compactOpenTopology ContMDiffMap.manifoldWeakWhitneyTopology
      Diffeomorph.SmoothFamily.adjoint := by
  intro hcont
  let _ : TopologicalSpace CircleSmoothFamily := Diffeomorph.SmoothFamily.compactOpenTopology
  have hlim := hcont.continuousAt.tendsto.comp tendsto_oscillating_compactOpen
  let _ : TopologicalSpace CircleSmoothFamily := Diffeomorph.SmoothFamily.jointWeakWhitneyTopology
  have htest : Tendsto (fun k ↦ adjointTest (oscillatingRotationFamily k)) atTop
      (𝓝 (adjointTest circleIdentitySmoothFamily)) := by
    simpa only [adjointTest, Function.comp_def] using
      continuous_scalarTest.continuousAt.tendsto.comp hlim
  have hder := (ContMDiffMap.continuous_fderiv_apply (by simp) 0 1).continuousAt.tendsto.comp htest
  have hconst : Tendsto (fun _ : ℕ ↦ Complex.I) atTop (𝓝 0) := by
    simpa only [Function.comp_def, adjointTest_oscillating_deriv,
      adjointTest_identity_deriv] using hder
  exact Complex.I_ne_zero (tendsto_const_nhds_iff.mp hconst)

/-- On the circle, compact-open convergence on smooth families is strictly coarser than joint
weak Whitney convergence of their adjoints. -/
theorem jointWeakWhitney_lt_compactOpen_circle :
    Diffeomorph.SmoothFamily.jointWeakWhitneyTopology (I := 𝓡 1) (I' := 𝓡 1) (J := 𝓡 1)
      (P := Circle) (M := Circle) (N := Circle) (n := ∞) <
      Diffeomorph.SmoothFamily.compactOpenTopology := by
  refine lt_of_le_of_ne Diffeomorph.SmoothFamily.jointWeakWhitney_le_compactOpen ?_
  intro heq
  apply not_continuous_adjoint_compactOpen_circle
  have h : @Continuous CircleSmoothFamily
    C^∞⟮(𝓡 1).prod (𝓡 1), Circle × Circle; 𝓡 1, Circle⟯
    Diffeomorph.SmoothFamily.jointWeakWhitneyTopology ContMDiffMap.manifoldWeakWhitneyTopology
    Diffeomorph.SmoothFamily.adjoint := Diffeomorph.SmoothFamily.isInducing_adjoint.continuous
  rwa [heq] at h

end TauCeti
