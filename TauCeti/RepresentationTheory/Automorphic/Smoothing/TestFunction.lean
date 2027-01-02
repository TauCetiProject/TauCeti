/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.TestFunction.Adelic.Convolution
public import TauCeti.Geometry.Lie.TestFunction.Adelic.Translate
public import TauCeti.RepresentationTheory.Automorphic.SmoothForm.FiniteHecke
public import TauCeti.RepresentationTheory.Automorphic.SmoothForm.TestFunction
public import TauCeti.RepresentationTheory.Automorphic.Smoothing.Basic
public import TauCeti.Geometry.Lie.SchwartzFunction.Adelic.TestFunction
import TauCeti.MeasureTheory.Group.Arithmetic

/-!
# Adelic test functions acting on smooth automorphic forms

Let `G` be a real Lie group and `D` a topological group, for instance the archimedean and the finite
adelic points of a reductive group, with measures `μ` and `m` which are finite on compact sets, `m`
left invariant. Let `H` be a height on `G × D` and `Γ` a subgroup of `G × D`. An adelic test
function `F` in `C_c^∞(G) ⊗ C_c^∞(D)` acts on continuous functions on `G × D` by right convolution,
`(R(F) f) x = ∫ p, F p * f (x * p) ∂(μ.prod m)`. This file proves that the operators `R(F)` preserve

* the functions of uniform moderate growth which are left invariant under `Γ`;
* the smooth automorphic forms, that is, finiteness under the centre of the enveloping algebra.

On the functions of a fixed open level and exponent, `R(F)` is a continuous operator to the
functions of some open level, which depends only on `F` and the first level, with the same exponent.
For a pure tensor `a ⊗ h` it is the finite Hecke operator of `h` followed by the integrated operator
of `a` (`TauCeti.UniformGrowthStage.integratedOperator`).

The integrand has compact support, so there is no condition on the height. In contrast, the
operators of Schwartz functions (`TauCeti.AdelicSchwartzFunction.smoothing`) need a negative power
of the height to be integrable on `G`. They are defined on all measurable functions of moderate
growth; on test functions and functions of uniform moderate growth the two operators agree.

## Main definitions

* `TauCeti.adelicSmoothFunctions.testFunctionAction`: the operators `R(F)` on
  the functions of uniform moderate growth, linear in `F`.
* `TauCeti.adelicSmoothFunctions.smoothAutomorphicFormsTestFunctionAction`: the operators `R(F)` on
  the smooth automorphic forms.

## Main results

* `TauCeti.adelicSmoothFunctions.integrable_toFunction_mul`: the integral defining `R(F) f`
  converges absolutely.
* `TauCeti.adelicSmoothFunctions.exists_openSubgroup_forall_exists_continuousLinearMap_eq_integral`:
  `R(F)` is continuous between the Fréchet spaces of functions of fixed open level and exponent.
* `TauCeti.adelicSmoothFunctions.testFunctionAction_mem_smoothAutomorphicForms`:
  `R(F)` preserves smooth automorphic forms.
* `TauCeti.adelicSmoothFunctions.testFunctionAction_convolution`,
  `TauCeti.adelicSmoothFunctions.smoothAutomorphicFormsTestFunctionAction_convolution`:
  `R(F ⋆ F') = R(F) R(F')`, if `μ` is left invariant.
* `TauCeti.adelicSmoothFunctions.coe_testFunctionAction_tmul_normalizedIndicator`:
  on functions of compact open level `J`, `R(a ⊗ e_J)` is the integrated operator of `a`.
  So `R(u_U ⊗ e_J) f` tends to `f` along the smooth approximate identities `u_U`, by
  `TauCeti.UniformGrowthStage.tendsto_integratedOperator_smoothApproximateIdentity`, if `μ` is
  positive on nonempty open sets.
* `TauCeti.adelicSmoothFunctions.eq_zero_of_forall_testFunctionAction_eq_zero`:
  a function annihilated by all `R(F)` vanishes, if `μ` and `m` are positive on nonempty open sets
  and `D` has a compact open subgroup.

## References

* R. Beuzart-Plessis, P.-H. Chaudouard and M. Zydor, arXiv:2007.05601, §§2.5.7–2.5.8 and 2.7.1.
* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.
-/

public section

noncomputable section

open Asymptotics Filter Function LocallyConstant MeasureTheory Topology
open scoped ContDiff Manifold TensorProduct

namespace TauCeti

open AdelicTestFunction HaarMeasureWithValues UniformGrowthStage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  [MeasurableSpace G] [OpensMeasurableSpace G]
  {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D]
  [MeasurableSpace D] [BorelSpace D] [SecondCountableTopologyEither G D]
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [SFinite μ]
  (m : Measure D) [m.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts m] [SFinite m]
  {H : GroupHeight (G × D)} {Γ : Subgroup (G × D)}

namespace adelicSmoothFunctions

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space D] [m.IsMulLeftInvariant] [SFinite μ]
  [SFinite m] in
/-- **The integral defining `R(F) f` converges absolutely**: the integrand is continuous with
compact support. -/
theorem integrable_toFunction_mul (F : AdelicTestFunction I G D)
    (f : adelicSmoothFunctions I G D) (x : G × D) :
    Integrable (fun p ↦ toFunction I G D F p * f.val (x * p)) (μ.prod m) := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have hf := (adelicSmoothFunctions.continuous f).comp (continuous_const_mul x)
  exact ((continuous_toFunction F).mul hf).integrable_of_hasCompactSupport
    (hasCompactSupport_toFunction F).mul_right

/-- The operator of a pure tensor `a ⊗ h` is the composition of those of `a` and `h`. -/
private theorem val_toSmooth_integratedOperator_finiteHecke {J J' : OpenSubgroup D} {N : ℝ}
    (a : LieTestFunction I G) {h : compactlySupported ℂ D ℂ}
    (hh : J'.toSubgroup ≤ (compactlySupportedRep ℂ D D ℂ).stabilizer h)
    (f : UniformGrowthStage I H Γ J.toSubgroup N) (x : G × D) :
    (toSmooth I H Γ J'.toSubgroup N (integratedOperator I H Γ J' N μ a
      (finiteHecke (ofMeasureRCLike ℂ m) hh f))).val x =
        ∫ p, toFunction I G D (a ⊗ₜ h) p *
          (toSmooth I H Γ J.toSubgroup N f).val (x * p) ∂μ.prod m := by
  rw [integral_prod _ (integrable_toFunction_mul μ m _ _ x)]
  simp [val_integratedAction_ofMeasureRCLike_apply, mul_assoc, integral_const_mul, Prod.mul_def]

/-- **The operators `R(F)` are continuous on functions of fixed level and exponent.** For an adelic
test function `F` and an open level `J` there is an open level `J'` such that `R(F)` is a continuous
linear map from the functions of level `J` to those of level `J'`, for all heights, groups `Γ` and
exponents. -/
theorem exists_openSubgroup_forall_exists_continuousLinearMap_eq_integral
    (F : AdelicTestFunction I G D) (J : OpenSubgroup D) :
    ∃ J' : OpenSubgroup D, ∀ (H : GroupHeight (G × D)) (Γ : Subgroup (G × D)) (N : ℝ),
      ∃ T : UniformGrowthStage I H Γ J.toSubgroup N →L[ℂ] UniformGrowthStage I H Γ J'.toSubgroup N,
        ∀ f x, (toSmooth I H Γ J'.toSubgroup N (T f)).val x = ∫ p, toFunction I G D F p *
          (toSmooth I H Γ J.toSubgroup N f).val (x * p) ∂μ.prod m := by
  induction F using TensorProduct.inductionOn with
  | tmul a h =>
    exact ⟨⟨(compactlySupportedRep ℂ D D ℂ).stabilizer h,
      Representation.IsSmooth.isOpen_stabilizer h⟩,
      fun H Γ N ↦ ⟨integratedOperator I H Γ _ N μ a ∘L finiteHecke _ le_rfl,
        val_toSmooth_integratedOperator_finiteHecke μ m a le_rfl⟩⟩
  | add F F' h h' =>
    obtain ⟨J₁, h₁⟩ := h
    obtain ⟨J₂, h₂⟩ := h'
    refine ⟨J₁ ⊓ J₂, fun H Γ N ↦ ?_⟩
    obtain ⟨T₁, hT₁⟩ := h₁ H Γ N
    obtain ⟨T₂, hT₂⟩ := h₂ H Γ N
    refine ⟨inclusion le_rfl (OpenSubgroup.toSubgroup_le.2 inf_le_left) (isBigO_refl _ _) ∘L T₁ +
      inclusion le_rfl (OpenSubgroup.toSubgroup_le.2 inf_le_right) (isBigO_refl _ _) ∘L T₂,
        fun f x ↦ ?_⟩
    simp [hT₁, hT₂, add_mul, integral_add (integrable_toFunction_mul μ m F _ x)
      (integrable_toFunction_mul μ m F' _ x)]

/-- `R(F) f` is a function of uniform moderate growth if `f` is. -/
private theorem exists_mem_uniformModerateGrowth (F : AdelicTestFunction I G D)
    {f : adelicSmoothFunctions I G D} (hf : f ∈ uniformModerateGrowth I H Γ) :
    ∃ h : (fun x ↦ ∫ p, toFunction I G D F p * f.val (x * p) ∂μ.prod m) ∈
      adelicSmoothFunctions I G D, ⟨_, h⟩ ∈ uniformModerateGrowth I H Γ := by
  obtain ⟨J, N, hf⟩ := (mem_uniformModerateGrowth_iff_exists_stage H.one_le).1 hf
  obtain ⟨J', hJ'⟩ := exists_openSubgroup_forall_exists_continuousLinearMap_eq_integral μ m F J
  obtain ⟨T, hT⟩ := hJ' H Γ N
  have h := funext (hT (.mk f hf))
  simp only [toSmooth_mk] at h
  simp only [← h]
  exact ⟨Subtype.property _, uniformGrowthStage_le_uniformModerateGrowth (toSmooth_mem _)⟩

variable (H Γ) in
/-- **Adelic test functions act on the functions of uniform moderate growth** by
`(R(F) f) x = ∫ p, F p * f (x * p) ∂(μ.prod m)`. -/
def testFunctionAction :
    AdelicTestFunction I G D →ₗ[ℂ] Module.End ℂ (uniformModerateGrowth I H Γ) :=
  LinearMap.mk₂ ℂ
    (fun F f ↦ ⟨⟨_, (exists_mem_uniformModerateGrowth μ m F f.property).choose⟩,
      (exists_mem_uniformModerateGrowth μ m F f.property).choose_spec⟩)
    (fun F F' f ↦ Subtype.ext <| Subtype.ext <| funext fun x ↦ by
      simpa [add_mul] using integral_add (integrable_toFunction_mul μ m F f.val x)
        (integrable_toFunction_mul μ m F' f.val x))
    (fun c F f ↦ Subtype.ext <| Subtype.ext <| funext fun x ↦ by
      simp [mul_assoc, integral_const_mul])
    (fun F f f' ↦ Subtype.ext <| Subtype.ext <| funext fun x ↦ by
      simpa [mul_add] using integral_add (integrable_toFunction_mul μ m F f.val x)
        (integrable_toFunction_mul μ m F f'.val x))
    (fun c F f ↦ Subtype.ext <| Subtype.ext <| funext fun x ↦ by
      simp [mul_left_comm _ c, integral_const_mul])

/-- The values of `R(F) f`. -/
@[simp]
theorem val_testFunctionAction_apply (F : AdelicTestFunction I G D)
    (f : uniformModerateGrowth I H Γ) (x : G × D) :
    (testFunctionAction μ m H Γ F f).val.val x =
      ∫ p, toFunction I G D F p * f.val.val (x * p) ∂μ.prod m :=
  (rfl)

/-- **A pure tensor acts by the composition of two operators**: if `h` is fixed by `J'` under left
translation, then `R(a ⊗ h)` maps level `J` to level `J'`, and it is the finite Hecke operator of
`h` followed by the integrated operator of `a`. -/
theorem coe_testFunctionAction_tmul {J J' : OpenSubgroup D} {N : ℝ}
    (a : LieTestFunction I G) {h : compactlySupported ℂ D ℂ}
    (hh : J'.toSubgroup ≤ (compactlySupportedRep ℂ D D ℂ).stabilizer h)
    {f : uniformModerateGrowth I H Γ} {g : UniformGrowthStage I H Γ J.toSubgroup N}
    (hg : toSmooth I H Γ J.toSubgroup N g = f) :
    (testFunctionAction μ m H Γ (a ⊗ₜ h) f : adelicSmoothFunctions I G D) =
      toSmooth I H Γ J'.toSubgroup N
        (integratedOperator I H Γ J' N μ a (finiteHecke (ofMeasureRCLike ℂ m) hh g)) :=
  Subtype.ext <| funext fun x ↦ by
    rw [val_toSmooth_integratedOperator_finiteHecke, hg, val_testFunctionAction_apply]

/-- **Adelic test functions preserve smooth automorphic forms**: if `f` is finite under the centre
of the enveloping algebra, then so is `R(F) f`. -/
theorem testFunctionAction_mem_smoothAutomorphicForms
    (F : AdelicTestFunction I G D) {f : uniformModerateGrowth I H Γ}
    (hf : f.val ∈ smoothAutomorphicForms I H Γ) :
    (testFunctionAction μ m H Γ F f).val ∈ smoothAutomorphicForms I H Γ := by
  obtain ⟨J, N, 𝔞, h𝔞, g, hg, hgf⟩ := mem_smoothAutomorphicForms_iff_exists_stage.1 hf
  induction F using TensorProduct.inductionOn with
  | tmul a h =>
    let J' : OpenSubgroup D := ⟨(compactlySupportedRep ℂ D D ℂ).stabilizer h,
      Representation.IsSmooth.isOpen_stabilizer h⟩
    obtain ⟨𝔟, h𝔟, hab⟩ :=
      exists_ideal_forall_integratedOperator_mem_smoothAutomorphicStage (D := D) μ a 𝔞
    rw [coe_testFunctionAction_tmul (J' := J') μ m a le_rfl hgf]
    exact toSmooth_mem_smoothAutomorphicForms <|
      hab H Γ J' N _ (finiteHecke_mem_smoothAutomorphicStage _ le_rfl hg)
  | add F F' h h' =>
    rw [map_add, LinearMap.add_apply, Submodule.coe_add]
    exact add_mem h h'

variable (H Γ) in
/-- **Adelic test functions act on the smooth automorphic forms** by
`(R(F) f) x = ∫ p, F p * f (x * p) ∂(μ.prod m)`. -/
def smoothAutomorphicFormsTestFunctionAction :
    AdelicTestFunction I G D →ₗ[ℂ] Module.End ℂ (smoothAutomorphicForms I H Γ) :=
  LinearMap.mk₂ ℂ
    (fun F f ↦ ⟨testFunctionAction μ m H Γ F
        (Submodule.inclusion smoothAutomorphicForms_le_uniformModerateGrowth f),
      testFunctionAction_mem_smoothAutomorphicForms μ m F f.property⟩)
    (fun F F' f ↦ Subtype.ext <| by simp) (fun c F f ↦ Subtype.ext <| by simp)
    (fun F f f' ↦ Subtype.ext <| by simp) (fun c F f ↦ Subtype.ext <| by simp)

/-- The action on smooth automorphic forms is the restriction of that on functions of uniform
moderate growth. -/
theorem coe_smoothAutomorphicFormsTestFunctionAction_apply (F : AdelicTestFunction I G D)
    (f : smoothAutomorphicForms I H Γ) :
    (smoothAutomorphicFormsTestFunctionAction μ m H Γ F f : adelicSmoothFunctions I G D) =
      testFunctionAction μ m H Γ F
        (Submodule.inclusion smoothAutomorphicForms_le_uniformModerateGrowth f) :=
  (rfl)

/-- The values of `R(F) f`, for a smooth automorphic form `f`. -/
@[simp]
theorem val_smoothAutomorphicFormsTestFunctionAction_apply (F : AdelicTestFunction I G D)
    (f : smoothAutomorphicForms I H Γ) (x : G × D) :
    (smoothAutomorphicFormsTestFunctionAction μ m H Γ F f).val.val x =
      ∫ p, toFunction I G D F p * f.val.val (x * p) ∂μ.prod m :=
  (rfl)

section Invariant

variable [MeasurableMul G] [μ.IsMulLeftInvariant]

/-- **Convolution acts by composition** on the functions of uniform moderate growth:
`R(F ⋆ F') = R(F) R(F')` for a left-invariant measure `μ`. -/
theorem testFunctionAction_convolution (F F' : AdelicTestFunction I G D) :
    testFunctionAction μ m H Γ (convolution μ (.ofMeasureRCLike ℂ m) F F') =
      testFunctionAction μ m H Γ F * testFunctionAction μ m H Γ F' :=
  LinearMap.ext fun f ↦ Subtype.ext <| Subtype.ext <| funext fun x ↦ by
    have := topologicalGroup_of_lieGroup I ∞ (G := G)
    have h := integral_mconvolution_smul_of_hasCompactSupport (μ := μ.prod m) (ν := μ.prod m)
      (continuous_toFunction F) (hasCompactSupport_toFunction F) (continuous_toFunction F')
      (hasCompactSupport_toFunction F')
      ((adelicSmoothFunctions.continuous f.val).comp (continuous_const_mul x))
    simpa [toFunction_convolution_ofMeasureRCLike, mconvolution_def, mul_assoc] using h

/-- **Convolution acts by composition** on the smooth automorphic forms:
`R(F ⋆ F') = R(F) R(F')` for a left-invariant measure `μ`. -/
theorem smoothAutomorphicFormsTestFunctionAction_convolution (F F' : AdelicTestFunction I G D) :
    smoothAutomorphicFormsTestFunctionAction μ m H Γ (convolution μ (.ofMeasureRCLike ℂ m) F F') =
      smoothAutomorphicFormsTestFunctionAction μ m H Γ F *
        smoothAutomorphicFormsTestFunctionAction μ m H Γ F' :=
  LinearMap.ext fun f ↦ Subtype.ext <| Subtype.ext <| funext fun x ↦ by
    simpa using congr(($(testFunctionAction_convolution (H := H) (Γ := Γ) μ m F F')
      ⟨f.val, smoothAutomorphicForms_le_uniformModerateGrowth f.property⟩).val.val x)

/-- **Translation**: `R(y) (R(F) f) = R(F (y⁻¹ ·)) f` for a left-invariant measure `μ`. -/
theorem rightTranslate_testFunctionAction (y : G × D)
    (F : AdelicTestFunction I G D) (f : uniformModerateGrowth I H Γ) :
    rightTranslate I G D y (testFunctionAction μ m H Γ F f).val =
      testFunctionAction μ m H Γ (leftTranslate y F) f :=
  Subtype.ext <| funext fun x ↦ by
    have := topologicalGroup_of_lieGroup I ∞ (G := G)
    have h := integral_mul_left_eq_self (μ := μ.prod m)
      (fun p ↦ toFunction I G D (leftTranslate y F) p * f.val.val (x * p)) y
    simpa [mul_assoc, ← Prod.mul_def] using h

end Invariant

/-- On the functions of compact open level `J` the test function `a ⊗ e_J`, for the normalized
indicator `e_J` of `J`, acts as the integrated operator of `a`. -/
theorem coe_testFunctionAction_tmul_normalizedIndicator {J : OpenSubgroup D}
    {N : ℝ} (hJ : IsCompact (J : Set D)) (hν : IsUnit (ofMeasureRCLike ℂ m (J.toCompactOpens hJ)))
    (a : LieTestFunction I G) {f : uniformModerateGrowth I H Γ}
    {g : UniformGrowthStage I H Γ J.toSubgroup N} (hg : toSmooth I H Γ J.toSubgroup N g = f) :
    (testFunctionAction μ m H Γ (a ⊗ₜ
        (HeckeAlgebra.normalizedIndicator _ J hJ hν).toCompactlySupported) f :
      adelicSmoothFunctions I G D) =
      toSmooth I H Γ J.toSubgroup N (integratedOperator I H Γ J N μ a g) := by
  rw [coe_testFunctionAction_tmul μ m a (HeckeAlgebra.le_stabilizer_normalizedIndicator hν) hg]
  congr 2
  ext1
  rw [toSmooth_finiteHecke, integratedAction_normalizedIndicator_eq_self_iff_mem_level]
  exact (mem_uniformGrowthStage.1 (toSmooth_mem g)).1

/-- **Only zero is annihilated by all test functions**: if `μ` and `m` are positive on nonempty open
sets and `D` has a compact open subgroup, then a function `f` of uniform moderate growth with
`R(F) f = 0` for all `F` is zero. -/
theorem eq_zero_of_forall_testFunctionAction_eq_zero
    [μ.IsOpenPosMeasure] [m.IsOpenPosMeasure] (hD : ∃ K : OpenSubgroup D, IsCompact (K : Set D))
    {f : uniformModerateGrowth I H Γ}
    (hf : ∀ F, testFunctionAction μ m H Γ F f = 0) : f = 0 := by
  have : m.IsHaarMeasure := {}
  obtain ⟨J, N, hJ⟩ := (mem_uniformModerateGrowth_iff_exists_stage H.one_le).1 f.property
  obtain ⟨K₀, hK₀⟩ := hD
  let K := J ⊓ K₀
  have hK : IsCompact (K : Set D) :=
    hK₀.of_isClosed_subset K.isClosed (SetLike.coe_subset_coe.2 inf_le_right)
  let g : UniformGrowthStage I H Γ K.toSubgroup N :=
    .mk f <| uniformGrowthStage_le le_rfl (OpenSubgroup.toSubgroup_le.2 inf_le_left)
      (isBigO_refl _ _) hJ
  have hg (a : LieTestFunction I G) : integratedOperator I H Γ K N μ a g = 0 := by
    refine toSmooth_injective ?_
    rw [← coe_testFunctionAction_tmul_normalizedIndicator μ m hK
      (isUnit_ofMeasureRCLike_apply ℂ m K hK) a (toSmooth_mk _ _), hf, map_zero,
      ZeroMemClass.coe_zero]
  have h := tendsto_integratedOperator_smoothApproximateIdentity μ g
  simp only [hg] at h
  have h0 : g = 0 := tendsto_nhds_unique h tendsto_const_nhds
  exact Subtype.ext <| by simpa [g] using congr(toSmooth I H Γ K.toSubgroup N $h0)

/-- **Comparison with Schwartz functions.** If a negative power of the height is integrable, so that
Schwartz functions act on measurable functions of moderate growth, then the two operators of a test
function agree on functions of uniform moderate growth. -/
theorem smoothing_ofTestFunction_eq_testFunctionAction [BorelSpace G]
    [SecondCountableTopology G] [μ.IsMulLeftInvariant] (hH : H.restrictFst.HasIntegrableInvPow μ)
    (F : AdelicTestFunction I G D) {f : uniformModerateGrowth I H Γ}
    {φ : H.moderateGrowthSubmodule ℂ ℂ (μ.prod m)} (hφ : φ.val = f.val.val) :
    AdelicSchwartzFunction.smoothing hH
        (AdelicSchwartzFunction.ofTestFunction I H.restrictFst D F) φ =
      testFunctionAction μ m H Γ F f :=
  Subtype.ext <| funext fun x ↦ by simp [hφ, AdelicSchwartzFunction.ofTestFunction_apply]

end adelicSmoothFunctions

end TauCeti
