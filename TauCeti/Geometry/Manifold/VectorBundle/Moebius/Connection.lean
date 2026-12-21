/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Moebius.Sections
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Circle.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Circle
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# The flat metric connection on the Möbius line

The two standard trivializations of the Möbius line over the unit circle are isometric for its
fibre metric, which is therefore smooth. In the unit section of either trivialization, a metric
connection differentiates the real coefficient, so the connection is flat. Along the unit rotation
field of the circle, the covariant derivative of a smooth section is the derivative of its
angular coefficient, and the connection Laplacian, taken with the Levi-Civita connection of the
round circle, is minus the second derivative of the angular coefficient.

## Main definitions and results

* `TauCeti.moebiusCircleRotationField`: the unit rotation field `z ↦ i z`, as a smooth vector
  field on `Circle`.
* `TauCeti.instIsContMDiffRiemannianBundleMoebiusCore`: the fibre metric is smooth.
* `TauCeti.exists_smooth_metricConnection_moebiusCore`: the Möbius line has a smooth metric
  connection.
* `TauCeti.covariantDerivative_moebiusUnitSection_eq_zero`: a metric connection kills the unit
  section of a standard trivialization.
* `TauCeti.moebiusAngularLift_covariantDerivative_rotationField`: `∇_∂ₓ s` has angular coefficient
  `f'`, where `f` is the angular coefficient of `s`.
* `TauCeti.moebiusAngularLift_roughLaplacian`: `∇*∇ s` has angular coefficient `-f''`.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Manifold Module Real Set
open scoped ContDiff InnerProductSpace Manifold Real TauCeti.RoundCircle Topology

namespace TauCeti

attribute [local instance] finrank_real_complex_fact'

local notation "Vₘ" => moebiusCore.Fiber
local notation "S" => Cₛ^∞⟮𝓡 1; ℝ, Vₘ⟯

/-- The unit rotation field `z ↦ i z` of the circle (`TauCeti.circleRotationField`), as a smooth
vector field on `Circle`, the base of the Möbius line. -/
def moebiusCircleRotationField :
    Cₛ^∞⟮𝓡 1; EuclideanSpace ℝ (Fin 1), fun z : Circle ↦ TangentSpace (𝓡 1) z⟯ :=
  circleRotationField

private theorem moebiusLocalTriv_inner (i : Bool) {z : Circle}
    (hz : z ∈ (moebiusCore.localTriv i).baseSet) (u v : Vₘ z) :
    ⟪(moebiusCore.localTriv i ⟨z, u⟩).2, (moebiusCore.localTriv i ⟨z, v⟩).2⟫_ℝ =
      ⟪u, v⟫_ℝ := by
  let e := moebiusCore.localTriv i
  let L : Vₘ z →ₗᵢ[ℝ] ℝ :=
    { toLinearMap := (e.continuousLinearMapAt ℝ z).toLinearMap
      norm_map' := by
        intro w
        rw [ContinuousLinearMap.coe_coe, moebiusCore.localTriv_continuousLinearMapAt hz]
        exact norm_moebiusCore_coordChange _ _ _ _ }
  simpa only [L, e, LinearIsometry.coe_mk, ContinuousLinearMap.coe_coe,
    Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hz] using L.inner_map_map u v

/-- The native fibre metric of the Möbius line is smooth. -/
instance instIsContMDiffRiemannianBundleMoebiusCore :
    IsContMDiffRiemannianBundle (𝓡 1) ∞ ℝ Vₘ where
  exists_contMDiff := by
    refine ⟨fun z ↦ innerSL ℝ (E := Vₘ z), fun z ↦ ?_, fun _ _ _ ↦ rfl⟩
    rw [contMDiffAt_section_iff]
    let e := trivializationAt ℝ Vₘ z
    let C : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := innerSL ℝ
    have hc : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ →L[ℝ] ℝ →L[ℝ] ℝ) ∞ (fun _ : Circle ↦ C) z :=
      contMDiffAt_const
    apply hc.congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt ℝ Vₘ z)] with y hy
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    rw [hom_trivializationAt_apply, inCoordinates_apply_eq₂ hy hy (by simp)]
    have he : e = moebiusCore.localTriv (moebiusCore.indexAt z) := moebiusCore.trivializationAt z
    have h := moebiusLocalTriv_inner (moebiusCore.indexAt z) (he ▸ hy) (e.symm y v) (e.symm y w)
    rw [← he, e.apply_mk_symm hy v, e.apply_mk_symm hy w] at h
    simpa only [C, innerSL_apply_apply ℝ, Trivial.fiberBundle_trivializationAt',
      Trivial.linearMapAt_trivialization, LinearMap.id_apply] using h.symm

/-- The smooth Möbius line admits a smooth metric connection. -/
theorem exists_smooth_metricConnection_moebiusCore :
    ∃ cov : CovariantDerivative (𝓡 1) ℝ Vₘ,
      ContMDiffCovariantDerivative cov ∞ ∧ cov.IsMetricCompatible :=
  CovariantDerivative.exists_contMDiffCovariantDerivative_isMetricCompatible
    (I := 𝓡 1) (F := ℝ) (V := Vₘ) (n := (⊤ : ℕ∞)) (k := ∞) (by simp)

/-- The unit section on the base set of a standard Möbius trivialization. -/
def moebiusUnitSection (i : Bool) (z : Circle) : Vₘ z :=
  (moebiusCore.localTriv i).symm z 1

private theorem moebiusCoordinate_unit (i : Bool) {z : Circle} (hz : z ∈ moebiusBaseSet i) :
    moebiusCoordinate i (moebiusUnitSection i) z = 1 := by
  have hz' : z ∈ (moebiusCore.localTriv i).baseSet :=
    (moebiusCore_localTriv_baseSet i).symm ▸ hz
  rw [moebiusCoordinate_apply, moebiusUnitSection, (moebiusCore.localTriv i).apply_mk_symm hz' 1]

/-- The unit section of a standard Möbius trivialization is smooth on its base set. -/
theorem contMDiffAt_moebiusUnitSection (i : Bool) {z : Circle} (hz : z ∈ moebiusBaseSet i) :
    ContMDiffAt (𝓡 1) ((𝓡 1).prod 𝓘(ℝ)) ∞
      (fun x ↦ TotalSpace.mk' ℝ x (moebiusUnitSection i x)) z := by
  apply (contMDiffAt_section_iff_contMDiffAt_moebiusCoordinate i hz _).2
  refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
  have hz' : z ∈ moebiusCore.baseSet i := (moebiusCore_baseSet i).symm ▸ hz
  filter_upwards [(moebiusCore.isOpen_baseSet i).mem_nhds hz'] with y hy
  exact moebiusCoordinate_unit i ((moebiusCore_baseSet i) ▸ hy)

/-- In a standard unit section, the connection of the real Möbius line is flat. -/
theorem covariantDerivative_moebiusUnitSection_eq_zero {cov : CovariantDerivative (𝓡 1) ℝ Vₘ}
    (hcov : cov.IsMetricCompatible) (i : Bool) {z : Circle} (hz : z ∈ moebiusBaseSet i) :
    cov (moebiusUnitSection i) z = 0 := by
  let e := moebiusCore.localTriv i
  have hz' : z ∈ e.baseSet := (moebiusCore_localTriv_baseSet i).symm ▸ hz
  have hinner : (fun y ↦ ⟪moebiusUnitSection i y, moebiusUnitSection i y⟫_ℝ) =ᶠ[𝓝 z] 1 := by
    filter_upwards [e.open_baseSet.mem_nhds hz'] with y hy
    have h := moebiusLocalTriv_inner i hy (moebiusUnitSection i y) (moebiusUnitSection i y)
    rw [← moebiusCoordinate_apply i (moebiusUnitSection i)] at h
    rw [moebiusCoordinate_unit i ((moebiusCore_localTriv_baseSet i) ▸ hy)] at h
    simpa using h.symm
  ext v
  have h := hcov.inner_apply_self_eq_zero_of_eventuallyEq_const
    ((contMDiffAt_moebiusUnitSection i hz).mdifferentiableAt (by simp)) hinner v
  have he := moebiusLocalTriv_inner i hz' (cov (moebiusUnitSection i) z v) (moebiusUnitSection i z)
  rw [← moebiusCoordinate_apply i (moebiusUnitSection i)] at he
  rw [moebiusCoordinate_unit i hz, h, Real.inner_apply, mul_one] at he
  rw [zero_apply]
  rw [← e.symm_apply_apply_mk hz' (cov (moebiusUnitSection i) z v), he,
    ← e.symmL_apply (R := ℝ) hz' 0, map_zero]

private theorem moebiusCoordinate_covariantDerivative {cov : CovariantDerivative (𝓡 1) ℝ Vₘ}
    (hcov : cov.IsMetricCompatible) (s : S) (i : Bool) {z : Circle} (hz : z ∈ moebiusBaseSet i)
    (X : ∀ x : Circle, TangentSpace (𝓡 1) x) :
    moebiusCoordinate i (fun x ↦ cov s x (X x)) z =
      mvfderiv (𝓡 1) (moebiusCoordinate i (fun x ↦ s x)) z (X z) := by
  let e := moebiusCore.localTriv i
  let g := moebiusCoordinate i (fun x ↦ s x)
  let b := moebiusUnitSection i
  have hz' : z ∈ e.baseSet := (moebiusCore_localTriv_baseSet i).symm ▸ hz
  have hg := (contMDiffAt_section_iff_contMDiffAt_moebiusCoordinate i hz _).1 (s.contMDiff z)
  have hs : ∀ᶠ y in 𝓝 z, s y = (g • b) y := by
    filter_upwards [e.open_baseSet.mem_nhds hz'] with y hy
    calc
      s y = e.symm y (g y) := by
        dsimp only [g]
        rw [moebiusCoordinate_apply, e.symm_apply_apply_mk hy]
      _ = e.symmL ℝ y (g y • (1 : ℝ)) := by rw [smul_eq_mul, mul_one, e.symmL_apply (R := ℝ) hy]
      _ = (g • b) y := by
        rw [map_smul, e.symmL_apply (R := ℝ) hy]
        rfl
  have hcovz := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq_of_mem
    s.mdifferentiableAt hs
  have hvalue : cov s z (X z) = mvfderiv (𝓡 1) g z (X z) • b z := by
    rw [hcovz, cov.isCovariantDerivativeOnUniv.leibniz_apply
      ((contMDiffAt_moebiusUnitSection i hz).mdifferentiableAt (by simp))
      (hg.mdifferentiableAt (by simp)),
      covariantDerivative_moebiusUnitSection_eq_zero hcov i hz, zero_apply,
      smul_zero, zero_add]
  rw [moebiusCoordinate_apply]
  rw [hvalue, ← e.continuousLinearMapAt_apply_of_mem ℝ hz', map_smul,
    e.continuousLinearMapAt_apply_of_mem ℝ hz',
    ← moebiusCoordinate_apply i b z, moebiusCoordinate_unit i hz, smul_eq_mul, mul_one]

private theorem mfderiv_circleExp_one (t : ℝ) :
    mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp t (1 : ℝ) = moebiusCircleRotationField (Circle.exp t) := by
  let z := Circle.exp t
  have hc : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun w : Circle ↦ (w : ℂ)) z :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero
  have he : MDifferentiableAt 𝓘(ℝ) (𝓡 1) Circle.exp t :=
    (contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero
  have hinj : Injective (mvfderiv (𝓡 1) (fun w : Circle ↦ (w : ℂ)) z) :=
    injective_mvfderiv_subtypeVal_sphere z
  have hr : mvfderiv (𝓡 1) (fun w : Circle ↦ (w : ℂ)) z (moebiusCircleRotationField z) =
      Complex.I * (z : ℂ) :=
    ((mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply (fun w : Circle ↦ (w : ℂ)) z
      (moebiusCircleRotationField z)).trans (NormedSpace.fromTangentSpace_apply _ _)).trans
      (mfderiv_coe_circleRotationField z)
  apply hinj
  calc
    _ = mvfderiv 𝓘(ℝ) (fun u : ℝ ↦ ((Circle.exp u : Circle) : ℂ)) t 1 :=
      (mvfderiv_comp_apply_of_eq (g := fun w : Circle ↦ (w : ℂ)) t hc he rfl (1 : ℝ)).symm
    _ = deriv (fun u : ℝ ↦ ((Circle.exp u : Circle) : ℂ)) t := by
      exact (mvfderiv_eq_fderiv_apply _ t 1).trans fderiv_apply_one_eq_deriv
    _ = Complex.I * (z : ℂ) := by
      simpa only [mul_comm] using (hasDerivAt_coe_circleExp t).deriv
    _ = _ := hr.symm

/-- In the base-angle coordinate the metric covariant derivative along the rotation field is
the ordinary derivative of the angular coefficient. -/
theorem moebiusAngularLift_covariantDerivative_rotationField
    {cov : CovariantDerivative (𝓡 1) ℝ Vₘ} (hcov : cov.IsMetricCompatible) (s : S) :
    moebiusAngularLift (fun z ↦ cov s z (moebiusCircleRotationField z)) =
      deriv (moebiusAngularLift s) := by
  funext t
  let z := Circle.exp t
  let i := moebiusCore.indexAt z
  let g := moebiusCoordinate i (fun x ↦ s x)
  have hi : z ∈ moebiusCore.baseSet i := moebiusCore.mem_baseSet_at z
  have hz : z ∈ moebiusBaseSet i := (moebiusCore_baseSet i) ▸ hi
  have hnear : ∀ᶠ u in 𝓝 t, Circle.exp u ∈ moebiusBaseSet i := by
    filter_upwards [Circle.exp.continuous.continuousAt.eventually_mem
      ((moebiusCore.isOpen_baseSet i).mem_nhds hi)] with u hu
    exact (moebiusCore_baseSet i) ▸ hu
  have hg := (contMDiffAt_section_iff_contMDiffAt_moebiusCoordinate i hz _).1 (s.contMDiff z)
  have hexp : MDifferentiableAt 𝓘(ℝ) (𝓡 1) Circle.exp t :=
    (contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero
  have hgc := hg.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hchain : deriv (g ∘ Circle.exp) t = mvfderiv (𝓡 1) g z (moebiusCircleRotationField z) := by
    calc
      _ = mvfderiv 𝓘(ℝ) (g ∘ Circle.exp) t 1 := by
        exact ((mvfderiv_eq_fderiv_apply _ t 1).trans fderiv_apply_one_eq_deriv).symm
      _ = mvfderiv (𝓡 1) g z (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp t 1) :=
        mvfderiv_comp_apply_of_eq t hgc hexp rfl 1
      _ = _ := congrArg (mvfderiv (𝓡 1) g z) (mfderiv_circleExp_one t)
  have hθ := (contMDiffAt_moebiusAngle i hz ∞).comp t contMDiff_circleExp.contMDiffAt
  have hdθ := hθ.contDiffAt.differentiableAt (by simp)
  have hsign : HasDerivAt (fun u ↦ moebiusLiftSign u (moebiusAngle i (Circle.exp u))) 0 t := by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1
      (show Circle.exp t = Circle.exp (moebiusAngle i z) by simp [z])
    have harg : (t - moebiusAngle i z) / 2 = k * π := by rw [hk]; ring
    have hsin : sin ((t - moebiusAngle i (Circle.exp t)) / 2) = 0 := by
      rw [harg, sin_int_mul_pi]
    have h := (((hasDerivAt_id t).sub hdθ.hasDerivAt).div_const 2).cos
    simpa only [moebiusLiftSign_apply, Pi.sub_apply, id_eq, Function.comp_apply, hsin,
      neg_zero, zero_mul] using h
  have hc := (hgc.comp t hexp).differentiableAt.hasDerivAt
  have hderiv := (hsign.mul hc).congr_of_eventuallyEq
    (hnear.mono fun u hu ↦ moebiusAngularLift_eq_coordinate s i hu)
  rw [hderiv.deriv, zero_mul, zero_add, hchain, moebiusAngularLift_eq_coordinate _ i hz]
  exact congrArg (moebiusLiftSign t (moebiusAngle i z) * ·)
    (moebiusCoordinate_covariantDerivative hcov s i hz moebiusCircleRotationField)

private def circleRotationBasis (z : Circle) : OrthonormalBasis Unit ℝ (TangentSpace (𝓡 1) z) :=
  FiniteDimensional.orthonormalBasisSingleton Unit ℝ
    ((finrank_tangentSpace z).trans finrank_euclideanSpace_fin) (moebiusCircleRotationField z)
    (norm_circleRotationField z)

private theorem circleRotationBasis_apply (z : Circle) (u : Unit) :
    circleRotationBasis z u = moebiusCircleRotationField z :=
  FiniteDimensional.orthonormalBasisSingleton_apply _ _ u

private theorem leviCivitaConnection_rotationField_apply_self (z : Circle) :
    leviCivitaConnection (𝓡 1) Circle moebiusCircleRotationField z
      (moebiusCircleRotationField z) = 0 := by
  let cv := leviCivitaConnection (𝓡 1) Circle
  have hmetric :=
    (isLeviCivitaConnection_leviCivitaConnection (M := Circle) (𝓡 1)).isMetricCompatible
  have hinner : (fun y : Circle ↦ ⟪moebiusCircleRotationField y, moebiusCircleRotationField y⟫_ℝ)
      =ᶠ[𝓝 z] 1 := Eventually.of_forall fun y ↦ by
    simp only [Pi.one_apply, real_inner_self_eq_norm_sq]
    exact (congrArg (· ^ 2) (norm_circleRotationField y)).trans (one_pow 2)
  have h := hmetric.inner_apply_self_eq_zero_of_eventuallyEq_const
    moebiusCircleRotationField.mdifferentiableAt hinner (moebiusCircleRotationField z)
  rw [real_inner_comm] at h
  have h' : ⟪moebiusCircleRotationField z,
      cv moebiusCircleRotationField z (moebiusCircleRotationField z)⟫_ℝ = 0 := h
  have hb := ((circleRotationBasis z).sum_repr' (cv moebiusCircleRotationField z
    (moebiusCircleRotationField z))).symm
  simpa only [Fintype.sum_unique, OrthonormalBasis.repr_apply_apply, circleRotationBasis_apply,
    h', zero_smul] using hb

/-- The native smooth connection Laplacian becomes the negative second derivative in the
base-angle coordinate on the double cover of circumference `4π`. -/
theorem moebiusAngularLift_roughLaplacian {cov : CovariantDerivative (𝓡 1) ℝ Vₘ}
    [ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsMetricCompatible) (s : S) :
    moebiusAngularLift (cov.roughLaplacian (leviCivitaConnection (𝓡 1) Circle) s) =
      -deriv (deriv (moebiusAngularLift s)) := by
  let ds := cov.alongVectorField moebiusCircleRotationField s
  let dds := cov.alongVectorField moebiusCircleRotationField ds
  have hds : (ds : ∀ z, Vₘ z) = fun z ↦ cov s z (moebiusCircleRotationField z) :=
    funext (alongVectorField_apply cov moebiusCircleRotationField s)
  have hdds : (dds : ∀ z, Vₘ z) = fun z ↦ cov ds z (moebiusCircleRotationField z) :=
    funext (alongVectorField_apply cov moebiusCircleRotationField ds)
  have h : cov.roughLaplacian (leviCivitaConnection (𝓡 1) Circle) s = -(dds : ∀ z, Vₘ z) := by
    funext z
    rw [cov.roughLaplacian_eq_sum _ _ _ (circleRotationBasis z), Fintype.sum_unique,
      circleRotationBasis_apply,
      cov.secondCovariantDerivative_apply _ s.contMDiff _ moebiusCircleRotationField.contMDiff,
      leviCivitaConnection_rotationField_apply_self, map_zero, sub_zero]
    rw [Pi.neg_apply, hdds, hds]
  have h₁ : moebiusAngularLift ds = deriv (moebiusAngularLift s) := by
    rw [hds]
    exact moebiusAngularLift_covariantDerivative_rotationField hcov s
  have h₂ : moebiusAngularLift dds = deriv (moebiusAngularLift ds) := by
    rw [hdds]
    exact moebiusAngularLift_covariantDerivative_rotationField hcov ds
  rw [h, ← h₁, ← h₂]
  have hneg := congrArg (fun f : smoothTwoPiAntiperiodicFunctions ↦ (f : ℝ → ℝ))
    (map_neg moebiusSmoothSectionEquiv dds)
  funext t
  simpa only [ContMDiffSection.coe_neg, moebiusSmoothSectionEquiv_apply, Pi.neg_apply,
    Submodule.coe_neg] using congrFun hneg t

end TauCeti
