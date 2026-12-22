/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Moebius.Sections
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Circle.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Circle
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Topology.VectorBundle.UnitSection

/-!
# The flat metric connection on the Möbius line

The two standard trivializations of the Möbius line over the unit circle are isometric for its
fibre metric, which is therefore smooth. In the unit section of either trivialization, a metric
connection differentiates the real coefficient, so the connection is flat. Along the unit rotation
field of the circle, the covariant derivative of a smooth section is the derivative of its
angular coefficient, and the connection Laplacian, taken with the Levi-Civita connection of the
round circle, is minus the second derivative of the angular coefficient.

## Main definitions and results

* `TauCeti.instIsContMDiffRiemannianBundleMoebiusCore`: the fibre metric is smooth.
* `TauCeti.covariantDerivative_moebiusUnitSection_eq_zero`: a metric connection kills the unit
  section of a standard trivialization.
* `TauCeti.moebiusAngularLift_covariantDerivative_rotationField`: `∇_∂ₓ s` has angular coefficient
  `f'`, where `f` is the angular coefficient of `s`.
* `TauCeti.moebiusAngularLift_roughLaplacian`: `∇*∇ s` has angular coefficient `-f''`.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Manifold Metric Module Real Set
open scoped Bundle ContDiff InnerProductSpace Manifold Real RealInnerProductSpace
  TauCeti.RoundCircle Topology

namespace TauCeti

attribute [local instance] finrank_real_complex_fact'

local notation "Vₘ" => moebiusCore.Fiber
local notation "S" => Cₛ^∞⟮𝓡 1; ℝ, Vₘ⟯

local notation "rotField" =>
  (circleRotationField : Cₛ^∞⟮𝓡 1; EuclideanSpace ℝ (Fin 1), fun z : Circle ↦ TangentSpace (𝓡 1) z⟯)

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
    refine ⟨fun z ↦ innerSL ℝ (E := Vₘ z), ?_, fun _ _ _ ↦ rfl⟩
    refine contMDiff_hom_bundle_of_inCoordinates_eq_const (c := fun _ ↦ innerSL ℝ (E := ℝ)) ?_
    intro z y hy _
    let e := trivializationAt ℝ Vₘ z
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    rw [inCoordinates_apply_eq₂ hy hy (by simp)]
    have he : e = moebiusCore.localTriv (moebiusCore.indexAt z) := moebiusCore.trivializationAt z
    have h := moebiusLocalTriv_inner (moebiusCore.indexAt z) (he ▸ hy) (e.symm y v) (e.symm y w)
    rw [← he, e.apply_mk_symm hy v, e.apply_mk_symm hy w] at h
    simpa only [innerSL_apply_apply ℝ, Trivial.fiberBundle_trivializationAt',
      Trivial.linearMapAt_trivialization, LinearMap.id_apply] using h.symm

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
  let e := moebiusCore.localTriv i
  have hz' : z ∈ e.baseSet := (moebiusCore_localTriv_baseSet i).symm ▸ hz
  exact (Manifold.contMDiffOn_symm_baseSet (I := 𝓡 1) (e := e) (n := ∞) (1 : ℝ)).contMDiffAt
    (e.open_baseSet.mem_nhds hz')

private theorem norm_moebiusUnitSection (i : Bool) {z : Circle} (hz : z ∈ moebiusBaseSet i) :
    ‖moebiusUnitSection i z‖ = 1 := by
  have hz' := (moebiusCore_localTriv_baseSet i).symm ▸ hz
  have h := moebiusLocalTriv_inner i hz' (moebiusUnitSection i z) (moebiusUnitSection i z)
  rw [← moebiusCoordinate_apply i (moebiusUnitSection i), moebiusCoordinate_unit i hz,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_one] at h
  nlinarith [norm_nonneg (moebiusUnitSection i z)]

/-- In a standard unit section, the connection of the real Möbius line is flat. -/
theorem covariantDerivative_moebiusUnitSection_eq_zero {cov : CovariantDerivative (𝓡 1) ℝ Vₘ}
    (hcov : cov.IsMetricCompatible) (i : Bool) {z : Circle} (hz : z ∈ moebiusBaseSet i) :
    cov (moebiusUnitSection i) z = 0 := by
  let e := moebiusCore.localTriv i
  have hz' : z ∈ e.baseSet := (moebiusCore_localTriv_baseSet i).symm ▸ hz
  have hunit : ∀ᶠ y in 𝓝 z, ‖moebiusUnitSection i y‖ = 1 := by
    filter_upwards [e.open_baseSet.mem_nhds hz'] with y hy
    exact norm_moebiusUnitSection i ((moebiusCore_localTriv_baseSet i) ▸ hy)
  ext v
  have hb : MDifferentiableAt (𝓡 1) ((𝓡 1).prod 𝓘(ℝ))
      (fun x ↦ TotalSpace.mk' ℝ x (moebiusUnitSection i x)) z :=
    Manifold.mdifferentiableAt_symm_of_mem_baseSet (I := 𝓡 1) (e := e) (1 : ℝ) hz'
  have h := hcov.inner_apply_self_eq_zero_of_eventually_norm_eq_one hb hunit v
  have he := VectorBundle.inner_smul_eq_of_finrank_eq_one ℝ (Module.finrank_self ℝ)
    (norm_moebiusUnitSection i hz) (cov (moebiusUnitSection i) z v)
  rw [h, zero_smul] at he
  simpa only [zero_apply] using he.symm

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
  have hb : MDifferentiableAt (𝓡 1) ((𝓡 1).prod 𝓘(ℝ))
      (fun x ↦ TotalSpace.mk' ℝ x (b x)) z :=
    Manifold.mdifferentiableAt_symm_of_mem_baseSet (I := 𝓡 1) (e := e) (1 : ℝ) hz'
  have hvalue : cov s z (X z) = mvfderiv (𝓡 1) g z (X z) • b z := by
    rw [hcovz, cov.isCovariantDerivativeOnUniv.leibniz_apply hb
      (hg.mdifferentiableAt (by simp)),
      covariantDerivative_moebiusUnitSection_eq_zero hcov i hz, zero_apply,
      smul_zero, zero_add]
  rw [moebiusCoordinate_apply]
  rw [hvalue, ← e.continuousLinearMapAt_apply_of_mem ℝ hz', map_smul,
    e.continuousLinearMapAt_apply_of_mem ℝ hz',
    ← moebiusCoordinate_apply i b z, moebiusCoordinate_unit i hz, smul_eq_mul, mul_one]

private theorem mfderiv_circleExp_one (t : ℝ) :
    mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp t (1 : ℝ) = rotField (Circle.exp t) := by
  apply injective_mvfderiv_subtypeVal_sphere (Circle.exp t)
  have hc : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) ((↑) : Circle → ℂ) (Circle.exp t) :=
    contMDiff_coe_sphere.mdifferentiableAt one_ne_zero
  have he : MDifferentiableAt 𝓘(ℝ) (𝓡 1) Circle.exp t :=
    contMDiff_circleExp.mdifferentiableAt one_ne_zero
  have hchain := Manifold.deriv_comp_curve hc he
  have hderiv : deriv (((↑) : Circle → ℂ) ∘ Circle.exp) t = Complex.I * (Circle.exp t : ℂ) := by
    change deriv (fun u : ℝ ↦ ((Circle.exp u : Circle) : ℂ)) t = _
    exact (hasDerivAt_coe_circleExp t).deriv
  have hv := congrArg (mvfderiv (𝓡 1) ((↑) : Circle → ℂ) (Circle.exp t))
    (Manifold.curveVelocity_apply (I := 𝓡 1) (γ := Circle.exp) (t := t)).symm
  exact hv.trans (hchain.symm.trans
    (hderiv.trans (mvfderiv_coe_circleRotationField (Circle.exp t)).symm))

/-- In the base-angle coordinate the metric covariant derivative along the rotation field is
the ordinary derivative of the angular coefficient. -/
theorem moebiusAngularLift_covariantDerivative_rotationField
    {cov : CovariantDerivative (𝓡 1) ℝ Vₘ} (hcov : cov.IsMetricCompatible) (s : S) :
    moebiusAngularLift (fun z ↦ cov s z (rotField z)) =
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
  have hchain : deriv (g ∘ Circle.exp) t = mvfderiv (𝓡 1) g z (rotField z) := by
    rw [Manifold.deriv_comp_curve hgc hexp, Manifold.curveVelocity_apply, mfderiv_circleExp_one]
  have hθ := (contMDiffAt_moebiusAngle i hz ∞).comp t contMDiff_circleExp.contMDiffAt
  have hdθ := hθ.contDiffAt.differentiableAt (by simp)
  have hsign : HasDerivAt (fun u ↦ moebiusLiftSign u (moebiusAngle i (Circle.exp u))) 0 t := by
    have hsin : sin ((t - moebiusAngle i (Circle.exp t)) / 2) = 0 := by
      apply Real.sin_eq_zero_iff_cos_eq.mpr
      simpa only [moebiusLiftSign_apply] using moebiusLiftSign_eq_one_or_eq_neg_one t
        (moebiusAngle i z) (by simp [z])
    have h := (((hasDerivAt_id t).sub hdθ.hasDerivAt).div_const 2).cos
    simpa only [moebiusLiftSign_apply, Pi.sub_apply, id_eq, Function.comp_apply, hsin,
      neg_zero, zero_mul] using h
  have hc := (hgc.comp t hexp).differentiableAt.hasDerivAt
  have hderiv := (hsign.mul hc).congr_of_eventuallyEq
    (hnear.mono fun u hu ↦ moebiusAngularLift_eq_coordinate s i hu)
  rw [hderiv.deriv, zero_mul, zero_add, hchain, moebiusAngularLift_eq_coordinate _ i hz]
  exact congrArg (moebiusLiftSign t (moebiusAngle i z) * ·)
    (moebiusCoordinate_covariantDerivative hcov s i hz rotField)

/-- The native smooth connection Laplacian becomes the negative second derivative in the
base-angle coordinate on the double cover of circumference `4π`. -/
theorem moebiusAngularLift_roughLaplacian {cov : CovariantDerivative (𝓡 1) ℝ Vₘ}
    [ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsMetricCompatible) (s : S) :
    moebiusAngularLift (cov.roughLaplacian (leviCivitaConnection (𝓡 1) Circle) s) =
      -deriv (deriv (moebiusAngularLift s)) := by
  let ds := cov.alongVectorField rotField s
  let dds := cov.alongVectorField rotField ds
  have hds : (ds : ∀ z, Vₘ z) = fun z ↦ cov s z (rotField z) :=
    funext (alongVectorField_apply cov rotField s)
  have hdds : (dds : ∀ z, Vₘ z) = fun z ↦ cov ds z (rotField z) :=
    funext (alongVectorField_apply cov rotField ds)
  have h : cov.roughLaplacian (leviCivitaConnection (𝓡 1) Circle) s = -(dds : ∀ z, Vₘ z) := by
    funext z
    let B : ∀ y : Circle, TangentSpace (𝓡 1) y := fun y ↦ rotField y
    have hdiv : Manifold.divergence (𝓡 1) B z = 0 := divergence_circleRotationField z
    have hrank := cov.roughLaplacian_eq_neg_divergence_smul_sub_of_apply_eq_inner_smul
      s.contMDiff (B := B) (τ := ds) (x := z) (rotField).mdifferentiableAt
      ds.mdifferentiableAt (fun y v ↦ by
        have hv : v = ⟪B y, v⟫ • B y := eq_inner_circleRotationField_smul y v
        exact (congrArg (cov s y) hv).trans ((map_smul (cov s y) _ _).trans
          (congrArg (⟪B y, v⟫ • ·) (congrFun hds y).symm)))
    rw [hrank, hdiv, neg_zero, zero_smul, zero_sub, Pi.neg_apply, hdds]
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
