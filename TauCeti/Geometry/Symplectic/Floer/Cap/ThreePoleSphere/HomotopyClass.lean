/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.ThreePoleSphere
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Capped.CapClass
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Sphere.RiemannSphere
public import TauCeti.Geometry.Manifold.Instances.OnePoint.FundamentalClass
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
import TauCeti.Topology.Path.Map
import TauCeti.Geometry.Manifold.SmoothSingular.Sphere

/-!
# The class of a map of the three-pole sphere is the class of the sphere

A member of the comparison family between the pair-of-pants product and the quantum product is a
map `u` of the three-pole sphere: a continuous map of the plane `ℂ ≅ ℝ × ℝ` tending to a point `y`
at `∞`, that is, a map `f` of the Riemann sphere `OnePoint ℂ` with `f (s + it) = u (s, t)` and
`f ∞ = y`. Its counts are indexed by the class `TauCeti.Floer.threePoleSphereClass ω c hu hy` in
the period group `Γ = TauCeti.Floer.SphericalPeriodGroup ω c`, built from the cap classes of
capped Hamiltonian Floer theory: the trivial cap classes of the two constant input loops, glued
along the seamed pair of pants of `u`, minus the trivial cap class of the constant output loop.
Gromov–Witten theory counts the same sphere in the class `f_*[S²]` of the sphere itself. This file
proves that the two agree (`TauCeti.Floer.threePoleSphereClass_eq_ofHomotopyGroup_map`): the
class of `u` is the class in `Γ` of `f_*[S²] ∈ π₂(X, y)`, where `[S²]` is the class of the
standard sphere `TauCeti.riemannSphereSquare` of the Riemann sphere, whose Hurewicz class
generates `H₂(OnePoint ℂ; ℤ)` (`TauCeti.zmultiples_hurewiczIntHom_riemannSphereSquare`). Its
Hurewicz class is the pushforward `f_*[S²]` of the fundamental class of the complex orientation
(`TauCeti.uliftIntIso_mapFundamentalClass_eq`), the class of `f` as a stable map, so the area and
the first Chern number of the class of `u` are the values of `ω` and `c` on it
(`TauCeti.Floer.area_threePoleSphereClass_eq_mapFundamentalClass`,
`TauCeti.Floer.chern_threePoleSphereClass_eq_mapFundamentalClass`).

The proof has two steps.

* **Naturality.** Unwinding the gluing of raw caps, the class of `u` is the class in `Γ` of one
  double loop at the constant loop at `y`, built from `u` by concatenating, reversing and
  conjugating loops along the seams of the pair of pants. If `u` is the image under a map `v` of a
  map `u'` of the three-pole sphere in another space, this double loop is pointwise the image of
  the double loop of `u'`, by the pointwise lemmas
  `TauCeti.Floer.pairOfPantsInputHomotopy_apply_of_apply`,
  `TauCeti.Floer.pairOfPantsOutputHomotopy_apply_of_apply`, `Path.conjLoopReflPath_apply_of_apply`
  and their companions. So it suffices to treat the plane `s + it` in the Riemann sphere, of which
  every `u` is the image under its extension `f`.
* **The Riemann sphere.** The Riemann sphere is simply connected, so its Hurewicz map is injective
  (`HomotopyGroup.bijective_hurewiczIntHom_of_simplyConnectedSpace`), and the Hurewicz class of the
  standard sphere generates its second homology. The Fubini–Study form has integral `1` over the
  standard sphere (`OnePoint.sphereIntegral_fubiniStudyForm_riemannSphereSquare`), and the area of
  the class of the plane is its Fubini–Study area
  (`TauCeti.SmoothTwoForm.area_threePoleSphereClass_eq_integral_eval₂`), which is `1` as well
  (`OnePoint.integral_eval₂_fubiniStudyForm_coe_comp_equivRealProdCLM_symm`). Hence the double loop
  of the plane represents the class of the standard sphere in `π₂(OnePoint ℂ, ∞)`.

## Main results

* `TauCeti.Floer.threePoleSphereClass_eq_ofHomotopyGroup_map`: the class of a map of the
  three-pole sphere is the class of the sphere.
* `TauCeti.Floer.area_threePoleSphereClass_eq_mapFundamentalClass`,
  `TauCeti.Floer.chern_threePoleSphereClass_eq_mapFundamentalClass`: its area and first Chern
  number are those of the homology class of the sphere.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200,
  Section 5, on the comparison of the pair-of-pants product with the quantum product.
* A. Hatcher, *Algebraic Topology*, Section 4.1 (the loop-space description of `π₂`) and
  Section 4.2 (the Hurewicz theorem).
-/

public section

noncomputable section

open Filter Set Topology CategoryTheory AlgebraicTopology
  TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped unitInterval Topology.Homotopy

namespace TauCeti.Floer

section DoubleLoop

variable {X : Type*} [TopologicalSpace X] {u : ℝ × ℝ → X}

/-- The trivial cap of the constant loop at the pole `q`, lifted along the input end `q` of `u`,
as one path of loops from the input loop at height `0` to the constant loop. -/
private def inputCapPath (hu : ContinuousOn u thricePuncturedSphereReal) {q : Puncture}
    (hq : q ≠ .inf) {y' : X}
    (hγ : ∀ t : I, Tendsto (u ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (Path.refl y' t))) :
    Path (pairOfPantsInputLoop hu hq) (Path.refl (u (1 / 2, 0))) :=
  (Path.conjLoopReflPath _).trans ((pairOfPantsInputHomotopy hu hq hγ).conjLoopPath.symm.trans
    (((Path.refl (Path.refl y')).map
      (pairOfPantsInputHomotopy hu hq hγ).basepointPath.conjLoop.continuous).trans
      (pairOfPantsInputHomotopy hu hq hγ).basepointPath.conjLoopContraction))

private theorem transportAlong_pairOfPantsInputHomotopy_id
    (hu : ContinuousOn u thricePuncturedSphereReal) {q : Puncture} (hq : q ≠ .inf) {y' : X}
    (hγ : ∀ t : I, Tendsto (u ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (Path.refl y' t))) :
    RawCap.transportAlong (pairOfPantsInputHomotopy hu hq hγ) (𝟙 _) =
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (inputCapPath hu hq hγ)) := by
  rw [show (𝟙 _ : RawCap (Path.refl y')) = FundamentalGroupoid.fromPath
      (Path.Homotopic.Quotient.mk (Path.refl (Path.refl y'))) from
    FundamentalGroupoid.id_eq_path_refl _, RawCap.transportAlong_fromPath_mk,
    FundamentalGroupoid.comp_eq, ← Path.Homotopic.Quotient.mk_trans]
  -- The concatenated path is `inputCapPath` by definition.
  rfl

/-- The comparison of the concatenation of two loops with their collared concatenation, as a path
of loops. -/
private def collaredTransPath {z : X} (ℓ₀ ℓ₁ : Path z z) :
    Path (ℓ₀.trans ℓ₁) (ℓ₀.collaredTrans ℓ₁) :=
  (Path.reparamHomotopy Path.collaredTransReparam Path.continuous_collaredTransReparam
    Path.collaredTransReparam_zero Path.collaredTransReparam_one).evalAt (ℓ₀.trans ℓ₁)

/-- The trivial caps of the two constant input loops, lifted along the input ends of `u` and
glued side by side along the collared concatenation, as one path of loops. -/
private def gluedCapPath (hu : ContinuousOn u thricePuncturedSphereReal) {y₀ y₁ : X}
    (hγ₀ : ∀ t : I, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (Path.refl y₀ t)))
    (hγ₁ : ∀ t : I, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (Path.refl y₁ t))) :
    Path ((pairOfPantsInputLoop hu (q := .zero) (by decide)).collaredTrans
      (pairOfPantsInputLoop hu (q := .one) (by decide))) (Path.refl (u (1 / 2, 0))) :=
  (((collaredTransPath _ _).symm.trans (((inputCapPath hu (by decide) hγ₀).prod
    (inputCapPath hu (by decide) hγ₁)).map (HSpace.hmul (X := Path (u (1 / 2, 0))
      (u (1 / 2, 0)))).continuous)).cast rfl HSpace.hmul_e_e.symm)

private theorem pantsGlue_inv_collaredTransHom_inputCap
    (hu : ContinuousOn u thricePuncturedSphereReal) {y₀ y₁ : X}
    (hγ₀ : ∀ t : I, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (Path.refl y₀ t)))
    (hγ₁ : ∀ t : I, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (Path.refl y₁ t))) :
    RawCap.pantsGlue (Groupoid.inv (Path.collaredTransHom _ _))
        (RawCap.transportAlong (pairOfPantsInputHomotopy hu (q := .zero) (by decide) hγ₀) (𝟙 _))
        (RawCap.transportAlong (pairOfPantsInputHomotopy hu (q := .one) (by decide) hγ₁) (𝟙 _)) =
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (gluedCapPath hu hγ₀ hγ₁)) := by
  have hK : Path.collaredTransHom (pairOfPantsInputLoop hu (q := .zero) (by decide))
      (pairOfPantsInputLoop hu (q := .one) (by decide)) =
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (collaredTransPath _ _)) :=
    Path.collaredTransHom_def _ _
  rw [transportAlong_pairOfPantsInputHomotopy_id, transportAlong_pairOfPantsInputHomotopy_id, hK,
    Groupoid.inv_eq_inv, FundamentalGroupoid.inv_fromPath_mk]
  exact RawCap.pantsGlue_fromPath_mk _ _ _

/-- **The double loop of a map of the three-pole sphere**: the trivial caps of the constant input
loops, lifted along the input ends, glued side by side and lifted along the core and output end,
as one loop of loops at the constant loop at the image `y` of `∞`. -/
private def threePoleDoubleLoop {y : X} (hu : Continuous u)
    (hy : Tendsto u (cocompact (ℝ × ℝ)) (𝓝 y)) : Path (Path.refl y) (Path.refl y) :=
  (Path.conjLoopReflPath (Path.refl y)).trans
    ((pairOfPantsOutputHomotopy hu.continuousOn
      (tendsto_comp_endChart_inf_of_tendsto_cocompact hy)).conjLoopPath.symm.trans
    (((gluedCapPath hu.continuousOn (tendsto_comp_endChart_of_continuousAt hu.continuousAt)
      (tendsto_comp_endChart_of_continuousAt hu.continuousAt)).map
        (pairOfPantsOutputHomotopy hu.continuousOn (tendsto_comp_endChart_inf_of_tendsto_cocompact
          hy)).basepointPath.conjLoop.continuous).trans
      (pairOfPantsOutputHomotopy hu.continuousOn
        (tendsto_comp_endChart_inf_of_tendsto_cocompact hy)).basepointPath.conjLoopContraction))

end DoubleLoop

section Naturality

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {u : ℝ × ℝ → X}
  {u' : ℝ × ℝ → Z} (v : C(Z, X))

private theorem collaredTransPath_apply_of_apply {z : X} {z' : Z} {ℓ₀ ℓ₁ : Path z z}
    {ℓ₀' ℓ₁' : Path z' z'} (h₀ : ∀ t, ℓ₀ t = v (ℓ₀' t)) (h₁ : ∀ t, ℓ₁ t = v (ℓ₁' t)) (r t : I) :
    collaredTransPath ℓ₀ ℓ₁ r t = v (collaredTransPath ℓ₀' ℓ₁' r t) := by
  -- `evalAt_apply` states its value through `ContinuousMap.id`, so it is used through `show`.
  rw [show collaredTransPath ℓ₀ ℓ₁ r = _ from ContinuousMap.Homotopy.evalAt_apply _ _ _,
    show collaredTransPath ℓ₀' ℓ₁' r = _ from ContinuousMap.Homotopy.evalAt_apply _ _ _,
    Path.reparamHomotopy_apply, Path.reparamHomotopy_apply]
  exact Path.trans_apply_of_apply v h₀ h₁ _

private theorem inputCapPath_apply_of_apply (h : ∀ z, u z = v (u' z))
    (hu : ContinuousOn u thricePuncturedSphereReal)
    (hu' : ContinuousOn u' thricePuncturedSphereReal) {q : Puncture} (hq : q ≠ .inf)
    {y₀ : X} {y₀' : Z}
    (hγ : ∀ t : I, Tendsto (u ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (Path.refl y₀ t)))
    (hγ' : ∀ t : I, Tendsto (u' ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (Path.refl y₀' t)))
    (hy₀ : y₀ = v y₀') (r : I) :
    inputCapPath hu hq hγ r = v.loopMap (h _).symm (inputCapPath hu' hq hγ' r) := by
  have hH := pairOfPantsInputHomotopy_apply_of_apply v h hu hu' hq hγ hγ' fun _ ↦ hy₀
  have hσ := (pairOfPantsInputHomotopy hu hq hγ).basepointPath_apply_of_apply v hH
  have hΦ {ℓ : Path (u (1 / 2, 0)) (u (1 / 2, 0))} {ℓ' : Path (u' (1 / 2, 0)) (u' (1 / 2, 0))}
      (hℓ : ∀ t, ℓ t = v (ℓ' t)) : ℓ = v.loopMap (h _).symm ℓ' :=
    v.eq_loopMap_of_apply _ hℓ
  exact Path.trans_apply_of_apply _
    (fun r ↦ hΦ (Path.conjLoopReflPath_apply_of_apply v
      (pairOfPantsInputLoop_apply_of_apply v h hu hu' hq) r))
    (Path.trans_apply_of_apply _
      (Path.symm_apply_of_apply _ fun r ↦ hΦ
        ((pairOfPantsInputHomotopy hu hq hγ).conjLoopPath_apply_of_apply v hH r))
      (Path.trans_apply_of_apply _
        (fun _ ↦ hΦ (Path.conjLoop_apply_of_apply v hσ (fun _ ↦ hy₀)))
        (fun r ↦ hΦ (Path.conjLoopContraction_apply_of_apply v hσ r)))) r

private theorem gluedCapPath_apply_of_apply (h : ∀ z, u z = v (u' z))
    (hu : ContinuousOn u thricePuncturedSphereReal)
    (hu' : ContinuousOn u' thricePuncturedSphereReal) {y₀ y₁ : X} {y₀' y₁' : Z}
    (hγ₀ : ∀ t : I, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (Path.refl y₀ t)))
    (hγ₁ : ∀ t : I, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (Path.refl y₁ t)))
    (hγ₀' : ∀ t : I, Tendsto (u' ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (Path.refl y₀' t)))
    (hγ₁' : ∀ t : I, Tendsto (u' ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (Path.refl y₁' t)))
    (hy₀ : y₀ = v y₀') (hy₁ : y₁ = v y₁') (r : I) :
    gluedCapPath hu hγ₀ hγ₁ r = v.loopMap (h _).symm (gluedCapPath hu' hγ₀' hγ₁' r) := by
  have hΦ {ℓ : Path (u (1 / 2, 0)) (u (1 / 2, 0))} {ℓ' : Path (u' (1 / 2, 0)) (u' (1 / 2, 0))}
      (hℓ : ∀ t, ℓ t = v (ℓ' t)) : ℓ = v.loopMap (h _).symm ℓ' :=
    v.eq_loopMap_of_apply _ hℓ
  exact Path.trans_apply_of_apply _
    (Path.symm_apply_of_apply _ fun r ↦ hΦ (collaredTransPath_apply_of_apply v
      (pairOfPantsInputLoop_apply_of_apply v h hu hu' _)
      (pairOfPantsInputLoop_apply_of_apply v h hu hu' _) r))
    (fun r ↦ by
      simp only [Path.map_coe, Function.comp_apply, Path.prod_coe]
      exact (congrArg₂ Path.trans
        (inputCapPath_apply_of_apply v h hu hu' _ hγ₀ hγ₀' hy₀ r)
        (inputCapPath_apply_of_apply v h hu hu' _ hγ₁ hγ₁' hy₁ r)).trans
          (v.loopMap_trans _ _ _).symm) r

private theorem threePoleDoubleLoop_apply_of_apply {y : X} {y' : Z} (h : ∀ z, u z = v (u' z))
    (hu : Continuous u) (hy : Tendsto u (cocompact (ℝ × ℝ)) (𝓝 y)) (hu' : Continuous u')
    (hy' : Tendsto u' (cocompact (ℝ × ℝ)) (𝓝 y')) (hv : v y' = y) (r t : I) :
    threePoleDoubleLoop hu hy r t = v (threePoleDoubleLoop hu' hy' r t) := by
  have hH := pairOfPantsOutputHomotopy_apply_of_apply v h hu.continuousOn hu'.continuousOn
    (tendsto_comp_endChart_inf_of_tendsto_cocompact hy)
    (tendsto_comp_endChart_inf_of_tendsto_cocompact hy') fun _ ↦ hv.symm
  have hσ := (pairOfPantsOutputHomotopy hu.continuousOn
    (tendsto_comp_endChart_inf_of_tendsto_cocompact hy)).basepointPath_apply_of_apply v hH
  have hG := gluedCapPath_apply_of_apply v h hu.continuousOn hu'.continuousOn
    (tendsto_comp_endChart_of_continuousAt hu.continuousAt)
    (tendsto_comp_endChart_of_continuousAt hu.continuousAt)
    (tendsto_comp_endChart_of_continuousAt hu'.continuousAt)
    (tendsto_comp_endChart_of_continuousAt hu'.continuousAt) (h _) (h _)
  have hG' (r t : I) : gluedCapPath hu.continuousOn
      (tendsto_comp_endChart_of_continuousAt hu.continuousAt)
      (tendsto_comp_endChart_of_continuousAt hu.continuousAt) r t =
        v (gluedCapPath hu'.continuousOn (tendsto_comp_endChart_of_continuousAt hu'.continuousAt)
          (tendsto_comp_endChart_of_continuousAt hu'.continuousAt) r t) := by
    rw [hG r, ContinuousMap.loopMap_apply]
  have hΦ {ℓ : Path y y} {ℓ' : Path y' y'} (hℓ : ∀ t, ℓ t = v (ℓ' t)) : ℓ = v.loopMap hv ℓ' :=
    v.eq_loopMap_of_apply hv hℓ
  have key (r : I) :
      threePoleDoubleLoop hu hy r = v.loopMap hv (threePoleDoubleLoop hu' hy' r) := by
    unfold threePoleDoubleLoop
    exact Path.trans_apply_of_apply _
      (fun r ↦ hΦ (Path.conjLoopReflPath_apply_of_apply v (fun _ ↦ hv.symm) r))
      (Path.trans_apply_of_apply _
        (Path.symm_apply_of_apply _ fun r ↦ hΦ
          ((pairOfPantsOutputHomotopy hu.continuousOn
            (tendsto_comp_endChart_inf_of_tendsto_cocompact hy)).conjLoopPath_apply_of_apply v hH
              r))
        (Path.trans_apply_of_apply _
          (fun r ↦ hΦ (Path.conjLoop_apply_of_apply v hσ (hG' r)))
          (fun r ↦ hΦ (Path.conjLoopContraction_apply_of_apply v hσ r)))) r
  rw [key r, ContinuousMap.loopMap_apply]

end Naturality

section Class

variable {X : Type} [TopologicalSpace X] {u : ℝ × ℝ → X} {y : X}
  (ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℝ)
  (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℤ)

private theorem threePoleSphereClass_eq_ofHomotopyGroup_fromDoubleLoop (hu : Continuous u)
    (hy : Tendsto u (cocompact (ℝ × ℝ)) (𝓝 y)) :
    threePoleSphereClass ω c hu hy = SphericalPeriodGroup.ofHomotopyGroup ω c y
      (Additive.ofMul ⟦GenLoop.fromDoubleLoop (threePoleDoubleLoop hu hy)⟧) := by
  rw [threePoleSphereClass_def, SphericalCapClass.pantsGlue_pairOfPantsHom,
    SphericalCapClass.transportAlong_mk, SphericalCapClass.transportAlong_mk,
    SphericalCapClass.pantsGlue_mk, SphericalCapClass.transportAlong_mk,
    pantsGlue_inv_collaredTransHom_inputCap, RawCap.transportAlong_fromPath_mk,
    SphericalCapClass.mk_vsub_mk, RawCap.vsub_def]
  -- Dividing by the trivial cap of the constant loop is reading a raw cap of it as an element of
  -- the fundamental group of the loop space.
  have hsdiv (D : RawCap (Path.refl y)) : D /ₛ 𝟙 _ = End.of D :=
    congrArg End.of (by simp)
  rw [FundamentalGroupoid.comp_eq, ← Path.Homotopic.Quotient.mk_trans, hsdiv]
  exact congrArg (fun a ↦ SphericalPeriodGroup.ofHomotopyGroup ω c y (Additive.ofMul a))
    (HomotopyGroup.fundamentalGroupLoopSpaceMulEquiv_fromPath_mk (threePoleDoubleLoop hu hy))

end Class

section RiemannSphere

open OnePoint
open scoped _root_.Manifold TauCeti.ComplexManifold

/-- The plane `s + it` in the Riemann sphere, the inclusion of the affine chart read on `ℝ × ℝ`. -/
private def planeCoe (z : ℝ × ℝ) : OnePoint ℂ :=
  ((Complex.equivRealProdCLM.symm z : ℂ) : OnePoint ℂ)

private theorem contMDiff_planeCoe :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) planeCoe :=
  contMDiff_coe_real.comp Complex.equivRealProdCLM.symm.contDiff.contMDiff

/-- Read in the chart `w ↦ w⁻¹` at `∞`, the plane `s + it` is the inverse of the inverted chart. -/
private theorem update_planeCoe_realChart_inv :
    Function.update (fun w ↦ planeCoe (TauCeti.Complex.realChart (·⁻¹) w)) 0 ∞ =
      fun w ↦ invChart.symm (Complex.equivRealProdCLM.symm w) := by
  funext w
  by_cases hw : w = 0
  · subst hw
    simp [invChart_symm_zero]
  · have hw' : Complex.equivRealProdCLM.symm w ≠ 0 := by simpa using hw
    rw [Function.update_of_ne hw, invChart_symm_of_ne_zero hw', planeCoe,
      TauCeti.Complex.realChart_apply, ContinuousLinearEquiv.symm_apply_apply]

private theorem contMDiffAt_update_planeCoe_realChart_inv :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) 1
      (Function.update (fun w ↦ planeCoe (TauCeti.Complex.realChart (·⁻¹) w)) 0 ∞) 0 := by
  rw [update_planeCoe_realChart_inv]
  exact (contMDiff_invChart_symm_real.comp
    Complex.equivRealProdCLM.symm.contDiff.contMDiff).contMDiffAt

private theorem exists_isSmoothBasedCap_pairOfPantsInputLoop_planeCoe {q : Puncture}
    (hq : q ≠ .inf) :
    ∃ v, IsSmoothBasedCap 𝓘(ℝ, ℂ)
      (pairOfPantsInputLoop contMDiff_planeCoe.continuous.continuousOn hq) v :=
  exists_isSmoothBasedCap_iff.2 ⟨SimplyConnectedSpace.paths_homotopic _ _,
    fun t ↦ planeCoe (endChart q (0, t)),
    contMDiff_planeCoe.comp ((contDiff_endChart q _).comp
      (contDiff_const.prodMk contDiff_id)).contMDiff,
    fun t ↦ by simp only [endChart_add_one], fun t ↦ (pairOfPantsInputLoop_apply _ _ t).symm⟩

/-- **The universal case.** The double loop of the plane `s + it` in the Riemann sphere represents
the class of the standard sphere in `π₂(OnePoint ℂ, ∞)`. Both have Fubini–Study area `1`, and
the Hurewicz map of the simply connected Riemann sphere is injective with image generated by the
standard sphere. -/
private theorem mk_fromDoubleLoop_threePoleDoubleLoop_planeCoe :
    (⟦GenLoop.fromDoubleLoop (threePoleDoubleLoop contMDiff_planeCoe.continuous
      (TauCeti.Complex.tendsto_cocompact_of_continuousAt_update_realChart_inv
        contMDiffAt_update_planeCoe_realChart_inv.continuousAt))⟧ :
          HomotopyGroup (Fin 2) (OnePoint ℂ) ∞) = ⟦riemannSphereSquare⟧ := by
  obtain ⟨P, hP⟩ := exists_addMonoidHom_hurewiczIntHom_eq_sphereIntegralHom
    isSmoothForm_fubiniStudyForm mextDeriv_fubiniStudyForm
  -- The class of the plane has Fubini–Study area `1`.
  have harea := SmoothTwoForm.area_threePoleSphereClass_eq_integral_eval₂ (ω := fubiniStudyForm)
    (a := P) (c := 0) contMDiff_planeCoe contMDiffAt_update_planeCoe_realChart_inv
    integrable_eval₂_fubiniStudyForm_coe_comp_equivRealProdCLM_symm (hP _) (hP _) (hP _)
    (exists_isSmoothBasedCap_pairOfPantsInputLoop_planeCoe _)
    (exists_isSmoothBasedCap_pairOfPantsInputLoop_planeCoe _)
  rw [threePoleSphereClass_eq_ofHomotopyGroup_fromDoubleLoop,
    SphericalPeriodGroup.area_ofHomotopyGroup] at harea
  have harea' := harea.trans integral_eval₂_fubiniStudyForm_coe_comp_equivRealProdCLM_symm
  -- So does the standard sphere.
  have hstd : P (HomotopyGroup.hurewiczIntHom (OnePoint ℂ) ∞ 1
      (Additive.ofMul ⟦riemannSphereSquare⟧)) = 1 :=
    ((hP _ _).trans (sphereIntegralHom_apply _ _ _)).trans
      sphereIntegral_fubiniStudyForm_riemannSphereSquare
  -- The Hurewicz class of the plane is a multiple of that of the standard sphere, so they agree.
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1
    (zmultiples_hurewiczIntHom_riemannSphereSquare ▸ AddSubgroup.mem_top
      (HomotopyGroup.hurewiczIntHom (OnePoint ℂ) ∞ 1 (Additive.ofMul ⟦GenLoop.fromDoubleLoop
        (threePoleDoubleLoop contMDiff_planeCoe.continuous
          (TauCeti.Complex.tendsto_cocompact_of_continuousAt_update_realChart_inv
            contMDiffAt_update_planeCoe_realChart_inv.continuousAt))⟧)))
  have hk1 : k = 1 := by
    have h := congrArg P hk
    rw [map_zsmul, hstd, harea'] at h
    exact_mod_cast (by simpa using h : (k : ℝ) = 1)
  rw [hk1, one_zsmul] at hk
  exact Additive.ofMul.injective
    ((HomotopyGroup.bijective_hurewiczIntHom_of_simplyConnectedSpace ∞).1 hk.symm)

end RiemannSphere

section Main

open OnePoint

variable {X : Type} [TopologicalSpace X] {u : ℝ × ℝ → X} {y : X}
  (ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℝ)
  (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℤ)

/-- **The class of a map of the three-pole sphere is the class of the sphere.** Let `u` be a
continuous map of the plane tending to `y` at `∞`, and `f` a map of the Riemann sphere
`OnePoint ℂ` extending it: `f (s + it) = u (s, t)` and `f ∞ = y`. Then the class of `u` relative
to the trivial cap classes at its three poles is the class in the period group
`Γ = SphericalPeriodGroup ω c` of the sphere `f`: of the image `f_*[S²] ∈ π₂(X, y)` of the
standard sphere `TauCeti.riemannSphereSquare`, whose Hurewicz class generates `H₂(OnePoint ℂ; ℤ)`.
In particular its area is `ω` and its first Chern number `c` of the homology class of `f`. -/
theorem threePoleSphereClass_eq_ofHomotopyGroup_map (f : C(OnePoint ℂ, X))
    (hu : Continuous u) (hy : Tendsto u (cocompact (ℝ × ℝ)) (𝓝 y))
    (hf : ∀ z : ℝ × ℝ, f (Complex.equivRealProdCLM.symm z) = u z) (hfy : f ∞ = y) :
    threePoleSphereClass ω c hu hy = SphericalPeriodGroup.ofHomotopyGroup ω c y
      (Additive.ofMul (HomotopyGroup.map f hfy ⟦riemannSphereSquare⟧)) := by
  rw [threePoleSphereClass_eq_ofHomotopyGroup_fromDoubleLoop, ←
    mk_fromDoubleLoop_threePoleDoubleLoop_planeCoe, HomotopyGroup.map_mk]
  -- The double loop of `u` is the image under `f` of the double loop of the plane.
  refine congrArg (fun a ↦ SphericalPeriodGroup.ofHomotopyGroup ω c y (Additive.ofMul a))
    (congrArg _ (GenLoop.ext _ _ fun z ↦ ?_))
  rw [GenLoop.fromDoubleLoop_apply, GenLoop.map_apply, GenLoop.fromDoubleLoop_apply]
  exact threePoleDoubleLoop_apply_of_apply f (fun z ↦ (hf z).symm) hu hy _ _ hfy _ _

/-- **The area of the class of a map of the three-pole sphere** is the value of `ω` on the homology
class `f_*[S²]` of its extension `f` to the Riemann sphere, the pushforward of the fundamental
class of the complex orientation: the class in which a sphere is counted by Gromov–Witten
theory. -/
theorem area_threePoleSphereClass_eq_mapFundamentalClass (f : C(OnePoint ℂ, X))
    (hu : Continuous u) (hy : Tendsto u (cocompact (ℝ × ℝ)) (𝓝 y))
    (hf : ∀ z : ℝ × ℝ, f (Complex.equivRealProdCLM.symm z) = u z) (hfy : f ∞ = y) :
    PeriodGroup.area _ _ (threePoleSphereClass ω c hu hy) =
      ω ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map uliftIntIso.hom).app
        (TopCat.of X)).hom ((complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass
          Complex.finrank_real_complex f)) := by
  subst hfy
  rw [threePoleSphereClass_eq_ofHomotopyGroup_map ω c f hu hy hf rfl,
    SphericalPeriodGroup.area_ofHomotopyGroup, uliftIntIso_mapFundamentalClass_eq]

/-- **The first Chern number of the class of a map of the three-pole sphere** is the value of `c` on
the homology class `f_*[S²]` of its extension `f` to the Riemann sphere, the pushforward of the
fundamental class of the complex orientation. -/
theorem chern_threePoleSphereClass_eq_mapFundamentalClass (f : C(OnePoint ℂ, X))
    (hu : Continuous u) (hy : Tendsto u (cocompact (ℝ × ℝ)) (𝓝 y))
    (hf : ∀ z : ℝ × ℝ, f (Complex.equivRealProdCLM.symm z) = u z) (hfy : f ∞ = y) :
    PeriodGroup.chern _ _ (threePoleSphereClass ω c hu hy) =
      c ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map uliftIntIso.hom).app
        (TopCat.of X)).hom ((complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass
          Complex.finrank_real_complex f)) := by
  subst hfy
  rw [threePoleSphereClass_eq_ofHomotopyGroup_map ω c f hu hy hf rfl,
    SphericalPeriodGroup.chern_ofHomotopyGroup, uliftIntIso_mapFundamentalClass_eq]

end Main

end TauCeti.Floer
