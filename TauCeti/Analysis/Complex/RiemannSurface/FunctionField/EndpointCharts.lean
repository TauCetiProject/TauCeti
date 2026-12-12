/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.RationalEndpoint
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Rescale
import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic

/-!
# Meromorphic functions on the two standard charts of the Riemann sphere

The Riemann sphere `OnePoint ℂ` is covered by the affine chart `ℂ` and the inverted chart
`ℙ¹ \ {0}` (`complZero`), which is biholomorphic to `ℂ` via `w ↦ w⁻¹` (`invChartDiffeomorph`).
This file equips the meromorphic function fields on both charts with the multiplicative rescaling
automorphisms `z ↦ q z` (`rescalePlane` and `rescaleComplZero`), the rational embeddings
(`restrictRatFuncPlane` and `restrictRatFuncComplZero`), the endpoint germ maps at `0` and `∞`
(`germAtZero` and `germAtInfty`), and restrictions to the punctured plane `ℂˣ`.

Two meromorphic functions on `ℂ` and `ℙ¹ \ {0}` that agree on `ℂˣ` glue to a unique rational
function (`existsUnique_ratFunc_of_restrict_eq`).
-/

public noncomputable section

open Filter Function OnePoint Set Topology
open scoped ContDiff Manifold

namespace TauCeti.RiemannSurface.MeromorphicFunction

/-! ### The inverted affine chart `ℙ¹ \ {0}` -/

/-- The complement of `0` in the Riemann sphere `OnePoint ℂ`, corresponding to `ℙ¹ \ {0}`. -/
def complZero : TopologicalSpace.Opens (OnePoint ℂ) :=
  ⟨{((0 : ℂ) : OnePoint ℂ)}ᶜ, isClosed_singleton.isOpen_compl⟩

/-- The point at infinity in `complZero`. -/
def inftyComplZero : complZero := ⟨∞, OnePoint.infty_ne_coe 0⟩

@[simp]
theorem coe_inftyComplZero : (inftyComplZero : OnePoint ℂ) = (∞ : OnePoint ℂ) := (rfl)

/-- Embed a nonzero complex number into `complZero`. -/
def unitsToComplZero (z : ℂˣ) : complZero :=
  ⟨((z : ℂ) : OnePoint ℂ), fun h ↦ z.ne_zero (OnePoint.coe_injective h)⟩

@[simp]
theorem coe_unitsToComplZero (z : ℂˣ) : (unitsToComplZero z : OnePoint ℂ) = (z : ℂ) := (rfl)

/-- The biholomorphism `complZero ≃ ℂ` given by the inverted chart `OnePoint.invChart`. -/
def invChartDiffeomorph : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) complZero ℂ (⊤ : ℕ∞) where
  toFun x := OnePoint.invChart x.val
  invFun w := ⟨OnePoint.invChart.symm w, by
    have hsrc : (complZero : Set (OnePoint ℂ)) = OnePoint.invChart.source :=
      OnePoint.invChart_source.symm
    rw [← SetLike.mem_coe, hsrc]
    exact OnePoint.invChart.map_target (by rw [OnePoint.invChart_target]; exact Set.mem_univ w)⟩
  left_inv x := Subtype.ext (OnePoint.invChart.left_inv
    (by rw [OnePoint.invChart_source]; exact x.property))
  right_inv w := OnePoint.invChart.right_inv
    (by rw [OnePoint.invChart_target]; exact Set.mem_univ w)
  contMDiff_toFun x := by
    have hx : x.val ∈ (OnePoint.invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source := by
      rw [OnePoint.invChart_source]; exact x.property
    exact ((contMDiffOn_chart (I := 𝓘(ℂ)) (n := (⊤ : ℕ∞)) (x := (∞ : OnePoint ℂ))).contMDiffAt
      (by simpa [OnePoint.chartAt_infty] using OnePoint.invChart.open_source.mem_nhds hx)).comp
        x (contMDiff_subtypeVal x)
  contMDiff_invFun :=
    (ContMDiff.subtypeVal_comp_iff complZero _).mp
      ((OnePoint.contMDiff_invChart_symm (𝕜 := ℂ)).of_le (by simp))

@[simp]
theorem invChartDiffeomorph_apply (x : complZero) :
    invChartDiffeomorph x = OnePoint.invChart x.val := (rfl)

@[simp]
theorem invChartDiffeomorph_symm_val (w : ℂ) :
    (invChartDiffeomorph.symm w).val = OnePoint.invChart.symm w := (rfl)

theorem invChartDiffeomorph_inftyComplZero : invChartDiffeomorph inftyComplZero = 0 := by
  simp [inftyComplZero, OnePoint.invChart_infty]

theorem invChartDiffeomorph_unitsToComplZero (z : ℂˣ) :
    invChartDiffeomorph (unitsToComplZero z) = (z⁻¹ : ℂˣ) := by
  simp [unitsToComplZero, OnePoint.invChart_coe]

@[simp]
theorem invChartDiffeomorph_symm_zero : invChartDiffeomorph.symm 0 = inftyComplZero := by
  apply invChartDiffeomorph.injective; simp

@[simp]
theorem invChartDiffeomorph_symm_units (w : ℂˣ) :
    invChartDiffeomorph.symm (w : ℂ) = unitsToComplZero w⁻¹ := by
  apply invChartDiffeomorph.injective; simp

/-- `complZero` is connected as the homeomorphic image of `ℂ`. -/
instance : ConnectedSpace complZero :=
  invChartDiffeomorph.toHomeomorph.symm.surjective.connectedSpace
    invChartDiffeomorph.toHomeomorph.symm.continuous

/-! ### Rescaling, rational functions, and germs on `ℂ` -/

private def mulDiffeomorphPlane (q : ℂˣ) : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) ℂ ℂ (⊤ : ℕ∞) where
  toFun z := (q : ℂ) * z
  invFun z := (q⁻¹ : ℂˣ) * z
  left_inv z := by simp
  right_inv z := by simp
  contMDiff_toFun := (contDiff_const.mul contDiff_id).contMDiff
  contMDiff_invFun := (contDiff_const.mul contDiff_id).contMDiff

@[simp]
private theorem mulDiffeomorphPlane_apply (q : ℂˣ) (z : ℂ) :
    mulDiffeomorphPlane q z = (q : ℂ) * z := (rfl)

/-- Pullback along multiplication by `q` on `ℂ`, as an automorphism of `MeromorphicFunction ℂ`. -/
def rescalePlane : ℂˣ →* (MeromorphicFunction ℂ ≃ₐ[ℂ] MeromorphicFunction ℂ) where
  toFun q := comapAlgEquiv (mulDiffeomorphPlane q)
  map_one' := AlgEquiv.ext fun f ↦ ext fun z ↦ by simp [AlgEquiv.one_apply]
  map_mul' q r := AlgEquiv.ext fun f ↦ ext fun z ↦ by
    simp [AlgEquiv.mul_apply, mul_left_comm, mul_assoc]

@[simp]
theorem rescalePlane_apply (q : ℂˣ) (f : MeromorphicFunction ℂ) (z : ℂ) :
    rescalePlane q f z = f (q * z) := by simp [rescalePlane]

/-- The inverse of rescaling on `ℂ` by `q` is rescaling by `q⁻¹`. -/
theorem rescalePlane_symm (q : ℂˣ) : (rescalePlane q).symm = rescalePlane q⁻¹ := by
  rw [← AlgEquiv.aut_inv, ← map_inv]

private theorem finitePart_rescalePlane (q : ℂˣ) (f : MeromorphicFunction ℂ) :
    (rescalePlane q f).finitePart = f.finitePart ∘ fun z ↦ (q : ℂ) * z :=
  funext fun _ ↦ by simp [finitePart_def]

/-- Restriction of a rational function on `OnePoint ℂ` to the affine chart `ℂ`. -/
def restrictRatFuncPlane : RatFunc ℂ →ₐ[ℂ] MeromorphicFunction ℂ :=
  (comap (fun z : ℂ ↦ (z : OnePoint ℂ))
    ((OnePoint.contMDiff_coe (𝕜 := ℂ)).mdifferentiable (by simp))
    ⟨(0 : ℂ), (1 : ℂ), fun h ↦ zero_ne_one (OnePoint.coe_injective h)⟩).comp
      ratFuncEquiv.toAlgHom

@[simp]
theorem restrictRatFuncPlane_apply (r : RatFunc ℂ) (z : ℂ) :
    restrictRatFuncPlane r z = ratFuncEquiv r z := by simp [restrictRatFuncPlane]

@[simp]
theorem rescalePlane_restrictRatFuncPlane (q : ℂˣ) (r : RatFunc ℂ) :
    rescalePlane q (restrictRatFuncPlane r) = restrictRatFuncPlane (RatFunc.rescale q r) := by
  have h : (rescalePlane q).toAlgHom.comp restrictRatFuncPlane =
      restrictRatFuncPlane.comp (RatFunc.rescale q).toAlgHom := by
    apply RatFunc.algHom_ext
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, RatFunc.rescale_X, map_mul,
      ← _root_.RatFunc.algebraMap_eq_C, AlgHom.commutes]
    exact ext fun z ↦ by
      rw [rescalePlane_apply, mul_apply_of_eq_coe (a := (q : ℂ)) (b := z) (by simp) (by simp)]
      simp
  exact DFunLike.congr_fun h r

/-- Restriction of a meromorphic function on `ℂ` to the punctured plane `ℂˣ`. -/
def restrictPlaneToUnits : MeromorphicFunction ℂ →ₐ[ℂ] MeromorphicFunction ℂˣ :=
  comap (Units.val : ℂˣ → ℂ)
    ((Units.contMDiff_val (n := (⊤ : ℕ∞))).mdifferentiable (by simp))
    ⟨(1 : ℂˣ), (-1 : ℂˣ), by norm_num⟩

@[simp]
theorem restrictPlaneToUnits_apply (f : MeromorphicFunction ℂ) (z : ℂˣ) :
    restrictPlaneToUnits f z = f z := by simp [restrictPlaneToUnits]

@[simp]
theorem restrictPlaneToUnits_rescalePlane (q : ℂˣ) (f : MeromorphicFunction ℂ) :
    restrictPlaneToUnits (rescalePlane q f) = rescale q (restrictPlaneToUnits f) := ext fun _ ↦ by
  simp

@[simp]
theorem restrictPlaneToUnits_restrictRatFuncPlane (r : RatFunc ℂ) :
    restrictPlaneToUnits (restrictRatFuncPlane r) = restrictRatFunc r := ext fun _ ↦ by simp

/-- The meromorphic germ at `0` of a meromorphic function on `ℂ`. -/
def germAtZero : MeromorphicFunction ℂ →ₐ[ℂ] meromorphicGerms ℂ 0 where
  toFun f := meromorphicGerms.mk f.finitePart
    (meromorphicAt_iff_meromorphicAt.1 (f.meromorphicAt_finitePart 0))
  map_one' := by rw [← meromorphicGerms.mk_one, meromorphicGerms.mk_eq_mk_iff, finitePart_one]; rfl
  map_mul' f g := by
    rw [← meromorphicGerms.mk_mul, meromorphicGerms.mk_eq_mk_iff]
    exact finitePart_mul_eventuallyEq f g 0
  map_zero' := by
    rw [← meromorphicGerms.mk_zero, meromorphicGerms.mk_eq_mk_iff, finitePart_zero]; rfl
  map_add' f g := by
    rw [← meromorphicGerms.mk_add, meromorphicGerms.mk_eq_mk_iff]
    exact finitePart_add_eventuallyEq f g 0
  commutes' c := by
    rw [← meromorphicGerms.mk_const, meromorphicGerms.mk_eq_mk_iff, finitePart_algebraMap]

theorem germAtZero_apply (f : MeromorphicFunction ℂ) :
    germAtZero f = meromorphicGerms.mk f.finitePart
      (meromorphicAt_iff_meromorphicAt.1 (f.meromorphicAt_finitePart 0)) := (rfl)

theorem germAtZero_injective : Function.Injective germAtZero := germAtZero.toRingHom.injective

/-- The germ at `0` of `ofMeromorphic` on `ℂ` is the germ of the defining function. -/
theorem germAtZero_ofMeromorphic (h : ℂ → ℂ) (hh : ∀ z, _root_.MeromorphicAt h z) :
    germAtZero (ofMeromorphic fun z ↦ meromorphicAt_iff_meromorphicAt.2 (hh z)) =
      meromorphicGerms.mk h (hh 0) := by
  rw [germAtZero_apply, meromorphicGerms.mk_eq_mk_iff]
  exact finitePart_ofMeromorphic_eventuallyEq _ 0

@[simp]
theorem germAtZero_rescalePlane (q : ℂˣ) (f : MeromorphicFunction ℂ) :
    germAtZero (rescalePlane q f) = meromorphicGerms.rescale q (germAtZero f) := by
  rw [germAtZero_apply, germAtZero_apply, meromorphicGerms.rescale_mk,
    meromorphicGerms.mk_eq_mk_iff, finitePart_rescalePlane]; rfl

@[simp]
theorem germAtZero_restrictRatFuncPlane (r : RatFunc ℂ) :
    germAtZero (restrictRatFuncPlane r) = meromorphicGerms.ofRatFunc 0 r := by
  have h : germAtZero.comp restrictRatFuncPlane = meromorphicGerms.ofRatFunc 0 := by
    apply RatFunc.algHom_ext
    simp only [AlgHom.comp_apply, meromorphicGerms.ofRatFunc_X]
    rw [germAtZero_apply, meromorphicGerms.coordinate_eq_mk, meromorphicGerms.mk_eq_mk_iff]
    exact Eventually.of_forall fun z ↦ by simp [restrictRatFuncPlane_apply, finitePart_def]
  exact DFunLike.congr_fun h r

/-! ### Rescaling, rational functions, and germs on `ℙ¹ \ {0}` -/

/-- Identification of meromorphic functions on `complZero` with meromorphic functions on `ℂ`
via the inverted chart. -/
def complZeroEquivPlane : MeromorphicFunction complZero ≃ₐ[ℂ] MeromorphicFunction ℂ :=
  comapAlgEquiv invChartDiffeomorph.symm

@[simp]
theorem complZeroEquivPlane_apply (f : MeromorphicFunction complZero) (w : ℂ) :
    complZeroEquivPlane f w = f (invChartDiffeomorph.symm w) := by simp [complZeroEquivPlane]

@[simp]
theorem complZeroEquivPlane_symm_apply (g : MeromorphicFunction ℂ) (x : complZero) :
    complZeroEquivPlane.symm g x = g (invChartDiffeomorph x) := by
  rw [complZeroEquivPlane, comapAlgEquiv_symm, comapAlgEquiv_apply]; rfl

/-- The meromorphic germ at `∞` of a meromorphic function on `complZero`, read in the reciprocal
coordinate `w = z⁻¹`. -/
def germAtInfty : MeromorphicFunction complZero →ₐ[ℂ] meromorphicGerms ℂ 0 :=
  germAtZero.comp complZeroEquivPlane.toAlgHom

theorem germAtInfty_def (f : MeromorphicFunction complZero) :
    germAtInfty f = germAtZero (complZeroEquivPlane f) := (rfl)

theorem germAtInfty_injective : Function.Injective germAtInfty := germAtInfty.toRingHom.injective

/-- Pullback along `z ↦ q z` on `complZero`, acting as `w ↦ q⁻¹ w` in the inverted chart. -/
def rescaleComplZero :
    ℂˣ →* (MeromorphicFunction complZero ≃ₐ[ℂ] MeromorphicFunction complZero) where
  toFun q := (complZeroEquivPlane.trans (rescalePlane q⁻¹)).trans complZeroEquivPlane.symm
  map_one' := AlgEquiv.ext fun f ↦ ext fun x ↦ by simp [AlgEquiv.one_apply]
  map_mul' q r := AlgEquiv.ext fun f ↦ ext fun x ↦ by
    simp only [AlgEquiv.mul_apply, AlgEquiv.trans_apply, complZeroEquivPlane_symm_apply,
      complZeroEquivPlane_apply, invChartDiffeomorph.apply_symm_apply, rescalePlane_apply,
      Units.val_inv_eq_inv_val, Units.val_mul, mul_inv_rev, mul_left_comm, mul_assoc]

@[simp]
theorem complZeroEquivPlane_rescaleComplZero (q : ℂˣ) (f : MeromorphicFunction complZero) :
    complZeroEquivPlane (rescaleComplZero q f) = rescalePlane q⁻¹ (complZeroEquivPlane f) := by
  simp [rescaleComplZero]

@[simp]
theorem rescaleComplZero_apply_units (q : ℂˣ) (f : MeromorphicFunction complZero) (z : ℂˣ) :
    rescaleComplZero q f (unitsToComplZero z) = f (unitsToComplZero (q * z)) := by
  simp only [rescaleComplZero, MonoidHom.coe_mk, OneHom.coe_mk, AlgEquiv.trans_apply,
    complZeroEquivPlane_symm_apply, invChartDiffeomorph_unitsToComplZero, Units.val_inv_eq_inv_val,
    rescalePlane_apply, complZeroEquivPlane_apply]
  have hmul : (q : ℂ)⁻¹ * (z : ℂ)⁻¹ = (((q * z)⁻¹ : ℂˣ) : ℂ) := by simp [mul_comm]
  rw [hmul, invChartDiffeomorph_symm_units, inv_inv]

/-- The inverse of rescaling on `complZero` by `q` is rescaling by `q⁻¹`. -/
theorem rescaleComplZero_symm (q : ℂˣ) :
    (rescaleComplZero q).symm = rescaleComplZero q⁻¹ := by rw [← AlgEquiv.aut_inv, ← map_inv]

@[simp]
theorem germAtInfty_rescaleComplZero (q : ℂˣ) (f : MeromorphicFunction complZero) :
    germAtInfty (rescaleComplZero q f) = meromorphicGerms.rescale q⁻¹ (germAtInfty f) := by
  rw [germAtInfty_def, complZeroEquivPlane_rescaleComplZero, germAtZero_rescalePlane]; rfl

/-- Restriction of a rational function on `OnePoint ℂ` to `complZero`. -/
def restrictRatFuncComplZero : RatFunc ℂ →ₐ[ℂ] MeromorphicFunction complZero :=
  (comap (Subtype.val : complZero → OnePoint ℂ)
    ((contMDiff_subtypeVal (n := (⊤ : ℕ∞))).mdifferentiable (by simp))
    ⟨inftyComplZero, unitsToComplZero 1, OnePoint.infty_ne_coe (1 : ℂ)⟩).comp
      ratFuncEquiv.toAlgHom

@[simp]
theorem restrictRatFuncComplZero_apply (r : RatFunc ℂ) (x : complZero) :
    restrictRatFuncComplZero r x = ratFuncEquiv r x.val := by simp [restrictRatFuncComplZero]

/-- Restriction of a meromorphic function on `complZero` to the punctured plane `ℂˣ`. -/
def restrictComplZeroToUnits : MeromorphicFunction complZero →ₐ[ℂ] MeromorphicFunction ℂˣ :=
  comap unitsToComplZero
    (((ContMDiff.subtypeVal_comp_iff complZero unitsToComplZero).mp
      (((OnePoint.contMDiff_coe (𝕜 := ℂ)).of_le (by simp)).comp
        (Units.contMDiff_val (𝕜 := ℂ) (R := ℂ) (n := (⊤ : ℕ∞))))).mdifferentiable (by simp))
    ⟨(1 : ℂˣ), (-1 : ℂˣ), fun h ↦ by
      have h' : (1 : ℂ) = -1 := OnePoint.coe_injective (congrArg Subtype.val h)
      norm_num at h'⟩

@[simp]
theorem restrictComplZeroToUnits_apply (f : MeromorphicFunction complZero) (z : ℂˣ) :
    restrictComplZeroToUnits f z = f (unitsToComplZero z) := by simp [restrictComplZeroToUnits]

@[simp]
theorem restrictComplZeroToUnits_rescaleComplZero (q : ℂˣ) (f : MeromorphicFunction complZero) :
    restrictComplZeroToUnits (rescaleComplZero q f) = rescale q (restrictComplZeroToUnits f) :=
  ext fun _ ↦ by simp

@[simp]
theorem restrictComplZeroToUnits_restrictRatFuncComplZero (r : RatFunc ℂ) :
    restrictComplZeroToUnits (restrictRatFuncComplZero r) = restrictRatFunc r :=
  ext fun _ ↦ by simp

@[simp]
theorem rescaleComplZero_restrictRatFuncComplZero (q : ℂˣ) (r : RatFunc ℂ) :
    rescaleComplZero q (restrictRatFuncComplZero r) =
      restrictRatFuncComplZero (RatFunc.rescale q r) := by
  apply restrictComplZeroToUnits.toRingHom.injective; simp

@[simp]
theorem germAtInfty_restrictRatFuncComplZero (r : RatFunc ℂ) :
    germAtInfty (restrictRatFuncComplZero r) = meromorphicGerms.ofRatFuncAtInfty r := by
  have h : germAtInfty.comp restrictRatFuncComplZero = meromorphicGerms.ofRatFuncAtInfty := by
    apply RatFunc.algHom_ext
    simp only [AlgHom.comp_apply, germAtInfty_def, meromorphicGerms.ofRatFuncAtInfty_X]
    rw [germAtZero_apply, meromorphicGerms.coordinate_eq_mk, ← meromorphicGerms.mk_inv,
      meromorphicGerms.mk_eq_mk_iff]
    filter_upwards [self_mem_nhdsWithin] with w (hw0 : w ≠ 0)
    let u : ℂˣ := Units.mk0 w hw0
    have hwu : w = (u : ℂ) := rfl
    rw [hwu]
    simp [finitePart_def, OnePoint.affineChart_coe, sub_zero]
  exact DFunLike.congr_fun h r

/-! ### Gluing over `ℂˣ` into `RatFunc ℂ` -/

private theorem gluePlaneComplZero_compl
    {f₀ : MeromorphicFunction ℂ} {fInfty : MeromorphicFunction complZero}
    (h : restrictPlaneToUnits f₀ = restrictComplZeroToUnits fInfty) (x : complZero) :
    x.val.elim (fInfty inftyComplZero) f₀ = fInfty x := by
  rcases x with ⟨x, hx⟩
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    have hz : z ≠ 0 := fun h0 ↦ hx (by simp [h0])
    simpa [unitsToComplZero] using congrArg (fun k : MeromorphicFunction ℂˣ ↦ k (Units.mk0 z hz)) h

private theorem mdifferentiable_gluePlaneComplZero
    {f₀ : MeromorphicFunction ℂ} {fInfty : MeromorphicFunction complZero}
    (h : restrictPlaneToUnits f₀ = restrictComplZeroToUnits fInfty) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun x : OnePoint ℂ ↦ x.elim (fInfty inftyComplZero) f₀) := by
  let g : OnePoint ℂ → OnePoint ℂ := fun x ↦ x.elim (fInfty inftyComplZero) f₀
  intro x
  induction x using OnePoint.rec with
  | infty =>
    have hev : g =ᶠ[𝓝 (∞ : OnePoint ℂ)] (complZeroEquivPlane fInfty) ∘ OnePoint.invChart := by
      filter_upwards [complZero.isOpen.mem_nhds (OnePoint.infty_ne_coe 0)] with y hy
      have hsymm : invChartDiffeomorph.symm (OnePoint.invChart y) = ⟨y, hy⟩ := by
        simpa only [invChartDiffeomorph_apply] using invChartDiffeomorph.symm_apply_apply ⟨y, hy⟩
      simp [Function.comp_apply, hsymm, g, gluePlaneComplZero_compl h ⟨y, hy⟩]
    have h0 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (complZeroEquivPlane fInfty)
        (OnePoint.invChart (∞ : OnePoint ℂ)) := by
      rw [OnePoint.invChart_infty]; exact (complZeroEquivPlane fInfty).mdifferentiable 0
    exact (h0.comp (∞ : OnePoint ℂ) (mdifferentiableAt_atlas (Or.inr rfl)
      (by simp [OnePoint.invChart_source]))).congr_of_eventuallyEq hev
  | coe z =>
    have hev : g =ᶠ[𝓝 (z : OnePoint ℂ)] f₀ ∘ OnePoint.affineChart := by
      filter_upwards [isOpen_compl_singleton.mem_nhds (OnePoint.coe_ne_infty z)] with y hy
      obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.mp (by simpa using hy)
      simp [g, OnePoint.affineChart_coe]
    exact ((f₀.mdifferentiable _).comp (z : OnePoint ℂ) (mdifferentiableAt_atlas (Or.inl rfl)
      (by rw [OnePoint.affineChart_source]; exact OnePoint.coe_ne_infty z))).congr_of_eventuallyEq
        hev

/-- Two meromorphic functions on `ℂ` and `ℙ¹ \ {0}` whose restrictions to `ℂˣ` coincide glue
to a unique rational function on the Riemann sphere. -/
theorem existsUnique_ratFunc_of_restrict_eq
    {f₀ : MeromorphicFunction ℂ} {fInfty : MeromorphicFunction complZero}
    (h : restrictPlaneToUnits f₀ = restrictComplZeroToUnits fInfty) :
    ∃! r : RatFunc ℂ, restrictRatFuncPlane r = f₀ ∧ restrictRatFuncComplZero r = fInfty := by
  let g : OnePoint ℂ → OnePoint ℂ := fun x ↦ x.elim (fInfty inftyComplZero) f₀
  have hne : g ≠ fun _ ↦ (∞ : OnePoint ℂ) := fun hinf ↦
    f₀.coe_ne_infty (funext fun z ↦ congrFun hinf (z : OnePoint ℂ))
  let G : MeromorphicFunction (OnePoint ℂ) := ⟨g, mdifferentiable_gluePlaneComplZero h, hne⟩
  refine ⟨ratFuncEquiv.symm G, ⟨ext fun z ↦ by simp [G, g], ext fun x ↦ ?_⟩, fun r' ⟨hr₀, _⟩ ↦ ?_⟩
  · simpa [G, g] using gluePlaneComplZero_compl h x
  · exact restrictRatFuncPlane.toRingHom.injective (hr₀.trans (ext fun z ↦ by simp [G, g]).symm)

end TauCeti.RiemannSurface.MeromorphicFunction
