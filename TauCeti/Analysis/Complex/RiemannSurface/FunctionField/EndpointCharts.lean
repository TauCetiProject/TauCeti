/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.RationalEndpoint
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Rescale
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Meromorphic functions on the two standard charts of the Riemann sphere

The Riemann sphere `OnePoint ℂ` is covered by the affine chart `ℂ` and the inverted chart
`ℙ¹ \ {0}` (`complZero`), which is biholomorphic to `ℂ` via `w ↦ w⁻¹` (`invChartDiffeomorph`).
This file equips the meromorphic function fields on both charts with the multiplicative rescaling
automorphisms `z ↦ q z` (`rescalePlane` and `rescaleComplZero`), the rational embeddings
(`restrictRatFuncPlane` and `restrictRatFuncComplZero`), the endpoint germ maps at `0` and `∞`
(via `toChartGerm`), and restrictions to the punctured plane `ℂˣ`.

Two meromorphic functions on `ℂ` and `ℙ¹ \ {0}` that agree on `ℂˣ` glue to a unique rational
function (`existsUnique_ratFunc_of_restrict_eq`).
-/

public noncomputable section

open Filter Function OnePoint Set Topology
open scoped ContDiff Manifold

namespace TauCeti.RiemannSurface.MeromorphicFunction

/-! ### The inverted affine chart `ℙ¹ \ {0}` -/

/-- The complement of `0` in the Riemann sphere `OnePoint ℂ`, corresponding to `ℙ¹ \ {0}`. -/
abbrev complZero : TopologicalSpace.Opens (OnePoint ℂ) :=
  ⟨OnePoint.invChart.source, OnePoint.invChart.open_source⟩

theorem mem_complZero_iff {x : OnePoint ℂ} : x ∈ complZero ↔ x ≠ ((0 : ℂ) : OnePoint ℂ) :=
  by simp

/-- The point at infinity in `complZero`. -/
def inftyComplZero : complZero := ⟨∞, mem_complZero_iff.2 (OnePoint.infty_ne_coe 0)⟩

@[simp]
theorem coe_inftyComplZero : (inftyComplZero : OnePoint ℂ) = (∞ : OnePoint ℂ) := (rfl)

/-- Embed a nonzero complex number into `complZero`. -/
def unitsToComplZero (z : ℂˣ) : complZero :=
  ⟨((z : ℂ) : OnePoint ℂ), mem_complZero_iff.2 fun h ↦ z.ne_zero (OnePoint.coe_injective h)⟩

@[simp]
theorem coe_unitsToComplZero (z : ℂˣ) : (unitsToComplZero z : OnePoint ℂ) = (z : ℂ) := (rfl)

/-- The biholomorphism `complZero ≃ ℂ` given by the inverted chart `OnePoint.invChart`. -/
def invChartDiffeomorph : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) complZero ℂ (⊤ : ℕ∞) :=
  ((OnePoint.invChart (𝕜 := ℂ)).toDiffeomorphSourceTarget (I := 𝓘(ℂ)) (n := (⊤ : ℕ∞))
    OnePoint.invChart_mem_maximalAtlas).trans
      (Diffeomorph.ofTop _ (SetLike.coe_injective OnePoint.invChart_target))

@[simp]
theorem invChartDiffeomorph_apply (x : complZero) :
    invChartDiffeomorph x = OnePoint.invChart x.val := by
  rw [invChartDiffeomorph, Diffeomorph.coe_trans, Function.comp_apply,
    Diffeomorph.ofTop_apply, OpenPartialHomeomorph.toDiffeomorphSourceTarget_apply_coe]

@[simp]
theorem invChartDiffeomorph_symm_val (w : ℂ) :
    (invChartDiffeomorph.symm w).val = OnePoint.invChart.symm w := by
  rw [invChartDiffeomorph, Diffeomorph.symm_trans', Diffeomorph.coe_trans, Function.comp_apply,
    OpenPartialHomeomorph.toDiffeomorphSourceTarget_symm_apply_coe,
    Diffeomorph.coe_ofTop_symm_apply]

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

/-- Pullback along multiplication by `q` on `ℂ`, as an automorphism of `MeromorphicFunction ℂ`. -/
def rescalePlane : ℂˣ →* (MeromorphicFunction ℂ ≃ₐ[ℂ] MeromorphicFunction ℂ) where
  toFun q := comapAlgEquiv (Diffeomorph.smul 𝓘(ℂ) 𝓘(ℂ) (⊤ : ℕ∞) q)
  map_one' := AlgEquiv.ext fun f ↦ ext fun z ↦ by simp [AlgEquiv.one_apply]
  map_mul' q r := AlgEquiv.ext fun f ↦ ext fun z ↦ by
    simp [AlgEquiv.mul_apply, Units.smul_def, smul_eq_mul, mul_left_comm, mul_assoc]

@[simp]
theorem rescalePlane_apply (q : ℂˣ) (f : MeromorphicFunction ℂ) (z : ℂ) :
    rescalePlane q f z = f (q * z) := by simp [rescalePlane, Units.smul_def, smul_eq_mul]

/-- The inverse of rescaling on `ℂ` by `q` is rescaling by `q⁻¹`. -/
theorem rescalePlane_symm (q : ℂˣ) : (rescalePlane q).symm = rescalePlane q⁻¹ := by
  rw [← AlgEquiv.aut_inv, ← map_inv]

/-- Restriction of a rational function on `OnePoint ℂ` to the affine chart `ℂ`. -/
def restrictRatFuncPlane : RatFunc ℂ →ₐ[ℂ] MeromorphicFunction ℂ :=
  (comap (fun z : ℂ ↦ (z : OnePoint ℂ))
    ((OnePoint.contMDiff_coe (𝕜 := ℂ)).mdifferentiable (by simp))
    ⟨(0 : ℂ), (1 : ℂ), fun h ↦ zero_ne_one (OnePoint.coe_injective h)⟩).comp
      ratFuncEquiv.toAlgHom

@[simp]
theorem restrictRatFuncPlane_apply (r : RatFunc ℂ) (z : ℂ) :
    restrictRatFuncPlane r z = ratFuncEquiv r z := by simp [restrictRatFuncPlane]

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

@[simp]
theorem rescalePlane_restrictRatFuncPlane (q : ℂˣ) (r : RatFunc ℂ) :
    rescalePlane q (restrictRatFuncPlane r) = restrictRatFuncPlane (RatFunc.rescale q r) := by
  apply restrictPlaneToUnits.toRingHom.injective
  simp

private theorem chartAt_zero : chartAt ℂ (0 : ℂ) 0 = 0 := by
  rw [chartAt_self_eq]
  rfl

/-- The chart germ of a meromorphic function on the plane, reindexed at zero. -/
def germAtZero : MeromorphicFunction ℂ →ₐ[ℂ] meromorphicGerms ℂ 0 :=
  (AlgEquiv.cast (R := ℂ) (A := fun w ↦ meromorphicGerms ℂ w) chartAt_zero).toAlgHom.comp
    (toChartGerm (0 : ℂ))

/-- The identity chart on the plane reads the germ of the finite part directly. -/
theorem germAtZero_apply (f : MeromorphicFunction ℂ) :
    germAtZero f = meromorphicGerms.mk f.finitePart
      (meromorphicAt_iff_meromorphicAt.1 (f.meromorphicAt_finitePart 0)) := by
  refine (cast_toChartGerm (0 : ℂ) f chartAt_zero).trans ?_
  rw [meromorphicGerms.mk_eq_mk_iff]
  exact .of_forall fun z ↦ by simp [chartAt_self_eq]

/-- The germ at `0` of `ofMeromorphic` on `ℂ` is the germ of the defining function. -/
theorem germAtZero_ofMeromorphic (h : ℂ → ℂ) (hh : ∀ z, _root_.MeromorphicAt h z) :
    germAtZero (ofMeromorphic fun z ↦ meromorphicAt_iff_meromorphicAt.2 (hh z)) =
      meromorphicGerms.mk h (hh 0) := by
  rw [germAtZero_apply, meromorphicGerms.mk_eq_mk_iff]
  exact finitePart_ofMeromorphic_eventuallyEq _ 0

@[simp]
theorem germAtZero_rescalePlane (q : ℂˣ) (f : MeromorphicFunction ℂ) :
    germAtZero (rescalePlane q f) =
      meromorphicGerms.rescale q (germAtZero f) := by
  rw [germAtZero_apply, germAtZero_apply, meromorphicGerms.rescale_mk,
    meromorphicGerms.mk_eq_mk_iff]
  exact .of_forall fun z ↦ by
    simp [rescalePlane, Units.smul_def, smul_eq_mul]

@[simp]
theorem germAtZero_restrictRatFuncPlane (r : RatFunc ℂ) :
    germAtZero (restrictRatFuncPlane r) = meromorphicGerms.ofRatFunc 0 r := by
  have htrans : TauCeti.RatFunc.translationAut (0 : ℂ) = 1 := by
    have h : (TauCeti.RatFunc.translationAut (0 : ℂ)).toAlgHom = AlgHom.id ℂ (RatFunc ℂ) :=
      RatFunc.algHom_ext (by simp)
    exact AlgEquiv.ext fun x ↦ by simpa [AlgEquiv.one_apply] using DFunLike.congr_fun h x
  have hr := cast_toChartGerm_coe_ratFuncEquiv 0 r
  rw [htrans, AlgEquiv.one_apply] at hr
  rw [← hr, cast_toChartGerm, germAtZero_apply, meromorphicGerms.mk_eq_mk_iff]
  exact .of_forall fun z ↦ by simp [finitePart_def, OnePoint.chartAt_coe]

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
  rw [complZeroEquivPlane, comapAlgEquiv_symm, comapAlgEquiv_apply]
  -- The inverse of the inverse has the original underlying equivalence.
  rfl

private theorem chartAt_inftyComplZero : chartAt ℂ inftyComplZero inftyComplZero = 0 := by
  -- The open-subset chart is the restriction of the sphere chart and agrees at its centre.
  change chartAt ℂ (∞ : OnePoint ℂ) ∞ = 0
  simp

/-- The chart germ at infinity, reindexed at zero in the reciprocal coordinate. -/
def germAtInfty : MeromorphicFunction complZero →ₐ[ℂ] meromorphicGerms ℂ 0 :=
  (AlgEquiv.cast (R := ℂ) (A := fun w ↦ meromorphicGerms ℂ w) chartAt_inftyComplZero).toAlgHom.comp
    (toChartGerm inftyComplZero)

private theorem germAtInfty_apply (f : MeromorphicFunction complZero) :
    germAtInfty f = meromorphicGerms.mk (f.finitePart ∘ (chartAt ℂ inftyComplZero).symm)
      (chartAt_inftyComplZero ▸
        (meromorphicAt_def _ _).1 (f.meromorphicAt_finitePart inftyComplZero)) :=
  cast_toChartGerm inftyComplZero f chartAt_inftyComplZero

/-- At infinity the chart germ is the germ at zero in the reciprocal coordinate. -/
theorem germAtInfty_eq (f : MeromorphicFunction complZero) :
    germAtInfty f = germAtZero (complZeroEquivPlane f) := by
  rw [germAtInfty_apply, germAtZero_apply, meromorphicGerms.mk_eq_mk_iff]
  have hev := complZero.chartAt_subtypeVal_symm_eventuallyEq (H := ℂ) (x := inftyComplZero)
  have hc : chartAt ℂ inftyComplZero.val inftyComplZero.val = 0 := by simp
  rw [hc] at hev
  filter_upwards [nhdsWithin_le_nhds hev] with w hw
  have hchart : (chartAt ℂ inftyComplZero).symm w = invChartDiffeomorph.symm w := by
    apply Subtype.ext
    rw [invChartDiffeomorph_symm_val]
    simpa [OnePoint.chartAt_infty] using hw.symm
  simp [Function.comp_apply, hchart, complZeroEquivPlane]

/-- Pullback along `z ↦ q z` on `complZero`, acting as `w ↦ q⁻¹ w` in the inverted chart. -/
def rescaleComplZero :
    ℂˣ →* (MeromorphicFunction complZero ≃ₐ[ℂ] MeromorphicFunction complZero) where
  toFun q := (complZeroEquivPlane.trans (rescalePlane q⁻¹)).trans complZeroEquivPlane.symm
  map_one' := AlgEquiv.ext fun f ↦ ext fun x ↦ by simp [AlgEquiv.one_apply]
  map_mul' q r := AlgEquiv.ext fun f ↦ ext fun x ↦ by
    simp [-map_inv, AlgEquiv.mul_apply, mul_inv_rev, mul_left_comm]

@[simp]
theorem complZeroEquivPlane_rescaleComplZero (q : ℂˣ) (f : MeromorphicFunction complZero) :
    complZeroEquivPlane (rescaleComplZero q f) = rescalePlane q⁻¹ (complZeroEquivPlane f) := by
  simp [rescaleComplZero]

@[simp]
theorem rescaleComplZero_apply_units (q : ℂˣ) (f : MeromorphicFunction complZero) (z : ℂˣ) :
    rescaleComplZero q f (unitsToComplZero z) = f (unitsToComplZero (q * z)) := by
  have hmul : (q : ℂ)⁻¹ * (z : ℂ)⁻¹ = (((q * z)⁻¹ : ℂˣ) : ℂ) := by simp [mul_comm]
  suffices f (invChartDiffeomorph.symm ((q : ℂ)⁻¹ * (z : ℂ)⁻¹)) = f (unitsToComplZero (q * z)) by
    simpa [-map_inv, rescaleComplZero]
  rw [hmul, invChartDiffeomorph_symm_units, inv_inv]

/-- The inverse of rescaling on `complZero` by `q` is rescaling by `q⁻¹`. -/
theorem rescaleComplZero_symm (q : ℂˣ) :
    (rescaleComplZero q).symm = rescaleComplZero q⁻¹ := by rw [← AlgEquiv.aut_inv, ← map_inv]

@[simp]
theorem germAtInfty_rescaleComplZero (q : ℂˣ) (f : MeromorphicFunction complZero) :
    germAtInfty (rescaleComplZero q f) =
      meromorphicGerms.rescale q⁻¹ (germAtInfty f) := by
  simp [-map_inv, germAtInfty_eq]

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
    germAtInfty (restrictRatFuncComplZero r) =
      meromorphicGerms.ofRatFuncAtInfty r := by
  rw [← cast_toChartGerm_infty_ratFuncEquiv, cast_toChartGerm, germAtInfty_apply,
    meromorphicGerms.mk_eq_mk_iff]
  have hev := complZero.chartAt_subtypeVal_symm_eventuallyEq (H := ℂ) (x := inftyComplZero)
  have hc : chartAt ℂ inftyComplZero.val inftyComplZero.val = 0 := by simp
  rw [hc] at hev
  filter_upwards [nhdsWithin_le_nhds hev] with w hw
  simpa [finitePart_def, Function.comp_apply] using congrArg (ratFuncEquiv r).finitePart hw.symm

/-! ### Gluing over `ℂˣ` into `RatFunc ℂ` -/

private theorem gluePlaneComplZero_compl
    {f₀ : MeromorphicFunction ℂ} {fInfty : MeromorphicFunction complZero}
    (h : restrictPlaneToUnits f₀ = restrictComplZeroToUnits fInfty) (x : complZero) :
    x.val.elim (fInfty inftyComplZero) f₀ = fInfty x := by
  rcases x with ⟨x, hx⟩
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    have hz : z ≠ 0 := fun h0 ↦ (mem_complZero_iff.mp hx) (congrArg OnePoint.some h0)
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
      filter_upwards [complZero.isOpen.mem_nhds inftyComplZero.property] with y hy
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
