/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.RationalEndpoint
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Rescale
public import TauCeti.Geometry.Manifold.Instances.OnePoint.InvChart
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.Diffeomorph.Basic

/-!
# Meromorphic functions on the two standard charts of the Riemann sphere

The Riemann sphere `OnePoint ℂ` is covered by the affine chart `ℂ` and the inverted chart
`ℙ¹ \ {0}` (`OnePoint.complZero ℂ`), which is biholomorphic to `ℂ` via `w ↦ w⁻¹`
(`OnePoint.invChartDiffeomorph`).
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
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id_eq]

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
  have htrans : TauCeti.RatFunc.translationAut (0 : ℂ) = 1 :=
    TauCeti.RatFunc.algEquiv_ext (by simp)
  have hr := cast_toChartGerm_coe_ratFuncEquiv 0 r
  rw [htrans, AlgEquiv.one_apply] at hr
  rw [← hr, cast_toChartGerm, germAtZero_apply, meromorphicGerms.mk_eq_mk_iff]
  exact .of_forall fun z ↦ by simp [finitePart_def, OnePoint.chartAt_coe]

/-! ### Rescaling, rational functions, and germs on `ℙ¹ \ {0}` -/

/-- Identification of meromorphic functions on `OnePoint.complZero ℂ` with meromorphic functions
on `ℂ` via the inverted chart. -/
def complZeroEquivPlane : MeromorphicFunction (complZero ℂ) ≃ₐ[ℂ] MeromorphicFunction ℂ :=
  comapAlgEquiv invChartDiffeomorph.symm

@[simp]
theorem complZeroEquivPlane_apply (f : MeromorphicFunction (complZero ℂ)) (w : ℂ) :
    complZeroEquivPlane f w = f (invChartDiffeomorph.symm w) := by simp [complZeroEquivPlane]

@[simp]
theorem complZeroEquivPlane_symm_apply (g : MeromorphicFunction ℂ) (x : complZero ℂ) :
    complZeroEquivPlane.symm g x = g (invChartDiffeomorph x) := by
  rw [complZeroEquivPlane, comapAlgEquiv_symm, comapAlgEquiv_apply, Diffeomorph.symm_symm]

private theorem chartAt_inftyComplZero :
    chartAt ℂ (inftyComplZero (𝕜 := ℂ)) inftyComplZero = 0 := by
  -- The open-subset chart is the restriction of the sphere chart and agrees at its centre.
  change chartAt ℂ (inftyComplZero (𝕜 := ℂ)).val inftyComplZero.val = 0
  simp

/-- The chart germ at infinity, reindexed at zero in the reciprocal coordinate. -/
def germAtInfty : MeromorphicFunction (complZero ℂ) →ₐ[ℂ] meromorphicGerms ℂ 0 :=
  (AlgEquiv.cast (R := ℂ) (A := fun w ↦ meromorphicGerms ℂ w) chartAt_inftyComplZero).toAlgHom.comp
    (toChartGerm inftyComplZero)

private theorem germAtInfty_apply (f : MeromorphicFunction (complZero ℂ)) :
    germAtInfty f = meromorphicGerms.mk (f.finitePart ∘ (chartAt ℂ (inftyComplZero (𝕜 := ℂ))).symm)
      (chartAt_inftyComplZero ▸
        (meromorphicAt_def _ _).1 (f.meromorphicAt_finitePart inftyComplZero)) :=
  cast_toChartGerm inftyComplZero f chartAt_inftyComplZero

private theorem chartAt_inftyComplZero_symm_eventuallyEq :
    (chartAt ℂ (inftyComplZero (𝕜 := ℂ))).symm =ᶠ[𝓝 (0 : ℂ)] invChartDiffeomorph.symm := by
  have hev := (complZero ℂ).chartAt_subtypeVal_symm_eventuallyEq
    (H := ℂ) (x := inftyComplZero)
  have hc : chartAt ℂ (∞ : OnePoint ℂ) ∞ = 0 := by simp
  rw [coe_inftyComplZero, hc] at hev
  filter_upwards [hev] with w hw
  apply Subtype.ext
  rw [invChartDiffeomorph_symm_val]
  simpa only [OnePoint.chartAt_infty, Function.comp_apply] using hw.symm

/-- At infinity the chart germ is the germ at zero in the reciprocal coordinate. -/
theorem germAtInfty_eq (f : MeromorphicFunction (complZero ℂ)) :
    germAtInfty f = germAtZero (complZeroEquivPlane f) := by
  rw [germAtInfty_apply, germAtZero_apply, meromorphicGerms.mk_eq_mk_iff]
  filter_upwards [chartAt_inftyComplZero_symm_eventuallyEq.filter_mono nhdsWithin_le_nhds]
    with w hw
  simp [Function.comp_apply, hw, complZeroEquivPlane]

/-- Pullback along `z ↦ q z` on `OnePoint.complZero ℂ`, acting as `w ↦ q⁻¹ w` in the
inverted chart. -/
def rescaleComplZero :
    ℂˣ →* (MeromorphicFunction (complZero ℂ) ≃ₐ[ℂ] MeromorphicFunction (complZero ℂ)) where
  toFun q := (complZeroEquivPlane.trans (rescalePlane q⁻¹)).trans complZeroEquivPlane.symm
  map_one' := AlgEquiv.ext fun f ↦ ext fun x ↦ by simp [AlgEquiv.one_apply]
  map_mul' q r := AlgEquiv.ext fun f ↦ ext fun x ↦ by
    simp [-map_inv, AlgEquiv.mul_apply, mul_inv_rev, mul_left_comm]

@[simp]
theorem complZeroEquivPlane_rescaleComplZero (q : ℂˣ) (f : MeromorphicFunction (complZero ℂ)) :
    complZeroEquivPlane (rescaleComplZero q f) = rescalePlane q⁻¹ (complZeroEquivPlane f) := by
  simp [rescaleComplZero]

@[simp]
theorem rescaleComplZero_apply_units (q : ℂˣ) (f : MeromorphicFunction (complZero ℂ)) (z : ℂˣ) :
    rescaleComplZero q f (unitsToComplZero z) = f (unitsToComplZero (q * z)) := by
  have hmul : (q : ℂ)⁻¹ * (z : ℂ)⁻¹ = (((q * z)⁻¹ : ℂˣ) : ℂ) := by simp [mul_comm]
  suffices f (invChartDiffeomorph.symm ((q : ℂ)⁻¹ * (z : ℂ)⁻¹)) = f (unitsToComplZero (q * z)) by
    simpa [-map_inv, rescaleComplZero]
  rw [hmul, invChartDiffeomorph_symm_units, inv_inv]

/-- The inverse of rescaling on `OnePoint.complZero ℂ` by `q` is rescaling by `q⁻¹`. -/
theorem rescaleComplZero_symm (q : ℂˣ) :
    (rescaleComplZero q).symm = rescaleComplZero q⁻¹ := by rw [← AlgEquiv.aut_inv, ← map_inv]

@[simp]
theorem germAtInfty_rescaleComplZero (q : ℂˣ) (f : MeromorphicFunction (complZero ℂ)) :
    germAtInfty (rescaleComplZero q f) =
      meromorphicGerms.rescale q⁻¹ (germAtInfty f) := by
  simp [-map_inv, germAtInfty_eq]

/-- Restriction of a rational function on `OnePoint ℂ` to `OnePoint.complZero ℂ`. -/
def restrictRatFuncComplZero : RatFunc ℂ →ₐ[ℂ] MeromorphicFunction (complZero ℂ) :=
  (comap (Subtype.val : complZero ℂ → OnePoint ℂ)
    ((contMDiff_subtypeVal (n := (⊤ : ℕ∞))).mdifferentiable (by simp))
    ⟨inftyComplZero, unitsToComplZero 1, by simp⟩).comp
      ratFuncEquiv.toAlgHom

@[simp]
theorem restrictRatFuncComplZero_apply (r : RatFunc ℂ) (x : complZero ℂ) :
    restrictRatFuncComplZero r x = ratFuncEquiv r x.val := by simp [restrictRatFuncComplZero]

/-- Restriction of a meromorphic function on `OnePoint.complZero ℂ` to the punctured plane `ℂˣ`. -/
def restrictComplZeroToUnits : MeromorphicFunction (complZero ℂ) →ₐ[ℂ] MeromorphicFunction ℂˣ :=
  have hmd : ContMDiff 𝓘(ℂ) 𝓘(ℂ) (⊤ : ℕ∞) (unitsToComplZero (𝕜 := ℂ)) := by
    apply (ContMDiff.subtypeVal_comp_iff (complZero ℂ) unitsToComplZero).mp
    simpa only [Function.comp_def, coe_unitsToComplZero] using
      ((OnePoint.contMDiff_coe (𝕜 := ℂ)).of_le (by simp)).comp
        (Units.contMDiff_val (𝕜 := ℂ) (R := ℂ) (n := (⊤ : ℕ∞)))
  comap unitsToComplZero (hmd.mdifferentiable (by simp))
    ⟨(1 : ℂˣ), (-1 : ℂˣ), fun h ↦ by
      have h' := congrArg Subtype.val h
      rw [coe_unitsToComplZero, coe_unitsToComplZero] at h'
      have h'' := OnePoint.coe_injective h'
      norm_num at h''⟩

@[simp]
theorem restrictComplZeroToUnits_apply (f : MeromorphicFunction (complZero ℂ)) (z : ℂˣ) :
    restrictComplZeroToUnits f z = f (unitsToComplZero z) := by simp [restrictComplZeroToUnits]

@[simp]
theorem restrictComplZeroToUnits_rescaleComplZero (q : ℂˣ) (f : MeromorphicFunction (complZero ℂ)) :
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
  filter_upwards [chartAt_inftyComplZero_symm_eventuallyEq.filter_mono nhdsWithin_le_nhds]
    with w hw
  simp [finitePart_def, Function.comp_apply, hw, OnePoint.chartAt_infty]

/-! ### Gluing over `ℂˣ` into `RatFunc ℂ` -/

private theorem gluePlaneComplZero_compl
    {f₀ : MeromorphicFunction ℂ} {fInfty : MeromorphicFunction (complZero ℂ)}
    (h : restrictPlaneToUnits f₀ = restrictComplZeroToUnits fInfty) (x : complZero ℂ) :
    x.val.elim (fInfty inftyComplZero) f₀ = fInfty x := by
  rcases x with ⟨x, hx⟩
  induction x using OnePoint.rec with
  | infty =>
    change fInfty inftyComplZero = fInfty ⟨∞, hx⟩
    exact congrArg (fun x : complZero ℂ ↦ fInfty x) (Subtype.ext (by simp))
  | coe z =>
    have hz : z ≠ 0 := fun h0 ↦ (mem_complZero_iff.mp hx) (congrArg OnePoint.some h0)
    have hpoint : unitsToComplZero (Units.mk0 z hz) = (⟨(z : OnePoint ℂ), hx⟩ : complZero ℂ) :=
      Subtype.ext (by simp)
    simpa [hpoint] using congrArg (fun k : MeromorphicFunction ℂˣ ↦ k (Units.mk0 z hz)) h

private theorem mdifferentiable_gluePlaneComplZero
    {f₀ : MeromorphicFunction ℂ} {fInfty : MeromorphicFunction (complZero ℂ)}
    (h : restrictPlaneToUnits f₀ = restrictComplZeroToUnits fInfty) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun x : OnePoint ℂ ↦ x.elim (fInfty inftyComplZero) f₀) := by
  let g : OnePoint ℂ → OnePoint ℂ := fun x ↦ x.elim (fInfty inftyComplZero) f₀
  intro x
  induction x using OnePoint.rec with
  | infty =>
    have hev : g =ᶠ[𝓝 (∞ : OnePoint ℂ)] (complZeroEquivPlane fInfty) ∘ OnePoint.invChart := by
      have hmem : (∞ : OnePoint ℂ) ∈ complZero ℂ := mem_complZero_iff.2 (infty_ne_coe 0)
      filter_upwards [(complZero ℂ).isOpen.mem_nhds hmem] with y hy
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
    {f₀ : MeromorphicFunction ℂ} {fInfty : MeromorphicFunction (complZero ℂ)}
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
