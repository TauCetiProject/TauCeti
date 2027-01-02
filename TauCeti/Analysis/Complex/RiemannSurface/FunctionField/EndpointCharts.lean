/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.RationalEndpoint
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Rescale
public import TauCeti.Geometry.Manifold.Instances.OnePoint.InvChart
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Pullback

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
function (`existsUnique_ratFunc_of_restrict_eq`), and likewise for matrices
(`existsUnique_matrix_ratFunc_of_restrict_eq`) and invertible matrices
(`existsUnique_GL_ratFunc_of_restrict_eq`).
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

/-- Evaluating the inverse rescaling on `ℂ` at `z` evaluates at `q⁻¹ * z`. -/
@[simp]
theorem rescalePlane_symm_apply (q : ℂˣ) (f : MeromorphicFunction ℂ) (z : ℂ) :
    (rescalePlane q).symm f z = f ((q : ℂ)⁻¹ * z) := by
  rw [rescalePlane_symm, rescalePlane_apply, Units.val_inv_eq_inv_val]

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

/-- Restricting a rational function to `ℂ` and taking its germ at `0` agrees with
`meromorphicGerms.ofRatFunc 0`. -/
@[simp]
theorem germAtZero_comp_restrictRatFuncPlane :
    germAtZero.comp restrictRatFuncPlane = meromorphicGerms.ofRatFunc 0 :=
  AlgHom.ext germAtZero_restrictRatFuncPlane

/-! ### Rescaling, rational functions, and germs on `ℙ¹ \ {0}` -/

/-- Identification of meromorphic functions on `OnePoint.complZero ℂ` with meromorphic functions
on `ℂ` via the inverted chart. -/
def complZeroEquivPlane : MeromorphicFunction (complZero ℂ) ≃ₐ[ℂ] MeromorphicFunction ℂ :=
  comapAlgEquiv (invChartDiffeomorph (⊤ : ℕ∞)).symm

@[simp]
theorem complZeroEquivPlane_apply (f : MeromorphicFunction (complZero ℂ)) (w : ℂ) :
    complZeroEquivPlane f w = f ((invChartDiffeomorph (⊤ : ℕ∞)).symm w) := by
  simp [complZeroEquivPlane]

@[simp]
theorem complZeroEquivPlane_symm_apply (g : MeromorphicFunction ℂ) (x : complZero ℂ) :
    complZeroEquivPlane.symm g x = g (invChartDiffeomorph (⊤ : ℕ∞) x) := by
  rw [complZeroEquivPlane, comapAlgEquiv_symm, comapAlgEquiv_apply, Diffeomorph.symm_symm]

/-- The chart germ at infinity, reindexed at zero in the reciprocal coordinate. -/
def germAtInfty : MeromorphicFunction (complZero ℂ) →ₐ[ℂ] meromorphicGerms ℂ 0 :=
  (AlgEquiv.cast (R := ℂ) (A := fun w ↦ meromorphicGerms ℂ w)
    OnePoint.chartAt_inftyComplZero).toAlgHom.comp (toChartGerm inftyComplZero)

private theorem germAtInfty_apply (f : MeromorphicFunction (complZero ℂ)) :
    germAtInfty f = meromorphicGerms.mk (f.finitePart ∘ (chartAt ℂ (inftyComplZero (𝕜 := ℂ))).symm)
      (OnePoint.chartAt_inftyComplZero (𝕜 := ℂ) ▸
        (meromorphicAt_def _ _).1 (f.meromorphicAt_finitePart inftyComplZero)) :=
  cast_toChartGerm inftyComplZero f (OnePoint.chartAt_inftyComplZero (𝕜 := ℂ))

/-- At infinity the chart germ is the germ at zero in the reciprocal coordinate. -/
theorem germAtInfty_eq (f : MeromorphicFunction (complZero ℂ)) :
    germAtInfty f = germAtZero (complZeroEquivPlane f) := by
  rw [germAtInfty_apply, germAtZero_apply, meromorphicGerms.mk_eq_mk_iff]
  filter_upwards [(chartAt_inftyComplZero_symm_eventuallyEq (𝕜 := ℂ) (⊤ : ℕ∞)).filter_mono
    nhdsWithin_le_nhds] with w hw
  simp [Function.comp_apply, hw, complZeroEquivPlane]

/-- Pullback along `z ↦ q z` on `OnePoint.complZero ℂ`, acting as `w ↦ q⁻¹ w` in the
inverted chart. -/
def rescaleComplZero :
    ℂˣ →* (MeromorphicFunction (complZero ℂ) ≃ₐ[ℂ] MeromorphicFunction (complZero ℂ)) :=
  (AlgEquiv.autCongr complZeroEquivPlane.symm).toMonoidHom.comp (rescalePlane.comp invMonoidHom)

@[simp]
theorem complZeroEquivPlane_rescaleComplZero (q : ℂˣ) (f : MeromorphicFunction (complZero ℂ)) :
    complZeroEquivPlane (rescaleComplZero q f) = rescalePlane q⁻¹ (complZeroEquivPlane f) := by
  simp [rescaleComplZero]

@[simp]
theorem rescaleComplZero_apply_unitsToComplZero (q : ℂˣ) (f : MeromorphicFunction (complZero ℂ))
    (z : ℂˣ) :
    rescaleComplZero q f (unitsToComplZero z) = f (unitsToComplZero (q * z)) := by
  have heval (g : MeromorphicFunction (complZero ℂ)) (w : ℂˣ) :
      complZeroEquivPlane g (↑(w⁻¹) : ℂ) = g (unitsToComplZero w) := by
    rw [complZeroEquivPlane_apply, invChartDiffeomorph_symm_coe_units, inv_inv]
  rw [← heval, complZeroEquivPlane_rescaleComplZero, rescalePlane_apply, ← heval f]
  simp [mul_comm]

/-- Rescaling on `OnePoint.complZero ℂ` fixes the value at infinity. -/
@[simp]
theorem rescaleComplZero_apply_inftyComplZero (q : ℂˣ) (f : MeromorphicFunction (complZero ℂ)) :
    rescaleComplZero q f inftyComplZero = f inftyComplZero := by
  simp [rescaleComplZero]

/-- The inverse of rescaling on `OnePoint.complZero ℂ` by `q` is rescaling by `q⁻¹`. -/
theorem rescaleComplZero_symm (q : ℂˣ) :
    (rescaleComplZero q).symm = rescaleComplZero q⁻¹ := by rw [← AlgEquiv.aut_inv, ← map_inv]

/-- Evaluating the inverse rescaling on `OnePoint.complZero ℂ` at a finite nonzero point `z`
evaluates at `q⁻¹ * z`. -/
@[simp]
theorem rescaleComplZero_symm_apply_unitsToComplZero (q : ℂˣ)
    (f : MeromorphicFunction (complZero ℂ)) (z : ℂˣ) :
    (rescaleComplZero q).symm f (unitsToComplZero z) = f (unitsToComplZero (q⁻¹ * z)) := by
  rw [rescaleComplZero_symm, rescaleComplZero_apply_unitsToComplZero]

/-- The inverse rescaling on `OnePoint.complZero ℂ` fixes the value at infinity. -/
@[simp]
theorem rescaleComplZero_symm_apply_inftyComplZero (q : ℂˣ)
    (f : MeromorphicFunction (complZero ℂ)) :
    (rescaleComplZero q).symm f inftyComplZero = f inftyComplZero := by
  rw [rescaleComplZero_symm, rescaleComplZero_apply_inftyComplZero]

@[simp]
theorem germAtInfty_rescaleComplZero (q : ℂˣ) (f : MeromorphicFunction (complZero ℂ)) :
    germAtInfty (rescaleComplZero q f) =
      meromorphicGerms.rescale q⁻¹ (germAtInfty f) := by
  simp [-map_inv, germAtInfty_eq]

/-- In the reciprocal chart inverse dilation becomes forward dilation on germs. -/
theorem germAtZero_complZeroEquivPlane_rescaleComplZero_inv (q : ℂˣ)
    (f : MeromorphicFunction (complZero ℂ)) :
    germAtZero (complZeroEquivPlane (rescaleComplZero q⁻¹ f)) =
      meromorphicGerms.rescale q (germAtInfty f) := by
  rw [← germAtInfty_eq, germAtInfty_rescaleComplZero, inv_inv]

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
  comapInv.toAlgHom.comp (restrictPlaneToUnits.comp complZeroEquivPlane.toAlgHom)

@[simp]
theorem restrictComplZeroToUnits_apply (f : MeromorphicFunction (complZero ℂ)) (z : ℂˣ) :
    restrictComplZeroToUnits f z = f (unitsToComplZero z) := by
  simp only [restrictComplZeroToUnits, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, comapInv_apply,
    restrictPlaneToUnits_apply, complZeroEquivPlane_apply, invChartDiffeomorph_symm_coe_units,
    inv_inv]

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
  filter_upwards [(chartAt_inftyComplZero_symm_eventuallyEq (𝕜 := ℂ) (⊤ : ℕ∞)).filter_mono
    nhdsWithin_le_nhds] with w hw
  simp [finitePart_def, Function.comp_apply, hw, OnePoint.chartAt_infty]

/-- Restricting a rational function to `ℙ¹ \ {0}` and taking its germ at `∞` agrees with
`meromorphicGerms.ofRatFuncAtInfty`. -/
@[simp]
theorem germAtInfty_comp_restrictRatFuncComplZero :
    germAtInfty.comp restrictRatFuncComplZero = meromorphicGerms.ofRatFuncAtInfty :=
  AlgHom.ext germAtInfty_restrictRatFuncComplZero

/-! ### The endpoint charts as a square of equivariant ring maps

The relations above, as equations of ring homomorphisms. This is the form used for scalar extension
of difference modules. -/

/-- Restriction of rational functions to `ℂ` intertwines the rescalings. -/
theorem restrictRatFuncPlane_comp_rescale (q : ℂˣ) :
    restrictRatFuncPlane.toRingHom.comp (TauCeti.RatFunc.rescale q).toRingHom =
      (rescalePlane q).toRingHom.comp restrictRatFuncPlane.toRingHom :=
  RingHom.ext fun r ↦ (rescalePlane_restrictRatFuncPlane q r).symm

/-- Restriction of rational functions to `ℙ¹ \ {0}` intertwines the rescalings. -/
theorem restrictRatFuncComplZero_comp_rescale (q : ℂˣ) :
    restrictRatFuncComplZero.toRingHom.comp (TauCeti.RatFunc.rescale q).toRingHom =
      (rescaleComplZero q).toRingHom.comp restrictRatFuncComplZero.toRingHom :=
  RingHom.ext fun r ↦ (rescaleComplZero_restrictRatFuncComplZero q r).symm

/-- Restriction from `ℂ` to `ℂˣ` intertwines the rescalings. -/
theorem restrictPlaneToUnits_comp_rescalePlane (q : ℂˣ) :
    restrictPlaneToUnits.toRingHom.comp (rescalePlane q).toRingHom =
      (rescale q).toRingHom.comp restrictPlaneToUnits.toRingHom :=
  RingHom.ext (restrictPlaneToUnits_rescalePlane q)

/-- Restriction from `ℙ¹ \ {0}` to `ℂˣ` intertwines the rescalings. -/
theorem restrictComplZeroToUnits_comp_rescaleComplZero (q : ℂˣ) :
    restrictComplZeroToUnits.toRingHom.comp (rescaleComplZero q).toRingHom =
      (rescale q).toRingHom.comp restrictComplZeroToUnits.toRingHom :=
  RingHom.ext (restrictComplZeroToUnits_rescaleComplZero q)

/-- The germ at `0` intertwines the rescalings. -/
theorem germAtZero_comp_rescalePlane (q : ℂˣ) :
    germAtZero.toRingHom.comp (rescalePlane q).toRingHom =
      (meromorphicGerms.rescale q).toRingHom.comp germAtZero.toRingHom :=
  RingHom.ext (germAtZero_rescalePlane q)

/-- The germ at `∞` intertwines rescaling by `q` with rescaling by `q⁻¹` in the coordinate
`w = z⁻¹`. -/
theorem germAtInfty_comp_rescaleComplZero (q : ℂˣ) :
    germAtInfty.toRingHom.comp (rescaleComplZero q).toRingHom =
      (meromorphicGerms.rescale q⁻¹).toRingHom.comp germAtInfty.toRingHom :=
  RingHom.ext (germAtInfty_rescaleComplZero q)

/-- The two restrictions of a rational function to `ℂˣ`, through `ℂ` and through `ℙ¹ \ {0}`,
agree. -/
theorem restrictPlaneToUnits_comp_restrictRatFuncPlane :
    restrictPlaneToUnits.toRingHom.comp restrictRatFuncPlane.toRingHom =
      restrictComplZeroToUnits.toRingHom.comp restrictRatFuncComplZero.toRingHom :=
  RingHom.ext fun r ↦ (restrictPlaneToUnits_restrictRatFuncPlane r).trans
    (restrictComplZeroToUnits_restrictRatFuncComplZero r).symm

/-! ### Gluing over `ℂˣ` into `RatFunc ℂ` -/

private theorem gluePlaneComplZero_compl
    {f₀ : MeromorphicFunction ℂ} {fInfty : MeromorphicFunction (complZero ℂ)}
    (h : restrictPlaneToUnits f₀ = restrictComplZeroToUnits fInfty) (x : complZero ℂ) :
    x.val.elim (fInfty inftyComplZero) f₀ = fInfty x := by
  rcases x with ⟨x, hx⟩
  induction x using OnePoint.rec with
  | infty =>
    rw [OnePoint.elim_infty]
    exact congrArg fInfty (Subtype.ext (by simp))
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
    have hd := TauCeti.isLocalDiffeomorph_subtype_val (I := 𝓘(ℂ)) (n := 1)
      (inftyComplZero (𝕜 := ℂ))
    have heq : g ∘ (Subtype.val : complZero ℂ → OnePoint ℂ) = fInfty :=
      funext (gluePlaneComplZero_compl h)
    simpa [g] using (hd.mdifferentiableAt_comp_iff (g := g) one_ne_zero).mp
      (heq.symm ▸ fInfty.mdifferentiable inftyComplZero)
  | coe z =>
    have hd := OnePoint.affineChart.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas
      (OnePoint.affineChart_mem_maximalAtlas (𝕜 := ℂ) (n := 1)) (y := z) (by simp)
    have heq : g ∘ OnePoint.affineChart.symm = f₀ := by ext w; simp [g]
    simpa [g] using (hd.mdifferentiableAt_comp_iff (g := g) one_ne_zero).mp
      (heq.symm ▸ f₀.mdifferentiable z)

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

/-- Matrices of meromorphic functions on `ℂ` and on `ℙ¹ \ {0}` whose restrictions to `ℂˣ`
coincide entrywise glue to a unique matrix of rational functions. -/
theorem existsUnique_matrix_ratFunc_of_restrict_eq {κ ι : Type*}
    {G₀ : Matrix κ ι (MeromorphicFunction ℂ)}
    {GInfty : Matrix κ ι (MeromorphicFunction (complZero ℂ))}
    (h : G₀.map restrictPlaneToUnits = GInfty.map restrictComplZeroToUnits) :
    ∃! H : Matrix κ ι (RatFunc ℂ),
      H.map restrictRatFuncPlane = G₀ ∧ H.map restrictRatFuncComplZero = GInfty :=
  Matrix.existsUnique_map_eq_and_map_eq (fun _ _ ↦ existsUnique_ratFunc_of_restrict_eq) h

section InvertibleMatrix

open Matrix (GeneralLinearGroup)

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Restricting a rational matrix to `ℂ` and then to `ℂˣ` restricts it to `ℂˣ`. -/
@[simp]
theorem map_restrictPlaneToUnits_map_restrictRatFuncPlane (B : GL n (RatFunc ℂ)) :
    GeneralLinearGroup.map (restrictPlaneToUnits : MeromorphicFunction ℂ →+* _)
        (GeneralLinearGroup.map (restrictRatFuncPlane : RatFunc ℂ →+* _) B) =
      GeneralLinearGroup.map (restrictRatFunc : RatFunc ℂ →+* MeromorphicFunction ℂˣ) B := by
  ext i j
  simp

/-- Restricting a rational matrix to `ℙ¹ \ {0}` and then to `ℂˣ` restricts it to `ℂˣ`. -/
@[simp]
theorem map_restrictComplZeroToUnits_map_restrictRatFuncComplZero
    (B : GL n (RatFunc ℂ)) :
    GeneralLinearGroup.map (restrictComplZeroToUnits : MeromorphicFunction (complZero ℂ) →+* _)
        (GeneralLinearGroup.map (restrictRatFuncComplZero : RatFunc ℂ →+* _) B) =
      GeneralLinearGroup.map (restrictRatFunc : RatFunc ℂ →+* MeromorphicFunction ℂˣ) B := by
  ext i j
  simp

/-- Invertible matrices of meromorphic functions on `ℂ` and on `ℙ¹ \ {0}` whose restrictions to
`ℂˣ` coincide glue to a unique invertible matrix of rational functions. -/
theorem existsUnique_GL_ratFunc_of_restrict_eq {G₀ : GL n (MeromorphicFunction ℂ)}
    {GInfty : GL n (MeromorphicFunction (complZero ℂ))}
    (h : GeneralLinearGroup.map restrictPlaneToUnits.toRingHom G₀ =
      GeneralLinearGroup.map restrictComplZeroToUnits.toRingHom GInfty) :
    ∃! B : GL n (RatFunc ℂ), GeneralLinearGroup.map restrictRatFuncPlane.toRingHom B = G₀ ∧
      GeneralLinearGroup.map restrictRatFuncComplZero.toRingHom B = GInfty :=
  GeneralLinearGroup.existsUnique_map_eq_and_map_eq
    (fun _ _ ↦ existsUnique_ratFunc_of_restrict_eq) h

end InvertibleMatrix

theorem restrictRatFuncPlane_X_ne_zero : restrictRatFuncPlane RatFunc.X ≠ 0 :=
  (map_ne_zero _).mpr RatFunc.X_ne_zero

theorem restrictRatFuncComplZero_X_ne_zero : restrictRatFuncComplZero RatFunc.X ≠ 0 :=
  (map_ne_zero _).mpr RatFunc.X_ne_zero

end TauCeti.RiemannSurface.MeromorphicFunction
