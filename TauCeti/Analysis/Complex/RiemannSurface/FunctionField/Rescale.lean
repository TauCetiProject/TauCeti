/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Comap
public import TauCeti.Analysis.Complex.RiemannSurface.RationalFunction
public import TauCeti.FieldTheory.RatFunc.Mobius
import Mathlib.GroupTheory.OrderOfElement
import TauCeti.Geometry.Manifold.Algebra.LieGroup

/-!
# Rescaling meromorphic functions on the punctured complex plane

Multiplication by a nonzero complex number `q` is a biholomorphism of the punctured plane.
Pullback using `MeromorphicFunction.comapAlgEquiv` gives the automorphism `f(z) ↦ f(qz)`
of its meromorphic function field; these rescalings compose multiplicatively and commute
(`rescale_rescale`, `rescale_comm`). The action extends rescaling on rational functions via
`MeromorphicFunction.ratFuncEquiv` and restriction from the Riemann sphere.

The fixed functions are precisely those constant on the multiplicative orbits of the
shift, the invariance condition for descent to the elliptic quotient when `‖q‖ < 1`.
Inverting the punctured-plane coordinate conjugates rescaling by `q` to rescaling by `q⁻¹`.
The field of meromorphic functions on the punctured plane has characteristic zero
(`TauCeti.RiemannSurface.MeromorphicFunction.instCharZeroUnits`).

A function `ℂ → ℂ` meromorphic on `ℂ ∖ {0}` lifts to an element of `MeromorphicFunction ℂˣ`
via `ofMeromorphicOnUnits`, together with its value and finite-part lemmas and compatibility
with `rescale` (`rescale_ofMeromorphicOnUnits`).
-/

public noncomputable section

open scoped Manifold

namespace TauCeti.RiemannSurface.MeromorphicFunction

-- Stated for `ℂˣ` only: a global `CharZero (MeromorphicFunction X)` instance changes how
-- `map_smul` elaborates for algebra maps between other meromorphic function fields.
/-- Meromorphic functions on `ℂˣ` have characteristic zero, since the constants `ℂ` embed into
them. This provides the rational algebra structure used by finite matrix `exp` and `log`. -/
instance instCharZeroUnits : CharZero (MeromorphicFunction ℂˣ) :=
  charZero_of_injective_algebraMap (algebraMap ℂ (MeromorphicFunction ℂˣ)).injective

/-- Pullback along multiplication on the punctured complex plane, as a multiplicative family
of automorphisms of its meromorphic function field. -/
def rescale : ℂˣ →* (MeromorphicFunction ℂˣ ≃ₐ[ℂ] MeromorphicFunction ℂˣ) where
  toFun q := comapAlgEquiv (Diffeomorph.smul 𝓘(ℂ) 𝓘(ℂ) (⊤ : ℕ∞) q)
  map_one' := AlgEquiv.ext fun f ↦ ext fun z ↦ by
    simp [comapAlgEquiv_apply, AlgEquiv.one_apply]
  map_mul' q r := AlgEquiv.ext fun f ↦ ext fun z ↦ by
    simp [comapAlgEquiv_apply, AlgEquiv.mul_apply, smul_eq_mul, mul_left_comm, mul_assoc]

/-- The value of the rescaled meromorphic function at `z` is its original value at `q * z`. -/
@[simp]
theorem rescale_apply (q : ℂˣ) (f : MeromorphicFunction ℂˣ) (z : ℂˣ) :
    rescale q f z = f (q * z) := by
  simp [rescale, smul_eq_mul]

/-- The inverse of rescaling by `q` is rescaling by `q⁻¹`. -/
-- Not `@[simp]`: `map_inv` and `AlgEquiv.coe_inv` rewrite `rescale q⁻¹ f` back to
-- `(rescale q).symm f`, so simp evaluates inverse rescaling via `rescale_symm_apply` instead.
theorem rescale_symm (q : ℂˣ) : (rescale q).symm = rescale q⁻¹ := by
  rw [← AlgEquiv.aut_inv, ← map_inv]

/-- The value of the inverse-rescaled meromorphic function at `z` is its original value at
`q⁻¹ * z`. -/
@[simp]
theorem rescale_symm_apply (q : ℂˣ) (f : MeromorphicFunction ℂˣ) (z : ℂˣ) :
    (rescale q).symm f z = f (q⁻¹ * z) := by
  rw [rescale_symm, rescale_apply]

/-- Composing two rescalings rescales by the product of the parameters. -/
-- Not `@[simp]`: `map_mul` and `AlgEquiv.mul_apply` rewrite `rescale (c * d) f` back to
-- `rescale c (rescale d f)`.
theorem rescale_rescale (c d : ℂˣ) (f : MeromorphicFunction ℂˣ) :
    rescale c (rescale d f) = rescale (c * d) f := by
  rw [← AlgEquiv.mul_apply, ← map_mul]

/-- Any two rescaling automorphisms commute. -/
theorem rescale_comm (c d : ℂˣ) (f : MeromorphicFunction ℂˣ) :
    rescale c (rescale d f) = rescale d (rescale c f) := by
  rw [rescale_rescale, mul_comm, ← rescale_rescale]

/-- A function is fixed by rescaling exactly when it is constant along each orbit of the shift. -/
theorem rescale_eq_self_iff_forall_zpow (q : ℂˣ) (f : MeromorphicFunction ℂˣ) :
    rescale q f = f ↔ ∀ (n : ℤ) (z : ℂˣ), f (q ^ n * z) = f z := by
  constructor
  · intro hf n z
    have h : rescale (q ^ n) f = f := by
      rw [map_zpow]
      have hfixed : rescale q • f = f := by simpa only [AlgEquiv.smul_def] using hf
      simpa only [AlgEquiv.smul_def] using
        smul_eq_self_of_mem_zpowers (Subgroup.zpow_mem_zpowers (rescale q) n) hfixed
    simpa only [rescale_apply] using congrArg (fun g : MeromorphicFunction ℂˣ ↦ g z) h
  · intro h
    exact ext fun z ↦ by simpa using h 1 z

/-- Restriction of a rational function on the Riemann sphere to the punctured complex plane. -/
def restrictRatFunc : RatFunc ℂ →ₐ[ℂ] MeromorphicFunction ℂˣ :=
  (comap (fun z : ℂˣ ↦ ((z : ℂ) : OnePoint ℂ))
    ((OnePoint.contMDiff_coe.comp Units.contMDiff_val).mdifferentiable (by simp))
    ⟨1, -1, by
      intro h
      have h' : (1 : ℂ) = -1 := OnePoint.coe_injective h
      norm_num at h'⟩).comp ratFuncEquiv.toAlgHom

/-- A restricted rational function takes its Riemann-sphere value at every point of the
punctured plane. -/
@[simp]
theorem restrictRatFunc_apply (r : RatFunc ℂ) (z : ℂˣ) :
    restrictRatFunc r z = ratFuncEquiv r (z : ℂ) := by
  simp [restrictRatFunc]

/-- Restriction from the rational function field intertwines the two rescaling actions. -/
@[simp]
theorem rescale_restrictRatFunc (q : ℂˣ) (r : RatFunc ℂ) :
    rescale q (restrictRatFunc r) = restrictRatFunc (RatFunc.rescale q r) := by
  have h : (rescale q).toAlgHom.comp restrictRatFunc =
      restrictRatFunc.comp (RatFunc.rescale q).toAlgHom := by
    apply RatFunc.algHom_ext
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, RatFunc.rescale_X, map_mul,
      ← _root_.RatFunc.algebraMap_eq_C, AlgHom.commutes]
    exact ext fun z ↦ by
      rw [rescale_apply, mul_apply_of_eq_coe (a := (q : ℂ)) (b := (z : ℂ)) (by simp) (by simp)]
      simp
  exact DFunLike.congr_fun h r

/-- The finite part of the punctured-plane coordinate is the underlying complex number. -/
@[simp]
theorem finitePart_restrictRatFunc_X (z : ℂˣ) :
    (restrictRatFunc RatFunc.X).finitePart z = (z : ℂ) :=
  finitePart_of_eq_coe (by simp)

/-- Rescaling multiplies the punctured-plane coordinate by the scaling parameter. -/
theorem rescale_restrictRatFunc_X (c : ℂˣ) :
    rescale c (restrictRatFunc RatFunc.X) =
      algebraMap ℂ (MeromorphicFunction ℂˣ) (c : ℂ) * restrictRatFunc RatFunc.X := by
  rw [rescale_restrictRatFunc, RatFunc.rescale_X, map_mul, ← _root_.RatFunc.algebraMap_eq_C,
    AlgHom.commutes]

/-- The punctured-plane coordinate `restrictRatFunc RatFunc.X` is nonzero. -/
theorem restrictRatFunc_X_ne_zero : restrictRatFunc RatFunc.X ≠ 0 :=
  (map_ne_zero restrictRatFunc).mpr RatFunc.X_ne_zero

/-- The action of nonzero complex scalars on the meromorphic function field is faithful. -/
theorem rescale_injective : Function.Injective rescale := by
  intro q r h
  have he := congrArg (fun e : MeromorphicFunction ℂˣ ≃ₐ[ℂ] MeromorphicFunction ℂˣ ↦
    e (restrictRatFunc RatFunc.X) (1 : ℂˣ)) h
  have hqr : ((q : ℂ) : OnePoint ℂ) = ((r : ℂ) : OnePoint ℂ) := by
    simpa only [rescale_apply, mul_one, restrictRatFunc_apply, ratFuncEquiv_X, coordinate_apply]
      using he
  exact Units.ext (OnePoint.coe_injective hqr)

/-- Pullback along inversion of the punctured-plane coordinate. -/
def comapInv : MeromorphicFunction ℂˣ ≃ₐ[ℂ] MeromorphicFunction ℂˣ :=
  comapAlgEquiv (Lie.invDiffeomorph 𝓘(ℂ) (⊤ : ℕ∞) ℂˣ)

/-- Pullback along inversion substitutes the reciprocal coordinate. -/
@[simp]
theorem comapInv_apply (f : MeromorphicFunction ℂˣ) (z : ℂˣ) :
    comapInv f z = f z⁻¹ := by
  simp [comapInv]

/-- The inverse of pullback along inversion is itself. -/
@[simp]
theorem comapInv_symm : comapInv.symm = comapInv := by
  simp [comapInv]

/-- Pulling back twice along inversion gives the original meromorphic function. -/
@[simp]
theorem comapInv_comapInv (f : MeromorphicFunction ℂˣ) : comapInv (comapInv f) = f := by
  simpa only [comapInv_symm] using comapInv.symm_apply_apply f

/-- Inverting the coordinate changes multiplicative rescaling to rescaling by the
reciprocal parameter. -/
theorem comapInv_rescale (q : ℂˣ) (f : MeromorphicFunction ℂˣ) :
    comapInv (rescale q f) = rescale q⁻¹ (comapInv f) :=
  ext fun z ↦ by simp only [comapInv_apply, rescale_apply, mul_inv_rev, inv_inv, mul_comm]

section OfMeromorphicOnUnits

open Filter Topology

/-- A function `h : ℂ → ℂ` composed with `Units.val : ℂˣ → ℂ` is meromorphic at `z₀ : ℂˣ` on the
Riemann surface `ℂˣ` if and only if `h` is meromorphic at `(z₀ : ℂ)` in `ℂ`. -/
theorem meromorphicAt_comp_unitsVal_iff {h : ℂ → ℂ} {z₀ : ℂˣ} :
    TauCeti.RiemannSurface.MeromorphicAt (fun z : ℂˣ ↦ h z) z₀ ↔
      _root_.MeromorphicAt h (z₀ : ℂ) := by
  rw [TauCeti.RiemannSurface.meromorphicAt_def, Units.chartAt_apply]
  refine _root_.MeromorphicAt.meromorphicAt_congr ?_
  filter_upwards [nhdsWithin_le_nhds ((chartAt ℂ z₀).open_target.mem_nhds
    ((chartAt ℂ z₀).map_source (mem_chart_source ℂ z₀)))] with w hw
  simp only [Function.comp_apply, ← Units.chartAt_apply (a := z₀), (chartAt ℂ z₀).right_inv hw]

/-- The meromorphic function on `ℂˣ` defined by a function `h : ℂ → ℂ` that is meromorphic at
every nonzero complex number. -/
def ofMeromorphicOnUnits {h : ℂ → ℂ} (hh : ∀ z : ℂ, z ≠ 0 → _root_.MeromorphicAt h z) :
    MeromorphicFunction ℂˣ :=
  ofMeromorphic fun z ↦ meromorphicAt_comp_unitsVal_iff.2 (hh z z.ne_zero)

/-- The punctured-plane lift is the meromorphic lift of the function restricted to `ℂˣ`. -/
theorem ofMeromorphicOnUnits_def {h : ℂ → ℂ}
    (hh : ∀ z : ℂ, z ≠ 0 → _root_.MeromorphicAt h z) :
    ofMeromorphicOnUnits hh =
      ofMeromorphic (fun z : ℂˣ ↦ meromorphicAt_comp_unitsVal_iff.2 (hh z z.ne_zero)) :=
  (rfl)

/-- The finite part of `ofMeromorphicOnUnits hh` agrees with `h ∘ Units.val` on a punctured
neighbourhood of every `z : ℂˣ`. -/
theorem finitePart_ofMeromorphicOnUnits_eventuallyEq {h : ℂ → ℂ}
    (hh : ∀ z : ℂ, z ≠ 0 → _root_.MeromorphicAt h z) (z : ℂˣ) :
    (ofMeromorphicOnUnits hh).finitePart =ᶠ[𝓝[≠] z] fun w : ℂˣ ↦ h w :=
  finitePart_ofMeromorphic_eventuallyEq _ z

/-- At a point `z : ℂˣ` where `h : ℂ → ℂ` is continuous at `(z : ℂ)`, `ofMeromorphicOnUnits hh`
takes the value `h z`. -/
theorem ofMeromorphicOnUnits_apply_of_continuousAt {h : ℂ → ℂ}
    (hh : ∀ z : ℂ, z ≠ 0 → _root_.MeromorphicAt h z) {z : ℂˣ} (hc : ContinuousAt h (z : ℂ)) :
    ofMeromorphicOnUnits hh z = h z :=
  ofMeromorphic_apply_of_continuousAt _ (hc.comp Units.continuous_val.continuousAt)

/-- The finite part of `rescale q f` at `z` is the finite part of `f` evaluated at `q * z`. -/
@[simp]
theorem finitePart_rescale (q : ℂˣ) (f : MeromorphicFunction ℂˣ) (z : ℂˣ) :
    (rescale q f).finitePart z = f.finitePart (q * z) := by
  simp only [finitePart_def, rescale_apply]

/-- Pullback along `rescale q` acts on `ofMeromorphicOnUnits` by composing the underlying function
with multiplication by `q` up to punctured-neighbourhood equality on `ℂˣ`. -/
theorem rescale_ofMeromorphicOnUnits (q : ℂˣ) {h₁ h₂ : ℂ → ℂ}
    (hh₁ : ∀ z : ℂ, z ≠ 0 → _root_.MeromorphicAt h₁ z)
    (hh₂ : ∀ z : ℂ, z ≠ 0 → _root_.MeromorphicAt h₂ z)
    (heq : ∀ z : ℂˣ, (fun w : ℂˣ ↦ h₁ (q * w)) =ᶠ[𝓝[≠] z] fun w : ℂˣ ↦ h₂ w) :
    rescale q (ofMeromorphicOnUnits hh₁) = ofMeromorphicOnUnits hh₂ := by
  refine eq_of_eventuallyEq_finitePart fun z ↦ ?_
  have ht : Tendsto (fun w : ℂˣ ↦ q * w) (𝓝[≠] z) (𝓝[≠] (q * z)) :=
    tendsto_nhdsWithin_iff.2
      ⟨(continuous_const.mul continuous_id).continuousAt.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun w hw ↦ by simpa [mul_left_cancel_iff] using hw⟩
  have hres : (rescale q (ofMeromorphicOnUnits hh₁)).finitePart =ᶠ[𝓝[≠] z]
      fun w : ℂˣ ↦ h₁ (q * w) := by
    filter_upwards [(finitePart_ofMeromorphicOnUnits_eventuallyEq hh₁ (q * z)).comp_tendsto ht]
      with w hw
    simpa [finitePart_rescale] using hw
  exact (hres.trans (heq z)).trans (finitePart_ofMeromorphicOnUnits_eventuallyEq hh₂ z).symm

end OfMeromorphicOnUnits

end TauCeti.RiemannSurface.MeromorphicFunction
