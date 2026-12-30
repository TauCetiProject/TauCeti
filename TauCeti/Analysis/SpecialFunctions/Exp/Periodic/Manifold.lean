/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Covering.Basic
public import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
public import TauCeti.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.Complex.InverseFunction
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# The periodic exponential as a local biholomorphism

The map `z ↦ exp (2πi z)` from the complex plane to its group of units is a local
biholomorphism, since its derivative never vanishes. It is also a covering map, because the complex
exponential is.
-/

public section

open Complex Function
open scoped ContDiff Manifold Real

namespace TauCeti

/-- The periodic exponential to the complex units is a local diffeomorphism at every
regularity order, including complex analytic regularity. -/
theorem isLocalDiffeomorph_expTwoPiIMulHom {n : ℕ∞ω} :
    IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) n (fun x ↦ (expTwoPiIMulHom x).toMul) := by
  let e (x : ℂ) : ℂˣ := (expTwoPiIMulHom x).toMul
  have hcomp : Units.val ∘ e = fun x ↦ cexp (2 * π * I * x) := by
    funext x
    simp [e, expTwoPiIMulHom_apply]
  have hd (x : ℂ) : HasDerivAt (fun z : ℂ ↦ cexp (2 * π * I * z))
      (cexp (2 * π * I * x) * (2 * π * I)) x :=
    (Complex.hasDerivAt_exp _).comp x (by simpa using (hasDerivAt_id x).const_mul (2 * π * I))
  have hloc : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) n (Units.val ∘ e) := by
    rw [hcomp]
    apply (mdifferentiable_iff_differentiable.mpr fun x ↦ (hd x).differentiableAt)
      |>.isLocalDiffeomorph_of_bijective_mfderiv
    intro x
    rw [mfderiv_eq_fderiv, (hd x).hasFDerivAt.fderiv]
    simp only [ContinuousLinearMap.coe_comp]
    exact (NormedSpace.fromTangentSpace _).symm.bijective.comp
      ((mulRight_bijective₀ _ (mul_ne_zero (exp_ne_zero _) two_pi_I_ne_zero)).comp
        (NormedSpace.fromTangentSpace x).bijective)
  have he : Continuous e := by
    apply Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
    rw [hcomp]
    fun_prop
  exact fun x ↦ (hloc x).of_comp_left (Units.isLocalDiffeomorph_val (e x)) he.continuousAt

/-- The periodic exponential `z ↦ exp (2πi z)` is a covering map from the complex plane to its
group of units. -/
theorem isCoveringMap_expTwoPiIMulHom :
    IsCoveringMap fun x ↦ (expTwoPiIMulHom x).toMul := by
  have h := (isCoveringMap_exp.comp_homeomorph
    (Homeomorph.mulLeft₀ (2 * π * I) two_pi_I_ne_zero)).homeomorph_comp unitsHomeomorphNeZero.symm
  convert h using 1
  funext x
  -- `unitsHomeomorphNeZero` sends a unit to its value, by definition.
  exact unitsHomeomorphNeZero.eq_symm_apply.2 <| Subtype.ext <|
    congrArg (fun u ↦ (u.toMul : ℂ)) (expTwoPiIMulHom_apply x)

end TauCeti
