/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.PlanarRadialPrimitive
public import TauCeti.Geometry.Manifold.DifferentialForm.HomotopyOperator.StarConvex
public import TauCeti.Geometry.Manifold.DifferentialForm.Opens.ModelSpace
public import TauCeti.Geometry.Manifold.DifferentialForm.Plane.Opens
import TauCeti.Analysis.Complex.OperatorNorm
import TauCeti.Analysis.Convex.Star
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The homotopy operator of a planar straight-line contraction in coordinates

Let `U ⊆ ℂ` be open and star-shaped about `a`, for instance a disc `{p | |p - a| < r}`, and let
`H (p, t) = a + t (p - a)` be its straight-line contraction (`StarConvex.opensContraction`). This
file computes the homotopy operator `h` of the cylinder `U × [0, 1]` on pullbacks along `H` in the
coordinates `x + i y` of the plane, writing `u + i v = p - a`.

* For a one-form `ω = P dx + Q dy`, `h (H^* ω)` is the function
  `p ↦ u ∫₀¹ P (a + t (p - a)) dt + v ∫₀¹ Q (a + t (p - a)) dt`, the coordinate radial integral
  `TauCeti.planarRadialPrimitive P Q a`
  (`TauCeti.homotopyOperator_mpullback_opensContraction_eq_planarRadialPrimitive`). When `ω` is
  closed and `C¹` this function is a primitive of `ω` on `U`
  (`TauCeti.mextDeriv_ofFunction_planarRadialPrimitive`), and it vanishes at `a`
  (`TauCeti.planarRadialPrimitive_self`).
* For a two-form `ω = A dx ∧ dy`, `h (H^* ω)` is the one-form `-v I dx + u I dy` with
  `I (p) = ∫₀¹ t A (a + t (p - a)) dt`
  (`TauCeti.flatOneFormEquiv_homotopyOperator_mpullback_opensContraction_apply`).

Both are instances of the comparison of `h (H^* ω)` with the flat Poincaré homotopy operator
(`TauCeti.homotopyOperator_mpullback_opensContraction_apply_eq_poincareHomotopy`).

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Theorem 17.14 (the Poincaré lemma).
-/

public section

noncomputable section

open Set TopologicalSpace MeasureTheory
open scoped Manifold

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Opens ℂ} {a : ℂ}

variable (hU : StarConvex ℝ a (U : Set ℂ))

/-- **The radial primitive of a planar one-form is the homotopy operator.** Let `U ⊆ ℂ` be open
and star-shaped about `a`, and let `ω = P dx + Q dy` be a one-form on `U` with coefficients
continuous on `U`. The homotopy operator of the pullback of `ω` along the straight-line
contraction `H (p, t) = a + t (p - a)` is the function
`p ↦ u ∫₀¹ P (a + t (p - a)) dt + v ∫₀¹ Q (a + t (p - a)) dt`, where `u + i v = p - a`. -/
theorem homotopyOperator_mpullback_opensContraction_eq_planarRadialPrimitive {P Q : ℂ → F}
    (hP : ContinuousOn P U) (hQ : ContinuousOn Q U) {ω : RoughForm 𝓘(ℝ, ℂ) U F 1}
    (hω : ∀ z : U, RoughForm.flatOneFormEquiv U ω z =
      Complex.reCLM.smulRight (P z) + Complex.imCLM.smulRight (Q z)) :
    homotopyOperator (mpullback (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) hU.opensContraction ω) =
      RoughForm.ofFunction 𝓘(ℝ, ℂ) fun z : U ↦ planarRadialPrimitive P Q a z := by
  funext p
  -- An ambient representative of `ω`.
  set ω₀ : ℂ → ℂ [⋀^Fin 1]→L[ℝ] F := fun z ↦ ContinuousAlternatingMap.ofSubsingleton ℝ ℂ F
    (0 : Fin 1) (Complex.reCLM.smulRight (P z) + Complex.imCLM.smulRight (Q z))
  have h₀ (x : U) : ω x = ω₀ x := by
    refine ContinuousAlternatingMap.ext fun v ↦ (congrArg (ω x) (funext fun i ↦ ?_)).trans
      ((RoughForm.flatOneFormEquiv_apply ω x (v 0)).symm.trans ?_)
    · rw [Subsingleton.elim i 0, Matrix.cons_val_zero]
    · rw [hω x]
      -- `ω₀ x v` unfolds to the covector applied to `v 0`. The two sides apply it to `v 0` read in
      -- `ℂ` and in `TangentSpace 𝓘(ℝ, ℂ) x`, so `ofSubsingleton_apply_apply` cannot rewrite
      -- across this identification and the goal holds by definition.
      rfl
  -- Evaluation on the empty family identifies alternating maps of degree zero with `F`.
  let e := (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ ℂ F (ι := Fin 0)).toContinuousLinearEquiv
  have hint (t : ℝ) : t ^ 0 • (ω₀ (AffineMap.lineMap a (p : ℂ) t)).curryLeft ((p : ℂ) - a) =
      e (((p : ℂ) - a).re • P (a + t • ((p : ℂ) - a)) +
        ((p : ℂ) - a).im • Q (a + t • ((p : ℂ) - a))) := by
    ext v
    simp only [pow_zero, Fin.isValue, add_comm, AffineMap.lineMap_apply_module', Complex.real_smul,
      map_sub, one_smul, sub_apply, ContinuousAlternatingMap.curryLeft_apply_apply, Nat.reduceAdd,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_fin_one, add_apply,
      ContinuousLinearMap.smulRight_apply, Complex.imCLM_apply, Complex.reCLM_apply,
      Complex.sub_re, Complex.sub_im, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousAlternatingMap.constOfIsEmptyLIE_apply,
      ContinuousAlternatingMap.constOfIsEmpty_apply, ω₀, e]
    module
  rw [homotopyOperator_mpullback_opensContraction_apply_eq_poincareHomotopy hU h₀ p,
    poincareHomotopy_apply,
    RoughForm.ofFunction_apply_eq_constOfIsEmpty]
  simp_rw [hint]
  rw [ContinuousLinearEquiv.intervalIntegral_comp_comm]
  -- Both sides are `e` applied to an element of `F`; the integral splits along `P` and `Q`.
  refine (congrArg e ?_ : _ = e (planarRadialPrimitive P Q a p))
  rw [intervalIntegral.integral_add (f := fun t : ℝ ↦ ((p : ℂ) - a).re • P (a + t • ((p : ℂ) - a)))
    (g := fun t : ℝ ↦ ((p : ℂ) - a).im • Q (a + t • ((p : ℂ) - a)))
    (((hU.continuousOn_comp_add_smul_sub p.property hP).intervalIntegrable_of_Icc
      zero_le_one).smul _)
    (((hU.continuousOn_comp_add_smul_sub p.property hQ).intervalIntegrable_of_Icc
      zero_le_one).smul _),
    intervalIntegral.integral_smul,
    intervalIntegral.integral_smul, planarRadialPrimitive_def]

include hU in
/-- **The radial primitive of a closed planar one-form is a primitive.** Let `U ⊆ ℂ` be open and
star-shaped about `a`, and let `ω = P dx + Q dy` be a closed `C¹` one-form on `U` with values in a
Banach space. Then `g (p) = u ∫₀¹ P (a + t (p - a)) dt + v ∫₀¹ Q (a + t (p - a)) dt`, where
`u + i v = p - a`, satisfies `d g = ω` on `U`. -/
theorem mextDeriv_ofFunction_planarRadialPrimitive [CompleteSpace F] {P Q : ℂ → F}
    {ω : RoughForm 𝓘(ℝ, ℂ) U F 1} (hω₁ : IsSmoothForm 𝓘(ℝ, ℂ) 1 ω) (hclosed : mextDeriv ω = 0)
    (hω : ∀ z : U, RoughForm.flatOneFormEquiv U ω z =
      Complex.reCLM.smulRight (P z) + Complex.imCLM.smulRight (Q z)) :
    mextDeriv (RoughForm.ofFunction 𝓘(ℝ, ℂ) fun z : U ↦ planarRadialPrimitive P Q a z) = ω := by
  obtain ⟨hP, hQ⟩ :=
    hω₁.continuous_flatOneFormEquiv.continuous_coeffs_of_eq_reCLM_smulRight_add_imCLM_smulRight hω
  rw [← homotopyOperator_mpullback_opensContraction_eq_planarRadialPrimitive hU
    (continuousOn_iff_continuous_domRestrict.2 hP)
    (continuousOn_iff_continuous_domRestrict.2 hQ) hω]
  exact mextDeriv_homotopyOperator_mpullback_opensContraction hU hω₁ hclosed

/-- A planar two-form `A dx ∧ dy` on `U` agrees at each point of `U` with the constant area form
`dx ∧ dy` of `ℂ` times `A`. -/
private theorem apply_eq_areaForm_smulRight {A : ℂ → F} {ω : RoughForm 𝓘(ℝ, ℂ) U F 2}
    (hω : ∀ z : U, planarTwoFormCoeff ω z = A z) (x : U) :
    ω x = (RoughForm.wedge SmoothForm.complexDx.val SmoothForm.complexDy.val (0 : ℂ)).smulRight
      (A x) := by
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  have hv : v = ![v 0, v 1] := funext fun i ↦ by fin_cases i <;> rfl
  refine (congrArg (ω x) hv).trans
    ((roughForm_two_apply_eq_smul_planarTwoFormCoeff ω x (v 0) (v 1)).trans ?_)
  rw [hω x, hv]
  exact congrArg (· • A x) (SmoothForm.complexDx_wedge_complexDy_apply (0 : ℂ) (v 0) (v 1)).symm

/-- **The homotopy operator on a planar two-form.** Let `U ⊆ ℂ` be open and star-shaped about
`a`, and let `ω = A dx ∧ dy` be a two-form on `U` with values in a Banach space, with coefficient
`A` continuous on `U`. Write `u + i v = p - a` and `I (p) = ∫₀¹ t A (a + t (p - a)) dt`. The
homotopy operator of the pullback of `ω` along the straight-line contraction is the one-form
`-v I dx + u I dy`. -/
theorem flatOneFormEquiv_homotopyOperator_mpullback_opensContraction_apply [CompleteSpace F]
    {A : ℂ → F} (hA : ContinuousOn A U) {ω : RoughForm 𝓘(ℝ, ℂ) U F 2}
    (hω : ∀ z : U, planarTwoFormCoeff ω z = A z) (p : U) :
    RoughForm.flatOneFormEquiv U
        (homotopyOperator (mpullback (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) hU.opensContraction ω)) p =
      Complex.reCLM.smulRight
          (-((p : ℂ) - a).im • ∫ t in (0 : ℝ)..1, t • A (a + t • ((p : ℂ) - a))) +
        Complex.imCLM.smulRight
          (((p : ℂ) - a).re • ∫ t in (0 : ℝ)..1, t • A (a + t • ((p : ℂ) - a))) := by
  -- An ambient representative of `ω`: the area form `dx ∧ dy` of `ℂ` times `A`.
  set ω₀ : ℂ → ℂ [⋀^Fin 2]→L[ℝ] F := fun z ↦
    (RoughForm.wedge SmoothForm.complexDx.val SmoothForm.complexDy.val (0 : ℂ)).smulRight (A z)
  have h₀ : ∀ x : U, ω x = ω₀ x := apply_eq_areaForm_smulRight hω
  -- Degree-one alternating maps are continuous linear maps, and the integrand of the Poincaré
  -- homotopy operator is `t A (a + t (p - a))` paired with the covector `L = u dy - v dx`.
  let e := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ) (F := F)
    (ι := Fin 1) 0).toContinuousLinearEquiv
  let L : ℂ →L[ℝ] ℝ := ((p : ℂ) - a).re • Complex.imCLM - ((p : ℂ) - a).im • Complex.reCLM
  have hint (t : ℝ) : t ^ 1 • (ω₀ (AffineMap.lineMap a (p : ℂ) t)).curryLeft ((p : ℂ) - a) =
      e (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℂ F L (t • A (a + t • ((p : ℂ) - a)))) := by
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    have hv : Matrix.vecCons ((p : ℂ) - a) v = ![(p : ℂ) - a, v 0] :=
      funext fun i ↦ by fin_cases i <;> rfl
    have hx : AffineMap.lineMap a (p : ℂ) t = a + t • ((p : ℂ) - a) := by
      rw [AffineMap.lineMap_apply_module', add_comm]
    calc (t ^ 1 • (ω₀ (AffineMap.lineMap a (p : ℂ) t)).curryLeft ((p : ℂ) - a)) v
        = t • ((RoughForm.wedge SmoothForm.complexDx.val SmoothForm.complexDy.val (0 : ℂ))
            ![(p : ℂ) - a, v 0] • A (a + t • ((p : ℂ) - a))) := by
          rw [smul_apply, ContinuousAlternatingMap.curryLeft_apply_apply, hv, pow_one, hx]
          -- `ω₀` unfolds to `smulRight` of the area form, whose arguments live in the tangent
          -- space of `ℂ` at `0`, so `smulRight_apply` cannot rewrite the family `![p - a, v 0]`
          -- of vectors of `ℂ`; the two sides agree by definition.
          rfl
      _ = t • ((((p : ℂ) - a).re * (v 0).im - (v 0).re * ((p : ℂ) - a).im) •
            A (a + t • ((p : ℂ) - a))) :=
          congrArg (fun r : ℝ ↦ t • r • A (a + t • ((p : ℂ) - a)))
            (SmoothForm.complexDx_wedge_complexDy_apply (0 : ℂ) ((p : ℂ) - a) (v 0))
      _ = _ := by
          simp only [Complex.sub_re, Fin.isValue, Complex.sub_im, Complex.real_smul, map_sub,
            map_smul, sub_apply, smul_apply, ContinuousLinearMap.smulRightL_apply_apply,
            LinearIsometryEquiv.coe_toContinuousLinearEquiv,
            ContinuousAlternatingMap.ofSubsingletonLIE_apply,
            ContinuousAlternatingMap.ofSubsingleton_apply_apply,
            ContinuousLinearMap.smulRight_apply, Complex.imCLM_apply, Complex.reCLM_apply, e, L]
          module
  have hcont : ContinuousOn (fun t : ℝ ↦ t • A (a + t • ((p : ℂ) - a))) (Icc 0 1) :=
    continuousOn_id.smul (hU.continuousOn_comp_add_smul_sub p.property hA)
  refine ContinuousLinearMap.ext fun w ↦ ?_
  rw [RoughForm.flatOneFormEquiv_apply,
    homotopyOperator_mpullback_opensContraction_apply_eq_poincareHomotopy hU h₀ p,
    poincareHomotopy_apply]
  simp_rw [hint]
  rw [ContinuousLinearEquiv.intervalIntegral_comp_comm,
    ContinuousLinearMap.intervalIntegral_comp_comm _ (hcont.intervalIntegrable_of_Icc zero_le_one)]
  refine (ContinuousAlternatingMap.ofSubsingleton_apply_apply (R := ℝ) (M := ℂ) (N := F)
    (i := (0 : Fin 1)) _ _).trans ?_
  simp only [Complex.sub_re, Complex.sub_im, map_sub, map_smul, Complex.real_smul, sub_apply,
    smul_apply, ContinuousLinearMap.smulRightL_apply_apply, Fin.isValue, Matrix.cons_val,
    ContinuousLinearMap.smulRight_apply, Complex.imCLM_apply, Complex.reCLM_apply, neg_sub,
    add_apply, L]
  module

end TauCeti
