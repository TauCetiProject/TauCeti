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
(`TauCeti.homotopyOperator_mpullback_opensContraction`).

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Theorem 17.14 (the Poincaré lemma).
-/

public section

noncomputable section

open Set TopologicalSpace MeasureTheory
open scoped Manifold

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Opens ℂ} {a : ℂ}

omit [NormedSpace ℝ F] in
/-- A coefficient continuous on `U` is continuous along the segment from the centre `a` to a point
of `U`. -/
private theorem continuousOn_comp_lineMap (hU : StarConvex ℝ a (U : Set ℂ)) {G : ℂ → F}
    (hG : ContinuousOn G U) (p : U) :
    ContinuousOn (fun t : ℝ ↦ G (a + t • ((p : ℂ) - a))) (Icc 0 1) :=
  hG.comp (by fun_prop : Continuous fun t : ℝ ↦ a + t • ((p : ℂ) - a)).continuousOn
    fun _ (ht : _ ∈ Icc (0 : ℝ) 1) ↦ hU.add_smul_sub_mem p.property ht.1 ht.2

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
    · rw [Subsingleton.elim i 0]
      rfl
    · rw [hω x]
      rfl
  -- Evaluation on the empty family identifies alternating maps of degree zero with `F`.
  let e := (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ ℂ F (ι := Fin 0)).toContinuousLinearEquiv
  have hint (t : ℝ) : t ^ 0 • (ω₀ (AffineMap.lineMap a (p : ℂ) t)).curryLeft ((p : ℂ) - a) =
      e (((p : ℂ) - a).re • P (a + t • ((p : ℂ) - a)) +
        ((p : ℂ) - a).im • Q (a + t • ((p : ℂ) - a))) := by
    ext v
    simp [e, ω₀, AffineMap.lineMap_apply_module', add_comm]
    module
  change @Eq (ℂ [⋀^Fin 0]→L[ℝ] F) _ _
  rw [homotopyOperator_mpullback_opensContraction hU h₀ p, poincareHomotopy_apply,
    RoughForm.ofFunction_apply_eq_constOfIsEmpty]
  simp_rw [hint]
  rw [ContinuousLinearEquiv.intervalIntegral_comp_comm]
  -- Both sides are `e` applied to an element of `F`; the integral splits along `P` and `Q`.
  refine (congrArg e ?_ : _ = e (planarRadialPrimitive P Q a p))
  rw [intervalIntegral.integral_add (f := fun t : ℝ ↦ ((p : ℂ) - a).re • P (a + t • ((p : ℂ) - a)))
    (g := fun t : ℝ ↦ ((p : ℂ) - a).im • Q (a + t • ((p : ℂ) - a)))
    (((continuousOn_comp_lineMap hU hP p).intervalIntegrable_of_Icc zero_le_one).smul _)
    (((continuousOn_comp_lineMap hU hQ p).intervalIntegrable_of_Icc zero_le_one).smul _),
    intervalIntegral.integral_smul,
    intervalIntegral.integral_smul, planarRadialPrimitive_def]

/-- The coefficients of a one-form `P dx + Q dy` whose flat covector field is continuous on `U`
are continuous on `U`. -/
private theorem continuousOn_coeff_of_continuous {P Q : ℂ → F} {η : U → ℂ →L[ℝ] F}
    (hη : Continuous η)
    (h : ∀ z : U, η z = Complex.reCLM.smulRight (P z) + Complex.imCLM.smulRight (Q z)) :
    ContinuousOn P U ∧ ContinuousOn Q U := by
  -- `P` and `Q` are read off on `U` by evaluating `η` at `1` and at `i`.
  refine ⟨continuousOn_iff_continuous_domRestrict.2
    ((hη.clm_apply (continuous_const : Continuous fun _ : U ↦ (1 : ℂ))).congr fun z ↦ ?_),
    continuousOn_iff_continuous_domRestrict.2
      ((hη.clm_apply (continuous_const : Continuous fun _ : U ↦ Complex.I)).congr fun z ↦ ?_)⟩ <;>
    simp [h z]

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
  obtain ⟨hP, hQ⟩ := continuousOn_coeff_of_continuous hω₁.continuous_flatOneFormEquiv hω
  rw [← homotopyOperator_mpullback_opensContraction_eq_planarRadialPrimitive hU hP hQ hω]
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
          rfl
      _ = t • ((((p : ℂ) - a).re * (v 0).im - (v 0).re * ((p : ℂ) - a).im) •
            A (a + t • ((p : ℂ) - a))) :=
          congrArg (fun r : ℝ ↦ t • r • A (a + t • ((p : ℂ) - a)))
            (SmoothForm.complexDx_wedge_complexDy_apply (0 : ℂ) ((p : ℂ) - a) (v 0))
      _ = _ := by
          simp [e, L]
          module
  have hcont : ContinuousOn (fun t : ℝ ↦ t • A (a + t • ((p : ℂ) - a))) (Icc 0 1) :=
    continuousOn_id.smul (continuousOn_comp_lineMap hU hA p)
  refine ContinuousLinearMap.ext fun w ↦ ?_
  rw [RoughForm.flatOneFormEquiv_apply, homotopyOperator_mpullback_opensContraction hU h₀ p,
    poincareHomotopy_apply]
  simp_rw [hint]
  rw [ContinuousLinearEquiv.intervalIntegral_comp_comm,
    ContinuousLinearMap.intervalIntegral_comp_comm _ (hcont.intervalIntegrable_of_Icc zero_le_one)]
  refine (ContinuousAlternatingMap.ofSubsingleton_apply_apply (R := ℝ) (M := ℂ) (N := F)
    (i := (0 : Fin 1)) _ _).trans ?_
  simp [L]
  module

end TauCeti
