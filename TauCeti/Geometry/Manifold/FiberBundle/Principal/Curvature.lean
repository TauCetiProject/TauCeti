/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection
public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Curvature
import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv
import TauCeti.Geometry.Manifold.FiberBundle.Principal.InfinitesimalEquivariance

/-!
# The curvature of a principal connection is horizontal and equivariant

Let `A` be a connection form on a smooth principal `G`-bundle `P → B`
(`TauCeti.PrincipalBundle.IsConnectionForm`), a one-form on the charted total space with values in
the Lie algebra `𝔤` of `G`. Its curvature is the `𝔤`-valued two-form

`F_A = dA + ½ [A ∧ A]`, so `F_A (v, w) = dA (v, w) + [A v, A w]`

(`TauCeti.gaugeCurvature`, with the bracket of `𝔤` read as a continuous bilinear map `β`). This
file proves the two properties which make `F_A` a tensorial form of type `Ad`, as its descent to
a two-form on `B` with values in the adjoint bundle requires.

**Infinitesimal equivariance.** The flow of the fundamental vector field `ξ♯` is right translation
by `exp (t ξ)`, which pulls `A` back to `Ad (exp (-t ξ)) ∘ A`. Differentiating at `t = 0` computes
the Lie derivative `L_{ξ♯} A = -ad ξ ∘ A`
(`TauCeti.PrincipalBundle.mlieDerivForm_rightFundamentalVectorField_apply`). Since
`A (ξ♯) = ξ` is constant, Cartan's formula
`L_{ξ♯} A = ι_{ξ♯} dA + d (A (ξ♯))` reduces this to

`dA (ξ♯, w) = -[ξ, A w]`

(`TauCeti.PrincipalBundle.IsConnectionForm.mextDeriv_apply_rightFundamentalVectorField`).

**Horizontality.** The bracket term contributes `[A ξ♯, A w] = [ξ, A w]`, which cancels the
previous one, so the curvature vanishes as soon as one of its arguments is vertical,
`F_A (ξ♯, w) = 0`
(`IsConnectionForm.gaugeCurvature_apply_rightFundamentalVectorField_eq_zero`).
The vertical vectors are the values of fundamental vector fields, so `F_A` vanishes whenever one of
its arguments lies in the kernel of the derivative of the projection
(`TauCeti.PrincipalBundle.IsConnectionForm.gaugeCurvature_apply_eq_zero_of_mfderiv_proj_eq_zero`),
the hypothesis on vertical vectors of `TauCeti.RoughForm.isBasic_of_mpullback_eq`. As
every tangent vector `v` is the sum of its horizontal part `v - (A v)♯`, on which `A` vanishes, and
of the vertical vector `(A v)♯`, the curvature is the exterior derivative of `A` evaluated on
horizontal parts,

`F_A (v, w) = dA (v - (A v)♯, w - (A w)♯)`,

the structure equation `Ω = dω ∘ h` of Kobayashi–Nomizu
(`TauCeti.PrincipalBundle.IsConnectionForm.gaugeCurvature_apply_eq_mextDeriv_sub`).

**Equivariance.** Pullback commutes with the curvature (`TauCeti.mpullback_gaugeCurvature`), and so
does every coefficient map preserving brackets (`TauCeti.mapCoeff_gaugeCurvature`), such as
`Ad (g⁻¹)`. So the equivariance `R_g^* A = Ad (g⁻¹) ∘ A` of a connection form passes to its
curvature, `R_g^* F_A = Ad (g⁻¹) ∘ F_A`
(`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_op_smul_gaugeCurvature`).

The flow argument needs boundaryless models for the base and the group, as do the bases of
principal bundles considered here.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.mextDeriv_apply_rightFundamentalVectorField`:
  `dA (ξ♯, w) = -[ξ, A w]`.
* `IsConnectionForm.gaugeCurvature_apply_rightFundamentalVectorField_eq_zero`,
  `IsConnectionForm.gaugeCurvature_apply_rightFundamentalVectorField_right_eq_zero`:
  the curvature vanishes on fundamental vector fields.
* `IsConnectionForm.gaugeCurvature_apply_sub_rightFundamentalVectorField`,
  `IsConnectionForm.gaugeCurvature_apply_sub_rightFundamentalVectorField_right`:
  subtracting a fundamental vector field from an argument does not change the curvature.
* `TauCeti.PrincipalBundle.IsConnectionForm.gaugeCurvature_apply_eq_zero_of_mfderiv_proj_eq_zero`:
  the curvature vanishes when one of its arguments is in the kernel of the derivative of the
  projection.
* `TauCeti.PrincipalBundle.IsConnectionForm.gaugeCurvature_apply_eq_mextDeriv_sub`: the structure
  equation `F_A (v, w) = dA (v - (A v)♯, w - (A w)♯)`.
* `TauCeti.PrincipalBundle.IsConnectionForm.mpullback_op_smul_gaugeCurvature`:
  `R_g^* F_A = Ad (g⁻¹) ∘ F_A`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §5, Theorem 5.2 (the structure equation) and the remarks preceding it.
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  §11.2 (curvature of principal connections).
* D. S. Freed, *Classical Chern–Simons theory, Part 1*, Adv. Math. 113 (1995), equations
  (1.13)–(1.15).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite Set
open scoped ContDiff Manifold Topology

namespace TauCeti.PrincipalBundle.IsConnectionForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} {β : EG →L[ℝ] EG →L[ℝ] EG}

/-! ### Equivariance -/

section Equivariance

variable [CompleteSpace EG]

/-- **The curvature of a connection form is equivariant**: right translation by `g` pulls it back
to its image under `Ad (g⁻¹)`, `R_g^* F_A = Ad (g⁻¹) ∘ F_A`. -/
theorem mpullback_op_smul_gaugeCurvature (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hA : IsConnectionForm A) (g : G) :
    SmoothForm.mpullback (fun x : ManifoldTotalSpace G P ↦ op g • x) (contMDiff_const_smul (op g))
        (gaugeCurvature β A) =
      SmoothForm.mapCoeff (F := EG) (G := EG) (Lie.adjointContinuousLinearMap (I := IG) g⁻¹)
        (gaugeCurvature β A) := by
  rw [mpullback_gaugeCurvature, hA.mpullback_op_smul]
  exact (mapCoeff_gaugeCurvature β β _
    (Lie.adjointContinuousLinearMap_apply_of_eq_lie hβ g⁻¹) A).symm

end Equivariance

section Horizontality

variable [FiniteDimensional ℝ EG]

/-! ### Infinitesimal equivariance -/

/-- **Infinitesimal equivariance of a connection form.** The exterior derivative of a connection
form `A` on a fundamental vector field `ξ♯` and any tangent vector `w` is
`dA (ξ♯, w) = -[ξ, A w]`. This is the derivative at `t = 0` of the equivariance
`R_{exp (t ξ)}^* A = Ad (exp (-t ξ)) ∘ A`, through Cartan's formula for the Lie derivative
`L_{ξ♯} A`. -/
theorem mextDeriv_apply_rightFundamentalVectorField [IB.Boundaryless] [IG.Boundaryless]
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (x : ManifoldTotalSpace G P) (ξ : GroupLieAlgebra IG G) (w : TangentSpace (IB.prod IG) x) :
    mextDeriv A.val x ![rightFundamentalVectorField (IB.prod IG) ξ x, w] =
      -β ξ (A.val x ![w]) := by
  -- Equivariance of `A` on families of one vector.
  have hequiv (g : G) (y : ManifoldTotalSpace G P) (v : Fin 1 → TangentSpace (IB.prod IG) y) :
      A.val (op g • y) (fun i ↦ mfderiv (IB.prod IG) (IB.prod IG) (fun z ↦ op g • z) y (v i)) =
        Lie.adjointContinuousLinearMap (I := IG) g⁻¹ (A.val y v) := by
    have hv : v = ![v 0] := funext (Fin.forall_fin_one.2 rfl)
    have hdv : (fun i ↦ mfderiv (IB.prod IG) (IB.prod IG) (fun z ↦ op g • z) y (v i)) =
        ![mfderiv (IB.prod IG) (IB.prod IG) (fun z ↦ op g • z) y (v 0)] :=
      funext (Fin.forall_fin_one.2 rfl)
    exact (congrArg (A.val (op g • y)) hdv).trans ((hA.apply_mfderiv_op_smul g y (v 0)).trans
      (congrArg (fun w ↦ Lie.adjointContinuousLinearMap (I := IG) g⁻¹ (A.val y w)) hv.symm))
  -- Cartan's formula: `L_{ξ♯} A (w) = dA (ξ♯, w)`, as `A (ξ♯) = ξ` is constant.
  have hV : MDifferentiableAt (IB.prod IG) (IB.prod IG).tangent
      (fun y ↦ (rightFundamentalVectorField (IB.prod IG) ξ y :
        TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) x :=
    ((contMDiff_rightFundamentalVectorField (n := ∞) (m := 1) (by simp) ξ) x).mdifferentiableAt
      one_ne_zero
  have hcartan := mlieDerivForm_apply_eq_mextDeriv_add (φ := A.val) (f := fun _ ↦ ξ)
    (fun y ↦ hA.apply_rightFundamentalVectorField y ξ) (A.mdifferentiableAt x) hV w
  rw [mvfderiv_const (I := IB.prod IG) (F := EG) ξ, zero_apply, add_zero] at hcartan
  rw [← hcartan]
  exact mlieDerivForm_rightFundamentalVectorField_apply hβ hequiv x ξ ![w]

/-! ### Horizontality -/

/-- **The curvature of a connection form is horizontal.** It vanishes as soon as its first argument
is vertical: `F_A (ξ♯, w) = dA (ξ♯, w) + [ξ, A w] = 0`. -/
theorem gaugeCurvature_apply_rightFundamentalVectorField_eq_zero [IB.Boundaryless] [IG.Boundaryless]
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (x : ManifoldTotalSpace G P) (ξ : GroupLieAlgebra IG G) (w : TangentSpace (IB.prod IG) x) :
    (gaugeCurvature β A).val x ![rightFundamentalVectorField (IB.prod IG) ξ x, w] = 0 := by
  rw [gaugeCurvature_val β (Lie.skew_of_eq_lie hβ) A x,
    hA.mextDeriv_apply_rightFundamentalVectorField hβ, hA.apply_rightFundamentalVectorField,
    neg_add_cancel]

/-- **The curvature of a connection form is horizontal.** It vanishes as soon as its second
argument is vertical, `F_A (w, ξ♯) = 0`. -/
theorem gaugeCurvature_apply_rightFundamentalVectorField_right_eq_zero [IB.Boundaryless]
    [IG.Boundaryless] (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hA : IsConnectionForm A) (x : ManifoldTotalSpace G P) (ξ : GroupLieAlgebra IG G)
    (w : TangentSpace (IB.prod IG) x) :
    (gaugeCurvature β A).val x ![w, rightFundamentalVectorField (IB.prod IG) ξ x] = 0 := by
  rw [ContinuousAlternatingMap.apply_vecCons_swap,
    gaugeCurvature_apply_rightFundamentalVectorField_eq_zero hβ hA, neg_zero]

/-- **The curvature of a connection form is horizontal**: it vanishes as soon as one of its
arguments is vertical, that is, lies in the kernel of the derivative of the bundle projection. -/
theorem gaugeCurvature_apply_eq_zero_of_mfderiv_proj_eq_zero [IB.Boundaryless] [IG.Boundaryless]
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    {x : ManifoldTotalSpace G P} (v : Fin 2 → TangentSpace (IB.prod IG) x) {j : Fin 2}
    (hj : mfderiv (IB.prod IG) IB (ManifoldTotalSpace.proj G P) x (v j) = 0) :
    (gaugeCurvature β A).val x v = 0 := by
  -- The vertical vector `v j` is the value of a fundamental vector field.
  obtain ⟨ξ, hξ⟩ := (range_rightFundamentalLinearMap_eq_ker_mfderiv_proj x).ge hj
  rw [rightFundamentalLinearMap_apply] at hξ
  have hv : v = ![v 0, v 1] := by
    ext i
    fin_cases i <;> simp
  rw [hv]
  obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · rw [← hξ]
    exact gaugeCurvature_apply_rightFundamentalVectorField_eq_zero hβ hA x ξ (v 1)
  · rw [← hξ]
    exact gaugeCurvature_apply_rightFundamentalVectorField_right_eq_zero hβ hA x ξ (v 0)

/-- Subtracting a vertical vector `ξ♯` from the first argument does not change the curvature of a
connection form, `F_A (v - ξ♯, w) = F_A (v, w)`, as the curvature is horizontal. -/
theorem gaugeCurvature_apply_sub_rightFundamentalVectorField [IB.Boundaryless] [IG.Boundaryless]
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (x : ManifoldTotalSpace G P) (ξ : GroupLieAlgebra IG G) (v w : TangentSpace (IB.prod IG) x) :
    (gaugeCurvature β A).val x ![v - rightFundamentalVectorField (IB.prod IG) ξ x, w] =
      (gaugeCurvature β A).val x ![v, w] := by
  rw [ContinuousAlternatingMap.map_vecCons_sub,
    gaugeCurvature_apply_rightFundamentalVectorField_eq_zero hβ hA, sub_zero]

/-- Subtracting a vertical vector `ξ♯` from the second argument does not change the curvature of a
connection form, `F_A (v, w - ξ♯) = F_A (v, w)`, as the curvature is horizontal. -/
theorem gaugeCurvature_apply_sub_rightFundamentalVectorField_right [IB.Boundaryless]
    [IG.Boundaryless] (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hA : IsConnectionForm A) (x : ManifoldTotalSpace G P) (ξ : GroupLieAlgebra IG G)
    (v w : TangentSpace (IB.prod IG) x) :
    (gaugeCurvature β A).val x ![v, w - rightFundamentalVectorField (IB.prod IG) ξ x] =
      (gaugeCurvature β A).val x ![v, w] := by
  rw [ContinuousAlternatingMap.apply_vecCons_swap,
    gaugeCurvature_apply_sub_rightFundamentalVectorField hβ hA,
    ← ContinuousAlternatingMap.apply_vecCons_swap]

/-- **The structure equation.** The curvature of a connection form `A` is the exterior derivative
of `A` evaluated on the horizontal parts of its arguments:
`F_A (v, w) = dA (v - (A v)♯, w - (A w)♯)`. -/
theorem gaugeCurvature_apply_eq_mextDeriv_sub [IB.Boundaryless] [IG.Boundaryless]
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (x : ManifoldTotalSpace G P) (v w : TangentSpace (IB.prod IG) x) :
    (gaugeCurvature β A).val x ![v, w] =
      mextDeriv A.val x
        ![v - rightFundamentalVectorField (I := IG) (G := G) (IB.prod IG) (A.val x ![v]) x,
          w - rightFundamentalVectorField (I := IG) (G := G) (IB.prod IG) (A.val x ![w]) x] := by
  set vh := v - rightFundamentalVectorField (I := IG) (G := G) (IB.prod IG) (A.val x ![v]) x
  set wh := w - rightFundamentalVectorField (I := IG) (G := G) (IB.prod IG) (A.val x ![w]) x
  -- On the horizontal parts, on which `A` vanishes, the bracket term of the curvature vanishes.
  have hF := gaugeCurvature_val β (Lie.skew_of_eq_lie hβ) A x vh wh
  rw [hA.apply_sub_rightFundamentalVectorField_eq_zero x v,
    hA.apply_sub_rightFundamentalVectorField_eq_zero x w, map_zero, add_zero] at hF
  -- Removing the vertical parts does not change the curvature, which is horizontal.
  exact ((gaugeCurvature_apply_sub_rightFundamentalVectorField_right hβ hA x _ vh w).trans
    (gaugeCurvature_apply_sub_rightFundamentalVectorField hβ hA x _ v w)).symm.trans hF

end Horizontality

end TauCeti.PrincipalBundle.IsConnectionForm
