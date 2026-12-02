/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection
public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Curvature
import TauCeti.Geometry.Lie.Adjoint.Infinitesimal
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Flow
import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv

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
the Lie derivative `L_{ξ♯} A = -ad ξ ∘ A`, as the derivative of the adjoint action along the
exponential line is the bracket (`TauCeti.Lie.hasDerivAt_tangentAd_mulInvariantExp_smul_apply_zero`)
and the Lie derivative is the velocity of pulled-back forms
(`TauCeti.hasDerivAt_mpullback_of_eq_id`). Since `A (ξ♯) = ξ` is constant, Cartan's formula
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

* `TauCeti.PrincipalBundle.skew_of_eq_lie`,
  `TauCeti.PrincipalBundle.adjointContinuousLinearMap_apply_apply`: the bracket of the Lie algebra,
  read as a continuous bilinear map `β`, is skew-symmetric and preserved by `Ad(g)`.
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

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### The bracket as a bilinear map -/

section Bracket

variable {G EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G] {β : EG →L[ℝ] EG →L[ℝ] EG}

/-- A bilinear map which is the bracket of the Lie algebra is skew-symmetric. -/
theorem skew_of_eq_lie (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (a b : GroupLieAlgebra IG G) : β a b = -β b a :=
  (hβ a b).trans ((lie_skew a b).symm.trans (congrArg Neg.neg (hβ b a).symm))

/-- `Ad(g)` preserves the bracket of the Lie algebra, read as the bilinear map `β`. -/
theorem adjointContinuousLinearMap_apply_apply
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (g : G) (a b : EG) :
    Lie.adjointContinuousLinearMap (I := IG) g (β a b) =
      β (Lie.adjointContinuousLinearMap (I := IG) g a)
        (Lie.adjointContinuousLinearMap (I := IG) g b) :=
  (congrArg _ (hβ a b)).trans ((Lie.adjointContinuousLinearMap_lie (I := IG) g a b).trans
    (hβ _ _).symm)

end Bracket

end TauCeti.PrincipalBundle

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
  exact (mapCoeff_gaugeCurvature β β _ (adjointContinuousLinearMap_apply_apply hβ g⁻¹) A).symm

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
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  have : BoundarylessManifold IG G := ContMDiffMul.boundarylessManifold
  -- The flow of `ξ♯`: right translation by `exp (u ξ)`.
  set ψ : ℝ → ManifoldTotalSpace G P → ManifoldTotalSpace G P :=
    fun u y ↦ op (mulInvariantExp (u • ξ)) • y with hψ
  have hid : ∀ y, ψ 0 y = y := fun y ↦ by
    simp only [hψ, zero_smul, mulInvariantExp_zero, op_one, one_smul]
  have hsmooth : ContMDiff (𝓘(ℝ, ℝ).prod (IB.prod IG)) (IB.prod IG) ∞
      (fun p : ℝ × ManifoldTotalSpace G P ↦ ψ p.1 p.2) :=
    contMDiff_op_smul.comp (contMDiff_snd.prodMk
      ((contMDiff_mulInvariantExp_smul (I := IG) (G := G) ξ).comp contMDiff_fst))
  -- The velocity of the pulled-back forms at `u = 0` is the Lie derivative `L_{ξ♯} A`.
  have hderiv := hasDerivAt_mpullback_of_eq_id (ψ := ψ)
    (V := rightFundamentalVectorField (IB.prod IG) ξ) (t := 0) x
    (Filter.Eventually.of_forall hid) (hsmooth.of_le (by simp) _)
    (Filter.Eventually.of_forall fun y ↦
      isMIntegralCurve_op_mulInvariantExp_smul (IB := IB) ξ y 0)
    (A.mdifferentiableAt x)
  have heval := ((ContinuousAlternatingMap.apply ℝ (TangentSpace (IB.prod IG) x) EG
    ![w]).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hderiv)
  -- Cartan's formula: `L_{ξ♯} A (w) = dA (ξ♯, w)`, as `A (ξ♯) = ξ` is constant.
  have hV : MDifferentiableAt (IB.prod IG) (IB.prod IG).tangent
      (fun y ↦ (rightFundamentalVectorField (IB.prod IG) ξ y :
        TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) x :=
    ((contMDiff_rightFundamentalVectorField (n := ∞) (m := 1) (by simp) ξ) x).mdifferentiableAt
      one_ne_zero
  have hcartan := mlieDerivForm_apply_eq_mextDeriv_add (φ := A.val) (f := fun _ ↦ ξ)
    (fun y ↦ hA.apply_rightFundamentalVectorField y ξ) (A.mdifferentiableAt x) hV w
  rw [mvfderiv_const (I := IB.prod IG) (F := EG) ξ, zero_apply, add_zero] at hcartan
  -- The pulled-back forms are `Ad (exp (-u ξ)) ∘ A`, with velocity `ad (-ξ) ∘ A` at `u = 0`.
  have had := Lie.hasDerivAt_tangentAd_mulInvariantExp_smul_apply_zero (I := IG) (G := G) (-ξ)
    (A.val x ![w])
  have hpull (u : ℝ) : mpullback (F := EG) (k := 1) (IB.prod IG) (IB.prod IG) (ψ u) A.val x ![w] =
        Lie.tangentAd (I := IG) (mulInvariantExp (I := IG) (G := G) (u • -ξ)) (A.val x ![w]) := by
    rw [mpullback_apply_one, hψ, hA.apply_mfderiv_op_smul, smul_neg, mulInvariantExp_neg]
    exact (Lie.tangentAd_apply _ _).symm
  -- Both derivatives at `u = 0` are taken of the same function, after evaluation at `w`.
  have key := heval.unique (had.congr_of_eventuallyEq (Filter.Eventually.of_forall hpull))
  rw [← hcartan]
  exact key.trans ((LieAlgebra.ad_apply ℝ (GroupLieAlgebra IG G) _ _).trans
    ((neg_lie _ _).trans (congrArg Neg.neg (hβ _ _).symm)))

/-! ### Horizontality -/

/-- **The curvature of a connection form is horizontal.** It vanishes as soon as its first argument
is vertical: `F_A (ξ♯, w) = dA (ξ♯, w) + [ξ, A w] = 0`. -/
theorem gaugeCurvature_apply_rightFundamentalVectorField_eq_zero [IB.Boundaryless] [IG.Boundaryless]
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (x : ManifoldTotalSpace G P) (ξ : GroupLieAlgebra IG G) (w : TangentSpace (IB.prod IG) x) :
    (gaugeCurvature β A).val x ![rightFundamentalVectorField (IB.prod IG) ξ x, w] = 0 := by
  rw [gaugeCurvature_val β (skew_of_eq_lie hβ) A x,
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
  have hF := gaugeCurvature_val β (skew_of_eq_lie hβ) A x vh wh
  rw [hA.apply_sub_rightFundamentalVectorField_eq_zero x v,
    hA.apply_sub_rightFundamentalVectorField_eq_zero x w, map_zero, add_zero] at hF
  -- Removing the vertical parts does not change the curvature, which is horizontal.
  exact ((gaugeCurvature_apply_sub_rightFundamentalVectorField_right hβ hA x _ vh w).trans
    (gaugeCurvature_apply_sub_rightFundamentalVectorField hβ hA x _ v w)).symm.trans hF

end Horizontality

end TauCeti.PrincipalBundle.IsConnectionForm
