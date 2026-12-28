/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Basic
public import TauCeti.Geometry.Manifold.Algebra.Pi
public import TauCeti.Geometry.Manifold.RegularValue.Rank
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.PresentedGroup
import TauCeti.Geometry.Manifold.MFDeriv.Pi
import TauCeti.LinearAlgebra.LinearMap.Range

/-!
# The derivative of a word map on a Lie group is its Fox map

Let `G` be a Lie group with Lie algebra `𝔤` and let `w` be a word in the free group on a finite set
`ι`. Substituting elements of `G` for the letters gives the *word map* `G^ι → G`,
`x ↦ w(x) = FreeGroup.lift x w`, which is smooth (`FreeGroup.contMDiff_lift_apply`). This file
computes its derivative. Identify the tangent spaces of `G` with `𝔤` by right translation. Then the
derivative at `x` is the Fox map of `w` for the representation `Ad ∘ x` of the free group on `𝔤`:

`dw_x (v_i x_i)_i = (∑_i Ad(∂w/∂i (x)) v_i) w(x)`

(`TauCeti.Lie.mfderiv_lift_apply_mulRightInvariantVectorField`), where the `∂w/∂i` are Fox's free
derivatives and `Representation.foxMap` is their sum. Both sides obey the same product rule: for
maps `f` and `h` into `G`, the right-translated derivative of `f h` is that of `f` plus `Ad(f)`
applied to that of `h` (`TauCeti.Lie.mulRightInvariantVectorFieldEquiv_symm_mfderiv_mul`).

Consequently the rank of the word map at `x` is the rank of the Fox map
(`TauCeti.Lie.mfderivRank_lift_apply`). For the relators of a presented group `Γ` the kernels of the
Fox maps are the one-cocycles of `Γ`, so this is the calculation behind Weil's identification of the
tangent space of `Hom(Γ, G)` with `Z¹(Γ; 𝔤_Ad ρ)`.

## Main results

* `TauCeti.Lie.mulRightInvariantVectorFieldEquiv_symm_mfderiv_mul`: the product rule for
  right-translated derivatives.
* `TauCeti.Lie.mulRightInvariantVectorFieldEquiv_symm_mfderiv_inv`: the right-translated derivative
  of an inverse.
* `TauCeti.Lie.mulRightInvariantVectorFieldEquiv_symm_mfderiv_lift_apply`,
  `TauCeti.Lie.mfderiv_lift_apply_mulRightInvariantVectorField`: the derivative of a word map.
* `TauCeti.Lie.mfderiv_lift_apply_eq_zero_iff`: the kernel of the derivative of a word map.
* `TauCeti.Lie.mfderivRank_lift_apply`: the rank of a word map.

## References

* A. Weil, *Remarks on the cohomology of groups*, Annals of Mathematics 80 (1964), 149–157.
* W. M. Goldman, *The symplectic nature of fundamental groups of surfaces*, Advances in
  Mathematics 54 (1984), 200–225, §§1.2 and 3 (the differential of a word map in terms of Fox
  derivatives).
* R. H. Fox, *Free differential calculus. I. Derivation in the free group ring*, Annals of
  Mathematics 57 (1953), 547–560.
-/

public section

noncomputable section

open Module Representation
open scoped Manifold ContDiff

universe u

namespace TauCeti.Lie

section Product

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I 1 G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners 𝕜 F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] {f h : M → G} {x : M}

/-- **The product rule for right-translated derivatives.** Write `δf = df · f⁻¹` for the derivative
of a map `f : M → G` translated back to the Lie algebra from the right. Then
`δ(f h) = δf + Ad(f) δh`. -/
theorem mulRightInvariantVectorFieldEquiv_symm_mfderiv_mul (hf : MDifferentiableAt J I f x)
    (hh : MDifferentiableAt J I h x) (v : TangentSpace J x) :
    (mulRightInvariantVectorFieldEquiv I (f x * h x)).symm
        (mfderiv J I (fun y ↦ f y * h y) x v) =
      (mulRightInvariantVectorFieldEquiv I (f x)).symm (mfderiv J I f x v) +
        adjointContinuousLinearMap (I := I) (f x)
          ((mulRightInvariantVectorFieldEquiv I (h x)).symm (mfderiv J I h x v)) := by
  obtain ⟨X, hX⟩ := (mulRightInvariantVectorFieldEquiv I (f x)).surjective (mfderiv J I f x v)
  obtain ⟨Y, hY⟩ := (mulRightInvariantVectorFieldEquiv I (h x)).surjective (mfderiv J I h x v)
  have hmul : MDifferentiableAt (I.prod I) I (fun q : G × G ↦ q.1 * q.2) (f x, h x) :=
    (contMDiff_mul I 1).mdifferentiableAt one_ne_zero
  have key : mfderiv J I (fun y ↦ f y * h y) x v =
      mulRightInvariantVectorFieldEquiv I (f x * h x)
        (X + adjointContinuousLinearMap (I := I) (f x) Y) := by
    have hcomp := mfderiv_comp_apply x (g := fun q : G × G ↦ q.1 * q.2)
      (f := fun y ↦ (f y, h y)) hmul (hf.prodMk hh) v
    refine hcomp.trans ?_
    rw [mfderiv_prodMk hf hh, mfderiv_prod_eq_add_apply hmul, map_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine (congrArg (mfderiv I I (· * h x) (f x)) hX.symm).trans ?_
      rw [mulRightInvariantVectorFieldEquiv_apply, mulRightInvariantVectorFieldEquiv_apply,
        mfderiv_mul_right_mulRightInvariantVectorField]
    · refine (congrArg (mfderiv I I (f x * ·) (h x)) hY.symm).trans ?_
      rw [mulRightInvariantVectorFieldEquiv_apply, mulRightInvariantVectorFieldEquiv_apply,
        mfderiv_mul_left_mulRightInvariantVectorField]
  rw [key, ← hX, ← hY]
  simp only [ContinuousLinearEquiv.symm_apply_apply]

/-- **The right-translated derivative of an inverse**: with `δf = df · f⁻¹`,
`δ(f⁻¹) = -Ad(f⁻¹) δf`. -/
theorem mulRightInvariantVectorFieldEquiv_symm_mfderiv_inv (hf : MDifferentiableAt J I f x)
    (v : TangentSpace J x) :
    (mulRightInvariantVectorFieldEquiv I (f x)⁻¹).symm (mfderiv J I (fun y ↦ (f y)⁻¹) x v) =
      -adjointContinuousLinearMap (I := I) (f x)⁻¹
        ((mulRightInvariantVectorFieldEquiv I (f x)).symm (mfderiv J I f x v)) := by
  have hinv : MDifferentiableAt J I (fun y ↦ (f y)⁻¹) x :=
    ((contMDiff_inv I 1).mdifferentiableAt one_ne_zero).comp x hf
  -- Differentiate `f⁻¹ f = 1` with the product rule.
  have h := mulRightInvariantVectorFieldEquiv_symm_mfderiv_mul hinv hf v
  have hconst : (fun y ↦ (f y)⁻¹ * f y) = fun _ ↦ (1 : G) := funext fun y ↦ inv_mul_cancel _
  rw [hconst, mfderiv_const] at h
  exact eq_neg_of_add_eq_zero_left (h.symm.trans (map_zero _))

end Product

section Word

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I 1 G]
  {ι : Type u} [Fintype ι]

/-- **The derivative of a word map is its Fox map**, for arbitrary tangent vectors: translated back
to the Lie algebra from the right, the derivative at `x` of `c ↦ w(c)` in the direction `v` is the
Fox map of `w` for `Ad ∘ x` at the right translates of the components of `v`. -/
theorem mulRightInvariantVectorFieldEquiv_symm_mfderiv_lift_apply (x : ι → G) (w : FreeGroup ι)
    (v : TangentSpace (ModelWithCorners.pi fun _ : ι ↦ I) x) :
    (mulRightInvariantVectorFieldEquiv I (FreeGroup.lift x w)).symm
        (mfderiv (ModelWithCorners.pi fun _ : ι ↦ I) I (fun c : ι → G ↦ FreeGroup.lift c w) x v) =
      foxMap ((adjointRepresentation 𝕜 I G).comp (FreeGroup.lift x)) w
        fun i ↦ (mulRightInvariantVectorFieldEquiv I (x i)).symm (v i) := by
  have hd (w : FreeGroup ι) : MDifferentiableAt (ModelWithCorners.pi fun _ : ι ↦ I) I
      (fun c : ι → G ↦ FreeGroup.lift c w) x :=
    (FreeGroup.contMDiff_lift_apply (n := 1) w).mdifferentiableAt one_ne_zero
  induction w with
  | one =>
    have h : (fun c : ι → G ↦ FreeGroup.lift c (1 : FreeGroup ι)) = fun _ ↦ 1 :=
      funext fun c ↦ map_one _
    rw [h, mfderiv_const, foxMap_one]
    -- Both derivatives are zero maps, applied to `v` and to its right translate.
    exact map_zero _
  | of i =>
    have h : (fun c : ι → G ↦ FreeGroup.lift c (FreeGroup.of i)) = fun c ↦ c i :=
      funext fun c ↦ FreeGroup.lift_apply_of
    rw [h, mfderiv_apply, foxMap_of, FreeGroup.lift_apply_of]
    -- Both sides are the right translate of the component `v i`: the projections of the product
    -- tangent space and of the module `ι → 𝔤` are evaluation at `i` by definition.
    rfl
  | inv_of i hi =>
    have h : (fun c : ι → G ↦ FreeGroup.lift c (FreeGroup.of i)⁻¹) =
        fun c ↦ (FreeGroup.lift c (FreeGroup.of i))⁻¹ := funext fun c ↦ map_inv _ _
    rw [h, foxMap_inv, ← hi, MonoidHom.comp_apply, adjointRepresentation_apply, map_inv]
    exact mulRightInvariantVectorFieldEquiv_symm_mfderiv_inv (hd _) v
  | mul w₁ w₂ h₁ h₂ =>
    have h : (fun c : ι → G ↦ FreeGroup.lift c (w₁ * w₂)) =
        fun c ↦ FreeGroup.lift c w₁ * FreeGroup.lift c w₂ := funext fun c ↦ map_mul _ _ _
    rw [h, foxMap_mul, ← h₁, ← h₂, MonoidHom.comp_apply, adjointRepresentation_apply, map_mul,
      add_comm]
    exact mulRightInvariantVectorFieldEquiv_symm_mfderiv_mul (hd _) (hd _) v

/-- **The derivative of a word map is its Fox map.** At `x : ι → G`, in the direction with
components `v_i x_i` for `v_i` in the Lie algebra, the derivative of `c ↦ w(c)` is
`(∂w · v) w(x)`, where `∂w` is the Fox map of `w` for the representation `Ad ∘ x`. -/
theorem mfderiv_lift_apply_mulRightInvariantVectorField (x : ι → G) (w : FreeGroup ι)
    (V : ι → GroupLieAlgebra I G) :
    mfderiv (ModelWithCorners.pi fun _ : ι ↦ I) I (fun c : ι → G ↦ FreeGroup.lift c w) x
        (fun i ↦ mulRightInvariantVectorField (V i) (x i)) =
      mulRightInvariantVectorField
        (foxMap ((adjointRepresentation 𝕜 I G).comp (FreeGroup.lift x)) w V)
        (FreeGroup.lift x w) := by
  rw [← mulRightInvariantVectorFieldEquiv_apply, ← ContinuousLinearEquiv.symm_apply_eq]
  refine (mulRightInvariantVectorFieldEquiv_symm_mfderiv_lift_apply x w _).trans
    (congrArg _ (funext fun i ↦ ?_))
  rw [← mulRightInvariantVectorFieldEquiv_apply, ContinuousLinearEquiv.symm_apply_apply]

/-- A tangent vector at `x` is in the kernel of the derivative of a word map exactly when its right
translate is in the kernel of the Fox map. -/
theorem mfderiv_lift_apply_eq_zero_iff (x : ι → G) (w : FreeGroup ι)
    (v : TangentSpace (ModelWithCorners.pi fun _ : ι ↦ I) x) :
    mfderiv (ModelWithCorners.pi fun _ : ι ↦ I) I (fun c : ι → G ↦ FreeGroup.lift c w) x v = 0 ↔
      foxMap ((adjointRepresentation 𝕜 I G).comp (FreeGroup.lift x)) w
        (fun i ↦ (mulRightInvariantVectorFieldEquiv I (x i)).symm (v i)) = 0 := by
  rw [← mulRightInvariantVectorFieldEquiv_symm_mfderiv_lift_apply]
  exact (map_eq_zero_iff _ (ContinuousLinearEquiv.injective _)).symm

/-- **The rank of a word map** at `x` is the rank of its Fox map for `Ad ∘ x`. -/
theorem mfderivRank_lift_apply (x : ι → G) (w : FreeGroup ι) :
    mfderivRank (ModelWithCorners.pi fun _ : ι ↦ I) I (fun c : ι → G ↦ FreeGroup.lift c w) x =
      finrank 𝕜
        (LinearMap.range (foxMap ((adjointRepresentation 𝕜 I G).comp (FreeGroup.lift x)) w)) := by
  let e : TangentSpace (ModelWithCorners.pi fun _ : ι ↦ I) x ≃ₗ[𝕜] (ι → GroupLieAlgebra I G) :=
    LinearEquiv.piCongrRight fun i ↦ (mulRightInvariantVectorFieldEquiv I (x i)).symm.toLinearEquiv
  rw [mfderivRank_def]
  exact (LinearMap.finrank_range_eq_of_comp_eq _
    (mulRightInvariantVectorFieldEquiv I (FreeGroup.lift x w)).symm.toLinearEquiv e.surjective
    (LinearMap.ext fun v ↦
      (mulRightInvariantVectorFieldEquiv_symm_mfderiv_lift_apply x w v).symm)).symm

end Word

end TauCeti.Lie
