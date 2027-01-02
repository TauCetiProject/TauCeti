/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.ConjAct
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

(`TauCeti.Lie.mfderiv_freeGroupLift_apply_mulRightInvariantVectorField`), where the `∂w/∂i` are
Fox's free derivatives and `Representation.foxMap` is their sum. Both sides obey the same product
rule: for maps `f` and `h` into `G`, the right-translated derivative of `f h` is that of `f` plus
`Ad(f)` applied to that of `h`
(`TauCeti.Lie.mulRightInvariantVectorFieldEquiv_symm_mfderiv_mul`).

Consequently the rank of the word map at `x` is the rank of the Fox map
(`TauCeti.Lie.mfderivRank_freeGroupLift_apply`). For the relators of a presented group `Γ` the
kernels of the Fox maps are the one-cocycles of `Γ`, so this is the calculation behind Weil's
identification of the tangent space of `Hom(Γ, G)` with `Z¹(Γ; 𝔤_Ad ρ)`.

The same product rule computes the derivative at `1` of the conjugation orbit map `k ↦ k a k⁻¹`: it
is `X ↦ X - Ad(a) X` (`TauCeti.Lie.mulRightInvariantVectorFieldEquiv_symm_mfderiv_conj`). Applied
to the values of a homomorphism `ρ`, this identifies infinitesimal conjugation of `ρ` with the
coboundaries of `Γ` with values in `𝔤_Ad ρ`.

## Main results

* `TauCeti.Lie.mulRightInvariantVectorFieldEquiv_symm_mfderiv_freeGroupLift_apply`,
  `TauCeti.Lie.mfderiv_freeGroupLift_apply_mulRightInvariantVectorField`: the derivative of a word
  map.
* `TauCeti.Lie.mfderiv_freeGroupLift_apply_eq_zero_iff`: the kernel of the derivative of a word map.
* `TauCeti.Lie.mfderivRank_freeGroupLift_apply`: the rank of a word map.
* `TauCeti.Lie.mulRightInvariantVectorFieldEquiv_symm_mfderiv_conj`: the derivative of the
  conjugation orbit map `k ↦ k a k⁻¹` at `1`, and
  `TauCeti.Lie.mulRightInvariantVectorFieldEquiv_symm_mfderiv_conjAct`: the same on `ConjAct G`,
  through the equivalence `TauCeti.Lie.conjActLieAlgebraEquiv` of its Lie algebra with that of `G`.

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

section Word

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I 1 G]
  {ι : Type u} [Fintype ι]

/-- **The derivative of a word map is its Fox map**, for arbitrary tangent vectors: translated back
to the Lie algebra from the right, the derivative at `x` of `c ↦ w(c)` in the direction `v` is the
Fox map of `w` for `Ad ∘ x` at the right translates of the components of `v`. -/
theorem mulRightInvariantVectorFieldEquiv_symm_mfderiv_freeGroupLift_apply (x : ι → G)
    (w : FreeGroup ι) (v : TangentSpace (ModelWithCorners.pi fun _ : ι ↦ I) x) :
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
theorem mfderiv_freeGroupLift_apply_mulRightInvariantVectorField (x : ι → G) (w : FreeGroup ι)
    (V : ι → GroupLieAlgebra I G) :
    mfderiv (ModelWithCorners.pi fun _ : ι ↦ I) I (fun c : ι → G ↦ FreeGroup.lift c w) x
        (fun i ↦ mulRightInvariantVectorField (V i) (x i)) =
      mulRightInvariantVectorField
        (foxMap ((adjointRepresentation 𝕜 I G).comp (FreeGroup.lift x)) w V)
        (FreeGroup.lift x w) := by
  rw [← mulRightInvariantVectorFieldEquiv_apply, ← ContinuousLinearEquiv.symm_apply_eq]
  refine (mulRightInvariantVectorFieldEquiv_symm_mfderiv_freeGroupLift_apply x w _).trans
    (congrArg _ (funext fun i ↦ ?_))
  rw [← mulRightInvariantVectorFieldEquiv_apply, ContinuousLinearEquiv.symm_apply_apply]

/-- A tangent vector at `x` is in the kernel of the derivative of a word map exactly when its right
translate is in the kernel of the Fox map. -/
theorem mfderiv_freeGroupLift_apply_eq_zero_iff (x : ι → G) (w : FreeGroup ι)
    (v : TangentSpace (ModelWithCorners.pi fun _ : ι ↦ I) x) :
    mfderiv (ModelWithCorners.pi fun _ : ι ↦ I) I (fun c : ι → G ↦ FreeGroup.lift c w) x v = 0 ↔
      foxMap ((adjointRepresentation 𝕜 I G).comp (FreeGroup.lift x)) w
        (fun i ↦ (mulRightInvariantVectorFieldEquiv I (x i)).symm (v i)) = 0 := by
  rw [← mulRightInvariantVectorFieldEquiv_symm_mfderiv_freeGroupLift_apply]
  exact (map_eq_zero_iff _ (ContinuousLinearEquiv.injective _)).symm

/-- **The rank of a word map** at `x` is the rank of its Fox map for `Ad ∘ x`. -/
theorem mfderivRank_freeGroupLift_apply (x : ι → G) (w : FreeGroup ι) :
    mfderivRank (ModelWithCorners.pi fun _ : ι ↦ I) I (fun c : ι → G ↦ FreeGroup.lift c w) x =
      finrank 𝕜
        (LinearMap.range (foxMap ((adjointRepresentation 𝕜 I G).comp (FreeGroup.lift x)) w)) := by
  let e : TangentSpace (ModelWithCorners.pi fun _ : ι ↦ I) x ≃ₗ[𝕜] (ι → GroupLieAlgebra I G) :=
    LinearEquiv.piCongrRight fun i ↦ (mulRightInvariantVectorFieldEquiv I (x i)).symm.toLinearEquiv
  rw [mfderivRank_def]
  exact (LinearMap.finrank_range_eq_of_comp_eq _
    (mulRightInvariantVectorFieldEquiv I (FreeGroup.lift x w)).symm.toLinearEquiv e.surjective
    (LinearMap.ext fun v ↦
      (mulRightInvariantVectorFieldEquiv_symm_mfderiv_freeGroupLift_apply x w v).symm)).symm

end Word

section Conjugation

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I 1 G]

/-- **The derivative of the conjugation orbit map**: translated back to the Lie algebra from the
right, the derivative at `1` of `k ↦ k a k⁻¹` is `X ↦ X - Ad(a) X`. -/
theorem mulRightInvariantVectorFieldEquiv_symm_mfderiv_conj (a : G) (X : GroupLieAlgebra I G) :
    (mulRightInvariantVectorFieldEquiv I a).symm (mfderiv I I (fun k : G ↦ k * a * k⁻¹) 1 X) =
      X - adjointContinuousLinearMap (I := I) a X := by
  -- The product rule computes the derivative at the base point `1 * a * 1⁻¹`, which is `a`.
  suffices key : ∀ b : G, b = 1 * a * 1⁻¹ → (mulRightInvariantVectorFieldEquiv I b).symm
      (mfderiv I I (fun k : G ↦ k * a * k⁻¹) 1 X) = X - adjointContinuousLinearMap (I := I) a X from
    key a (by rw [one_mul, inv_one, mul_one])
  rintro b rfl
  have h₁ : MDifferentiableAt I I (id : G → G) 1 := mdifferentiableAt_id
  have h₂ : MDifferentiableAt I I (fun k : G ↦ k * a) 1 :=
    (contMDiff_mul_right (I := I) (n := 1) (a := a)).mdifferentiableAt one_ne_zero
  have h₃ : MDifferentiableAt I I (fun k : G ↦ k⁻¹) 1 :=
    (contMDiff_inv I 1).mdifferentiableAt one_ne_zero
  have hinv := mulRightInvariantVectorFieldEquiv_symm_mfderiv_inv h₁ X
  simp only [id_eq, mfderiv_id, ContinuousLinearMap.id_apply] at hinv
  refine (mulRightInvariantVectorFieldEquiv_symm_mfderiv_mul h₂ h₃ X).trans ?_
  rw [mulRightInvariantVectorFieldEquiv_symm_mfderiv_mul_right (I := I) 1 a X, hinv, one_mul,
    inv_one, mulRightInvariantVectorFieldEquiv_one, adjointContinuousLinearMap_one, map_neg,
    ← sub_eq_add_neg]
  -- The remaining `.refl` is the identity of the Lie algebra by definition.
  rfl

/-- **The derivative of the orbit map of `ConjAct G`**: translated back to the Lie algebra from the
right, the derivative at `1` of `k ↦ k a k⁻¹` on `ConjAct G` is `X ↦ X - Ad(a) X`, with `X` read in
the Lie algebra of `G`. -/
theorem mulRightInvariantVectorFieldEquiv_symm_mfderiv_conjAct (a : G)
    (X : GroupLieAlgebra I (ConjAct G)) :
    (mulRightInvariantVectorFieldEquiv I a).symm (mfderiv I I
        (fun k : ConjAct G ↦ ConjAct.ofConjAct k * a * (ConjAct.ofConjAct k)⁻¹) 1 X) =
      conjActLieAlgebraEquiv I G X -
        adjointContinuousLinearMap (I := I) a (conjActLieAlgebraEquiv I G X) := by
  have hconj : MDifferentiableAt I I (fun k : G ↦ k * a * k⁻¹) 1 :=
    ((contMDiff_id.mul contMDiff_const).mul (contMDiff_inv I 1)).mdifferentiableAt one_ne_zero
  have hof : MDifferentiableAt I I (ConjAct.ofConjAct : ConjAct G → G) 1 := by
    simpa only [coe_ofConjActDiffeomorph] using
      (ofConjActDiffeomorph I G 1).contMDiff.mdifferentiableAt one_ne_zero (x := 1)
  rw [← mulRightInvariantVectorFieldEquiv_symm_mfderiv_conj, conjActLieAlgebraEquiv_apply]
  exact congrArg _ (mfderiv_comp_apply_of_eq 1 hconj hof ConjAct.ofConjAct_one X)

end Conjugation

end TauCeti.Lie
