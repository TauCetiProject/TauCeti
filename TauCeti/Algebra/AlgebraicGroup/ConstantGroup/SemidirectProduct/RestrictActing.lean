/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct.Points

/-!
# Change of the acting group in semidirect products with finite constant groups

Let a finite group `Γ` act on an affine group `Spec H` over a commutative ring `R` by
`ρ : Γ →* Aut H`, and let `j : Δ → Γ` be a homomorphism of finite groups. This file constructs the
homomorphism `Spec H ⋊ Δ_R → Spec H ⋊ Γ_R`, `(n, δ) ↦ (n, j δ)`, on coordinate Hopf algebras. The
main example is the inclusion of a dual group with the action of the Galois group of an extension
`E` of a field `F` into the dual group with the action of the Galois group of `F`.

## Main definitions

* `TauCeti.ConstantGroup.restrictActing`: the homomorphism `Spec H ⋊ Δ_R → Spec H ⋊ Γ_R` on
  coordinate Hopf algebras.

## Main results

* `TauCeti.ConstantGroup.restrictActing_id` and
  `TauCeti.ConstantGroup.restrictActing_comp_restrictActing`: functoriality in the acting group.
* `TauCeti.ConstantGroup.restrictActing_surjective`: the homomorphism is a closed immersion if `j`
  is injective.
* `TauCeti.ConstantGroup.mapDomain_restrictActing_semidirectPoint`: the homomorphism on points.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.2.6 (semidirect products).
* A. Borel, *Automorphic L-functions*, §2, for the L-group.
-/

public section

open CategoryTheory

namespace TauCeti.ConstantGroup

open TauCeti.CommHopfAlgCat

universe u

noncomputable section

variable {R : Type u} [CommRing R] {Γ Δ : Type u} [Finite Γ] [Group Γ] [Finite Δ] [Group Δ]
variable {H : _root_.CommHopfAlgCat.{u} R} (ρ : Γ →* Aut H) (j : Δ →* Γ)

/-- **Change of the acting group.** The restriction of functions along the homomorphism
`Spec H ⋊ Δ_R → Spec H ⋊ Γ_R`, `(n, δ) ↦ (n, j δ)`, given by a homomorphism `j : Δ → Γ`. -/
def restrictActing : (action ρ).coordinateHopfAlgebra ⟶ (action (ρ.comp j)).coordinateHopfAlgebra :=
  GrpObj.Action.coordinateMap (action_comp_hom ρ j)

/-- A function on `Spec H ⋊ Γ_R` is a function from `Γ` to `H`. Its restriction along
`restrictActing` is the composite with `j`. -/
theorem semidirectProductAlgEquiv_restrictActing (x : (action ρ).coordinateHopfAlgebra) (δ : Δ) :
    semidirectProductAlgEquiv (ρ.comp j) ((restrictActing ρ j).hom x) δ =
      semidirectProductAlgEquiv ρ x (j δ) := by
  have h (Θ : Type u) [Finite Θ] [Group Θ] (φ : Θ →* Aut H) (y : (action φ).coordinateHopfAlgebra)
      (θ : Θ) : semidirectProductAlgEquiv φ y θ = Algebra.TensorProduct.lift (AlgHom.id R H)
        ((Algebra.ofId R H).comp (eval R Θ θ)) (fun _ _ ↦ .all _ _)
          ((action φ).coordinateAlgEquiv y) :=
    (lift_ofId_comp_eval_coordinateAlgEquiv φ (AlgHom.id R H) θ y).symm
  rw [h, h, restrictActing, GrpObj.Action.coordinateAlgEquiv_coordinateMap]
  induction (action ρ).coordinateAlgEquiv x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp [functionAlgEquiv_coordinateMap_apply, -functionAlgEquiv_apply]

/-- The restriction of a function on `Spec H ⋊ Γ_R` to `Spec H ⋊ Δ_R` and then to `Spec H` is its
restriction to `Spec H`. -/
@[reassoc (attr := simp)]
theorem restrictActing_comp_coordinateInl :
    restrictActing ρ j ≫ (action (ρ.comp j)).coordinateInl = (action ρ).coordinateInl := by
  rw [restrictActing, GrpObj.Action.coordinateMap_comp_coordinateInl, Category.comp_id]

/-- The restriction of a function on `Spec H ⋊ Γ_R` to `Spec H ⋊ Δ_R` and then to `Δ_R` is its
restriction to `Γ_R`, followed by the map `O(Γ_R) → O(Δ_R)` given by `j`. -/
@[reassoc (attr := simp)]
theorem restrictActing_comp_coordinateInr :
    restrictActing ρ j ≫ (action (ρ.comp j)).coordinateInr =
      (action ρ).coordinateInr ≫ _root_.CommHopfAlgCat.ofHom (coordinateBialgHom R Δ Γ j) := by
  rw [restrictActing, GrpObj.Action.coordinateMap_comp_coordinateInr]

/-- The projections of `Spec H ⋊ Δ_R` and `Spec H ⋊ Γ_R` to the acting groups are compatible with
`restrictActing`. -/
@[reassoc (attr := simp)]
theorem coordinateRightHom_comp_restrictActing :
    (action ρ).coordinateRightHom ≫ restrictActing ρ j =
      _root_.CommHopfAlgCat.ofHom (coordinateBialgHom R Δ Γ j) ≫
        (action (ρ.comp j)).coordinateRightHom := by
  rw [restrictActing, GrpObj.Action.coordinateRightHom_comp_coordinateMap]

/-- The identity of the acting group induces the identity. -/
@[simp]
theorem restrictActing_id : restrictActing ρ (.id Γ) = 𝟙 (action ρ).coordinateHopfAlgebra := by
  ext x
  apply (semidirectProductAlgEquiv ρ).injective
  funext γ
  -- The coordinate algebras for `ρ.comp (.id Γ)` and `ρ` agree by definition.
  exact semidirectProductAlgEquiv_restrictActing ρ (.id Γ) x γ

/-- Changes of the acting group compose. -/
@[reassoc (attr := simp)]
theorem restrictActing_comp_restrictActing {Θ : Type u} [Finite Θ] [Group Θ] (i : Θ →* Δ) :
    restrictActing ρ j ≫ restrictActing (ρ.comp j) i = restrictActing ρ (j.comp i) := by
  ext x
  apply (semidirectProductAlgEquiv (ρ.comp (j.comp i))).injective
  funext θ
  -- The coordinate algebras for `(ρ.comp j).comp i` and `ρ.comp (j.comp i)` agree by definition.
  exact ((semidirectProductAlgEquiv_restrictActing (ρ.comp j) i _ θ).trans
    (semidirectProductAlgEquiv_restrictActing ρ j x (i θ))).trans
    (semidirectProductAlgEquiv_restrictActing ρ (j.comp i) x θ).symm

variable {j} in
/-- If `j` is injective, then the homomorphism `Spec H ⋊ Δ_R → Spec H ⋊ Γ_R` is a closed immersion:
every function on the source is the restriction of a function on the target. -/
theorem restrictActing_surjective (hj : Function.Injective j) :
    Function.Surjective (restrictActing ρ j).hom := fun y ↦ by
  refine ⟨(semidirectProductAlgEquiv ρ).symm
    (Function.extend j (semidirectProductAlgEquiv (ρ.comp j) y) 0), ?_⟩
  apply (semidirectProductAlgEquiv (ρ.comp j)).injective
  ext δ
  rw [semidirectProductAlgEquiv_restrictActing, AlgEquiv.apply_symm_apply, hj.extend_apply]

section Points

variable {A : Type u} [CommRing A] [Algebra R A]

/-- On points, `restrictActing` is the homomorphism `(n, δ) ↦ (n, j δ)`. -/
theorem mapDomain_restrictActing_semidirectPoint
    (n : WithConv (H →ₐ[R] A)) (δ : Δ) :
    BialgHom.mapDomain (restrictActing ρ j).hom (semidirectPoint (ρ.comp j) A ⟨n, δ⟩) =
      semidirectPoint ρ A ⟨n, j δ⟩ := by
  ext x
  rw [BialgHom.mapDomain_apply_apply, ofConv_semidirectPoint_apply, ofConv_semidirectPoint_apply,
    semidirectProductAlgEquiv_restrictActing]

end Points

end

end TauCeti.ConstantGroup
