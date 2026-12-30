/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Action
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct.Factor

/-!
# The wreath product acts on a power of an affine group

Let `G = Spec H` be an affine group over `R` and let `κ` be a finite type. The power `G ^ κ` has
the automorphisms of `G` in every factor and the permutations of the factors. Together they give an
action of the wreath product `Aut H ≀ Sym(κ)` on the coordinate ring of `G ^ κ`. On points, the
element `(a, σ)` acts by `(a, σ) • p = (k ↦ a k • p (σ⁻¹ k))`.

## Main definitions

* `CommHopfAlgCat.wreathTensorPower`: the homomorphism from `Aut H ≀ Sym(κ)` to the automorphisms
  of the coordinate ring of `G ^ κ`.

## Main results

* `CommHopfAlgCat.includeFactor_wreathTensorPower`: the action on the factors of the coordinate
  ring.
* `TauCeti.CommHopfAlgCat.pointsAction_wreathTensorPower`: the action on points.
* `CommHopfAlgCat.wreathTensorPower_injective`: the action is faithful if `R → H` is not
  surjective, that is, if `G` is nontrivial.
-/

public section

open CategoryTheory TauCeti

namespace CommHopfAlgCat

universe u v w

variable (R : Type u) [CommRing R] (H : CommHopfAlgCat.{max u w} R) (κ : Type*) [Finite κ]

/-- The endomorphism of the coordinate ring of `G ^ κ` that sends the factor `k` to the factor
`a.right k` through `a.left (a.right k)`. -/
private noncomputable def wreathEnd : WreathProduct (Aut H) κ →* End (tensorPower R H κ) where
  toFun a := .of <| iteratedTensorProductDesc R _ fun k ↦
    (a.left (a.right k)).asIso.hom ≫ includeFactor R (fun _ : κ ↦ H) (a.right k)
  map_one' := by
    ext1
    exact iteratedTensorProduct_hom_ext R _ fun k ↦ by simp
  map_mul' a b := by
    ext1
    exact iteratedTensorProduct_hom_ext R _ fun k ↦ by
      simp

/-- **The action of the wreath product on a power of an affine group**, on coordinate rings. The
element `(a, σ)` sends the factor `k` to the factor `σ k` through the automorphism `a (σ k)`. -/
noncomputable def wreathTensorPower : WreathProduct (Aut H) κ →* Aut (tensorPower R H κ) :=
  (Aut.unitsEndEquivAut _).toMonoidHom.comp (wreathEnd R H κ).toHomUnits

variable {R H κ}

private theorem wreathTensorPower_hom (a : WreathProduct (Aut H) κ) :
    (wreathTensorPower R H κ a).asIso.hom = iteratedTensorProductDesc R _ fun k ↦
      (a.left (a.right k)).asIso.hom ≫ includeFactor R (fun _ : κ ↦ H) (a.right k) := by
  simp [wreathTensorPower, wreathEnd]

/-- The action of the wreath product on the factor `k` of the coordinate ring. -/
@[reassoc (attr := simp)]
theorem includeFactor_wreathTensorPower (a : WreathProduct (Aut H) κ) (k : κ) :
    includeFactor R (fun _ : κ ↦ H) k ≫ (wreathTensorPower R H κ a).asIso.hom =
      (a.left (a.right k)).asIso.hom ≫ includeFactor R (fun _ : κ ↦ H) (a.right k) := by
  rw [wreathTensorPower_hom, includeFactor_iteratedTensorProductDesc]

/-- **The wreath product acts faithfully on a power of a nontrivial affine group.** The group
`G = Spec H` is trivial exactly when the structure map `R → H` is surjective. -/
theorem wreathTensorPower_injective (h : ¬ Function.Surjective (algebraMap R H)) :
    Function.Injective (wreathTensorPower R H κ) := by
  refine (injective_iff_map_eq_one _).2 fun a ha ↦ ?_
  have key (k : κ) : (a.left (a.right k)).asIso.hom ≫ includeFactor R (fun _ : κ ↦ H) (a.right k) =
      includeFactor R (fun _ : κ ↦ H) k := by
    rw [← includeFactor_wreathTensorPower, ha]
    simp
  -- If `a` moved the factor `k`, projection to this factor would show that `H` is trivial.
  have hr (k : κ) : a.right k = k := by
    by_contra hk
    refine h fun x ↦ ?_
    have hx := congr($(key k) ≫ projectFactor R (fun _ : κ ↦ H) k)
    rw [Category.assoc, includeFactor_projectFactor_of_ne R _ hk,
      includeFactor_projectFactor_self] at hx
    have hx' := congr(($hx).hom x)
    simp only [hom_comp, hom_ofHom, BialgHom.comp_apply, Bialgebra.counitBialgHom_apply] at hx'
    refine ⟨Coalgebra.counit ((a.left (a.right k)).asIso.hom.hom x), ?_⟩
    rw [← AlgHomClass.commutes (Bialgebra.unitBialgHom R H), Algebra.algebraMap_self_apply, hx']
    simp
  refine SemidirectProduct.ext (funext fun k ↦ ?_) (Equiv.ext hr)
  have hk := congr($(key k) ≫ projectFactor R (fun _ : κ ↦ H) k)
  rw [hr k, Category.assoc, includeFactor_projectFactor_self, Category.comp_id] at hk
  exact Aut.ext (Iso.ext hk)

end CommHopfAlgCat

namespace TauCeti.CommHopfAlgCat

open _root_.CommHopfAlgCat

universe u v w

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{max u w} R} {κ : Type*} [Finite κ]

/-- **The action of the wreath product on the points of a power.** The component at `k` of
`(a, σ) • p` is `a k • p (σ⁻¹ k)`. -/
@[simp↓]
theorem pointsAction_wreathTensorPower {A : Type v} [CommRing A] [Algebra R A]
    (a : WreathProduct (Aut H) κ) (p : WithConv (tensorPower R H κ →ₐ[R] A)) (k : κ) :
    iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R A) (fun _ : κ ↦ H)
        (pointsAction (wreathTensorPower R H κ) A a p) k =
      pointsAction (.id (Aut H)) A (a.left k)
        (iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R A) (fun _ : κ ↦ H) p
          (a.right⁻¹ k)) := by
  have h : includeFactor R (fun _ : κ ↦ H) k ≫ ((wreathTensorPower R H κ a)⁻¹).asIso.hom =
      ((a.left k)⁻¹).asIso.hom ≫ includeFactor R (fun _ : κ ↦ H) (a.right⁻¹ k) := by
    simpa using includeFactor_wreathTensorPower.{u, w} a⁻¹ k
  rw [iteratedTensorProductPointsMulEquiv_apply, iteratedTensorProductPointsMulEquiv_apply,
    ← mapDomain_eq_pointsFunctor_map, ← mapDomain_eq_pointsFunctor_map, pointsAction_apply,
    pointsAction_apply, MonoidHom.id_apply]
  -- Both sides are now the precomposition of `p` with a morphism of coordinate rings.
  simp only [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, ← _root_.CommHopfAlgCat.hom_comp, h]

end TauCeti.CommHopfAlgCat
