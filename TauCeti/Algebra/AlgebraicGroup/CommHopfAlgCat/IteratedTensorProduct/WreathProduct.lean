/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Action
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct.Factor
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct.Map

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
* `CommHopfAlgCat.map_wreathTensorPower_finprod_le`: the product of the copies of a submodule `S` of
  `H` is stable under the permutations of the factors, and under those automorphisms of the factors
  which preserve `S`.
* `TauCeti.CommHopfAlgCat.iteratedTensorProductPointsMulEquiv_pointsAction_wreathTensorPower`: the
  action on points.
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
  toFun a := .of <| iteratedTensorProductMap R (fun k ↦ (a.left (a.right k)).asIso.hom) ≫
    iteratedTensorProductReindex R (fun _ : κ ↦ H) a.right
  map_one' := by
    ext1
    simp
  map_mul' a b := by
    ext1
    simp [← iteratedTensorProductReindex_comp R (fun _ : κ ↦ H),
      iteratedTensorProductReindex_map_assoc R (H := fun _ : κ ↦ H) (H' := fun _ : κ ↦ H)]

/-- **The action of the wreath product on a power of an affine group**, on coordinate rings. The
element `(a, σ)` sends the factor `k` to the factor `σ k` through the automorphism `a (σ k)`. -/
noncomputable def wreathTensorPower : WreathProduct (Aut H) κ →* Aut (tensorPower R H κ) :=
  (Aut.unitsEndEquivAut _).toMonoidHom.comp (wreathEnd R H κ).toHomUnits

variable {R H κ}

private theorem wreathTensorPower_hom (a : WreathProduct (Aut H) κ) :
    (wreathTensorPower R H κ a).asIso.hom =
      iteratedTensorProductMap R (fun k ↦ (a.left (a.right k)).asIso.hom) ≫
        iteratedTensorProductReindex R (fun _ : κ ↦ H) a.right := by
  simp [wreathTensorPower, wreathEnd]

/-- The action of the wreath product on the factor `k` of the coordinate ring. -/
@[reassoc (attr := simp)]
theorem includeFactor_wreathTensorPower (a : WreathProduct (Aut H) κ) (k : κ) :
    includeFactor R (fun _ : κ ↦ H) k ≫ (wreathTensorPower R H κ a).asIso.hom =
      (a.left (a.right k)).asIso.hom ≫ includeFactor R (fun _ : κ ↦ H) (a.right k) := by
  rw [wreathTensorPower_hom, includeFactor_iteratedTensorProductMap_assoc,
    includeFactor_iteratedTensorProductReindex R (fun _ : κ ↦ H)]

/-- Let `S` be a submodule of the coordinate ring of `G`, and let `(a, σ)` be an element of
`Aut H ≀ Sym(κ)` such that all `a k` preserve `S`. Then `(a, σ)` preserves the submodule of the
coordinate ring of `G ^ κ` which is the product of the copies of `S`. -/
theorem map_wreathTensorPower_finprod_le {S : Submodule R H} (a : WreathProduct (Aut H) κ)
    (h : ∀ k, S.map (a.left k).asIso.hom.hom.toAlgHom.toLinearMap ≤ S) :
    (∏ᶠ k, S.map (includeFactor R (fun _ : κ ↦ H) k).hom.toAlgHom.toLinearMap).map
        (wreathTensorPower R H κ a).asIso.hom.hom.toAlgHom.toLinearMap ≤
      ∏ᶠ k, S.map (includeFactor R (fun _ : κ ↦ H) k).hom.toAlgHom.toLinearMap := by
  let F := Submodule.mapHom (wreathTensorPower R H κ a).asIso.hom.hom.toAlgHom
  have hF (k : κ) : F (S.map (includeFactor R (fun _ : κ ↦ H) k).hom.toAlgHom.toLinearMap) ≤
      S.map (includeFactor R (fun _ : κ ↦ H) (a.right k)).hom.toAlgHom.toLinearMap := by
    rw [Submodule.mapHom_apply]
    rintro - ⟨-, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, h (a.right k) ⟨x, hx, rfl⟩,
      congr(($(includeFactor_wreathTensorPower a k)).hom x).symm⟩
  let := Fintype.ofFinite κ
  rw [finprod_eq_prod_of_fintype, ← Submodule.mapHom_apply, map_prod]
  exact (Finset.prod_le_prod fun k _ ↦ hF k).trans_eq <|
    Equiv.prod_comp a.right fun k ↦ S.map (includeFactor R (fun _ ↦ H) k).hom.toAlgHom.toLinearMap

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
  {A : Type v} [CommRing A] [Algebra R A]

/-- The map on points that the automorphism of the coordinate ring for `(a, σ)` induces. The
component at `k` of the image of `p` is the image of `p (σ k)` under the map that `a (σ k)`
induces. -/
@[simp↓]
theorem iteratedTensorProductPointsMulEquiv_mapDomain_wreathTensorPower
    (a : WreathProduct (Aut H) κ) (p : WithConv (tensorPower R H κ →ₐ[R] A)) (k : κ) :
    iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R A) (fun _ : κ ↦ H)
        (BialgHom.mapDomain (wreathTensorPower R H κ a).asIso.hom.hom p) k =
      BialgHom.mapDomain (a.left (a.right k)).asIso.hom.hom
        (iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R A) (fun _ : κ ↦ H) p
          (a.right k)) := by
  rw [wreathTensorPower_hom, _root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp,
    MonoidHom.comp_apply,
    iteratedTensorProductPointsMulEquiv_mapDomain_iteratedTensorProductMap,
    iteratedTensorProductPointsMulEquiv_mapDomain_iteratedTensorProductReindex R _ fun _ : κ ↦ H]

/-- **The action of the wreath product on the points of a power.** The component at `k` of
`(a, σ) • p` is `a k • p (σ⁻¹ k)`. -/
@[simp↓]
theorem iteratedTensorProductPointsMulEquiv_pointsAction_wreathTensorPower
    (a : WreathProduct (Aut H) κ) (p : WithConv (tensorPower R H κ →ₐ[R] A)) (k : κ) :
    iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R A) (fun _ : κ ↦ H)
        (pointsAction (wreathTensorPower R H κ) A a p) k =
      pointsAction (.id (Aut H)) A (a.left k)
        (iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R A) (fun _ : κ ↦ H) p
          (a.right⁻¹ k)) := by
  rw [pointsAction_apply, pointsAction_apply, ← map_inv,
    iteratedTensorProductPointsMulEquiv_mapDomain_wreathTensorPower]
  simp

end TauCeti.CommHopfAlgCat
