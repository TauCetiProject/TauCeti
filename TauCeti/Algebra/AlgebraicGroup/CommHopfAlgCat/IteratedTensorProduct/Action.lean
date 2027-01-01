/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Action
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct.Factor
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct.Map
public import Mathlib.Topology.Basic

/-!
# Actions on finite products of affine groups

Let `G i = Spec (H i)`, for `i` in a finite type, be affine groups over `R`, and let a group `W` act
on every `G i` through `σ i : W →* Aut (H i)`. Then `W` acts on the product `∏ i, G i`, factor by
factor. The projections to the factors and the embeddings of the factors are equivariant, and on
points `W` acts on every coordinate through the given action.

## Main definitions

* `CommHopfAlgCat.piAction σ`: the action on the coordinate ring `⨂ i, H i` of the product.
* `TauCeti.CommHopfAlgCat.piPointsEquivOfIso`: the points of a group that is isomorphic to the
  product, as the product of the groups of points.

## Main results

* `CommHopfAlgCat.includeFactor_piAction` and `CommHopfAlgCat.piAction_projectFactor`: the
  projections and the embeddings of the factors are equivariant.
* `CommHopfAlgCat.piAction_comp`: the action is compatible with restriction along a homomorphism.
* `CommHopfAlgCat.ker_piAction`: an element acts trivially on the product exactly when it acts
  trivially on every factor.
* `TauCeti.CommHopfAlgCat.iteratedTensorProductPointsMulEquiv_pointsAction_piAction`: the action on
  points.
* `TauCeti.CommHopfAlgCat.piPointsEquivOfIso_pointsAction`: the action on the points of a group that
  is equivariantly isomorphic to the product.
-/

public section

open CategoryTheory TauCeti

namespace CommHopfAlgCat

universe u v w

variable {R : Type u} [CommRing R] {ι : Type*} [Finite ι] {H : ι → CommHopfAlgCat.{max u w} R}
  {W : Type*} [Monoid W]

/-- **The action on a finite product of affine groups**, on coordinate rings: `W` acts on the factor
`i` through `σ i`. -/
noncomputable def piAction (σ : ∀ i, W →* Aut (H i)) : W →* Aut (iteratedTensorProduct R H) where
  toFun w := .of (iteratedTensorProductMapIso R fun i ↦ (σ i w).asIso)
  map_one' := Aut.ext <| Iso.ext <| by simp
  map_mul' w w' := Aut.ext <| Iso.ext <| by simp

variable (σ : ∀ i, W →* Aut (H i))

/-- An element acts on the coordinate ring of the product by the isomorphism given by the family of
its actions on the factors. -/
theorem piAction_asIso (w : W) :
    (piAction σ w).asIso = iteratedTensorProductMapIso R fun i ↦ (σ i w).asIso :=
  (rfl)

/-- An element acts on the coordinate ring of the product by the map of the family of its actions on
the factors. -/
@[simp]
theorem piAction_asIso_hom (w : W) :
    (piAction σ w).asIso.hom = iteratedTensorProductMap R fun i ↦ (σ i w).asIso.hom := by
  rw [piAction_asIso, iteratedTensorProductMapIso_hom]

/-- The inverse of the action of an element on the coordinate ring of the product is the map of the
family of the inverses of its actions on the factors. -/
@[simp]
theorem piAction_asIso_inv (w : W) :
    (piAction σ w).asIso.inv = iteratedTensorProductMap R fun i ↦ (σ i w).asIso.inv := by
  rw [piAction_asIso, iteratedTensorProductMapIso_inv]

/-- Restricting the actions on the factors along a homomorphism `f` restricts the action on the
product along `f`. -/
theorem piAction_comp {W' : Type*} [Monoid W'] (f : W' →* W) :
    piAction (fun i ↦ (σ i).comp f) = (piAction σ).comp f :=
  MonoidHom.ext fun w ↦ Aut.ext <| Iso.ext <| by simp

/-- The projection from the product to a factor is equivariant. -/
@[reassoc]
theorem includeFactor_piAction (w : W) (i : ι) :
    includeFactor R H i ≫ (piAction σ w).asIso.hom =
      (σ i w).asIso.hom ≫ includeFactor R H i := by
  rw [piAction_asIso_hom, includeFactor_iteratedTensorProductMap]

/-- The embedding of a factor into the product is equivariant. -/
@[reassoc]
theorem piAction_projectFactor (w : W) (i : ι) :
    (piAction σ w).asIso.hom ≫ projectFactor R H i =
      projectFactor R H i ≫ (σ i w).asIso.hom := by
  rw [piAction_asIso_hom, iteratedTensorProductMap_projectFactor]

/-- A family of equivariant homomorphisms between the factors gives an equivariant homomorphism
between the products. The equivariance is along a pair of elements `w` and `w'`, which may act
through different groups. -/
theorem piAction_iteratedTensorProductMap {H' : ι → CommHopfAlgCat.{max u w} R} {W' : Type*}
    [Monoid W'] {σ' : ∀ i, W' →* Aut (H' i)} {φ : ∀ i, H' i ⟶ H i} {w : W} {w' : W'}
    (h : ∀ i, (σ' i w').asIso.hom ≫ φ i = φ i ≫ (σ i w).asIso.hom) :
    (piAction σ' w').asIso.hom ≫ iteratedTensorProductMap R φ =
      iteratedTensorProductMap R φ ≫ (piAction σ w).asIso.hom := by
  simp only [piAction_asIso_hom, iteratedTensorProductMap_comp, h]

/-- An element acts trivially on the product exactly when it acts trivially on every factor. -/
theorem piAction_apply_eq_one_iff {w : W} : piAction σ w = 1 ↔ ∀ i, σ i w = 1 := by
  refine ⟨fun h i ↦ ?_, fun h ↦ Aut.ext <| Iso.ext <| by simp [piAction_asIso_hom, h]⟩
  have : IsSplitEpi (projectFactor R H i) :=
    .mk' ⟨includeFactor R H i, includeFactor_projectFactor_self R H i⟩
  exact TauCeti.CommHopfAlgCat.map_eq_one_of_epi _ (piAction_projectFactor σ w i) h

section Group

variable {W : Type*} [Group W] (σ : ∀ i, W →* Aut (H i))

/-- The kernel of the action on the product is the intersection of the kernels of the actions on the
factors. -/
theorem ker_piAction : (piAction σ).ker = ⨅ i, (σ i).ker := by
  ext w
  simp only [MonoidHom.mem_ker, piAction_apply_eq_one_iff, Subgroup.mem_iInf]

/-- If the kernel of the action on every factor is open, then so is the kernel of the action on the
product. -/
theorem isOpen_ker_piAction [TopologicalSpace W] (hσ : ∀ i, IsOpen ((σ i).ker : Set W)) :
    IsOpen ((piAction σ).ker : Set W) := by
  rw [ker_piAction, Subgroup.coe_iInf]
  exact isOpen_iInter_of_finite hσ

/-- If `W` acts on every factor through a finite quotient, then so it does on the product. -/
instance finite_range_piAction [∀ i, Finite (σ i).range] : Finite (piAction σ).range := by
  have : (piAction σ).ker.FiniteIndex := by
    rw [ker_piAction]
    exact Subgroup.finiteIndex_iInf fun i ↦ inferInstance
  exact .of_equiv _ (QuotientGroup.quotientKerEquivRange (piAction σ)).toEquiv

end Group

end CommHopfAlgCat

namespace TauCeti.CommHopfAlgCat

open _root_.CommHopfAlgCat

universe u v w

variable {R : Type u} [CommRing R] {ι : Type*} [Finite ι]
  {H : ι → _root_.CommHopfAlgCat.{max u w} R} {W : Type*} [Monoid W] (σ : ∀ i, W →* Aut (H i))
  {A : Type v} [CommRing A] [Algebra R A]

/-- The projection to the factor `i` is equivariant on points. -/
@[simp↓]
theorem mapDomain_includeFactor_pointsAction_piAction (w : W)
    (p : WithConv (iteratedTensorProduct R H →ₐ[R] A)) (i : ι) :
    BialgHom.mapDomain (includeFactor R H i).hom (pointsAction (piAction σ) A w p) =
      pointsAction (σ i) A w (BialgHom.mapDomain (includeFactor R H i).hom p) :=
  mapDomain_pointsAction _ (includeFactor_piAction σ w i).symm p

/-- **The action on the points of a product**: `W` acts on the coordinate `i` through `σ i`. -/
@[simp↓]
theorem iteratedTensorProductPointsMulEquiv_pointsAction_piAction (w : W)
    (p : WithConv (iteratedTensorProduct R H →ₐ[R] A)) (i : ι) :
    iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R A) H
        (pointsAction (piAction σ) A w p) i =
      pointsAction (σ i) A w
        (iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R A) H p i) := by
  rw [iteratedTensorProductPointsMulEquiv_apply_eq_mapDomain,
    iteratedTensorProductPointsMulEquiv_apply_eq_mapDomain]
  exact mapDomain_includeFactor_pointsAction_piAction σ w p i

section OfIso

variable (A) {G : _root_.CommHopfAlgCat.{max u w} R} (e : iteratedTensorProduct R H ≅ G)

/-- **The points of a group that is isomorphic to a product**: an isomorphism `e` of the coordinate
rings, so an isomorphism `G ≅ ∏ i, G i` of affine groups, identifies `G(A)` with the product of the
groups `G i (A)`. -/
noncomputable def piPointsEquivOfIso : WithConv (G →ₐ[R] A) ≃* ∀ i, WithConv (H i →ₐ[R] A) :=
  (ofIso e).mapDomainMulEquiv.trans (iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R A) H)

@[simp]
theorem piPointsEquivOfIso_apply (x : WithConv (G →ₐ[R] A)) (i : ι) :
    piPointsEquivOfIso A e x i =
      BialgHom.mapDomain (includeFactor R H i).hom (BialgHom.mapDomain e.hom.hom x) :=
  (iteratedTensorProductPointsMulEquiv_apply_eq_mapDomain R (CommAlgCat.of R A) H _ i).trans
    (congrArg _ (BialgEquiv.mapDomainMulEquiv_apply _ x))

/-- The point of `G` with the components `y i` is the image of the point of the product with these
components. This is not a simp lemma: it would rewrite the inverse before
`MulEquiv.apply_symm_apply` applies. -/
theorem piPointsEquivOfIso_symm_apply (y : ∀ i, WithConv (H i →ₐ[R] A)) :
    (piPointsEquivOfIso A e).symm y = BialgHom.mapDomain e.inv.hom
      ((iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R A) H).symm y) :=
  BialgEquiv.mapDomainMulEquiv_symm_apply _ _

variable {σ} in
/-- If the isomorphism `G ≅ ∏ i, G i` intertwines the actions of `w`, then `w` acts on the points of
`G` factor by factor. -/
theorem piPointsEquivOfIso_pointsAction {τ : W →* Aut G} {w : W}
    (h : (piAction σ w).asIso.hom ≫ e.hom = e.hom ≫ (τ w).asIso.hom) (x : WithConv (G →ₐ[R] A))
    (i : ι) :
    piPointsEquivOfIso A e (pointsAction τ A w x) i =
      pointsAction (σ i) A w (piPointsEquivOfIso A e x i) := by
  rw [piPointsEquivOfIso_apply, piPointsEquivOfIso_apply, mapDomain_pointsAction e.hom h,
    mapDomain_includeFactor_pointsAction_piAction]

end OfIso

end TauCeti.CommHopfAlgCat
