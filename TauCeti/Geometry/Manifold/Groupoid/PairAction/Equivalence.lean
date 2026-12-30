/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Groupoid.Action.Category
public import TauCeti.Geometry.Manifold.Groupoid.PairAction.Basic

/-!
# Smooth actions of the pair groupoid form the category of manifolds

Let `M` be a Hausdorff second-countable smooth manifold with pair groupoid
`CategoryTheory.Codiscrete M`. A smooth action of the pair groupoid on `p : X → M` is a global
smooth trivialisation `X ≅ M × p⁻¹(m₀)` (`TauCeti.PairGroupoid.diffeomorphProdFiber`); this file
states the correspondence for the morphisms too.

The smooth actions of the pair groupoid, with the smooth equivariant maps, form the category
`TauCeti.LieGroupoidActionCat I (I.prod I) (Codiscrete M)`. Every manifold `F` gives the product
action `(n, m) · (m, f) = (n, f)` on `M × F → M`, and a smooth map `g : F → F'` the equivariant map
`(m, f) ↦ (m, g f)` (`TauCeti.PairGroupoid.prodFunctor`). For a point `m₀ : M`, taking the fibre
over `m₀` is a functor back to manifolds (`TauCeti.PairGroupoid.fiberFunctor`). These functors are
inverse equivalences of categories (`TauCeti.PairGroupoid.equivalence`): the unit is the
trivialisation `x ↦ (p x, (m₀, p x) · x)`, and the counit identifies the fibre of `M × F` over
`m₀` with `F`. So up to isomorphism every smooth action of the pair groupoid is a product
`M × F → M`, and the smooth equivariant maps `M × F → M × F'` are exactly the maps
`(m, f) ↦ (m, g f)` for smooth `g : F → F'` (`TauCeti.PairGroupoid.prodFunctorFullyFaithful`),
where `g f` is the second component of the image of `(m, f)` for any `m`
(`TauCeti.PairGroupoid.prodFunctorFullyFaithful_preimage_apply`).

## Main definitions

* `TauCeti.PairGroupoid.prodFunctor`: manifolds `F` to the product actions on `M × F → M`.
* `TauCeti.PairGroupoid.fiberFunctor`: smooth actions to their fibres over `m₀`.
* `TauCeti.PairGroupoid.fiberProdDiffeomorph`: the fibre of `M × F → M` over `m₀` is `F`.
* `TauCeti.PairGroupoid.equivalence`: the equivalence of categories between smooth actions of the
  pair groupoid and manifolds.

## References

* K. C. H. Mackenzie, *General Theory of Lie Groupoids and Lie Algebroids*, London Math. Soc.
  Lecture Note Ser. 213, Cambridge University Press (2005), Section 1.6 (groupoid actions).
-/

public section

noncomputable section

open CategoryTheory Module
open scoped Manifold ContDiff

universe u v w u' v' w'

namespace TauCeti.PairGroupoid

section Functors

variable {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M]

/-! ### The fibre of a product -/

section Fiber

variable {EF HF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  [TopologicalSpace HF] (IF : ModelWithCorners ℝ EF HF) [IF.Boundaryless]
  (F : Type*) [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F] (m₀ : M)

/-- **The fibre of a product is the factor.** The fibre over `m₀` of the first projection
`M × F → M`, with its regular-fibre manifold structure for the action of the pair groupoid, is
diffeomorphic to `F` by `(m₀, f) ↦ f`. -/
def fiberProdDiffeomorph :
    letI := IsLieGroupoidAction.fiberChartedSpace I (I.prod I)
      (isRegularValue_anchor I (I.prod IF) (fun q : M × F ↦ Codiscrete.mk q.1) (Codiscrete.mk m₀))
    {q : M × F // Codiscrete.mk q.1 = Codiscrete.mk m₀} ≃ₘ^∞⟮
      𝓘(ℝ, Fin (finrank ℝ (E × EF) - finrank ℝ E) → ℝ), IF⟯ F :=
  letI := IsLieGroupoidAction.fiberChartedSpace I (I.prod I)
    (isRegularValue_anchor I (I.prod IF) (fun q : M × F ↦ Codiscrete.mk q.1) (Codiscrete.mk m₀))
  haveI := IsLieGroupoidAction.isManifold_fiber I (I.prod I)
    (isRegularValue_anchor I (I.prod IF) (fun q : M × F ↦ Codiscrete.mk q.1) (Codiscrete.mk m₀))
  have hemb := IsLieGroupoidAction.isSmoothEmbedding_coe_fiber I (I.prod I)
    (isRegularValue_anchor I (I.prod IF) (fun q : M × F ↦ Codiscrete.mk q.1) (Codiscrete.mk m₀))
  { toFun q := q.val.2
    invFun f := ⟨(m₀, f), rfl⟩
    left_inv q := Subtype.ext <| Prod.ext (congrArg Codiscrete.as q.property).symm rfl
    right_inv _ := rfl
    contMDiff_toFun := contMDiff_snd.comp hemb.contMDiff
    contMDiff_invFun := hemb.contMDiff_iff_comp.2 (contMDiff_const.prodMk contMDiff_id) }

@[simp]
theorem fiberProdDiffeomorph_apply (q : {q : M × F // Codiscrete.mk q.1 = Codiscrete.mk m₀}) :
    letI := IsLieGroupoidAction.fiberChartedSpace I (I.prod I)
      (isRegularValue_anchor I (I.prod IF) (fun q : M × F ↦ Codiscrete.mk q.1) (Codiscrete.mk m₀))
    fiberProdDiffeomorph I IF F m₀ q = q.val.2 :=
  (rfl)

@[simp]
theorem coe_fiberProdDiffeomorph_symm_apply (f : F) :
    letI := IsLieGroupoidAction.fiberChartedSpace I (I.prod I)
      (isRegularValue_anchor I (I.prod IF) (fun q : M × F ↦ Codiscrete.mk q.1) (Codiscrete.mk m₀))
    ((fiberProdDiffeomorph I IF F m₀).symm f : M × F) = (m₀, f) :=
  (rfl)

end Fiber

/-! ### The functors -/

section FiberFunctor

variable (m₀ : M)

/-- The fibre over `m₀` of the anchor of a smooth action of the pair groupoid, as a bundled
manifold with its regular-fibre manifold structure. -/
@[expose]
def fiber (X : LieGroupoidActionCat.{u, v, w} I (I.prod I) (Codiscrete M)) :
    ManifoldCat.{u, 0, 0} :=
  letI := IsLieGroupoidAction.fiberChartedSpace I (I.prod I)
    (isRegularValue_anchor I X.modelWithCorners X.anchor (Codiscrete.mk m₀))
  haveI := IsLieGroupoidAction.isManifold_fiber I (I.prod I)
    (isRegularValue_anchor I X.modelWithCorners X.anchor (Codiscrete.mk m₀))
  .of 𝓘(ℝ, Fin (finrank ℝ X.model - finrank ℝ E) → ℝ) {x : X // X.anchor x = Codiscrete.mk m₀}

/-- **The fibre functor.** A smooth action of the pair groupoid goes to the fibre of its anchor
over `m₀`, with its regular-fibre manifold structure, and a smooth equivariant map to its
restriction to these fibres. -/
@[expose, simps obj]
def fiberFunctor :
    LieGroupoidActionCat.{u, v, w} I (I.prod I) (Codiscrete M) ⥤ ManifoldCat.{u, 0, 0} where
  obj := fiber I m₀
  map {X Y} φ := ManifoldCat.ofHom ⟨φ.isEquivariant.fiberRestrict _,
    φ.isEquivariant.contMDiff_fiberRestrict I (I.prod I) le_rfl φ.toContMDiffMap.contMDiff
      (isRegularValue_anchor I X.modelWithCorners X.anchor (Codiscrete.mk m₀))
      (isRegularValue_anchor I Y.modelWithCorners Y.anchor (Codiscrete.mk m₀))⟩
  map_id X := ManifoldCat.hom_ext <| ContMDiffMap.ext fun x ↦ Subtype.ext <|
    (𝟙 X : X ⟶ X).isEquivariant.coe_fiberRestrict _ x
  map_comp φ ψ := ManifoldCat.hom_ext <| ContMDiffMap.ext fun x ↦ Subtype.ext <|
    ((φ ≫ ψ).isEquivariant.coe_fiberRestrict _ x).trans <| (congrArg ψ
      (φ.isEquivariant.coe_fiberRestrict _ x).symm).trans
        (ψ.isEquivariant.coe_fiberRestrict _ _).symm

/-- The fibre functor restricts a smooth equivariant map to the fibres over `m₀`. -/
@[simp]
theorem fiberFunctor_map_apply
    {X Y : LieGroupoidActionCat.{u, v, w} I (I.prod I) (Codiscrete M)} (φ : X ⟶ Y)
    (x : fiber I m₀ X) : (fiberFunctor I m₀).map φ x = φ.isEquivariant.fiberRestrict _ x :=
  rfl

end FiberFunctor

end Functors

section ProdFunctor

variable {E : Type v} {H : Type w}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M]

/-- **Products are smooth actions of the pair groupoid, functorially.** A manifold `F` goes to the
action `(n, m) · (m, f) = (n, f)` on the first projection `M × F → M`, and a smooth map
`g : F → F'` to the equivariant map `(m, f) ↦ (m, g f)`. -/
@[expose, simps obj]
def prodFunctor :
    ManifoldCat.{u', v', w'} ⥤
      LieGroupoidActionCat.{max u u', max v v', max w w'} I (I.prod I) (Codiscrete M) where
  obj F := .of (I.prod F.modelWithCorners) fun q : M × F ↦ Codiscrete.mk q.1
  map g := ⟨⟨Prod.map id g, contMDiff_id.prodMap g.hom.contMDiff⟩,
    GroupoidAction.isEquivariant_prodMap _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The equivariant map of products given by a smooth map `g` is `(m, f) ↦ (m, g f)`. -/
@[simp]
theorem prodFunctor_map_apply {F F' : ManifoldCat.{u', v', w'}} (g : F ⟶ F') (q : M × F) :
    (prodFunctor I).map g q = (q.1, g q.2) :=
  rfl

/-! ### The equivalence -/

section Equivalence

variable (m₀ : M)

/-- The unit of the equivalence: the trivialisation `x ↦ (p x, (m₀, p x) · x)` of a smooth action
as an isomorphism onto the product with its fibre over `m₀`. -/
def unitIso (X : LieGroupoidActionCat.{max u u', v, w} I (I.prod I) (Codiscrete M)) :
    X ≅ (prodFunctor I).obj ((fiberFunctor I m₀).obj X) :=
  LieGroupoidActionCat.isoOfDiffeomorph (diffeomorphProdFiber I X.modelWithCorners X.anchor m₀)
    (isEquivariant_diffeomorphProdFiber I X.modelWithCorners X.anchor m₀)

/-- The unit of the equivalence is the trivialisation. -/
@[simp]
theorem unitIso_hom_apply (X : LieGroupoidActionCat.{max u u', v, w} I (I.prod I) (Codiscrete M))
    (x : X) : (unitIso I m₀ X).hom x = GroupoidAction.equivProdFiber X.anchor m₀ x :=
  diffeomorphProdFiber_apply I X.modelWithCorners X.anchor m₀ x

/-- The inverse of the unit of the equivalence is the inverse of the trivialisation. -/
@[simp]
theorem unitIso_inv_apply (X : LieGroupoidActionCat.{max u u', v, w} I (I.prod I) (Codiscrete M))
    (q : M × {x : X // X.anchor x = Codiscrete.mk m₀}) :
    (unitIso I m₀ X).inv q = (GroupoidAction.equivProdFiber X.anchor m₀).symm q :=
  diffeomorphProdFiber_symm_apply I X.modelWithCorners X.anchor m₀ q

/-- The counit of the equivalence: the fibre of `M × F → M` over `m₀` is `F`. -/
def counitIso (F : ManifoldCat.{max u u', 0, 0}) :
    (fiberFunctor I m₀).obj ((prodFunctor I).obj F) ≅ F :=
  ManifoldCat.isoOfDiffeomorph (fiberProdDiffeomorph I F.modelWithCorners F m₀)

/-- The counit of the equivalence sends `(m₀, f)` to `f`. -/
@[simp]
theorem counitIso_hom_apply (F : ManifoldCat.{max u u', 0, 0})
    (q : {q : M × F // Codiscrete.mk q.1 = Codiscrete.mk m₀}) :
    (counitIso I m₀ F).hom q = q.val.2 :=
  fiberProdDiffeomorph_apply I F.modelWithCorners F m₀ q

/-- The inverse of the counit of the equivalence sends `f` to `(m₀, f)`. -/
@[simp]
theorem counitIso_inv_apply (F : ManifoldCat.{max u u', 0, 0}) (f : F) :
    (counitIso I m₀ F).inv f =
      (⟨(m₀, f), rfl⟩ : {q : M × F // Codiscrete.mk q.1 = Codiscrete.mk m₀}) :=
  Subtype.ext (coe_fiberProdDiffeomorph_symm_apply I F.modelWithCorners F m₀ f)

/-- The unit of the equivalence is natural. -/
theorem unitIso_hom_naturality
    {X Y : LieGroupoidActionCat.{max u u', v, w} I (I.prod I) (Codiscrete M)}
    (φ : X ⟶ Y) :
    φ ≫ (unitIso I m₀ Y).hom =
      (unitIso I m₀ X).hom ≫ (prodFunctor I).map ((fiberFunctor I m₀).map φ) :=
  LieGroupoidActionCat.hom_ext fun x ↦ (unitIso_hom_apply I m₀ Y (φ x)).trans <|
    (GroupoidAction.IsEquivariant.equivProdFiber_comp m₀ φ.isEquivariant x).trans <|
      congrArg ((prodFunctor I).map ((fiberFunctor I m₀).map φ)) (unitIso_hom_apply I m₀ X x).symm

/-- The counit of the equivalence is natural. -/
theorem counitIso_hom_naturality {F F' : ManifoldCat.{max u u', 0, 0}} (g : F ⟶ F') :
    (fiberFunctor I m₀).map ((prodFunctor I).map g) ≫ (counitIso I m₀ F').hom =
      (counitIso I m₀ F).hom ≫ g :=
  ManifoldCat.hom_ext <| ContMDiffMap.ext fun q ↦ (counitIso_hom_apply I m₀ F' _).trans <|
    (congrArg Prod.snd (((prodFunctor I).map g).isEquivariant.coe_fiberRestrict _ q)).trans
      (congrArg g (counitIso_hom_apply I m₀ F q).symm)

/-- The triangle identity of the equivalence: on the fibre over `m₀`, the trivialisation followed
by the identification of the fibre of `M × F` with `F` is the identity, `y ↦ (m₀, y) ↦ y`. -/
theorem fiberFunctor_map_unitIso_hom_comp
    (X : LieGroupoidActionCat.{max u u', v, w} I (I.prod I) (Codiscrete M)) :
    (fiberFunctor I m₀).map (unitIso I m₀ X).hom ≫
        (counitIso I m₀ ((fiberFunctor I m₀).obj X)).hom =
      𝟙 ((fiberFunctor I m₀).obj X) :=
  ManifoldCat.hom_ext <| ContMDiffMap.ext fun (y : {x : X // X.anchor x = Codiscrete.mk m₀}) ↦
    (counitIso_hom_apply I m₀ ((fiberFunctor I m₀).obj X)
      ((fiberFunctor I m₀).map (unitIso I m₀ X).hom y)).trans <| congrArg Prod.snd <|
        ((unitIso I m₀ X).hom.isEquivariant.coe_fiberRestrict _ y).trans <|
          (unitIso_hom_apply I m₀ X y).trans (GroupoidAction.equivProdFiber_coe_self m₀ y)

/-- **Smooth actions of the pair groupoid are trivialisations, as categories.** For a point `m₀` of
`M`, taking the fibre over `m₀` is an equivalence from the category of smooth actions of the pair
groupoid of `M` and smooth equivariant maps to the category of manifolds and smooth maps. Its
inverse sends `F` to the product action on `M × F → M`, the unit is the trivialisation
`x ↦ (p x, (m₀, p x) · x)`, and the counit identifies the fibre of `M × F` over `m₀` with `F`. -/
@[expose]
def equivalence :
    LieGroupoidActionCat.{max u u', v, w} I (I.prod I) (Codiscrete M) ≌
      ManifoldCat.{max u u', 0, 0} where
  functor := fiberFunctor I m₀
  inverse := prodFunctor I
  unitIso := NatIso.ofComponents (unitIso I m₀) (unitIso_hom_naturality I m₀)
  counitIso := NatIso.ofComponents (counitIso I m₀) (counitIso_hom_naturality I m₀)
  functor_unitIso_comp := fiberFunctor_map_unitIso_hom_comp I m₀

/-- The functor of the equivalence takes the fibre over `m₀`. -/
@[simp]
theorem equivalence_functor : (equivalence I m₀).functor = fiberFunctor I m₀ :=
  rfl

/-- The inverse of the equivalence takes products with `M`. -/
@[simp]
theorem equivalence_inverse : (equivalence I m₀).inverse = prodFunctor I :=
  rfl

/-- The unit of the equivalence is the trivialisation. -/
@[simp]
theorem equivalence_unitIso_hom_app
    (X : LieGroupoidActionCat.{max u u', v, w} I (I.prod I) (Codiscrete M)) :
    (equivalence I m₀).unitIso.hom.app X = (unitIso I m₀ X).hom :=
  rfl

/-- The inverse of the unit of the equivalence is the inverse of the trivialisation. -/
@[simp]
theorem equivalence_unitIso_inv_app
    (X : LieGroupoidActionCat.{max u u', v, w} I (I.prod I) (Codiscrete M)) :
    (equivalence I m₀).unitIso.inv.app X = (unitIso I m₀ X).inv :=
  rfl

/-- The counit of the equivalence identifies the fibre of `M × F` over `m₀` with `F`. -/
@[simp]
theorem equivalence_counitIso_hom_app (F : ManifoldCat.{max u u', 0, 0}) :
    (equivalence I m₀).counitIso.hom.app F = (counitIso I m₀ F).hom :=
  rfl

/-- The inverse of the counit of the equivalence sends `f` to `(m₀, f)`. -/
@[simp]
theorem equivalence_counitIso_inv_app (F : ManifoldCat.{max u u', 0, 0}) :
    (equivalence I m₀).counitIso.inv.app F = (counitIso I m₀ F).inv :=
  rfl

/-- Taking the fibre over `m₀` is an equivalence from smooth actions of the pair groupoid to
manifolds. -/
instance isEquivalence_fiberFunctor :
    (fiberFunctor I m₀ :
      LieGroupoidActionCat.{max u u', v, w} I (I.prod I) (Codiscrete M) ⥤ _).IsEquivalence :=
  (equivalence I m₀).isEquivalence_functor

/-- Over a nonempty base, `F ↦ M × F` is an equivalence onto the smooth actions of the pair
groupoid. -/
instance isEquivalence_prodFunctor [Nonempty M] :
    (prodFunctor (M := M) I : ManifoldCat.{max u u', 0, 0} ⥤ _).IsEquivalence :=
  (equivalence I (Classical.arbitrary M)).isEquivalence_inverse

/-- **Equivariant maps of products are products of maps.** Over a nonempty base, the functor
`F ↦ M × F` into smooth actions of the pair groupoid is fully faithful: every smooth equivariant
map `M × F → M × F'` is `(m, f) ↦ (m, g f)` for a unique smooth map `g : F → F'`, namely the
second component of its restriction to a slice `{m} × F`. -/
def prodFunctorFullyFaithful [Nonempty M] :
    (prodFunctor (M := M) I : ManifoldCat.{u', v', w'} ⥤ _).FullyFaithful where
  preimage φ := ManifoldCat.ofHom ⟨fun f ↦ (φ (Classical.arbitrary M, f)).2,
    contMDiff_snd.comp (φ.toContMDiffMap.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))⟩
  map_preimage φ := LieGroupoidActionCat.hom_ext fun q ↦
    (φ.isEquivariant.apply_codiscreteProd (Classical.arbitrary M) q).symm
  preimage_map _ := rfl

/-- Over a nonempty base, the functor `F ↦ M × F` is full. -/
instance full_prodFunctor [Nonempty M] :
    (prodFunctor (M := M) I : ManifoldCat.{u', v', w'} ⥤ _).Full :=
  (prodFunctorFullyFaithful I).full

/-- Over a nonempty base, the functor `F ↦ M × F` is faithful. -/
instance faithful_prodFunctor [Nonempty M] :
    (prodFunctor (M := M) I : ManifoldCat.{u', v', w'} ⥤ _).Faithful :=
  (prodFunctorFullyFaithful I).faithful

/-- A smooth equivariant map of products is `(m, f) ↦ (m, g f)` for the smooth map `g` given by
`prodFunctorFullyFaithful`. -/
theorem apply_eq_prodFunctorFullyFaithful_preimage [Nonempty M]
    {F F' : ManifoldCat.{u', v', w'}}
    (φ : (prodFunctor I).obj F ⟶ (prodFunctor (M := M) I).obj F') (q : M × F) :
    φ q = (q.1, (prodFunctorFullyFaithful I).preimage φ q.2) :=
  (congrArg (fun ψ : (prodFunctor I).obj F ⟶ (prodFunctor I).obj F' ↦ ψ q)
    ((prodFunctorFullyFaithful I).map_preimage φ)).symm

/-- The smooth map `g` with `φ = id × g` given by `prodFunctorFullyFaithful` is the second
component of `φ` along any slice `{m} × F`. -/
theorem prodFunctorFullyFaithful_preimage_apply [Nonempty M] {F F' : ManifoldCat.{u', v', w'}}
    (φ : (prodFunctor I).obj F ⟶ (prodFunctor (M := M) I).obj F') (m : M) (f : F) :
    (prodFunctorFullyFaithful I).preimage φ f = (φ (m, f)).2 :=
  (congrArg Prod.snd (apply_eq_prodFunctorFullyFaithful_preimage I φ (m, f))).symm

end Equivalence

end ProdFunctor

end TauCeti.PairGroupoid
