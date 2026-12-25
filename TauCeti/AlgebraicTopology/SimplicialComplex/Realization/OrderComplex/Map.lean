/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.LinearExtension.Homeomorph
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.OrderComplex.Basic

/-!
# Realizations of monotone maps of order complexes

A monotone map `f : P →o Q` induces the simplicial map `orderComplexMap f`, whose realization
`|Δ P| → |Δ Q|` pushes barycentric weights forward along `f`, adding the weights of vertices
with one image. So the least vertex of the image of `x` is `f` of the least vertex of `x`
(`leastVertex_realizationMap_orderComplexMap`): the realization sends the dual cell of `p` into the
dual cell of `f p`. A map of realizations with this property *carries cells along* `f`
(`CarriesCells`); the notion is closed under identity, composition and, for homeomorphisms along
bijections, inverse. On a finite poset the realization of `f` is PL in barycentric coordinates
(`PreAbstractSimplicialComplex.SimplicialMap.isPLOnCoords_realizationMap`). An order isomorphism
`e` realizes to a homeomorphism (`orderComplexRealizationHomeomorph`) that is bi-PL, with no
finiteness assumption (`isPLHomeomorph_orderComplexRealizationHomeomorph`), and carries cells
along `e` (`carriesCells_orderComplexRealizationHomeomorph`). For linear embeddings with one image
of the realizations of two finite posets, the homeomorphism `linearExtensionHomeomorph` they
induce carries cells along `g` exactly when any two points with one image have least vertices
related by `g` (`carriesCells_linearExtensionHomeomorph_iff`).

The source may be a preorder, but the target is a partial order wherever a least vertex is
identified: in a preorder the least vertex is a choice among possibly several least elements of the
support, which a map need not respect.

## Main declarations

All in the namespace `TauCeti.AbstractSimplicialComplex`:

* `CarriesCells`, `carriesCells_iff`, `CarriesCells.leastVertex_apply`, `carriesCells_id`,
  `CarriesCells.comp`, `CarriesCells.mapsTo_dualCell`, `CarriesCells.preimage_preimage_leastVertex`,
  `CarriesCells.image_preimage_leastVertex`, `CarriesCells.symm`.
* `leastVertex_realizationMap_orderComplexMap`, `carriesCells_realizationMap_orderComplexMap`,
  `mapsTo_dualCell_realizationMap_orderComplexMap`.
* `orderComplexRealizationHomeomorph`, `orderComplexRealizationHomeomorph_symm`,
  `isPLHomeomorph_orderComplexRealizationHomeomorph`,
  `carriesCells_orderComplexRealizationHomeomorph`.
* `carriesCells_linearExtensionHomeomorph_iff`.

## References

* Y. Wei, *Framed combinatorial constructions of embedded manifolds*, transfer thesis (adapted
  from the order-cell maps of realizations of truss bundles).
-/

public section

noncomputable section

open Set PreAbstractSimplicialComplex

namespace TauCeti.AbstractSimplicialComplex

open _root_.AbstractSimplicialComplex _root_.AbstractSimplicialComplex.Realization

section Preorder

variable {P Q R : Type*} [Preorder P] [Preorder Q] [Preorder R]

/-- `H` **carries cells along** `g`: the least vertex of `H x` is `g` of the least vertex of `x`,
so `H` maps the dual cell of `p` into the dual cell of `g p`. -/
def CarriesCells (g : P → Q)
    (H : Realization (orderComplex P) → Realization (orderComplex Q)) : Prop :=
  ∀ x, (H x).leastVertex = g x.leastVertex

/-- The defining characterization of `CarriesCells`. -/
theorem carriesCells_iff {g : P → Q}
    {H : Realization (orderComplex P) → Realization (orderComplex Q)} :
    CarriesCells g H ↔ ∀ x, (H x).leastVertex = g x.leastVertex :=
  Iff.rfl

/-- A map carrying cells along `g` sends the least vertex of `x` to `g` of the least vertex of
`x`. -/
theorem CarriesCells.leastVertex_apply {g : P → Q}
    {H : Realization (orderComplex P) → Realization (orderComplex Q)} (hH : CarriesCells g H)
    (x : Realization (orderComplex P)) : (H x).leastVertex = g x.leastVertex :=
  hH x

/-- The identity carries cells along the identity. -/
theorem carriesCells_id : CarriesCells (id : P → P) id := fun _ => rfl

/-- Maps carrying cells compose, along the composite. -/
theorem CarriesCells.comp {g' : Q → R} {g : P → Q}
    {G : Realization (orderComplex Q) → Realization (orderComplex R)}
    {H : Realization (orderComplex P) → Realization (orderComplex Q)} (hG : CarriesCells g' G)
    (hH : CarriesCells g H) : CarriesCells (g' ∘ g) (G ∘ H) := fun x => by
  simp only [Function.comp_apply, hG (H x), hH x]

/-- A map carrying cells along `g` sends the dual cell of `p` into the dual cell of `g p`. -/
theorem CarriesCells.mapsTo_dualCell {g : P → Q}
    {H : Realization (orderComplex P) → Realization (orderComplex Q)} (hH : CarriesCells g H)
    (p : P) : MapsTo H (dualCell p) (dualCell (g p)) :=
  fun x hx => mem_dualCell.mpr ((hH x).trans (congrArg g (mem_dualCell.mp hx)))

/-- A map carrying cells along `g` pulls the dual cells over `A` back to those over `g⁻¹ A`. -/
theorem CarriesCells.preimage_preimage_leastVertex {g : P → Q}
    {H : Realization (orderComplex P) → Realization (orderComplex Q)} (hH : CarriesCells g H)
    (A : Set Q) : H ⁻¹' (leastVertex ⁻¹' A) = leastVertex ⁻¹' (g ⁻¹' A) := by
  ext x
  simp only [mem_preimage, hH x]

/-- A surjection carrying cells along `g` sends the dual cells over `g⁻¹ A` onto those over
`A`. -/
theorem CarriesCells.image_preimage_leastVertex {g : P → Q}
    {H : Realization (orderComplex P) → Realization (orderComplex Q)} (hH : CarriesCells g H)
    (hs : Function.Surjective H) (A : Set Q) :
    H '' (leastVertex ⁻¹' (g ⁻¹' A)) = leastVertex ⁻¹' A := by
  rw [← hH.preimage_preimage_leastVertex, image_preimage_eq _ hs]

/-- The inverse of a homeomorphism carrying cells along a bijection carries cells along the
inverse bijection. -/
theorem CarriesCells.symm {e : P ≃ Q}
    {H : Realization (orderComplex P) ≃ₜ Realization (orderComplex Q)} (hH : CarriesCells e H) :
    CarriesCells e.symm H.symm := fun y => by
  have := hH (H.symm y)
  rw [H.apply_symm_apply] at this
  rw [this, Equiv.symm_apply_apply]

end Preorder

section Map

variable {P Q : Type*} [Preorder P] [PartialOrder Q] [DecidableEq Q]

/-- The least vertex of the image of `x` under the realization of `f` is `f` of the least vertex
of `x`. -/
@[simp]
theorem leastVertex_realizationMap_orderComplexMap (f : P →o Q)
    (x : Realization (orderComplex P)) :
    ((orderComplexMap f).realizationMap x).leastVertex = f x.leastVertex := by
  refine (eq_leastVertex _ ?_ ?_).symm
  · rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap,
      coe_orderComplexMap]
    exact Finset.mem_image_of_mem _ x.leastVertex_mem_support
  · intro q hq
    rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap,
      coe_orderComplexMap, Finset.mem_image] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact f.monotone (x.leastVertex_le hp)

/-- The realization of a monotone map carries cells along it. -/
theorem carriesCells_realizationMap_orderComplexMap (f : P →o Q) :
    CarriesCells f (orderComplexMap f).realizationMap :=
  leastVertex_realizationMap_orderComplexMap f

/-- The realization of `f` sends the dual cell of `p` into the dual cell of `f p`. -/
theorem mapsTo_dualCell_realizationMap_orderComplexMap (f : P →o Q) (p : P) :
    MapsTo (orderComplexMap f).realizationMap (dualCell p) (dualCell (f p)) :=
  (carriesCells_realizationMap_orderComplexMap f).mapsTo_dualCell p

end Map

/-! ### Order isomorphisms -/

section Preorder

variable {P Q : Type*} [Preorder P] [Preorder Q] [DecidableEq P] [DecidableEq Q]

/-- An order isomorphism realizes to a homeomorphism of the realizations of the order
complexes. -/
def orderComplexRealizationHomeomorph (e : P ≃o Q) :
    Realization (orderComplex P) ≃ₜ Realization (orderComplex Q) :=
  (orderComplexMap e.toOrderHom).realizationHomeomorph (orderComplexMap e.symm.toOrderHom)
    (orderComplexMap_symm_comp_orderComplexMap e) (orderComplexMap_comp_orderComplexMap_symm e)

/-- The realization homeomorphism of `e` is the realization of the simplicial map of `e`. -/
@[simp]
theorem orderComplexRealizationHomeomorph_apply (e : P ≃o Q) (x : Realization (orderComplex P)) :
    orderComplexRealizationHomeomorph e x = (orderComplexMap e.toOrderHom).realizationMap x :=
  SimplicialMap.realizationHomeomorph_apply _ _ _ _ x

/-- The inverse of the realization homeomorphism of `e` is the realization of the simplicial map
of `e.symm`. It is not a simp lemma: simp rewrites the inverse with
`orderComplexRealizationHomeomorph_symm` and then applies
`orderComplexRealizationHomeomorph_apply`. -/
theorem orderComplexRealizationHomeomorph_symm_apply (e : P ≃o Q)
    (y : Realization (orderComplex Q)) :
    (orderComplexRealizationHomeomorph e).symm y =
      (orderComplexMap e.symm.toOrderHom).realizationMap y :=
  SimplicialMap.realizationHomeomorph_symm_apply _ _ _ _ y

/-- The inverse of the realization homeomorphism of `e` is the realization homeomorphism of
`e.symm`. -/
@[simp]
theorem orderComplexRealizationHomeomorph_symm (e : P ≃o Q) :
    (orderComplexRealizationHomeomorph e).symm = orderComplexRealizationHomeomorph e.symm :=
  Homeomorph.ext fun y => by
    rw [orderComplexRealizationHomeomorph_symm_apply, orderComplexRealizationHomeomorph_apply]

/-- The realization of an order isomorphism is a bi-PL homeomorphism. The orders need not be
finite. -/
theorem isPLHomeomorph_orderComplexRealizationHomeomorph (e : P ≃o Q) :
    IsPLHomeomorph (orderComplexRealizationHomeomorph e) :=
  SimplicialMap.isPLHomeomorph_realizationHomeomorph _ _ _ _

end Preorder

section PartialOrder

variable {P Q : Type*} [Preorder P] [PartialOrder Q] [DecidableEq P] [DecidableEq Q]

/-- The realization of an order isomorphism carries cells along it. -/
theorem carriesCells_orderComplexRealizationHomeomorph (e : P ≃o Q) :
    CarriesCells e (orderComplexRealizationHomeomorph e) := fun x => by
  rw [orderComplexRealizationHomeomorph_apply, leastVertex_realizationMap_orderComplexMap,
    OrderIso.coe_toOrderHom]

end PartialOrder

/-! ### Linear embeddings with one image -/

section LinearExtension

variable {P Q E : Type*} [Preorder P] [Preorder Q] [Finite P] [Finite Q] [AddCommGroup E]
  [Module ℝ E] [TopologicalSpace E] [T2Space E] [ContinuousAdd E] [ContinuousSMul ℝ E]
  {p : P → E} {q : Q → E} (hp : Function.Injective ((orderComplex P).linearExtension p))
  (hq : Function.Injective ((orderComplex Q).linearExtension q))
  (h : range ((orderComplex P).linearExtension p) = range ((orderComplex Q).linearExtension q))

/-- The homeomorphism of linear embeddings with one image carries cells along `g` exactly when
any two points with one image have least vertices related by `g`. -/
theorem carriesCells_linearExtensionHomeomorph_iff {g : P → Q} :
    CarriesCells g (linearExtensionHomeomorph hp hq h) ↔
      ∀ (x : Realization (orderComplex P)) (y : Realization (orderComplex Q)),
        (orderComplex Q).linearExtension q y = (orderComplex P).linearExtension p x →
          y.leastVertex = g x.leastVertex := by
  refine ⟨fun hg x y hxy => ?_, fun hg x => hg x _ (linearExtension_linearExtensionHomeomorph ..)⟩
  rw [← (linearExtensionHomeomorph_eq_iff hp hq h).mpr hxy]
  exact hg x

end LinearExtension

end TauCeti.AbstractSimplicialComplex
