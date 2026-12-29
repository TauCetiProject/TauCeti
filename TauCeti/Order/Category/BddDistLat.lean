/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.Order.Category.BddDistLat
public import TauCeti.Order.Sublattice

/-!
# Filtered colimits of bounded distributive lattices

The forgetful functor from bounded distributive lattices to types reflects filtered colimits: a
cocone over a filtered diagram of bounded distributive lattices whose underlying cocone of types
is a colimit is a colimit cocone in `BddDistLat` (`BddDistLat.isColimitOfIsColimitForget`).

Any two elements of such a colimit come from a common stage of the diagram, where the bounded
lattice homomorphisms of the cocone carry their join and meet to the join and meet in the colimit.
Hence the map of sets out of the colimit induced by a cocone of bounded lattice homomorphisms is
itself a bounded lattice homomorphism. This is how a compatible family of bounded lattice
homomorphisms out of the stages is glued to a single one out of the colimit, as needed for
instance to describe the prime filters of a filtered colimit of lattices.

Every bounded distributive lattice is such a colimit: the colimit of its finite bounded
sublattices (`BddDistLat.finiteSublattices`,
`BddDistLat.isColimitForgetMapCoconeFiniteSublattices`).
-/

public section

universe u v w

open CategoryTheory Limits

namespace BddDistLat

variable {J : Type v} [Category.{w} J] {F : J ⥤ BddDistLat.{u}}
  {c : Cocone F} (hc : IsColimit ((forget BddDistLat).mapCocone c))

/-- The map of sets out of the cone point induced by a cocone `s`, through the colimit of types. -/
private noncomputable def descFun (s : Cocone F) : c.pt → s.pt :=
  fun x ↦ hc.desc ((forget BddDistLat).mapCocone s) x

private lemma descFun_ι_app (s : Cocone F) {j : J} (a : F.obj j) :
    descFun hc s (c.ι.app j a) = s.ι.app j a :=
  ConcreteCategory.congr_hom (hc.fac ((forget BddDistLat).mapCocone s) j) a

variable [IsFilteredOrEmpty J]

/-- The induced map of sets out of the cone point is a bounded lattice homomorphism, since any two
elements of the cone point come from a common stage. -/
private noncomputable def descHom (s : Cocone F) : BoundedLatticeHom c.pt s.pt where
  toFun := descFun hc s
  map_sup' x y := by
    obtain ⟨j, a, b, rfl, rfl⟩ : ∃ (j : J) (a b : F.obj j), c.ι.app j a = x ∧ c.ι.app j b = y :=
      Types.FilteredColimit.jointly_surjective_of_isColimit₂ hc x y
    have h : c.ι.app j a ⊔ c.ι.app j b = c.ι.app j (a ⊔ b) :=
      (map_sup (c.ι.app j).hom a b).symm
    rw [h, descFun_ι_app, descFun_ι_app, descFun_ι_app, map_sup]
  map_inf' x y := by
    obtain ⟨j, a, b, rfl, rfl⟩ : ∃ (j : J) (a b : F.obj j), c.ι.app j a = x ∧ c.ι.app j b = y :=
      Types.FilteredColimit.jointly_surjective_of_isColimit₂ hc x y
    have h : c.ι.app j a ⊓ c.ι.app j b = c.ι.app j (a ⊓ b) :=
      (map_inf (c.ι.app j).hom a b).symm
    rw [h, descFun_ι_app, descFun_ι_app, descFun_ι_app, map_inf]
  map_top' := by
    obtain ⟨j, -⟩ := Types.jointly_surjective_of_isColimit hc (⊤ : c.pt)
    rw [← map_top (c.ι.app j).hom, descFun_ι_app, map_top]
  map_bot' := by
    obtain ⟨j, -⟩ := Types.jointly_surjective_of_isColimit hc (⊥ : c.pt)
    rw [← map_bot (c.ι.app j).hom, descFun_ι_app, map_bot]

/-- A cocone over a filtered diagram of bounded distributive lattices is a colimit cocone as soon
as its underlying cocone of types is a colimit cocone. -/
noncomputable def isColimitOfIsColimitForget : IsColimit c :=
  IsColimit.ofFaithful (forget BddDistLat) hc (fun s ↦ ofHom (descHom hc s)) (fun _ ↦ rfl)

end BddDistLat

namespace BddDistLat

variable (L : BddDistLat.{u})

/-- The diagram of finite bounded sublattices of a bounded distributive lattice: a finite set is
sent to the bounded sublattice which it generates. -/
-- Exposed: the legs of `finiteSublatticesCocone` are described on these objects.
@[expose]
def finiteSublattices : Finset L ⥤ BddDistLat.{u} where
  obj s := BddDistLat.of (Sublattice.boundedClosure (s : Set L))
  map f := BddDistLat.ofHom
    (Sublattice.boundedClosureInclusion (Finset.coe_subset.2 (leOfHom f)))
  map_id _ := ConcreteCategory.hom_ext _ _ fun x ↦
    Subtype.ext (Sublattice.coe_boundedClosureInclusion_apply _ x)
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext <|
    (Sublattice.coe_boundedClosureInclusion_apply _ x).trans <|
      ((Sublattice.coe_boundedClosureInclusion_apply _ _).trans
        (Sublattice.coe_boundedClosureInclusion_apply _ x)).symm

/-- The transition maps of the finite bounded sublattices do not change the underlying element. -/
@[simp]
theorem finiteSublattices_map_apply_coe {s t : Finset L} (f : s ⟶ t)
    (x : (finiteSublattices L).obj s) : ((finiteSublattices L).map f x).val = x.val :=
  Sublattice.coe_boundedClosureInclusion_apply _ x

/-- The finite bounded sublattices are finite. -/
instance (s : Finset L) : Finite ((finiteSublattices L).obj s) :=
  (Sublattice.finite_boundedClosure s.finite_toSet).to_subtype

/-- The inclusions of the finite bounded sublattices. -/
-- Exposed: the point of this cocone is `L` by definition.
@[expose]
def finiteSublatticesCocone : Cocone (finiteSublattices L) where
  pt := L
  ι :=
    { app s := BddDistLat.ofHom (Sublattice.boundedClosureSubtype (s : Set L))
      naturality _ t f := ConcreteCategory.hom_ext _ _ fun x ↦
        (Sublattice.boundedClosureSubtype_apply (s := (t : Set L)) _).trans <|
          (finiteSublattices_map_apply_coe L f x).trans
            (Sublattice.boundedClosureSubtype_apply x).symm }

@[simp]
theorem finiteSublatticesCocone_pt : (finiteSublatticesCocone L).pt = L :=
  (rfl)

/-- The inclusion of a finite bounded sublattice sends an element to its underlying element. -/
theorem finiteSublatticesCocone_ι_app_apply (s : Finset L) (x : (finiteSublattices L).obj s) :
    (finiteSublatticesCocone L).ι.app s x = x.val :=
  Sublattice.boundedClosureSubtype_apply (s := (s : Set L)) x

/-- The inclusion of a finite bounded sublattice is injective. -/
theorem finiteSublatticesCocone_ι_app_injective (s : Finset L) :
    Function.Injective ((finiteSublatticesCocone L).ι.app s) :=
  Sublattice.boundedClosureSubtype_injective (s : Set L)

/-- The image of the inclusion of a finite bounded sublattice is the lattice closure of its
generators together with `⊥` and `⊤`. -/
theorem range_finiteSublatticesCocone_ι_app (s : Finset L) :
    Set.range ((finiteSublatticesCocone L).ι.app s) =
      latticeClosure (insert ⊥ (insert ⊤ (s : Set L))) :=
  (congrArg Set.range (funext (finiteSublatticesCocone_ι_app_apply L s))).trans <|
    Subtype.range_coe.trans (Sublattice.coe_boundedClosure _)

/-- A bounded distributive lattice is the colimit of its finite bounded sublattices, already on
underlying types. -/
noncomputable def isColimitForgetMapCoconeFiniteSublattices :
    IsColimit ((forget BddDistLat).mapCocone (finiteSublatticesCocone L)) := by
  classical
  refine Types.FilteredColimit.isColimitOf _ _ (fun x ↦ ?_) fun i j x y h ↦ ?_
  · have hx : x ∈ Sublattice.boundedClosure (({x} : Finset L) : Set L) :=
      Sublattice.subset_boundedClosure (Finset.mem_coe.2 (Finset.mem_singleton_self x))
    exact ⟨{x}, ⟨x, hx⟩, (finiteSublatticesCocone_ι_app_apply L {x} ⟨x, hx⟩).symm⟩
  · have hxy : x.val = y.val := (finiteSublatticesCocone_ι_app_apply L i x).symm.trans
      (h.trans (finiteSublatticesCocone_ι_app_apply L j y))
    exact ⟨i ∪ j, homOfLE Finset.subset_union_left, homOfLE Finset.subset_union_right,
      Subtype.ext <| (finiteSublattices_map_apply_coe L _ x).trans <|
        hxy.trans (finiteSublattices_map_apply_coe L _ y).symm⟩

end BddDistLat
