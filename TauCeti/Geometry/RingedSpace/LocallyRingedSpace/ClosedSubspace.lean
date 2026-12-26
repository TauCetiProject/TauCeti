/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.Quotient
public import TauCeti.Topology.Sheaves.Stalks.Pullback

/-!
# The closed subspace of a locally ringed space cut out by an ideal sheaf

Let `X` be a locally ringed space and `𝒥 ⊆ O_X` an ideal sheaf. Its support `Z = X.support 𝒥`, the
set of points near which `𝒥` is nowhere the unit ideal, is closed, and it is the support of the
quotient sheaf `O_X ⧸ 𝒥`. The closed subspace cut out by `𝒥` is the locally ringed space
`X.closedSubspace 𝒥 = (Z, ι⁻¹(O_X ⧸ 𝒥))`, where `ι : Z → X` is the inclusion and `ι⁻¹` the inverse
image of sheaves; its stalk at `z` is the stalk `(O_X ⧸ 𝒥)_z` of the quotient sheaf
(`closedSubspaceStalkIso`). Nilpotents are kept: nothing is radicalized. Unlike
`AlgebraicGeometry.LocallyRingedSpace.quotient`, which needs `𝒥` to be a proper ideal over every
nonempty open set, no condition on `𝒥` is imposed.

The canonical morphism `X.closedSubspaceι 𝒥 : X.closedSubspace 𝒥 ⟶ X` is the inclusion on points,
with the projection `O_X ⟶ O_X ⧸ 𝒥` followed by the unit `O_X ⧸ 𝒥 ⟶ ι_* ι⁻¹(O_X ⧸ 𝒥)` as sheaf
map. It

* is a closed embedding on points, with image the support of `𝒥`
  (`isClosedEmbedding_closedSubspaceι_base`, `range_closedSubspaceι_base`);
* is surjective on stalks (`closedSubspaceι_stalkMap_surjective`);
* has kernel `𝒥`: a section of `O_X` maps to zero exactly when it is a section of `𝒥`
  (`closedSubspaceι_c_app_eq_zero_iff`).

A morphism of locally ringed spaces `g : T ⟶ X` whose sheaf map kills `𝒥` sends every point into the
support of `𝒥` (`base_mem_support`) and factors uniquely through `X.closedSubspaceι 𝒥`
(`closedSubspaceLift`, `closedSubspaceLift_closedSubspaceι`, `closedSubspaceι_hom_ext`). The sheaf
map of the factorization corresponds, under the adjunction between inverse and direct images along
`ι`, to the morphism `O_X ⧸ 𝒥 ⟶ g_* O_T` induced by the sheaf map of `g` (`closedSubspaceLift_c`).
The three properties above determine the closed subspace: a morphism `g : T ⟶ X` which is a closed
embedding on points, is surjective on stalks and has kernel exactly `𝒥` induces an isomorphism
`T ≅ X.closedSubspace 𝒥` over `X` (`isIso_closedSubspaceLift`).

Equivalently, `g` factors through `X.closedSubspaceι 𝒥` exactly when its sheaf map kills `𝒥`
(`exists_comp_closedSubspaceι_eq_iff`). Ideal sheaves with proper support arise, for instance, as
the ideals cutting out closed analytic subspaces of complex analytic spaces.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. I, §4.1 (the closed
  subprescheme defined by an ideal sheaf).
* The Stacks Project, Chapter Schemes, Section 26.4 (closed immersions of locally ringed spaces).
-/

public section

open CategoryTheory TopologicalSpace Opposite Topology
open TauCeti.SheafOfModules

namespace AlgebraicGeometry.LocallyRingedSpace

universe u

variable (X : LocallyRingedSpace.{u}) (𝒥 : (SheafOfModules.unit (ringCatSheaf X.sheaf)).Submodule)

/-! ### The closed subspace -/

/-- The inclusion of the support of `𝒥` into `X`, the map on points of `X.closedSubspaceι 𝒥`. -/
@[expose] noncomputable def supportι : TopCat.of (X.support 𝒥) ⟶ X.toTopCat :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩

/-- The inclusion of the support sends a point to itself. -/
@[simp]
theorem supportι_apply (z : X.support 𝒥) : X.supportι 𝒥 z = z.val :=
  (rfl)

/-- The closed subspace `(Z, ι⁻¹(O_X ⧸ 𝒥))` of a locally ringed space `X` cut out by an ideal sheaf
`𝒥`, on the support `Z` of `𝒥`, where `ι` is the inclusion `X.supportι 𝒥`. -/
@[expose] noncomputable def closedSubspace : LocallyRingedSpace.{u} where
  carrier := TopCat.of (X.support 𝒥)
  presheaf := ((TopCat.Sheaf.pullback CommRingCat.{u} (X.supportι 𝒥)).obj 𝒥.quotient).obj
  IsSheaf := ((TopCat.Sheaf.pullback CommRingCat.{u} (X.supportι 𝒥)).obj 𝒥.quotient).property
  isLocalRing z :=
    have : IsLocalRing ((TopCat.Sheaf.presheaf 𝒥.quotient).stalk (X.supportι 𝒥 z)) :=
      isLocalRing_stalk_quotient z.property
    have e := (TopCat.Sheaf.stalkPullbackIso CommRingCat.{u} (X.supportι 𝒥) 𝒥.quotient
      z).commRingCatIsoToRingEquiv
    have : Nontrivial (((TopCat.Sheaf.pullback CommRingCat.{u} (X.supportι 𝒥)).obj
        𝒥.quotient).presheaf.stalk z) :=
      e.symm.surjective.nontrivial
    IsLocalRing.of_surjective' e.toRingHom e.surjective

/-- The points of the closed subspace are the points of the support of `𝒥`. -/
@[simp]
theorem closedSubspace_carrier : (X.closedSubspace 𝒥).carrier = TopCat.of (X.support 𝒥) :=
  (rfl)

/-- The structure sheaf of the closed subspace is the inverse image `ι⁻¹(O_X ⧸ 𝒥)` along the
inclusion of the support. -/
@[simp]
theorem closedSubspace_presheaf : (X.closedSubspace 𝒥).presheaf =
    ((TopCat.Sheaf.pullback CommRingCat.{u} (X.supportι 𝒥)).obj 𝒥.quotient).obj :=
  (rfl)

/-- **The stalks of the closed subspace.** The stalk of the closed subspace at a point `z` of the
support of `𝒥` is the stalk of `O_X ⧸ 𝒥` at `z`. -/
noncomputable def closedSubspaceStalkIso (z : X.support 𝒥) :
    TopCat.Presheaf.stalk (C := CommRingCat) 𝒥.quotient.obj z.val ≅
      (X.closedSubspace 𝒥).presheaf.stalk z :=
  TopCat.Sheaf.stalkPullbackIso CommRingCat.{u} (X.supportι 𝒥) 𝒥.quotient z

/-- The identification of the stalks of the closed subspace is the comparison
`TopCat.Sheaf.stalkPullbackIso` between the stalks of an inverse image sheaf and of the original
sheaf, along the inclusion of the support. -/
theorem closedSubspaceStalkIso_eq (z : X.support 𝒥) :
    X.closedSubspaceStalkIso 𝒥 z =
      TopCat.Sheaf.stalkPullbackIso CommRingCat.{u} (X.supportι 𝒥) 𝒥.quotient z :=
  (rfl)

/-! ### The inclusion into `X` -/

/-- The adjunction between inverse and direct images along the inclusion of the support. -/
private noncomputable abbrev supportAdj :=
  TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} (X.supportι 𝒥)

/-- The morphism of presheafed spaces underlying `closedSubspaceι`. -/
private noncomputable def closedSubspaceιHom :
    (X.closedSubspace 𝒥).toPresheafedSpace ⟶ X.toPresheafedSpace where
  base := X.supportι 𝒥
  c := 𝒥.toQuotient.hom ≫ ((supportAdj X 𝒥).unit.app 𝒥.quotient).hom

/-- The stalk maps of `closedSubspaceιHom` are the projections `O_{X,z} ⟶ (O_X ⧸ 𝒥)_z` followed
by the identification `closedSubspaceStalkIso`. -/
private theorem closedSubspaceιHom_stalkMap (z : X.support 𝒥) :
    (closedSubspaceιHom X 𝒥).stalkMap z =
      (TopCat.Presheaf.stalkFunctor CommRingCat z.val).map 𝒥.toQuotient.hom ≫
        (X.closedSubspaceStalkIso 𝒥 z).hom := by
  -- the stalk map is, by definition, the stalk of the sheaf map followed by `stalkPushforward`;
  -- the sheaf map is the projection followed by the unit, whose stalk followed by
  -- `stalkPushforward` is `stalkPullbackIso`
  exact (congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·)
      (TopCat.Sheaf.stalkFunctor_map_unit_comp_stalkPushforward CommRingCat (X.supportι 𝒥) _ z)))

/-- The stalk maps of `closedSubspaceιHom` are surjective. -/
private theorem closedSubspaceιHom_stalkMap_surjective (z : X.support 𝒥) :
    Function.Surjective ((closedSubspaceιHom X 𝒥).stalkMap z) := by
  rw [closedSubspaceιHom_stalkMap]
  intro c
  obtain ⟨a, rfl⟩ := (X.closedSubspaceStalkIso 𝒥 z).commRingCatIsoToRingEquiv.surjective c
  obtain ⟨b, rfl⟩ := stalkFunctor_map_toQuotient_surjective X 𝒥 z.val a
  exact ⟨b, ConcreteCategory.comp_apply _ _ b⟩

/-- The canonical morphism `X.closedSubspace 𝒥 ⟶ X`: the inclusion of the support of `𝒥` on
points, with the projection `O_X ⟶ O_X ⧸ 𝒥` followed by the unit
`O_X ⧸ 𝒥 ⟶ ι_* ι⁻¹(O_X ⧸ 𝒥)` as sheaf map. -/
@[expose] noncomputable def closedSubspaceι : X.closedSubspace 𝒥 ⟶ X where
  base := X.supportι 𝒥
  c := 𝒥.toQuotient.hom ≫ ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
    (X.supportι 𝒥)).unit.app 𝒥.quotient).hom
  prop z := by exact IsLocalHom.of_surjective _ (closedSubspaceιHom_stalkMap_surjective X 𝒥 z)

/-- The morphism of presheafed spaces underlying `closedSubspaceι` is `closedSubspaceιHom`. -/
private theorem closedSubspaceι_toHom : (X.closedSubspaceι 𝒥).toHom = closedSubspaceιHom X 𝒥 :=
  (rfl)

/-- The sheaf map of the canonical morphism to `X` is the projection `O_X ⟶ O_X ⧸ 𝒥` followed by
the unit of the adjunction between inverse and direct images along the inclusion of the support. -/
@[simp]
theorem closedSubspaceι_c : (X.closedSubspaceι 𝒥).c = 𝒥.toQuotient.hom ≫
    ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} (X.supportι 𝒥)).unit.app
      𝒥.quotient).hom :=
  (rfl)

/-- The canonical morphism to `X` is the inclusion on points. -/
@[simp]
theorem closedSubspaceι_base_apply (z : X.closedSubspace 𝒥) :
    (X.closedSubspaceι 𝒥).base z = z.val :=
  (rfl)

/-- **The stalk maps of the inclusion.** The stalk map of the canonical morphism to `X` at `z` is
the projection `O_{X,z} ⟶ (O_X ⧸ 𝒥)_z` followed by `closedSubspaceStalkIso`. -/
theorem closedSubspaceι_stalkMap (z : X.support 𝒥) :
    (X.closedSubspaceι 𝒥).stalkMap z =
      (TopCat.Presheaf.stalkFunctor CommRingCat z.val).map 𝒥.toQuotient.hom ≫
        (X.closedSubspaceStalkIso 𝒥 z).hom :=
  closedSubspaceιHom_stalkMap X 𝒥 z

/-- The canonical morphism to `X` is surjective on stalks. -/
theorem closedSubspaceι_stalkMap_surjective (z : X.closedSubspace 𝒥) :
    Function.Surjective ((X.closedSubspaceι 𝒥).stalkMap z) :=
  closedSubspaceιHom_stalkMap_surjective X 𝒥 z

/-- The canonical morphism to `X` has image the support of `𝒥`. -/
@[simp]
theorem range_closedSubspaceι_base : Set.range (X.closedSubspaceι 𝒥).base = X.support 𝒥 :=
  Subtype.range_coe

/-- The canonical morphism to `X` is a closed embedding on points. -/
theorem isClosedEmbedding_closedSubspaceι_base :
    IsClosedEmbedding (X.closedSubspaceι 𝒥).base :=
  isClosed_support.isClosedEmbedding_subtypeVal

/-- **The kernel of the inclusion.** A section of `O_X` maps to zero on the closed subspace exactly
when it is a section of `𝒥`. -/
theorem closedSubspaceι_c_app_eq_zero_iff {U : Opens X} {s : X.presheaf.obj (op U)} :
    (X.closedSubspaceι 𝒥).c.app (op U) s = 0 ↔ s ∈ 𝒥.sections (op U) := by
  rw [← SheafOfModules.Submodule.toQuotient_app_eq_zero_iff 𝒥]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- the class of `s` in `O_X ⧸ 𝒥` has zero germs at the points of the support, because the unit
    -- is the identity on stalks there, and the other stalks of `O_X ⧸ 𝒥` are zero
    refine TopCat.Presheaf.section_ext 𝒥.quotient U _ 0 fun x hxU ↦ ?_
    rw [map_zero]
    by_cases hx : x ∈ X.support 𝒥
    · have hg := TopCat.Sheaf.pullbackPushforwardAdjunction_unit_app_hom_app_germ_apply
        CommRingCat.{u} (X.supportι 𝒥) 𝒥.quotient U ⟨x, hx⟩ hxU (𝒥.toQuotient.hom.app (op U) s)
      have h0 := congrArg (((TopCat.Sheaf.pullback CommRingCat.{u} (X.supportι 𝒥)).obj
        𝒥.quotient).presheaf.germ ((Opens.map (X.supportι 𝒥)).obj U) ⟨x, hx⟩ hxU) h
      -- `h0` is about the germ of `(X.closedSubspaceι 𝒥).c.app (op U) s`, which by
      -- `closedSubspaceι_c`, `NatTrans.comp_app` and `comp_apply` is by definition the unit applied
      -- to the class of `s`, the left side of `hg`. These cannot be rewritten in `h` or `h0` (nor
      -- can `map_zero`): the codomain of the composite is only definitionally the direct image of
      -- the inverse image, so the rewritten term is not type-correct. So `trans` matches the two
      -- up to definitional equality.
      have h1 := hg.symm.trans (h0.trans (map_zero _))
      exact (X.closedSubspaceStalkIso 𝒥 ⟨x, hx⟩).commRingCatIsoToRingEquiv.injective
        (h1.trans (map_zero _).symm)
    · have := not_nontrivial_iff_subsingleton.mp (mt (nontrivial_stalk_quotient_iff x).mp hx)
      exact Subsingleton.elim _ _
  · rw [closedSubspaceι_c, NatTrans.comp_app]
    exact (congrArg (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
      (X.supportι 𝒥)).unit.app 𝒥.quotient).hom.app (op U)) h).trans (map_zero _)

/-! ### The universal property -/

variable {X 𝒥} {T : LocallyRingedSpace.{u}}

/-- A morphism of locally ringed spaces whose sheaf map kills `𝒥` sends every point into the support
of `𝒥`. -/
theorem base_mem_support (g : T ⟶ X)
    (hg : ∀ (U : Opens X) (s : X.presheaf.obj (op U)), s ∈ 𝒥.sections (op U) →
      g.c.app (op U) s = 0) (t : T) :
    g.base t ∈ X.support 𝒥 := by
  refine mem_support_iff.mpr fun U htU hU ↦ ?_
  -- otherwise `1 ∈ 𝒥` over `U` is killed by `g`, so `1 = 0` in the local ring of `T` at `t`
  have h1 : g.c.app (op U) 1 = 0 := hg U 1 ((Ideal.eq_top_iff_one _).mp hU)
  rw [map_one] at h1
  have h0 := congrArg (T.presheaf.germ ((Opens.map g.base).obj U) t htU) h1
  rw [map_one, map_zero] at h0
  exact one_ne_zero h0

/-- The map on points of `closedSubspaceLift`. -/
private noncomputable def liftBase (g : T ⟶ X)
    (hg : ∀ (U : Opens X) (s : X.presheaf.obj (op U)), s ∈ 𝒥.sections (op U) →
      g.c.app (op U) s = 0) :
    T.toTopCat ⟶ TopCat.of (X.support 𝒥) :=
  TopCat.ofHom ⟨fun t ↦ ⟨g.base t, base_mem_support g hg t⟩, g.base.hom.continuous.subtype_mk _⟩

/-- `liftBase` followed by the inclusion of the support is the map on points of `g`. -/
private theorem liftBase_comp_supportι (g : T ⟶ X)
    (hg : ∀ (U : Opens X) (s : X.presheaf.obj (op U)), s ∈ 𝒥.sections (op U) →
      g.c.app (op U) s = 0) :
    liftBase g hg ≫ X.supportι 𝒥 = g.base :=
  (rfl)

/-- The morphism `O_X ⧸ 𝒥 ⟶ g_* O_T` induced by the sheaf map of `g`, written as a morphism to the
direct image along the inclusion of the support of the direct image along `liftBase`. -/
private noncomputable def liftSheafHom (g : T ⟶ X)
    (hg : ∀ (U : Opens X) (s : X.presheaf.obj (op U)), s ∈ 𝒥.sections (op U) →
      g.c.app (op U) s = 0) :
    𝒥.quotient ⟶ (TopCat.Sheaf.pushforward CommRingCat.{u} (X.supportι 𝒥)).obj
      ((TopCat.Sheaf.pushforward CommRingCat.{u} (liftBase g hg)).obj T.sheaf) :=
  𝒥.quotientLift ⟨g.c⟩ (le_idealKernel_c g hg)

/-- The morphism of presheafed spaces underlying `closedSubspaceLift`: its sheaf map corresponds to
`liftSheafHom` under the adjunction between inverse and direct images along the inclusion. -/
private noncomputable def liftHom (g : T ⟶ X)
    (hg : ∀ (U : Opens X) (s : X.presheaf.obj (op U)), s ∈ 𝒥.sections (op U) →
      g.c.app (op U) s = 0) :
    T.toPresheafedSpace ⟶ (X.closedSubspace 𝒥).toPresheafedSpace where
  base := liftBase g hg
  c := (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} (X.supportι 𝒥)).homEquiv _
    _).symm (liftSheafHom g hg)).hom

/-- A composite with `closedSubspaceιHom` has as sheaf map the sheaf map of `closedSubspaceιHom`
followed by the direct image of the sheaf map of the first factor. This holds by definition of
composition of presheafed spaces; all identifications of such composites go through it. -/
private theorem comp_closedSubspaceιHom
    (f : T.toPresheafedSpace ⟶ (X.closedSubspace 𝒥).toPresheafedSpace) :
    f ≫ closedSubspaceιHom X 𝒥 = PresheafedSpace.Hom.mk (f.base ≫ X.supportι 𝒥)
      ((closedSubspaceιHom X 𝒥).c ≫
        (TopCat.Presheaf.pushforward CommRingCat (X.supportι 𝒥)).map f.c) :=
  (rfl)

private theorem liftHom_comp_closedSubspaceιHom (g : T ⟶ X)
    (hg : ∀ (U : Opens X) (s : X.presheaf.obj (op U)), s ∈ 𝒥.sections (op U) →
      g.c.app (op U) s = 0) :
    liftHom g hg ≫ closedSubspaceιHom X 𝒥 = g.toHom := by
  -- the unit followed by the direct image of the adjoint of `liftSheafHom` is `liftSheafHom`, and
  -- the projection followed by `liftSheafHom` is the sheaf map of `g`
  have key : 𝒥.toQuotient ≫ (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
      (X.supportι 𝒥)).unit.app 𝒥.quotient ≫ (TopCat.Sheaf.pushforward CommRingCat.{u}
        (X.supportι 𝒥)).map (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
          (X.supportι 𝒥)).homEquiv _ _).symm (liftSheafHom g hg)) = ⟨g.c⟩ := by
    rw [← Adjunction.homEquiv_unit, Equiv.apply_symm_apply, liftSheafHom]
    -- the composite is taken in `TopCat.Sheaf`, whose category instance is that of `Sheaf` only
    -- after unfolding, so the lemma applies by `exact` and not by `rw`
    exact SheafOfModules.Submodule.toQuotient_quotientLift 𝒥 _ _
  rw [comp_closedSubspaceιHom]
  -- the maps on points agree by `liftBase_comp_supportι`, and the sheaf maps by `key`
  exact PresheafedSpace.hext _ _ (liftBase_comp_supportι g hg) (heq_of_eq (congrArg (·.hom) key))

/-- **The universal property of the closed subspace.** A morphism of locally ringed spaces
`g : T ⟶ X` whose sheaf map kills `𝒥` factors through `X.closedSubspace 𝒥`
(`closedSubspaceLift_closedSubspaceι`), uniquely (`closedSubspaceι_hom_ext`). -/
@[expose] noncomputable def closedSubspaceLift (g : T ⟶ X)
    (hg : ∀ (U : Opens X) (s : X.presheaf.obj (op U)), s ∈ 𝒥.sections (op U) →
      g.c.app (op U) s = 0) :
    T ⟶ X.closedSubspace 𝒥 :=
  let b : T.toTopCat ⟶ TopCat.of (X.support 𝒥) :=
    TopCat.ofHom ⟨fun t ↦ ⟨g.base t, base_mem_support g hg t⟩, g.base.hom.continuous.subtype_mk _⟩
  { base := b
    c := (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} (X.supportι 𝒥)).homEquiv
      𝒥.quotient ((TopCat.Sheaf.pushforward CommRingCat.{u} b).obj T.sheaf)).symm
        (𝒥.quotientLift ⟨g.c⟩ (le_idealKernel_c g hg))).hom
    -- the stalk map of `g` is the surjective stalk map of `closedSubspaceι` followed by that of
    -- the lift
    prop t := by
      exact isLocalHom_stalkMap_of_comp_eq_of_surjective (liftHom g hg) (X.closedSubspaceι 𝒥) g
        (liftHom_comp_closedSubspaceιHom g hg) t (closedSubspaceι_stalkMap_surjective X 𝒥 _) }

/-- The morphism of presheafed spaces underlying `closedSubspaceLift` is `liftHom`. -/
private theorem closedSubspaceLift_toHom (g : T ⟶ X)
    (hg : ∀ (U : Opens X) (s : X.presheaf.obj (op U)), s ∈ 𝒥.sections (op U) →
      g.c.app (op U) s = 0) :
    (closedSubspaceLift g hg).toHom = liftHom g hg :=
  (rfl)

/-- The lift sends a point to its image under the given morphism. -/
@[simp]
theorem closedSubspaceLift_base_apply (g : T ⟶ X)
    (hg : ∀ (U : Opens X) (s : X.presheaf.obj (op U)), s ∈ 𝒥.sections (op U) →
      g.c.app (op U) s = 0) (t : T) :
    ((closedSubspaceLift g hg).base t).val = g.base t :=
  (rfl)

/-- The sheaf map of the lift corresponds, under the adjunction between inverse and direct images
along the inclusion of the support, to the morphism `O_X ⧸ 𝒥 ⟶ g_* O_T` induced by the sheaf map
of `g`. -/
@[simp]
theorem closedSubspaceLift_c (g : T ⟶ X)
    (hg : ∀ (U : Opens X) (s : X.presheaf.obj (op U)), s ∈ 𝒥.sections (op U) →
      g.c.app (op U) s = 0) :
    (closedSubspaceLift g hg).c = (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
      (X.supportι 𝒥)).homEquiv 𝒥.quotient
        ((TopCat.Sheaf.pushforward CommRingCat.{u} (closedSubspaceLift g hg).base).obj
          T.sheaf)).symm (𝒥.quotientLift ⟨g.c⟩ (le_idealKernel_c g hg))).hom :=
  (rfl)

/-- The lift composed with the canonical morphism to `X` is the given morphism. -/
@[reassoc (attr := simp)]
theorem closedSubspaceLift_closedSubspaceι (g : T ⟶ X)
    (hg : ∀ (U : Opens X) (s : X.presheaf.obj (op U)), s ∈ 𝒥.sections (op U) →
      g.c.app (op U) s = 0) :
    closedSubspaceLift g hg ≫ X.closedSubspaceι 𝒥 = g :=
  Hom.ext' (by
    rw [comp_toHom, closedSubspaceLift_toHom, closedSubspaceι_toHom]
    exact liftHom_comp_closedSubspaceιHom g hg)

/-- Morphisms into the closed subspace agree when they agree after the canonical morphism to `X`. -/
theorem closedSubspaceι_hom_ext {f₁ f₂ : T ⟶ X.closedSubspace 𝒥}
    (h : f₁ ≫ X.closedSubspaceι 𝒥 = f₂ ≫ X.closedSubspaceι 𝒥) : f₁ = f₂ := by
  obtain ⟨⟨b₁, c₁⟩, _⟩ := f₁
  obtain ⟨⟨b₂, c₂⟩, _⟩ := f₂
  -- composing with `closedSubspaceι` composes the maps on points with the inclusion and
  -- precomposes the direct images of the sheaf maps with the projection and the unit
  have h' := congrArg Hom.toHom h
  rw [comp_toHom, comp_toHom, closedSubspaceι_toHom, comp_closedSubspaceιHom,
    comp_closedSubspaceιHom] at h'
  injection h' with hb hc
  -- the inclusion of the support is injective
  have hmono : Mono (X.supportι 𝒥) := (TopCat.mono_iff_injective _).mpr Subtype.val_injective
  obtain rfl : b₁ = b₂ := (cancel_mono (X.supportι 𝒥)).mp hb
  -- the projection `O_X ⟶ O_X ⧸ 𝒥` is an epimorphism of sheaves, and the unit followed by direct
  -- images is the adjunction bijection
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} (X.supportι 𝒥)
  let ψ (c : (X.closedSubspace 𝒥).presheaf ⟶ (TopCat.Presheaf.pushforward CommRingCat b₁).obj
      T.presheaf) : (TopCat.Sheaf.pullback CommRingCat.{u} (X.supportι 𝒥)).obj 𝒥.quotient ⟶
      (TopCat.Sheaf.pushforward CommRingCat.{u} b₁).obj T.sheaf := ⟨c⟩
  have hc' : 𝒥.toQuotient ≫ adj.unit.app 𝒥.quotient ≫
      (TopCat.Sheaf.pushforward CommRingCat.{u} (X.supportι 𝒥)).map (ψ c₁) =
      𝒥.toQuotient ≫ adj.unit.app 𝒥.quotient ≫
        (TopCat.Sheaf.pushforward CommRingCat.{u} (X.supportι 𝒥)).map (ψ c₂) := by
    -- composites in `TopCat.Sheaf` and the direct image `TopCat.Sheaf.pushforward.map` are, by
    -- definition, those of the underlying presheaves, so after `ext1` the goal is the presheaf
    -- equation `hc` up to reassociation
    ext1
    exact (Category.assoc _ _ _).symm.trans ((eq_of_heq hc).trans (Category.assoc _ _ _))
  rw [cancel_epi] at hc'
  have hψ : ψ c₁ = ψ c₂ := (adj.homEquiv _ _).injective
    ((Adjunction.homEquiv_unit _ _ _ _).trans
      (hc'.trans (Adjunction.homEquiv_unit _ _ _ _).symm))
  cases congrArg (·.hom) hψ
  rfl

/-- **The universal property of the closed subspace, as an equivalence.** A morphism of locally
ringed spaces `g : T ⟶ X` factors through `X.closedSubspace 𝒥` exactly when its sheaf map kills
`𝒥`. -/
theorem exists_comp_closedSubspaceι_eq_iff (g : T ⟶ X) :
    (∃ f : T ⟶ X.closedSubspace 𝒥, f ≫ X.closedSubspaceι 𝒥 = g) ↔
      ∀ (U : Opens X) (s : X.presheaf.obj (op U)), s ∈ 𝒥.sections (op U) →
        g.c.app (op U) s = 0 := by
  refine ⟨?_, fun hg ↦ ⟨closedSubspaceLift g hg, closedSubspaceLift_closedSubspaceι g hg⟩⟩
  rintro ⟨f, rfl⟩ U s hs
  rw [comp_c_app]
  exact (congrArg (f.c.app _) ((closedSubspaceι_c_app_eq_zero_iff X 𝒥).mpr hs)).trans (map_zero _)

/-- The canonical morphism from the closed subspace to `X` is a monomorphism. -/
instance : Mono (X.closedSubspaceι 𝒥) :=
  ⟨fun _ _ h ↦ closedSubspaceι_hom_ext h⟩

/-! ### Uniqueness of the closed subspace -/

/-- A morphism `g : T ⟶ X` whose image on points is closed and whose sheaf map kills only sections
of `𝒥` has image containing the support of `𝒥`: over the complement of the image, the sections of
`O_T` are zero, so `𝒥` is the unit ideal there. -/
private theorem support_subset_range (g : T ⟶ X)
    (hg : ∀ (U : Opens X) (s : X.presheaf.obj (op U)), g.c.app (op U) s = 0 →
      s ∈ 𝒥.sections (op U))
    (hb : IsClosed (Set.range g.base)) : X.support 𝒥 ⊆ Set.range g.base := by
  intro x hx
  by_contra hxg
  let U : Opens X := ⟨(Set.range g.base)ᶜ, hb.isOpen_compl⟩
  have hU : (Opens.map g.base).obj U = ⊥ :=
    le_bot_iff.mp fun t ht ↦ (ht ⟨t, rfl⟩).elim
  have h := CommRingCat.subsingleton_of_isTerminal (T.sheaf.isTerminalOfEqEmpty hU)
  exact mem_support_iff.mp hx U hxg
    ((Ideal.eq_top_iff_one _).mpr (hg U 1 (@Subsingleton.elim _ h _ _)))

/-- **Uniqueness of the closed subspace.** A morphism of locally ringed spaces `g : T ⟶ X` which is
a closed embedding on underlying spaces, is surjective on stalks, and whose sheaf map has kernel
exactly `𝒥`, induces an isomorphism `T ≅ X.closedSubspace 𝒥` over `X`. -/
theorem isIso_closedSubspaceLift (g : T ⟶ X)
    (hg : ∀ (U : Opens X) (s : X.presheaf.obj (op U)), s ∈ 𝒥.sections (op U) ↔
      g.c.app (op U) s = 0)
    (hb : IsClosedEmbedding g.base) (hs : ∀ x, Function.Surjective (g.stalkMap x)) :
    IsIso (closedSubspaceLift g fun U s ↦ (hg U s).mp) := by
  set φ := closedSubspaceLift g fun U s ↦ (hg U s).mp with hφdef
  -- on points, `φ` is a bijective embedding onto the support
  have hbase : IsHomeomorph φ.base := by
    refine isHomeomorph_iff_isEmbedding_surjective.mpr ⟨⟨IsInducing.of_comp φ.base.hom.continuous
      (X.closedSubspaceι 𝒥).base.hom.continuous ?_, fun t₁ t₂ h ↦ hb.injective ?_⟩, fun z ↦ ?_⟩
    · convert hb.isInducing using 1
      exact funext fun t ↦ closedSubspaceLift_base_apply g (fun U s ↦ (hg U s).mp) t
    · simpa [hφdef] using congrArg Subtype.val h
    · obtain ⟨t, ht⟩ := support_subset_range g (fun U s ↦ (hg U s).mpr) hb.isClosed_range z.property
      exact ⟨t, Subtype.ext ht⟩
  exact isIso_of_comp_eq_of_isHomeomorph φ (X.closedSubspaceι 𝒥) g
    (closedSubspaceLift_closedSubspaceι _ _) (fun _ _ ↦ (closedSubspaceι_c_app_eq_zero_iff X 𝒥).mpr)
    (closedSubspaceι_stalkMap_surjective X 𝒥) (fun U s ↦ (hg U s).mpr) hb.isInducing hs hbase

end AlgebraicGeometry.LocallyRingedSpace
