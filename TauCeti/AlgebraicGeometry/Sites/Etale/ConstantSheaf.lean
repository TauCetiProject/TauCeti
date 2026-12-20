/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.AlgebraicGeometry.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import TauCeti.AlgebraicGeometry.Sites.Etale.Subcanonical
public import TauCeti.AlgebraicGeometry.Sites.Small
public import TauCeti.CategoryTheory.Sites.AbelianSheafToGrpSheaf
public import TauCeti.CategoryTheory.Sites.LocallyBijective
public import TauCeti.Topology.LocallyConstant.Algebra
public import TauCeti.Topology.LocallyConstant.Basic

import TauCeti.CategoryTheory.Sites.Sieves.Basic

/-!
# The constant étale sheaf is the sheaf of locally constant functions

For a scheme `S` and a set `M`, the presheaf on the small étale site of `S` sending an étale
`S`-scheme `U` to the locally constant functions `U → M` is an étale sheaf
(`AlgebraicGeometry.Scheme.etaleLocallyConstantSheaf`): with the discrete topology on `M`, these
are the continuous maps to `M`, which form a sheaf even for the fpqc topology by Mathlib's
`AlgebraicGeometry.isSheaf_fpqcTopology_continuousMapPresheaf`.

This sheaf is the constant étale sheaf with value `M`
(`AlgebraicGeometry.Scheme.constantSheafIsoEtaleLocallyConstantSheaf`), naturally in `M`. The
comparison is induced by the map from the constant presheaf sending `m` to the constant
function `m`, which is locally bijective:

* it is locally injective, since two different constants agree only on an empty scheme, which is
  covered by the empty family (`AlgebraicGeometry.Scheme.bot_mem_smallGrothendieckTopology`);
* it is locally surjective, since a locally constant function is constant on each of its fibres,
  and these fibres are open subschemes, hence étale, covering the source.

So the sections of the constant étale sheaf over `U` are the locally constant functions on the
underlying space of `U`, and its global sections are the locally constant functions on `S`. This
is the concrete description used to recognise constant and locally constant étale sheaves, for
example the sheaves of sections of split finite étale covers.

For a group `M`, the locally constant functions `U → M` form a sheaf of groups
(`AlgebraicGeometry.Scheme.etaleLocallyConstantGrpSheaf S M`), with the pointwise group law. Its
underlying presheaf of sets is that of `etaleLocallyConstantSheaf S` at `M`
(`AlgebraicGeometry.Scheme.etaleLocallyConstantGrpPresheafCompForgetIso`), hence that of the
constant étale sheaf with value `M`. It is the coefficient sheaf of étale torsors under a constant
group, for instance `ℤ/2`-torsors.

For an abelian group `A`, the locally constant functions `U → A` form a sheaf
`etaleLocallyConstantAbSheaf S A` in `AddCommGrpCat` isomorphic to the constant abelian sheaf
with value `A`. Applying `Multiplicative.ofAdd` pointwise identifies its underlying group sheaf
with `etaleLocallyConstantGrpSheaf S (Multiplicative A)`. Thus a classification of torsors under
this group sheaf computes the first cohomology of the constant abelian sheaf via
`NonabelianH1.equivSheafH`.

## Main definitions

* `AlgebraicGeometry.Scheme.etaleLocallyConstantSheaf S`: the étale sheaf of locally constant
  functions `U ↦ LocallyConstant U M`, as a functor of `M`.
* `AlgebraicGeometry.Scheme.etaleLocallyConstantGrpSheaf S M`: for a group `M`, the étale sheaf of
  groups `U ↦ LocallyConstant U M`.
* `AlgebraicGeometry.Scheme.etaleLocallyConstantAbSheaf S A` assigns to `U` the abelian group
  of locally constant functions `U → A` under pointwise addition.
* `AlgebraicGeometry.Scheme.etaleLocallyConstantAbSheafToGrpSheafIso` identifies its underlying
  group sheaf with the sheaf of locally constant functions into `Multiplicative A`.
* `AlgebraicGeometry.Scheme.constantSheafAbIsoEtaleLocallyConstantAbSheaf`: the comparison
  of the constant abelian sheaf with `etaleLocallyConstantAbSheaf S A`.
* `AlgebraicGeometry.Scheme.constantSheafAbIsoEtaleLocallyConstantGrpSheaf`: the comparison
  for the underlying group sheaf of a constant abelian sheaf.
* `AlgebraicGeometry.Scheme.constToEtaleLocallyConstantPresheaf S`: the map from the constant
  presheaf sending `m` to the constant function `m`.
* `AlgebraicGeometry.Scheme.constantSheafIsoEtaleLocallyConstantSheaf S`: the constant étale sheaf
  functor is isomorphic to `etaleLocallyConstantSheaf S`.
* `AlgebraicGeometry.Scheme.etaleConstantSheafSectionsEquiv S M U`: the sections over `U` of the
  constant étale sheaf with value `M` are the locally constant functions `U → M`.

## Main results

* `AlgebraicGeometry.Scheme.isSheaf_etaleLocallyConstantPresheaf`: locally constant functions form
  an étale sheaf.
* `AlgebraicGeometry.Scheme.toSheafify_comp_constantSheafToEtaleLocallyConstantSheaf_hom`: the
  comparison sends the class of `m` to the constant function `m`.
* The sheaves of locally constant functions valued in a set `M` or an abelian group `A` satisfy
  `CategoryTheory.Sheaf.IsConstant`.

## References

* M. Artin, A. Grothendieck, J.-L. Verdier, *SGA 4*, Exposé IX, §2.0, for constant and locally
  constant étale sheaves.
-/

public section

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme

variable (S : Scheme.{u})

/-- The presheaf on the small étale site of `S` of locally constant functions with values in `M`,
`U ↦ LocallyConstant U M`, as a functor of `M`. Restriction is composition with the underlying
continuous map, and a map `M → M'` acts by composition. -/
@[expose, implicit_reducible, simps]
def etaleLocallyConstantPresheaf : Type u ⥤ S.Etaleᵒᵖ ⥤ Type u where
  obj M :=
    { obj U := LocallyConstant U.unop.left M
      map f := TypeCat.ofHom fun g ↦ g.comap f.unop.left.base.hom }
  map φ := { app U := TypeCat.ofHom fun g ↦ g.map φ }

/-- **Locally constant functions form an étale sheaf.** For the discrete topology on `M`, these
are the continuous maps to `M`, which form a sheaf for the fpqc topology, a fortiori for the
étale topology. -/
theorem isSheaf_etaleLocallyConstantPresheaf (M : Type u) :
    Presheaf.IsSheaf (smallEtaleTopology S) ((etaleLocallyConstantPresheaf S).obj M) := by
  let _ : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  have := Functor.isContinuous_comp (Etale.forget S) (Over.forget S) (smallEtaleTopology S)
    (etaleTopology.over S) etaleTopology
  have h := (Etale.forget S ⋙ Over.forget S).op_comp_isSheaf_of_isSheaf
    (smallEtaleTopology S) etaleTopology (continuousMapPresheaf M)
    ((isSheaf_fpqcTopology_continuousMapPresheaf M).of_le
      (etaleTopology_le_proetaleTopology.trans proetaleTopology_le_fpqcTopology))
  -- For the discrete topology on `M`, locally constant functions are continuous maps.
  refine (Presheaf.isSheaf_of_iso_iff (NatIso.ofComponents (fun U ↦ Equiv.toIso
    (LocallyConstant.equivContinuousMap U.unop.left M)) fun _ ↦ rfl)).2 h

/-- The étale sheaf of locally constant functions with values in `M`, `U ↦ LocallyConstant U M`,
as a functor of `M`. It is the constant étale sheaf, by
`constantSheafIsoEtaleLocallyConstantSheaf`. -/
@[expose, implicit_reducible, simps! obj_obj map_hom]
def etaleLocallyConstantSheaf : Type u ⥤ Sheaf (smallEtaleTopology S) (Type u) :=
  ObjectProperty.lift _ (etaleLocallyConstantPresheaf S)
    (isSheaf_etaleLocallyConstantPresheaf S)

section Grp

variable (M : Type u) [Group M]

/-- The presheaf of groups on the small étale site of `S` of locally constant functions with values
in the group `M`, `U ↦ LocallyConstant U M` with the pointwise group law. Restriction is
composition with the underlying continuous map. -/
@[expose, implicit_reducible, simps]
def etaleLocallyConstantGrpPresheaf : S.Etaleᵒᵖ ⥤ GrpCat.{u} where
  obj U := GrpCat.of (LocallyConstant U.unop.left M)
  map f := GrpCat.ofHom (LocallyConstant.comapMonoidHom f.unop.left.base.hom)

/-- The underlying presheaf of sets of `etaleLocallyConstantGrpPresheaf S M` is the presheaf of
locally constant functions with values in `M`. -/
def etaleLocallyConstantGrpPresheafCompForgetIso :
    etaleLocallyConstantGrpPresheaf S M ⋙ CategoryTheory.forget GrpCat.{u} ≅
      (etaleLocallyConstantPresheaf S).obj M :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl

/-- `etaleLocallyConstantGrpPresheafCompForgetIso S M` is the identity on each locally constant
function. Not a `simp` lemma: `simp` first unfolds the type of `z`. -/
theorem etaleLocallyConstantGrpPresheafCompForgetIso_hom_app_apply (U : S.Etaleᵒᵖ)
    (z : (etaleLocallyConstantGrpPresheaf S M ⋙ CategoryTheory.forget GrpCat.{u}).obj U) :
    (etaleLocallyConstantGrpPresheafCompForgetIso S M).hom.app U z = z :=
  (rfl)

/-- **Locally constant functions form an étale sheaf of groups.** -/
theorem isSheaf_etaleLocallyConstantGrpPresheaf :
    Presheaf.IsSheaf (smallEtaleTopology S) (etaleLocallyConstantGrpPresheaf S M) :=
  Presheaf.isSheaf_of_isSheaf_comp _ _ (CategoryTheory.forget GrpCat.{u})
    ((Presheaf.isSheaf_of_iso_iff (etaleLocallyConstantGrpPresheafCompForgetIso S M)).2
      (isSheaf_etaleLocallyConstantPresheaf S M))

/-- The constant étale sheaf of groups with value `M`: the sheaf of locally constant functions
`U ↦ LocallyConstant U M` on the small étale site of `S`, with the pointwise group law. Its
underlying presheaf of sets is that of `etaleLocallyConstantSheaf S` at `M`
(`etaleLocallyConstantGrpPresheafCompForgetIso`), the constant sheaf by
`constantSheafIsoEtaleLocallyConstantSheaf`. -/
@[expose, implicit_reducible]
def etaleLocallyConstantGrpSheaf : Sheaf (smallEtaleTopology S) GrpCat.{u} :=
  ⟨etaleLocallyConstantGrpPresheaf S M, isSheaf_etaleLocallyConstantGrpPresheaf S M⟩

/-- The sections of `etaleLocallyConstantGrpSheaf S M` over `U` are the locally constant
functions `U → M`. -/
@[simp]
theorem etaleLocallyConstantGrpSheaf_obj_obj (U : S.Etaleᵒᵖ) :
    (etaleLocallyConstantGrpSheaf S M).obj.obj U = GrpCat.of (LocallyConstant U.unop.left M) :=
  (rfl)

/-- Restriction in `etaleLocallyConstantGrpSheaf S M` is composition with the underlying
continuous map. -/
@[simp]
theorem etaleLocallyConstantGrpSheaf_obj_map_apply {U V : S.Etaleᵒᵖ} (f : U ⟶ V)
    (z : LocallyConstant U.unop.left M) :
    (etaleLocallyConstantGrpSheaf S M).obj.map f z = z.comap f.unop.left.base.hom :=
  (rfl)

end Grp

/-- The map from the constant presheaf with value `M` to the locally constant functions, sending
`m` to the constant function `m`, naturally in `M`. -/
def constToEtaleLocallyConstantPresheaf :
    Functor.const S.Etaleᵒᵖ ⟶ etaleLocallyConstantPresheaf S where
  app M := { app U := TypeCat.ofHom fun m ↦ LocallyConstant.const _ m }

/-- The component of `constToEtaleLocallyConstantPresheaf` at `M` and `U` sends `m` to the
constant function `m`. -/
@[simp]
theorem constToEtaleLocallyConstantPresheaf_app_app (M : Type u) (U : S.Etaleᵒᵖ) :
    ((constToEtaleLocallyConstantPresheaf S).app M).app U =
      TypeCat.ofHom fun m ↦ LocallyConstant.const U.unop.left m :=
  (rfl)

/-- Constant sections that agree are locally equal: two different constants agree only over an
empty étale `S`-scheme, which is covered by the empty sieve. -/
instance (M : Type u) : Presheaf.IsLocallyInjective (smallEtaleTopology S)
    ((constToEtaleLocallyConstantPresheaf S).app M) where
  equalizerSieve_mem {U} m m' h := by
    by_cases hm : m = m'
    · subst hm
      simp
    · have : IsEmpty U.unop.left := ⟨fun x ↦ hm ?_⟩
      · exact (smallEtaleTopology S).superset_covering bot_le
          (bot_mem_smallGrothendieckTopology _)
      -- By definition, the sections of `(etaleLocallyConstantPresheaf S).obj M` over `U` are
      -- `LocallyConstant U.unop.left M`, and the component of `constToEtaleLocallyConstantPresheaf`
      -- at `U` is `TypeCat.ofHom` of `LocallyConstant.const`, so `h` is this equation.
      have h' : LocallyConstant.const U.unop.left m = LocallyConstant.const U.unop.left m' := h
      simpa using congr($h' x)

/-- Every locally constant function is locally constant in the strict sense: it is constant on
each of its fibres, and these are open subschemes covering the source. -/
instance (M : Type u) : Presheaf.IsLocallySurjective (smallEtaleTopology S)
    ((constToEtaleLocallyConstantPresheaf S).app M) where
  imageSieve_mem {U} s' := by
    -- By definition, the sections of `(etaleLocallyConstantPresheaf S).obj M` over `U` are
    -- `LocallyConstant U.left M`.
    let s : LocallyConstant U.left M := s'
    -- The fibre of `s` over `m`, an open subscheme of `U`, hence étale over `S`.
    let V (m : M) : U.left.Opens := ⟨s ⁻¹' {m}, s.isLocallyConstant.isOpen_fiber m⟩
    let f (m : M) : Etale.mk ((V m).ι ≫ U.hom) ⟶ U := MorphismProperty.Over.homMk (V m).ι
    refine (smallEtaleTopology S).superset_covering ?_
      ((ofArrows_mem_smallEtaleTopology_iff f).2 ?_)
    · rw [Sieve.ofArrows_le_iff]
      -- Restriction along `f m` is `LocallyConstant.comap` of the inclusion of the fibre `V m`, on
      -- which `s` is the constant `m`.
      exact fun m ↦ ⟨m, LocallyConstant.ext fun x ↦ x.property.symm⟩
    · exact Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ⟨s x, ⟨x, rfl⟩, rfl⟩

/-- The map from the constant étale sheaf with value `M`, written as the sheafification of the
constant presheaf, to the sheaf of locally constant functions, induced by
`constToEtaleLocallyConstantPresheaf`. -/
noncomputable def constantSheafToEtaleLocallyConstantSheaf (M : Type u) :
    (presheafToSheaf (smallEtaleTopology S) (Type u)).obj ((Functor.const _).obj M) ⟶
      (etaleLocallyConstantSheaf S).obj M :=
  ⟨sheafifyLift _ ((constToEtaleLocallyConstantPresheaf S).app M)
    (isSheaf_etaleLocallyConstantPresheaf S M)⟩

/-- The class in the constant sheaf of an element `m` is sent to the constant function `m`. -/
@[reassoc (attr := simp)]
theorem toSheafify_comp_constantSheafToEtaleLocallyConstantSheaf_hom (M : Type u) :
    toSheafify (smallEtaleTopology S) ((Functor.const _).obj M) ≫
      (constantSheafToEtaleLocallyConstantSheaf S M).hom =
      (constToEtaleLocallyConstantPresheaf S).app M :=
  toSheafify_sheafifyLift _ _ _

/-- The map from the constant sheaf to the sheaf of locally constant functions is natural. -/
@[reassoc (attr := simp)]
theorem constantSheafToEtaleLocallyConstantSheaf_naturality {M M' : Type u} (φ : M ⟶ M') :
    (presheafToSheaf (smallEtaleTopology S) (Type u)).map ((Functor.const _).map φ) ≫
      constantSheafToEtaleLocallyConstantSheaf S M' =
      constantSheafToEtaleLocallyConstantSheaf S M ≫ (etaleLocallyConstantSheaf S).map φ := by
  refine Sheaf.hom_ext (sheafify_hom_ext _ _ _ (isSheaf_etaleLocallyConstantPresheaf S M') ?_)
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    ← toSheafify_naturality_assoc,
    toSheafify_comp_constantSheafToEtaleLocallyConstantSheaf_hom,
    toSheafify_comp_constantSheafToEtaleLocallyConstantSheaf_hom_assoc]
  exact (constToEtaleLocallyConstantPresheaf S).naturality φ

instance (M : Type u) : IsIso (constantSheafToEtaleLocallyConstantSheaf S M) :=
  isIso_homMk_sheafifyLift (F := (etaleLocallyConstantSheaf S).obj M) _
    ((constToEtaleLocallyConstantPresheaf S).app M)

/-- The constant function `m` is sent back to the class of `m` in the constant sheaf. -/
@[reassoc (attr := simp)]
theorem
    constToEtaleLocallyConstantPresheaf_app_comp_inv_constantSheafToEtaleLocallyConstantSheaf_hom
    (M : Type u) :
    (constToEtaleLocallyConstantPresheaf S).app M ≫
        inv (constantSheafToEtaleLocallyConstantSheaf S M).hom =
      toSheafify (smallEtaleTopology S) ((Functor.const _).obj M) :=
  (IsIso.comp_inv_eq (α := (constantSheafToEtaleLocallyConstantSheaf S M).hom)).2
    (toSheafify_comp_constantSheafToEtaleLocallyConstantSheaf_hom S M).symm

/-- **The constant étale sheaf is the sheaf of locally constant functions**: for every set `M`,
the constant sheaf with value `M` on the small étale site of `S` is the sheaf
`U ↦ LocallyConstant U M`, naturally in `M`. -/
noncomputable def constantSheafIsoEtaleLocallyConstantSheaf :
    constantSheaf (smallEtaleTopology S) (Type u) ≅ etaleLocallyConstantSheaf S :=
  -- `constantSheaf` is by definition the sheafification of the constant presheaf; elaborating
  -- `asIso` without the expected type lets the `IsIso` instance be found in that form.
  NatIso.ofComponents (fun M ↦ (asIso (constantSheafToEtaleLocallyConstantSheaf S M) :))
    (constantSheafToEtaleLocallyConstantSheaf_naturality S)

/-- The components of the comparison isomorphism are the comparison maps. This and
`constantSheafIsoEtaleLocallyConstantSheaf_inv_app` are not `simp` lemmas: their right-hand sides
have source the sheafification of the constant presheaf rather than `constantSheaf`, so rewriting
with them would stop `simp` from cancelling the components of the isomorphism. -/
theorem constantSheafIsoEtaleLocallyConstantSheaf_hom_app (M : Type u) :
    (constantSheafIsoEtaleLocallyConstantSheaf S).hom.app M =
      constantSheafToEtaleLocallyConstantSheaf S M :=
  (rfl)

/-- The components of the inverse of the comparison isomorphism are the inverses of the comparison
maps. -/
theorem constantSheafIsoEtaleLocallyConstantSheaf_inv_app (M : Type u) :
    (constantSheafIsoEtaleLocallyConstantSheaf S).inv.app M =
      inv (constantSheafToEtaleLocallyConstantSheaf S M) :=
  (rfl)

/-- The comparison isomorphism sends the class of a constant to that constant function. -/
@[simp]
theorem toSheafify_comp_constantSheafIsoEtaleLocallyConstantSheaf_hom_app_hom (M : Type u) :
    toSheafify (smallEtaleTopology S) ((Functor.const _).obj M) ≫
        ((constantSheafIsoEtaleLocallyConstantSheaf S).hom.app M).hom =
      (constToEtaleLocallyConstantPresheaf S).app M :=
  toSheafify_comp_constantSheafToEtaleLocallyConstantSheaf_hom S M

/-- The comparison isomorphism sends the class of a constant to that constant function,
followed by any presheaf morphism. -/
-- Written explicitly because `sheafify` and `constantSheaf` do not agree at the transparency
-- used by `reassoc`.
@[simp]
theorem toSheafify_comp_constantSheafIsoEtaleLocallyConstantSheaf_hom_app_hom_assoc
    (M : Type u) {F : S.Etaleᵒᵖ ⥤ Type u}
    (f : ((etaleLocallyConstantSheaf S).obj M).obj ⟶ F) :
    toSheafify (smallEtaleTopology S) ((Functor.const _).obj M) ≫
        ((constantSheafIsoEtaleLocallyConstantSheaf S).hom.app M).hom ≫ f =
      (constToEtaleLocallyConstantPresheaf S).app M ≫ f :=
  toSheafify_comp_constantSheafToEtaleLocallyConstantSheaf_hom_assoc S M f

/-- The inverse comparison isomorphism sends a constant function back to its class. -/
@[reassoc (attr := simp)]
theorem
  constToEtaleLocallyConstantPresheaf_app_comp_constantSheafIsoEtaleLocallyConstantSheaf_inv_app_hom
    (M : Type u) :
    (constToEtaleLocallyConstantPresheaf S).app M ≫
        ((constantSheafIsoEtaleLocallyConstantSheaf S).inv.app M).hom =
      toSheafify (smallEtaleTopology S) ((Functor.const _).obj M) := by
  apply (cancel_mono ((constantSheafIsoEtaleLocallyConstantSheaf S).hom.app M).hom).1
  simp only [Category.assoc, ← ObjectProperty.FullSubcategory.comp_hom,
    Iso.inv_hom_id_app, ObjectProperty.FullSubcategory.id_hom]
  exact (toSheafify_comp_constantSheafIsoEtaleLocallyConstantSheaf_hom_app_hom S M).symm

/-- The inverse of the comparison map is natural. -/
@[reassoc (attr := simp)]
theorem inv_constantSheafToEtaleLocallyConstantSheaf_naturality {M M' : Type u} (φ : M ⟶ M') :
    (etaleLocallyConstantSheaf S).map φ ≫ inv (constantSheafToEtaleLocallyConstantSheaf S M') =
      inv (constantSheafToEtaleLocallyConstantSheaf S M) ≫
        (presheafToSheaf (smallEtaleTopology S) (Type u)).map ((Functor.const _).map φ) := by
  rw [IsIso.eq_inv_comp, ← constantSheafToEtaleLocallyConstantSheaf_naturality_assoc,
    IsIso.hom_inv_id, Category.comp_id]

/-- The sheaf of locally constant functions with values in `M` is a constant étale sheaf. -/
instance (M : Type u) : ((etaleLocallyConstantSheaf S).obj M).IsConstant (smallEtaleTopology S) :=
  Sheaf.isConstant_of_iso _ ((constantSheafIsoEtaleLocallyConstantSheaf S).app M).symm

/-- **Sections of the constant étale sheaf**: the sections over an étale `S`-scheme `U` of the
constant sheaf with value `M` are the locally constant functions `U → M`. -/
noncomputable def etaleConstantSheafSectionsEquiv (M : Type u) (U : S.Etale) :
    ((constantSheaf (smallEtaleTopology S) (Type u)).obj M).obj.obj (op U) ≃
      LocallyConstant U.left M :=
  (((sheafToPresheaf _ _).mapIso ((constantSheafIsoEtaleLocallyConstantSheaf S).app M)).app
    (op U)).toEquiv

/-- The sections equivalence is the component at `U` of the comparison map. -/
theorem etaleConstantSheafSectionsEquiv_apply (M : Type u) (U : S.Etale)
    (x : ((constantSheaf (smallEtaleTopology S) (Type u)).obj M).obj.obj (op U)) :
    etaleConstantSheafSectionsEquiv S M U x =
      ((constantSheafIsoEtaleLocallyConstantSheaf S).hom.app M).hom.app (op U) x :=
  (rfl)

/-- Evaluating the comparison isomorphism on a section gives its locally constant function. -/
@[simp]
theorem constantSheafIsoEtaleLocallyConstantSheaf_hom_app_hom_app_apply (M : Type u) (U : S.Etale)
    (x : ((constantSheaf (smallEtaleTopology S) (Type u)).obj M).obj.obj (op U)) :
    (dsimp% ((constantSheafIsoEtaleLocallyConstantSheaf S).hom.app M).hom.app (op U) x) =
      etaleConstantSheafSectionsEquiv S M U x :=
  (etaleConstantSheafSectionsEquiv_apply S M U x).symm

/-- The class of `m` in the constant étale sheaf corresponds to the constant function `m`. -/
@[simp]
theorem etaleConstantSheafSectionsEquiv_toSheafify_app (M : Type u) (U : S.Etale) (m : M) :
    -- The source is written as `M` rather than `((Functor.const _).obj M).obj (op U)`, the form
    -- `simp` reaches through `Functor.const_obj_obj`.
    etaleConstantSheafSectionsEquiv S M U (ConcreteCategory.hom (X := M)
      ((toSheafify (smallEtaleTopology S) ((Functor.const _).obj M)).app (op U)) m) =
      LocallyConstant.const _ m :=
  congr($(toSheafify_comp_constantSheafToEtaleLocallyConstantSheaf_hom S M).app (op U) m)

/-- Restricting a section of the constant étale sheaf along `f : V ⟶ U` corresponds to composing
the locally constant function with `f`. -/
@[simp]
theorem etaleConstantSheafSectionsEquiv_map (M : Type u) {U V : S.Etale} (f : V ⟶ U)
    (x : ((constantSheaf (smallEtaleTopology S) (Type u)).obj M).obj.obj (op U)) :
    etaleConstantSheafSectionsEquiv S M V
      (((constantSheaf (smallEtaleTopology S) (Type u)).obj M).obj.map f.op x) =
      (etaleConstantSheafSectionsEquiv S M U x).comap f.left.base.hom :=
  congr($(((constantSheafToEtaleLocallyConstantSheaf S M).hom.naturality f.op)) x)

/-- The map of constant étale sheaves induced by `φ : M ⟶ M'` corresponds to composing locally
constant functions with `φ`. -/
@[simp]
theorem etaleConstantSheafSectionsEquiv_naturality {M M' : Type u} (φ : M ⟶ M') (U : S.Etale)
    (x : ((constantSheaf (smallEtaleTopology S) (Type u)).obj M).obj.obj (op U)) :
    etaleConstantSheafSectionsEquiv S M' U
      (((constantSheaf (smallEtaleTopology S) (Type u)).map φ).hom.app (op U) x) =
      (etaleConstantSheafSectionsEquiv S M U x).map φ :=
  congr($(constantSheafToEtaleLocallyConstantSheaf_naturality S φ).hom.app (op U) x)

/-- The inverse of the sections equivalence is the component at `U` of the inverse of the
comparison map. -/
theorem etaleConstantSheafSectionsEquiv_symm_apply (M : Type u) (U : S.Etale)
    (g : LocallyConstant U.left M) :
    (etaleConstantSheafSectionsEquiv S M U).symm g =
      ((constantSheafIsoEtaleLocallyConstantSheaf S).inv.app M).hom.app (op U) g :=
  (rfl)

/-- Evaluating the inverse comparison isomorphism gives the section attached to a locally
constant function. -/
@[simp]
theorem constantSheafIsoEtaleLocallyConstantSheaf_inv_app_hom_app_apply (M : Type u) (U : S.Etale)
    (g : LocallyConstant U.left M) :
    (dsimp% ((constantSheafIsoEtaleLocallyConstantSheaf S).inv.app M).hom.app (op U) g) =
      (etaleConstantSheafSectionsEquiv S M U).symm g :=
  (etaleConstantSheafSectionsEquiv_symm_apply S M U g).symm

/-- The constant function `m` corresponds to the class of `m` in the constant étale sheaf. -/
@[simp]
theorem etaleConstantSheafSectionsEquiv_symm_const (M : Type u) (U : S.Etale) (m : M) :
    (etaleConstantSheafSectionsEquiv S M U).symm (LocallyConstant.const _ m) =
      ConcreteCategory.hom (X := M)
        ((toSheafify (smallEtaleTopology S) ((Functor.const _).obj M)).app (op U)) m :=
  (Equiv.symm_apply_eq _).2 (etaleConstantSheafSectionsEquiv_toSheafify_app S M U m).symm

/-- Restricting the section of the constant étale sheaf attached to a locally constant function
along `f : V ⟶ U` corresponds to composing the function with `f`. -/
@[simp]
theorem map_etaleConstantSheafSectionsEquiv_symm (M : Type u) {U V : S.Etale} (f : V ⟶ U)
    (g : LocallyConstant U.left M) :
    ((constantSheaf (smallEtaleTopology S) (Type u)).obj M).obj.map f.op
      ((etaleConstantSheafSectionsEquiv S M U).symm g) =
      (etaleConstantSheafSectionsEquiv S M V).symm (g.comap f.left.base.hom) := by
  rw [Equiv.eq_symm_apply, etaleConstantSheafSectionsEquiv_map, Equiv.apply_symm_apply]

/-- The map of constant étale sheaves induced by `φ : M ⟶ M'` sends the section attached to a
locally constant function `g` to the section attached to `g` composed with `φ`. -/
@[simp]
theorem etaleConstantSheafSectionsEquiv_symm_naturality {M M' : Type u} (φ : M ⟶ M') (U : S.Etale)
    (g : LocallyConstant U.left M) :
    ((constantSheaf (smallEtaleTopology S) (Type u)).map φ).hom.app (op U)
      ((etaleConstantSheafSectionsEquiv S M U).symm g) =
      (etaleConstantSheafSectionsEquiv S M' U).symm (g.map φ) := by
  rw [Equiv.eq_symm_apply, etaleConstantSheafSectionsEquiv_naturality, Equiv.apply_symm_apply]

section Ab

variable (A : Type u) [AddCommGroup A]

/-- The étale sheaf of locally constant functions with values in the abelian group `A`,
with pointwise addition. -/
@[expose, implicit_reducible]
def etaleLocallyConstantAbSheaf :
    Sheaf S.smallEtaleTopology AddCommGrpCat.{u} :=
  let P : S.Etaleᵒᵖ ⥤ AddCommGrpCat.{u} :=
    { obj U := AddCommGrpCat.of (LocallyConstant U.unop.left A)
      map f := AddCommGrpCat.ofHom (LocallyConstant.comapAddMonoidHom f.unop.left.base.hom) }
  ⟨P, Presheaf.isSheaf_of_isSheaf_comp _ _ (CategoryTheory.forget AddCommGrpCat)
    (isSheaf_etaleLocallyConstantPresheaf S A)⟩

/-- Sections over `U` are locally constant functions on its underlying space. -/
@[simp]
theorem etaleLocallyConstantAbSheaf_obj_obj (U : S.Etaleᵒᵖ) :
    (etaleLocallyConstantAbSheaf S A).obj.obj U =
      AddCommGrpCat.of (LocallyConstant U.unop.left A) :=
  (rfl)

/-- Restriction of abelian sections is precomposition. -/
@[simp]
theorem etaleLocallyConstantAbSheaf_obj_map_apply {U V : S.Etaleᵒᵖ} (f : U ⟶ V)
    (z : LocallyConstant U.unop.left A) :
    (etaleLocallyConstantAbSheaf S A).obj.map f z = z.comap f.unop.left.base.hom :=
  (rfl)

/-- Send a constant presheaf section to the corresponding locally constant function. -/
def constToEtaleLocallyConstantAbPresheaf :
    (Functor.const _).obj (AddCommGrpCat.of A) ⟶ (etaleLocallyConstantAbSheaf S A).obj :=
  { app U := AddCommGrpCat.ofHom (LocallyConstant.constAddMonoidHom (X := U.unop.left)) }

/-- The constant-section map takes `a` to the function with constant value `a`. -/
@[simp]
theorem constToEtaleLocallyConstantAbPresheaf_app_apply (U : S.Etaleᵒᵖ) (a : A) :
    (dsimp% (constToEtaleLocallyConstantAbPresheaf S A).app U a) =
      LocallyConstant.const U.unop.left a :=
  (rfl)

/-- Forgetting addition gives the set-valued constant-section map. -/
theorem whiskerRight_constToEtaleLocallyConstantAbPresheaf_forget :
    Functor.whiskerRight (constToEtaleLocallyConstantAbPresheaf S A)
      (CategoryTheory.forget AddCommGrpCat) = (constToEtaleLocallyConstantPresheaf S).app A :=
  (rfl)

/-- The constant abelian étale sheaf is the sheaf of locally constant `A`-valued functions. -/
noncomputable def constantSheafAbIsoEtaleLocallyConstantAbSheaf :
    (constantSheaf S.smallEtaleTopology AddCommGrpCat).obj (.of A) ≅
      etaleLocallyConstantAbSheaf S A := by
  let φ := constToEtaleLocallyConstantAbPresheaf S A
  -- After rewriting the map, the implicit presheaves still involve composition with
  -- the forgetful functor. Specify their set-valued presentations for instance search.
  have : Presheaf.IsLocallyInjective S.smallEtaleTopology φ := by
    apply (Presheaf.isLocallyInjective_forget_iff _ _).mp
    rw [whiskerRight_constToEtaleLocallyConstantAbPresheaf_forget]
    exact inferInstanceAs (Presheaf.IsLocallyInjective S.smallEtaleTopology
      ((constToEtaleLocallyConstantPresheaf S).app A))
  have : Presheaf.IsLocallySurjective S.smallEtaleTopology φ := by
    apply (Presheaf.isLocallySurjective_iff_whisker_forget _ _).mpr
    rw [whiskerRight_constToEtaleLocallyConstantAbPresheaf_forget]
    exact inferInstanceAs (Presheaf.IsLocallySurjective S.smallEtaleTopology
      ((constToEtaleLocallyConstantPresheaf S).app A))
  haveI := isIso_homMk_sheafifyLift (F := etaleLocallyConstantAbSheaf S A) _ φ
  exact asIso (ObjectProperty.homMk (sheafifyLift _ φ (etaleLocallyConstantAbSheaf S A).property))

instance : (etaleLocallyConstantAbSheaf S A).IsConstant S.smallEtaleTopology :=
  Sheaf.isConstant_of_iso _ (constantSheafAbIsoEtaleLocallyConstantAbSheaf S A).symm

/-- The abelian comparison sends the class of `a` to the constant function with value `a`. -/
@[simp]
theorem constantSheafAbIsoEtaleLocallyConstantAbSheaf_hom_toSheafify
    (U : S.Etaleᵒᵖ) (a : A) :
    (dsimp% (constantSheafAbIsoEtaleLocallyConstantAbSheaf S A).hom.hom.app U
      ((toSheafify S.smallEtaleTopology ((Functor.const _).obj (AddCommGrpCat.of A))).app U a)) =
      LocallyConstant.const U.unop.left a :=
  congr($(toSheafify_sheafifyLift S.smallEtaleTopology (constToEtaleLocallyConstantAbPresheaf S A)
    (etaleLocallyConstantAbSheaf S A).property).app U a)

/-- The inverse abelian comparison takes the constant function at `a` to the class of `a`. -/
@[simp]
theorem constantSheafAbIsoEtaleLocallyConstantAbSheaf_inv_const (U : S.Etaleᵒᵖ) (a : A) :
    (constantSheafAbIsoEtaleLocallyConstantAbSheaf S A).inv.hom.app U
      (LocallyConstant.const U.unop.left a) =
      (toSheafify S.smallEtaleTopology ((Functor.const _).obj (AddCommGrpCat.of A))).app U a := by
  rw [← constantSheafAbIsoEtaleLocallyConstantAbSheaf_hom_toSheafify]
  exact ConcreteCategory.congr_hom
    (congr($((constantSheafAbIsoEtaleLocallyConstantAbSheaf S A).hom_inv_id).hom.app U)) _

private def etaleLocallyConstantGrpIsoApp (U : S.Etaleᵒᵖ) :
    ((abelianSheafToGrpSheaf S.smallEtaleTopology).obj
      (etaleLocallyConstantAbSheaf S A)).obj.obj U ≅
      (etaleLocallyConstantGrpSheaf S (Multiplicative A)).obj.obj U :=
  ((abelianSheafToGrpSheafObjEquiv (etaleLocallyConstantAbSheaf S A) U).symm.trans
    (LocallyConstant.multiplicativeEquiv U.unop.left A)).toGrpIso

private theorem etaleLocallyConstantGrpIsoApp_hom_apply (U : S.Etaleᵒᵖ)
    (a : Multiplicative ((etaleLocallyConstantAbSheaf S A).obj.obj U)) :
    (etaleLocallyConstantGrpIsoApp S A U).hom (abelianSheafToGrpSheafObjEquiv _ U a) =
      a.toAdd.map Multiplicative.ofAdd := by
  simp only [etaleLocallyConstantGrpIsoApp, MulEquiv.toGrpIso_hom, GrpCat.hom_ofHom,
    MulEquiv.coe_toMonoidHom, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  exact LocallyConstant.multiplicativeEquiv_apply (X := U.unop.left) (A := A) a

/-- Writing the pointwise addition of sections multiplicatively amounts to writing each
value multiplicatively. -/
def etaleLocallyConstantAbSheafToGrpSheafIso :
    (abelianSheafToGrpSheaf S.smallEtaleTopology).obj (etaleLocallyConstantAbSheaf S A) ≅
      etaleLocallyConstantGrpSheaf S (Multiplicative A) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (etaleLocallyConstantGrpIsoApp S A) (by
    intro U V g
    ext x
    let e := abelianSheafToGrpSheafObjEquiv (etaleLocallyConstantAbSheaf S A)
    obtain ⟨a, rfl⟩ := (e U).surjective x
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv]
    simp only [e, etaleLocallyConstantGrpIsoApp_hom_apply, toAdd_ofAdd,
      etaleLocallyConstantAbSheaf_obj_map_apply, etaleLocallyConstantGrpSheaf_obj_map_apply]
    refine LocallyConstant.ext fun _ ↦ ?_
    simp only [LocallyConstant.map_apply, Function.comp_apply, LocallyConstant.coe_comap_apply]))

/-- The underlying group comparison applies `ofAdd` pointwise. -/
@[simp]
theorem etaleLocallyConstantAbSheafToGrpSheafIso_hom_app_apply (U : S.Etaleᵒᵖ)
    (f : LocallyConstant U.unop.left A) :
    (etaleLocallyConstantAbSheafToGrpSheafIso S A).hom.hom.app U
      (abelianSheafToGrpSheafObjEquiv _ U (.ofAdd f)) = f.map Multiplicative.ofAdd := by
  simp only [etaleLocallyConstantAbSheafToGrpSheafIso, ObjectProperty.isoMk,
    ObjectProperty.homMk,
    NatIso.ofComponents_hom_app, etaleLocallyConstantGrpIsoApp_hom_apply, toAdd_ofAdd]

/-- The inverse underlying group comparison applies `toAdd` pointwise. -/
@[simp]
theorem etaleLocallyConstantAbSheafToGrpSheafIso_inv_app_apply (U : S.Etaleᵒᵖ)
    (f : LocallyConstant U.unop.left (Multiplicative A)) :
    (etaleLocallyConstantAbSheafToGrpSheafIso S A).inv.hom.app U f =
      abelianSheafToGrpSheafObjEquiv _ U (.ofAdd (f.map Multiplicative.toAdd)) :=
  congrArg (abelianSheafToGrpSheafObjEquiv (etaleLocallyConstantAbSheaf S A) U)
    (LocallyConstant.multiplicativeEquiv_symm_apply f)

/-- The group sheaf underlying the constant abelian étale sheaf with value `A` is the
sheaf of locally constant functions with values in `Multiplicative A`. This allows the
classification of torsors under constant groups to compute first abelian sheaf cohomology. -/
noncomputable def constantSheafAbIsoEtaleLocallyConstantGrpSheaf :
    (abelianSheafToGrpSheaf S.smallEtaleTopology).obj
      ((constantSheaf S.smallEtaleTopology AddCommGrpCat).obj (.of A)) ≅
    etaleLocallyConstantGrpSheaf S (Multiplicative A) :=
  (abelianSheafToGrpSheaf _).mapIso (constantSheafAbIsoEtaleLocallyConstantAbSheaf S A) ≪≫
    etaleLocallyConstantAbSheafToGrpSheafIso S A

/-- The comparison takes a constant presheaf section to the corresponding constant function. -/
@[simp]
theorem constantSheafAbIsoEtaleLocallyConstantGrpSheaf_hom_toSheafify
    (U : S.Etaleᵒᵖ) (a : A) :
    (dsimp% (constantSheafAbIsoEtaleLocallyConstantGrpSheaf S A).hom.hom.app U
      (abelianSheafToGrpSheafObjEquiv _ U (.ofAdd
        ((toSheafify S.smallEtaleTopology ((Functor.const _).obj (AddCommGrpCat.of A))).app U
          a)))) =
      LocallyConstant.const U.unop.left (Multiplicative.ofAdd a) := by
  simp only [constantSheafAbIsoEtaleLocallyConstantGrpSheaf, Iso.trans_hom, Functor.mapIso_hom,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, GrpCat.hom_comp, MonoidHom.coe_comp,
    Function.comp_apply, abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv,
    toAdd_ofAdd, constantSheafAbIsoEtaleLocallyConstantAbSheaf_hom_toSheafify,
    etaleLocallyConstantAbSheafToGrpSheafIso_hom_app_apply]
  refine LocallyConstant.ext fun _ ↦ ?_
  simp only [LocallyConstant.map_apply, Function.comp_apply, LocallyConstant.coe_const,
    Function.const_apply]

/-- The inverse comparison sends the constant function with value `ofAdd a` to the class
of `a` in the underlying group sheaf. -/
@[simp]
theorem constantSheafAbIsoEtaleLocallyConstantGrpSheaf_inv_const (U : S.Etaleᵒᵖ) (a : A) :
    (constantSheafAbIsoEtaleLocallyConstantGrpSheaf S A).inv.hom.app U
      (LocallyConstant.const U.unop.left (Multiplicative.ofAdd a)) =
      abelianSheafToGrpSheafObjEquiv _ U (.ofAdd
        ((toSheafify S.smallEtaleTopology ((Functor.const _).obj (AddCommGrpCat.of A))).app U
          a)) := by
  rw [← constantSheafAbIsoEtaleLocallyConstantGrpSheaf_hom_toSheafify]
  exact ConcreteCategory.congr_hom
    (congr($((constantSheafAbIsoEtaleLocallyConstantGrpSheaf S A).hom_inv_id).hom.app U)) _

end Ab

end AlgebraicGeometry.Scheme
