/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Limits
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.SmallEtale.SchemeSite
import TauCeti.AlgebraicGeometry.Sites.Big.StructureSheaf
import TauCeti.AlgebraicGeometry.Sites.Etale.Subcanonical
import TauCeti.CategoryTheory.Sites.KernelPair

/-!
# The structure sheaf of an algebraic space

On the schemes `U` étale over an algebraic space `F`, the rule `U ↦ Γ(U, 𝒪_U)` is a sheaf of rings
(Stacks, Lemma 66.21.1 (03G6)). The *structure sheaf* `Spaces.AlgSpace.structureSheaf F` is the
sheaf of rings on the small étale site of `F` which restricts to it; it exists and is unique up to
isomorphism by the equivalence `Spaces.AlgSpace.smallEtaleSchemeSheafEquiv`
(Stacks, Definition 66.21.2 (03G7)).

The sections over an algebraic space `V` étale over `F` are computed on an étale cover `U ⟶ V` by a
scheme: they are the functions on `U` whose two pullbacks to `U ×_V U` agree
(`Spaces.AlgSpace.structureSheafSectionsEquiv`). In particular the global sections of the structure
sheaf of the quotient of a scheme `U` by an étale equivalence relation are the functions on `U`
invariant under the relation (`Spaces.AlgSpace.structureSheafAtlasEquiv`).

## Main declarations

* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.structureSheaf`: the structure sheaf of `F`.
* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.structureSheafObjIso`: its sections over a scheme `U`
  are `Γ(U, ⊤)`, naturally in `U`.
* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.structureSheafSectionsEquiv` and
  `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.structureSheafAtlasEquiv`: sections as
  functions on an étale cover or an étale atlas.
* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.structureSheafLift`: the homomorphism from
  a ring to the sections over `V` given by compatible homomorphisms to the functions on the schemes
  étale over `V`.
* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.etaleStructureSheafIso`: for the algebraic space of a
  scheme `X`, the structure sheaf restricts to `U ↦ Γ(U, ⊤)` on the small étale site of `X`.

## References

* [Stacks Project, Lemma 66.21.1](https://stacks.math.columbia.edu/tag/03G6)
* [Stacks Project, Definition 66.21.2](https://stacks.math.columbia.edu/tag/03G7)
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry.Spaces.AlgSpace

open _root_.AlgebraicGeometry SmallEtaleScheme

universe u

variable (F : AlgSpace.{u})

/-- The rule `U ↦ Γ(U, ⊤)` is a sheaf of rings on the schemes étale over `F`
(Stacks, Lemma 66.21.1 (03G6)). -/
@[stacks 03G6]
theorem isSheaf_smallEtaleScheme_Γ :
    Presheaf.IsSheaf (smallEtaleSchemeTopology F) ((forget F).op ⋙ Scheme.Γ) :=
  (forget F).op_comp_isSheaf_of_isSheaf _ _ _ Scheme.etaleTopology.isSheaf_Γ

/-- **The structure sheaf** of an algebraic space `F`: the sheaf of rings on the small étale site
of `F` whose restriction to schemes is `U ↦ Γ(U, ⊤)` (Stacks, Definition 66.21.2 (03G7)). -/
@[stacks 03G7]
noncomputable def structureSheaf : Sheaf (smallEtaleTopology F) CommRingCat.{u} :=
  (smallEtaleSchemeSheafEquiv F CommRingCat.{u}).functor.obj ⟨_, isSheaf_smallEtaleScheme_Γ F⟩

/-- The structure sheaf restricts to `U ↦ Γ(U, ⊤)` on the schemes étale over `F`. -/
noncomputable def structureSheafRestrictIso :
    (toSmallEtale F).op ⋙ (structureSheaf F).obj ≅ (forget F).op ⋙ Scheme.Γ :=
  smallEtaleSchemeSheafEquivFunctorIso ⟨_, isSheaf_smallEtaleScheme_Γ F⟩

variable {F}

/-- The sections of the structure sheaf over a scheme `U` étale over `F` are the functions
on `U`. -/
noncomputable def structureSheafObjIso (U : SmallEtaleScheme F) :
    (structureSheaf F).obj.obj (op ((toSmallEtale F).obj U)) ≅ Γ(U.left, ⊤) :=
  (structureSheafRestrictIso F).app (op U)

@[simp]
theorem structureSheafRestrictIso_app (U : SmallEtaleScheme F) :
    (structureSheafRestrictIso F).app (op U) = structureSheafObjIso U :=
  (rfl)

@[simp]
theorem structureSheafRestrictIso_hom_app (U : SmallEtaleScheme F) :
    (structureSheafRestrictIso F).hom.app (op U) = (structureSheafObjIso U).hom :=
  (rfl)

@[simp]
theorem structureSheafRestrictIso_inv_app (U : SmallEtaleScheme F) :
    (structureSheafRestrictIso F).inv.app (op U) = (structureSheafObjIso U).inv :=
  (rfl)

/-- Restriction of sections of the structure sheaf along a morphism of schemes étale over `F` is
pullback of functions. -/
@[reassoc]
theorem structureSheaf_map_toSmallEtale_map_op {U W : SmallEtaleScheme F} (f : W ⟶ U) :
    (structureSheaf F).obj.map ((toSmallEtale F).map f).op ≫ (structureSheafObjIso W).hom =
      (structureSheafObjIso U).hom ≫ f.left.appTop :=
  (structureSheafRestrictIso F).hom.naturality f.op

/-! ### Sections as functions on an étale cover -/

/-- The function on a scheme `U` étale over `F` obtained by pulling back a section of the structure
sheaf over `V` along a morphism `a : U ⟶ V` over `F`. -/
noncomputable def structureSheafPullback {V : SmallEtale F} {U : SmallEtaleScheme F}
    (a : (toSmallEtale F).obj U ⟶ V) : (structureSheaf F).obj.obj (op V) ⟶ Γ(U.left, ⊤) :=
  (structureSheaf F).obj.map a.op ≫ (structureSheafObjIso U).hom

/-- Restricting a section over `V` to `U` and regarding it as a function on `U` is pulling it back
to `U`. -/
@[reassoc (attr := simp)]
theorem structureSheaf_map_comp_structureSheafObjIso_hom {V : SmallEtale F}
    {U : SmallEtaleScheme F} (a : (toSmallEtale F).obj U ⟶ V) :
    (structureSheaf F).obj.map a.op ≫ (structureSheafObjIso U).hom = structureSheafPullback a :=
  (rfl)

/-- For a morphism `f` of schemes étale over `F`, pulling back sections of the structure sheaf is
pulling back functions. -/
@[reassoc (attr := simp)]
theorem structureSheafObjIso_hom_comp_appTop {U W : SmallEtaleScheme F} (f : W ⟶ U) :
    (structureSheafObjIso U).hom ≫ f.left.appTop =
      structureSheafPullback ((toSmallEtale F).map f) :=
  (structureSheaf_map_toSmallEtale_map_op f).symm

/-- Pulling back a section to `U` and then to `W` is pulling it back to `W`. -/
@[reassoc (attr := simp)]
theorem structureSheafPullback_comp_appTop {V : SmallEtale F} {U W : SmallEtaleScheme F}
    (a : (toSmallEtale F).obj U ⟶ V) (f : W ⟶ U) :
    structureSheafPullback a ≫ f.left.appTop =
      structureSheafPullback ((toSmallEtale F).map f ≫ a) := by
  rw [← structureSheaf_map_comp_structureSheafObjIso_hom a, Category.assoc,
    ← structureSheaf_map_toSmallEtale_map_op, ← Functor.map_comp_assoc, ← op_comp,
    structureSheaf_map_comp_structureSheafObjIso_hom]

/-- Restricting a section to `V'` and then pulling it back to `U` is pulling it back to `U`. -/
@[reassoc (attr := simp)]
theorem structureSheaf_map_comp_structureSheafPullback {V V' : SmallEtale F}
    {U : SmallEtaleScheme F} (g : V' ⟶ V) (a : (toSmallEtale F).obj U ⟶ V') :
    (structureSheaf F).obj.map g.op ≫ structureSheafPullback a =
      structureSheafPullback (a ≫ g) := by
  rw [← structureSheaf_map_comp_structureSheafObjIso_hom a, ← Functor.map_comp_assoc, ← op_comp,
    structureSheaf_map_comp_structureSheafObjIso_hom]

/-- For a scheme étale over `F`, pullback along the identity is `structureSheafObjIso`. -/
@[simp]
theorem structureSheafPullback_id (U : SmallEtaleScheme F) :
    structureSheafPullback (𝟙 ((toSmallEtale F).obj U)) = (structureSheafObjIso U).hom := by
  rw [← structureSheaf_map_comp_structureSheafObjIso_hom, op_id, CategoryTheory.Functor.map_id,
    Category.id_comp]

/-! ### Homomorphisms to rings of sections -/

section Lift

variable {R : CommRingCat.{u}} {V : SmallEtale F}

/-- Two homomorphisms from a ring to the sections over `V` are equal if they agree after pulling
back sections to one étale cover of `V` by a scheme. -/
theorem structureSheaf_hom_ext {U : SmallEtaleScheme F} {a : (toSmallEtale F).obj U ⟶ V}
    (ha : SurjectiveOnPoints a.left.hom) {φ ψ : R ⟶ (structureSheaf F).obj.obj (op V)}
    (h : φ ≫ structureSheafPullback a = ψ ≫ structureSheafPullback a) : φ = ψ := by
  refine (structureSheaf F).property.hom_ext_ofArrows (fun _ : Unit ↦ a) ?_ fun _ ↦ ?_
  · rw [Sieve.ofArrows, Presieve.ofArrows_pUnit]
    exact (generate_singleton_mem_smallEtaleTopology_iff a).2 ha
  · simpa [← cancel_mono (structureSheafObjIso U).hom] using h

/-- **The sections over `V` are the limit of the functions on the schemes étale over `V`.** Ring
homomorphisms `φ a : R ⟶ Γ(U, ⊤)`, one for each morphism `a : U ⟶ V` over `F` from a scheme étale
over `F`, which are compatible with pulling back functions, come from a unique homomorphism to the
sections of the structure sheaf over `V`. -/
theorem existsUnique_comp_structureSheafPullback_eq
    (φ : ∀ ⦃U : SmallEtaleScheme F⦄, ((toSmallEtale F).obj U ⟶ V) → (R ⟶ Γ(U.left, ⊤)))
    (hφ : ∀ ⦃U W : SmallEtaleScheme F⦄ (f : W ⟶ U) (a : (toSmallEtale F).obj U ⟶ V),
      φ a ≫ f.left.appTop = φ ((toSmallEtale F).map f ≫ a)) :
    ∃! ψ : R ⟶ (structureSheaf F).obj.obj (op V),
      ∀ ⦃U : SmallEtaleScheme F⦄ (a : (toSmallEtale F).obj U ⟶ V),
        ψ ≫ structureSheafPullback a = φ a := by
  obtain ⟨U, a, ha⟩ := exists_surjectiveOnPoints V
  -- The pullback of `φ b`, regarded as a section over `h_T`, along a morphism of schemes.
  have key {T T' : SmallEtaleScheme F} (b : (toSmallEtale F).obj T ⟶ V)
      (g : (toSmallEtale F).obj T' ⟶ (toSmallEtale F).obj T) :
      (φ b ≫ (structureSheafObjIso T).inv) ≫ structureSheafPullback g = φ (g ≫ b) := by
    obtain ⟨g, rfl⟩ := (toSmallEtale F).map_surjective g
    rw [← structureSheafObjIso_hom_comp_appTop, Category.assoc, Iso.inv_hom_id_assoc, hφ]
  refine existsUnique_of_exists_of_unique ?_ fun ψ ψ' h h' ↦
    structureSheaf_hom_ext ha ((h a).trans (h' a).symm)
  have hcov : Sieve.ofArrows _ (fun _ : Unit ↦ a) ∈ smallEtaleTopology F V := by
    rw [Sieve.ofArrows, Presieve.ofArrows_pUnit]
    exact (generate_singleton_mem_smallEtaleTopology_iff a).2 ha
  obtain ⟨ψ, hψ, -⟩ := (structureSheaf F).property.existsUnique_amalgamation_ofArrows _ hcov
    (fun _ ↦ φ a ≫ (structureSheafObjIso U).inv) fun W _ _ p q hpq ↦ by
      obtain ⟨T, c, hc⟩ := exists_surjectiveOnPoints W
      refine structureSheaf_hom_ext hc ?_
      simp only [Category.assoc, structureSheaf_map_comp_structureSheafPullback]
      rw [← Category.assoc, ← Category.assoc, key, key, Category.assoc, Category.assoc, hpq]
  have hψ : ψ ≫ structureSheafPullback a = φ a := by
    rw [← structureSheaf_map_comp_structureSheafObjIso_hom, ← Category.assoc, hψ ⟨⟩,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have key' {T T' : SmallEtaleScheme F} (b : (toSmallEtale F).obj T ⟶ V)
      (g : (toSmallEtale F).obj T' ⟶ (toSmallEtale F).obj T) :
      ((ψ ≫ structureSheafPullback b) ≫ (structureSheafObjIso T).inv) ≫ structureSheafPullback g =
        ψ ≫ structureSheafPullback (g ≫ b) := by
    obtain ⟨g, rfl⟩ := (toSmallEtale F).map_surjective g
    rw [← structureSheafObjIso_hom_comp_appTop, Category.assoc, Iso.inv_hom_id_assoc,
      Category.assoc, structureSheafPullback_comp_appTop]
  refine ⟨ψ, fun T b ↦ ?_⟩
  -- Compare the two functions on `T` after pulling them back to an étale cover of `T ×_V U`.
  obtain ⟨T', c, hc⟩ := exists_surjectiveOnPoints (pullback b a)
  have hfst : SurjectiveOnPoints (c ≫ pullback.fst b a).left.hom :=
    SurjectiveOnPoints.comp_mem _ _ hc <| MorphismProperty.of_isPullback
      (SmallEtale.isPullback_iff.1 (IsPullback.of_hasPullback b a)).flip ha
  rw [← cancel_mono (structureSheafObjIso T).inv]
  refine structureSheaf_hom_ext hfst ?_
  rw [key, key', Category.assoc, pullback.condition, ← Category.assoc, ← key, ← key', hψ]

/-- The ring homomorphism to the sections of the structure sheaf over `V` given by compatible
homomorphisms to the functions on all schemes étale over `V`. -/
noncomputable def structureSheafLift
    (φ : ∀ ⦃U : SmallEtaleScheme F⦄, ((toSmallEtale F).obj U ⟶ V) → (R ⟶ Γ(U.left, ⊤)))
    (hφ : ∀ ⦃U W : SmallEtaleScheme F⦄ (f : W ⟶ U) (a : (toSmallEtale F).obj U ⟶ V),
      φ a ≫ f.left.appTop = φ ((toSmallEtale F).map f ≫ a)) :
    R ⟶ (structureSheaf F).obj.obj (op V) :=
  (existsUnique_comp_structureSheafPullback_eq φ hφ).choose

@[reassoc (attr := simp)]
theorem structureSheafLift_comp_structureSheafPullback
    (φ : ∀ ⦃U : SmallEtaleScheme F⦄, ((toSmallEtale F).obj U ⟶ V) → (R ⟶ Γ(U.left, ⊤)))
    (hφ : ∀ ⦃U W : SmallEtaleScheme F⦄ (f : W ⟶ U) (a : (toSmallEtale F).obj U ⟶ V),
      φ a ≫ f.left.appTop = φ ((toSmallEtale F).map f ≫ a))
    {U : SmallEtaleScheme F} (a : (toSmallEtale F).obj U ⟶ V) :
    structureSheafLift φ hφ ≫ structureSheafPullback a = φ a :=
  (existsUnique_comp_structureSheafPullback_eq φ hφ).choose_spec.1 a

end Lift

section Cover

variable {V : SmallEtale F} {U R : SmallEtaleScheme F} {a : (toSmallEtale F).obj U ⟶ V}
  {p q : R ⟶ U}

/-- A function on an étale cover `U` of `V` whose two pullbacks to `R = U ×_V U` agree is the
pullback of a unique section of the structure sheaf over `V`. -/
theorem existsUnique_structureSheafPullback_eq (ha : SurjectiveOnPoints a.left.hom)
    (h : IsPullback ((toSmallEtale F).map p) ((toSmallEtale F).map q) a a) {s : Γ(U.left, ⊤)}
    (hs : p.left.appTop s = q.left.appTop s) : ∃! t, structureSheafPullback a t = s := by
  let P := (structureSheaf F).obj ⋙ CategoryTheory.forget CommRingCat.{u}
  have hP : Presieve.IsSheaf (smallEtaleTopology F) P :=
    (isSheaf_iff_isSheaf_of_type _ _).1
      (Presheaf.isSheaf_comp_of_isSheaf _ _ _ (structureSheaf F).property)
  -- Transport the function `s` to a section over `U`, and descend it.
  obtain ⟨t, ht, ht'⟩ := hP.existsUnique_restriction_of_covering_singleton a
    ((generate_singleton_mem_smallEtaleTopology_iff a).2 ha) h ((structureSheafObjIso U).inv s) <|
    (ConcreteCategory.bijective_of_isIso (structureSheafObjIso R).hom).injective <| by
      have key (f : R ⟶ U) : (structureSheafObjIso R).hom ((structureSheaf F).obj.map
          ((toSmallEtale F).map f).op ((structureSheafObjIso U).inv s)) = f.left.appTop s := by
        rw [← ConcreteCategory.comp_apply, structureSheaf_map_toSmallEtale_map_op,
          ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
      exact (key p).trans (hs.trans (key q).symm)
  have hiff (t) : structureSheafPullback a t = s ↔
      (structureSheaf F).obj.map a.op t = (structureSheafObjIso U).inv s := by
    rw [structureSheafPullback, ConcreteCategory.comp_apply]
    exact ⟨fun h ↦ by simp [← h], fun h ↦ by simp [h]⟩
  exact ⟨t, (hiff t).2 ht, fun t' h' ↦ ht' t' ((hiff t').1 h')⟩

/-- The two pullbacks to `R` of a section over `V` agree. -/
theorem structureSheafPullback_mem_eqLocus
    (h : (toSmallEtale F).map p ≫ a = (toSmallEtale F).map q ≫ a)
    (t : (structureSheaf F).obj.obj (op V)) :
    structureSheafPullback a t ∈ p.left.appTop.hom.eqLocus q.left.appTop.hom := by
  have := (structureSheafPullback_comp_appTop a p).trans
    ((congrArg structureSheafPullback h).trans (structureSheafPullback_comp_appTop a q).symm)
  exact ConcreteCategory.congr_hom this t

/-- **Sections of the structure sheaf on an étale cover.** Let `a : U ⟶ V` be a morphism over `F`
from a scheme, surjective on points, and let `R = U ×_V U`. The sections of the structure sheaf over
`V` are the functions on `U` whose two pullbacks to `R` agree. -/
noncomputable def structureSheafSectionsEquiv (ha : SurjectiveOnPoints a.left.hom)
    (h : IsPullback ((toSmallEtale F).map p) ((toSmallEtale F).map q) a a) :
    (structureSheaf F).obj.obj (op V) ≃+* p.left.appTop.hom.eqLocus q.left.appTop.hom :=
  RingEquiv.ofBijective
    ((structureSheafPullback a).hom.codRestrict _ (structureSheafPullback_mem_eqLocus h.w)) <| by
    refine Function.bijective_iff_existsUnique _ |>.2 fun ⟨s, hs⟩ ↦ ?_
    simpa only [Subtype.ext_iff] using! existsUnique_structureSheafPullback_eq ha h hs

@[simp]
theorem coe_structureSheafSectionsEquiv (ha : SurjectiveOnPoints a.left.hom)
    (h : IsPullback ((toSmallEtale F).map p) ((toSmallEtale F).map q) a a)
    (t : (structureSheaf F).obj.obj (op V)) :
    (structureSheafSectionsEquiv ha h t : Γ(U.left, ⊤)) = structureSheafPullback a t :=
  (rfl)

end Cover

section Atlas

variable {V : SmallEtale F} {U R : Scheme.{u}} {a : yoneda.obj U ⟶ V.left.obj} {p q : R ⟶ U}

/-- **Sections of the structure sheaf on an étale atlas.** Let `a : h_U ⟶ V` be an étale atlas of an
algebraic space `V` étale over `F`, and `R = U ×_V U`. The sections of the structure sheaf over `V`
are the functions on `U` whose two pullbacks to `R` agree. For `V` the identity of `F`, these are
the global sections; if moreover `F` is the quotient of `U` by an étale equivalence relation `R`,
they are the functions on `U` invariant under `R`. -/
noncomputable def structureSheafAtlasEquiv (ha : EtaleAtlas a)
    (h : IsPullback (yoneda.map p) (yoneda.map q) a a) :
    (structureSheaf F).obj.obj (op V) ≃+* p.appTop.hom.eqLocus q.appTop.hom :=
  have hae : IsEtaleSpace a := .of_etale ha.etale
  have hp : Etale p := ha.etale.property a _ _ h.flip
  let R' : SmallEtaleScheme F :=
    chart (yoneda.map p ≫ a) ((IsEtaleSpace.yoneda_map_iff.2 hp).comp hae)
  let p' : R' ⟶ chart a hae := MorphismProperty.CostructuredArrow.homMk p trivial
  let q' : R' ⟶ chart a hae := MorphismProperty.CostructuredArrow.homMk q trivial <|
    ObjectProperty.hom_ext _ ((Category.assoc _ _ _).trans (h.w_assoc V.hom.hom)).symm
  structureSheafSectionsEquiv (a := chartHom a hae) (p := p') (q := q')
    (by rw [chartHom_left_hom]; exact ha.surjectiveOnPoints) <| SmallEtale.isPullback_iff.2 <| by
      rw [chartHom_left_hom, toSmallEtale_map_left, toSmallEtale_map_left, ofScheme_map_hom,
        ofScheme_map_hom]
      -- The four morphisms are now those of `h`. Their sources are still written with
      -- `toSmallEtale F`, and are `h_R` and `h_U` by `toSmallEtale_obj_left`.
      exact h

/-- The function on an étale atlas `U` of `V` corresponding to a section over `V` is its pullback
to `U`. -/
@[simp]
theorem coe_structureSheafAtlasEquiv (ha : EtaleAtlas a)
    (h : IsPullback (yoneda.map p) (yoneda.map q) a a) (t : (structureSheaf F).obj.obj (op V)) :
    (structureSheafAtlasEquiv ha h t : Γ(U, ⊤)) =
      structureSheafPullback (chartHom a (.of_etale ha.etale)) t :=
  (rfl)

end Atlas

/-- For the algebraic space `h_X` of a scheme `X`, the structure sheaf restricts to the sheaf
`U ↦ Γ(U, ⊤)` on the small étale site of `X`. -/
noncomputable def etaleStructureSheafIso (X : Scheme.{u}) :
    (ofEtale X ⋙ toSmallEtale (ofScheme.obj X)).op ⋙ (structureSheaf (ofScheme.obj X)).obj ≅
      (Scheme.Etale.forget X ⋙ Over.forget X).op ⋙ Scheme.Γ :=
  Functor.isoWhiskerLeft (ofEtale X).op (structureSheafRestrictIso (ofScheme.obj X))

@[simp]
theorem etaleStructureSheafIso_app (X : Scheme.{u}) (U : X.Etale) :
    (etaleStructureSheafIso X).app (op U) = structureSheafObjIso ((ofEtale X).obj U) :=
  (rfl)

@[simp]
theorem etaleStructureSheafIso_hom_app (X : Scheme.{u}) (U : X.Etale) :
    (etaleStructureSheafIso X).hom.app (op U) = (structureSheafObjIso ((ofEtale X).obj U)).hom :=
  (rfl)

@[simp]
theorem etaleStructureSheafIso_inv_app (X : Scheme.{u}) (U : X.Etale) :
    (etaleStructureSheafIso X).inv.app (op U) = (structureSheafObjIso ((ofEtale X).obj U)).inv :=
  (rfl)

end TauCeti.AlgebraicGeometry.Spaces.AlgSpace
