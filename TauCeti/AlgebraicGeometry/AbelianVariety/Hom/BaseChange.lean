/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.MorphismGroup
public import TauCeti.AlgebraicGeometry.Fibers
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.Points
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.Pullback
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.Sections

/-!
# Base change of abelian-variety homomorphisms

The point-group comparison is adapted from Axel Delaval, Jie Xu, and Shitan Xu's Jacobian library,
release `baef7723da528551b7d2f93bd9a9a53303b04dbc`,
`Jacobian/AlgebraicGeometry/BaseChange/GroupPoints.lean`, declarations
`AlgebraicGeometry.baseChangeHomMulEquiv` and `AlgebraicGeometry.baseChangeHomMulEquiv_postcomp`.
The projection `AbelianVariety.baseChangeπ` respects multiplication
(`AbelianVariety.mul_left_baseChangeπ`), so `CategoryTheory.Over.homMulEquivOfIsPullback`
gives the point comparison directly on the pullback square of the abelian variety.

This file makes extension of the base field functorial on abelian varieties. For a field
extension `K → L`, pullback from schemes over `Spec K` to schemes over `Spec L` carries an
abelian-variety homomorphism `A ⟶ B` to a homomorphism `A.baseChange L ⟶ B.baseChange L`.
These maps assemble into `AbelianVariety.baseChangeFunctor`.

Base change also respects the pointwise group law on homomorphisms of
`TauCeti.AlgebraicGeometry.AbelianVariety.MorphismGroup`:
`AbelianVariety.Hom.baseChangeMonoidHom` bundles it as a homomorphism
`(A ⟶ B) →* (A.baseChange L ⟶ B.baseChange L)` of the homomorphism groups, with
`AbelianVariety.Hom.baseChange_one`, `baseChange_mul`, `baseChange_inv`, `baseChange_div` and
`baseChange_zpow` its unbundled forms. It is injective (`AbelianVariety.Hom.baseChange_injective`,
`AbelianVariety.Hom.baseChange_inj`), since pullback along the faithfully flat `Spec L ⟶ Spec K` is
faithful. So `AbelianVariety.baseChangeFunctor` is faithful. Base change also preserves
scheme-theoretic kernels (`AbelianVariety.isPullback_toOverHom_baseChange`).

A homomorphism `D ⟶ B.baseChange L` over `L` is determined by its composite with the projection
`B.baseChange L ⟶ B`; `AbelianVariety.compBaseChangeπMonoidHom` is this embedding of groups.

A homomorphism `τ : L →ₐ[K] M` of extensions of `K` gives a projection `A_M ⟶ A_L`
(`AbelianVariety.baseChangeMap`), functorially in `τ`, over the projections to `A`. It is the base
change of `Spec M ⟶ Spec L` (`AbelianVariety.isPullback_baseChangeMap`), and its properties are
those of the comparison map `TauCeti.genericFiberMap` between scalar extensions of a scheme.

This lets base-change comparisons of abelian varieties be stated as isomorphisms of abelian
varieties, not merely as isomorphisms of their underlying schemes.

No external mathematics is vendored. The implementation uses Mathlib's lax monoidal pullback
functor on `Over` categories, whose action on group objects proves that the pulled-back morphism
preserves the unit and multiplication, together with Mathlib's multiplicativity of a monoidal
functor on morphisms into a monoid object (`CategoryTheory.Functor.map_mul`).
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj

namespace TauCeti

namespace AlgebraicGeometry

universe u

namespace AbelianVariety

variable {K : Type u} [Field K]

noncomputable section

/-- Base change of a homomorphism of abelian varieties along a field extension.

This is the morphism obtained by applying pullback in the appropriate `Over` category. The
monoidal structure on pullback ensures that it is again a group-scheme homomorphism. -/
noncomputable def Hom.baseChange {A B : AbelianVariety K} (f : A ⟶ B)
    (L : Type u) [Field L] [Algebra K L] : A.baseChange L ⟶ B.baseChange L := by
  let F := Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))
  exact InducedCategory.homMk
    (eqToHom (commGrpMk_baseChange_toOver A L) ≫ F.mapCommGrp.map f.hom ≫
      eqToHom (commGrpMk_baseChange_toOver B L).symm)

/-- After forgetting commutativity, the base-changed homomorphism is the pullback of the
underlying group-scheme morphism, transported to the group objects of the base changes. -/
lemma forget₂Grp_map_baseChange {A B : AbelianVariety K} (f : A ⟶ B)
    (L : Type u) [Field L] [Algebra K L] :
    (CommGrp.forget₂Grp _).map (Hom.baseChange f L).hom =
      eqToHom (congrArg (CommGrp.forget₂Grp _).obj (commGrpMk_baseChange_toOver A L)) ≫
        (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).mapGrp.map
          ((CommGrp.forget₂Grp _).map f.hom) ≫
        eqToHom (congrArg (CommGrp.forget₂Grp _).obj (commGrpMk_baseChange_toOver B L)).symm := by
  -- Expose the commutative group morphism supplied to `InducedCategory.homMk`.
  change (CommGrp.forget₂Grp _).map
      (eqToHom (commGrpMk_baseChange_toOver A L) ≫
        (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).mapCommGrp.map f.hom ≫
        eqToHom (commGrpMk_baseChange_toOver B L).symm) = _
  simp only [Functor.map_comp, eqToHom_map]
  -- `forget₂Grp` is `inducedFunctor CommGrp.toGrp` and `mapCommGrp` maps by `homMk` of
  -- `mapGrp`, so both sides agree definitionally; the source and target group objects
  -- also agree only up to this unfolding, so no rewrite lemma can replace `rfl` here.
  rfl

/-- The underlying morphism over `Spec L` of a base-changed homomorphism is the pullback of its
underlying morphism over `Spec K`. -/
@[simp]
lemma Hom.toOverHom_baseChange {A B : AbelianVariety K} (f : A ⟶ B)
    (L : Type u) [Field L] [Algebra K L] :
    Hom.toOverHom (Hom.baseChange f L) =
      eqToHom (baseChange_toOver A L) ≫
        (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).map
          (Hom.toOverHom f) ≫
        eqToHom (baseChange_toOver B L).symm := by
  -- No public rewrite lemma exposes both induced-category and `CommGrp.forget` wrappers;
  -- `change` displays the morphism supplied to `InducedCategory.homMk`.
  change (CommGrp.forget _).map
      (eqToHom (commGrpMk_baseChange_toOver A L) ≫
        (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).mapCommGrp.map f.hom ≫
        eqToHom (commGrpMk_baseChange_toOver B L).symm) = _
  simp only [Functor.map_comp, eqToHom_map]
  rfl

/-- The underlying scheme morphism of a base-changed homomorphism is the left component of the
pulled-back morphism in the `Over` category. -/
@[simp]
lemma Hom.toSchemeHom_baseChange {A B : AbelianVariety K} (f : A ⟶ B)
    (L : Type u) [Field L] [Algebra K L] :
    Hom.toSchemeHom (Hom.baseChange f L) =
      (eqToHom (baseChange_toOver A L) ≫
        (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).map
          (Hom.toOverHom f) ≫
        eqToHom (baseChange_toOver B L).symm).left :=
  congrArg Over.Hom.left (Hom.toOverHom_baseChange f L)

/-- The projection of the underlying scheme of a base-changed abelian variety to the original
underlying scheme. -/
def baseChangeπ (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] :
    (A.baseChange L).toScheme ⟶ A.toScheme :=
  eqToHom (congrArg Over.left (baseChange_toOver A L)) ≫
    pullback.fst A.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K L)))

/-- The base-change projection is the first projection of the fibre product
`A ×_{Spec K} Spec L`, through the identification `baseChange_toOver`. -/
lemma baseChangeπ_def (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] :
    A.baseChangeπ L = eqToHom (congrArg Over.left (baseChange_toOver A L)) ≫
      pullback.fst A.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
  (rfl)

/-- The base-change projection and the structure morphism to the extension field exhibit the
underlying scheme of the base change as a pullback. -/
lemma isPullback_baseChangeπ (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] :
    IsPullback (A.baseChangeπ L) (A.baseChange L).toOver.hom A.toOver.hom
      (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
  refine (IsPullback.of_hasPullback A.toOver.hom _).of_iso'
    (eqToIso (congrArg Over.left (baseChange_toOver A L)))
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · simp only [baseChangeπ, Iso.refl_hom, Category.comp_id, eqToIso.hom]
  · rw [Iso.refl_hom, Category.comp_id]
    simpa only [Over.eqToHom_left, eqToIso.hom, Over.pullback_obj_hom] using
      Over.w (eqToHom (baseChange_toOver A L))

section FieldMap

variable {L M N : Type u} [Field L] [Algebra K L] [Field M] [Algebra K M]
  [Field N] [Algebra K N]

/-- The projection `A_M ⟶ A_L` attached to a homomorphism `τ : L →ₐ[K] M` of extensions of `K`, that
is, `A ×_K Spec τ`: the comparison map `TauCeti.genericFiberMap` of the scalar extensions of `A`,
through the identifications `baseChange_toOver`. -/
noncomputable def baseChangeMap (A : AbelianVariety K) (τ : L →ₐ[K] M) :
    (A.baseChange M).toScheme ⟶ (A.baseChange L).toScheme :=
  -- `Y` is given so that the first two morphisms compose without unfolding `genericFiber`.
  eqToHom (Y := (genericFiber K M A.toOver.hom).left)
      (congrArg Over.left (baseChange_toOver A M)) ≫
    genericFiberMap K τ A.toOver.hom ≫ eqToHom (congrArg Over.left (baseChange_toOver A L)).symm

/-- `AbelianVariety.baseChangeMap` is the comparison map `TauCeti.genericFiberMap` of the scalar
extensions of `A`, through the identifications `baseChange_toOver`. -/
theorem baseChangeMap_def (A : AbelianVariety K) (τ : L →ₐ[K] M) :
    A.baseChangeMap τ =
      eqToHom (Y := (genericFiber K M A.toOver.hom).left)
          (congrArg Over.left (baseChange_toOver A M)) ≫
        genericFiberMap K τ A.toOver.hom ≫
          eqToHom (congrArg Over.left (baseChange_toOver A L)).symm :=
  (rfl)

/-- `AbelianVariety.baseChangeMap` is a morphism over `A`. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_baseChangeπ (A : AbelianVariety K) (τ : L →ₐ[K] M) :
    A.baseChangeMap τ ≫ A.baseChangeπ L = A.baseChangeπ M := by
  simp only [baseChangeMap, baseChangeπ, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, genericFiberMap_genericFiberι]

/-- The scheme `A_M` is the fibre product of `A_L` and `Spec M` over `Spec L`, for the projection
`AbelianVariety.baseChangeMap` attached to `τ : L →ₐ[K] M`. -/
theorem isPullback_baseChangeMap (A : AbelianVariety K) (τ : L →ₐ[K] M) :
    IsPullback (A.baseChangeMap τ) (A.baseChange M).toOver.hom (A.baseChange L).toOver.hom
      (Spec.map (CommRingCat.ofHom τ.toRingHom)) := by
  refine (isPullback_genericFiberMap K τ A.toOver.hom).of_iso'
    (eqToIso (congrArg Over.left (baseChange_toOver A M)))
    (eqToIso (congrArg Over.left (baseChange_toOver A L))) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_
    (by simp)
  · simp only [baseChangeMap, eqToIso.hom, Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id]
  · simpa only [Over.eqToHom_left, eqToIso.hom, Iso.refl_hom, Category.comp_id,
      Over.pullback_obj_hom, Over.mk_hom] using Over.w (eqToHom (baseChange_toOver A M))
  · simpa only [Over.eqToHom_left, eqToIso.hom, Iso.refl_hom, Category.comp_id,
      Over.pullback_obj_hom, Over.mk_hom] using Over.w (eqToHom (baseChange_toOver A L))

/-- `AbelianVariety.baseChangeMap` lies over `Spec τ`. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_hom (A : AbelianVariety K) (τ : L →ₐ[K] M) :
    A.baseChangeMap τ ≫ (A.baseChange L).toOver.hom =
      (A.baseChange M).toOver.hom ≫ Spec.map (CommRingCat.ofHom τ.toRingHom) :=
  (A.isPullback_baseChangeMap τ).w

/-- The identity of `L` gives the identity of `A_L`. -/
@[simp]
theorem baseChangeMap_id (A : AbelianVariety K) : A.baseChangeMap (AlgHom.id K L) = 𝟙 _ := by
  simp only [baseChangeMap, genericFiberMap_id, Category.id_comp, eqToHom_trans, eqToHom_refl]

/-- The projections are compatible with composition of maps of fields. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_comp (A : AbelianVariety K) (τ : L →ₐ[K] M) (σ : M →ₐ[K] N) :
    A.baseChangeMap σ ≫ A.baseChangeMap τ = A.baseChangeMap (σ.comp τ) := by
  simp only [baseChangeMap, genericFiberMap_comp, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]

end FieldMap

/-- The underlying scheme map of a base-changed homomorphism is the pullback of the original
scheme map along the base-change projection on the target. -/
lemma isPullback_toSchemeHom_baseChange {A B : AbelianVariety K} (f : A ⟶ B)
    (L : Type u) [Field L] [Algebra K L] :
    IsPullback (Hom.toSchemeHom (Hom.baseChange f L)) (A.baseChangeπ L) (B.baseChangeπ L)
      (Hom.toSchemeHom f) := by
  refine (Over.isPullback_pullback_map_left (Spec.map (CommRingCat.ofHom (algebraMap K L)))
      (Hom.toOverHom f)).of_iso'
    (eqToIso (congrArg Over.left (baseChange_toOver A L)))
    (eqToIso (congrArg Over.left (baseChange_toOver B L)))
    (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ (by simp)
  · simp only [Hom.toSchemeHom_baseChange, Over.comp_left, Over.eqToHom_left,
      eqToIso.hom, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  · simp only [baseChangeπ, eqToIso.hom, Iso.refl_hom, Category.comp_id]
  · simp only [baseChangeπ, eqToIso.hom, Iso.refl_hom, Category.comp_id]

/-- **Extension of the ground field is injective on homomorphisms.** Base change is pullback
along the flat, surjective and quasi-compact morphism `Spec L → Spec K`, which is faithful
(fpqc descent). -/
theorem Hom.baseChange_injective (A B : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] :
    Function.Injective fun f : A ⟶ B ↦ Hom.baseChange f L := by
  intro f g h
  have h' := congrArg Hom.toOverHom h
  simp only [Hom.toOverHom_baseChange, cancel_epi, cancel_mono] at h'
  exact Hom.toOverHom_injective
    ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).map_injective h')

/-- Extension of the ground field cancels from an equation of homomorphisms
(`AbelianVariety.Hom.baseChange_injective`). -/
@[simp]
theorem Hom.baseChange_inj {A B : AbelianVariety K} {f g : A ⟶ B} (L : Type u) [Field L]
    [Algebra K L] : Hom.baseChange f L = Hom.baseChange g L ↔ f = g :=
  (Hom.baseChange_injective A B L).eq_iff

/-- A property invariant under isomorphisms holds for the underlying scheme morphism of a
base-changed homomorphism exactly when it holds for the pullback morphism. -/
lemma baseChange_property_iff {A B : AbelianVariety K} (f : A ⟶ B)
    (L : Type u) [Field L] [Algebra K L]
    (P : MorphismProperty Scheme) [P.RespectsIso] :
    P (Hom.toSchemeHom (Hom.baseChange f L)) ↔
      P ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).map
        (Hom.toOverHom f)).left := by
  rw [Hom.toSchemeHom_baseChange, Over.comp_left, Over.comp_left, Over.eqToHom_left,
    Over.eqToHom_left, P.cancel_left_of_respectsIso, P.cancel_right_of_respectsIso]

/-- A property of morphisms of schemes that is stable under base change and descends along
faithfully flat quasi-compact morphisms holds for a homomorphism of abelian varieties exactly when
it holds for its base change along a field extension. -/
theorem property_toSchemeHom_baseChange_iff {A B : AbelianVariety K} (f : A ⟶ B)
    (L : Type u) [Field L] [Algebra K L]
    (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)] :
    P (Hom.toSchemeHom (Hom.baseChange f L)) ↔ P (Hom.toSchemeHom f) := by
  let Q : MorphismProperty Scheme.{u} := @Surjective ⊓ @Flat ⊓ @QuasiCompact
  have : (@Surjective ⊓ @Flat : MorphismProperty Scheme.{u}).IsStableUnderBaseChange :=
    MorphismProperty.IsStableUnderBaseChange.inf
  have : Q.IsStableUnderBaseChange := MorphismProperty.IsStableUnderBaseChange.inf
  exact MorphismProperty.iff_of_isPullback (P := P) (Q := Q) (isPullback_toSchemeHom_baseChange f L)
    (Q.of_isPullback (isPullback_baseChangeπ B L).flip
      ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩)

/-- A homomorphism of abelian varieties is finite exactly when its base change along a field
extension is finite. -/
@[simp↓]
theorem isFinite_toSchemeHom_baseChange_iff {A B : AbelianVariety K} (f : A ⟶ B)
    (L : Type u) [Field L] [Algebra K L] :
    IsFinite (Hom.toSchemeHom (Hom.baseChange f L)) ↔ IsFinite (Hom.toSchemeHom f) :=
  property_toSchemeHom_baseChange_iff f L @IsFinite

/-- Extending the ground field preserves closed immersions of abelian varieties. -/
instance isClosedImmersion_baseChange {A B : AbelianVariety K} (f : A ⟶ B)
    (L : Type u) [Field L] [Algebra K L] [IsClosedImmersion (Hom.toSchemeHom f)] :
    IsClosedImmersion (Hom.toSchemeHom (Hom.baseChange f L)) :=
  (baseChange_property_iff f L @IsClosedImmersion).mpr
    (MorphismProperty.overPullbackMap _ (Hom.toOverHom f) inferInstance)

/-- Base change preserves identity homomorphisms. -/
@[simp]
lemma Hom.baseChange_id (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] :
    Hom.baseChange (𝟙 A) L = 𝟙 (A.baseChange L) := by
  apply InducedCategory.hom_ext
  -- `InducedCategory.hom_ext` leaves bundled `CommGrp` morphisms; `change` displays the
  -- morphism supplied by `Hom.baseChange`, for which the functor identity law applies.
  change eqToHom (commGrpMk_baseChange_toOver A L) ≫
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).mapCommGrp.map
        (𝟙 (CommGrp.mk A.toOver)) ≫
      eqToHom (commGrpMk_baseChange_toOver A L).symm = 𝟙 (CommGrp.mk (A.baseChange L).toOver)
  simp

/-- Base change preserves composition of homomorphisms. -/
@[simp]
lemma Hom.baseChange_comp {A B C : AbelianVariety K} (f : A ⟶ B) (g : B ⟶ C)
    (L : Type u) [Field L] [Algebra K L] :
    Hom.baseChange (f ≫ g) L = Hom.baseChange f L ≫ Hom.baseChange g L := by
  apply InducedCategory.hom_ext
  -- As above, this exposes the bundled morphisms supplied to `InducedCategory.homMk`, so the
  -- functor composition law and cancellation of the transport isomorphisms can be used.
  change eqToHom (commGrpMk_baseChange_toOver A L) ≫
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).mapCommGrp.map
        (f.hom ≫ g.hom) ≫ eqToHom (commGrpMk_baseChange_toOver C L).symm =
    (eqToHom (commGrpMk_baseChange_toOver A L) ≫
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).mapCommGrp.map f.hom ≫
      eqToHom (commGrpMk_baseChange_toOver B L).symm) ≫
    (eqToHom (commGrpMk_baseChange_toOver B L) ≫
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).mapCommGrp.map g.hom ≫
      eqToHom (commGrpMk_baseChange_toOver C L).symm)
  simp [Category.assoc]

/-- Extension of the base field defines a functor between the categories of abelian varieties.

Its action is characterized by `AbelianVariety.baseChangeFunctor_obj` and
`AbelianVariety.baseChangeFunctor_map`. -/
noncomputable def baseChangeFunctor (L : Type u) [Field L] [Algebra K L] :
    AbelianVariety K ⥤ AbelianVariety L where
  obj A := A.baseChange L
  map f := Hom.baseChange f L
  map_id A := Hom.baseChange_id A L
  map_comp f g := Hom.baseChange_comp f g L

@[simp]
lemma baseChangeFunctor_obj (L : Type u) [Field L] [Algebra K L] (A : AbelianVariety K) :
    (baseChangeFunctor L).obj A = A.baseChange L :=
  (rfl)

@[simp]
lemma baseChangeFunctor_map {A B : AbelianVariety K} (L : Type u) [Field L] [Algebra K L]
    (f : A ⟶ B) : (baseChangeFunctor L).map f =
      eqToHom (baseChangeFunctor_obj L A) ≫ Hom.baseChange f L ≫
        eqToHom (baseChangeFunctor_obj L B).symm :=
  (rfl)

/-! ### Compatibility with the pointwise group law

Base change is a homomorphism for the pointwise group law of
`TauCeti.AlgebraicGeometry.AbelianVariety.MorphismGroup`, not merely a functor. The two
instances below say that the transport isomorphism `eqToHom (baseChange_toOver A L)` between the
group scheme underlying `A.baseChange L` and the pullback of the one underlying `A` is an
isomorphism of monoid objects. Together with Mathlib's multiplicativity of a monoidal functor on
morphisms into a monoid object they give the two lemmas that follow, and they let a morphism into
the pullback of `A` be read as a homomorphism into `A.baseChange L`. -/

open scoped Hom

/-- The transport isomorphism identifying the group scheme underlying `A.baseChange L` with the
pullback of the group scheme underlying `A` preserves the unit and the multiplication: by
construction, those of the base change *are* the pulled-back ones. -/
instance isMonHom_eqToHom_baseChange_toOver (A : AbelianVariety K) (L : Type u) [Field L]
    [Algebra K L] :
    IsMonHom (eqToHom (baseChange_toOver A L)) where
  one_hom := by rw [baseChange_one, Functor.obj.η_def]
  mul_hom := by rw [baseChange_mul, Functor.obj.μ_def]

/-- The inverse transport isomorphism is a homomorphism of monoid objects as well. -/
instance isMonHom_eqToHom_baseChange_toOver_symm (A : AbelianVariety K) (L : Type u)
    [Field L] [Algebra K L] :
    IsMonHom (eqToHom (baseChange_toOver A L).symm) :=
  haveI : IsMonHom (eqToIso (baseChange_toOver A L)).hom :=
    isMonHom_eqToHom_baseChange_toOver A L
  inferInstanceAs (IsMonHom (eqToIso (baseChange_toOver A L)).inv)

/-- **Scheme-theoretic kernels commute with field extension.** If an abelian variety `C` is the
scheme-theoretic kernel of `q : B ⟶ Q`, then `C_L` is the scheme-theoretic kernel of
`q_L : B_L ⟶ Q_L` for every field extension `L / K`. -/
theorem isPullback_toOverHom_baseChange {B C Q : AbelianVariety K} {i : C ⟶ B} {q : B ⟶ Q}
    (L : Type u) [Field L] [Algebra K L]
    (h : IsPullback (Hom.toOverHom i) (CartesianMonoidalCategory.toUnit C.toOver)
      (Hom.toOverHom q) η[Q.toOver]) :
    IsPullback (Hom.toOverHom (Hom.baseChange i L))
      (CartesianMonoidalCategory.toUnit (C.baseChange L).toOver)
      (Hom.toOverHom (Hom.baseChange q L)) η[(Q.baseChange L).toOver] := by
  refine (Over.isPullback_pullback_map_one
    (Spec.map (CommRingCat.ofHom (algebraMap K L))) h).of_iso
      (eqToIso (baseChange_toOver C L).symm) (eqToIso (baseChange_toOver B L).symm) (Iso.refl _)
      (eqToIso (baseChange_toOver Q L).symm) (by simp) (Subsingleton.elim _ _) (by simp) ?_
  rw [Iso.refl_hom, Category.id_comp, eqToIso.hom]
  exact IsMonHom.one_hom (eqToHom (baseChange_toOver Q L).symm)

/-- Base change carries the identity element of the group of homomorphisms — the homomorphism
factoring through the unit section — to the identity element. -/
@[simp]
lemma Hom.baseChange_one (A B : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] :
    Hom.baseChange (1 : A ⟶ B) L = 1 := by
  apply Hom.toOverFunctor.map_injective
  simp only [Hom.toOverHom_baseChange, Hom.toOverHom_one, Functor.map_one, MonObj.one_comp,
    MonObj.comp_one]
  rfl

/-- Base change is multiplicative for the pointwise group law: pulling back the pointwise product
of two homomorphisms gives the pointwise product of their pullbacks. -/
@[simp]
lemma Hom.baseChange_mul {A B : AbelianVariety K} (f g : A ⟶ B)
    (L : Type u) [Field L] [Algebra K L] :
    Hom.baseChange (f * g) L = Hom.baseChange f L * Hom.baseChange g L := by
  apply Hom.toOverFunctor.map_injective
  simp only [Hom.toOverHom_baseChange, Hom.toOverHom_mul, Functor.map_mul, MonObj.mul_comp,
    MonObj.comp_mul]
  rfl

/-- Base change along a field extension, as a homomorphism of the groups of homomorphisms of
abelian varieties. -/
def Hom.baseChangeMonoidHom (A B : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] :
    (A ⟶ B) →* (A.baseChange L ⟶ B.baseChange L) where
  toFun f := Hom.baseChange f L
  map_one' := Hom.baseChange_one A B L
  map_mul' f g := Hom.baseChange_mul f g L

@[simp]
lemma Hom.baseChangeMonoidHom_apply {A B : AbelianVariety K} (f : A ⟶ B)
    (L : Type u) [Field L] [Algebra K L] :
    Hom.baseChangeMonoidHom A B L f = Hom.baseChange f L :=
  (rfl)

/-- `AbelianVariety.Hom.baseChange_injective` for the bundled homomorphism
`AbelianVariety.Hom.baseChangeMonoidHom`. -/
lemma Hom.baseChangeMonoidHom_injective (A B : AbelianVariety K) (L : Type u) [Field L]
    [Algebra K L] : Function.Injective (Hom.baseChangeMonoidHom A B L) := by
  simpa only [Function.Injective, Hom.baseChangeMonoidHom_apply] using
    Hom.baseChange_injective A B L

/-- Base change preserves pointwise inverses of homomorphisms. -/
@[simp]
lemma Hom.baseChange_inv {A B : AbelianVariety K} (f : A ⟶ B) (L : Type u) [Field L] [Algebra K L] :
    Hom.baseChange f⁻¹ L = (Hom.baseChange f L)⁻¹ :=
  map_inv (Hom.baseChangeMonoidHom A B L) f

/-- Base change preserves pointwise quotients of homomorphisms. -/
@[simp]
lemma Hom.baseChange_div {A B : AbelianVariety K} (f g : A ⟶ B)
    (L : Type u) [Field L] [Algebra K L] :
    Hom.baseChange (f / g) L = Hom.baseChange f L / Hom.baseChange g L :=
  map_div (Hom.baseChangeMonoidHom A B L) f g

/-- Base change preserves pointwise integer powers of homomorphisms. -/
@[simp]
lemma Hom.baseChange_zpow {A B : AbelianVariety K} (f : A ⟶ B) (n : ℤ)
    (L : Type u) [Field L] [Algebra K L] :
    Hom.baseChange (f ^ n) L = Hom.baseChange f L ^ n :=
  map_zpow (Hom.baseChangeMonoidHom A B L) f n

/-! ### Points on the base change -/

/-- The projection of the base change of an abelian variety respects multiplication. -/
theorem mul_left_baseChangeπ (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] :
    μ[(A.baseChange L).toOver].left ≫ A.baseChangeπ L =
      pullback.map _ _ _ _ (A.baseChangeπ L) (A.baseChangeπ L) _
        (A.isPullback_baseChangeπ L).w.symm (A.isPullback_baseChangeπ L).w.symm ≫
        μ[A.toOver].left := by
  simp only [baseChangeπ_def, ← Over.eqToHom_left (baseChange_toOver A L)]
  simpa only [Category.id_comp] using
    Over.mul_left_comp_paste (G := A.toOver) (G' := (Over.pullback _).obj A.toOver)
      (G'' := (A.baseChange L).toOver) (g' := (eqToHom (baseChange_toOver A L)).left)
      (f' := 𝟙 _) pullback.condition
      (Over.mul_left_pullback_fst _ _) (by rw [Over.w, Category.comp_id])
      (Over.mul_hom_left (eqToHom (baseChange_toOver A L)))

/-- Points of a base-changed abelian variety are points of the original variety on the
restricted test scheme, with the same group law. -/
abbrev baseChangePointMulEquiv (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L]
    (T : Over (Spec (.of L))) :
    (T ⟶ (A.baseChange L).toOver) ≃*
      ((Over.map (Spec.map (CommRingCat.ofHom (algebraMap K L)))).obj T ⟶ A.toOver) :=
  Over.homMulEquivOfIsPullback (A.isPullback_baseChangeπ L) (A.mul_left_baseChangeπ L) T

/-- The point comparison commutes with homomorphisms of abelian varieties. -/
lemma baseChangePointMulEquiv_postcomp {A B : AbelianVariety K} (f : A ⟶ B)
    (L : Type u) [Field L] [Algebra K L] (T : Over (Spec (.of L)))
    (p : T ⟶ (A.baseChange L).toOver) :
    baseChangePointMulEquiv B L T (p ≫ Hom.toOverHom (Hom.baseChange f L)) =
      baseChangePointMulEquiv A L T p ≫ Hom.toOverHom f := by
  exact Over.homMulEquivOfIsPullback_comp_right (A.isPullback_baseChangeπ L)
    (A.mul_left_baseChangeπ L) (B.isPullback_baseChangeπ L) (B.mul_left_baseChangeπ L)
    (Hom.toOverHom (Hom.baseChange f L)) (Hom.toOverHom f)
    (isPullback_toSchemeHom_baseChange f L).w p

/-- Composition of a homomorphism `f : D ⟶ B_L` of abelian varieties over `L` with the projection
`B_L ⟶ B`, as a morphism of schemes over `K`. It identifies the group of homomorphisms `D ⟶ B_L`
with a subgroup of the group of `K`-morphisms `D ⟶ B`
(`AbelianVariety.compBaseChangeπMonoidHom_injective`). -/
def compBaseChangeπMonoidHom {L : Type u} [Field L] [Algebra K L] (D : AbelianVariety L)
    (B : AbelianVariety K) :
    (D ⟶ B.baseChange L) →* ((Over.map (Spec.algebraMap K L)).obj D.toOver ⟶ B.toOver) :=
  (baseChangePointMulEquiv B L D.toOver).toMonoidHom.comp
    { toFun := Hom.toOverHom, map_one' := Hom.toOverHom_one, map_mul' := Hom.toOverHom_mul }

/-- `compBaseChangeπMonoidHom` is the point comparison applied to the morphism over `Spec L`
underlying a homomorphism. -/
lemma compBaseChangeπMonoidHom_apply {L : Type u} [Field L] [Algebra K L]
    {D : AbelianVariety L} {B : AbelianVariety K} (f : D ⟶ B.baseChange L) :
    compBaseChangeπMonoidHom D B f =
      baseChangePointMulEquiv B L D.toOver (Hom.toOverHom f) := (rfl)

/-- The scheme morphism underlying `compBaseChangeπMonoidHom D B f` is `D ⟶ B_L ⟶ B`. -/
@[simp]
lemma compBaseChangeπMonoidHom_apply_left {L : Type u} [Field L] [Algebra K L]
    {D : AbelianVariety L} {B : AbelianVariety K} (f : D ⟶ B.baseChange L) :
    (compBaseChangeπMonoidHom D B f).left = Hom.toSchemeHom f ≫ B.baseChangeπ L := by
  rw [compBaseChangeπMonoidHom_apply, Over.homMulEquivOfIsPullback_apply_left]

/-- A homomorphism `D ⟶ B_L` is determined by the morphism `D ⟶ B_L ⟶ B` over `K`. -/
lemma compBaseChangeπMonoidHom_injective {L : Type u} [Field L] [Algebra K L]
    (D : AbelianVariety L) (B : AbelianVariety K) :
    Function.Injective (compBaseChangeπMonoidHom D B) :=
  (baseChangePointMulEquiv B L D.toOver).injective.comp fun _ _ h ↦ Hom.toOverHom_injective h

/-- The zero section of `A_L` lies over the zero section of `A`. -/
@[reassoc (attr := simp)]
lemma zeroSection_comp_baseChangeπ (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] :
    (A.baseChange L).zeroSection ≫ A.baseChangeπ L = Spec.algebraMap K L ≫ A.zeroSection := by
  exact Over.one_left_comp_of_isPullback (A.isPullback_baseChangeπ L) (A.mul_left_baseChangeπ L)

/-- Homomorphisms into `B_L` are equal if their composites with the projection `B_L ⟶ B` are. -/
lemma Hom.ext_of_comp_baseChangeπ {B : AbelianVariety K} {L : Type u} [Field L] [Algebra K L]
    {D : AbelianVariety L} {f g : D ⟶ B.baseChange L}
    (h : Hom.toSchemeHom f ≫ B.baseChangeπ L = Hom.toSchemeHom g ≫ B.baseChangeπ L) : f = g :=
  Hom.toOverHom_injective (Over.hom_ext_of_isPullback (B.isPullback_baseChangeπ L) h)

/-- Extension of scalars is faithful on abelian varieties. -/
instance faithful_baseChangeFunctor (L : Type u) [Field L] [Algebra K L] :
    (baseChangeFunctor (K := K) L).Faithful where
  map_injective h := by
    rwa [baseChangeFunctor_map, baseChangeFunctor_map, cancel_epi, cancel_mono,
      Hom.baseChange_inj] at h

end

end AbelianVariety

end AlgebraicGeometry

end TauCeti
