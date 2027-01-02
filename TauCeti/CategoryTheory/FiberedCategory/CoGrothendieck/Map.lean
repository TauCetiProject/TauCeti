/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Pseudofunctor

/-!
# The round trip from pseudofunctors through fibred categories

Let `F : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat` be a pseudofunctor and `L` a cleavage of the fibred projection
`CoGrothendieck.forget F : ∫ᶜ F ⥤ 𝒮`. By
`TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Pseudofunctor`, the strong transformation
`CoGrothendieck.toPseudofunctorStrongTrans L : F ⟶ L.pseudofunctor` is an equivalence
(`CoGrothendieck.toPseudofunctorEquivalence`).

This file shows that this round trip is compatible with strong transformations. A morphism of
`∫ᶜ F` is strongly cartesian iff its fibre component is an isomorphism
(`CoGrothendieck.isStronglyCartesian_iff_isIso_fiber`). Hence, for `α : F ⟶ G`, Mathlib's
functor `CoGrothendieck.map α` is a cartesian functor over `𝒮` (`CoGrothendieck.basedMap α`). On
fibres it is `α` itself (`CoGrothendieck.toFiberCompFiberFunctorIso`), and the strong
transformation it induces between the pseudofunctors of cleavages commutes with
`toPseudofunctorStrongTrans` up to an invertible modification with identity components
(`CoGrothendieck.toPseudofunctorStrongTransCompIso`).

The file also records basic facts about morphisms of `∫ᶜ F`. A morphism is an isomorphism iff its
base and fibre components are (`CoGrothendieck.isIso_fiber`,
`CoGrothendieck.isIso_of_isIso_base_of_isIso_fiber`). The morphisms whose fibre component is an
isomorphism are stable under composition (`CoGrothendieck.isIso_comp_fiber`) and satisfy a
cancellation property (`CoGrothendieck.isIso_fiber_of_isIso_comp_fiber`), and a morphism is
determined by its base and its composite with one of them (`CoGrothendieck.hom_ext_of_isIso_fiber`).
The fibre inclusion `CoGrothendieck.ι` is faithful (`CoGrothendieck.faithful_ι`). A morphism of
`∫ᶜ F` intertwines the images under `ι` of two fibre endomorphisms when its fibre component
intertwines them (`CoGrothendieck.ι_map_comp_eq_comp_ι_map`).

## References

* [Stacks Project, Section 02XJ](https://stacks.math.columbia.edu/tag/02XJ)
-/

public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Pseudofunctor.CoGrothendieck

open Opposite Bicategory CategoryTheory.Functor Fiber CategoryTheory.Pseudofunctor.StrongTrans

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {F : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat.{v₂, u₂}}

/-- A morphism of `∫ᶜ F` factors as `ι` of its fibre component followed by the canonical cartesian
lift of its base. -/
lemma eq_ι_map_comp_cartesianLift {a b : ∫ᶜ F} (φ : a ⟶ b) :
    φ = (ι F a.base).map φ.fiber ≫ cartesianLift b.fiber φ.base := by
  ext
  · exact (Category.id_comp _).symm
  · erw [categoryStruct_comp_fiber]
    -- Unfold the fibre components of `ι` and `cartesianLift`: `((ι F S).map g).fiber` is
    -- `g ≫ (F.mapId _).inv.app _` and `(cartesianLift x f).fiber` is `𝟙 _`.
    change φ.fiber = ((φ.fiber ≫ (F.mapId ⟨op a.base⟩).inv.toNatTrans.app _) ≫
      (F.map (𝟙 a.base).op.toLoc).toFunctor.map (𝟙 _) ≫
      (F.mapComp φ.base.op.toLoc (𝟙 a.base).op.toLoc).inv.toNatTrans.app _) ≫ eqToHom _
    simp only [op_id, Quiver.Hom.id_toLoc, Cat.Hom.id_toFunctor, map_id, Cat.Hom.comp_toFunctor,
      F.mapComp_id_right_inv_app, id_obj, Strict.rightUnitor_eqToIso, eqToIso.inv,
      PrelaxFunctor.map₂_eqToHom, Cat.Hom₂.eqToHom_toNatTrans, eqToHom_app, Category.comp_id,
      eqToHom_naturality, eqToHom_naturality_assoc, Category.id_comp, Category.assoc,
      Cat.Hom.inv_hom_id_toNatTrans_app]
    erw [eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- A morphism `φ` of `∫ᶜ F` is strongly cartesian over `φ.base` iff `ι` of its fibre component is
strongly cartesian over the identity, since `φ` is that morphism followed by the canonical
cartesian lift (`eq_ι_map_comp_cartesianLift`). -/
lemma isStronglyCartesian_iff_ι_map_fiber {a b : ∫ᶜ F} (φ : a ⟶ b) :
    IsStronglyCartesian (forget F) φ.base φ ↔
      IsStronglyCartesian (forget F) (𝟙 a.base) ((ι F a.base).map φ.fiber) := by
  have h₁ : IsStronglyCartesian (forget F) φ.base (cartesianLift b.fiber φ.base : _ ⟶ b) :=
    isStronglyCartesian_homCartesianLift b.fiber φ.base
  have h₂ : IsHomLift (forget F) (𝟙 a.base) ((ι F a.base).map φ.fiber) :=
    IsHomLift.map (forget F) ((ι F a.base).map φ.fiber)
  refine ⟨fun hφ ↦ ?_, fun h₃ ↦ ?_⟩
  · have h₃ : IsStronglyCartesian (forget F) (𝟙 a.base ≫ φ.base)
        ((ι F a.base).map φ.fiber ≫ cartesianLift b.fiber φ.base) := by
      rwa [Category.id_comp, ← eq_ι_map_comp_cartesianLift]
    -- Instances are passed explicitly: the codomain of `cartesianLift` is `b` only up to eta,
    -- which instance search does not see.
    exact @IsStronglyCartesian.of_comp _ _ _ _ (forget F) _ _ _ _ _ _ _ _ _ _ h₁ h₃ h₂
  · have h := @IsStronglyCartesian.comp _ _ _ _ (forget F) _ _ _ _ _ _ _ _ _ _ h₃ h₁
    rwa [Category.id_comp, ← eq_ι_map_comp_cartesianLift] at h

/-- A morphism of `∫ᶜ F` whose fibre component is an isomorphism is strongly cartesian. -/
lemma isStronglyCartesian_of_isIso_fiber {a b : ∫ᶜ F} (φ : a ⟶ b) [IsIso φ.fiber] :
    IsStronglyCartesian (forget F) φ.base φ :=
  have : IsHomLift (forget F) (𝟙 a.base) ((ι F a.base).map φ.fiber) :=
    IsHomLift.map (forget F) ((ι F a.base).map φ.fiber)
  (isStronglyCartesian_iff_ι_map_fiber φ).2 (IsStronglyCartesian.of_isIso (forget F) (𝟙 a.base) _)

/-- The fibre component of a strongly cartesian morphism of `∫ᶜ F` is an isomorphism. -/
lemma isIso_fiber_of_isStronglyCartesian {a b : ∫ᶜ F} (φ : a ⟶ b)
    [IsStronglyCartesian (forget F) φ.base φ] : IsIso φ.fiber := by
  have := (isStronglyCartesian_iff_ι_map_fiber φ).1 inferInstance
  have : IsIso ((ι F a.base).map φ.fiber) := IsStronglyCartesian.isIso_of_base_isIso (forget F)
    (𝟙 a.base) _
  -- `ι F S` is `Fiber.inducedFunctor (comp_const F S) ⋙ fiberInclusion` by definition
  -- (Mathlib's `Fiber.inducedFunctor_comp`).
  have : IsIso (fiberInclusion.map
      ((Fiber.inducedFunctor (comp_const F a.base)).map φ.fiber)) := this
  have : IsIso ((Fiber.inducedFunctor (comp_const F a.base)).map φ.fiber) :=
    isIso_of_reflects_iso _ fiberInclusion
  exact isIso_of_reflects_iso _ (Fiber.inducedFunctor (comp_const F a.base))

/-- A morphism `φ` of `∫ᶜ F` is strongly cartesian over `φ.base` iff its fibre component is an
isomorphism. -/
lemma isStronglyCartesian_iff_isIso_fiber {a b : ∫ᶜ F} (φ : a ⟶ b) :
    IsStronglyCartesian (forget F) φ.base φ ↔ IsIso φ.fiber :=
  ⟨fun _ ↦ isIso_fiber_of_isStronglyCartesian φ, fun _ ↦ isStronglyCartesian_of_isIso_fiber φ⟩

/-- The fibre component of an isomorphism of `∫ᶜ F` is an isomorphism. -/
instance isIso_fiber {a b : ∫ᶜ F} (φ : a ⟶ b) [IsIso φ] : IsIso φ.fiber :=
  have : IsStronglyCartesian (forget F) φ.base φ :=
    IsStronglyCartesian.of_isIso (forget F) ((forget F).map φ) φ
  isIso_fiber_of_isStronglyCartesian φ

/-- A morphism of `∫ᶜ F` whose base and fibre components are isomorphisms is an isomorphism. -/
lemma isIso_of_isIso_base_of_isIso_fiber {a b : ∫ᶜ F} (φ : a ⟶ b) [IsIso φ.base]
    [IsIso φ.fiber] : IsIso φ :=
  have := isStronglyCartesian_of_isIso_fiber φ
  IsStronglyCartesian.isIso_of_base_isIso (forget F) φ.base φ

/-- Two morphisms with the same base are equal if their composites with a morphism `q` agree, when
the fibre component of `q` is an isomorphism. -/
theorem hom_ext_of_isIso_fiber {x y z : ∫ᶜ F} (q : x ⟶ y) [IsIso q.fiber] {φ ψ : z ⟶ x}
    (hb : φ.base = ψ.base) (h : φ ≫ q = ψ ≫ q) : φ = ψ := by
  have := isStronglyCartesian_of_isIso_fiber q
  have h₁ : IsHomLift (forget F) φ.base φ := IsHomLift.map (forget F) φ
  have h₂ : IsHomLift (forget F) φ.base ψ := hb ▸ IsHomLift.map (forget F) ψ
  exact IsStronglyCartesian.ext (forget F) q.base q φ.base h

/-- If the fibre components of `φ` and `ψ` are isomorphisms, so is that of `φ ≫ ψ`. -/
instance isIso_comp_fiber {x y z : ∫ᶜ F} (φ : x ⟶ y) (ψ : y ⟶ z) [IsIso φ.fiber] [IsIso ψ.fiber] :
    IsIso (φ ≫ ψ).fiber := by
  have h₁ := isStronglyCartesian_of_isIso_fiber φ
  have h₂ := isStronglyCartesian_of_isIso_fiber ψ
  have : IsStronglyCartesian (forget F) (φ ≫ ψ).base (φ ≫ ψ) := .comp (p := forget F)
  exact isIso_fiber_of_isStronglyCartesian (φ ≫ ψ)

/-- If the fibre components of `q` and of `φ ≫ q` are isomorphisms, so is that of `φ`. -/
theorem isIso_fiber_of_isIso_comp_fiber {x y z : ∫ᶜ F} (φ : z ⟶ x) (q : x ⟶ y) [IsIso q.fiber]
    [IsIso (φ ≫ q).fiber] : IsIso φ.fiber := by
  have h₁ := isStronglyCartesian_of_isIso_fiber q
  have h₂ : IsStronglyCartesian (forget F) (φ.base ≫ q.base) (φ ≫ q) :=
    isStronglyCartesian_of_isIso_fiber (φ ≫ q)
  have h₃ : IsHomLift (forget F) φ.base φ := IsHomLift.map (forget F) φ
  have : IsStronglyCartesian (forget F) φ.base φ := .of_comp (p := forget F) (g := q.base) (ψ := q)
  exact isIso_fiber_of_isStronglyCartesian φ

/-- The fibre inclusion `ι F S` is faithful: its fibre component is the morphism itself followed by
an isomorphism. -/
instance faithful_ι (S : 𝒮) : (ι F S).Faithful :=
  -- `ι F S` is `Fiber.inducedFunctor (comp_const F S) ⋙ fiberInclusion` by definition
  -- (Mathlib's `Fiber.inducedFunctor_comp`).
  inferInstanceAs (Fiber.inducedFunctor (comp_const F S) ⋙ Fiber.fiberInclusion).Faithful

/-- A morphism `φ : a ⟶ b` of `∫ᶜ F` intertwines `ι h` and `ι h'`, for endomorphisms `h` of the
fibre of `a` and `h'` of the fibre of `b`, as soon as the fibre component of `φ` intertwines `h`
and `φ.base^* h'`. -/
lemma ι_map_comp_eq_comp_ι_map {a b : ∫ᶜ F} (φ : a ⟶ b) {h : a.fiber ⟶ a.fiber}
    {h' : b.fiber ⟶ b.fiber}
    (w : h ≫ φ.fiber = φ.fiber ≫ (F.map φ.base.op.toLoc).toFunctor.map h') :
    (ι F a.base).map h ≫ φ = φ ≫ (ι F b.base).map h' := by
  ext
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  -- The composites go between `(ι F _).obj _` and `a`, `b`, which agree only up to unfolding `ι`,
  -- so `categoryStruct_comp_fiber` only matches with its arguments given.
  · rw [categoryStruct_comp_fiber ((ι F a.base).map h) φ,
      categoryStruct_comp_fiber φ ((ι F b.base).map h')]
    simp only [ι_map_fiber]
    -- Mathlib's `ι_map_base` says `((ι F S).map g).base = 𝟙 S`, but it cannot be used here: this
    -- base occurs in the types of the composites, so `rw [ι_map_base]` fails with a motive error
    -- and `simp` and `dsimp` make no progress. `change` substitutes `𝟙` by definition instead.
    change ((h ≫ (F.mapId ⟨op a.base⟩).inv.toNatTrans.app a.fiber) ≫
        (F.map (𝟙 a.base).op.toLoc).toFunctor.map φ.fiber ≫
        (F.mapComp φ.base.op.toLoc (𝟙 a.base).op.toLoc).inv.toNatTrans.app b.fiber) =
      (φ.fiber ≫ (F.map φ.base.op.toLoc).toFunctor.map
        (h' ≫ (F.mapId ⟨op b.base⟩).inv.toNatTrans.app b.fiber) ≫
        (F.mapComp (𝟙 b.base).op.toLoc φ.base.op.toLoc).inv.toNatTrans.app b.fiber) ≫ eqToHom _
    simp only [op_id, Quiver.Hom.id_toLoc, F.mapComp_id_right_inv_app, F.mapComp_id_left_inv_app,
      Strict.rightUnitor_eqToIso, Strict.leftUnitor_eqToIso]
    -- Move `h` past the unit comparison of `F` by naturality, then apply `w`; what remains are
    -- unit comparisons cancelling each other and transports along equalities of 1-morphisms.
    have n := (F.mapId ⟨op a.base⟩).inv.toNatTrans.naturality φ.fiber
    simp only [Category.assoc, ← reassoc_of% n, Cat.Hom.inv_hom_id_toNatTrans_app_assoc]
    -- The functor applied to `φ.fiber` is the identity functor only up to unfolding `Cat.Hom.id`.
    erw [Functor.id_map, reassoc_of% w]
    simp only [Functor.map_comp, Category.assoc]
    simp only [← Functor.map_comp_assoc _ ((F.mapId ⟨op b.base⟩).inv.toNatTrans.app b.fiber),
      Cat.Hom.inv_hom_id_toNatTrans_app, Functor.map_id, Category.id_comp, eqToIso.inv,
      PrelaxFunctor.map₂_eqToHom, Cat.Hom₂.eqToHom_toNatTrans, eqToHom_app]
    -- The two transports are between objects that agree only up to unfolding `Cat.Hom.comp`.
    erw [eqToHom_trans]

variable (F) in
/-- `∫ᶜ F` as a category over `𝒮`. -/
noncomputable abbrev basedCategory : BasedCategory.{max v₁ v₂, max u₁ u₂} 𝒮 :=
  ⟨∫ᶜ F, inferInstance, forget F⟩

variable {G : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat.{v₂, u₂}}

/-- The functor `CoGrothendieck.map α` as a functor over `𝒮`. -/
-- The body is exposed: the components of `toFiberCompFiberFunctorIso` are stated with the
-- identity between objects of `(basedMap α).fiberFunctor S`, which holds only by unfolding.
@[expose]
noncomputable def basedMap (α : F ⟶ G) : basedCategory F ⥤ᵇ basedCategory G where
  toFunctor := map α
  w := map_comp_forget α

/-- The underlying functor of `basedMap α`. -/
@[simp]
lemma basedMap_toFunctor (α : F ⟶ G) : (basedMap α).toFunctor = map α := (rfl)

/-- `CoGrothendieck.map α` sends the canonical cartesian lift of `f` at `x` to a morphism whose
fibre component is the naturality isomorphism of `α` at `f`. Not `@[simp]`: `simp` proves it from
Mathlib's `map_map_fiber`. -/
lemma map_map_cartesianLift_fiber (α : F ⟶ G) {R S : 𝒮} (x : F.obj ⟨op S⟩) (f : R ⟶ S) :
    ((map α).map (cartesianLift x f)).fiber = (α.naturality f.op.toLoc).hom.toNatTrans.app x := by
  rw [map_map_fiber]
  -- The fibre component of `cartesianLift` is `𝟙 _`, and `(α.app _).toFunctor` preserves it.
  erw [Functor.map_id, Category.id_comp]

/-- `CoGrothendieck.map α` sends strongly cartesian morphisms to strongly cartesian morphisms. -/
lemma isStronglyCartesian_map_map (α : F ⟶ G) {a b : ∫ᶜ F} (φ : a ⟶ b)
    [IsStronglyCartesian (forget F) φ.base φ] :
    IsStronglyCartesian (forget G) φ.base ((map α).map φ) := by
  have := isIso_fiber_of_isStronglyCartesian φ
  have : IsIso ((α.naturality φ.base.op.toLoc).hom.toNatTrans.app b.fiber) :=
    ((Cat.Hom.toNatIso (α.naturality φ.base.op.toLoc)).app b.fiber).isIso_hom
  have : IsIso ((map α).map φ).fiber := by
    rw [map_map_fiber]
    -- Instance arguments are passed explicitly: instance search does not identify the fibre
    -- categories of `∫ᶜ G` with the values of `G` here.
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Functor.map_isIso _ _) this
  exact isStronglyCartesian_of_isIso_fiber ((map α).map φ)

/-- `CoGrothendieck.map α` is a cartesian functor. -/
instance (α : F ⟶ G) : (basedMap α).IsCartesian where
  isCartesian_map {R S a b} f φ hφc := by
    obtain rfl := IsHomLift.domain_eq (forget F) f φ
    obtain rfl := IsHomLift.codomain_eq (forget F) f φ
    have hφ : f = φ.base := by
      have h := IsHomLift.fac (forget F) f φ
      simp only [eqToHom_refl, Category.id_comp, forget_map] at h
      exact h.trans (Category.comp_id _)
    subst hφ
    -- `forget F` is fibred, so the cartesian morphism `φ` is strongly cartesian (Mathlib's
    -- `isStronglyCartesian_of_isCartesian`); the binder is stated for `(basedCategory F).p`, which
    -- is `forget F` by definition, so it is first restated for `forget F`.
    have : (forget F).IsCartesian φ.base φ := hφc
    have := isStronglyCartesian_map_map α φ
    exact inferInstanceAs ((forget G).IsCartesian φ.base ((map α).map φ))

section

variable {F G : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat.{max v₁ v₂, max u₁ u₂}} (α : F ⟶ G)

/-- On fibres, `CoGrothendieck.map α` is `α` itself: the fibre functor of `basedMap α` composed with
`toFiber F S` is `toFiber G S` composed with the component of `α`. -/
noncomputable def toFiberCompFiberFunctorIso (S : 𝒮) :
    toFiber F S ⋙ (basedMap α).fiberFunctor S ≅ (α.app ⟨op S⟩).toFunctor ⋙ toFiber G S :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {b b'} ψ ↦ by
    apply Fiber.hom_ext
    erw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    -- `fiberInclusion` of `(basedMap α).fiberFunctor S` and of `toFiber` are `map α` and `ι`.
    change (map α).map ((ι F S).map ψ) = (ι G S).map ((α.app ⟨op S⟩).toFunctor.map ψ)
    ext
    · rfl
    · -- Unfold the fibre components of `map α` and `ι`.
      change ((α.app ⟨op S⟩).toFunctor.map (ψ ≫ (F.mapId ⟨op S⟩).inv.toNatTrans.app b') ≫
          (α.naturality (𝟙 S).op.toLoc).hom.toNatTrans.app b') =
        ((α.app ⟨op S⟩).toFunctor.map ψ ≫ (G.mapId ⟨op S⟩).inv.toNatTrans.app _) ≫ eqToHom _
      simp [naturality_id_hom_app, Cat.Hom.comp_toFunctor, ← Functor.map_comp_assoc])

/-- The components of `toFiberCompFiberFunctorIso` are identities. -/
@[simp]
lemma toFiberCompFiberFunctorIso_hom_app (S : 𝒮) (b : F.obj ⟨op S⟩) :
    (toFiberCompFiberFunctorIso α S).hom.app b = 𝟙 _ := (rfl)

/-- The components of the inverse of `toFiberCompFiberFunctorIso` are identities. -/
@[simp]
lemma toFiberCompFiberFunctorIso_inv_app (S : 𝒮) (b : F.obj ⟨op S⟩) :
    (toFiberCompFiberFunctorIso α S).inv.app b = 𝟙 _ := (rfl)

variable (L : (forget F).Cleavage) (L' : (forget G).Cleavage)

/-- `toPseudofunctorStrongTrans` is compatible with transformations: followed by the strong
transformation of the cartesian functor `basedMap α`, it is isomorphic to `α` followed by
`toPseudofunctorStrongTrans` for `G`. -/
noncomputable def toPseudofunctorStrongTransCompIso :
    toPseudofunctorStrongTrans L ≫ (basedMap α).pseudofunctorStrongTrans L L' ≅
      α ≫ toPseudofunctorStrongTrans L' :=
  isoMk (fun S ↦ Cat.Hom.isoMk (toFiberCompFiberFunctorIso α S.as.unop)) fun f ↦ by
    refine Cat.Hom₂.ext (NatTrans.ext (funext fun b ↦ ?_))
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      comp_naturality_hom_app, toPseudofunctorStrongTrans_naturality,
      BasedFunctor.pseudofunctorStrongTrans_naturality, Cat.Hom.isoMk_hom, Iso.symm_hom,
      NatTrans.toCatHom₂_toNatTrans]
    -- Componentwise: the `Cat` whiskerings and unitors are images, components and identities,
    -- and the values of the cleavage pseudofunctors are fibres only after unfolding.
    change 𝟙 _ ≫ (toFiber G _).map ((α.naturality f).hom.toNatTrans.app b) ≫
        (toFiberPullbackIso L' f.as.unop).hom.app ((α.app _).toFunctor.obj b) =
      (((basedMap α).fiberFunctor _).map ((toFiberPullbackIso L f.as.unop).hom.app b) ≫
        ((basedMap α).fiberFunctorPullbackIso L L' f.as.unop).inv.app ((toFiber F _).obj b)) ≫
        (L'.pullback f.as.unop).map (𝟙 _)
    rw [Category.id_comp, Functor.map_id]
    apply L'.hom_ext
    erw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_id, Category.comp_id,
      Category.assoc, Category.assoc, toFiberPullbackIso_hom_app_fac,
      BasedFunctor.fiberFunctorPullbackIso_inv_app_fac, BasedFunctor.mapCleavageHom_eq,
      Functor.Fiber.fiberInclusion_map_mapSquare_map, ← Functor.map_comp,
      toFiberPullbackIso_hom_app_fac]
    erw [eq_ι_map_comp_cartesianLift ((map α).map (toFiberLift F f.as.unop b)),
      map_map_cartesianLift_fiber]
    -- Both sides are now `ι` of the naturality component followed by the canonical cartesian
    -- lift; they differ only in writing `toFiber G _` for `ι G _` and `toFiberLift` for
    -- `cartesianLift`.
    rfl

/-- The components of `toPseudofunctorStrongTransCompIso` are `toFiberCompFiberFunctorIso`. -/
@[simp]
lemma toPseudofunctorStrongTransCompIso_hom_as_app (S : LocallyDiscrete 𝒮ᵒᵖ) :
    (toPseudofunctorStrongTransCompIso α L L').hom.as.app S =
      (Cat.Hom.isoMk (toFiberCompFiberFunctorIso α S.as.unop)).hom := (rfl)

/-- The components of the inverse of `toPseudofunctorStrongTransCompIso`. -/
@[simp]
lemma toPseudofunctorStrongTransCompIso_inv_as_app (S : LocallyDiscrete 𝒮ᵒᵖ) :
    (toPseudofunctorStrongTransCompIso α L L').inv.as.app S =
      (Cat.Hom.isoMk (toFiberCompFiberFunctorIso α S.as.unop)).inv := (rfl)

end

end CategoryTheory.Pseudofunctor.CoGrothendieck
