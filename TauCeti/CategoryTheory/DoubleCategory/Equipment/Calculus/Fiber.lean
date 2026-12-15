/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Equivalence
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Comp
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Pseudofunctor
public import TauCeti.CategoryTheory.FiberedCategory.Cocleavage
public import TauCeti.CategoryTheory.FiberedCategory.Pseudofunctor
public import TauCeti.CategoryTheory.Sites.Descent.ULift

/-!
# Restriction and extension as transport in the fibers

The chosen restriction and extension cells of an equipment determine a cleavage and a
cocleavage of its source–target functor. Under the equivalence between its fibers and the
globular hom-categories, their pullback and pushforward actions are the usual restriction
and extension of loose arrows and globular cells. The composition comparisons are identified
with `restrictCompIso` and `extendCompIso` on these canonical fiber objects, yielding strict
functorial comparisons with `restrictFunctor` / `extendFunctor` and adjoint equivalences
identifying `IsEquipment.restrictPseudofunctor` and `IsEquipment.extendPseudofunctor` with
`srcTgtCleavage.pseudofunctor` and `srcTgtCocleavage.pseudofunctor` after lifting the
loose-hom universes to those of the fibers.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738, Theorem 4.1 and §5.
-/

public section

universe u v w x

namespace TauCeti.IsEquipment

open CategoryTheory CategoryTheory.Bicategory Opposite PseudoDoubleCategoryStruct LooseArrow
open scoped Pseudofunctor.StrongTrans

section General

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]
  [IsEquipment D]

/-- The cleavage of the source–target functor whose chosen cartesian lifts are the
restriction cells. -/
-- The object and morphism data are exposed because the component formulas below depend
-- on the chosen restricted loose arrow, rather than merely on its isomorphism class.
@[expose]
noncomputable def srcTgtCleavage : (PseudoDoubleCategory.srcTgt D).Cleavage where
  obj {R S} f X := by
    rcases R with ⟨a, b⟩
    rcases S with ⟨c, d⟩
    rcases X with ⟨⟨c', d', n⟩, hX⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hX
    exact ⟨⟨a, b, restrict f.1 n f.2⟩, rfl⟩
  hom {R S} f X := by
    rcases R with ⟨a, b⟩
    rcases S with ⟨c, d⟩
    rcases X with ⟨⟨c', d', n⟩, hX⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hX
    exact ⟨f.1, f.2, restrictCell f.1 n f.2⟩
  isCartesian {R S} f X := by
    rcases R with ⟨a, b⟩
    rcases S with ⟨c, d⟩
    rcases X with ⟨⟨c', d', n⟩, hX⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hX
    rcases f with ⟨f, g⟩
    -- After eliminating the endpoint equalities and splitting the product morphism,
    -- obj and hom reduce to the restriction triple. Supply that triple to instance search.
    exact inferInstanceAs ((PseudoDoubleCategory.srcTgt D).IsCartesian (f, g)
      (⟨f, g, restrictCell f n g⟩ : (⟨a, b, restrict f n g⟩ : LooseArrow D) ⟶
        ⟨c', d', n⟩))

@[simp]
theorem srcTgtCleavage_obj {a b c d : D} (f : a ⟶ c) (g : b ⟶ d) (n : Loose c d) :
    srcTgtCleavage.obj (CategoryTheory.Prod.mkHom f g) ⟨⟨c, d, n⟩, rfl⟩ =
      (looseHomToFiber a b).obj (restrict f n g) := (rfl)

@[simp]
theorem srcTgtCleavage_hom {a b c d : D} (f : a ⟶ c) (g : b ⟶ d) (n : Loose c d) :
    srcTgtCleavage.hom (CategoryTheory.Prod.mkHom f g) ((looseHomToFiber c d).obj n) =
      (⟨f, g, restrictCell f n g⟩ : (⟨a, b, restrict f n g⟩ : LooseArrow D) ⟶ ⟨c, d, n⟩) :=
  (rfl)

/-- The cocleavage of the source–target functor whose chosen cocartesian lifts are the
extension cells. -/
-- As for the cleavage, expose the data needed to state the dependent component formulas.
@[expose]
noncomputable def srcTgtCocleavage : (PseudoDoubleCategory.srcTgt D).Cocleavage where
  obj {R S} f X := by
    rcases R with ⟨a, b⟩
    rcases S with ⟨c, d⟩
    rcases X with ⟨⟨a', b', m⟩, hX⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hX
    exact ⟨⟨c, d, extend f.1 m f.2⟩, rfl⟩
  hom {R S} f X := by
    rcases R with ⟨a, b⟩
    rcases S with ⟨c, d⟩
    rcases X with ⟨⟨a', b', m⟩, hX⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hX
    exact ⟨f.1, f.2, extendCell f.1 m f.2⟩
  isCocartesian {R S} f X := by
    rcases R with ⟨a, b⟩
    rcases S with ⟨c, d⟩
    rcases X with ⟨⟨a', b', m⟩, hX⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hX
    rcases f with ⟨f, g⟩
    -- After eliminating the endpoint equalities and splitting the product morphism,
    -- obj and hom reduce to the extension triple. Supply that triple to instance search.
    exact inferInstanceAs ((PseudoDoubleCategory.srcTgt D).IsCocartesian (f, g)
      (⟨f, g, extendCell f m g⟩ : (⟨a', b', m⟩ : LooseArrow D) ⟶
        ⟨c, d, extend f m g⟩))

@[simp]
theorem srcTgtCocleavage_obj {a b c d : D} (f : a ⟶ c) (g : b ⟶ d) (m : Loose a b) :
    srcTgtCocleavage.obj (CategoryTheory.Prod.mkHom f g) ⟨⟨a, b, m⟩, rfl⟩ =
      (looseHomToFiber c d).obj (extend f m g) := (rfl)

@[simp]
theorem srcTgtCocleavage_hom {a b c d : D} (f : a ⟶ c) (g : b ⟶ d) (m : Loose a b) :
    srcTgtCocleavage.hom (CategoryTheory.Prod.mkHom f g) ((looseHomToFiber a b).obj m) =
      (⟨f, g, extendCell f m g⟩ : (⟨a, b, m⟩ : LooseArrow D) ⟶ ⟨c, d, extend f m g⟩) :=
  (rfl)

/-- Pullback in the restriction cleavage acts on globular cells by `restrictMap`. -/
@[simp]
theorem srcTgtCleavage_pullback_map {a b c d : D} (f : a ⟶ c) (g : b ⟶ d)
    {n n' : LooseHom c d} (α : n ⟶ n') :
    (srcTgtCleavage.pullback (CategoryTheory.Prod.mkHom f g)).map
        (⟨⟨𝟙 c, 𝟙 d, α⟩, Functor.isHomLift_iff_map_eq.mpr rfl⟩ :
          (looseHomToFiber c d).obj n ⟶ (looseHomToFiber c d).obj n') =
      (looseHomToFiber a b).map (restrictMap f g α) := by
  apply srcTgtCleavage.hom_ext
  rw [Functor.Cleavage.lift_fac]
  -- Fiber inclusions on canonical objects are triples; normalize both composites to frames f, g.
  exact ((mk_comp_mk_eq_mk_iff (Category.comp_id f) (Category.comp_id g)).mpr rfl).trans
    ((mk_comp_mk_eq_mk_iff (Category.id_comp f) (Category.id_comp g)).mpr
      (restrictMap_vcomp_restrictCell f g α)).symm

/-- Pushforward in the extension cocleavage acts on globular cells by `extendMap`. -/
@[simp]
theorem srcTgtCocleavage_pushforward_map {a b c d : D} (f : a ⟶ c) (g : b ⟶ d)
    {m m' : LooseHom a b} (α : m ⟶ m') :
    (srcTgtCocleavage.pushforward (CategoryTheory.Prod.mkHom f g)).map
        (⟨⟨𝟙 a, 𝟙 b, α⟩, Functor.isHomLift_iff_map_eq.mpr rfl⟩ :
          (looseHomToFiber a b).obj m ⟶ (looseHomToFiber a b).obj m') =
      (looseHomToFiber c d).map (extendMap f g α) := by
  apply srcTgtCocleavage.hom_ext
  rw [Functor.Cocleavage.desc_fac]
  -- The same triple description applies to pushforward, with the extension cell first.
  exact ((mk_comp_mk_eq_mk_iff (Category.id_comp f) (Category.id_comp g)).mpr rfl).trans
    ((mk_comp_mk_eq_mk_iff (Category.comp_id f) (Category.comp_id g)).mpr
      (extendCell_vcomp_extendMap f g α)).symm

/-- The composition comparison of the restriction cleavage is the canonical comparison
between composite and iterated restriction. -/
@[simp]
theorem srcTgtCleavage_pullbackComp_app {a' a c b' b d : D}
    (h : a' ⟶ a) (f : a ⟶ c) (n : Loose c d) (k : b' ⟶ b) (g : b ⟶ d) :
    (srcTgtCleavage.pullbackComp (CategoryTheory.Prod.mkHom h k)
        (CategoryTheory.Prod.mkHom f g)).app ((looseHomToFiber c d).obj n) =
      (looseHomToFiber a' b').mapIso (restrictCompIso h f n k g).toIso := by
  apply Iso.ext
  have hc := srcTgtCleavage.isCartesian_hom_comp_hom (CategoryTheory.Prod.mkHom h k)
    (CategoryTheory.Prod.mkHom f g) (CategoryTheory.Prod.mkHom (h ≫ f) (k ≫ g)) rfl
    ((looseHomToFiber c d).obj n)
  apply Functor.Fiber.hom_ext_of_isCartesian (CategoryTheory.Prod.mkHom (h ≫ f) (k ≫ g))
    (srcTgtCleavage.hom (CategoryTheory.Prod.mkHom h k)
        (srcTgtCleavage.obj (CategoryTheory.Prod.mkHom f g) ((looseHomToFiber c d).obj n)) ≫
      srcTgtCleavage.hom (CategoryTheory.Prod.mkHom f g) ((looseHomToFiber c d).obj n))
  rw [Iso.app_hom, Functor.Cleavage.pullbackComp'_hom_app_fac]
  simp only [Functor.mapIso_hom, GlobularIso.toIso_hom, looseHomToFiber_map]
  -- The canonical fiber inclusions and the two chosen lifts reduce to triples. Their
  -- composite has precisely the supplied composite frames in the cell comparison law.
  exact ((mk_comp_mk_eq_mk_iff
    (X := ⟨a', b', restrict (h ≫ f) n (k ≫ g)⟩)
    (Y := ⟨a', b', restrict h (restrict f n g) k⟩) (Z := ⟨c, d, n⟩)
    (α := (restrictCompIso h f n k g).hom)
    (β := vcomp (restrictCell h (restrict f n g) k) (restrictCell f n g) rfl rfl)
    (θ := restrictCell (h ≫ f) n (k ≫ g))
    (Category.id_comp _) (Category.id_comp _)).mpr
      (restrictCompIso_hom_vcomp h f n k g)).symm

/-- The composition comparison of the extension cocleavage is the canonical comparison
between composite and iterated extension. -/
@[simp]
theorem srcTgtCocleavage_pushforwardComp_app {a c e b d e' : D}
    (f : a ⟶ c) (h : c ⟶ e) (m : Loose a b) (g : b ⟶ d) (k : d ⟶ e') :
    (srcTgtCocleavage.pushforwardComp (CategoryTheory.Prod.mkHom f g)
        (CategoryTheory.Prod.mkHom h k)).app ((looseHomToFiber a b).obj m) =
      (looseHomToFiber e e').mapIso (extendCompIso f h m g k).toIso := by
  apply Iso.ext
  apply Functor.Fiber.hom_ext_of_isCocartesian
    (CategoryTheory.Prod.mkHom (f ≫ h) (g ≫ k))
    (srcTgtCocleavage.hom (CategoryTheory.Prod.mkHom (f ≫ h) (g ≫ k))
      ((looseHomToFiber a b).obj m))
  rw [Iso.app_hom]
  -- The right-hand isomorphism has endpoints given by looseHomToFiber.obj on extensions,
  -- while the left uses pushforward.obj. These agree after unfolding pushforward and
  -- srcTgtCocleavage; erw permits this reduction when matching the dependent hom types.
  erw [Functor.Cocleavage.pushforwardComp'_hom_app_fac]
  simp only [Functor.mapIso_hom, GlobularIso.toIso_hom, looseHomToFiber_map]
  -- On canonical fiber objects, the chosen cocartesian lifts and inclusion maps
  -- are the triples used in the extension comparison's pasting equation.
  exact ((mk_comp_mk_eq_mk_iff
    (X := ⟨a, b, m⟩) (Y := ⟨e, e', extend (f ≫ h) m (g ≫ k)⟩)
    (Z := ⟨e, e', extend h (extend f m g) k⟩)
    (α := extendCell (f ≫ h) m (g ≫ k))
    (β := (extendCompIso f h m g k).hom)
    (θ := vcomp (extendCell f m g) (extendCell h (extend f m g) k) rfl rfl)
    (Category.comp_id _) (Category.comp_id _)).mpr
      (extendCell_vcomp_extendCompIso_hom f h m g k)).symm

section SrcTgtComparison

/-- Pulling back along `(f, g)` in `srcTgtCleavage` agrees strictly with `restrictFunctor f g`
under `looseHomToFiber`. -/
theorem looseHomToFiber_comp_pullback {a b c d : D} (f : a ⟶ c) (g : b ⟶ d) :
    LooseArrow.looseHomToFiber.{u, v, w, x} c d ⋙
        (srcTgtCleavage (D := D)).pullback (CategoryTheory.Prod.mkHom f g) =
      restrictFunctor f g ⋙ LooseArrow.looseHomToFiber.{u, v, w, x} a b := by
  refine Functor.hext (fun n ↦ rfl) fun {m n} α ↦ heq_of_eq ?_
  dsimp only [Functor.comp_map, restrictFunctor_map]
  rw [LooseArrow.looseHomToFiber_map]
  exact srcTgtCleavage_pullback_map (D := D) f g α

/-- Pulling back along `(f, g)` in `srcTgtCleavage` agrees strictly with `restrictFunctor f g`
under `fiberToLooseHom`. -/
theorem pullback_comp_fiberToLooseHom {a b c d : D} (f : a ⟶ c) (g : b ⟶ d) :
    (srcTgtCleavage (D := D)).pullback (CategoryTheory.Prod.mkHom f g) ⋙
        LooseArrow.fiberToLooseHom.{u, v, w, x} a b =
      LooseArrow.fiberToLooseHom.{u, v, w, x} c d ⋙ restrictFunctor f g := by
  rw [← Functor.id_comp ((srcTgtCleavage (D := D)).pullback _ ⋙ _),
    ← LooseArrow.fiberToLooseHom_comp_looseHomToFiber c d, Functor.assoc,
    ← Functor.assoc (LooseArrow.looseHomToFiber c d), looseHomToFiber_comp_pullback,
    Functor.assoc, LooseArrow.looseHomToFiber_comp_fiberToLooseHom, Functor.comp_id]

/-- Pushing forward along `(f, g)` in `srcTgtCocleavage` agrees strictly with `extendFunctor f g`
under `looseHomToFiber`. -/
theorem looseHomToFiber_comp_pushforward {a b c d : D} (f : a ⟶ c) (g : b ⟶ d) :
    LooseArrow.looseHomToFiber.{u, v, w, x} a b ⋙
        (srcTgtCocleavage (D := D)).pushforward (CategoryTheory.Prod.mkHom f g) =
      extendFunctor f g ⋙ LooseArrow.looseHomToFiber.{u, v, w, x} c d := by
  refine Functor.hext (fun m ↦ rfl) fun {m n} α ↦ heq_of_eq ?_
  dsimp only [Functor.comp_map, extendFunctor_map]
  rw [LooseArrow.looseHomToFiber_map]
  exact srcTgtCocleavage_pushforward_map (D := D) f g α

/-- Pushing forward along `(f, g)` in `srcTgtCocleavage` agrees strictly with `extendFunctor f g`
under `fiberToLooseHom`. -/
theorem pushforward_comp_fiberToLooseHom {a b c d : D} (f : a ⟶ c) (g : b ⟶ d) :
    (srcTgtCocleavage (D := D)).pushforward (CategoryTheory.Prod.mkHom f g) ⋙
        LooseArrow.fiberToLooseHom.{u, v, w, x} c d =
      LooseArrow.fiberToLooseHom.{u, v, w, x} a b ⋙ extendFunctor f g := by
  rw [← Functor.id_comp ((srcTgtCocleavage (D := D)).pushforward _ ⋙ _),
    ← LooseArrow.fiberToLooseHom_comp_looseHomToFiber a b, Functor.assoc,
    ← Functor.assoc (LooseArrow.looseHomToFiber a b), looseHomToFiber_comp_pushforward,
    Functor.assoc, LooseArrow.looseHomToFiber_comp_fiberToLooseHom, Functor.comp_id]

/-- Comparing `srcTgtCleavage.pullbackId` with `restrictFunctorIdIso`. -/
theorem srcTgtCleavage_pullbackId_app {a b : D} (n : LooseHom a b) :
    ((srcTgtCleavage (D := D)).pullbackId (a, b)).hom.app ((LooseArrow.looseHomToFiber a b).obj n) =
      (LooseArrow.looseHomToFiber a b).map ((restrictFunctorIdIso a b).hom.app n) := by
  apply Functor.Fiber.hom_ext
  rw [Functor.Cleavage.fiberInclusion_map_pullbackId_hom_app, restrictFunctorIdIso_hom_app]
  rfl

/-- Comparing `srcTgtCocleavage.pushforwardId` with `extendFunctorIdIso`. -/
theorem srcTgtCocleavage_pushforwardId_app {a b : D} (m : LooseHom a b) :
    ((srcTgtCocleavage (D := D)).pushforwardId (a, b)).hom.app
        ((LooseArrow.looseHomToFiber a b).obj m) =
      (LooseArrow.looseHomToFiber a b).map ((extendFunctorIdIso a b).inv.app m) := by
  have hinv : ((srcTgtCocleavage (D := D)).pushforwardId (a, b)).inv.app
      ((LooseArrow.looseHomToFiber a b).obj m) =
      (LooseArrow.looseHomToFiber a b).map ((extendFunctorIdIso a b).hom.app m) := by
    apply Functor.Fiber.hom_ext
    rw [Functor.Cocleavage.fiberInclusion_map_pushforwardId_inv_app, extendFunctorIdIso_hom_app]
    rfl
  refine (cancel_epi (((srcTgtCocleavage (D := D)).pushforwardId (a, b)).inv.app
      ((LooseArrow.looseHomToFiber a b).obj m))).mp ?_
  rw [Iso.inv_hom_id_app, hinv]
  erw [← Functor.map_comp, ((extendFunctorIdIso a b).app m).hom_inv_id,
    CategoryTheory.Functor.map_id]
  rfl

end SrcTgtComparison

end General

section FiberComparison

attribute [local instance] uliftCategory

variable {D : Type u} [Category.{v} D]
  [PseudoDoubleCategory.{u, v, w, x} D] [IsEquipment D]

-- Keep the forward functor explicit so the naturality components reduce to identities.
private def liftedLooseHomEquivFiber (a b : D) :
    ULiftHom.{v} (ULift.{u} (LooseHom a b)) ≌
      Functor.Fiber (PseudoDoubleCategory.srcTgt.{u, v, w, x} D) (a, b) :=
  ((ULiftHomULiftCategory.equiv.{v, u} (LooseHom a b)).symm.trans
    (LooseArrow.fiberEquivLooseHom a b).symm).changeFunctor
      (G := (ULiftHomULiftCategory.equiv.{v, u} (LooseHom a b)).inverse ⋙
        LooseArrow.looseHomToFiber a b)
      (eqToIso (by
        dsimp only [CategoryTheory.Equivalence.trans_functor,
          CategoryTheory.Equivalence.symm_functor]
        rw [LooseArrow.fiberEquivLooseHom_inverse]))

/-- Strong transformation comparing `IsEquipment.restrictPseudofunctor` with
`srcTgtCleavage.pseudofunctor` after lifting the loose-hom universes. -/
private noncomputable def restrictToSrcTgtCleavageNat
    {R S : LocallyDiscrete (D × D)ᵒᵖ} (f : R ⟶ S) :
    (((restrictPseudofunctor (D := D)).ulift.{v, u}).map f ≫
        ((liftedLooseHomEquivFiber S.as.unop.1 S.as.unop.2).functor.toCatHom :
            ((restrictPseudofunctor (D := D)).ulift.{v, u}).obj S ⟶
              (srcTgtCleavage (D := D)).pseudofunctor.obj S)) ≅
      (((liftedLooseHomEquivFiber R.as.unop.1 R.as.unop.2).functor.toCatHom :
            ((restrictPseudofunctor (D := D)).ulift.{v, u}).obj R ⟶
              (srcTgtCleavage (D := D)).pseudofunctor.obj R) ≫
        (srcTgtCleavage (D := D)).pseudofunctor.map f) :=
  Cat.Hom.isoMk (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {n n'} α ↦ by
    have hmap (x y : LooseHom R.as.unop.1 R.as.unop.2) (β : x ⟶ y) :
        (restrictFunctor f.as.unop.1 f.as.unop.2 ⋙
          LooseArrow.looseHomToFiber S.as.unop.1 S.as.unop.2).map β =
        (LooseArrow.looseHomToFiber R.as.unop.1 R.as.unop.2 ⋙
          (srcTgtCleavage (D := D)).pullback f.as.unop).map β := by
      rw [Functor.comp_map, Functor.comp_map, restrictFunctor_map, LooseArrow.looseHomToFiber_map]
      exact (srcTgtCleavage_pullback_map (D := D) f.as.unop.1 f.as.unop.2 β).symm
    -- Match the `Cat.Hom` naturality square via pure `LooseHom` endpoints.
    erw [Iso.refl_hom, Category.comp_id, Category.id_comp]
    exact hmap _ _ α.down)

private theorem restrictToSrcTgtCleavage_naturality_comp
    {R S T : LocallyDiscrete (D × D)ᵒᵖ} (f : R ⟶ S) (g : S ⟶ T) :
    ((restrictToSrcTgtCleavageNat (D := D) (f ≫ g)).hom ≫
      (((liftedLooseHomEquivFiber R.as.unop.1 R.as.unop.2).functor.toCatHom :
            ((restrictPseudofunctor (D := D)).ulift.{v, u}).obj R ⟶
              (srcTgtCleavage (D := D)).pseudofunctor.obj R) ◁
        ((srcTgtCleavage (D := D)).pseudofunctor.mapComp f g).hom)) =
      ((((restrictPseudofunctor (D := D)).ulift.{v, u}).mapComp f g).hom ▷
        ((liftedLooseHomEquivFiber T.as.unop.1 T.as.unop.2).functor.toCatHom :
              ((restrictPseudofunctor (D := D)).ulift.{v, u}).obj T ⟶
                (srcTgtCleavage (D := D)).pseudofunctor.obj T) ≫
      (α_ (((restrictPseudofunctor (D := D)).ulift.{v, u}).map f)
        (((restrictPseudofunctor (D := D)).ulift.{v, u}).map g)
        ((liftedLooseHomEquivFiber T.as.unop.1 T.as.unop.2).functor.toCatHom :
              ((restrictPseudofunctor (D := D)).ulift.{v, u}).obj T ⟶
                (srcTgtCleavage (D := D)).pseudofunctor.obj T)).hom ≫
      (((restrictPseudofunctor (D := D)).ulift.{v, u}).map f ◁
        (restrictToSrcTgtCleavageNat (D := D) g).hom) ≫
      (α_ (((restrictPseudofunctor (D := D)).ulift.{v, u}).map f)
        ((liftedLooseHomEquivFiber S.as.unop.1 S.as.unop.2).functor.toCatHom :
              ((restrictPseudofunctor (D := D)).ulift.{v, u}).obj S ⟶
                (srcTgtCleavage (D := D)).pseudofunctor.obj S)
        ((srcTgtCleavage (D := D)).pseudofunctor.map g)).inv ≫
      ((restrictToSrcTgtCleavageNat (D := D) f).hom ▷
        (srcTgtCleavage (D := D)).pseudofunctor.map g) ≫
      (α_ ((liftedLooseHomEquivFiber R.as.unop.1 R.as.unop.2).functor.toCatHom :
              ((restrictPseudofunctor (D := D)).ulift.{v, u}).obj R ⟶
                (srcTgtCleavage (D := D)).pseudofunctor.obj R)
        ((srcTgtCleavage (D := D)).pseudofunctor.map f)
        ((srcTgtCleavage (D := D)).pseudofunctor.map g)).hom) := by
  rcases R with ⟨⟨⟨a₀, b₀⟩⟩⟩; rcases S with ⟨⟨⟨a₁, b₁⟩⟩⟩; rcases T with ⟨⟨⟨a₂, b₂⟩⟩⟩
  ext n
  let n₀ : LooseHom a₀ b₀ := (ULiftHomULiftCategory.equiv.{v, u} (LooseHom a₀ b₀)).inverse.obj n
  -- Normalize `Cat` coherence wrappers while preserving `mapComp` for rewriting.
  change 𝟙 _ ≫ ((srcTgtCleavage (D := D)).pseudofunctor.mapComp f g).hom.toNatTrans.app
        ((LooseArrow.looseHomToFiber a₀ b₀).obj n₀) =
      (LooseArrow.looseHomToFiber a₂ b₂).map
          ((ULiftHomULiftCategory.equiv.{v, u} (LooseHom a₂ b₂)).inverse.map
            ((((restrictPseudofunctor (D := D)).ulift.{v, u}).mapComp f g).hom.toNatTrans.app n)) ≫
        𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫
        ((srcTgtCleavage (D := D)).pullback g.as.unop).map
          (𝟙 ((LooseArrow.looseHomToFiber a₁ b₁).obj
            (restrict f.as.unop.1 n₀ f.as.unop.2))) ≫ 𝟙 _
  rw [← Pseudofunctor.mapComp'_eq_mapComp ((restrictPseudofunctor (D := D)).ulift.{v, u}),
    Pseudofunctor.ulift_mapComp'_hom_toNatTrans_app, Pseudofunctor.mapComp'_eq_mapComp]
  change 𝟙 _ ≫ _ = (LooseArrow.looseHomToFiber a₂ b₂).map
    (((restrictPseudofunctor (D := D)).mapComp f g).hom.toNatTrans.app n₀) ≫ _
  erw [restrictPseudofunctor_mapComp_hom_toNatTrans_app, Functor.Cleavage.pseudofunctor_mapComp,
    NatTrans.toCatHom₂_toNatTrans, CategoryTheory.Functor.map_id]
  simp only [Category.id_comp]
  erw [Category.comp_id, Category.comp_id, Category.id_comp]
  apply Functor.Fiber.hom_ext_of_isCartesian (g.as.unop ≫ f.as.unop)
    ((srcTgtCleavage (D := D)).hom g.as.unop
        ((srcTgtCleavage (D := D)).obj f.as.unop ((LooseArrow.looseHomToFiber a₀ b₀).obj n₀)) ≫
      (srcTgtCleavage (D := D)).hom f.as.unop ((LooseArrow.looseHomToFiber a₀ b₀).obj n₀))
  erw [Functor.Cleavage.pullbackComp'_hom_app_fac, LooseArrow.looseHomToFiber_map]
  exact ((LooseArrow.mk_comp_mk_eq_mk_iff
    (X := ⟨a₂, b₂, restrict (g.as.unop.1 ≫ f.as.unop.1) n₀ (g.as.unop.2 ≫ f.as.unop.2)⟩)
    (Y := ⟨a₂, b₂, restrict g.as.unop.1 (restrict f.as.unop.1 n₀ f.as.unop.2) g.as.unop.2⟩)
    (Z := ⟨a₀, b₀, n₀⟩)
    (α := (restrictCompIso g.as.unop.1 f.as.unop.1 n₀ g.as.unop.2 f.as.unop.2).hom)
    (β := vcomp (restrictCell g.as.unop.1 (restrict f.as.unop.1 n₀ f.as.unop.2) g.as.unop.2)
      (restrictCell f.as.unop.1 n₀ f.as.unop.2) rfl rfl)
    (θ := restrictCell (g.as.unop.1 ≫ f.as.unop.1) n₀ (g.as.unop.2 ≫ f.as.unop.2))
    (Category.id_comp _) (Category.id_comp _)).mpr
    (restrictCompIso_hom_vcomp g.as.unop.1 f.as.unop.1 n₀ g.as.unop.2 f.as.unop.2)).symm

/-- Natural comparison from the universe lift of `restrictPseudofunctor` to
`srcTgtCleavage.pseudofunctor`, with components given by lowering and `looseHomToFiber`. -/
noncomputable def restrictToSrcTgtCleavage :
    (restrictPseudofunctor (D := D)).ulift.{v, u} ⟶ (srcTgtCleavage (D := D)).pseudofunctor where
  app R := ((liftedLooseHomEquivFiber R.as.unop.1 R.as.unop.2).functor.toCatHom :
      ((restrictPseudofunctor (D := D)).ulift.{v, u}).obj R ⟶
        (srcTgtCleavage (D := D)).pseudofunctor.obj R)
  naturality f := restrictToSrcTgtCleavageNat (D := D) f
  naturality_naturality {a b f g} η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    rw [Subsingleton.elim η (𝟙 f)]
    ext n
    -- Normalize `Cat` whiskering and `Iso.refl` naturality components to identities.
    change (LooseArrow.looseHomToFiber b.as.unop.1 b.as.unop.2).map (𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
  naturality_id R := by
    ext n
    let e := Pseudofunctor.ulift.equivalence.{v, u} (restrictPseudofunctor (D := D)) R
    -- Normalize `restrictPseudofunctor` and `Cat` coherence wrappers at `n`.
    change 𝟙 _ ≫ ((srcTgtCleavage (D := D)).pullbackId R.as.unop).hom.app
        ((LooseArrow.looseHomToFiber R.as.unop.1 R.as.unop.2).obj (e.inverse.obj n)) =
      (LooseArrow.looseHomToFiber R.as.unop.1 R.as.unop.2).map
          (e.inverse.map
            ((((restrictPseudofunctor (D := D)).ulift.{v, u}).mapId R).hom.toNatTrans.app n)) ≫
        𝟙 _ ≫ 𝟙 _
    rw [Pseudofunctor.ulift_mapId_hom_toNatTrans_app]
    simp only [Category.id_comp, Category.comp_id]
    exact srcTgtCleavage_pullbackId_app (D := D) (e.inverse.obj n)
  naturality_comp f g := restrictToSrcTgtCleavage_naturality_comp f g

/-- Adjoint equivalence between the universe lift of `IsEquipment.restrictPseudofunctor` and
`srcTgtCleavage.pseudofunctor`. -/
noncomputable def restrictEquivSrcTgtCleavage :
    (restrictPseudofunctor (D := D)).ulift.{v, u} ≌ (srcTgtCleavage (D := D)).pseudofunctor :=
  letI : ∀ R, ((restrictToSrcTgtCleavage (D := D)).app R).toFunctor.IsEquivalence := fun R ↦
    (liftedLooseHomEquivFiber R.as.unop.1 R.as.unop.2).isEquivalence_functor
  Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence (restrictToSrcTgtCleavage (D := D))

/-- Strong transformation comparing `IsEquipment.extendPseudofunctor` with
`srcTgtCocleavage.pseudofunctor` after lifting the loose-hom universes. -/
private noncomputable def extendToSrcTgtCocleavageNat
    {R S : LocallyDiscrete (D × D)} (f : R ⟶ S) :
    (((extendPseudofunctor (D := D)).ulift.{v, u}).map f ≫
        ((liftedLooseHomEquivFiber S.as.1 S.as.2).functor.toCatHom :
          ((extendPseudofunctor (D := D)).ulift.{v, u}).obj S ⟶
            (srcTgtCocleavage (D := D)).pseudofunctor.obj S)) ≅
      (((liftedLooseHomEquivFiber R.as.1 R.as.2).functor.toCatHom :
          ((extendPseudofunctor (D := D)).ulift.{v, u}).obj R ⟶
            (srcTgtCocleavage (D := D)).pseudofunctor.obj R) ≫
        (srcTgtCocleavage (D := D)).pseudofunctor.map f) :=
  Cat.Hom.isoMk (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {m m'} α ↦ by
    have hmap (x y : LooseHom R.as.1 R.as.2) (β : x ⟶ y) :
        (extendFunctor f.as.1 f.as.2 ⋙ LooseArrow.looseHomToFiber S.as.1 S.as.2).map β =
        (LooseArrow.looseHomToFiber R.as.1 R.as.2 ⋙
          (srcTgtCocleavage (D := D)).pushforward f.as).map β := by
      rw [Functor.comp_map, Functor.comp_map, extendFunctor_map, LooseArrow.looseHomToFiber_map]
      exact (srcTgtCocleavage_pushforward_map (D := D) f.as.1 f.as.2 β).symm
    -- Match the `Cat.Hom` naturality square via pure `LooseHom` endpoints.
    erw [Iso.refl_hom, Category.comp_id, Category.id_comp]
    exact hmap _ _ α.down)

private theorem extendToSrcTgtCocleavage_naturality_comp
    {R S T : LocallyDiscrete (D × D)} (f : R ⟶ S) (g : S ⟶ T) :
    ((extendToSrcTgtCocleavageNat (D := D) (f ≫ g)).hom ≫
      (((liftedLooseHomEquivFiber R.as.1 R.as.2).functor.toCatHom :
            ((extendPseudofunctor (D := D)).ulift.{v, u}).obj R ⟶
              (srcTgtCocleavage (D := D)).pseudofunctor.obj R) ◁
        ((srcTgtCocleavage (D := D)).pseudofunctor.mapComp f g).hom)) =
      ((((extendPseudofunctor (D := D)).ulift.{v, u}).mapComp f g).hom ▷
        ((liftedLooseHomEquivFiber T.as.1 T.as.2).functor.toCatHom :
              ((extendPseudofunctor (D := D)).ulift.{v, u}).obj T ⟶
                (srcTgtCocleavage (D := D)).pseudofunctor.obj T) ≫
      (α_ (((extendPseudofunctor (D := D)).ulift.{v, u}).map f)
        (((extendPseudofunctor (D := D)).ulift.{v, u}).map g)
        ((liftedLooseHomEquivFiber T.as.1 T.as.2).functor.toCatHom :
              ((extendPseudofunctor (D := D)).ulift.{v, u}).obj T ⟶
                (srcTgtCocleavage (D := D)).pseudofunctor.obj T)).hom ≫
      (((extendPseudofunctor (D := D)).ulift.{v, u}).map f ◁
        (extendToSrcTgtCocleavageNat (D := D) g).hom) ≫
      (α_ (((extendPseudofunctor (D := D)).ulift.{v, u}).map f)
        ((liftedLooseHomEquivFiber S.as.1 S.as.2).functor.toCatHom :
              ((extendPseudofunctor (D := D)).ulift.{v, u}).obj S ⟶
                (srcTgtCocleavage (D := D)).pseudofunctor.obj S)
        ((srcTgtCocleavage (D := D)).pseudofunctor.map g)).inv ≫
      ((extendToSrcTgtCocleavageNat (D := D) f).hom ▷
        (srcTgtCocleavage (D := D)).pseudofunctor.map g) ≫
      (α_ ((liftedLooseHomEquivFiber R.as.1 R.as.2).functor.toCatHom :
              ((extendPseudofunctor (D := D)).ulift.{v, u}).obj R ⟶
                (srcTgtCocleavage (D := D)).pseudofunctor.obj R)
        ((srcTgtCocleavage (D := D)).pseudofunctor.map f)
        ((srcTgtCocleavage (D := D)).pseudofunctor.map g)).hom) := by
  rcases R with ⟨⟨a₀, b₀⟩⟩; rcases S with ⟨⟨a₁, b₁⟩⟩; rcases T with ⟨⟨a₂, b₂⟩⟩
  ext m
  let m₀ : LooseHom a₀ b₀ := (ULiftHomULiftCategory.equiv.{v, u} (LooseHom a₀ b₀)).inverse.obj m
  -- Normalize `Cat` coherence wrappers while preserving `mapComp` for rewriting.
  change 𝟙 _ ≫ ((srcTgtCocleavage (D := D)).pseudofunctor.mapComp f g).hom.toNatTrans.app
        ((LooseArrow.looseHomToFiber a₀ b₀).obj m₀) =
      (LooseArrow.looseHomToFiber a₂ b₂).map
          ((ULiftHomULiftCategory.equiv.{v, u} (LooseHom a₂ b₂)).inverse.map
            ((((extendPseudofunctor (D := D)).ulift.{v, u}).mapComp f g).hom.toNatTrans.app m)) ≫
        𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫
        ((srcTgtCocleavage (D := D)).pushforward g.as).map
          (𝟙 ((LooseArrow.looseHomToFiber a₁ b₁).obj (extend f.as.1 m₀ f.as.2))) ≫ 𝟙 _
  rw [← Pseudofunctor.mapComp'_eq_mapComp ((extendPseudofunctor (D := D)).ulift.{v, u}),
    Pseudofunctor.ulift_mapComp'_hom_toNatTrans_app, Pseudofunctor.mapComp'_eq_mapComp]
  change 𝟙 _ ≫ _ = (LooseArrow.looseHomToFiber a₂ b₂).map
    (((extendPseudofunctor (D := D)).mapComp f g).hom.toNatTrans.app m₀) ≫ _
  erw [extendPseudofunctor_mapComp_hom_toNatTrans_app, Functor.Cocleavage.pseudofunctor_mapComp,
    NatTrans.toCatHom₂_toNatTrans, CategoryTheory.Functor.map_id]
  simp only [Category.id_comp]
  erw [Category.comp_id, Category.comp_id, Category.id_comp]
  apply Functor.Fiber.hom_ext_of_isCocartesian (f.as ≫ g.as)
    ((srcTgtCocleavage (D := D)).hom (f.as ≫ g.as) ((LooseArrow.looseHomToFiber a₀ b₀).obj m₀))
  erw [Functor.Cocleavage.pushforwardComp'_hom_app_fac, LooseArrow.looseHomToFiber_map]
  exact ((LooseArrow.mk_comp_mk_eq_mk_iff
    (X := ⟨a₀, b₀, m₀⟩)
    (Y := ⟨a₂, b₂, extend (f.as.1 ≫ g.as.1) m₀ (f.as.2 ≫ g.as.2)⟩)
    (Z := ⟨a₂, b₂, extend g.as.1 (extend f.as.1 m₀ f.as.2) g.as.2⟩)
    (α := extendCell (f.as.1 ≫ g.as.1) m₀ (f.as.2 ≫ g.as.2))
    (β := (extendCompIso f.as.1 g.as.1 m₀ f.as.2 g.as.2).hom)
    (θ := vcomp (extendCell f.as.1 m₀ f.as.2)
      (extendCell g.as.1 (extend f.as.1 m₀ f.as.2) g.as.2) rfl rfl)
    (Category.comp_id _) (Category.comp_id _)).mpr
    (extendCell_vcomp_extendCompIso_hom f.as.1 g.as.1 m₀ f.as.2 g.as.2)).symm

/-- Natural comparison from the universe lift of `extendPseudofunctor` to
`srcTgtCocleavage.pseudofunctor`, with components given by lowering and `looseHomToFiber`. -/
noncomputable def extendToSrcTgtCocleavage :
    (extendPseudofunctor (D := D)).ulift.{v, u} ⟶ (srcTgtCocleavage (D := D)).pseudofunctor where
  app R := ((liftedLooseHomEquivFiber R.as.1 R.as.2).functor.toCatHom :
      ((extendPseudofunctor (D := D)).ulift.{v, u}).obj R ⟶
        (srcTgtCocleavage (D := D)).pseudofunctor.obj R)
  naturality f := extendToSrcTgtCocleavageNat (D := D) f
  naturality_naturality {a b f g} η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    rw [Subsingleton.elim η (𝟙 f)]
    ext m
    -- Normalize `Cat` whiskering and `Iso.refl` naturality components to identities.
    change (LooseArrow.looseHomToFiber b.as.1 b.as.2).map (𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
  naturality_id R := by
    ext m
    let e := Pseudofunctor.ulift.equivalence.{v, u} (extendPseudofunctor (D := D)) R
    -- Normalize `extendPseudofunctor` and `Cat` coherence wrappers at `m`.
    change 𝟙 _ ≫ ((srcTgtCocleavage (D := D)).pushforwardId R.as).hom.app
        ((LooseArrow.looseHomToFiber R.as.1 R.as.2).obj (e.inverse.obj m)) =
      (LooseArrow.looseHomToFiber R.as.1 R.as.2).map
          (e.inverse.map
            ((((extendPseudofunctor (D := D)).ulift.{v, u}).mapId R).hom.toNatTrans.app m)) ≫
        𝟙 _ ≫ 𝟙 _
    rw [Pseudofunctor.ulift_mapId_hom_toNatTrans_app]
    simp only [Category.id_comp, Category.comp_id]
    exact srcTgtCocleavage_pushforwardId_app (D := D) (e.inverse.obj m)
  naturality_comp f g := extendToSrcTgtCocleavage_naturality_comp f g

/-- Adjoint equivalence between the universe lift of `IsEquipment.extendPseudofunctor` and
`srcTgtCocleavage.pseudofunctor`. -/
noncomputable def extendEquivSrcTgtCocleavage :
    (extendPseudofunctor (D := D)).ulift.{v, u} ≌ (srcTgtCocleavage (D := D)).pseudofunctor :=
  letI : ∀ R, ((extendToSrcTgtCocleavage (D := D)).app R).toFunctor.IsEquivalence := fun R ↦
    (liftedLooseHomEquivFiber R.as.1 R.as.2).isEquivalence_functor
  Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence (extendToSrcTgtCocleavage (D := D))

end FiberComparison

end TauCeti.IsEquipment
