/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Functor
public import TauCeti.CategoryTheory.FiberedCategory.Cocleavage

/-!
# Restriction and extension as transport in the fibers

The chosen restriction and extension cells of an equipment determine a cleavage and a
cocleavage of its source–target functor. Under the equivalence between its fibers and the
globular hom-categories, their pullback and pushforward actions are the usual restriction
and extension of loose arrows and globular cells. The composition comparisons are identified
with `restrictCompIso` and `extendCompIso` on these canonical fiber objects, and the functor-level
identity and arbitrary-composite comparisons are identified with `restrictFunctorIdIso`,
`restrictFunctorCompIso`, `extendFunctorIdIso`, and `extendFunctorCompIso`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738, Theorem 4.1 and §5.
-/

public section

universe u v w x

namespace TauCeti.IsEquipment

open CategoryTheory PseudoDoubleCategoryStruct LooseArrow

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

section FunctorComparisons

/-- On canonical fiber objects, pullback in the restriction cleavage computes `restrictFunctor`. -/
theorem srcTgtCleavage_pullback_restrictFunctor_obj {A B : D × D} (f : A ⟶ B)
    (n : LooseHom B.1 B.2) :
    (srcTgtCleavage.pullback f).obj ((looseHomToFiber B.1 B.2).obj n) =
      (looseHomToFiber A.1 A.2).obj ((restrictFunctor f.1 f.2).obj n) := by
  rcases A with ⟨a, b⟩
  rcases B with ⟨c, d⟩
  rcases f with ⟨f, g⟩
  rfl

/-- On canonical fiber morphisms, pullback in the restriction cleavage computes
`restrictFunctor`. -/
theorem srcTgtCleavage_pullback_restrictFunctor_map {A B : D × D} (f : A ⟶ B)
    {n n' : LooseHom B.1 B.2} (α : n ⟶ n') :
    (srcTgtCleavage.pullback f).map ((looseHomToFiber B.1 B.2).map α) =
      (looseHomToFiber A.1 A.2).map ((restrictFunctor f.1 f.2).map α) := by
  rcases A with ⟨a, b⟩
  rcases B with ⟨c, d⟩
  rcases f with ⟨f, g⟩
  exact srcTgtCleavage_pullback_map f g α

/-- The restriction functor intertwines with `looseHomToFiber` and cleavage pullback. -/
noncomputable def restrictFunctorCompLooseHomToFiberIso {A B : D × D} (f : A ⟶ B) :
    restrictFunctor f.1 f.2 ⋙ looseHomToFiber A.1 A.2 ≅
      looseHomToFiber B.1 B.2 ⋙ srcTgtCleavage.pullback f :=
  NatIso.ofComponents
    (fun n ↦ eqToIso (srcTgtCleavage_pullback_restrictFunctor_obj f n).symm)
    (fun {n n'} α ↦ by
      rcases A with ⟨a, b⟩
      rcases B with ⟨c, d⟩
      rcases f with ⟨f, g⟩
      dsimp only [Functor.comp_map, eqToIso.hom]
      -- After destructuring pairs, both `eqToHom`s are reflexive.
      change (looseHomToFiber a b).map ((restrictFunctor f g).map α) ≫ eqToHom rfl =
        eqToHom rfl ≫ (srcTgtCleavage.pullback (Prod.mkHom f g)).map ((looseHomToFiber c d).map α)
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact (srcTgtCleavage_pullback_map f g α).symm)

@[simp]
theorem restrictFunctorCompLooseHomToFiberIso_hom_app {A B : D × D} (f : A ⟶ B)
    (n : LooseHom B.1 B.2) :
    (restrictFunctorCompLooseHomToFiberIso f).hom.app n =
      eqToHom (srcTgtCleavage_pullback_restrictFunctor_obj f n).symm := (rfl)

@[simp]
theorem restrictFunctorCompLooseHomToFiberIso_inv_app {A B : D × D} (f : A ⟶ B)
    (n : LooseHom B.1 B.2) :
    (restrictFunctorCompLooseHomToFiberIso f).inv.app n =
      eqToHom (srcTgtCleavage_pullback_restrictFunctor_obj f n) := by
  simp [restrictFunctorCompLooseHomToFiberIso]

/-- The identity comparison of the source–target cleavage matches `restrictFunctorIdIso`. -/
@[simp]
theorem srcTgtCleavage_pullbackId_app (A : D × D) (n : LooseHom A.1 A.2) :
    (srcTgtCleavage.pullbackId A).app ((looseHomToFiber A.1 A.2).obj n) =
      (looseHomToFiber A.1 A.2).mapIso ((restrictFunctorIdIso A.1 A.2).app n) := by
  rcases A with ⟨a, b⟩
  apply Iso.ext
  apply Functor.Fiber.hom_ext
  rw [Iso.app_hom, Functor.Cleavage.fiberInclusion_map_pullbackId_hom_app,
    Functor.mapIso_hom, Iso.app_hom, restrictFunctorIdIso_hom_app]
  dsimp only [restrictFunctor, Functor.id_obj]
  rw [looseHomToFiber_map]
  exact srcTgtCleavage_hom (𝟙 a) (𝟙 b) n

/-- The composition comparison of the source–target cleavage matches `restrictFunctorCompIso`
at any supplied composite pair. -/
@[simp]
theorem srcTgtCleavage_pullbackComp'_app {A B C : D × D} (f : A ⟶ B) (g : B ⟶ C)
    (fg : A ⟶ C) (h : f ≫ g = fg) (n : LooseHom C.1 C.2) :
    (srcTgtCleavage.pullbackComp' f g fg h).app ((looseHomToFiber C.1 C.2).obj n) =
      (looseHomToFiber A.1 A.2).mapIso ((restrictFunctorCompIso f g fg h).app n) := by
  subst fg
  rcases A with ⟨a, b⟩
  rcases B with ⟨c, d⟩
  rcases C with ⟨e, z⟩
  rcases f with ⟨f, f'⟩
  rcases g with ⟨g, g'⟩
  apply Iso.ext
  rw [Iso.app_hom, Functor.mapIso_hom, Iso.app_hom, restrictFunctorCompIso_hom_app]
  have h := congrArg Iso.hom (srcTgtCleavage_pullbackComp_app f g n f' g')
  simp only [Iso.app_hom, Functor.mapIso_hom, GlobularIso.toIso_hom,
    Functor.Cleavage.pullbackComp] at h
  -- Product arrows agree definitionally with their pair representations.
  exact h

/-- On canonical fiber objects, pushforward in the extension cocleavage computes `extendFunctor`. -/
theorem srcTgtCocleavage_pushforward_extendFunctor_obj {A B : D × D} (f : A ⟶ B)
    (m : LooseHom A.1 A.2) :
    (srcTgtCocleavage.pushforward f).obj ((looseHomToFiber A.1 A.2).obj m) =
      (looseHomToFiber B.1 B.2).obj ((extendFunctor f.1 f.2).obj m) := by
  rcases A with ⟨a, b⟩
  rcases B with ⟨c, d⟩
  rcases f with ⟨f, g⟩
  rfl

/-- On canonical fiber morphisms, pushforward in the extension cocleavage computes
`extendFunctor`. -/
theorem srcTgtCocleavage_pushforward_extendFunctor_map {A B : D × D} (f : A ⟶ B)
    {m m' : LooseHom A.1 A.2} (α : m ⟶ m') :
    (srcTgtCocleavage.pushforward f).map ((looseHomToFiber A.1 A.2).map α) =
      (looseHomToFiber B.1 B.2).map ((extendFunctor f.1 f.2).map α) := by
  rcases A with ⟨a, b⟩
  rcases B with ⟨c, d⟩
  rcases f with ⟨f, g⟩
  exact srcTgtCocleavage_pushforward_map f g α

/-- The extension functor intertwines with `looseHomToFiber` and cocleavage pushforward. -/
noncomputable def extendFunctorCompLooseHomToFiberIso {A B : D × D} (f : A ⟶ B) :
    extendFunctor f.1 f.2 ⋙ looseHomToFiber B.1 B.2 ≅
      looseHomToFiber A.1 A.2 ⋙ srcTgtCocleavage.pushforward f :=
  NatIso.ofComponents
    (fun m ↦ eqToIso (srcTgtCocleavage_pushforward_extendFunctor_obj f m).symm)
    (fun {m m'} α ↦ by
      rcases A with ⟨a, b⟩
      rcases B with ⟨c, d⟩
      rcases f with ⟨f, g⟩
      dsimp only [Functor.comp_map, eqToIso.hom]
      -- After destructuring pairs, both `eqToHom`s are reflexive.
      change (looseHomToFiber c d).map ((extendFunctor f g).map α) ≫ eqToHom rfl =
        eqToHom rfl ≫
          (srcTgtCocleavage.pushforward (Prod.mkHom f g)).map ((looseHomToFiber a b).map α)
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact (srcTgtCocleavage_pushforward_map f g α).symm)

@[simp]
theorem extendFunctorCompLooseHomToFiberIso_hom_app {A B : D × D} (f : A ⟶ B)
    (m : LooseHom A.1 A.2) :
    (extendFunctorCompLooseHomToFiberIso f).hom.app m =
      eqToHom (srcTgtCocleavage_pushforward_extendFunctor_obj f m).symm := (rfl)

@[simp]
theorem extendFunctorCompLooseHomToFiberIso_inv_app {A B : D × D} (f : A ⟶ B)
    (m : LooseHom A.1 A.2) :
    (extendFunctorCompLooseHomToFiberIso f).inv.app m =
      eqToHom (srcTgtCocleavage_pushforward_extendFunctor_obj f m) := by
  simp [extendFunctorCompLooseHomToFiberIso]

/-- The identity comparison of the source–target cocleavage matches the inverse of
`extendFunctorIdIso`. -/
@[simp]
theorem srcTgtCocleavage_pushforwardId_app (A : D × D) (m : LooseHom A.1 A.2) :
    (srcTgtCocleavage.pushforwardId A).app ((looseHomToFiber A.1 A.2).obj m) =
      (looseHomToFiber A.1 A.2).mapIso ((extendFunctorIdIso A.1 A.2).symm.app m) := by
  rcases A with ⟨a, b⟩
  apply Iso.ext
  have h1 : (srcTgtCocleavage.pushforwardId (a, b)).inv.app ((looseHomToFiber a b).obj m) =
      (looseHomToFiber a b).map ((extendFunctorIdIso a b).hom.app m) := by
    apply Functor.Fiber.hom_ext
    rw [Functor.Cocleavage.fiberInclusion_map_pushforwardId_inv_app, extendFunctorIdIso_hom_app]
    dsimp only [extendFunctor, Functor.id_obj]
    rw [looseHomToFiber_map]
    exact srcTgtCocleavage_hom (𝟙 a) (𝟙 b) m
  have h2 : (looseHomToFiber a b).map ((extendFunctorIdIso a b).hom.app m) ≫
      (looseHomToFiber a b).map ((extendFunctorIdIso a b).inv.app m) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.hom_inv_id_app, Functor.map_id]
  exact (cancel_epi ((srcTgtCocleavage.pushforwardId (a, b)).inv.app
      ((looseHomToFiber a b).obj m))).mp (by
    dsimp only
    rw [Iso.app_hom, Iso.inv_hom_id_app, h1, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom]
    exact h2.symm)

/-- The composition comparison of the source–target cocleavage matches `extendFunctorCompIso`
at any supplied composite pair. -/
@[simp]
theorem srcTgtCocleavage_pushforwardComp'_app {A B C : D × D} (f : A ⟶ B) (g : B ⟶ C)
    (fg : A ⟶ C) (h : f ≫ g = fg) (m : LooseHom A.1 A.2) :
    (srcTgtCocleavage.pushforwardComp' f g fg h).app ((looseHomToFiber A.1 A.2).obj m) =
      (looseHomToFiber C.1 C.2).mapIso ((extendFunctorCompIso f g fg h).app m) := by
  subst fg
  rcases A with ⟨a, b⟩
  rcases B with ⟨c, d⟩
  rcases C with ⟨e, z⟩
  rcases f with ⟨f, f'⟩
  rcases g with ⟨g, g'⟩
  apply Iso.ext
  rw [Iso.app_hom, Functor.mapIso_hom, Iso.app_hom, extendFunctorCompIso_hom_app]
  have h := congrArg Iso.hom (srcTgtCocleavage_pushforwardComp_app f g m f' g')
  simp only [Iso.app_hom, Functor.mapIso_hom, GlobularIso.toIso_hom,
    Functor.Cocleavage.pushforwardComp] at h
  -- Product arrows agree definitionally with their pair representations.
  exact h

end FunctorComparisons

end TauCeti.IsEquipment
