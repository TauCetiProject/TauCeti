/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Comp
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Functor
public import TauCeti.CategoryTheory.FiberedCategory.Cocleavage

/-!
# Restriction and extension as transport in the fibers

The chosen restriction and extension cells of an equipment determine a cleavage and a
cocleavage of its source–target functor. Under the equivalence between its fibers and the
globular hom-categories, their pullback and pushforward actions are the usual restriction
and extension of loose arrows and globular cells. The composition comparisons are identified
with `restrictCompIso` and `extendCompIso` on these canonical fiber objects.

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

/-- Conjugating the chosen pullback by the fiber equivalence gives restriction. -/
theorem looseHomToFiber_comp_pullback_comp_fiberToLooseHom {a b c d : D}
    (f : a ⟶ c) (g : b ⟶ d) :
    looseHomToFiber c d ⋙ srcTgtCleavage.pullback (CategoryTheory.Prod.mkHom f g) ⋙
        fiberToLooseHom a b = restrictFunctor f g := by
  have h : looseHomToFiber c d ⋙ srcTgtCleavage.pullback (CategoryTheory.Prod.mkHom f g) =
      restrictFunctor f g ⋙ looseHomToFiber a b :=
    Functor.hext (fun _ ↦ rfl) (fun _ _ α ↦ heq_of_eq (srcTgtCleavage_pullback_map f g α))
  have hc := congrArg (fun F ↦ F ⋙ fiberToLooseHom a b) h
  simpa only [Functor.assoc, looseHomToFiber_comp_fiberToLooseHom, Functor.comp_id] using hc

/-- Conjugating the chosen pushforward by the fiber equivalence gives extension. -/
theorem looseHomToFiber_comp_pushforward_comp_fiberToLooseHom {a b c d : D}
    (f : a ⟶ c) (g : b ⟶ d) :
    looseHomToFiber a b ⋙ srcTgtCocleavage.pushforward (CategoryTheory.Prod.mkHom f g) ⋙
        fiberToLooseHom c d = extendFunctor f g := by
  have h : looseHomToFiber a b ⋙ srcTgtCocleavage.pushforward (CategoryTheory.Prod.mkHom f g) =
      extendFunctor f g ⋙ looseHomToFiber c d :=
    Functor.hext (fun _ ↦ rfl) (fun _ _ α ↦ heq_of_eq (srcTgtCocleavage_pushforward_map f g α))
  have hc := congrArg (fun F ↦ F ⋙ fiberToLooseHom c d) h
  simpa only [Functor.assoc, looseHomToFiber_comp_fiberToLooseHom, Functor.comp_id] using hc

/-- Pullback along identity frames agrees with the restriction identity comparison. -/
@[simp]
theorem srcTgtCleavage_pullbackId_app (a b : D) (n : LooseHom a b) :
    (srcTgtCleavage.pullbackId (a, b)).app ((looseHomToFiber a b).obj n) =
      (looseHomToFiber a b).mapIso ((restrictFunctorIdIso a b).app n) := by
  apply Iso.ext
  apply Functor.Fiber.hom_ext
  rw [Iso.app_hom, Functor.Cleavage.fiberInclusion_map_pullbackId_hom_app]
  simp only [Functor.mapIso_hom, Iso.app_hom, restrictFunctorIdIso_hom_app]
  exact srcTgtCleavage_hom (𝟙 a) (𝟙 b) n

/-- Pushforward along identity frames agrees with the inverse extension identity comparison. -/
@[simp]
theorem srcTgtCocleavage_pushforwardId_app (a b : D) (m : LooseHom a b) :
    (srcTgtCocleavage.pushforwardId (a, b)).app ((looseHomToFiber a b).obj m) =
      ((looseHomToFiber a b).mapIso ((extendFunctorIdIso a b).app m)).symm := by
  apply Iso.ext
  apply (Iso.inv_eq_inv _ _).mp
  apply Functor.Fiber.hom_ext
  rw [Iso.app_inv, Functor.Cocleavage.fiberInclusion_map_pushforwardId_inv_app]
  simp only [Iso.symm_inv, Functor.mapIso_hom, Iso.app_hom, extendFunctorIdIso_hom_app]
  exact srcTgtCocleavage_hom (𝟙 a) (𝟙 b) m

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

end TauCeti.IsEquipment
