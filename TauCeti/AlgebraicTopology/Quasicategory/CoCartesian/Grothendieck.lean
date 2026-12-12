/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Nerve
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Fiber
public import TauCeti.CategoryTheory.Grothendieck.Basic
import Mathlib.CategoryTheory.IsoCat
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import TauCeti.CategoryTheory.Grothendieck.Pullback

/-!
# The nerve of the Grothendieck construction

For an ordinary diagram of categories the nerve of its Grothendieck construction
projects to the nerve of the base by a coCartesian fibration. Transport along a
base arrow supplies a lift. Factoring any morphism through transport shows that
its edge is coCartesian precisely when its fiber component is invertible.

Natural transformations preserve these edges. Reindexing a diagram induces a
pullback square of nerves, with the coCartesian edges detected by the map to
the original total space. The pullback is checked on all strings of composable
arrows, using the lifting operation for functors into the Grothendieck construction.
-/

public section

open CategoryTheory.Functor

namespace CategoryTheory.Grothendieck

universe v u w z

variable {C : Type u} [Category.{v} C] {F : C ⥤ Cat.{w, z}}

/-- The arrows in the image of the fiber inclusion are precisely those over the identity. -/
theorem exists_ι_map_iff {c : C} {x y : F.obj c}
    (f : (ι F c).obj x ⟶ (ι F c).obj y) :
    (∃ g : x ⟶ y, (ι F c).map g = f) ↔ f.base = 𝟙 c := by
  refine ⟨by rintro ⟨g, rfl⟩; rfl, fun h ↦ ?_⟩
  let e : (F.map f.base).toFunctor.obj x = x := by
    change (F.map (show c ⟶ c from f.base)).toFunctor.obj x = x
    rw [h, F.map_id]; rfl
  refine ⟨eqToHom e.symm ≫ f.fiber, Grothendieck.ext _ _ h.symm ?_⟩
  dsimp only [ι]
  erw [eqToHom_trans_assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- Although it need not be full, the inclusion of a fiber reflects isomorphisms. -/
instance reflectsIsomorphisms_ι (F : C ⥤ Cat.{w, z}) (c : C) :
    (ι F c).ReflectsIsomorphisms where
  reflects {x y} f hf := by
    have h : (inv ((ι F c).map f)).base = 𝟙 c := by
      rw [← forget_map, Functor.map_inv]
      change inv (𝟙 c) = 𝟙 c
      simp
    obtain ⟨g, hg⟩ := (exists_ι_map_iff _).2 h
    refine ⟨g, (ι F c).map_injective ?_, (ι F c).map_injective ?_⟩ <;>
      rw [Functor.map_comp, hg, Functor.map_id] <;> simp only [IsIso.hom_inv_id, IsIso.inv_hom_id]

/-- Transport along a base arrow has the universal property of a coCartesian lift. -/
instance isStronglyCocartesian_toTransport (X : Grothendieck F) {c : C} (f : X.base ⟶ c) :
    (forget F).IsStronglyCocartesian f (X.toTransport f) where
  toIsHomLift := IsHomLift.map (forget F) (X.toTransport f)
  universal_property' {Z} g h hh := by
    have he : f ≫ g = h.base := @IsHomLift.eq_of_isHomLift _ _ _ _ (forget F) _ _ _ h hh
    let e : (F.map g).toFunctor.obj (X.transport f).fiber =
        (F.map h.base).toFunctor.obj X.fiber := by
      rw [← he]
      erw [F.map_comp]
      rfl
    let l : X.transport f ⟶ Z := ⟨g, eqToHom e ≫ h.fiber⟩
    refine ⟨l, ⟨IsHomLift.map (forget F) l, Grothendieck.ext _ _ he ?_⟩, ?_⟩
    · dsimp only [comp_fiber, toTransport, l]
      erw [Functor.map_id, Category.id_comp, eqToHom_trans_assoc, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp]
    · rintro k ⟨hk, hcomp⟩
      have hk' : g = k.base := @IsHomLift.eq_of_isHomLift _ _ _ _ (forget F) _ _ _ k hk
      refine Grothendieck.ext _ _ hk'.symm ?_
      have hc := Grothendieck.congr hcomp.symm
      dsimp only [l]
      erw [hc, comp_fiber, toTransport_fiber, Functor.map_id, Category.id_comp,
        eqToHom_trans_assoc, eqToHom_trans_assoc]
      rfl

/-- The projection detects coCartesian arrows by the isomorphism condition in the target
fiber. No groupoid hypothesis on the fibers is needed. -/
theorem isStronglyCocartesian_iff_isIso_fiber {X Y : Grothendieck F} (f : X ⟶ Y) :
    (forget F).IsStronglyCocartesian f.base f ↔ IsIso f.fiber := by
  let v : X.transport f.base ⟶ Y := (ι F Y.base).map f.fiber
  have hv : (forget F).IsHomLift (𝟙 Y.base) v := IsHomLift.map (forget F) v
  have eq : X.toTransport f.base ≫ v = f := ιNatTrans_app_comp_ι_map f
  have ht := isStronglyCocartesian_toTransport X f.base
  constructor
  · intro h
    have hc : (forget F).IsStronglyCocartesian (f.base ≫ 𝟙 Y.base)
        (X.toTransport f.base ≫ v) := by rw [eq, Category.comp_id]; exact h
    have hv' : (forget F).IsStronglyCocartesian (𝟙 Y.base) v :=
      IsStronglyCocartesian.of_comp (forget F) (φ := X.toTransport f.base) (f := f.base)
    have : IsIso ((ι F Y.base).map f.fiber) :=
      IsStronglyCocartesian.isIso_of_base_isIso (forget F) (𝟙 Y.base) v
    exact isIso_of_reflects_iso f.fiber (ι F Y.base)
  · intro h
    have : IsIso v := (ι F Y.base).map_isIso f.fiber
    have hv' := IsStronglyCocartesian.of_isIso (forget F) (𝟙 Y.base) v
    have hc := IsStronglyCocartesian.comp (forget F) (φ := X.toTransport f.base)
      (f := f.base) (ψ := v) (g := 𝟙 Y.base)
    rw [eq, Category.comp_id] at hc
    exact hc

open SSet nerve Simplicial

variable {G : C ⥤ Cat.{v, u}}

/-- The nerve of the projection of the Grothendieck construction is a coCartesian fibration. -/
instance coCartesianFibration_nerveMap_forget (G : C ⥤ Cat.{v, u}) :
    CoCartesianFibration (nerveMap (forget G)) :=
  (coCartesianFibration_nerveMap_iff _).2 fun {X _} f ↦
    ⟨X.transport f, X.toTransport f, isStronglyCocartesian_toTransport X f⟩

/-- An edge in the nerve of the Grothendieck construction is coCartesian over the base
if and only if its fiber component is an isomorphism. -/
theorem isCoCartesian_edgeMk_iff_isIso_fiber {X Y : Grothendieck G} (f : X ⟶ Y) :
    (edgeMk f).IsCoCartesian (nerveMap (forget G)) ↔ IsIso f.fiber := by
  have : (forget G).IsHomLift f.base f := IsHomLift.map (forget G) f
  rw [← isStronglyCocartesian_iff_isIso_fiber]
  exact ⟨isStronglyCocartesian_of_isCoCartesian_edgeMk (forget G) f.base f,
    fun _ ↦ isCoCartesian_edgeMk_of_isStronglyCocartesian (forget G) f.base f⟩


/-- A natural transformation of diagrams acts on the total nerves by a map preserving
coCartesian edges. -/
theorem isCoCartesian_map_of_natTrans {H : C ⥤ Cat.{v, u}} (α : G ⟶ H)
    {x y : (nerve (Grothendieck G)) _⦋0⦌} (e : Edge x y)
    (he : e.IsCoCartesian (nerveMap (forget G))) :
    (e.map (nerveMap (map α))).IsCoCartesian (nerveMap (forget H)) := by
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨Y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨f, rfl⟩ := edgeMk_surjective e
  have := (isCoCartesian_edgeMk_iff_isIso_fiber f).1 he
  have h : IsIso ((map α).map f).fiber := by
    rw [map_map_fiber]
    have e : (H.map f.base).toFunctor.obj ((α.app X.base).toFunctor.obj X.fiber) =
        (α.app Y.base).toFunctor.obj ((G.map f.base).toFunctor.obj X.fiber) :=
      congrArg (fun t ↦ Cat.Hom.toFunctor t |>.obj X.fiber) (α.naturality f.base).symm
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_hom (eqToIso e))
      ((α.app Y.base).toFunctor.map_isIso f.fiber)
  exact ((isCoCartesian_edgeMk_iff_isIso_fiber _).2 h).of_edge_eq
    (nerveMap_app_mk₁ (map α) f).symm

/-- Reindexing a diagram preserves and reflects coCartesian edges of its total nerve. -/
theorem isCoCartesian_map_pre_iff {D : Type u} [Category.{v} D] (L : D ⥤ C)
    {x y : (nerve (Grothendieck (L ⋙ G))) _⦋0⦌} (e : Edge x y) :
    (e.map (nerveMap (pre G L))).IsCoCartesian (nerveMap (forget G)) ↔
      e.IsCoCartesian (nerveMap (forget (L ⋙ G))) := by
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨Y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨f, rfl⟩ := edgeMk_surjective e
  have h := nerveMap_app_mk₁ (pre G L) f
  rw [isCoCartesian_edgeMk_iff_isIso_fiber]
  exact ⟨fun he ↦ (isCoCartesian_edgeMk_iff_isIso_fiber ((pre G L).map f)).1
      (he.of_edge_eq h),
    fun he ↦ ((isCoCartesian_edgeMk_iff_isIso_fiber ((pre G L).map f)).2 he).of_edge_eq h.symm⟩


variable {D : Type*} [Category* D] (L : D ⥤ C)

/-- Functors into a reindexed Grothendieck construction are determined by their two
projections. -/
theorem functor_ext_of_pre {A : Type*} [Category* A] {S T : A ⥤ Grothendieck (L ⋙ F)}
    (hb : S ⋙ forget (L ⋙ F) = T ⋙ forget (L ⋙ F))
    (hf : S ⋙ pre F L = T ⋙ pre F L) : S = T := by
  refine Functor.ext (fun a ↦ ?_) fun a b f ↦ ?_
  · have h : (S.obj a).base = (T.obj a).base := Functor.congr_obj hb a
    have h' : (pre F L).obj (S.obj a) = (pre F L).obj (T.obj a) := Functor.congr_obj hf a
    generalize S.obj a = X, T.obj a = Y at *
    rcases X with ⟨x, i⟩
    rcases Y with ⟨y, j⟩
    change x = y at h
    subst h
    injection h' with _ hij
    change i = j at hij
    rw [hij]
  · apply hom_ext_of_pre L
    · simp only [comp_base, base_eqToHom]
      exact Functor.congr_hom hb f
    · simp only [Functor.map_comp, eqToHom_map]
      exact Functor.congr_hom hf f

/-- The Grothendieck construction commutes strictly with base change on nerves. -/
theorem isPullback_nerveMap_pre {D : Type u} [Category.{v} D] (L : D ⥤ C)
    (G : C ⥤ Cat.{v, u}) :
    IsPullback (nerveMap (pre G L)) (nerveMap (forget (L ⋙ G)))
      (nerveMap (forget G)) (nerveMap L) := by
  apply IsPullback.of_forall_isPullback_app
  intro n
  refine (Limits.Types.isPullback_iff _ _ _ _).2 ⟨rfl, ?_, ?_⟩
  · exact fun _ _ h ↦ functor_ext_of_pre L h.2 h.1
  · intro S T h
    change S ⋙ forget G = T ⋙ L at h
    refine ⟨liftFunctor (T ⋙ L) S h ⋙ pre (L ⋙ G) T, ?_, ?_⟩
    · exact liftFunctor_comp_pre (T ⋙ L) S h
    · exact congrArg (· ⋙ T) (liftFunctor_comp_forget (T ⋙ L) S h)

/-- The diagram value includes into the strict fiber of the projection. -/
def toFiber (F : C ⥤ Cat.{w, z}) (c : C) : F.obj c ⥤ (forget F).Fiber c :=
  Fiber.inducedFunctor (F := ι F c) (p := forget F) (S := c) rfl

/-- Each diagram value is isomorphic as a category to the corresponding strict fiber. -/
instance isIso_toFiber (F : C ⥤ Cat.{w, z}) (c : C) : (toFiber F c).IsIso where
  faithful := Functor.Faithful.of_comp_iso
    (F := toFiber F c) (G := Fiber.fiberInclusion) (Iso.refl (ι F c))
  full := by
    constructor
    intro x y g
    have hg : (Fiber.fiberInclusion.map g).base = 𝟙 c :=
      (@IsHomLift.eq_of_isHomLift _ _ _ _ (forget F) _ _ _ _ g.property).symm
    obtain ⟨f, hf⟩ := (exists_ι_map_iff (F := F) (c := c) (x := x) (y := y) _).2 hg
    exact ⟨f, Fiber.hom_ext hf⟩
  bijective_obj := by
    constructor
    · intro x y h
      have he : (Grothendieck.mk c x : Grothendieck F) = ⟨c, y⟩ :=
        congrArg Fiber.fiberInclusion.obj h
      injection he
    · rintro ⟨⟨d, y⟩, h⟩
      change d = c at h
      subst d
      exact ⟨y, rfl⟩

/-- The simplicial fiber of the total nerve over a vertex is the nerve of the corresponding
category in the diagram. -/
noncomputable def nerveFiberIso (G : C ⥤ Cat.{v, u}) (c : C) :
    nerve (G.obj c) ≅ SSet.fiber (nerveMap (forget G)) (nerveEquiv.symm c) :=
  let e := (toFiber G c).asIsomorphism
  { hom := nerveMap e.functor
    inv := nerveMap e.inverse
    hom_inv_id := congrArg nerveMap e.unit_eq.symm
    inv_hom_id := congrArg nerveMap e.counit_eq } ≪≫ nerve.fiberIso (forget G) c

/-- The fiber identification commutes with the inclusion into the total nerve. -/
@[reassoc (attr := simp)]
lemma nerveFiberIso_hom_ι (G : C ⥤ Cat.{v, u}) (c : C) :
    (nerveFiberIso G c).hom ≫ (SSet.fiber (nerveMap (forget G)) (nerveEquiv.symm c)).ι =
      nerveMap (ι G c) := by
  rw [nerveFiberIso, Iso.trans_hom, Category.assoc, nerve.fiberIso_hom_ι]
  rfl

end CategoryTheory.Grothendieck
