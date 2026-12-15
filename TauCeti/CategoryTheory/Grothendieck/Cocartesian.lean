/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.IsoCat
public import TauCeti.CategoryTheory.FiberedCategory.Fiber
public import TauCeti.CategoryTheory.Grothendieck.Basic

/-!
# Fibers and cocartesian morphisms of a Grothendieck construction

For a diagram of categories each value is isomorphic to the strict fiber of the
projection. The inclusion of the fiber reflects isomorphisms. Transport supplies
strongly cocartesian lifts, and a morphism is strongly cocartesian exactly when
its component in the target fiber is an isomorphism.

## References

* J. Lurie, *Kerodon*, [§5.6.1](https://kerodon.net/tag/01R1), Remark 5.6.1.13,
  Proposition 5.6.1.16 and Corollary 5.6.1.17.
-/

public section

open CategoryTheory.Functor

namespace CategoryTheory.Grothendieck

universe v u w z

variable {C : Type u} [Category.{v} C] {F : C ⥤ Cat.{w, z}}

/-- The base of an arrow lifting a given morphism is that morphism. -/
lemma base_eq_of_isHomLift {X Y : Grothendieck F} {f : X.base ⟶ Y.base} {φ : X ⟶ Y}
    (h : (forget F).IsHomLift f φ) : φ.base = f :=
  (@IsHomLift.eq_of_isHomLift _ _ _ _ (forget F) X Y f φ h).symm

private lemma cast_cycle {D : Type*} [Category* D] {a b c d : D}
    (h : a = b) (k : b = c) (e : c = a) (f : a ⟶ d) :
    eqToHom h ≫ eqToHom k ≫ eqToHom e ≫ f = f := by
  rw [eqToHom_comp_iff, eqToHom_trans_assoc]

/-- The arrows in the image of the fiber inclusion are precisely those over the identity. -/
theorem exists_ι_map_iff {c : C} {x y : F.obj c}
    (f : (ι F c).obj x ⟶ (ι F c).obj y) :
    (∃ g : x ⟶ y, (ι F c).map g = f) ↔ f.base = 𝟙 c := by
  refine ⟨by rintro ⟨g, rfl⟩; rfl, fun h ↦ ?_⟩
  let e : (F.map f.base).toFunctor.obj x = x := by
    -- The base of an object included from the fiber over c is definitionally c.
    change (F.map (show c ⟶ c from f.base)).toFunctor.obj x = x
    rw [h, F.map_id]; rfl
  refine ⟨eqToHom e.symm ≫ f.fiber, Grothendieck.ext _ _ h.symm ?_⟩
  dsimp only [ι]
  -- The source of the cast from `ext` uses the base of the included map and the fiber
  -- of the included object. These reduce to `𝟙 c` and `x` in the cast from `ι.map`.
  exact cast_cycle _ _ e.symm f.fiber

/-- The diagram value includes into the strict fiber of the projection. -/
abbrev toFiber (F : C ⥤ Cat.{w, z}) (c : C) : F.obj c ⥤ (forget F).Fiber c :=
  Fiber.inducedFunctor (F := ι F c) (p := forget F) (S := c) rfl

/-- Forgetting the strict fiber condition recovers the original inclusion. -/
@[simp]
lemma toFiber_comp_fiberInclusion (F : C ⥤ Cat.{w, z}) (c : C) :
    toFiber F c ⋙ Fiber.fiberInclusion = ι F c :=
  Fiber.inducedFunctor_comp _

/-- An object included into the strict fiber has the expected underlying object. -/
@[simp]
lemma fiberInclusion_obj_toFiber {c : C} (x : F.obj c) :
    Fiber.fiberInclusion.obj ((toFiber F c).obj x) = (ι F c).obj x :=
  Fiber.inducedFunctor_comp_obj _ _

/-- On morphisms the strict fiber inclusion recovers the vertical map. -/
@[simp]
lemma fiberInclusion_map_toFiber {c : C} {x y : F.obj c} (f : x ⟶ y) :
    Fiber.fiberInclusion.map ((toFiber F c).map f) = (ι F c).map f :=
  Fiber.inducedFunctor_comp_map (F := ι F c) (p := forget F) (S := c) rfl f

/-- Each diagram value is isomorphic as a category to the corresponding strict fiber. -/
instance isIso_toFiber (F : C ⥤ Cat.{w, z}) (c : C) : (toFiber F c).IsIso where
  faithful := Functor.Faithful.of_comp_eq (toFiber_comp_fiberInclusion F c)
  full := by
    constructor
    intro x y g
    have hg : (Fiber.fiberInclusion.map g).base = 𝟙 c :=
      base_eq_of_isHomLift (φ := Fiber.fiberInclusion.map g) g.property
    obtain ⟨f, hf⟩ := (exists_ι_map_iff (F := F) (c := c) (x := x) (y := y) _).2 hg
    exact ⟨f, Fiber.hom_ext hf⟩
  bijective_obj := by
    constructor
    · intro x y h
      have he : (Grothendieck.mk c x : Grothendieck F) = ⟨c, y⟩ :=
        congrArg Fiber.fiberInclusion.obj h
      injection he
    · rintro ⟨⟨d, y⟩, h⟩
      -- Evaluating the projection at the pair (d, y) returns its first coordinate.
      change d = c at h
      subst d
      exact ⟨y, rfl⟩

/-- Although it need not be full, the inclusion of a fiber reflects isomorphisms. -/
instance reflectsIsomorphisms_ι (F : C ⥤ Cat.{w, z}) (c : C) :
    (ι F c).ReflectsIsomorphisms := by
  rw [← toFiber_comp_fiberInclusion]
  infer_instance

/-- Precomposing with transport only changes the source of the fiber map by
the canonical identification for a composite. -/
lemma toTransport_comp_fiber {X Z : Grothendieck F} {c : C} (f : X.base ⟶ c)
    (k : X.transport f ⟶ Z) :
    (X.toTransport f ≫ k).fiber = eqToHom (by
      simp only [comp_base, toTransport_base, transport_fiber]
      exact congrArg (fun m ↦ (Cat.Hom.toFunctor m).obj X.fiber) (F.map_comp f k.base)) ≫
        k.fiber := by
  rw [comp_fiber, toTransport_fiber]
  -- The source of `k.base` is `(X.transport f).base`. Only after reducing it to `c` and
  -- the transported fiber to `(F.map f).toFunctor.obj X.fiber` does `map_id` match.
  erw [Functor.map_id, Category.id_comp]
  rfl

/-- Transport along a base arrow has the universal property of a coCartesian lift. -/
instance isStronglyCocartesian_toTransport (X : Grothendieck F) {c : C} (f : X.base ⟶ c) :
    (forget F).IsStronglyCocartesian f (X.toTransport f) where
  toIsHomLift := IsHomLift.map (forget F) (X.toTransport f)
  universal_property' {Z} g h hh := by
    have he : f ≫ g = h.base := (base_eq_of_isHomLift hh).symm
    let e : (F.map g).toFunctor.obj (X.transport f).fiber =
        (F.map h.base).toFunctor.obj X.fiber := by
      -- The transported object has fiber (F.map f).obj X.fiber.
      rw [← he]
      exact congrArg (fun m ↦ (Cat.Hom.toFunctor m).obj X.fiber) (F.map_comp f g).symm
    let l : X.transport f ⟶ Z := ⟨g, eqToHom e ≫ h.fiber⟩
    refine ⟨l, ⟨IsHomLift.map (forget F) l, Grothendieck.ext _ _ he ?_⟩, ?_⟩
    · rw [toTransport_comp_fiber]
      dsimp only [l]
      -- The middle objects of the casts use `(X.transport f).fiber` in `e` and
      -- `(F.map f).toFunctor.obj X.fiber` in the composite. They agree by reduction.
      exact cast_cycle _ _ e h.fiber
    · rintro k ⟨hk, hcomp⟩
      have hk' : g = k.base := (base_eq_of_isHomLift hk).symm
      refine Grothendieck.ext _ _ hk'.symm ?_
      have hc := Grothendieck.congr hcomp.symm
      rw [toTransport_comp_fiber] at hc
      dsimp only [l]
      -- In `hc` the base of the composite uses `(X.toTransport f).base` and
      -- `(X.transport f).base`. Matching the casts in `e` reduces these to `f` and `c`.
      erw [hc, eqToHom_trans_assoc, eqToHom_trans_assoc]

/-- The projection detects coCartesian arrows by the isomorphism condition in the target
fiber. No groupoid hypothesis on the fibers is needed. -/
theorem isStronglyCocartesian_iff_isIso_fiber {X Y : Grothendieck F} (f : X ⟶ Y) :
    (forget F).IsStronglyCocartesian f.base f ↔ IsIso f.fiber := by
  let v : X.transport f.base ⟶ Y := (ι F Y.base).map f.fiber
  have hv : (forget F).IsHomLift (𝟙 Y.base) v := IsHomLift.map (forget F) v
  have eq : X.toTransport f.base ≫ v = f := ιNatTrans_app_comp_ι_map f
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

end CategoryTheory.Grothendieck
