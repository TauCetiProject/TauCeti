/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.DetGraded
public import TauCeti.CategoryTheory.Monoidal.Functor.LiftFaithful
import TauCeti.Algebra.TemperleyLieb.Category.Generation
import TauCeti.CategoryTheory.Linear.LinearFunctor

/-!
# Lifting functors to the determinant-graded Temperley–Lieb category

Let `G : TLCat R δ ⥤ D` be a monoidal `R`-linear functor and let `W : A ⥤ D` be a faithful monoidal
`R`-linear functor. We construct a monoidal functor `TLDetCat R δ ⥤ A` over `G` from the following
data: an object `O X` of `A` for each object `X = (n, a)`, with an isomorphism `W (O X) ≅ G n`,
isomorphisms `𝟙_ A ≅ O (𝟙_)` and `O X ⊗ O Y ≅ O (X ⊗ Y)` compatible with those of `G`, and
morphisms of `A` over the values of `G` on the cap and the cup, in every degree. No relation between
the last morphisms has to be checked, because `W` is faithful.

## Main declarations

* `TauCeti.TLDetCat.LiftData`: the data.
* `TauCeti.TLDetCat.LiftData.functor`: the functor, with its values on the cap and the cup
  (`functor_map_cap`, `functor_map_cup`) and its structure morphisms (`functor_ε`, `functor_μ`).
* `TauCeti.TLDetCat.LiftData.functorCompIso`: the functor followed by `W` is monoidally isomorphic
  to the forgetful functor followed by `G`.
* `TauCeti.TLDetCat.LiftData.full_functor`: a criterion for the functor to be full.

The example in mind is the restriction `W` from the representations of `GL₂` to those of `SL₂`,
where `O (n, a)` is `V^⊗n ⊗ det ^ a`.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.TLDetCat

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

universe u

variable {R : Type u} [CommRing R] {δ : R} {A D : Type*} [Category* A] [Category* D]
  [MonoidalCategory A] [MonoidalCategory D]

/-- The unit comparison of the forgetful functor is an identity. -/
theorem ε_forget : ε (forget R δ) = 𝟙 (𝟙_ (TLCat R δ)) := by
  rw [Functor.LaxMonoidal.comp_ε, HomogeneousObject.forget_ε]
  exact (Category.id_comp _).trans ((HomogeneousObject.forget _ ℤ).map_id _)

/-- The tensor comparison of the forgetful functor is an identity. -/
theorem μ_forget (X Y : TLDetCat R δ) :
    μ (forget R δ) X Y = 𝟙 ((forget R δ).obj X ⊗ (forget R δ).obj Y) := by
  rw [Functor.LaxMonoidal.comp_μ, HomogeneousObject.forget_μ]
  exact (Category.id_comp _).trans ((HomogeneousObject.forget _ ℤ).map_id _)

private theorem δ_forget (X Y : TLDetCat R δ) :
    Functor.OplaxMonoidal.δ (forget R δ) X Y = 𝟙 ((forget R δ).obj X ⊗ (forget R δ).obj Y) :=
  (Category.id_comp _).symm.trans <| (congrArg (· ≫ _) (μ_forget X Y).symm).trans <|
    Functor.Monoidal.μ_δ (forget R δ) X Y

/-- The unit comparison of `G` precomposed with the forgetful functor is that of `G`. -/
theorem ε_forget_comp (G : TLCat R δ ⥤ D) [G.Monoidal] : ε (forget R δ ⋙ G) = ε G := by
  rw [Functor.LaxMonoidal.comp_ε]
  -- The unit comparison of the forgetful functor is an identity.
  exact (congrArg (ε G ≫ ·) ((congrArg G.map ε_forget).trans (G.map_id _))).trans
    (Category.comp_id _)

/-- The tensor comparison of `G` precomposed with the forgetful functor is that of `G`. -/
theorem μ_forget_comp (G : TLCat R δ ⥤ D) [G.Monoidal] (X Y : TLDetCat R δ) :
    μ (forget R δ ⋙ G) X Y = μ G ((forget R δ).obj X) ((forget R δ).obj Y) := by
  rw [Functor.LaxMonoidal.comp_μ]
  -- The tensor comparison of the forgetful functor is an identity.
  exact (congrArg (μ G _ _ ≫ ·) ((congrArg G.map (μ_forget X Y)).trans (G.map_id _))).trans
    (Category.comp_id _)

/-- The inverse tensor comparison of `G` precomposed with the forgetful functor is that of `G`. -/
theorem δ_forget_comp (G : TLCat R δ ⥤ D) [G.Monoidal] (X Y : TLDetCat R δ) :
    Functor.OplaxMonoidal.δ (forget R δ ⋙ G) X Y =
      Functor.OplaxMonoidal.δ G ((forget R δ).obj X) ((forget R δ).obj Y) := by
  rw [Functor.OplaxMonoidal.comp_δ]
  -- The inverse tensor comparison of the forgetful functor is an identity.
  exact (congrArg (· ≫ Functor.OplaxMonoidal.δ G _ _)
    ((congrArg G.map (δ_forget X Y)).trans (G.map_id _))).trans (Category.id_comp _)

variable (R δ) in
/-- Data for a monoidal functor from `TLDetCat R δ` to `A` over a monoidal functor
`G : TLCat R δ ⥤ D`, along a functor `W : A ⥤ D`. -/
structure LiftData (G : TLCat R δ ⥤ D) [G.Monoidal] (W : A ⥤ D) [W.Monoidal] where
  /-- The value on objects. -/
  obj : TLDetCat R δ → A
  /-- The value on objects lies over the value of `G`. -/
  iso (X : TLDetCat R δ) : W.obj (obj X) ≅ G.obj ((forget R δ).obj X)
  /-- The unit comparison. -/
  unitIso : 𝟙_ A ≅ obj (𝟙_ (TLDetCat R δ))
  /-- The tensor comparison. -/
  tensorIso (X Y : TLDetCat R δ) : obj X ⊗ obj Y ≅ obj (X ⊗ Y)
  /-- The unit comparison lies over that of `G`. -/
  unitIso_comp : ε W ≫ W.map unitIso.hom ≫ (iso _).hom = ε (forget R δ ⋙ G)
  /-- The tensor comparison lies over that of `G`. -/
  tensorIso_comp (X Y : TLDetCat R δ) : μ W _ _ ≫ W.map (tensorIso X Y).hom ≫ (iso (X ⊗ Y)).hom =
    ((iso X).hom ⊗ₘ (iso Y).hom) ≫ μ (forget R δ ⋙ G) X Y
  /-- The value on the cap. -/
  cap (a : ℤ) : obj (mk 2 a) ⟶ obj (mk 0 (a + 1))
  /-- The value on the cup. -/
  cup (a : ℤ) : obj (mk 0 (a + 1)) ⟶ obj (mk 2 a)
  /-- The value on the cap lies over that of `G`. -/
  map_cap (a : ℤ) : W.map (cap a) = (iso _).hom ≫ G.map TLCat.cap ≫ (iso _).inv
  /-- The value on the cup lies over that of `G`. -/
  map_cup (a : ℤ) : W.map (cup a) = (iso _).hom ≫ G.map TLCat.cup ≫ (iso _).inv

namespace LiftData

variable {G : TLCat R δ ⥤ D} [G.Monoidal] {W : A ⥤ D} [W.Monoidal] (L : LiftData R δ G W)

/-- A morphism `f` lifts between `X` and `Y` if its value under `G` comes from `A`. -/
private def Lifts (X Y : TLDetCat R δ) (f : (forget R δ).obj X ⟶ (forget R δ).obj Y) : Prop :=
  ∃ g : L.obj X ⟶ L.obj Y, W.map g = (L.iso X).hom ≫ G.map f ≫ (L.iso Y).inv

variable {L}

private theorem Lifts.comp {X Y Z : TLDetCat R δ}
    {f : (forget R δ).obj X ⟶ (forget R δ).obj Y} {g : (forget R δ).obj Y ⟶ (forget R δ).obj Z}
    (hf : L.Lifts X Y f) (hg : L.Lifts Y Z g) : L.Lifts X Z (f ≫ g) := by
  obtain ⟨f', hf⟩ := hf
  obtain ⟨g', hg⟩ := hg
  exact ⟨f' ≫ g', by simp [hf, hg]⟩

private theorem Lifts.of_eq_right {X Y Y' : TLDetCat R δ} (h : Y = Y')
    {f : (forget R δ).obj X ⟶ (forget R δ).obj Y'} (hf : L.Lifts X Y' f) :
    L.Lifts X Y (f ≫ (forget R δ).map (eqToHom h.symm)) := by
  subst h
  simpa using hf

private theorem Lifts.of_eq_left {X X' Y : TLDetCat R δ} (h : X = X')
    {f : (forget R δ).obj X' ⟶ (forget R δ).obj Y} (hf : L.Lifts X' Y f) :
    L.Lifts X Y ((forget R δ).map (eqToHom h) ≫ f) := by
  subst h
  simpa using hf

/-- Objects with the same number of strands and the same degree: the identification of objects of
`TLDetCat R δ` is the identity on strands. -/
private theorem forget_map_eqToHom {x : TLCat R δ} {d d' : ℤ} (h : d = d')
    (hd : isDetGraded R δ ⟨x, d⟩) (hd' : isDetGraded R δ ⟨x, d'⟩) :
    (forget R δ).map (eqToHom (X := ⟨⟨x, d⟩, hd⟩) (Y := ⟨⟨x, d'⟩, hd'⟩) (by subst h; rfl)) =
      𝟙 x := by
  subst h
  exact (forget R δ).map_id _

/-- The tensor comparison, as a formula for the image under `W`. -/
private theorem map_tensorIso_hom (X Y : TLDetCat R δ) :
    W.map (L.tensorIso X Y).hom = Functor.OplaxMonoidal.δ W _ _ ≫ ((L.iso X).hom ⊗ₘ (L.iso Y).hom) ≫
      μ (forget R δ ⋙ G) X Y ≫ (L.iso (X ⊗ Y)).inv := by
  rw [← reassoc_of% L.tensorIso_comp X Y]
  simp

private theorem map_tensorIso_inv (X Y : TLDetCat R δ) :
    W.map (L.tensorIso X Y).inv = (L.iso (X ⊗ Y)).hom ≫
      Functor.OplaxMonoidal.δ (forget R δ ⋙ G) X Y ≫
        ((L.iso X).inv ⊗ₘ (L.iso Y).inv) ≫ μ W _ _ := by
  rw [← cancel_epi (W.map (L.tensorIso X Y).hom), ← W.map_comp, Iso.hom_inv_id, W.map_id,
    map_tensorIso_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Functor.Monoidal.μ_δ_assoc,
    tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, id_tensorHom_id, Category.id_comp,
    Functor.Monoidal.δ_μ]

private theorem Lifts.whiskerLeft (Z : TLDetCat R δ) {X Y : TLDetCat R δ}
    {f : (forget R δ).obj X ⟶ (forget R δ).obj Y} (hf : L.Lifts X Y f) :
    L.Lifts (Z ⊗ X) (Z ⊗ Y) ((forget R δ).obj Z ◁ f) := by
  obtain ⟨g, hg⟩ := hf
  refine ⟨(L.tensorIso Z X).inv ≫ L.obj Z ◁ g ≫ (L.tensorIso Z Y).hom, ?_⟩
  rw [W.map_comp, W.map_comp, map_tensorIso_inv, map_tensorIso_hom,
    Functor.Monoidal.map_whiskerLeft, hg, Functor.Monoidal.map_whiskerLeft G, μ_forget_comp,
    δ_forget_comp]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
  congr 2
  simp only [← Category.assoc]
  congr 2
  simp only [Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Iso.inv_hom_id,
    Category.comp_id, Iso.inv_hom_id_assoc]
  -- `(forget R δ ⋙ G).obj Z` is `G.obj ((forget R δ).obj Z)`.
  rfl

private theorem Lifts.whiskerRight {X Y : TLDetCat R δ}
    {f : (forget R δ).obj X ⟶ (forget R δ).obj Y} (hf : L.Lifts X Y f) (Z : TLDetCat R δ) :
    L.Lifts (X ⊗ Z) (Y ⊗ Z) (f ▷ (forget R δ).obj Z) := by
  obtain ⟨g, hg⟩ := hf
  refine ⟨(L.tensorIso X Z).inv ≫ g ▷ L.obj Z ≫ (L.tensorIso Y Z).hom, ?_⟩
  rw [W.map_comp, W.map_comp, map_tensorIso_inv, map_tensorIso_hom,
    Functor.Monoidal.map_whiskerRight, hg, Functor.Monoidal.map_whiskerRight G, μ_forget_comp,
    δ_forget_comp]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
  congr 2
  simp only [← Category.assoc]
  congr 2
  simp only [Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Iso.inv_hom_id,
    Category.comp_id, Iso.inv_hom_id_assoc]
  -- `(forget R δ ⋙ G).obj Z` is `G.obj ((forget R δ).obj Z)`.
  rfl

variable (L) in
/-- The cup lifts between objects of the same degree. -/
private theorem lifts_cup {d : ℤ} (hx : isDetGraded R δ ⟨TLCat.of 0, d⟩)
    (hy : isDetGraded R δ ⟨TLCat.of 2, d⟩) :
    L.Lifts ⟨⟨TLCat.of 0, d⟩, hx⟩ ⟨⟨TLCat.of 2, d⟩, hy⟩ TLCat.cup := by
  obtain ⟨a, rfl⟩ : ∃ a, d = (0 : ℕ) + 2 * (a + 1) := by
    obtain ⟨b, hb⟩ := isDetGraded_iff.mp hx
    exact ⟨b - 1, by simp at hb ⊢; omega⟩
  have h : (⟨⟨TLCat.of 2, (0 : ℕ) + 2 * (a + 1)⟩, hy⟩ : TLDetCat R δ) = TLDetCat.mk 2 a :=
    ObjectProperty.FullSubcategory.ext (HomogeneousObject.ext rfl
      (by simp only [mk_obj_deg]; push_cast; ring))
  -- Both sides are the cup: the identification `h` changes only the expression for the degree.
  have := Lifts.of_eq_right h (L := L) (X := TLDetCat.mk 0 (a + 1)) ⟨L.cup a, L.map_cup a⟩
  have e : (TLCat.cup : TLCat.of 0 ⟶ TLCat.of 2) ≫
      (forget R δ).map (eqToHom h.symm) = TLCat.cup :=
    (congrArg (TLCat.cup ≫ ·) (forget_map_eqToHom (by push_cast; ring) _ _)).trans
      (Category.comp_id _)
  exact Eq.mp (congrArg (L.Lifts (TLDetCat.mk 0 (a + 1)) ⟨⟨TLCat.of 2, _⟩, hy⟩) e) this

variable (L) in
/-- The cap lifts between objects of the same degree. -/
private theorem lifts_cap {d : ℤ} (hx : isDetGraded R δ ⟨TLCat.of 2, d⟩)
    (hy : isDetGraded R δ ⟨TLCat.of 0, d⟩) :
    L.Lifts ⟨⟨TLCat.of 2, d⟩, hx⟩ ⟨⟨TLCat.of 0, d⟩, hy⟩ TLCat.cap := by
  obtain ⟨a, rfl⟩ : ∃ a, d = (0 : ℕ) + 2 * (a + 1) := by
    obtain ⟨b, hb⟩ := isDetGraded_iff.mp hy
    exact ⟨b - 1, by simp at hb ⊢; omega⟩
  have h : (⟨⟨TLCat.of 2, (0 : ℕ) + 2 * (a + 1)⟩, hx⟩ : TLDetCat R δ) = TLDetCat.mk 2 a :=
    ObjectProperty.FullSubcategory.ext (HomogeneousObject.ext rfl
      (by simp only [mk_obj_deg]; push_cast; ring))
  -- Both sides are the cap: the identification `h` changes only the expression for the degree.
  have := Lifts.of_eq_left h (L := L) (Y := TLDetCat.mk 0 (a + 1)) ⟨L.cap a, L.map_cap a⟩
  have e : (forget R δ).map (eqToHom h) ≫ (TLCat.cap : TLCat.of 2 ⟶ TLCat.of 0) = TLCat.cap :=
    (congrArg (· ≫ TLCat.cap) (forget_map_eqToHom (by push_cast; ring) _ _)).trans
      (Category.id_comp _)
  exact Eq.mp (congrArg (L.Lifts ⟨⟨TLCat.of 2, _⟩, hx⟩ (TLDetCat.mk 0 (a + 1))) e) this

variable [Preadditive A] [Preadditive D] [Linear R A] [Linear R D] [G.Additive] [G.Linear R]
  [W.Additive] [W.Linear R] (L)

/-- Every morphism of `TLCat R δ` lifts between objects of the same degree over its source and
target. -/
private theorem lifts {x y : TLCat R δ} (f : x ⟶ y) : ∀ (d : ℤ) (hx : isDetGraded R δ ⟨x, d⟩)
    (hy : isDetGraded R δ ⟨y, d⟩), L.Lifts ⟨⟨x, d⟩, hx⟩ ⟨⟨y, d⟩, hy⟩ f := by
  induction f using TLCat.tensor_induction with
  | id x => exact fun d hx _ => ⟨𝟙 _, by simp⟩
  | cup => exact fun d hx hy => L.lifts_cup hx hy
  | cap => exact fun d hx hy => L.lifts_cap hx hy
  | @comp x y z f g hf hg =>
    intro d hx hz
    by_cases h : Even (x.as + y.as)
    · have hy : isDetGraded R δ ⟨y, d⟩ := by
        rw [isDetGraded_iff] at hx hz ⊢
        grind
      exact (hf d hx hy).comp (hg d hy hz)
    · exact ⟨0, by simp [TLCat.hom_eq_zero_of_not_even h f]⟩
  | zero x y => exact fun d _ _ => ⟨0, by simp⟩
  | add f g hf hg =>
    intro d hx hy
    obtain ⟨f', hf⟩ := hf d hx hy
    obtain ⟨g', hg⟩ := hg d hx hy
    exact ⟨f' + g', by simp [hf, hg]⟩
  | smul r f hf =>
    intro d hx hy
    obtain ⟨f', hf⟩ := hf d hx hy
    exact ⟨r • f', by simp [hf]⟩
  | whiskerLeft z f hf =>
    intro d hx hy
    obtain ⟨d, rfl⟩ : ∃ c, d = (z.as : ℤ) + c := ⟨d - z.as, by ring⟩
    exact Lifts.whiskerLeft ⟨⟨z, z.as⟩, by simp⟩
      (hf d (by simpa [add_sub_add_left_eq_sub] using hx) (by simpa using hy))
  | whiskerRight f z hf =>
    intro d hx hy
    obtain ⟨d, rfl⟩ : ∃ c, d = c + (z.as : ℤ) := ⟨d - z.as, by ring⟩
    exact Lifts.whiskerRight (hf d (by simpa using hx) (by simpa using hy))
      ⟨⟨z, z.as⟩, by simp⟩

/-- The image under `G` of a morphism of `TLDetCat R δ` comes from `A`, up to the comparison
isomorphisms. -/
theorem exists_map_eq {X Y : TLDetCat R δ} (f : X ⟶ Y) :
    ∃ g : L.obj X ⟶ L.obj Y,
      W.map g = (L.iso X).hom ≫ (forget R δ ⋙ G).map f ≫ (L.iso Y).inv := by
  by_cases h : X.obj.deg = Y.obj.deg
  · obtain ⟨⟨x, d⟩, hx⟩ := X
    obtain ⟨⟨y, _⟩, hy⟩ := Y
    obtain rfl : d = _ := h
    exact L.lifts f.hom.hom d hx hy
  · have hf : (forget R δ).map f = 0 := f.hom.hom_eq_zero h
    have hG : (forget R δ ⋙ G).map f = 0 := (congrArg G.map hf).trans (G.map_zero _ _)
    exact ⟨0, by rw [hG, W.map_zero, Limits.zero_comp, Limits.comp_zero]⟩

variable [W.Faithful]

/-- **The functor from the determinant-graded Temperley–Lieb category given by lifting data.** The
definition is exposed because the types of `functor_map_cap`, `functor_μ` and similar statements use
that its value at `X` is `L.obj X`. -/
@[expose]
noncomputable def functor : TLDetCat R δ ⥤ A where
  obj := L.obj
  map f := (L.exists_map_eq f).choose
  map_id X := W.map_injective <| by
    rw [(L.exists_map_eq _).choose_spec]
    simp
  map_comp f g := W.map_injective <| by
    rw [W.map_comp, (L.exists_map_eq _).choose_spec, (L.exists_map_eq f).choose_spec,
      (L.exists_map_eq g).choose_spec, (forget R δ ⋙ G).map_comp]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]

@[simp]
theorem functor_obj (X : TLDetCat R δ) : L.functor.obj X = L.obj X := (rfl)

/-- The image under `W` of a value of the functor. This determines the value, as `W` is faithful. -/
theorem map_functor_map {X Y : TLDetCat R δ} (f : X ⟶ Y) :
    W.map (L.functor.map f) = (L.iso X).hom ≫ G.map ((forget R δ).map f) ≫ (L.iso Y).inv :=
  (L.exists_map_eq f).choose_spec

/-- The value of the functor on the cap is the given one. -/
@[simp]
theorem functor_map_cap (a : ℤ) : L.functor.map (TLDetCat.cap a) = L.cap a :=
  W.map_injective <| (L.map_functor_map (TLDetCat.cap a)).trans <|
    (congrArg (fun t => (L.iso (TLDetCat.mk 2 a)).hom ≫ G.map t ≫
      (L.iso (TLDetCat.mk 0 (a + 1))).inv)
      (cap_hom_hom a)).trans (L.map_cap a).symm

/-- The value of the functor on the cup is the given one. -/
@[simp]
theorem functor_map_cup (a : ℤ) : L.functor.map (TLDetCat.cup a) = L.cup a :=
  W.map_injective <| (L.map_functor_map (TLDetCat.cup a)).trans <|
    (congrArg (fun t => (L.iso (TLDetCat.mk 0 (a + 1))).hom ≫ G.map t ≫
      (L.iso (TLDetCat.mk 2 a)).inv)
      (cup_hom_hom a)).trans (L.map_cup a).symm

/-- The functor given by lifting data lies over `G`. -/
noncomputable def functorCompIso : L.functor ⋙ W ≅ forget R δ ⋙ G :=
  NatIso.ofComponents L.iso fun {X Y} f =>
    (congrArg (· ≫ (L.iso Y).hom) (L.map_functor_map f)).trans <|
      (Category.assoc _ _ _).trans <| congrArg ((L.iso X).hom ≫ ·) <|
        (Category.assoc _ _ _).trans <|
          (congrArg (G.map _ ≫ ·) (L.iso Y).inv_hom_id).trans (Category.comp_id _)

@[simp]
theorem functorCompIso_hom_app (X : TLDetCat R δ) :
    L.functorCompIso.hom.app X = (L.iso X).hom := (rfl)

@[simp]
theorem functorCompIso_inv_app (X : TLDetCat R δ) :
    L.functorCompIso.inv.app X = (L.iso X).inv := (rfl)

private noncomputable def coreMonoidal : L.functor.CoreMonoidal :=
  Functor.CoreMonoidal.ofFaithful L.functorCompIso L.unitIso L.tensorIso L.unitIso_comp
    L.tensorIso_comp

/-- The functor given by lifting data is monoidal, with the comparisons `L.unitIso` and
`L.tensorIso`. -/
@[no_expose]
noncomputable instance : L.functor.Monoidal :=
  L.coreMonoidal.toMonoidal

@[simp]
theorem functor_ε : ε L.functor = L.unitIso.hom :=
  (Functor.CoreMonoidal.toLaxMonoidal_ε L.coreMonoidal).trans <|
    congrArg Iso.hom (Functor.CoreMonoidal.ofFaithful_εIso L.functorCompIso L.unitIso L.tensorIso
      L.unitIso_comp L.tensorIso_comp)

@[simp]
theorem functor_μ (X Y : TLDetCat R δ) : μ L.functor X Y = (L.tensorIso X Y).hom :=
  (Functor.CoreMonoidal.toLaxMonoidal_μ L.coreMonoidal X Y).trans <|
    congrArg Iso.hom (Functor.CoreMonoidal.ofFaithful_μIso L.functorCompIso L.unitIso L.tensorIso
      L.unitIso_comp L.tensorIso_comp X Y)

/-- The isomorphism `functorCompIso` is monoidal. -/
instance : NatTrans.IsMonoidal L.functorCompIso.hom :=
  Functor.CoreMonoidal.isMonoidal_ofFaithful L.functorCompIso L.unitIso L.tensorIso L.unitIso_comp
    L.tensorIso_comp

instance : L.functor.Additive :=
  have := Functor.additive_of_iso L.functorCompIso.symm
  Functor.additive_of_comp_faithful _ W

instance : L.functor.Linear R :=
  have := Functor.additive_of_iso L.functorCompIso.symm
  have := Functor.linear_of_iso R L.functorCompIso.symm
  Functor.linear_of_comp_faithful R _ W

/-- The functor given by lifting data is faithful if `G` is. -/
instance [G.Faithful] : L.functor.Faithful :=
  have := Functor.Faithful.of_iso L.functorCompIso.symm
  Functor.Faithful.of_comp _ W

/-- The functor given by lifting data is full if `G` is full and `A` has no nonzero morphisms
between values at objects of different degrees. -/
theorem full_functor [G.Full]
    (h : ∀ X Y : TLDetCat R δ, X.obj.deg ≠ Y.obj.deg → ∀ g : L.obj X ⟶ L.obj Y, g = 0) :
    L.functor.Full where
  map_surjective {X Y} (g : L.obj X ⟶ L.obj Y) := by
    by_cases hd : X.obj.deg = Y.obj.deg
    · obtain ⟨f, hf⟩ := G.map_surjective ((L.iso X).inv ≫ W.map g ≫ (L.iso Y).hom)
      refine ⟨ObjectProperty.homMk (HomogeneousObject.homMk f hd),
        W.map_injective (X := L.obj X) (Y := L.obj Y) ?_⟩
      refine (L.map_functor_map _).trans ?_
      refine (congrArg (fun t => (L.iso X).hom ≫ t ≫ (L.iso Y).inv) hf).trans ?_
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
    · refine ⟨0, W.map_injective (X := L.obj X) (Y := L.obj Y)
        ((L.map_functor_map _).trans ?_)⟩
      rw [h X Y hd g, Functor.map_zero, G.map_zero, W.map_zero, Limits.zero_comp,
        Limits.comp_zero]

end LiftData

end TauCeti.TLDetCat
