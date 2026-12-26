/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.DetGraded
public import TauCeti.CategoryTheory.Functor.LiftFaithful
public import TauCeti.CategoryTheory.Monoidal.Functor.LiftFaithful
import TauCeti.Algebra.TemperleyLieb.Category.Generation

/-!
# Lifting functors to the determinant-graded Temperley–Lieb category

Let `G : TLCat R δ ⥤ D` be a monoidal `R`-linear functor and let `W : A ⥤ D` be a faithful monoidal
`R`-linear functor. We construct a monoidal functor `TLDetCat R δ ⥤ A` over `G` from the following
data: an object `O X` of `A` for each object `X = (n, a)`, with an isomorphism `W (O X) ≅ G n`,
isomorphisms `𝟙_ A ≅ O (𝟙_)` and `O X ⊗ O Y ≅ O (X ⊗ Y)` compatible with those of `G`, and
two morphisms of `A` over the values of `G` on the cap and the cup, for the cap `(2, 0) ⟶ (0, 1)`
and the cup `(0, 1) ⟶ (2, 0)`. The values in the other degrees follow by tensoring with the powers
`(0, a)` of the determinant. No relation between the two morphisms has to be checked, because `W` is
faithful.

The step specific to this category is that every morphism of `TLDetCat R δ` has a value in `A`
(`TauCeti.TLDetCat.LiftData.exists_map_eq`). The rest is the lift of a functor and of its monoidal
structure along a faithful functor, `CategoryTheory.Functor.liftOfFaithful` and
`CategoryTheory.Functor.CoreMonoidal.ofFaithful`.

## Main declarations

* `TauCeti.TLDetCat.LiftData`: the data.
* `TauCeti.TLDetCat.LiftData.functor`: the functor, with its values on the cap and the cup
  (`functor_map_cap`, `functor_map_cup`) and its structure morphisms (`functor_ε`, `functor_μ`,
  `functor_η`, `functor_δ`).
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
  /-- The value on the cap `(2, 0) ⟶ (0, 1)`. -/
  cap : obj (mk 2 0) ⟶ obj (mk 0 1)
  /-- The value on the cup `(0, 1) ⟶ (2, 0)`. -/
  cup : obj (mk 0 1) ⟶ obj (mk 2 0)
  /-- The value on the cap lies over that of `G`. -/
  map_cap : W.map cap = (iso _).hom ≫ G.map TLCat.cap ≫ (iso _).inv
  /-- The value on the cup lies over that of `G`. -/
  map_cup : W.map cup = (iso _).hom ≫ G.map TLCat.cup ≫ (iso _).inv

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

variable (L) in
private theorem Lifts.id (X : TLDetCat R δ) : L.Lifts X X (𝟙 _) := ⟨𝟙 _, by simp⟩

/-- Morphisms that lift are closed under tensor products. -/
private theorem Lifts.tensorHom {X X' Y Y' : TLDetCat R δ}
    {f : (forget R δ).obj X ⟶ (forget R δ).obj X'} {g : (forget R δ).obj Y ⟶ (forget R δ).obj Y'}
    (hf : L.Lifts X X' f) (hg : L.Lifts Y Y' g) : L.Lifts (X ⊗ Y) (X' ⊗ Y') (f ⊗ₘ g) := by
  obtain ⟨f', hf⟩ := hf
  obtain ⟨g', hg⟩ := hg
  have hL (X Y : TLDetCat R δ) : μ W _ _ ≫ W.map (L.tensorIso X Y).hom =
      ((L.iso X).hom ⊗ₘ (L.iso Y).hom) ≫ μ G _ _ ≫ (L.iso (X ⊗ Y)).inv := by
    have hμ : μ (forget R δ ⋙ G) X Y = μ G _ _ := by simp
    rw [← hμ, ← reassoc_of% L.tensorIso_comp X Y, Iso.hom_inv_id, Category.comp_id]
  refine ⟨(L.tensorIso X Y).inv ≫ (f' ⊗ₘ g') ≫ (L.tensorIso X' Y').hom, ?_⟩
  -- Both sides agree after the tensor comparisons of `W` and `L`.
  rw [← cancel_epi (W.map (L.tensorIso X Y).hom), ← cancel_epi (μ W _ _), ← W.map_comp,
    Iso.hom_inv_id_assoc, W.map_comp, ← μ_natural_assoc, hL, reassoc_of% hL X Y, hf, hg]
  simp only [Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom_assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  rw [← tensorHom_comp_tensorHom_assoc]
  -- What remains is that the tensor comparison of `G` is natural.
  exact congrArg (_ ≫ ·) (μ_natural_assoc G f g (L.iso (X' ⊗ Y')).inv)

/-- Lifting depends on the degrees only through their values. -/
private theorem Lifts.of_deg_eq {x y : TLCat R δ} {f : x ⟶ y} {a b d : ℤ} (ha : a = d) (hb : b = d)
    {hx : isDetGraded R δ ⟨x, a⟩} {hy : isDetGraded R δ ⟨y, b⟩}
    (hf : L.Lifts ⟨⟨x, a⟩, hx⟩ ⟨⟨y, b⟩, hy⟩ f) :
    L.Lifts ⟨⟨x, d⟩, ha ▸ hx⟩ ⟨⟨y, d⟩, hb ▸ hy⟩ f := by
  subst ha hb
  exact hf

/-- A morphism that lifts in one degree lifts in every degree of the same parity: the change of the
degree is the tensor product with the identity of a power `(0, a)` of the determinant. -/
private theorem Lifts.of_deg_add {n m : ℕ} {b c : ℤ} {f : TLCat.of n ⟶ TLCat.of m}
    (hf : L.Lifts (TLDetCat.mk n b) (TLDetCat.mk m c) f) {d : ℤ} (a : ℤ)
    (hn : n + 2 * b + 2 * a = d) (hm : m + 2 * c + 2 * a = d)
    (hx : isDetGraded R δ ⟨TLCat.of n, d⟩) (hy : isDetGraded R δ ⟨TLCat.of m, d⟩) :
    L.Lifts ⟨⟨TLCat.of n, d⟩, hx⟩ ⟨⟨TLCat.of m, d⟩, hy⟩ f := by
  have key := hf.tensorHom (Lifts.id L (TLDetCat.mk 0 a))
  -- `of n ⊗ 𝟙_` is `of n` by definition, and the right unitors of `TLCat R δ` are identities.
  have hρ : f ⊗ₘ 𝟙 (𝟙_ (TLCat R δ)) = f := by
    rw [tensorHom_id, whiskerRight_id, TLCat.rightUnitor_hom, TLCat.rightUnitor_inv]
    exact (Category.id_comp _).trans (Category.comp_id _)
  have key' := (congrArg (L.Lifts _ _) hρ).mp key
  exact Lifts.of_deg_eq (by simpa using hn) (by simpa using hm) key'

/-- A degree with no strands is that of the source and the target of a cap. -/
private theorem exists_deg_eq {d : ℤ} (hd : isDetGraded R δ ⟨TLCat.of 0, d⟩) :
    ∃ a : ℤ, ((2 : ℕ) : ℤ) + 2 * 0 + 2 * a = d ∧ ((0 : ℕ) : ℤ) + 2 * 1 + 2 * a = d := by
  obtain ⟨b, hb⟩ := isDetGraded_iff.mp hd
  exact ⟨b - 1, by simp at hb ⊢; omega, by simp at hb ⊢; omega⟩

variable [Preadditive A] [Preadditive D] [Linear R A] [Linear R D] [G.Additive] [G.Linear R]
  [W.Additive] [W.Linear R] (L)

/-- Every morphism of `TLCat R δ` lifts between objects of the same degree over its source and
target. -/
private theorem lifts {x y : TLCat R δ} (f : x ⟶ y) : ∀ (d : ℤ) (hx : isDetGraded R δ ⟨x, d⟩)
    (hy : isDetGraded R δ ⟨y, d⟩), L.Lifts ⟨⟨x, d⟩, hx⟩ ⟨⟨y, d⟩, hy⟩ f := by
  induction f using TLCat.tensor_induction with
  | id x => exact fun d hx _ => Lifts.id L _
  | cup =>
    intro d hx hy
    obtain ⟨a, h₂, h₀⟩ := exists_deg_eq hx
    exact Lifts.of_deg_add ⟨L.cup, L.map_cup⟩ a h₀ h₂ hx hy
  | cap =>
    intro d hx hy
    obtain ⟨a, h₂, h₀⟩ := exists_deg_eq hy
    exact Lifts.of_deg_add ⟨L.cap, L.map_cap⟩ a h₂ h₀ hx hy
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
    rw [← id_tensorHom]
    exact (Lifts.id L ⟨⟨z, z.as⟩, by simp⟩).tensorHom
      (hf d (by simpa [add_sub_add_left_eq_sub] using hx) (by simpa using hy))
  | whiskerRight f z hf =>
    intro d hx hy
    obtain ⟨d, rfl⟩ : ∃ c, d = c + (z.as : ℤ) := ⟨d - z.as, by ring⟩
    rw [← tensorHom_id]
    exact (hf d (by simpa using hx) (by simpa using hy)).tensorHom
      (Lifts.id L ⟨⟨z, z.as⟩, by simp⟩)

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
noncomputable def functor : TLDetCat R δ ⥤ A :=
  Functor.liftOfFaithful (forget R δ ⋙ G) W L.obj L.iso fun _ _ => L.exists_map_eq

@[simp]
theorem functor_obj (X : TLDetCat R δ) : L.functor.obj X = L.obj X := (rfl)

/-- The image under `W` of a value of the functor. This determines the value, as `W` is faithful. -/
@[simp]
theorem map_functor_map {X Y : TLDetCat R δ} (f : X ⟶ Y) :
    W.map (L.functor.map f) = (L.iso X).hom ≫ G.map ((forget R δ).map f) ≫ (L.iso Y).inv :=
  Functor.map_liftOfFaithful_map (forget R δ ⋙ G) W L.obj L.iso _ f

/-- The value of the functor on the cap `(2, 0) ⟶ (0, 1)` is the given one. The values on the
caps in other degrees are determined by `map_functor_map`. -/
@[simp]
theorem functor_map_cap : L.functor.map (TLDetCat.cap 0) = L.cap :=
  Functor.liftOfFaithful_map_eq (forget R δ ⋙ G) W L.obj L.iso _ <| by
    rw [L.map_cap, Functor.comp_map, Functor.comp_map, ObjectProperty.ι_map,
      HomogeneousObject.forget_map, cap_hom_hom]
    -- The degrees `0 + 1` and `1` agree by computation.
    rfl

/-- The value of the functor on the cup `(0, 1) ⟶ (2, 0)` is the given one. The values on the
cups in other degrees are determined by `map_functor_map`. -/
@[simp]
theorem functor_map_cup : L.functor.map (TLDetCat.cup 0) = L.cup :=
  Functor.liftOfFaithful_map_eq (forget R δ ⋙ G) W L.obj L.iso _ <| by
    rw [L.map_cup, Functor.comp_map, Functor.comp_map, ObjectProperty.ι_map,
      HomogeneousObject.forget_map, cup_hom_hom]
    -- The degrees `0 + 1` and `1` agree by computation.
    rfl

/-- The functor given by lifting data lies over `G`. -/
noncomputable def functorCompIso : L.functor ⋙ W ≅ forget R δ ⋙ G :=
  Functor.liftOfFaithfulCompIso (forget R δ ⋙ G) W L.obj L.iso fun _ _ => L.exists_map_eq

@[simp]
theorem functorCompIso_hom_app (X : TLDetCat R δ) :
    L.functorCompIso.hom.app X = (L.iso X).hom :=
  Functor.liftOfFaithfulCompIso_hom_app (forget R δ ⋙ G) W L.obj L.iso _ X

@[simp]
theorem functorCompIso_inv_app (X : TLDetCat R δ) :
    L.functorCompIso.inv.app X = (L.iso X).inv :=
  Functor.liftOfFaithfulCompIso_inv_app (forget R δ ⋙ G) W L.obj L.iso _ X

private theorem unitIso_comp_functorCompIso :
    ε W ≫ W.map L.unitIso.hom ≫ L.functorCompIso.hom.app (𝟙_ (TLDetCat R δ)) =
      ε (forget R δ ⋙ G) := by
  rw [functorCompIso_hom_app]
  exact L.unitIso_comp

private theorem tensorIso_comp_functorCompIso (X Y : TLDetCat R δ) :
    μ W _ _ ≫ W.map (L.tensorIso X Y).hom ≫ L.functorCompIso.hom.app (X ⊗ Y) =
      (L.functorCompIso.hom.app X ⊗ₘ L.functorCompIso.hom.app Y) ≫ μ (forget R δ ⋙ G) X Y := by
  simp only [functorCompIso_hom_app]
  exact L.tensorIso_comp X Y

private noncomputable def coreMonoidal : L.functor.CoreMonoidal :=
  Functor.CoreMonoidal.ofFaithful L.functorCompIso L.unitIso L.tensorIso
    L.unitIso_comp_functorCompIso L.tensorIso_comp_functorCompIso

private theorem coreMonoidal_εIso : L.coreMonoidal.εIso = L.unitIso :=
  Functor.CoreMonoidal.ofFaithful_εIso _ _ _ _ _

private theorem coreMonoidal_μIso (X Y : TLDetCat R δ) :
    L.coreMonoidal.μIso X Y = L.tensorIso X Y :=
  Functor.CoreMonoidal.ofFaithful_μIso _ _ _ _ _ X Y

/-- The functor given by lifting data is monoidal, with the comparisons `L.unitIso` and
`L.tensorIso`. -/
@[no_expose]
noncomputable instance : L.functor.Monoidal :=
  L.coreMonoidal.toMonoidal

@[simp]
theorem functor_ε : ε L.functor = L.unitIso.hom :=
  L.coreMonoidal.toLaxMonoidal_ε.trans (congrArg Iso.hom L.coreMonoidal_εIso)

@[simp]
theorem functor_η : η L.functor = L.unitIso.inv :=
  L.coreMonoidal.toOplaxMonoidal_η.trans (congrArg Iso.inv L.coreMonoidal_εIso)

@[simp]
theorem functor_μ (X Y : TLDetCat R δ) : μ L.functor X Y = (L.tensorIso X Y).hom :=
  (L.coreMonoidal.toLaxMonoidal_μ X Y).trans (congrArg Iso.hom (L.coreMonoidal_μIso X Y))

@[simp]
theorem functor_δ (X Y : TLDetCat R δ) :
    Functor.OplaxMonoidal.δ L.functor X Y = (L.tensorIso X Y).inv :=
  (L.coreMonoidal.toOplaxMonoidal_δ X Y).trans (congrArg Iso.inv (L.coreMonoidal_μIso X Y))

/-- The isomorphism `functorCompIso` is monoidal. -/
instance : NatTrans.IsMonoidal L.functorCompIso.hom :=
  Functor.CoreMonoidal.isMonoidal_ofFaithful L.functorCompIso L.unitIso L.tensorIso
    L.unitIso_comp_functorCompIso L.tensorIso_comp_functorCompIso

instance : L.functor.Additive :=
  inferInstanceAs (Functor.liftOfFaithful (forget R δ ⋙ G) W L.obj L.iso _).Additive

instance : L.functor.Linear R :=
  inferInstanceAs ((Functor.liftOfFaithful (forget R δ ⋙ G) W L.obj L.iso _).Linear R)

/-- The functor given by lifting data is faithful if `G` is. -/
instance [G.Faithful] : L.functor.Faithful :=
  inferInstanceAs (Functor.liftOfFaithful (forget R δ ⋙ G) W L.obj L.iso _).Faithful

/-- The functor given by lifting data is full if `G` is full and `A` has no nonzero morphisms
between values at objects of different degrees. -/
theorem full_functor [G.Full]
    (h : ∀ X Y : TLDetCat R δ, X.obj.deg ≠ Y.obj.deg → ∀ g : L.obj X ⟶ L.obj Y, g = 0) :
    L.functor.Full := by
  refine (Functor.full_liftOfFaithful_iff (forget R δ ⋙ G) W L.obj L.iso _).mpr fun X Y g => ?_
  by_cases hd : X.obj.deg = Y.obj.deg
  · obtain ⟨f, hf⟩ := G.map_surjective ((L.iso X).inv ≫ W.map g ≫ (L.iso Y).hom)
    exact ⟨ObjectProperty.homMk (HomogeneousObject.homMk f hd), hf⟩
  · exact ⟨0, by simp [h X Y hd g]⟩

end LiftData

end TauCeti.TLDetCat
