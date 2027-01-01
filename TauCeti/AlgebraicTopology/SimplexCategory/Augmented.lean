/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Basic
public import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty
public import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
public import Mathlib.CategoryTheory.Skeletal

/-!
# Finite ordinals in the augmented simplex category

An object of Mathlib's `AugmentedSimplexCategory` is either the empty ordinal or `⦋n⦌`, and a
morphism is a monotone map of the underlying finite ordinals. This file records this view along with
skeletality, monomorphism and epimorphism characterizations, strong epi-mono factorizations, and
monomorphism and epimorphism induction principles.

## Main definitions

* `AugmentedSimplexCategory.card`, `AugmentedSimplexCategory.toOrderHom`: the number of elements
  of an object and the monotone map underlying a morphism, with `toOrderHom_id`,
  `toOrderHom_comp` and the extensionality lemma `AugmentedSimplexCategory.hom_ext`.
* `TauCeti.AugmentedSimplexCategory.ofCard`, `TauCeti.AugmentedSimplexCategory.homOfOrderHom`:
  the object with `n` elements and the morphism given by a monotone map, with their
  functoriality and the round trips `card_ofCard`, `AugmentedSimplexCategory.ofCard_card`,
  `toOrderHom_homOfOrderHom` and `homOfOrderHom_toOrderHom`.
* `AugmentedSimplexCategory.skeletal`, `AugmentedSimplexCategory.mono_iff_injective`,
  `AugmentedSimplexCategory.epi_iff_surjective`, `AugmentedSimplexCategory.mono_induction`,
  `AugmentedSimplexCategory.epi_induction`, and `HasStrongEpiMonoFactorisations`:
  skeletality, epi-mono factorizations, and induction principles.
-/

public section

open CategoryTheory Simplicial

namespace AugmentedSimplexCategory

open SimplexCategory

/-- Including the underlying map of a map between nonempty augmented ordinals recovers it. -/
lemma inclusion_map_down {x y : SimplexCategory} (f : WithInitial.of x ⟶ WithInitial.of y) :
    inclusion.map (WithInitial.down f) = f := (rfl)

/-- The number of elements of an object of the augmented simplex category: `0` for the empty
ordinal and `n + 1` for `⦋n⦌`. -/
@[expose]
def card : AugmentedSimplexCategory → ℕ
  | .star => 0
  | .of x => x.len + 1

@[simp]
lemma card_star : card .star = 0 := rfl

@[simp]
lemma card_of (x : SimplexCategory) : card (.of x) = x.len + 1 := rfl

/-- The monotone map of finite ordinals underlying a morphism of the augmented simplex
category. -/
def toOrderHom : {X Y : AugmentedSimplexCategory} → (X ⟶ Y) → (Fin X.card →o Fin Y.card)
  | .of _, .of _, f => (WithInitial.down f).toOrderHom
  | .star, _, _ => ⟨fun a ↦ a.elim0, fun a ↦ a.elim0⟩
  | .of _, .star, f => (f : PEmpty).elim

@[simp]
lemma toOrderHom_of {x y : SimplexCategory} (f : WithInitial.of x ⟶ WithInitial.of y) :
    toOrderHom f = (WithInitial.down f).toOrderHom := (rfl)

lemma toOrderHom_inclusion_map {x y : SimplexCategory} (f : x ⟶ y) :
    toOrderHom (inclusion.map f) = f.toOrderHom := (rfl)

@[simp]
lemma toOrderHom_id (X : AugmentedSimplexCategory) : toOrderHom (𝟙 X) = OrderHom.id := by
  cases X with
  | of x => exact id_toOrderHom x
  | star => ext a; exact a.elim0

/-- Transport between equal augmented ordinals preserves each numerical vertex index. -/
@[simp]
lemma toOrderHom_eqToHom (X : AugmentedSimplexCategory) {Y : AugmentedSimplexCategory}
    (h : X = Y) (i : Fin X.card) :
    toOrderHom (eqToHom h) i = Fin.cast (congrArg card h) i := by
  subst h
  simp

@[simp]
lemma toOrderHom_comp {X Y Z : AugmentedSimplexCategory} (f : X ⟶ Y) (g : Y ⟶ Z) :
    toOrderHom (f ≫ g) = (toOrderHom g).comp (toOrderHom f) :=
  match X, Y, Z, f, g with
  | .of _, .of _, .of _, _, _ => rfl
  | .star, _, _, _, _ => by ext a; exact a.elim0
  | .of _, .star, _, f, _ => (f : PEmpty).elim
  | .of _, .of _, .star, _, g => (g : PEmpty).elim

lemma hom_ext {X Y : AugmentedSimplexCategory} {f g : X ⟶ Y}
    (h : toOrderHom f = toOrderHom g) : f = g :=
  match X, Y, f, g with
  | .of _, .of _, _, _ => Hom.ext _ _ h
  | .star, _, _, _ => (WithInitial.starInitial.hom_ext _ _)
  | .of _, .star, f, _ => (f : PEmpty).elim

end AugmentedSimplexCategory

namespace TauCeti.AugmentedSimplexCategory

open _root_.AugmentedSimplexCategory SimplexCategory

/-- Transport an included simplex map across specified equalities of its boundaries. -/
theorem eq_eqToHom_comp_inclusion_map_comp_eqToHom_of_heq {X Y U V : SimplexCategory}
    {A B : AugmentedSimplexCategory}
    {k : A ⟶ B} {f : X ⟶ Y} {g : U ⟶ V}
    (hX : X = U) (hY : Y = V) (hA : A = inclusion.obj U) (hB : B = inclusion.obj V)
    (hk : k ≍ inclusion.map f)
    (hg : eqToHom hX ≫ g = f ≫ eqToHom hY) :
    k = eqToHom hA ≫ inclusion.map g ≫ eqToHom hB.symm := by
  subst hX hY hA hB
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hg ⊢
  rw [hg]
  exact eq_of_heq hk

/-- The object of the augmented simplex category with `n` elements: the empty ordinal for
`n = 0` and `⦋n - 1⦌` otherwise. -/
@[expose]
def ofCard : ℕ → AugmentedSimplexCategory
  | 0 => .star
  | n + 1 => .of ⦋n⦌

@[simp]
lemma ofCard_zero : ofCard 0 = .star := rfl

@[simp]
lemma ofCard_succ (n : ℕ) : ofCard (n + 1) = .of ⦋n⦌ := rfl

lemma card_ofCard (n : ℕ) : card (ofCard n) = n := by
  cases n <;> rfl

/-- The morphism of the augmented simplex category given by a monotone map of finite
ordinals. -/
def homOfOrderHom : {n m : ℕ} → (Fin n →o Fin m) → (ofCard n ⟶ ofCard m)
  | 0, _, _ => WithInitial.starInitial.to _
  | _ + 1, 0, f => (f 0).elim0
  | _ + 1, _ + 1, f => (mkHom f : ⦋_⦌ ⟶ ⦋_⦌)

@[simp]
lemma down_homOfOrderHom {n m : ℕ} (f : Fin (n + 1) →o Fin (m + 1)) :
    WithInitial.down (homOfOrderHom f) = mkHom f := (rfl)

@[simp]
lemma toOrderHom_homOfOrderHom {n m : ℕ} (f : Fin (n + 1) →o Fin (m + 1)) :
    toOrderHom (homOfOrderHom f) = f := (rfl)

lemma homOfOrderHom_toOrderHom {n m : ℕ} (f : WithInitial.of ⦋n⦌ ⟶ WithInitial.of ⦋m⦌) :
    homOfOrderHom (toOrderHom f) = f :=
  hom_ext (toOrderHom_homOfOrderHom _)

/-- The underlying index of `homOfOrderHom g`, for finite ordinals of any cardinality, including
the empty ordinal. -/
@[simp]
lemma toOrderHom_homOfOrderHom_apply {n m : ℕ} (g : Fin n →o Fin m)
    (i : Fin (card (ofCard n))) :
    (toOrderHom (homOfOrderHom g) i : ℕ) = g (Fin.cast (card_ofCard n) i) := by
  cases n with
  | zero =>
    exact (Fin.cast (card_ofCard 0) i).elim0
  | succ n =>
    cases m with
    | zero =>
      exact (g (Fin.cast (card_ofCard (n + 1)) i)).elim0
    | succ m =>
      -- By definition `ofCard (n + 1)` is `⦋n⦌`, on which `toOrderHom_homOfOrderHom` applies.
      exact congrArg Fin.val (DFunLike.congr_fun (toOrderHom_homOfOrderHom g) i)

@[simp]
lemma homOfOrderHom_id (n : ℕ) : homOfOrderHom (OrderHom.id : Fin n →o Fin n) = 𝟙 _ := by
  cases n with
  | zero => exact WithInitial.starInitial.hom_ext _ _
  | succ n => rfl

@[simp]
lemma homOfOrderHom_comp {n m p : ℕ} (f : Fin n →o Fin m) (g : Fin m →o Fin p) :
    homOfOrderHom (g.comp f) = homOfOrderHom f ≫ homOfOrderHom g :=
  match n, m, p, f, g with
  | 0, _, _, _, _ => WithInitial.starInitial.hom_ext _ _
  | _ + 1, 0, _, f, _ => (f 0).elim0
  | _ + 1, _ + 1, 0, _, g => (g 0).elim0
  | _ + 1, _ + 1, _ + 1, _, _ => rfl

/-- Morphisms between the augmented ordinals with `n` and `m` elements correspond to monotone
maps `Fin n →o Fin m`, by conjugating the underlying map with casts between the cardinalities. -/
def homEquivOrderHom (n m : ℕ) : (ofCard n ⟶ ofCard m) ≃ (Fin n →o Fin m) where
  toFun φ :=
    OrderIso.arrowCongr (Fin.castOrderIso (card_ofCard n)) (Fin.castOrderIso (card_ofCard m))
      (toOrderHom φ)
  invFun := homOfOrderHom
  left_inv φ := by
    apply hom_ext
    ext i
    simp only [toOrderHom_homOfOrderHom_apply, OrderIso.arrowCongr_apply]
    simp
  right_inv g := by
    ext i
    simp only [OrderIso.arrowCongr_apply]
    simp

/-- The monotone map corresponding to a morphism of augmented ordinals preserves the numerical
indices of that morphism. -/
@[simp]
lemma homEquivOrderHom_apply (n m : ℕ) (φ : ofCard n ⟶ ofCard m) (i : Fin n) :
    (homEquivOrderHom n m φ i : ℕ) =
      toOrderHom φ (Fin.cast (card_ofCard n).symm i) := by
  simp [homEquivOrderHom, OrderIso.arrowCongr_apply]

/-- The inverse of `homEquivOrderHom` is the morphism given by a monotone map. -/
@[simp]
lemma homEquivOrderHom_symm_apply (n m : ℕ) (g : Fin n →o Fin m) :
    (homEquivOrderHom n m).symm g = homOfOrderHom g :=
  (rfl)

/-- The morphism given by a monotone map corresponds to that map under `homEquivOrderHom`. -/
@[simp]
lemma homEquivOrderHom_homOfOrderHom {n m : ℕ} (g : Fin n →o Fin m) :
    homEquivOrderHom n m (homOfOrderHom g) = g := by
  simpa only [homEquivOrderHom_symm_apply] using (homEquivOrderHom n m).apply_symm_apply g

end TauCeti.AugmentedSimplexCategory

namespace AugmentedSimplexCategory

open TauCeti.AugmentedSimplexCategory

lemma ofCard_card (X : AugmentedSimplexCategory) : ofCard (card X) = X := by
  cases X <;> rfl

/-- An object of the augmented simplex category is determined by its cardinality. -/
lemma card_injective : Function.Injective card :=
  Function.LeftInverse.injective ofCard_card

open Limits SimplexCategory

/-- The augmented simplex category is skeletal. -/
theorem skeletal : Skeletal AugmentedSimplexCategory := by
  intro X Y ⟨e⟩
  cases X with
  | star =>
    cases Y with
    | star => rfl
    | of _ => exact (e.inv : PEmpty).elim
  | of _ =>
    cases Y with
    | star => exact (e.hom : PEmpty).elim
    | of _ => exact congrArg WithInitial.of (SimplexCategory.skeletal ⟨inclusion.preimageIso e⟩)

/-- A simplex map becomes a monomorphism in the augmented simplex category precisely when it is
a monomorphism in `SimplexCategory`. -/
theorem mono_inclusion_map_iff {x y : SimplexCategory} (f : x ⟶ y) :
    Mono (inclusion.map f) ↔ Mono f := by
  refine ⟨fun _ ↦ inclusion.mono_of_mono_map (f := f) inferInstance, fun _ ↦ ⟨fun {Z} g₁ g₂ h ↦ ?_⟩⟩
  cases Z with
  | star => exact WithInitial.starInitial.hom_ext _ _
  | of z =>
    apply inclusion.map_injective
    exact (cancel_mono f).1 h

/-- A simplex map becomes an epimorphism in the augmented simplex category precisely when it is
an epimorphism in `SimplexCategory`. -/
theorem epi_inclusion_map_iff {x y : SimplexCategory} (f : x ⟶ y) :
    Epi (inclusion.map f) ↔ Epi f := by
  refine ⟨fun _ ↦ inclusion.epi_of_epi_map (f := f) inferInstance, fun _ ↦ ?_⟩
  have := isSplitEpi_of_epi f
  exact inferInstance

/-- A morphism in `AugmentedSimplexCategory` is a monomorphism precisely when its underlying
order map is injective. -/
theorem mono_iff_injective {X Y : AugmentedSimplexCategory} {f : X ⟶ Y} :
    Mono f ↔ Function.Injective (toOrderHom f) := by
  cases X with
  | star =>
    cases Y with
    | star =>
      rw [WithInitial.starInitial.hom_ext f (𝟙 WithInitial.star)]
      exact ⟨fun _ a ↦ a.elim0, fun _ ↦ inferInstance⟩
    | of y =>
      refine ⟨fun _ a ↦ a.elim0, fun _ ↦ ⟨fun {Z} _ _ _ ↦ ?_⟩⟩
      cases Z with
      | star => exact WithInitial.starInitial.hom_ext _ _
      | of _ => exact (‹_› : PEmpty).elim
  | of x =>
    cases Y with
    | star => exact (f : PEmpty).elim
    | of y =>
      exact (mono_inclusion_map_iff (WithInitial.down f)).trans SimplexCategory.mono_iff_injective

/-- A morphism in `AugmentedSimplexCategory` is an epimorphism precisely when its underlying
order map is surjective. -/
theorem epi_iff_surjective {X Y : AugmentedSimplexCategory} {f : X ⟶ Y} :
    Epi f ↔ Function.Surjective (toOrderHom f) := by
  cases X with
  | star =>
    cases Y with
    | star =>
      rw [WithInitial.starInitial.hom_ext f (𝟙 WithInitial.star)]
      exact ⟨fun _ a ↦ a.elim0, fun _ ↦ inferInstance⟩
    | of y =>
      refine ⟨fun _ ↦ ?_, fun h ↦ ?_⟩
      · have heq : f ≫ inclusion.map (SimplexCategory.const y ⦋1⦌ 0) =
            f ≫ inclusion.map (SimplexCategory.const y ⦋1⦌ 1) :=
          WithInitial.starInitial.hom_ext _ _
        have h01 : (0 : Fin 2) = 1 :=
          congrArg (fun k : inclusion.obj y ⟶ inclusion.obj ⦋1⦌ ↦
            toOrderHom k (0 : Fin (y.len + 1))) ((cancel_epi f).1 heq)
        exact absurd h01 (by decide)
      · obtain ⟨a, _⟩ := h (0 : Fin (y.len + 1))
        exact a.elim0
  | of x =>
    cases Y with
    | star => exact (f : PEmpty).elim
    | of y =>
      exact (epi_inclusion_map_iff (WithInitial.down f)).trans SimplexCategory.epi_iff_surjective

/-- A monomorphism in `AugmentedSimplexCategory` cannot decrease cardinality. -/
theorem card_le_of_mono {X Y : AugmentedSimplexCategory} (f : X ⟶ Y) [Mono f] :
    X.card ≤ Y.card := by
  simpa using Fintype.card_le_of_injective (toOrderHom f) (mono_iff_injective.mp ‹Mono f›)

/-- An epimorphism in `AugmentedSimplexCategory` cannot increase cardinality. -/
theorem card_le_of_epi {X Y : AugmentedSimplexCategory} (f : X ⟶ Y) [Epi f] :
    Y.card ≤ X.card := by
  simpa using Fintype.card_le_of_surjective (toOrderHom f) (epi_iff_surjective.mp ‹Epi f›)

/-- Every endomorphism isomorphism in `AugmentedSimplexCategory` is the identity. -/
theorem eq_id_of_isIso {X : AugmentedSimplexCategory} (f : X ⟶ X) [IsIso f] : f = 𝟙 X := by
  cases X with
  | star => exact WithInitial.starInitial.hom_ext _ _
  | of x =>
    have : IsIso (inclusion.map (WithInitial.down f)) :=
      (inclusion_map_down f).symm ▸ ‹IsIso f›
    have : IsIso (WithInitial.down f) := isIso_of_reflects_iso (WithInitial.down f) inclusion
    have h := congrArg inclusion.map (SimplexCategory.eq_id_of_isIso (WithInitial.down f))
    rw [inclusion_map_down] at h
    have hid := inclusion_map_down (𝟙 (WithInitial.of x))
    rw [WithInitial.down_id] at hid
    exact h.trans hid

noncomputable instance : SplitEpiCategory AugmentedSimplexCategory where
  isSplitEpi_of_epi {X Y} f _ := by
    cases X with
    | star =>
      cases Y with
      | star => exact ⟨⟨𝟙 _, WithInitial.starInitial.hom_ext _ _⟩⟩
      | of y =>
        obtain ⟨a, _⟩ := (epi_iff_surjective.mp ‹Epi f›) (0 : Fin (y.len + 1))
        exact a.elim0
    | of x =>
      cases Y with
      | star => exact (f : PEmpty).elim
      | of y =>
        have : Epi (WithInitial.down f) := (epi_inclusion_map_iff (WithInitial.down f)).mp ‹Epi f›
        rw [← inclusion_map_down f]
        exact (inclusion.isSplitEpi_iff (WithInitial.down f)).2 (isSplitEpi_of_epi _)

/-- Every endomorphism monomorphism in `AugmentedSimplexCategory` is the identity. -/
theorem eq_id_of_mono {X : AugmentedSimplexCategory} (f : X ⟶ X) [Mono f] : f = 𝟙 X := by
  have : Epi f := epi_iff_surjective.mpr
    (Finite.injective_iff_surjective.mp (mono_iff_injective.mp ‹Mono f›))
  have : IsIso f := isIso_of_mono_of_epi f
  exact eq_id_of_isIso f

/-- Every endomorphism epimorphism in `AugmentedSimplexCategory` is the identity. -/
theorem eq_id_of_epi {X : AugmentedSimplexCategory} (f : X ⟶ X) [Epi f] : f = 𝟙 X := by
  have : Mono f := mono_iff_injective.mpr
    (Finite.injective_iff_surjective.mpr (epi_iff_surjective.mp ‹Epi f›))
  have : IsIso f := isIso_of_mono_of_epi f
  exact eq_id_of_isIso f

instance : HasStrongEpiMonoFactorisations AugmentedSimplexCategory where
  has_fac {X Y} f := by
    cases X with
    | star =>
      have : Mono f := mono_iff_injective.mpr fun a ↦ a.elim0
      exact ⟨{ I := WithInitial.star, m := f, e := 𝟙 WithInitial.star, fac := Category.id_comp f }⟩
    | of x =>
      cases Y with
      | star => exact (f : PEmpty).elim
      | of y =>
        obtain ⟨F⟩ := HasStrongEpiMonoFactorisations.has_fac (WithInitial.down f)
        let m : inclusion.obj F.I ⟶ WithInitial.of y := inclusion.map F.m
        let e : WithInitial.of x ⟶ inclusion.obj F.I := inclusion.map F.e
        have hm : Mono m := (mono_inclusion_map_iff F.m).mpr F.m_mono
        have he : Epi e := (epi_inclusion_map_iff F.e).mpr F.e_strong_epi.epi
        exact ⟨{
          I := inclusion.obj F.I
          m := m
          m_mono := hm
          e := e
          e_strong_epi := strongEpi_of_epi e
          fac := (inclusion.map_comp F.e F.m).symm.trans (congrArg inclusion.map F.fac) }⟩

/-- Monomorphism induction in `AugmentedSimplexCategory`: a multiplicative morphism property
containing `∅ → [0]` and all cofaces `δ i` contains every monomorphism. -/
theorem mono_induction {motive : MorphismProperty AugmentedSimplexCategory}
    [motive.IsMultiplicative]
    (h_star : motive (WithInitial.starInitial.to (.of ⦋0⦌)))
    (h_δ : ∀ {n : ℕ} (i : Fin (n + 2)),
      motive (inclusion.map (SimplexCategory.δ (n := n) i)))
    {X Y : AugmentedSimplexCategory} (f : X ⟶ Y) [Mono f] : motive f := by
  cases X with
  | star =>
    cases Y with
    | star =>
      rw [WithInitial.starInitial.hom_ext f (𝟙 WithInitial.star)]
      exact motive.id_mem WithInitial.star
    | of y =>
      obtain ⟨n⟩ := y
      induction n with
      | zero =>
        rw [WithInitial.starInitial.hom_ext f (WithInitial.starInitial.to (.of ⦋0⦌))]
        exact h_star
      | succ n ih =>
        have hfac : f = WithInitial.starInitial.to (.of ⦋n⦌) ≫
            inclusion.map (SimplexCategory.δ (0 : Fin (n + 2))) :=
          WithInitial.starInitial.hom_ext _ _
        rw [hfac]
        have : Mono (WithInitial.starInitial.to (WithInitial.of ⦋n⦌)) :=
          mono_iff_injective.mpr fun a ↦ a.elim0
        exact motive.comp_mem _ _ (ih _) (h_δ 0)
  | of x =>
    cases Y with
    | star => exact (f : PEmpty).elim
    | of y =>
      have : Mono (WithInitial.down f) := (mono_inclusion_map_iff (WithInitial.down f)).mp ‹Mono f›
      refine SimplexCategory.mono_induction (motive := motive.inverseImage inclusion)
        (fun a ↦ motive.id_mem (WithInitial.of a))
        (fun g i hg ↦ motive.comp_mem _ _ hg (h_δ i))
        (WithInitial.down f)

/-- Epimorphism induction in `AugmentedSimplexCategory`: a multiplicative morphism property
containing all codegeneracies `σ i` contains every epimorphism. -/
theorem epi_induction {motive : MorphismProperty AugmentedSimplexCategory}
    [motive.IsMultiplicative]
    (h_σ : ∀ {n : ℕ} (i : Fin (n + 1)),
      motive (inclusion.map (SimplexCategory.σ (n := n) i)))
    {X Y : AugmentedSimplexCategory} (f : X ⟶ Y) [Epi f] : motive f := by
  cases X with
  | star =>
    cases Y with
    | star =>
      rw [WithInitial.starInitial.hom_ext f (𝟙 WithInitial.star)]
      exact motive.id_mem WithInitial.star
    | of y =>
      obtain ⟨a, _⟩ := (epi_iff_surjective.mp ‹Epi f›) (0 : Fin (y.len + 1))
      exact a.elim0
  | of x =>
    cases Y with
    | star => exact (f : PEmpty).elim
    | of y =>
      have : Epi (WithInitial.down f) := (epi_inclusion_map_iff (WithInitial.down f)).mp ‹Epi f›
      refine SimplexCategory.epi_induction (motive := motive.inverseImage inclusion)
        (fun a ↦ motive.id_mem (WithInitial.of a))
        (fun g i hg ↦ motive.comp_mem _ _ (h_σ i) hg)
        (WithInitial.down f)

end AugmentedSimplexCategory
