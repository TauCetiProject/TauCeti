/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Basic
public import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty

/-!
# Finite ordinals in the augmented simplex category

An object of Mathlib's `AugmentedSimplexCategory` is either the empty ordinal or `⦋n⦌`, and a
morphism is a monotone map of the underlying finite ordinals. This file records this view,
together with the monomorphism/epimorphism characterizations, skeletality, strong epi-mono
factorizations, and mono/epi induction principles.

## Main definitions

* `AugmentedSimplexCategory.card`, `AugmentedSimplexCategory.toOrderHom`: the number of elements
  of an object and the monotone map underlying a morphism, with `toOrderHom_id`,
  `toOrderHom_comp` and the extensionality lemma `AugmentedSimplexCategory.hom_ext`.
* `TauCeti.AugmentedSimplexCategory.ofCard`, `TauCeti.AugmentedSimplexCategory.homOfOrderHom`:
  the object with `n` elements and the morphism given by a monotone map, with their
  functoriality and the round trips `card_ofCard`, `AugmentedSimplexCategory.ofCard_card`,
  `toOrderHom_homOfOrderHom` and `homOfOrderHom_toOrderHom`.
-/

public section

open CategoryTheory Simplicial

namespace AugmentedSimplexCategory

open SimplexCategory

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

/-! ### Monomorphisms, epimorphisms, and factorizations -/

/-- Monomorphisms in `AugmentedSimplexCategory` are precisely the morphisms whose underlying
monotone map is injective. -/
lemma mono_iff_injective {X Y : AugmentedSimplexCategory} (f : X ⟶ Y) :
    Mono f ↔ Function.Injective (toOrderHom f) := by
  constructor
  · intro hf
    cases X with
    | star => intro a; exact a.elim0
    | of x =>
      cases Y with
      | star => exact (f : PEmpty).elim
      | of y =>
        obtain ⟨f', hf'⟩ := inclusion.map_surjective (X := x) (Y := y) f
        have hmono : Mono (inclusion.map f') := hf'.symm ▸ hf
        have : Mono f' := inclusion.mono_of_mono_map hmono
        have hto : toOrderHom f = f'.toOrderHom :=
          (congrArg toOrderHom hf'.symm).trans (toOrderHom_inclusion_map f')
        rw [hto]
        exact _root_.SimplexCategory.mono_iff_injective.mp this
  · intro hf
    refine ⟨fun {Z} g h hgh ↦ hom_ext (OrderHom.ext _ _ (funext fun i ↦ hf ?_))⟩
    simpa [toOrderHom_comp] using congrArg (fun k ↦ toOrderHom k i) hgh

instance (X : AugmentedSimplexCategory) : Mono (WithInitial.starInitial.to X) :=
  (mono_iff_injective _).mpr fun a ↦ a.elim0

end AugmentedSimplexCategory

namespace TauCeti.AugmentedSimplexCategory

open _root_.AugmentedSimplexCategory SimplexCategory

/-- The inclusion from `SimplexCategory` preserves and reflects monomorphisms. -/
lemma mono_inclusion_map_iff {x y : SimplexCategory} (f : x ⟶ y) :
    Mono (inclusion.map f) ↔ Mono f := by
  rw [_root_.AugmentedSimplexCategory.mono_iff_injective, toOrderHom_inclusion_map,
    _root_.SimplexCategory.mono_iff_injective]
  -- Inclusion is WithInitial.of, so the source and target cardinalities compute to len + 1.
  rfl

instance {x y : SimplexCategory} (f : x ⟶ y) [Mono f] : Mono (inclusion.map f) :=
  (mono_inclusion_map_iff f).mpr ‹_›

/-- Reindexing equal dimensions and equal vertex indices preserves an included δ map. -/
theorem inclusion_map_δ_heq {m n : ℕ} (h : m = n) {i : Fin (m + 2)} {j : Fin (n + 2)}
    (hij : i.val = j.val) :
    _root_.AugmentedSimplexCategory.inclusion.map (_root_.SimplexCategory.δ i) ≍
      _root_.AugmentedSimplexCategory.inclusion.map (_root_.SimplexCategory.δ j) := by
  subst h; congr 2; exact Fin.ext hij

/-- Reindexing equal dimensions and equal vertex indices preserves an included σ map. -/
theorem inclusion_map_σ_heq {m n : ℕ} (h : m = n) {i : Fin (m + 1)} {j : Fin (n + 1)}
    (hij : i.val = j.val) :
    _root_.AugmentedSimplexCategory.inclusion.map (_root_.SimplexCategory.σ i) ≍
      _root_.AugmentedSimplexCategory.inclusion.map (_root_.SimplexCategory.σ j) := by
  subst h; congr 2; exact Fin.ext hij

/-- No initial augmentation into a nonempty ordinal is an epimorphism. -/
lemma not_epi_starInitial_to_of (y : SimplexCategory) :
    ¬ Epi (WithInitial.starInitial.to (.of y)) := by
  intro h
  have heq : _root_.SimplexCategory.const y ⦋1⦌ 0 = _root_.SimplexCategory.const y ⦋1⦌ 1 :=
    inclusion.map_injective (h.left_cancellation _ _ (WithInitial.starInitial.hom_ext _ _))
  have h0 := congrArg (fun k ↦ k.toOrderHom 0) heq
  simp at h0

end TauCeti.AugmentedSimplexCategory

namespace AugmentedSimplexCategory

/-- Epimorphisms in `AugmentedSimplexCategory` are precisely the morphisms whose underlying
monotone map is surjective. -/
lemma epi_iff_surjective {X Y : AugmentedSimplexCategory} (f : X ⟶ Y) :
    Epi f ↔ Function.Surjective (toOrderHom f) := by
  constructor
  · intro hf
    cases X with
    | star =>
      cases Y with
      | star => intro a; exact a.elim0
      | of y =>
        rw [WithInitial.starInitial.hom_ext f (WithInitial.starInitial.to (.of y))] at hf
        exact absurd hf (TauCeti.AugmentedSimplexCategory.not_epi_starInitial_to_of y)
    | of x =>
      cases Y with
      | star => exact (f : PEmpty).elim
      | of y =>
        obtain ⟨f', hf'⟩ := inclusion.map_surjective (X := x) (Y := y) f
        have hepi : Epi (inclusion.map f') := hf'.symm ▸ hf
        have : Epi f' := inclusion.epi_of_epi_map hepi
        have hto : toOrderHom f = f'.toOrderHom :=
          (congrArg toOrderHom hf'.symm).trans (toOrderHom_inclusion_map f')
        rw [hto]
        exact _root_.SimplexCategory.epi_iff_surjective.mp this
  · intro hf
    refine ⟨fun {Z} g h hgh ↦ hom_ext (OrderHom.ext _ _ (funext fun i ↦ ?_))⟩
    obtain ⟨j, rfl⟩ := hf i
    simpa [toOrderHom_comp] using congrArg (fun k ↦ toOrderHom k j) hgh

end AugmentedSimplexCategory

namespace TauCeti.AugmentedSimplexCategory

open _root_.AugmentedSimplexCategory SimplexCategory

/-- The inclusion from `SimplexCategory` preserves and reflects epimorphisms. -/
lemma epi_inclusion_map_iff {x y : SimplexCategory} (f : x ⟶ y) :
    Epi (inclusion.map f) ↔ Epi f := by
  rw [_root_.AugmentedSimplexCategory.epi_iff_surjective, toOrderHom_inclusion_map,
    _root_.SimplexCategory.epi_iff_surjective]
  -- Inclusion is WithInitial.of, so the source and target cardinalities compute to len + 1.
  rfl

instance {x y : SimplexCategory} (f : x ⟶ y) [Epi f] : Epi (inclusion.map f) :=
  (epi_inclusion_map_iff f).mpr ‹_›

end TauCeti.AugmentedSimplexCategory

namespace AugmentedSimplexCategory

/-- A monomorphism cannot decrease ordinal cardinality. -/
lemma card_le_of_mono {X Y : AugmentedSimplexCategory} (f : X ⟶ Y) [Mono f] :
    X.card ≤ Y.card := by
  simpa using Fintype.card_le_of_injective (toOrderHom f) ((mono_iff_injective f).mp ‹_›)

/-- An epimorphism cannot increase ordinal cardinality. -/
lemma card_le_of_epi {X Y : AugmentedSimplexCategory} (f : X ⟶ Y) [Epi f] :
    Y.card ≤ X.card := by
  simpa using Fintype.card_le_of_surjective (toOrderHom f) ((epi_iff_surjective f).mp ‹_›)

/-- Every automorphism in `AugmentedSimplexCategory` is the identity. -/
lemma eq_id_of_isIso {X : AugmentedSimplexCategory} (f : X ⟶ X) [IsIso f] : f = 𝟙 X := by
  cases X with
  | star => exact WithInitial.starInitial.hom_ext _ _
  | of x =>
    obtain ⟨f', hf'⟩ := inclusion.map_surjective (X := x) (Y := x) f
    have : IsIso (inclusion.map f') := hf'.symm ▸ ‹_›
    have : IsIso f' := isIso_of_fully_faithful inclusion f'
    exact hf'.symm.trans ((congrArg inclusion.map (_root_.SimplexCategory.eq_id_of_isIso f')).trans
      (inclusion.map_id x))

/-- Every monic endomorphism in `AugmentedSimplexCategory` is the identity. -/
lemma eq_id_of_mono {X : AugmentedSimplexCategory} (f : X ⟶ X) [Mono f] : f = 𝟙 X := by
  cases X with
  | star => exact WithInitial.starInitial.hom_ext _ _
  | of x =>
    obtain ⟨f', hf'⟩ := inclusion.map_surjective (X := x) (Y := x) f
    have : Mono (inclusion.map f') := hf'.symm ▸ ‹_›
    have : Mono f' := inclusion.mono_of_mono_map this
    exact hf'.symm.trans ((congrArg inclusion.map (_root_.SimplexCategory.eq_id_of_mono f')).trans
      (inclusion.map_id x))

/-- Every epic endomorphism in `AugmentedSimplexCategory` is the identity. -/
lemma eq_id_of_epi {X : AugmentedSimplexCategory} (f : X ⟶ X) [Epi f] : f = 𝟙 X := by
  cases X with
  | star => exact WithInitial.starInitial.hom_ext _ _
  | of x =>
    obtain ⟨f', hf'⟩ := inclusion.map_surjective (X := x) (Y := x) f
    have : Epi (inclusion.map f') := hf'.symm ▸ ‹_›
    have : Epi f' := inclusion.epi_of_epi_map this
    exact hf'.symm.trans ((congrArg inclusion.map (_root_.SimplexCategory.eq_id_of_epi f')).trans
      (inclusion.map_id x))

end AugmentedSimplexCategory

namespace TauCeti.AugmentedSimplexCategory

open _root_.AugmentedSimplexCategory SimplexCategory

noncomputable instance : SplitEpiCategory AugmentedSimplexCategory where
  isSplitEpi_of_epi {X Y} f hf := by
    cases X with
    | star =>
      cases Y with
      | star => exact ⟨⟨𝟙 WithInitial.star, WithInitial.starInitial.hom_ext _ _⟩⟩
      | of y =>
        rw [WithInitial.starInitial.hom_ext f (WithInitial.starInitial.to (.of y))] at hf
        exact absurd hf (not_epi_starInitial_to_of y)
    | of x =>
      cases Y with
      | star => exact (f : PEmpty).elim
      | of y =>
        obtain ⟨f', hf'⟩ := inclusion.map_surjective (X := x) (Y := y) f
        have hepi : Epi (inclusion.map f') := hf'.symm ▸ hf
        have : Epi f' := inclusion.epi_of_epi_map hepi
        have := SplitEpiCategory.isSplitEpi_of_epi f'
        exact ⟨⟨inclusion.map (section_ f'),
          (congrArg (inclusion.map (section_ f') ≫ ·) hf'.symm).trans
            ((inclusion.map_comp _ _).symm.trans
              ((congrArg inclusion.map (IsSplitEpi.id f')).trans (inclusion.map_id y)))⟩⟩

instance : StrongEpiCategory AugmentedSimplexCategory :=
  ⟨fun f _ ↦ by have := isSplitEpi_of_epi f; infer_instance⟩

instance : Limits.HasStrongEpiMonoFactorisations AugmentedSimplexCategory :=
  Limits.HasStrongEpiMonoFactorisations.mk fun {X Y} f ↦ by
    cases X with
    | star =>
      have : Mono f := by
        rw [WithInitial.starInitial.hom_ext f (WithInitial.starInitial.to Y)]
        infer_instance
      exact
        { toMonoFactorisation :=
            { I := WithInitial.star
              m := f
              m_mono := ‹Mono f›
              e := 𝟙 WithInitial.star
              fac := Category.id_comp f } }
    | of x =>
      cases Y with
      | star => exact (f : PEmpty).elim
      | of y =>
        let f' : x ⟶ y := inclusion.preimage f
        let F := (Limits.HasStrongEpiMonoFactorisations.has_fac f').some
        exact
          { toMonoFactorisation :=
              { I := WithInitial.of F.I
                m := inclusion.map F.m
                m_mono := (mono_inclusion_map_iff F.m).mpr F.m_mono
                e := inclusion.map F.e
                fac := (inclusion.map_comp F.e F.m).symm.trans
                  ((congrArg inclusion.map F.fac).trans (inclusion.map_preimage f)) }
            e_strong_epi := strongEpi_of_epi (inclusion.map F.e) }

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

end TauCeti.AugmentedSimplexCategory

namespace AugmentedSimplexCategory

open TauCeti.AugmentedSimplexCategory

lemma ofCard_card (X : AugmentedSimplexCategory) : ofCard (card X) = X := by
  cases X <;> rfl

/-- An object of the augmented simplex category is determined by its cardinality. -/
lemma card_injective : Function.Injective card :=
  Function.LeftInverse.injective ofCard_card

end AugmentedSimplexCategory

namespace TauCeti.AugmentedSimplexCategory

open _root_.AugmentedSimplexCategory SimplexCategory

/-- `AugmentedSimplexCategory` is skeletal. -/
theorem skeletal : Skeletal AugmentedSimplexCategory := fun _ _ ⟨e⟩ ↦
  card_injective (le_antisymm (card_le_of_mono e.hom) (card_le_of_epi e.hom))

/-- In `AugmentedSimplexCategory`, a property of morphisms holding on identities and stable
under precomposition with codegeneracies holds for all epimorphisms. -/
theorem epi_induction {motive : MorphismProperty AugmentedSimplexCategory}
    (id : ∀ X, motive (𝟙 X))
    (σ_comp : ∀ {n : ℕ} {Y : AugmentedSimplexCategory} (g : .of ⦋n⦌ ⟶ Y) (i : Fin (n + 1)),
      motive g → motive (inclusion.map (_root_.SimplexCategory.σ i) ≫ g))
    {X Y : AugmentedSimplexCategory} (f : X ⟶ Y) [hf : Epi f] : motive f := by
  cases X with
  | star =>
    cases Y with
    | star =>
      rw [WithInitial.starInitial.hom_ext f (𝟙 WithInitial.star)]
      exact id WithInitial.star
    | of y =>
      rw [WithInitial.starInitial.hom_ext f (WithInitial.starInitial.to (.of y))] at hf
      exact absurd hf (not_epi_starInitial_to_of y)
  | of x =>
    cases Y with
    | star => exact (f : PEmpty).elim
    | of y =>
      obtain ⟨f', rfl⟩ := inclusion.map_surjective (X := x) (Y := y) f
      have : Epi f' := inclusion.epi_of_epi_map hf
      let W : MorphismProperty SimplexCategory := fun _ _ g ↦ motive (inclusion.map g)
      refine _root_.SimplexCategory.epi_induction (motive := W) (fun z ↦ ?_) (fun g i ih ↦ ?_) f'
      · dsimp only [W]
        rw [inclusion.map_id]
        exact id (inclusion.obj z)
      · dsimp only [W]
        rw [inclusion.map_comp]
        exact σ_comp (inclusion.map g) i ih

/-- In `AugmentedSimplexCategory`, a property of morphisms holding on identities, the initial
augmentation `∅ ⟶ [0]`, and stable under postcomposition with cofaces holds for all
monomorphisms. -/
theorem mono_induction {motive : MorphismProperty AugmentedSimplexCategory}
    (id : ∀ X, motive (𝟙 X))
    (star_to_zero : motive (WithInitial.starInitial.to (.of ⦋0⦌)))
    (comp_δ : ∀ {X : AugmentedSimplexCategory} {n : ℕ} (g : X ⟶ .of ⦋n⦌) (i : Fin (n + 2)),
      motive g → motive (g ≫ inclusion.map (_root_.SimplexCategory.δ i)))
    {X Y : AugmentedSimplexCategory} (f : X ⟶ Y) [hf : Mono f] : motive f := by
  cases X with
  | star =>
    cases Y with
    | star =>
      rw [WithInitial.starInitial.hom_ext f (𝟙 WithInitial.star)]
      exact id WithInitial.star
    | of y =>
      obtain ⟨n⟩ := y
      rw [WithInitial.starInitial.hom_ext f (WithInitial.starInitial.to (.of ⦋n⦌))]
      clear f hf
      induction n with
      | zero => exact star_to_zero
      | succ n ih =>
        rw [WithInitial.starInitial.hom_ext (WithInitial.starInitial.to (.of ⦋n + 1⦌))
          (WithInitial.starInitial.to (.of ⦋n⦌) ≫ inclusion.map (_root_.SimplexCategory.δ 0))]
        exact comp_δ _ 0 ih
  | of x =>
    cases Y with
    | star => exact (f : PEmpty).elim
    | of y =>
      obtain ⟨f', rfl⟩ := inclusion.map_surjective (X := x) (Y := y) f
      have : Mono f' := inclusion.mono_of_mono_map hf
      let W : MorphismProperty SimplexCategory := fun _ _ g ↦ motive (inclusion.map g)
      refine _root_.SimplexCategory.mono_induction (motive := W) (fun z ↦ ?_) (fun g i ih ↦ ?_) f'
      · dsimp only [W]
        rw [inclusion.map_id]
        exact id (inclusion.obj z)
      · dsimp only [W]
        rw [inclusion.map_comp]
        exact comp_δ (inclusion.map g) i ih

end TauCeti.AugmentedSimplexCategory
