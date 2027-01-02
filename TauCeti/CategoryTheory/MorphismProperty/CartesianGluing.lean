/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.MorphismProperty.Factorization

/-!
# Gluing functors along cartesian squares

Let `E₁` and `E₂` be two classes of arrows in `C`, drawn vertically and horizontally,
respectively. A functor on each class gives `CartesianGluingData` if the two assignments
agree on objects and take pullback squares with these sides to commutative squares in `D`.

Under the admissibility assumptions of Liu and Zheng, the two assignments agree on the
intersection. This follows first for monomorphisms by pulling them back along themselves,
then for arbitrary common arrows by applying the first case to their diagonals.
Consequently all commutative squares with the prescribed sides remain commutative.

If every arrow factors as a horizontal arrow followed by a vertical arrow,
`CartesianGluingData.glue` gives a functor on the whole category. To compare two
factorizations, pull back the vertical arrows and factor the map to that pullback.
The resulting bijection between gluing data and functors is
`CartesianGluingData.equivFunctor`.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Corollary 0.2, for ordinary target categories.
-/

public section

open CategoryTheory.Limits

universe u v w w'

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C] (E₁ E₂ : MorphismProperty C) (D : Type w) [Category.{w'} D]
  [E₁.ContainsIdentities] [E₂.ContainsIdentities]

/-- Functorial assignments on vertical and horizontal arrows that agree on objects and
carry pullback squares with vertical and horizontal sides to commutative squares. -/
structure CartesianGluingData where
  /-- The object assignment common to both directions. -/
  obj : C → D
  /-- The map on vertical arrows. -/
  vert {X Y : C} (f : X ⟶ Y) (hf : E₁ f) : obj X ⟶ obj Y
  /-- The map on horizontal arrows. -/
  horiz {X Y : C} (f : X ⟶ Y) (hf : E₂ f) : obj X ⟶ obj Y
  /-- The vertical assignment preserves identities. -/
  vert_id (X : C) : vert (𝟙 X) (E₁.id_mem X) = 𝟙 (obj X)
  /-- The horizontal assignment preserves identities. -/
  horiz_id (X : C) : horiz (𝟙 X) (E₂.id_mem X) = 𝟙 (obj X)
  /-- The vertical assignment preserves composition. -/
  vert_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (hf : E₁ f) (hg : E₁ g)
    (hfg : E₁ (f ≫ g)) : vert (f ≫ g) hfg = vert f hf ≫ vert g hg
  /-- The horizontal assignment preserves composition. -/
  horiz_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (hf : E₂ f) (hg : E₂ g)
    (hfg : E₂ (f ≫ g)) : horiz (f ≫ g) hfg = horiz f hf ≫ horiz g hg
  /-- The two assignments commute around pullback squares. -/
  comm_of_isPullback {W X Y Z : C} {top : W ⟶ X} {left : W ⟶ Y}
    {right : X ⟶ Z} {bottom : Y ⟶ Z} (sq : IsPullback top left right bottom)
    (ht : E₂ top) (hl : E₁ left) (hr : E₁ right) (hb : E₂ bottom) :
    horiz top ht ≫ vert right hr = vert left hl ≫ horiz bottom hb

namespace CartesianGluingData

attribute [simp] vert_id horiz_id

variable {D} in
/-- Restrict an ordinary functor to the two classes of arrows. -/
@[expose, simps]
def ofFunctor (F : C ⥤ D) : CartesianGluingData E₁ E₂ D where
  obj := F.obj
  vert f _ := F.map f
  horiz f _ := F.map f
  vert_id := F.map_id
  horiz_id := F.map_id
  vert_comp f g _ _ _ := F.map_comp f g
  horiz_comp f g _ _ _ := F.map_comp f g
  comm_of_isPullback sq _ _ _ _ := by rw [← F.map_comp, sq.w, F.map_comp]

variable {E₁ E₂ D} (G : CartesianGluingData E₁ E₂ D) {W X Y Z : C}

private lemma vert_comp_of_eq {f : X ⟶ Y} {g : Y ⟶ Z} {t : X ⟶ Z} (w : f ≫ g = t)
    (hf : E₁ f) (hg : E₁ g) (ht : E₁ t) : G.vert f hf ≫ G.vert g hg = G.vert t ht := by
  subst t
  exact (G.vert_comp _ _ hf hg ht).symm

private lemma horiz_comp_of_eq {f : X ⟶ Y} {g : Y ⟶ Z} {t : X ⟶ Z} (w : f ≫ g = t)
    (hf : E₂ f) (hg : E₂ g) (ht : E₂ t) : G.horiz f hf ≫ G.horiz g hg = G.horiz t ht := by
  subst t
  exact (G.horiz_comp _ _ hf hg ht).symm

/-- The assignments agree on common monomorphisms, since the two identity maps
exhibit the pullback of a monomorphism along itself. -/
lemma vert_eq_horiz_of_mono (f : X ⟶ Y) [Mono f] (hf₁ : E₁ f) (hf₂ : E₂ f) :
    G.vert f hf₁ = G.horiz f hf₂ := by
  have sq : IsPullback (𝟙 X) (𝟙 X) f f := .of_horiz_isIso_mono ⟨rfl⟩
  simpa using G.comm_of_isPullback sq (E₂.id_mem X) (E₁.id_mem X) hf₁ hf₂

section

variable [E₁.HasOfPostcompProperty E₁] [E₂.HasOfPostcompProperty E₂]
  [E₁.IsStableUnderBaseChangeAgainst E₂] [E₂.IsStableUnderBaseChangeAgainst E₁]

/-- For a map into a pullback, agreement on the comparison map suffices to transport
commutativity from the pullback to the given square. -/
private lemma comm_of_lift {top : W ⟶ X} {left : W ⟶ Y} {right : X ⟶ Z} {bottom : Y ⟶ Z}
    [HasPullback right bottom] (sq : CommSq top left right bottom)
    (ht : E₂ top) (hl : E₁ left) (hr : E₁ right) (hb : E₂ bottom)
    (agree : ∀ (hv : E₁ (pullback.lift top left sq.w)) (hh : E₂ (pullback.lift top left sq.w)),
      G.vert _ hv = G.horiz _ hh) :
    G.horiz top ht ≫ G.vert right hr = G.vert left hl ≫ G.horiz bottom hb := by
  let u := pullback.lift top left sq.w
  have : E₂.IsStableUnderBaseChangeAlong right :=
    IsStableUnderBaseChangeAgainst.isStableUnderBaseChangeAlong right hr
  have : E₁.IsStableUnderBaseChangeAlong bottom :=
    IsStableUnderBaseChangeAgainst.isStableUnderBaseChangeAlong bottom hb
  have hf := pullback_fst right bottom hb
  have hs := pullback_snd right bottom hr
  have hv : E₁ u := E₁.of_postcomp (W' := E₁) u _ hs (by simpa [u] using hl)
  have hh : E₂ u := E₂.of_postcomp (W' := E₂) u _ hf (by simpa [u] using ht)
  rw [← G.horiz_comp_of_eq (pullback.lift_fst top left sq.w) hh hf ht, Category.assoc,
    G.comm_of_isPullback (.of_hasPullback right bottom) hf hs hr hb,
    ← agree hv hh, ← Category.assoc, G.vert_comp_of_eq (pullback.lift_snd top left sq.w) hv hs hl]

/-- The two assignments agree on the intersection. The diagonal of a common arrow
is a common monomorphism by base change and cancellation. Only the pullback of the
arrow along itself is needed. -/
lemma vert_eq_horiz (f : X ⟶ Y) [HasPullback f f] (hf₁ : E₁ f) (hf₂ : E₂ f) :
    G.vert f hf₁ = G.horiz f hf₂ := by
  have sq : CommSq (𝟙 X) (𝟙 X) f f := ⟨rfl⟩
  simpa using G.comm_of_lift sq (E₂.id_mem X) (E₁.id_mem X) hf₁ hf₂
    (fun hv hh => G.vert_eq_horiz_of_mono (pullback.diagonal f) hv hh)

variable [E₁.HasPullbacksAgainst E₂]

/-- Commutation on pullbacks implies commutation on every square with the prescribed
vertical and horizontal sides. -/
lemma comm_of_commSq {top : W ⟶ X} {left : W ⟶ Y} {right : X ⟶ Z} {bottom : Y ⟶ Z}
    (sq : CommSq top left right bottom)
    (ht : E₂ top) (hl : E₁ left) (hr : E₁ right) (hb : E₂ bottom) :
    G.horiz top ht ≫ G.vert right hr = G.vert left hl ≫ G.horiz bottom hb :=
  have := hasPullback_ofHasPullbacksAgainst hr hb
  G.comm_of_lift sq ht hl hr hb fun hv hh =>
    have := hasPullback_ofHasPullbacksAgainst hv hh
    G.vert_eq_horiz _ hv hh

variable [E₁.IsStableUnderComposition] [E₁.IsStableUnderBaseChangeAgainst E₁]
  [HasFactorization E₂ E₁]

/-- Any two horizontal-vertical factorizations of the same morphism give the same
composite in the target category. Only the vertical class needs to be closed under
composition for this comparison. -/
lemma horiz_comp_vert_eq {q : X ⟶ W} {p : W ⟶ Y} {q' : X ⟶ Z} {p' : Z ⟶ Y}
    [HasPullback p p'] (e : q ≫ p = q' ≫ p')
    (hq : E₂ q) (hp : E₁ p) (hq' : E₂ q') (hp' : E₁ p') :
    G.horiz q hq ≫ G.vert p hp = G.horiz q' hq' ≫ G.vert p' hp' := by
  obtain ⟨A, u, v, w, hu, hv⟩ := factorizationData E₂ E₁ (pullback.lift q q' e)
  have aux {B : C} {a : X ⟶ B} {b : B ⟶ Y} {π : pullback p p' ⟶ B}
      (ha : E₂ a) (hb : E₁ b) (hπ : E₁ π) (h : u ≫ v ≫ π = a) :
      G.horiz a ha ≫ G.vert b hb =
        G.horiz u hu ≫ G.vert v hv ≫ G.vert π hπ ≫ G.vert b hb := by
    have hvπ := E₁.comp_mem v π hv hπ
    have sq : CommSq u (𝟙 X) (v ≫ π) a := ⟨h.trans (Category.id_comp a).symm⟩
    have hs := G.comm_of_commSq sq hu (E₁.id_mem X) hvπ ha
    rw [G.vert_id, Category.id_comp, G.vert_comp v π hv hπ hvπ] at hs
    rw [← hs, Category.assoc, Category.assoc]
  have : E₁.IsStableUnderBaseChangeAlong p :=
    IsStableUnderBaseChangeAgainst.isStableUnderBaseChangeAlong p hp
  have : E₁.IsStableUnderBaseChangeAlong p' :=
    IsStableUnderBaseChangeAgainst.isStableUnderBaseChangeAlong p' hp'
  have hf := pullback_fst p p' hp'
  have hs := pullback_snd p p' hp
  have hsp' := E₁.comp_mem _ p' hs hp'
  rw [aux hq hp hf (by rw [← Category.assoc, w, pullback.lift_fst]),
    aux hq' hp' hs (by rw [← Category.assoc, w, pullback.lift_snd]),
    G.vert_comp_of_eq pullback.condition hf hp hsp', G.vert_comp _ _ hs hp' hsp']

end

variable [HasPullbacks C] [E₁.IsStableUnderBaseChange] [E₂.IsStableUnderBaseChange]
  (h₁ : ∀ ⦃X Y Z : C⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₁ p → (E₁ (q ≫ p) ↔ E₁ q))
  (h₂ : ∀ ⦃X Y Z : C⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₂ p → (E₂ (q ≫ p) ↔ E₂ q))
  (hfac : ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
    ∃ (Z : C) (q : X ⟶ Z) (p : Z ⟶ Y), E₂ q ∧ E₁ p ∧ q ≫ p = f)

include h₁ h₂ hfac

/-- Glue the horizontal and vertical assignments to a functor on the whole category.
Its map on any given factorization is computed by `glue_map_comp`. -/
@[expose]
noncomputable def glue : C ⥤ D := by
  letI : E₁.HasOfPostcompProperty E₁ := ⟨fun f g hg => (h₁ f g hg).mp⟩
  letI : E₂.HasOfPostcompProperty E₂ := ⟨fun f g hg => (h₂ f g hg).mp⟩
  letI : E₁.IsStableUnderComposition := ⟨fun f g hf hg => (h₁ f g hg).mpr hf⟩
  letI : HasFactorization E₂ E₁ := ⟨fun f => by
    obtain ⟨Z, q, p, hq, hp, e⟩ := hfac f
    exact ⟨⟨Z, q, p, e, hq, hp⟩⟩⟩
  let m {X Y : C} (f : X ⟶ Y) :=
    let d := factorizationData E₂ E₁ f
    G.horiz d.i d.hi ≫ G.vert d.p d.hp
  have fac {X Y Z : C} {f : X ⟶ Y} {q : X ⟶ Z} {p : Z ⟶ Y} (e : q ≫ p = f)
      (hq : E₂ q) (hp : E₁ p) : m f = G.horiz q hq ≫ G.vert p hp := by
    let d := factorizationData E₂ E₁ f
    exact G.horiz_comp_vert_eq (d.fac.trans e.symm) d.hi d.hp hq hp
  refine
    { obj := G.obj
      map := m
      map_id := fun X => ?_
      map_comp := fun {X Y Z} f g => ?_ }
  · simpa using fac (Category.id_comp (𝟙 X)) (E₂.id_mem X) (E₁.id_mem X)
  · obtain ⟨A, q, p, hq, hp, rfl⟩ := hfac f
    obtain ⟨B, q', p', hq', hp', rfl⟩ := hfac g
    obtain ⟨M, a, b, ha, hb, e⟩ := hfac (p ≫ q')
    have w : (q ≫ a) ≫ b ≫ p' = (q ≫ p) ≫ q' ≫ p' := by
      rw [Category.assoc, ← Category.assoc a, e, Category.assoc, Category.assoc]
    have hqa := (h₂ q a ha).mpr hq
    have hbp := (h₁ b p' hp').mpr hb
    rw [fac w hqa hbp, fac rfl hq hp, fac rfl hq' hp', G.horiz_comp _ _ hq ha hqa,
      G.vert_comp _ _ hb hp' hbp, Category.assoc, ← Category.assoc (G.horiz a ha),
      G.comm_of_commSq ⟨e⟩ ha hp hb hq', Category.assoc, Category.assoc]

@[simp]
lemma glue_obj (X : C) : (G.glue h₁ h₂ hfac).obj X = G.obj X :=
  rfl

/-- The glued functor computes a morphism using any horizontal-vertical factorization. -/
lemma glue_map_comp (q : X ⟶ Z) (p : Z ⟶ Y) (hq : E₂ q) (hp : E₁ p) :
    (G.glue h₁ h₂ hfac).map (q ≫ p) = G.horiz q hq ≫ G.vert p hp := by
  unfold glue
  -- Reuse the factorization-independence proof in the definition of the functor.
  extract_lets _ fac
  exact fac rfl hq hp

/-- The glued functor recovers the horizontal assignment. -/
lemma glue_map_horiz (q : X ⟶ Y) (hq : E₂ q) :
    (G.glue h₁ h₂ hfac).map q = G.horiz q hq := by
  simpa using G.glue_map_comp h₁ h₂ hfac q (𝟙 Y) hq (E₁.id_mem Y)

/-- The glued functor recovers the vertical assignment. -/
lemma glue_map_vert (p : X ⟶ Y) (hp : E₁ p) :
    (G.glue h₁ h₂ hfac).map p = G.vert p hp := by
  simpa using G.glue_map_comp h₁ h₂ hfac (𝟙 X) p (E₂.id_mem X) hp

/-- Restricting the glued functor recovers both assignments. -/
@[simp]
lemma ofFunctor_glue : ofFunctor E₁ E₂ (G.glue h₁ h₂ hfac) = G := by
  have hv := fun {X Y : C} (f : X ⟶ Y) (hf : E₁ f) => G.glue_map_vert h₁ h₂ hfac f hf
  have hh := fun {X Y : C} (f : X ⟶ Y) (hf : E₂ f) => G.glue_map_horiz h₁ h₂ hfac f hf
  cases G
  unfold ofFunctor
  congr 1
  · funext X Y f hf
    exact hv f hf
  · funext X Y f hf
    exact hh f hf

/-- Gluing the restrictions of a functor recovers the functor. -/
@[simp]
lemma glue_ofFunctor (F : C ⥤ D) : (ofFunctor E₁ E₂ F).glue h₁ h₂ hfac = F := by
  refine Functor.ext (fun _ => rfl) (fun X Y f => ?_)
  change _ = 𝟙 (F.obj X) ≫ F.map f ≫ 𝟙 (F.obj Y)
  obtain ⟨Z, q, p, hq, hp, rfl⟩ := hfac f
  simpa using! (ofFunctor E₁ E₂ F).glue_map_comp h₁ h₂ hfac q p hq hp

variable (D) in
/-- Gluing data with values in an ordinary category are in bijection with functors
on the whole source category. -/
@[expose, simps apply symm_apply]
noncomputable def equivFunctor : CartesianGluingData E₁ E₂ D ≃ (C ⥤ D) where
  toFun G := G.glue h₁ h₂ hfac
  invFun := ofFunctor E₁ E₂
  left_inv G := G.ofFunctor_glue h₁ h₂ hfac
  right_inv := glue_ofFunctor h₁ h₂ hfac

end CartesianGluingData

end CategoryTheory.MorphismProperty
