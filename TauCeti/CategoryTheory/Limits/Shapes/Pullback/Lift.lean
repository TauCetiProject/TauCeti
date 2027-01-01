/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Mono

/-!
# Lifts into a pullback

If a map `r : W ⟶ pullback f₁ f₂` has components `u` and `v`, and a map `l : P ⟶ W` satisfies
`l ≫ r = pullback.lift b₁ b₂ hb`, then `l ≫ u = b₁` and `l ≫ v = b₂`
(`CategoryTheory.Limits.comp_eq_of_comp_eq_pullback_lift`). This extracts both components of a
lifting problem into a pullback in one step.

For a morphism `i : Y' ⟶ Y` over a monomorphism `ι : S' ⟶ S` through which `E ⟶ S` factors, a
morphism `g` out of `Y'` which restricts to `v` along `r : Y' ×_{S'} E ⟶ Y ×_S E` agrees with `v` on
every object mapping compatibly to `Y'` and to `Y ×_S E`
(`CategoryTheory.Limits.pullback.comp_eq_comp_of_comp_fst_eq`).

For a pullback square, `CategoryTheory.IsPullback.isIso_pullbackLift` shows that the canonical
lift from its vertex to the chosen pullback is an isomorphism.

For `α : U ⟶ T`, the induced map `U ×_S S' ⟶ T ×_S S'` is the base change of `α` along the
projection `T ×_S S' ⟶ T` (`CategoryTheory.IsPullback.pullbackLift_fst_comp`).
If `U' = U ×_T T'` and `T'` maps to `T ×_S S'`, then `U'` is also the base change along `U ⟶ T` of
this map, with target `U ×_S S'` (`CategoryTheory.IsPullback.pullbackLift_pullbackLift`).
The same holds with the factors of the targets swapped, for the induced maps `S' ×_S U ⟶ T ×_S S'`
(`CategoryTheory.IsPullback.pullbackLift_snd_comp`) and `U' ⟶ S' ×_S U`
(`CategoryTheory.IsPullback.pullbackLift_pullbackLift_snd`).

If `T'` maps compatibly to two objects `T` and `S'` over `S`, then a base change to `T'` of
`X ×_S T ⟶ T` is also a base change of `X ×_S S' ⟶ S'`
(`CategoryTheory.IsPullback.lift_of_comp_eq`).

If `B ⟶ R ⟶ V` factors through a monomorphism `V₀ ⟶ V`, then for `V₀ ⟶ X` and `E ⟶ X` the induced
map `B ×_X E ⟶ R ×_V (V₀ ×_X E)` is the base change of `B ⟶ R`
(`CategoryTheory.IsPullback.pullbackLift_fst_comp_of_mono`).

A morphism `e : P ⟶ P'` over `S` induces a morphism `CategoryTheory.IsPullback.baseChangeMap` over
`T` from any base change of `P` along `T ⟶ S` to any base change of `P'`.

A commutative square is a pullback square if and only if every compatible pair `a : T ⟶ X`,
`b : T ⟶ Y` lifts uniquely (`CategoryTheory.IsPullback.iff_existsUnique`).
-/

public section

namespace CategoryTheory.Limits

variable {C : Type*} [Category* C]

attribute [local instance] hasPullback_symmetry in
/-- Equality on a pullback is symmetric in the two factors. -/
theorem pullback.fst_comp_eq_snd_comp_symm
    {X Y Z W : C} {f : X ⟶ Z} {g : Y ⟶ Z}
    [HasPullback f g] {p : X ⟶ W} {q : Y ⟶ W}
    (h : pullback.fst f g ≫ p = pullback.snd f g ≫ q) :
    pullback.fst g f ≫ q = pullback.snd g f ≫ p := by
  have := congrArg ((pullbackSymmetry g f).hom ≫ ·) h
  simpa [Category.assoc] using this.symm

/-- A map `l` whose composite with a map `r` into a pullback is `pullback.lift b₁ b₂ hb` has
composites `b₁` and `b₂` with the components `u` and `v` of `r`. -/
theorem comp_eq_of_comp_eq_pullback_lift {P W Y₁ Y₂ Z : C} {f₁ : Y₁ ⟶ Z} {f₂ : Y₂ ⟶ Z}
    [HasPullback f₁ f₂] {r : W ⟶ pullback f₁ f₂} {u : W ⟶ Y₁} {v : W ⟶ Y₂}
    (hu : r ≫ pullback.fst _ _ = u) (hv : r ≫ pullback.snd _ _ = v) {l : P ⟶ W} {b₁ : P ⟶ Y₁}
    {b₂ : P ⟶ Y₂} {hb : b₁ ≫ f₁ = b₂ ≫ f₂} (h : l ≫ r = pullback.lift b₁ b₂ hb) :
    l ≫ u = b₁ ∧ l ≫ v = b₂ :=
  ⟨by rw [← hu, ← Category.assoc, h, pullback.lift_fst],
    by rw [← hv, ← Category.assoc, h, pullback.lift_snd]⟩

/-- Let `i : Y' ⟶ Y` lie over a monomorphism `ι : S' ⟶ S` through which `j : E ⟶ S` factors as
`j' ≫ ι = j`, and let `r : Y' ×_{S'} E ⟶ Y ×_S E` be the induced morphism. If `g : Y' ⟶ Z` restricts
to `r ≫ v` on `Y' ×_{S'} E`, then `g` and `v : Y ×_S E ⟶ Z` agree on every object `T` mapping
compatibly to `Y'` and to `Y ×_S E`. -/
theorem pullback.comp_eq_comp_of_comp_fst_eq {S S' Y Y' E Z T : C} {f : Y ⟶ S} {j : E ⟶ S}
    {f' : Y' ⟶ S'} {j' : E ⟶ S'} [HasPullback f j] [HasPullback f' j'] {ι : S' ⟶ S} [Mono ι]
    {i : Y' ⟶ Y} (hj : j' ≫ ι = j) (hi : i ≫ f = f' ≫ ι) {r : pullback f' j' ⟶ pullback f j}
    (hr₁ : r ≫ pullback.fst f j = pullback.fst f' j' ≫ i)
    (hr₂ : r ≫ pullback.snd f j = pullback.snd f' j') {g : Y' ⟶ Z} {v : pullback f j ⟶ Z}
    (hg : pullback.fst f' j' ≫ g = r ≫ v) {b : T ⟶ Y'} {c : T ⟶ pullback f j}
    (hbc : c ≫ pullback.fst f j = b ≫ i) : b ≫ g = c ≫ v := by
  let d : T ⟶ pullback f' j' := pullback.lift b (c ≫ pullback.snd f j) (by
    rw [← cancel_mono ι, Category.assoc, ← hi, ← reassoc_of% hbc, pullback.condition,
      Category.assoc, Category.assoc, hj])
  have hd : d ≫ r = c := by
    apply pullback.hom_ext
    · rw [Category.assoc, hr₁, pullback.lift_fst_assoc, hbc]
    · rw [Category.assoc, hr₂, pullback.lift_snd]
  rw [← hd, Category.assoc, ← hg, pullback.lift_fst_assoc]

/-- The comparison from a pullback square to the chosen pullback is an isomorphism. -/
theorem _root_.CategoryTheory.IsPullback.isIso_pullbackLift {P X Y Z : C}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} [HasPullback f g]
    (h : IsPullback fst snd f g) : IsIso (pullback.lift fst snd h.w) := by
  have hh : h.isoPullback.hom = pullback.lift fst snd h.w := by
    apply pullback.hom_ext <;> simp
  rw [← hh]
  infer_instance

/-- For `α : U ⟶ T`, the induced map `U ×_S S' ⟶ T ×_S S'` is the base change of `α` along the
projection `T ×_S S' ⟶ T`. This is `CategoryTheory.IsPullback.pullback_lift` for the chosen
pullback `U ×_S S'`. -/
theorem _root_.CategoryTheory.IsPullback.pullbackLift_fst_comp {S S' T U : C} (α : U ⟶ T)
    (g : T ⟶ S) (p : S' ⟶ S) [HasPullback g p] [HasPullback (α ≫ g) p] :
    IsPullback (pullback.lift (pullback.fst (α ≫ g) p ≫ α) (pullback.snd _ _)
      (by rw [Category.assoc, pullback.condition])) (pullback.fst _ _) (pullback.fst g p) α :=
  (IsPullback.of_hasPullback (α ≫ g) p).pullback_lift

/-- **Base change of a map into a pullback.** Let `t : T' ⟶ S'` and `i : T' ⟶ T` define a map
`T' ⟶ T ×_S S'`, and let `U'` be the base change of `T'` along `α : U ⟶ T`. Then the induced map
`U' ⟶ U ×_S S'` is the base change of `T' ⟶ T ×_S S'` along `U ×_S S' ⟶ T ×_S S'`. -/
theorem _root_.CategoryTheory.IsPullback.pullbackLift_pullbackLift {S S' T T' U U' : C}
    {p : S' ⟶ S} {g : T ⟶ S} {i : T' ⟶ T} {t : T' ⟶ S'} {α : U ⟶ T} {i' : U' ⟶ U} {β : U' ⟶ T'}
    [HasPullback g p] [HasPullback (α ≫ g) p] (h : IsPullback β i' i α) (ht : t ≫ p = i ≫ g) :
    IsPullback β (pullback.lift i' (β ≫ t) (by rw [Category.assoc, ht, h.w_assoc]))
      (pullback.lift i t ht.symm)
      (pullback.lift (pullback.fst (α ≫ g) p ≫ α) (pullback.snd _ _)
        (by rw [Category.assoc, pullback.condition])) :=
  .of_bot (by simpa using h) (by apply pullback.hom_ext <;> simp [h.w])
    (.pullbackLift_fst_comp α g p)

/-- For `α : U ⟶ T`, the induced map `S' ×_S U ⟶ T ×_S S'` is the base change of `α` along the
projection `T ×_S S' ⟶ T`. This is `CategoryTheory.IsPullback.pullback_lift` for the
chosen pullback `S' ×_S U` with its factors swapped. -/
theorem _root_.CategoryTheory.IsPullback.pullbackLift_snd_comp {S S' T U : C} (α : U ⟶ T)
    (g : T ⟶ S) (p : S' ⟶ S) [HasPullback g p] [HasPullback p (α ≫ g)] :
    IsPullback (pullback.lift (pullback.snd p (α ≫ g) ≫ α) (pullback.fst _ _)
      (by rw [Category.assoc, ← pullback.condition])) (pullback.snd _ _) (pullback.fst g p) α :=
  (IsPullback.of_hasPullback p (α ≫ g)).flip.pullback_lift

/-- **Base change of a map into a pullback, with the factors swapped.** Let `i : T' ⟶ T ×_S S'`,
and let `U'` be the base change of `T'` along `α : U ⟶ T`. Then the induced map
`U' ⟶ S' ×_S U` is the base change of `i` along `S' ×_S U ⟶ T ×_S S'`. -/
theorem _root_.CategoryTheory.IsPullback.pullbackLift_pullbackLift_snd {S S' T T' U U' : C}
    {p : S' ⟶ S} {g : T ⟶ S} {α : U ⟶ T} [HasPullback g p] [HasPullback p (α ≫ g)]
    {i : T' ⟶ pullback g p} {i' : U' ⟶ U} {β : U' ⟶ T'}
    (h : IsPullback β i' (i ≫ pullback.fst g p) α) :
    IsPullback (pullback.lift (β ≫ i ≫ pullback.snd g p) i'
        (by simpa [← pullback.condition] using h.w =≫ g))
      β (pullback.lift (pullback.snd p (α ≫ g) ≫ α) (pullback.fst _ _)
        (by rw [Category.assoc, ← pullback.condition])) i := by
  refine .of_right (by simpa using h.flip) (by apply pullback.hom_ext <;> simp [h.w])
    (IsPullback.pullbackLift_snd_comp α g p).flip

/-- **Changing the intermediate base.** Let `P` and `P'` be the base changes of `f : X ⟶ S` along
`g : T ⟶ S` and `b : S' ⟶ S`, and let `s : T' ⟶ T` and `u : T' ⟶ S'` agree over `S`. Then a base
change `E` of `P ⟶ T` along `s` is also a base change of `P' ⟶ S'` along `u`. -/
theorem _root_.CategoryTheory.IsPullback.lift_of_comp_eq {S S' T T' X P P' E : C} {f : X ⟶ S}
    {g : T ⟶ S} {b : S' ⟶ S} {s : T' ⟶ T} {u : T' ⟶ S'} {p : P ⟶ X} {q : P ⟶ T} {p' : P' ⟶ X}
    {q' : P' ⟶ S'} {fst : E ⟶ P} {snd : E ⟶ T'} (h : IsPullback fst snd q s)
    (hP : IsPullback p q f g) (hP' : IsPullback p' q' f b) (w : u ≫ b = s ≫ g) :
    IsPullback (hP'.lift (fst ≫ p) (snd ≫ u)
      (by rw [Category.assoc, Category.assoc, hP.w, h.w_assoc, w])) snd q' u :=
  .of_right' (w ▸ h.paste_horiz hP) hP'

/-- Let `ι : B ⟶ R` and `s : R ⟶ V` be such that `ι ≫ s` factors as `σ : B ⟶ V₀` followed by a
monomorphism `j : V₀ ⟶ V`. For `x : V₀ ⟶ X` and `e : E ⟶ X`, the induced morphism
`B ×_X E ⟶ R ×_V (V₀ ×_X E)` is the base change of `ι` along the first projection. -/
theorem _root_.CategoryTheory.IsPullback.pullbackLift_fst_comp_of_mono {R V B V₀ X E : C}
    {ι : B ⟶ R} {s : R ⟶ V} {σ : B ⟶ V₀} {j : V₀ ⟶ V} [Mono j] (h : ι ≫ s = σ ≫ j) (x : V₀ ⟶ X)
    (e : E ⟶ X) [HasPullback x e] [HasPullback (σ ≫ x) e] [HasPullback s (pullback.fst x e ≫ j)] :
    IsPullback
      (pullback.lift (pullback.fst (σ ≫ x) e ≫ ι)
        (pullback.lift (pullback.fst (σ ≫ x) e ≫ σ) (pullback.snd _ _)
          (by rw [Category.assoc, pullback.condition])) (by simp [h]) :
        pullback (σ ≫ x) e ⟶ pullback s (pullback.fst x e ≫ j))
      (pullback.fst (σ ≫ x) e) (pullback.fst s (pullback.fst x e ≫ j)) ι := by
  have h₁ := (IsPullback.pullbackLift_fst_comp σ x e).comp_mono j
  rw [← h] at h₁
  exact h₁.flip.pullback_lift

section BaseChangeMap

variable {S T P P' Q Q' : C} {p : P ⟶ S} {p' : P' ⟶ S} {t : T ⟶ S} {q : Q ⟶ P} {r : Q ⟶ T}
  {q' : Q' ⟶ P'} {r' : Q' ⟶ T}

/-- **The base change of a morphism over `S`, for arbitrary pullback squares.** Let `Q` and `Q'` be
base changes of `P` and `P'` along `t : T ⟶ S`. A morphism `e : P ⟶ P'` over `S` induces a morphism
`Q ⟶ Q'` over `T`. For the chosen pullbacks this is a case of `CategoryTheory.Limits.pullback.map`.
-/
noncomputable def _root_.CategoryTheory.IsPullback.baseChangeMap (H : IsPullback q r p t)
    (H' : IsPullback q' r' p' t) (e : P ⟶ P') (he : e ≫ p' = p) : Q ⟶ Q' :=
  H'.lift (q ≫ e) r (by rw [Category.assoc, he, H.w])

/-- The base change of `e : P ⟶ P'` is the lift to `Q'` of `q ≫ e` and `r`. -/
theorem _root_.CategoryTheory.IsPullback.baseChangeMap_def (H : IsPullback q r p t)
    (H' : IsPullback q' r' p' t) (e : P ⟶ P') (he : e ≫ p' = p) :
    H.baseChangeMap H' e he = H'.lift (q ≫ e) r (by rw [Category.assoc, he, H.w]) :=
  (rfl)

@[reassoc (attr := simp)]
theorem _root_.CategoryTheory.IsPullback.baseChangeMap_fst (H : IsPullback q r p t)
    (H' : IsPullback q' r' p' t) (e : P ⟶ P') (he : e ≫ p' = p) :
    H.baseChangeMap H' e he ≫ q' = q ≫ e :=
  H'.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem _root_.CategoryTheory.IsPullback.baseChangeMap_snd (H : IsPullback q r p t)
    (H' : IsPullback q' r' p' t) (e : P ⟶ P') (he : e ≫ p' = p) :
    H.baseChangeMap H' e he ≫ r' = r :=
  H'.lift_snd _ _ _

/-- To compute the composite of `z : Z ⟶ Q` with the base change of `e`, compare the two components
of `z ≫ H.baseChangeMap H' e he` and of the expected value `z'`. -/
theorem _root_.CategoryTheory.IsPullback.comp_baseChangeMap (H : IsPullback q r p t)
    (H' : IsPullback q' r' p' t) {e : P ⟶ P'} (he : e ≫ p' = p) {Z : C} {z : Z ⟶ Q} {z' : Z ⟶ Q'}
    (h₁ : z ≫ q ≫ e = z' ≫ q') (h₂ : z ≫ r = z' ≫ r') : z ≫ H.baseChangeMap H' e he = z' :=
  H'.hom_ext (by simpa using h₁) (by simpa using h₂)

/-- The base change of `e : P ⟶ P'` along `t : T ⟶ S` is also the base change of `e` along the
projection `Q' ⟶ P'`. -/
theorem _root_.CategoryTheory.IsPullback.isPullback_baseChangeMap (H : IsPullback q r p t)
    (H' : IsPullback q' r' p' t) {e : P ⟶ P'} (he : e ≫ p' = p) :
    IsPullback q (H.baseChangeMap H' e he) e q' :=
  H.of_bot_of_comp_eq H' he (H.baseChangeMap_fst H' e he) (H.baseChangeMap_snd H' e he)

@[simp]
theorem _root_.CategoryTheory.IsPullback.baseChangeMap_id (H : IsPullback q r p t) :
    H.baseChangeMap H (𝟙 P) (Category.id_comp p) = 𝟙 Q :=
  H.hom_ext (by simp) (by simp)

/-- Base change of morphisms over `S` is compatible with composition. -/
@[reassoc (attr := simp)]
theorem _root_.CategoryTheory.IsPullback.baseChangeMap_comp {P'' Q'' : C} {p'' : P'' ⟶ S}
    {q'' : Q'' ⟶ P''} {r'' : Q'' ⟶ T} (H : IsPullback q r p t) (H' : IsPullback q' r' p' t)
    (H'' : IsPullback q'' r'' p'' t) {e : P ⟶ P'} (he : e ≫ p' = p) {e' : P' ⟶ P''}
    (he' : e' ≫ p'' = p') :
    H.baseChangeMap H' e he ≫ H'.baseChangeMap H'' e' he' =
      H.baseChangeMap H'' (e ≫ e') (by rw [Category.assoc, he', he]) :=
  H''.hom_ext (by simp) (by simp)

end BaseChangeMap

/-- **Pullback squares by their points.** A commutative square is a pullback square if and only if
every pair of morphisms `a : T ⟶ X` and `b : T ⟶ Y` with `a ≫ f = b ≫ g` lifts to a unique
`p : T ⟶ P`. -/
theorem _root_.CategoryTheory.IsPullback.iff_existsUnique {P X Y Z : C} {fst : P ⟶ X}
    {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (w : fst ≫ f = snd ≫ g) :
    IsPullback fst snd f g ↔ ∀ ⦃T : C⦄ (a : T ⟶ X) (b : T ⟶ Y), a ≫ f = b ≫ g →
      ∃! p : T ⟶ P, p ≫ fst = a ∧ p ≫ snd = b := by
  refine ⟨fun h T a b hab ↦ existsUnique_of_exists_of_unique (h.exists_lift a b hab)
    fun p q hp hq ↦ h.hom_ext (hp.1.trans hq.1.symm) (hp.2.trans hq.2.symm), fun h ↦ ?_⟩
  exact .mk' w (fun T φ φ' h₁ h₂ ↦ (h (φ' ≫ fst) (φ' ≫ snd) (by simp [w])).unique ⟨h₁, h₂⟩
    ⟨rfl, rfl⟩) fun T a b hab ↦ (h a b hab).exists

end CategoryTheory.Limits
