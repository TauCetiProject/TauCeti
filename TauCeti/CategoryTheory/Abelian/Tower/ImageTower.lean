/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Images
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Subobject.Limits
public import TauCeti.CategoryTheory.Preadditive.Tower.Lim
import TauCeti.CategoryTheory.Functor.InverseSystem

/-!
# The image towers of a tower and Boardman's `Q` and `RQ`

Let `A : ℕᵒᵖ ⥤ C` be a tower `A⁰ ← A¹ ← A² ← ⋯` in an abelian category, with transitions
`i : A^{s+1} ⟶ A^s`. For each `s`, the images `Im^r A^s = im(i^r : A^{s+r} ⟶ A^s)` decrease with
`r` and form the *image tower* `r ↦ Im^r A^s` (`CategoryTheory.Functor.imageTower`), with the
inclusions as transitions. The transition `i : A^{s+1} ⟶ A^s` maps `Im^r A^{s+1}` into
`Im^{r+1} A^s ⊆ Im^r A^s`, which gives morphisms of towers `imageTower A (s + 1) ⟶ imageTower A s`
(`CategoryTheory.Functor.imageTowerMap`).

With countable products, put `Q^s = lim_r Im^r A^s` and `RQ^s = lim¹_r Im^r A^s`, the kernel and
cokernel of the product–difference maps (`CategoryTheory.Functor.towerLim`,
`CategoryTheory.Functor.towerLimOne`). They form towers `s ↦ Q^s` and `s ↦ RQ^s`
(`CategoryTheory.Functor.boardmanQ`, `CategoryTheory.Functor.boardmanRQ`). These are the terms of
Boardman's double-tower sequence `0 ⟶ lim¹_s Q^s ⟶ lim¹_s A^s ⟶ lim_s RQ^s ⟶ 0`
(Helle–Rognes, the sequence (3.1)), which is not proved here.

We prove:

* if `A` is pro-zero, for instance zero from some index on, then every image tower is pro-zero, so
  `Q^s = RQ^s = 0` (`CategoryTheory.Functor.IsProZero.isZero_boardmanQ_obj`,
  `CategoryTheory.Functor.IsProZero.isZero_boardmanRQ_obj`), and the outer terms `lim¹_s Q^s` and
  `lim_s RQ^s` vanish (`CategoryTheory.Functor.IsProZero.isZero_towerLimOne_boardmanQ`,
  `CategoryTheory.Functor.IsProZero.isZero_towerLim_boardmanRQ`);
* if the transitions of `A` are isomorphisms, the image towers have isomorphisms as transitions, so
  `RQ^s = 0` (`CategoryTheory.Functor.isZero_boardmanRQ_obj_of_isIso`), the transitions of `Q` are
  isomorphisms (`CategoryTheory.Functor.isIso_boardmanQ_map_of_isIso`), and again
  `lim¹_s Q^s = lim_s RQ^s = 0` (`CategoryTheory.Functor.isZero_towerLimOne_boardmanQ_of_isIso`,
  `CategoryTheory.Functor.isZero_towerLim_boardmanRQ_of_isIso`).

In a replete category, if the transitions `Q^{s+1} ⟶ Q^s` are epimorphisms, every projection
`lim_s Q^s ⟶ Q^s` is an epimorphism (Helle–Rognes, Lemma 3.15 (c)): this is
`TauCeti.IsReplete.epi_π_app` for the tower `A.boardmanQ`.

## References

* G. O. Helle and J. Rognes, *Boardman's whole-plane obstruction group for Cartan–Eilenberg
  systems*, Documenta Math. 24 (2019), the sequence (3.1) and Lemma 3.15 (c).
-/

public section

noncomputable section

namespace CategoryTheory.Functor

open Limits Opposite

variable {C : Type*} [Category* C] [Abelian C] (A : ℕᵒᵖ ⥤ C)

/-- The composite transition `i^r : A^{s+r} ⟶ A^s` of a tower. -/
abbrev towerIter (s r : ℕ) : A.obj (op (s + r)) ⟶ A.obj (op s) :=
  A.map (homOfLE (Nat.le_add_right s r)).op

/-- The image `Im^r A^s` of `i^r : A^{s+r} ⟶ A^s`, as a subobject of `A^s`. -/
abbrev towerImage (s r : ℕ) : Subobject (A.obj (op s)) :=
  imageSubobject (A.towerIter s r)

omit [Abelian C] in
/-- The composite `A^{s+r+1} ⟶ A^{s+r} ⟶ A^s` is `i^{r+1}`. -/
lemma towerIter_succ (s r : ℕ) :
    A.map (homOfLE (Nat.le_succ (s + r))).op ≫ A.towerIter s r = A.towerIter s (r + 1) :=
  A.map_homOfLE_op_comp_map_homOfLE_op _ _

/-- `Im^{r+1} A^s` is the image of the composite `A^{s+r+1} ⟶ A^{s+r} ⟶ A^s`. -/
lemma towerImage_succ (s r : ℕ) : A.towerImage s (r + 1) =
    imageSubobject (A.map (homOfLE (Nat.le_succ (s + r))).op ≫ A.towerIter s r) := by
  simp only [towerImage, towerIter_succ]

/-- The images `Im^r A^s` decrease with `r`. -/
lemma towerImage_antitone (s : ℕ) : Antitone (A.towerImage s) :=
  antitone_nat_of_succ_le fun r ↦ by
    rw [towerImage_succ]
    exact imageSubobject_comp_le _ _

/-- The *image tower* `r ↦ Im^r A^s` of a tower `A` at `s`, with the inclusions as transitions. -/
@[expose, simps]
def imageTower (s : ℕ) : ℕᵒᵖ ⥤ C where
  obj r := (A.towerImage s r.unop : C)
  map f := Subobject.ofLE _ _ (A.towerImage_antitone s (leOfHom f.unop))
  map_id _ := Subobject.ofLE_refl _
  map_comp _ _ := (Subobject.ofLE_comp_ofLE _ _ _ _ _).symm

/-- The square `i^r_{s+1} ≫ i = i ≫ i^r_s` of composite transitions. -/
@[expose]
def towerIterSq (s r : ℕ) : Arrow.mk (A.towerIter (s + 1) r) ⟶ Arrow.mk (A.towerIter s r) :=
  Arrow.homMk' (A.map (homOfLE (by lia : s + r ≤ s + 1 + r)).op)
    (A.map (homOfLE (Nat.le_succ s)).op) (by
      simp only [towerIter, map_homOfLE_op_comp_map_homOfLE_op])

/-- The morphism `Im^r A^{s+1} ⟶ Im^r A^s` induced by `i : A^{s+1} ⟶ A^s`. -/
@[expose]
def imageTowerMapApp (s r : ℕ) : (A.towerImage (s + 1) r : C) ⟶ (A.towerImage s r : C) :=
  imageSubobjectMap (A.towerIterSq s r)

@[reassoc (attr := simp)]
lemma imageTowerMapApp_arrow (s r : ℕ) :
    A.imageTowerMapApp s r ≫ (A.towerImage s r).arrow =
      (A.towerImage (s + 1) r).arrow ≫ A.map (homOfLE (Nat.le_succ s)).op :=
  imageSubobjectMap_arrow _

/-- The morphism of image towers `(r ↦ Im^r A^{s+1}) ⟶ (r ↦ Im^r A^s)` induced by the transition
`i : A^{s+1} ⟶ A^s`. -/
@[expose, simps]
def imageTowerMap (s : ℕ) : A.imageTower (s + 1) ⟶ A.imageTower s where
  app r := A.imageTowerMapApp s r.unop
  naturality _ r' _ := by
    apply (cancel_mono (A.towerImage s r'.unop).arrow).1
    change (Subobject.ofLE _ _ _ ≫ A.imageTowerMapApp s _) ≫ _ =
      (A.imageTowerMapApp s _ ≫ Subobject.ofLE _ _ _) ≫ _
    rw [Category.assoc, Category.assoc, imageTowerMapApp_arrow, Subobject.ofLE_arrow_assoc,
      Subobject.ofLE_arrow, imageTowerMapApp_arrow]

variable [HasCountableProducts C]

/-- Boardman's tower `s ↦ Q^s = lim_r Im^r A^s`, with the transitions induced by those of `A`. -/
@[expose]
def boardmanQ : ℕᵒᵖ ⥤ C :=
  ofOpSequence (X := fun s ↦ (A.imageTower s).towerLim) fun s ↦ towerLimMap (A.imageTowerMap s)

/-- Boardman's tower `s ↦ RQ^s = lim¹_r Im^r A^s`, with the transitions induced by those of `A`. -/
@[expose]
def boardmanRQ : ℕᵒᵖ ⥤ C :=
  ofOpSequence (X := fun s ↦ (A.imageTower s).towerLimOne) fun s ↦
    towerLimOneMap (A.imageTowerMap s)

@[simp]
lemma boardmanQ_obj (s : ℕ) : A.boardmanQ.obj (op s) = (A.imageTower s).towerLim :=
  rfl

@[simp]
lemma boardmanRQ_obj (s : ℕ) : A.boardmanRQ.obj (op s) = (A.imageTower s).towerLimOne :=
  rfl

/-- The transition `Q^{s+1} ⟶ Q^s` is induced by the morphism of image towers. -/
lemma boardmanQ_map_succ (s : ℕ) :
    A.boardmanQ.map (homOfLE (Nat.le_succ s)).op = towerLimMap (A.imageTowerMap s) :=
  ofOpSequence_map_homOfLE_succ _ _

/-- The transition `RQ^{s+1} ⟶ RQ^s` is induced by the morphism of image towers. -/
lemma boardmanRQ_map_succ (s : ℕ) :
    A.boardmanRQ.map (homOfLE (Nat.le_succ s)).op = towerLimOneMap (A.imageTowerMap s) :=
  ofOpSequence_map_homOfLE_succ _ _

variable {A}

omit [HasCountableProducts C] in
/-- If `A` is pro-zero, every image tower `r ↦ Im^r A^s` is pro-zero: `Im^r A^s` is the image of
`i^r`, which vanishes for large `r`. -/
theorem IsProZero.isProZero_imageTower (hA : A.IsProZero) (s : ℕ) :
    (A.imageTower s).IsProZero := by
  refine (isProZero_iff_forall_exists_le _).2 fun r ↦ ?_
  obtain ⟨m, hsm, hm⟩ := (isProZero_iff_forall_exists_le A).1 hA s
  refine ⟨max r (m - s), le_max_left _ _, ?_⟩
  -- `Im^{r'} A^s = 0` for `r' = max r (m - s)`, since `i^{r'}` factors through `A^m ⟶ A^s = 0`.
  have hzero : A.towerIter s (max r (m - s)) = 0 := by
    rw [towerIter, ← A.map_homOfLE_op_comp_map_homOfLE_op hsm
      (by lia : m ≤ s + max r (m - s)), hm, comp_zero]
  have hbot : A.towerImage s (max r (m - s)) = ⊥ := by
    simp only [towerImage, hzero, imageSubobject_zero]
  rw [← Subobject.mk_arrow (A.towerImage s (max r (m - s))), Subobject.mk_eq_bot_iff_zero] at hbot
  apply (cancel_mono (A.towerImage s r).arrow).1
  exact (Subobject.ofLE_arrow _).trans (hbot.trans zero_comp.symm)

/-- If `A` is pro-zero, then `Q^s = lim_r Im^r A^s = 0`. -/
theorem IsProZero.isZero_boardmanQ_obj (hA : A.IsProZero) (s : ℕ) :
    IsZero (A.boardmanQ.obj (op s)) :=
  (hA.isProZero_imageTower s).isZero_towerLim

/-- If `A` is pro-zero, then `RQ^s = lim¹_r Im^r A^s = 0`. -/
theorem IsProZero.isZero_boardmanRQ_obj (hA : A.IsProZero) (s : ℕ) :
    IsZero (A.boardmanRQ.obj (op s)) :=
  (hA.isProZero_imageTower s).isZero_towerLimOne

omit [HasCountableProducts C] in
/-- If the transitions of `A` are isomorphisms, so are those of the image towers:
`Im^{r+1} A^s = Im^r A^s`, since `i^{r+1}` is an isomorphism followed by `i^r`. -/
theorem isIso_imageTower_map_of_isIso (hA : ∀ n, IsIso (A.map (homOfLE (Nat.le_succ n)).op))
    (s r : ℕ) : IsIso ((A.imageTower s).map (homOfLE (Nat.le_succ r)).op) := by
  have := hA (s + r)
  have h : A.towerImage s (r + 1) = A.towerImage s r := by
    rw [towerImage_succ, imageSubobject_iso_comp]
  exact (Subobject.isoOfEq _ _ h).isIso_hom

/-- If the transitions of `A` are isomorphisms, then `RQ^s = lim¹_r Im^r A^s = 0`. -/
theorem isZero_boardmanRQ_obj_of_isIso (hA : ∀ n, IsIso (A.map (homOfLE (Nat.le_succ n)).op))
    (s : ℕ) : IsZero (A.boardmanRQ.obj (op s)) :=
  isZero_towerLimOne_of_isSplitEpi fun r ↦
    have := isIso_imageTower_map_of_isIso hA s r
    inferInstance

/-- If `A` is pro-zero, the outer terms `lim¹_s Q^s` and `lim_s RQ^s` of Boardman's sequence
vanish, as do all `Q^s` and `RQ^s`. -/
theorem IsProZero.isZero_towerLimOne_boardmanQ (hA : A.IsProZero) :
    IsZero A.boardmanQ.towerLimOne :=
  (isProZero_of_isZero (Functor.isZero _ fun s ↦ hA.isZero_boardmanQ_obj s.unop)).isZero_towerLimOne

/-- If `A` is pro-zero, then `lim_s RQ^s = 0`. -/
theorem IsProZero.isZero_towerLim_boardmanRQ (hA : A.IsProZero) : IsZero A.boardmanRQ.towerLim :=
  (isProZero_of_isZero (Functor.isZero _ fun s ↦ hA.isZero_boardmanRQ_obj s.unop)).isZero_towerLim

omit [HasCountableProducts C] in
/-- The image of an isomorphism is the whole object: its arrow is an isomorphism. -/
private lemma isIso_imageSubobject_arrow {X Y : C} (f : X ⟶ Y) [IsIso f] :
    IsIso (imageSubobject f).arrow := by
  have : Epi (imageSubobject f).arrow := by
    have h : factorThruImageSubobject f ≫ (imageSubobject f).arrow = f :=
      imageSubobject_arrow_comp f
    have : Epi (factorThruImageSubobject f ≫ (imageSubobject f).arrow) := by
      rw [h]
      infer_instance
    exact epi_of_epi (factorThruImageSubobject f) _
  exact isIso_of_mono_of_epi _

omit [HasCountableProducts C] in
/-- If the transitions of `A` are isomorphisms, so are the morphisms of image towers
`Im^r A^{s+1} ⟶ Im^r A^s`: both images are everything, and `i` is an isomorphism. -/
theorem isIso_imageTowerMap_of_isIso (hA : ∀ n, IsIso (A.map (homOfLE (Nat.le_succ n)).op))
    (s : ℕ) : IsIso (A.imageTowerMap s) := by
  have hiter (s r : ℕ) : IsIso (A.towerIter s r) := by
    induction r with
    | zero => simpa [towerIter] using (inferInstance : IsIso (𝟙 (A.obj (op s))))
    | succ r ih =>
      have := hA (s + r)
      rw [← A.towerIter_succ]
      infer_instance
  have (r : ℕᵒᵖ) : IsIso ((A.imageTowerMap s).app r) := by
    have := isIso_imageSubobject_arrow (A.towerIter s r.unop)
    have := isIso_imageSubobject_arrow (A.towerIter (s + 1) r.unop)
    have := hA s
    have : IsIso (A.imageTowerMapApp s r.unop ≫ (A.towerImage s r.unop).arrow) := by
      rw [imageTowerMapApp_arrow]
      infer_instance
    exact IsIso.of_isIso_comp_right (A.imageTowerMapApp s r.unop) (A.towerImage s r.unop).arrow
  exact NatIso.isIso_of_isIso_app _

/-- If the transitions of `A` are isomorphisms, so are the transitions `Q^{s+1} ⟶ Q^s`. -/
theorem isIso_boardmanQ_map_of_isIso (hA : ∀ n, IsIso (A.map (homOfLE (Nat.le_succ n)).op))
    (s : ℕ) : IsIso (A.boardmanQ.map (homOfLE (Nat.le_succ s)).op) := by
  have := isIso_imageTowerMap_of_isIso hA s
  rw [boardmanQ_map_succ]
  exact ⟨towerLimMap (CategoryTheory.inv (A.imageTowerMap s)), by simp [← towerLimMap_comp],
    by simp [← towerLimMap_comp]⟩

/-- If the transitions of `A` are isomorphisms, the outer terms `lim¹_s Q^s` and `lim_s RQ^s` of
Boardman's sequence vanish: the transitions of `Q` are isomorphisms, and every `RQ^s` is zero. -/
theorem isZero_towerLimOne_boardmanQ_of_isIso
    (hA : ∀ n, IsIso (A.map (homOfLE (Nat.le_succ n)).op)) : IsZero A.boardmanQ.towerLimOne :=
  isZero_towerLimOne_of_isSplitEpi fun s ↦
    have := isIso_boardmanQ_map_of_isIso hA s
    inferInstance

/-- If the transitions of `A` are isomorphisms, then `lim_s RQ^s = 0`. -/
theorem isZero_towerLim_boardmanRQ_of_isIso
    (hA : ∀ n, IsIso (A.map (homOfLE (Nat.le_succ n)).op)) : IsZero A.boardmanRQ.towerLim :=
  (isProZero_of_isZero (Functor.isZero _ fun s ↦
    isZero_boardmanRQ_obj_of_isIso hA s.unop)).isZero_towerLim

end CategoryTheory.Functor
