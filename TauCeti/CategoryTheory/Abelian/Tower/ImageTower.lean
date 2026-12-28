/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Images
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Subobject.Limits
public import TauCeti.CategoryTheory.Functor.InverseSystem
public import TauCeti.CategoryTheory.Preadditive.Tower.Lim
import TauCeti.CategoryTheory.Functor.MittagLefflerTower
import TauCeti.CategoryTheory.Subobject.Image

/-!
# The image towers of a tower and Boardman's `Q` and `RQ`

Let `A : ℕᵒᵖ ⥤ C` be a tower `A⁰ ← A¹ ← A² ← ⋯` in an abelian category, with transitions
`i : A^{s+1} ⟶ A^s`. For each `s`, the images `Im^r A^s = im(i^r : A^{s+r} ⟶ A^s)` decrease with
`r` and form the *image tower* `r ↦ Im^r A^s` (`CategoryTheory.Functor.imageTower`), with the
inclusions as transitions. The transition `i : A^{s+1} ⟶ A^s` maps `Im^r A^{s+1}` into
`Im^{r+1} A^s ⊆ Im^r A^s`, which gives morphisms of towers `imageTower A (s + 1) ⟶ imageTower A s`
(`CategoryTheory.Functor.imageTowerMap`), and so a tower of towers `s ↦ (r ↦ Im^r A^s)`
(`CategoryTheory.Functor.imageBitower`).

With countable products, put `Q^s = lim_r Im^r A^s` and `RQ^s = lim¹_r Im^r A^s`, the kernel and
cokernel of the product–difference maps (`CategoryTheory.Functor.towerLim`,
`CategoryTheory.Functor.towerLimOne`). They form towers `s ↦ Q^s` and `s ↦ RQ^s`
(`CategoryTheory.Functor.boardmanQ`, `CategoryTheory.Functor.boardmanRQ`), obtained by applying
`lim` and `lim¹` to `imageBitower`. These are the terms of Boardman's double-tower sequence
`0 ⟶ lim¹_s Q^s ⟶ lim¹_s A^s ⟶ lim_s RQ^s ⟶ 0`
(Helle–Rognes, the sequence (3.1)), proved short exact in
`TauCeti.CategoryTheory.Abelian.Tower.Boardman`; its first map is induced by the inclusion
`Q ⟶ A` (`CategoryTheory.Functor.boardmanQι`), a monomorphism assembled from the inclusions of the
image towers into the constant towers (`CategoryTheory.Functor.imageTowerι`).

We prove:

* if `A` is pro-zero, for instance zero from some index on, then every image tower is pro-zero, so
  `Q^s = RQ^s = 0` (`CategoryTheory.Functor.IsProZero.isZero_boardmanQ_obj`,
  `CategoryTheory.Functor.IsProZero.isZero_boardmanRQ_obj`), and the outer terms `lim¹_s Q^s` and
  `lim_s RQ^s` vanish (`CategoryTheory.Functor.IsProZero.isZero_towerLimOne_boardmanQ`,
  `CategoryTheory.Functor.IsProZero.isZero_towerLim_boardmanRQ`);
* if the transitions of `A` are epimorphisms, the image towers have isomorphisms as transitions, so
  `RQ^s = 0` (`CategoryTheory.Functor.isZero_boardmanRQ_obj_of_epi`) and `lim_s RQ^s = 0`
  (`CategoryTheory.Functor.isZero_towerLim_boardmanRQ_of_epi`);
* if the transitions of `A` are epimorphisms, every `Im^r A^s` is all of `A^s`, so the inclusion
  `Q ⟶ A` is an isomorphism (`CategoryTheory.Functor.boardmanQIsoOfEpi`,
  `CategoryTheory.Functor.boardmanQIsoOfEpi_hom`) and `lim¹_s Q^s ≅ lim¹_s A^s`
  (`CategoryTheory.Functor.boardmanQTowerLimOneIsoOfEpi`). Hence the transitions of `Q` are
  isomorphisms if those of `A` are (`CategoryTheory.Functor.isIso_boardmanQ_map_of_isIso`), and
  `lim¹_s Q^s = 0` if they are split epimorphisms
  (`CategoryTheory.Functor.isZero_towerLimOne_boardmanQ_of_isSplitEpi`).

* if the transitions of `A` are monomorphisms, `i^r` maps `A^{s+r}` isomorphically onto
  `Im^r A^s`, so the image tower at `s` is the shifted tower `r ↦ A^{s+r}`
  (`CategoryTheory.Functor.towerShift`, `CategoryTheory.Functor.towerShiftIsoImageTower`), hence
  `Q^s ≅ lim_r A^{s+r}` and `RQ^s ≅ lim¹_r A^{s+r}`
  (`CategoryTheory.Functor.boardmanQObjIsoOfMono`, `CategoryTheory.Functor.boardmanRQObjIsoOfMono`),
  and the transitions `Q^{s+1} ⟶ Q^s` and `RQ^{s+1} ⟶ RQ^s` are induced by the transitions of `A`
  (`CategoryTheory.Functor.boardmanQ_map_succ_eq_of_mono`,
  `CategoryTheory.Functor.boardmanRQ_map_succ_eq_of_mono`).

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

/-- The image `Im^r A^s` of `i^r : A^{s+r} ⟶ A^s`, as a subobject of `A^s`. -/
abbrev towerImage (s r : ℕ) : Subobject (A.obj (op s)) :=
  imageSubobject (A.towerIter s r)

/-- The images `Im^r A^s` decrease with `r`. -/
lemma towerImage_antitone (s : ℕ) : Antitone (A.towerImage s) := fun _ _ h ↦
  imageSubobject_map_homOfLE_le (Nat.le_add_right s _) (Nat.add_le_add_left h s)

/-- The *image tower* `r ↦ Im^r A^s` of a tower `A` at `s`, with the inclusions as transitions. -/
@[expose, simps]
def imageTower (s : ℕ) : ℕᵒᵖ ⥤ C where
  obj r := (A.towerImage s r.unop : C)
  map f := Subobject.ofLE _ _ (A.towerImage_antitone s (leOfHom f.unop))
  map_id _ := Subobject.ofLE_refl _
  map_comp _ _ := (Subobject.ofLE_comp_ofLE _ _ _ _ _).symm

/-- The square `i^r_{s+1} ≫ i = i ≫ i^r_s` of composite transitions. -/
def towerIterSq (s r : ℕ) : Arrow.mk (A.towerIter (s + 1) r) ⟶ Arrow.mk (A.towerIter s r) :=
  Arrow.homMk' (A.map (homOfLE (by lia : s + r ≤ s + 1 + r)).op)
    (A.map (homOfLE (Nat.le_succ s)).op) (by
      simp only [towerIter, map_homOfLE_op_comp_map_homOfLE_op])

omit [Abelian C] in
/-- The left side of `towerIterSq` is the transition `A^{s+1+r} ⟶ A^{s+r}`. -/
@[simp]
lemma towerIterSq_left (s r : ℕ) :
    (A.towerIterSq s r).left = A.map (homOfLE (by lia : s + r ≤ s + 1 + r)).op := by
  rfl

omit [Abelian C] in
/-- The right side of `towerIterSq` is the transition `i : A^{s+1} ⟶ A^s`. -/
@[simp]
lemma towerIterSq_right (s r : ℕ) :
    (A.towerIterSq s r).right = A.map (homOfLE (Nat.le_succ s)).op := by
  rfl

/-- The morphism `Im^r A^{s+1} ⟶ Im^r A^s` induced by `i : A^{s+1} ⟶ A^s`. -/
def imageTowerMapApp (s r : ℕ) : (A.towerImage (s + 1) r : C) ⟶ (A.towerImage s r : C) :=
  imageSubobjectMap (A.towerIterSq s r)

@[reassoc (attr := simp)]
lemma imageTowerMapApp_arrow (s r : ℕ) :
    A.imageTowerMapApp s r ≫ (A.towerImage s r).arrow =
      (A.towerImage (s + 1) r).arrow ≫ A.map (homOfLE (Nat.le_succ s)).op :=
  imageSubobjectMap_arrow _

/-- The morphism of image towers `(r ↦ Im^r A^{s+1}) ⟶ (r ↦ Im^r A^s)` induced by the transition
`i : A^{s+1} ⟶ A^s`. -/
def imageTowerMap (s : ℕ) : A.imageTower (s + 1) ⟶ A.imageTower s where
  app r := A.imageTowerMapApp s r.unop
  naturality _ r' _ := by
    apply (cancel_mono (A.towerImage s r'.unop).arrow).1
    -- The objects of `imageTower` are the `towerImage`s only after unfolding `imageTower`, so
    -- rewriting with `imageTower_map` leaves a goal that is ill-typed at reducible transparency, on
    -- which `rw`/`simp` with `Category.assoc` fail. `change` restates the goal with `towerImage`s.
    change (Subobject.ofLE _ _ _ ≫ A.imageTowerMapApp s _) ≫ _ =
      (A.imageTowerMapApp s _ ≫ Subobject.ofLE _ _ _) ≫ _
    rw [Category.assoc, Category.assoc, imageTowerMapApp_arrow, Subobject.ofLE_arrow_assoc,
      Subobject.ofLE_arrow, imageTowerMapApp_arrow]

/-- The components of `imageTowerMap` are the morphisms `imageTowerMapApp`. -/
@[simp]
lemma imageTowerMap_app (s : ℕ) (r : ℕᵒᵖ) :
    (A.imageTowerMap s).app r = A.imageTowerMapApp s r.unop := by
  rfl

/-- The inclusions `Im^r A^s ⟶ A^s`, as a morphism from the image tower at `s` to the constant tower
on `A^s`. -/
def imageTowerι (s : ℕ) : A.imageTower s ⟶ (Functor.const ℕᵒᵖ).obj (A.obj (op s)) where
  app r := (A.towerImage s r.unop).arrow
  naturality _ _ _ := (Subobject.ofLE_arrow _).trans (Category.comp_id _).symm

/-- The components of `imageTowerι` are the inclusions `Im^r A^s ⟶ A^s`. -/
@[simp]
lemma imageTowerι_app (s : ℕ) (r : ℕᵒᵖ) :
    (A.imageTowerι s).app r = (A.towerImage s r.unop).arrow :=
  (rfl)

instance mono_imageTowerι (s : ℕ) : Mono (A.imageTowerι s) :=
  have (r : ℕᵒᵖ) : Mono ((A.imageTowerι s).app r) := Subobject.arrow_mono _
  NatTrans.mono_of_mono_app _

/-- The inclusions of the image towers into the constant towers are compatible with the transition
`i : A^{s+1} ⟶ A^s`. -/
@[reassoc]
lemma imageTowerMap_comp_imageTowerι (s : ℕ) :
    A.imageTowerMap s ≫ A.imageTowerι s =
      A.imageTowerι (s + 1) ≫ (Functor.const ℕᵒᵖ).map (A.map (homOfLE (Nat.le_succ s)).op) := by
  ext r
  exact A.imageTowerMapApp_arrow s r.unop

/-- The tower of image towers `s ↦ (r ↦ Im^r A^s)`, with the transitions `imageTowerMap` induced by
those of `A`. -/
@[expose]
def imageBitower : ℕᵒᵖ ⥤ ℕᵒᵖ ⥤ C :=
  ofOpSequence (X := A.imageTower) A.imageTowerMap

@[simp]
lemma imageBitower_obj (s : ℕ) : A.imageBitower.obj (op s) = A.imageTower s :=
  rfl

/-- The transitions of `imageBitower` are the morphisms of image towers `imageTowerMap`. -/
@[simp]
lemma imageBitower_map_succ (s : ℕ) :
    A.imageBitower.map (homOfLE (Nat.le_succ s)).op = A.imageTowerMap s :=
  ofOpSequence_map_homOfLE_succ _ _

variable [HasCountableProducts C]

/-- Boardman's tower `s ↦ Q^s = lim_r Im^r A^s`, with the transitions induced by those of `A`. -/
@[expose]
def boardmanQ : ℕᵒᵖ ⥤ C :=
  A.imageBitower ⋙ towerLimFunctor C

/-- Boardman's tower `s ↦ RQ^s = lim¹_r Im^r A^s`, with the transitions induced by those of `A`. -/
@[expose]
def boardmanRQ : ℕᵒᵖ ⥤ C :=
  A.imageBitower ⋙ towerLimOneFunctor C

@[simp]
lemma boardmanQ_obj (s : ℕ) : A.boardmanQ.obj (op s) = (A.imageTower s).towerLim :=
  rfl

@[simp]
lemma boardmanRQ_obj (s : ℕ) : A.boardmanRQ.obj (op s) = (A.imageTower s).towerLimOne :=
  rfl

/-- The transition `Q^{s+1} ⟶ Q^s` is induced by the morphism of image towers. -/
@[simp]
lemma boardmanQ_map_succ (s : ℕ) :
    A.boardmanQ.map (homOfLE (Nat.le_succ s)).op = towerLimMap (A.imageTowerMap s) := by
  simp only [boardmanQ, Functor.comp_map, imageBitower_map_succ]
  -- The two sides differ only in their implicit source tower, `A.imageBitower.obj (op (s + 1))`
  -- on the left and `A.imageTower (s + 1)` on the right, which agree by `imageBitower_obj`.
  rfl

/-- The transition `RQ^{s+1} ⟶ RQ^s` is induced by the morphism of image towers. -/
@[simp]
lemma boardmanRQ_map_succ (s : ℕ) :
    A.boardmanRQ.map (homOfLE (Nat.le_succ s)).op = towerLimOneMap (A.imageTowerMap s) := by
  simp only [boardmanRQ, Functor.comp_map, imageBitower_map_succ]
  -- As in `boardmanQ_map_succ`, the two sides differ only in their implicit source tower.
  rfl

/-- The inclusion `Q ⟶ A` of Boardman's tower `Q^s = lim_r Im^r A^s` into `A`: at `s` it is `lim_r`
of the inclusions `Im^r A^s ⟶ A^s`, followed by `lim_r A^s ≅ A^s`. -/
def boardmanQι : A.boardmanQ ⟶ A :=
  NatTrans.ofOpSequence (fun s ↦ towerLimMap (A.imageTowerι s) ≫ (towerLimConstIso _).hom)
    fun s ↦ by
      have h := congrArg (· ≫ (towerLimConstIso (A.obj (op s))).hom)
        (congrArg towerLimMap (A.imageTowerMap_comp_imageTowerι s))
      simp only [towerLimMap_comp, Category.assoc,
        towerLimMap_const_map_comp_towerLimConstIso_hom] at h
      rw [boardmanQ_map_succ]
      -- The objects `Q^s` of `boardmanQ` are the `lim_r Im^r A^s` only after unfolding
      -- `boardmanQ`, so `rw` with `Category.assoc` fails on the goal, which is ill-typed at
      -- reducible transparency; `h` and the goal agree up to that unfolding.
      exact h.trans (Category.assoc _ _ _).symm

@[simp]
lemma boardmanQι_app (s : ℕ) :
    A.boardmanQι.app (op s) = towerLimMap (A.imageTowerι s) ≫ (towerLimConstIso _).hom :=
  (rfl)

/-- The component `Q^s ⟶ A^s` of the inclusion `Q ⟶ A` is the projection of `Q^s = lim_r Im^r A^s`
to any term `Im^n A^s`, followed by the inclusion `Im^n A^s ⟶ A^s`. -/
@[reassoc]
lemma boardmanQι_app_eq (s n : ℕ) :
    A.boardmanQι.app (op s) =
      kernel.ι (A.imageTower s).towerDifference ≫ Pi.π _ n ≫ (A.towerImage s n).arrow := by
  rw [boardmanQι_app, towerLimConstIso_hom _ n, towerLimMap_ι_π, imageTowerι_app]

/-- The inclusion `Q ⟶ A` is a monomorphism: at `s` it is `lim_r` of the monomorphisms
`Im^r A^s ⟶ A^s`, followed by an isomorphism. -/
instance mono_boardmanQι : Mono A.boardmanQι :=
  have (s : ℕᵒᵖ) : Mono (A.boardmanQι.app s) := by
    obtain ⟨s⟩ := s
    have (n : ℕ) : Mono ((A.imageTowerι s).app (op n)) := Subobject.arrow_mono _
    -- `towerLimMap` is the morphism of kernels induced by the monomorphism of products.
    have h : towerLimMap (A.imageTowerι s) ≫ kernel.ι _ =
        kernel.ι (A.imageTower s).towerDifference ≫
          Limits.Pi.map fun n ↦ (A.imageTowerι s).app (op n) :=
      kernel.lift_ι _ _ _
    have : Mono (towerLimMap (A.imageTowerι s)) := mono_of_mono_fac h
    have : Mono (towerLimMap (A.imageTowerι s) ≫ (towerLimConstIso (A.obj (op s))).hom) :=
      mono_comp _ _
    rw [boardmanQι_app]
    -- Instance search does not unify the source `Q^s` of the component with the source
    -- `lim_r Im^r A^s` of `towerLimMap`, which agree only after unfolding `boardmanQ`.
    exact this
  NatTrans.mono_of_mono_app _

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
/-- If the transitions of `A` are epimorphisms, the transitions of the image towers are
isomorphisms: `Im^{r+1} A^s = Im^r A^s`, since `i^{r+1}` is an epimorphism followed by `i^r`. -/
theorem isIso_imageTower_map_of_epi (hA : ∀ n, Epi (A.map (homOfLE (Nat.le_succ n)).op))
    (s r : ℕ) : IsIso ((A.imageTower s).map (homOfLE (Nat.le_succ r)).op) := by
  have := hA (s + r)
  have h : A.towerImage s (r + 1) = A.towerImage s r :=
    (imageSubobject_congr (A.towerIter_succ s r).symm).trans (imageSubobject_comp_eq_of_epi _ _)
  exact (Subobject.isoOfEq _ _ h).isIso_hom

/-- If the transitions of `A` are epimorphisms, then `RQ^s = lim¹_r Im^r A^s = 0`. -/
theorem isZero_boardmanRQ_obj_of_epi (hA : ∀ n, Epi (A.map (homOfLE (Nat.le_succ n)).op))
    (s : ℕ) : IsZero (A.boardmanRQ.obj (op s)) :=
  isZero_towerLimOne_of_isSplitEpi (F := A.imageTower s) fun r ↦
    have := isIso_imageTower_map_of_epi hA s r
    inferInstance

/-- If `A` is pro-zero, then `lim¹_s Q^s = 0`. -/
theorem IsProZero.isZero_towerLimOne_boardmanQ (hA : A.IsProZero) :
    IsZero A.boardmanQ.towerLimOne :=
  (isProZero_of_isZero (Functor.isZero _ fun s ↦ hA.isZero_boardmanQ_obj s.unop)).isZero_towerLimOne

/-- If `A` is pro-zero, then `lim_s RQ^s = 0`. -/
theorem IsProZero.isZero_towerLim_boardmanRQ (hA : A.IsProZero) : IsZero A.boardmanRQ.towerLim :=
  (isProZero_of_isZero (Functor.isZero _ fun s ↦ hA.isZero_boardmanRQ_obj s.unop)).isZero_towerLim

omit [HasCountableProducts C] in
/-- If the transitions of `A` are epimorphisms, every image `Im^r A^s` is all of `A^s`: the
inclusion `Im^r A^s ⟶ A^s` is an isomorphism, since `i^r` is an epimorphism. -/
theorem isIso_towerImage_arrow_of_epi (hA : ∀ n, Epi (A.map (homOfLE (Nat.le_succ n)).op))
    (s r : ℕ) : IsIso (A.towerImage s r).arrow :=
  have := epi_map_homOfLE_op hA (Nat.le_add_right s r)
  (Subobject.isIso_arrow_iff_eq_top _).2 ((imageSubobject_eq_top_iff_epi _).2 inferInstance)

omit [HasCountableProducts C] in
/-- If the transitions of `A` are epimorphisms, the inclusion `imageTowerι` of the image tower
`r ↦ Im^r A^s` into the constant tower on `A^s` is an isomorphism. -/
theorem isIso_imageTowerι_of_epi (hA : ∀ n, Epi (A.map (homOfLE (Nat.le_succ n)).op)) (s : ℕ) :
    IsIso (A.imageTowerι s) :=
  have (r : ℕᵒᵖ) : IsIso ((A.imageTowerι s).app r) := isIso_towerImage_arrow_of_epi hA s r.unop
  NatIso.isIso_of_isIso_app _

omit [HasCountableProducts C] in
/-- If the transitions of `A` are epimorphisms, the image tower `r ↦ Im^r A^s` is isomorphic to
the constant tower on `A^s`, by the inclusions `Im^r A^s ⟶ A^s`. -/
def imageTowerIsoConstOfEpi (hA : ∀ n, Epi (A.map (homOfLE (Nat.le_succ n)).op)) (s : ℕ) :
    A.imageTower s ≅ (Functor.const ℕᵒᵖ).obj (A.obj (op s)) :=
  have := A.isIso_imageTowerι_of_epi hA s
  asIso (A.imageTowerι s)

omit [HasCountableProducts C] in
/-- The isomorphism `imageTowerIsoConstOfEpi` is the inclusion `imageTowerι`. -/
@[simp]
lemma imageTowerIsoConstOfEpi_hom (hA : ∀ n, Epi (A.map (homOfLE (Nat.le_succ n)).op))
    (s : ℕ) : (A.imageTowerIsoConstOfEpi hA s).hom = A.imageTowerι s :=
  (rfl)

/-- If the transitions of `A` are epimorphisms, the component `Q^s ⟶ A^s` of the inclusion
`Q ⟶ A` is an isomorphism: it is `lim_r` of the isomorphisms `Im^r A^s ⟶ A^s`, followed by
`lim_r A^s ≅ A^s`. -/
theorem isIso_boardmanQι_app_of_epi (hA : ∀ n, Epi (A.map (homOfLE (Nat.le_succ n)).op))
    (s : ℕ) : IsIso (A.boardmanQι.app (op s)) := by
  rw [boardmanQι_app, ← A.imageTowerIsoConstOfEpi_hom hA s, ← towerLimMapIso_hom,
    ← Iso.trans_hom]
  -- As in `mono_boardmanQι`, instance search does not see through `boardmanQ`.
  exact Iso.isIso_hom _

/-- If the transitions of `A` are epimorphisms, then `Q^s = lim_r Im^r A^s ≅ A^s`, by the component
of the inclusion `Q ⟶ A`: the image tower at `s` is isomorphic to the constant tower on `A^s`. -/
def boardmanQObjIsoOfEpi (hA : ∀ n, Epi (A.map (homOfLE (Nat.le_succ n)).op)) (s : ℕ) :
    A.boardmanQ.obj (op s) ≅ A.obj (op s) :=
  @asIso _ _ _ _ (A.boardmanQι.app (op s)) (isIso_boardmanQι_app_of_epi hA s)

/-- The isomorphism `Q^s ≅ A^s` is the component of the inclusion `Q ⟶ A` at `s`. -/
@[simp]
lemma boardmanQObjIsoOfEpi_hom_eq_boardmanQι_app
    (hA : ∀ n, Epi (A.map (homOfLE (Nat.le_succ n)).op)) (s : ℕ) :
    (boardmanQObjIsoOfEpi hA s).hom = A.boardmanQι.app (op s) := by
  rw [boardmanQObjIsoOfEpi, asIso_hom]

/-- The isomorphism `Q^s ≅ A^s` is the projection `Q^s = lim_r Im^r A^s ⟶ Im^n A^s` to any term,
followed by the inclusion `Im^n A^s ⟶ A^s`. -/
@[reassoc]
lemma boardmanQObjIsoOfEpi_hom (hA : ∀ n, Epi (A.map (homOfLE (Nat.le_succ n)).op)) (s n : ℕ) :
    (boardmanQObjIsoOfEpi hA s).hom =
      kernel.ι (A.imageTower s).towerDifference ≫ Pi.π _ n ≫ (A.towerImage s n).arrow := by
  rw [boardmanQObjIsoOfEpi_hom_eq_boardmanQι_app, boardmanQι_app_eq]

/-- If the transitions of `A` are epimorphisms, Boardman's tower `Q` is isomorphic to `A`, by the
inclusion `Q ⟶ A`. -/
def boardmanQIsoOfEpi (hA : ∀ n, Epi (A.map (homOfLE (Nat.le_succ n)).op)) : A.boardmanQ ≅ A :=
  NatIso.ofComponents (fun s ↦ boardmanQObjIsoOfEpi hA s.unop) fun f ↦ by
    simpa only [boardmanQObjIsoOfEpi_hom_eq_boardmanQι_app] using A.boardmanQι.naturality f

/-- The isomorphism `boardmanQIsoOfEpi` is the inclusion `Q ⟶ A`. -/
@[simp]
lemma boardmanQIsoOfEpi_hom (hA : ∀ n, Epi (A.map (homOfLE (Nat.le_succ n)).op)) :
    (boardmanQIsoOfEpi hA).hom = A.boardmanQι := by
  ext s
  exact boardmanQObjIsoOfEpi_hom_eq_boardmanQι_app hA s.unop

/-- The components of `boardmanQIsoOfEpi` are the isomorphisms `boardmanQObjIsoOfEpi`. -/
lemma boardmanQIsoOfEpi_hom_app (hA : ∀ n, Epi (A.map (homOfLE (Nat.le_succ n)).op)) (s : ℕᵒᵖ) :
    (boardmanQIsoOfEpi hA).hom.app s = (boardmanQObjIsoOfEpi hA s.unop).hom := by
  rfl

/-- The inverse components of `boardmanQIsoOfEpi` are the inverses of `boardmanQObjIsoOfEpi`. -/
@[simp]
lemma boardmanQIsoOfEpi_inv_app (hA : ∀ n, Epi (A.map (homOfLE (Nat.le_succ n)).op)) (s : ℕᵒᵖ) :
    (boardmanQIsoOfEpi hA).inv.app s = (boardmanQObjIsoOfEpi hA s.unop).inv := by
  rfl

/-- If the transitions of `A` are epimorphisms, then `lim¹_s Q^s ≅ lim¹_s A^s`. -/
def boardmanQTowerLimOneIsoOfEpi (hA : ∀ n, Epi (A.map (homOfLE (Nat.le_succ n)).op)) :
    A.boardmanQ.towerLimOne ≅ A.towerLimOne :=
  towerLimOneMapIso (boardmanQIsoOfEpi hA)

/-- The isomorphism `lim¹_s Q^s ≅ lim¹_s A^s` is induced by the isomorphism of towers `Q ≅ A`. -/
@[simp]
lemma boardmanQTowerLimOneIsoOfEpi_hom (hA : ∀ n, Epi (A.map (homOfLE (Nat.le_succ n)).op)) :
    (boardmanQTowerLimOneIsoOfEpi hA).hom = towerLimOneMap (boardmanQIsoOfEpi hA).hom := by
  rfl

/-- If the transitions of `A` are isomorphisms, so are the transitions `Q^{s+1} ⟶ Q^s`. -/
theorem isIso_boardmanQ_map_of_isIso (hA : ∀ n, IsIso (A.map (homOfLE (Nat.le_succ n)).op))
    (s : ℕ) : IsIso (A.boardmanQ.map (homOfLE (Nat.le_succ s)).op) := by
  rw [← NatIso.naturality_2 (boardmanQIsoOfEpi fun n ↦ inferInstance)]
  infer_instance

/-- If the transitions of `A` are split epimorphisms, then `lim¹_s Q^s = 0`. -/
theorem isZero_towerLimOne_boardmanQ_of_isSplitEpi
    (hA : ∀ n, IsSplitEpi (A.map (homOfLE (Nat.le_succ n)).op)) : IsZero A.boardmanQ.towerLimOne :=
  (isZero_towerLimOne_of_isSplitEpi hA).of_iso (boardmanQTowerLimOneIsoOfEpi fun _ ↦ inferInstance)

/-- If the transitions of `A` are epimorphisms, then `lim_s RQ^s = 0`. -/
theorem isZero_towerLim_boardmanRQ_of_epi
    (hA : ∀ n, Epi (A.map (homOfLE (Nat.le_succ n)).op)) : IsZero A.boardmanRQ.towerLim :=
  (isProZero_of_isZero (Functor.isZero _ fun s ↦
    isZero_boardmanRQ_obj_of_epi hA s.unop)).isZero_towerLim

section Mono

omit [HasCountableProducts C] in
/-- If the transitions of `A` are monomorphisms, the tower `r ↦ A^{s+r}` is isomorphic to the image
tower `r ↦ Im^r A^s`, by the isomorphisms `A^{s+r} ⟶ Im^r A^s` through which `i^r` factors. -/
def towerShiftIsoImageTower (hA : ∀ n, Mono (A.map (homOfLE (Nat.le_succ n)).op)) (s : ℕ) :
    A.towerShift s ≅ A.imageTower s :=
  NatIso.ofComponents
    -- The ascription states the target as `Im^r A^s`, not as the term of `imageTower`, so that
    -- instance search finds `isIso_factorThruImageSubobject_of_mono`.
    (fun r ↦ haveI := mono_map_homOfLE_op hA (Nat.le_add_right s r.unop)
      (asIso (factorThruImageSubobject (A.towerIter s r.unop)) : _ ≅ (A.towerImage s r.unop : C)))
    fun {r r'} f ↦ by
      apply (cancel_mono (A.towerImage s r'.unop).arrow).1
      -- As in `imageTowerMap`, the objects of `imageTower` are the `towerImage`s only after
      -- unfolding `imageTower`, on which `simp` cannot reassociate. `change` restates the goal
      -- with `towerImage`s.
      change ((A.towerShift s).map f ≫ factorThruImageSubobject (A.towerIter s r'.unop)) ≫ _ =
        (factorThruImageSubobject (A.towerIter s r.unop) ≫ Subobject.ofLE _ _ _) ≫ _
      simp [map_homOfLE_op_comp_map_homOfLE_op]

omit [HasCountableProducts C] in
/-- The components of `towerShiftIsoImageTower` are the factorisations of `i^r` through its
image. -/
@[simp]
lemma towerShiftIsoImageTower_hom_app (hA : ∀ n, Mono (A.map (homOfLE (Nat.le_succ n)).op))
    (s : ℕ) (r : ℕᵒᵖ) :
    (A.towerShiftIsoImageTower hA s).hom.app r = factorThruImageSubobject (A.towerIter s r.unop) :=
  (rfl)

omit [HasCountableProducts C] in
/-- Under the isomorphisms `towerShiftIsoImageTower`, the morphism of image towers induced by `i`
is the morphism of shifted towers given by the transitions of `A`. -/
@[reassoc]
lemma towerShiftMap_comp_towerShiftIsoImageTower_hom
    (hA : ∀ n, Mono (A.map (homOfLE (Nat.le_succ n)).op)) (s : ℕ) :
    A.towerShiftMap s ≫ (A.towerShiftIsoImageTower hA s).hom =
      (A.towerShiftIsoImageTower hA (s + 1)).hom ≫ A.imageTowerMap s := by
  ext r
  apply (cancel_mono (A.towerImage s r.unop).arrow).1
  -- As in `imageTowerMap`, `change` restates the goal with `towerImage`s so that `simp` can
  -- reassociate.
  change ((A.towerShiftMap s).app r ≫ factorThruImageSubobject (A.towerIter s r.unop)) ≫ _ =
    (factorThruImageSubobject (A.towerIter (s + 1) r.unop) ≫ A.imageTowerMapApp s r.unop) ≫ _
  simp [map_homOfLE_op_comp_map_homOfLE_op]

/-- If the transitions of `A` are monomorphisms, then `Q^s = lim_r Im^r A^s ≅ lim_r A^{s+r}`. -/
def boardmanQObjIsoOfMono (hA : ∀ n, Mono (A.map (homOfLE (Nat.le_succ n)).op)) (s : ℕ) :
    A.boardmanQ.obj (op s) ≅ (A.towerShift s).towerLim :=
  towerLimMapIso (A.towerShiftIsoImageTower hA s).symm

/-- The isomorphism `Q^s ≅ lim_r A^{s+r}` is induced by the isomorphism of towers
`towerShiftIsoImageTower`. -/
@[simp]
lemma boardmanQObjIsoOfMono_hom (hA : ∀ n, Mono (A.map (homOfLE (Nat.le_succ n)).op)) (s : ℕ) :
    (boardmanQObjIsoOfMono hA s).hom = towerLimMap (A.towerShiftIsoImageTower hA s).inv :=
  (rfl)

/-- The inverse of `Q^s ≅ lim_r A^{s+r}` is induced by the isomorphism of towers
`towerShiftIsoImageTower`. -/
@[simp]
lemma boardmanQObjIsoOfMono_inv (hA : ∀ n, Mono (A.map (homOfLE (Nat.le_succ n)).op)) (s : ℕ) :
    (boardmanQObjIsoOfMono hA s).inv = towerLimMap (A.towerShiftIsoImageTower hA s).hom :=
  (rfl)

/-- If the transitions of `A` are monomorphisms, then `RQ^s = lim¹_r Im^r A^s ≅ lim¹_r A^{s+r}`. -/
def boardmanRQObjIsoOfMono (hA : ∀ n, Mono (A.map (homOfLE (Nat.le_succ n)).op)) (s : ℕ) :
    A.boardmanRQ.obj (op s) ≅ (A.towerShift s).towerLimOne :=
  towerLimOneMapIso (A.towerShiftIsoImageTower hA s).symm

/-- The isomorphism `RQ^s ≅ lim¹_r A^{s+r}` is induced by the isomorphism of towers
`towerShiftIsoImageTower`. -/
@[simp]
lemma boardmanRQObjIsoOfMono_hom (hA : ∀ n, Mono (A.map (homOfLE (Nat.le_succ n)).op)) (s : ℕ) :
    (boardmanRQObjIsoOfMono hA s).hom = towerLimOneMap (A.towerShiftIsoImageTower hA s).inv :=
  (rfl)

/-- The inverse of `RQ^s ≅ lim¹_r A^{s+r}` is induced by the isomorphism of towers
`towerShiftIsoImageTower`. -/
@[simp]
lemma boardmanRQObjIsoOfMono_inv (hA : ∀ n, Mono (A.map (homOfLE (Nat.le_succ n)).op)) (s : ℕ) :
    (boardmanRQObjIsoOfMono hA s).inv = towerLimOneMap (A.towerShiftIsoImageTower hA s).hom :=
  (rfl)

omit [HasCountableProducts C] in
/-- Under the isomorphisms `towerShiftIsoImageTower`, the morphism of image towers induced by `i`
is the morphism of shifted towers given by the transitions of `A`. -/
lemma imageTowerMap_eq_of_mono (hA : ∀ n, Mono (A.map (homOfLE (Nat.le_succ n)).op)) (s : ℕ) :
    A.imageTowerMap s = (A.towerShiftIsoImageTower hA (s + 1)).inv ≫ A.towerShiftMap s ≫
      (A.towerShiftIsoImageTower hA s).hom := by
  rw [towerShiftMap_comp_towerShiftIsoImageTower_hom, Iso.inv_hom_id_assoc]

/-- If the transitions of `A` are monomorphisms, the transition `Q^{s+1} ⟶ Q^s` is, under the
isomorphisms `boardmanQObjIsoOfMono`, the morphism on `lim` induced by the transitions
`A^{s+1+r} ⟶ A^{s+r}`. -/
lemma boardmanQ_map_succ_eq_of_mono (hA : ∀ n, Mono (A.map (homOfLE (Nat.le_succ n)).op))
    (s : ℕ) :
    A.boardmanQ.map (homOfLE (Nat.le_succ s)).op =
      (boardmanQObjIsoOfMono hA (s + 1)).hom ≫ towerLimMap (A.towerShiftMap s) ≫
        (boardmanQObjIsoOfMono hA s).inv := by
  rw [boardmanQ_map_succ, imageTowerMap_eq_of_mono hA, towerLimMap_comp, towerLimMap_comp,
    boardmanQObjIsoOfMono_hom, boardmanQObjIsoOfMono_inv]
  -- The two sides differ only in writing `Q^s` as `lim_r Im^r A^s` or as `boardmanQ.obj (op s)`
  -- (`boardmanQ_obj`), which are equal by definition.
  rfl

/-- If the transitions of `A` are monomorphisms, the transition `RQ^{s+1} ⟶ RQ^s` is, under the
isomorphisms `boardmanRQObjIsoOfMono`, the morphism on `lim¹` induced by the transitions
`A^{s+1+r} ⟶ A^{s+r}`. -/
lemma boardmanRQ_map_succ_eq_of_mono (hA : ∀ n, Mono (A.map (homOfLE (Nat.le_succ n)).op))
    (s : ℕ) :
    A.boardmanRQ.map (homOfLE (Nat.le_succ s)).op =
      (boardmanRQObjIsoOfMono hA (s + 1)).hom ≫ towerLimOneMap (A.towerShiftMap s) ≫
        (boardmanRQObjIsoOfMono hA s).inv := by
  rw [boardmanRQ_map_succ, imageTowerMap_eq_of_mono hA, towerLimOneMap_comp, towerLimOneMap_comp,
    boardmanRQObjIsoOfMono_hom, boardmanRQObjIsoOfMono_inv]
  -- The two sides differ only in writing `RQ^s` as `lim¹_r Im^r A^s` or as
  -- `boardmanRQ.obj (op s)` (`boardmanRQ_obj`), which are equal by definition.
  rfl

end Mono

end CategoryTheory.Functor
