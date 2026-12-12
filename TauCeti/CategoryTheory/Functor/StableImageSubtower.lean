/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import TauCeti.CategoryTheory.Functor.MittagLefflerTower

/-!
# The stable-image subtower of a Mittag–Leffler tower

Let `F : ℕᵒᵖ ⥤ C` be a Mittag–Leffler tower in a category with images
(`CategoryTheory.Functor.IsMittagLefflerTower`): for every `n` there is `m ≥ n` such that the image
of `F k ⟶ F n` is the image `F′ n` of `F m ⟶ F n` for all `k ≥ m`. The *stable images* `F′ n` form
a subtower of `F` whose transitions are epimorphisms: the image of `F′ (n + 1)` in `F n` is the
image of `F k ⟶ F n` for `k` large, which is `F′ n`. The quotient of `F` by the stable-image
subtower is pro-zero, since `F m ⟶ F n` lands in `F′ n`.

The stable images only need images; the subtower and its epimorphic transitions are built in a
balanced category with images and equalizers (for instance an abelian category), the convention
of `TauCeti.CategoryTheory.Functor.MittagLefflerTower`; the pro-zero quotient is taken in an
abelian category.

## Main declarations

* `CategoryTheory.Functor.IsMittagLefflerTower.stableImage`: the stable image `F′ n`, a subobject
  of `F n`; `imageSubobject_eq_stableImage` identifies it with the image of `F k ⟶ F n` for every
  `k` beyond the stabilisation index `stableIndex n`, and `stableImage_le_imageSubobject` shows it
  lies in the image of every `F k ⟶ F n`.
* `CategoryTheory.Functor.IsMittagLefflerTower.exists_obj_stableImage_succ`: the image of
  `F′ (n + 1)` under the transition `F (n + 1) ⟶ F n` is `F′ n`.
* `CategoryTheory.Functor.IsMittagLefflerTower.stableSubtower`: the tower `n ↦ F′ n`, with
  `stableSubtowerι` its inclusion into `F`, a monomorphism.
* `CategoryTheory.Functor.IsMittagLefflerTower.epi_stableSubtower_map`: the stable-image subtower
  has epimorphic transitions.
* `CategoryTheory.Functor.IsMittagLefflerTower.isProZero_cokernel_stableSubtowerι`: the quotient
  `F / F′` is pro-zero.

## References

* [Stacks, Tag 02N0](https://stacks.math.columbia.edu/tag/02N0)
-/

public section

noncomputable section

namespace CategoryTheory

open Limits Opposite

universe v u

namespace Functor

namespace IsMittagLefflerTower

section HasImages

variable {C : Type u} [Category.{v} C] [HasImages C] {F : ℕᵒᵖ ⥤ C}
  (hF : F.IsMittagLefflerTower)

/-- A stabilisation index of a Mittag–Leffler tower at `n`: an `m ≥ n` such that the images of
`F k ⟶ F n` agree for all `k ≥ m`. -/
def stableIndex (n : ℕ) : ℕ :=
  ((isMittagLefflerTower_iff F).1 hF n).choose

lemma le_stableIndex (n : ℕ) : n ≤ hF.stableIndex n :=
  ((isMittagLefflerTower_iff F).1 hF n).choose_spec.choose

/-- The *stable image* of a Mittag–Leffler tower at `n`: the image of `F m ⟶ F n` for the
stabilisation index `m`, which is the image of `F k ⟶ F n` for every `k ≥ m`. -/
def stableImage (n : ℕ) : Subobject (F.obj (op n)) :=
  imageSubobject (F.map (homOfLE (hF.le_stableIndex n)).op)

/-- Beyond the stabilisation index, the image of `F k ⟶ F n` is the stable image. -/
lemma imageSubobject_eq_stableImage {n k : ℕ} (hnk : n ≤ k) (hk : hF.stableIndex n ≤ k) :
    imageSubobject (F.map (homOfLE hnk).op) = hF.stableImage n :=
  ((isMittagLefflerTower_iff F).1 hF n).choose_spec.choose_spec k hk

/-- Beyond the stabilisation index, `F k ⟶ F n` factors through the stable image. -/
lemma stableImage_factors_map {n k : ℕ} (hnk : n ≤ k) (hk : hF.stableIndex n ≤ k) :
    (hF.stableImage n).Factors (F.map (homOfLE hnk).op) :=
  (imageSubobject_le_iff_factors _ _).1 (hF.imageSubobject_eq_stableImage hnk hk).le

/-- The stable image lies in the image of `F k ⟶ F n` for every `k ≥ n`. -/
lemma stableImage_le_imageSubobject {n k : ℕ} (hnk : n ≤ k) :
    hF.stableImage n ≤ imageSubobject (F.map (homOfLE hnk).op) := by
  rw [← hF.imageSubobject_eq_stableImage (hnk.trans (le_max_left k (hF.stableIndex n)))
    (le_max_right _ _)]
  exact imageSubobject_map_homOfLE_le hnk (le_max_left _ _)

end HasImages

section Balanced

variable {C : Type u} [Category.{v} C] [Balanced C] [HasImages C] [HasEqualizers C]
  {F : ℕᵒᵖ ⥤ C} (hF : F.IsMittagLefflerTower)

/-- The image of the stable image `F′ (n + 1)` under the transition `F (n + 1) ⟶ F n` is the
stable image `F′ n`. -/
lemma exists_obj_stableImage_succ (n : ℕ) :
    (Subobject.exists (F.map (homOfLE (Nat.le_add_right n 1)).op)).obj (hF.stableImage (n + 1)) =
      hF.stableImage n := by
  let k := max (hF.stableIndex n) (hF.stableIndex (n + 1))
  have h₁ : n + 1 ≤ k := (hF.le_stableIndex (n + 1)).trans (le_max_right _ _)
  rw [← hF.imageSubobject_eq_stableImage h₁ (le_max_right _ _),
    Subobject.exists_obj_imageSubobject, F.map_homOfLE_op_comp_map_homOfLE_op,
    hF.imageSubobject_eq_stableImage _ (le_max_left _ _)]

/-- The transition `F (n + 1) ⟶ F n` restricted to the stable images factors through `F′ n`. -/
lemma stableImage_factors (n : ℕ) :
    (hF.stableImage n).Factors
      ((hF.stableImage (n + 1)).arrow ≫ F.map (homOfLE (Nat.le_add_right n 1)).op) := by
  rw [← hF.exists_obj_stableImage_succ n, Subobject.exists_eq_imageSubobject,
    ← imageSubobject_le_iff_factors]

/-- The transition `F′ (n + 1) ⟶ F′ n` of the stable-image subtower. -/
def stableTransition (n : ℕ) : (hF.stableImage (n + 1) : C) ⟶ (hF.stableImage n : C) :=
  (hF.stableImage n).factorThru _ (hF.stableImage_factors n)

@[reassoc (attr := simp)]
lemma stableTransition_arrow (n : ℕ) :
    hF.stableTransition n ≫ (hF.stableImage n).arrow =
      (hF.stableImage (n + 1)).arrow ≫ F.map (homOfLE (Nat.le_add_right n 1)).op :=
  Subobject.factorThru_arrow _ _ _

/-- The transitions of the stable-image subtower are epimorphisms. -/
instance epi_stableTransition (n : ℕ) : Epi (hF.stableTransition n) := by
  rw [← imageSubobject_eq_top_iff_epi]
  apply Subobject.map_obj_injective (hF.stableImage n).arrow
  rw [Subobject.map_top, Subobject.mk_arrow, ← Subobject.exists_iso_map,
    Subobject.exists_obj_imageSubobject, stableTransition_arrow,
    ← Subobject.exists_eq_imageSubobject, exists_obj_stableImage_succ]

-- Exposed so that the object at `op n` unfolds to `F′ n` outside this file, which the
-- statements of `stableSubtower_map_succ` and `stableSubtowerι_app` rely on.
/-- The *stable-image subtower* `n ↦ F′ n` of a Mittag–Leffler tower, with transitions
`stableTransition`. -/
@[expose]
def stableSubtower : ℕᵒᵖ ⥤ C :=
  Functor.ofOpSequence (X := fun n ↦ (hF.stableImage n : C)) hF.stableTransition

@[simp]
lemma stableSubtower_obj (n : ℕ) : hF.stableSubtower.obj (op n) = (hF.stableImage n : C) :=
  rfl

@[simp]
lemma stableSubtower_map_succ (n : ℕ) :
    hF.stableSubtower.map (homOfLE (Nat.le_add_right n 1)).op = hF.stableTransition n :=
  Functor.ofOpSequence_map_homOfLE_succ _ n

/-- The transitions of the stable-image subtower are epimorphisms. -/
theorem epi_stableSubtower_map (n : ℕ) :
    Epi (hF.stableSubtower.map (homOfLE (Nat.le_add_right n 1)).op) := by
  rw [stableSubtower_map_succ]
  exact hF.epi_stableTransition n

/-- The inclusion of the stable-image subtower into the tower. -/
def stableSubtowerι : hF.stableSubtower ⟶ F :=
  NatTrans.ofOpSequence (fun n ↦ (hF.stableImage n).arrow) fun n ↦ by
    rw [stableSubtower_map_succ]
    exact hF.stableTransition_arrow n

@[simp]
lemma stableSubtowerι_app (n : ℕ) : hF.stableSubtowerι.app (op n) = (hF.stableImage n).arrow :=
  NatTrans.ofOpSequence_app _ _ _

instance mono_stableSubtowerι : Mono hF.stableSubtowerι :=
  have : ∀ n : ℕᵒᵖ, Mono (hF.stableSubtowerι.app n) := fun ⟨n⟩ ↦ by
    rw [stableSubtowerι_app]
    exact (hF.stableImage n).arrow_mono
  NatTrans.mono_of_mono_app _

end Balanced

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] {F : ℕᵒᵖ ⥤ C} (hF : F.IsMittagLefflerTower)

/-- The quotient of a Mittag–Leffler tower by its stable-image subtower is pro-zero: beyond the
stabilisation index, `F k ⟶ F n` lands in the stable image `F′ n`. -/
theorem isProZero_cokernel_stableSubtowerι : (cokernel hF.stableSubtowerι).IsProZero := by
  refine (isProZero_iff_forall_exists_le _).2 fun n ↦
    ⟨hF.stableIndex n, hF.le_stableIndex n, ?_⟩
  have h₀ : (hF.stableImage n).arrow ≫ (cokernel.π hF.stableSubtowerι).app (op n) = 0 := by
    have h := congr_app (cokernel.condition hF.stableSubtowerι) (op n)
    simp only [NatTrans.comp_app, NatTrans.app_zero, stableSubtowerι_app] at h
    -- `h` has source `stableSubtower.obj (op n)`, which is `stableImage n` by `stableSubtower_obj`
    exact h
  rw [← cancel_epi ((cokernel.π hF.stableSubtowerι).app (op (hF.stableIndex n))),
    ← (cokernel.π hF.stableSubtowerι).naturality, comp_zero,
    ← Subobject.factorThru_arrow _ _ (hF.stableImage_factors_map _ le_rfl), Category.assoc, h₀,
    comp_zero]

end Abelian

end IsMittagLefflerTower

end Functor

end CategoryTheory
