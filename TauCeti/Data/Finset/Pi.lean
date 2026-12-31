/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Pi
public import TauCeti.Logic.Function.Extend
import Mathlib.Data.Fintype.BigOperators

/-!
# Dependent functions on finite sets: restriction, extension by zero and gluing

For disjoint finite sets `s` and `t`, Mathlib's `Equiv.piFinsetUnion` identifies pairs of
dependent functions on `s` and on `t` with dependent functions on `s ∪ t`. This file describes it
through the restrictions `Finset.restrict₂` to the two pieces: a function on `s ∪ t` is determined
by its two restrictions (`Finset.restrict₂_union_ext`), restricting twice is restricting once
(`Finset.restrict₂_restrict₂`), the restrictions of
`Equiv.piFinsetUnion π h (f, g)` are `f` and `g`, and the inverse equivalence takes the two
restrictions (`Equiv.piFinsetUnion_symm_apply`).

The identification is associative: gluing `f`, `g` and `k` on pairwise disjoint `s`, `t` and `u`
as `f` with the gluing of `g` and `k`, or as the gluing of `f` and `g` with `k`, gives the same
function once `s ∪ (t ∪ u)` is identified with `(s ∪ t) ∪ u`
(`Equiv.restrict₂_piFinsetUnion_assoc`).

In the other direction, `Finset.extendByZero₂ t f` extends a function `f` on `s` by zero to a
function on `t`. For `s ⊆ t` it is a right inverse of `Finset.restrict₂`
(`Finset.restrict₂_extendByZero₂`), and a left inverse on the functions vanishing off `s`
(`Finset.extendByZero₂_restrict₂`). It preserves nonnegativity (`Finset.extendByZero₂_nonneg`),
positivity (`Finset.extendByZero₂_pos_iff`) and vanishing off a finite set
(`Finset.extendByZero₂_eq_zero_of_forall`).

## Main results

* `Finset.restrict₂_pair_injective`: a function on a finite set is determined by its
  restrictions to two subsets that cover it.
* `Finset.restrict₂_union_ext`: a function on `s ∪ t` is determined by its restrictions.
* `Finset.restrict₂_surjective`: restriction to a smaller finite set is surjective when every
  fibre is nonempty.
* `Finset.preimage_singleton_restrict_union_eq_inter`: restriction fibers over a union intersect.
* `Finset.restrict₂_extendByZero₂` and `Finset.extendByZero₂_restrict₂`: extension by zero and
  restriction are inverse on the functions vanishing off `s`.
* `Finset.card_fun_subtype_notMem`: the number of functions from the elements of `s` outside `t`
  to a finite type `S` is `Fintype.card S ^ (s \ t).card`.
* `Equiv.restrict₂_piFinsetUnion_left` and `Equiv.restrict₂_piFinsetUnion_right`: the two
  restrictions of a glued function.
* `Equiv.piFinsetUnion_symm_apply`: the inverse of `Equiv.piFinsetUnion` takes restrictions.
* `Equiv.restrict₂_piFinsetUnion_assoc`: associativity of gluing.
* `TauCeti.exists_eq_comp_restrict_of_forall_eq`: a function on a set of dependent functions that
  depends only on the coordinates in a finite set factors through the restriction to it.
* `TauCeti.univConfigEquiv`: identifies configurations on `Finset.univ` with configurations on the
  whole finite index type `ι`.
-/

public section

namespace Finset

variable {ι : Type*} {π : ι → Type*} {s t u : Finset ι}

/-- The fiber of restriction to a union is the intersection of the two restriction fibers. -/
theorem preimage_singleton_restrict_union_eq_inter [DecidableEq ι] (s t : Finset ι)
    (x : ∀ i, π i) :
    (s ∪ t).restrict ⁻¹' {(s ∪ t).restrict x} =
      s.restrict ⁻¹' {s.restrict x} ∩ t.restrict ⁻¹' {t.restrict x} := by
  ext y
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, funext_iff,
    Finset.restrict, Subtype.forall, Finset.forall_mem_union]

/-- Restricting to a finite set itself is the identity. -/
@[simp]
theorem restrict₂_refl : restrict₂ (π := π) (subset_refl s) = id :=
  (rfl)

/-- Restricting from `u` to `t` and then to `s` is restricting from `u` to `s`. -/
@[simp]
theorem restrict₂_restrict₂ (hst : s ⊆ t) (htu : t ⊆ u) (f : ∀ i : u, π i) :
    restrict₂ hst (restrict₂ htu f) = restrict₂ (hst.trans htu) f :=
  (rfl)

/-- Restricting to two subsets that cover `u` determines a dependent function on `u`. -/
theorem restrict₂_pair_injective [DecidableEq ι] (hs : s ⊆ u) (ht : t ⊆ u)
    (hu : u ⊆ s ∪ t) :
    Function.Injective (fun f : (i : u) → π i ↦ (restrict₂ hs f, restrict₂ ht f)) := by
  intro f g h
  funext i
  rcases mem_union.mp (hu i.property) with hi | hi
  · exact congrFun (congrArg Prod.fst h) ⟨i, hi⟩
  · exact congrFun (congrArg Prod.snd h) ⟨i, hi⟩

/-- A dependent function on `s ∪ t` is determined by its restrictions to `s` and to `t`. -/
theorem restrict₂_union_ext [DecidableEq ι] {f g : ∀ i : (s ∪ t : Finset ι), π i}
    (hs : restrict₂ subset_union_left f = restrict₂ subset_union_left g)
    (ht : restrict₂ subset_union_right f = restrict₂ subset_union_right g) : f = g :=
  restrict₂_pair_injective subset_union_left subset_union_right subset_rfl (Prod.ext hs ht)

/-- Restriction to a smaller finite set is surjective when every fibre `π i` is nonempty: extend a
function on `s` by arbitrary values outside `s`. This is
`Function.Injective.surjective_pi_comp_right` for the inclusion of `s` into `t`. -/
theorem restrict₂_surjective [∀ i, Nonempty (π i)] (hst : s ⊆ t) :
    Function.Surjective (restrict₂ (π := π) hst) :=
  (Set.inclusion_injective (coe_subset.2 hst)).surjective_pi_comp_right
    (G := fun i : t ↦ π i) fun _ ↦ Classical.arbitrary _

section ExtendByZero

variable [DecidableEq ι] [∀ i, Zero (π i)]

/-- Extension by zero of a dependent function on `s` to a dependent function on `t`: it agrees
with `f` at the indices in `s` and vanishes at the others. For `s ⊆ t` it is a right inverse of
`Finset.restrict₂` (`Finset.restrict₂_extendByZero₂`). -/
def extendByZero₂ (t : Finset ι) (f : ∀ i : s, π i) (i : t) : π i :=
  if h : i.val ∈ s then f ⟨i, h⟩ else 0

@[simp]
theorem extendByZero₂_of_mem (f : ∀ i : s, π i) (i : t) (h : i.val ∈ s) :
    extendByZero₂ t f i = f ⟨i, h⟩ :=
  dite_eq_left h

@[simp]
theorem extendByZero₂_of_notMem (f : ∀ i : s, π i) (i : t) (h : i.val ∉ s) :
    extendByZero₂ t f i = 0 :=
  dite_eq_right h

/-- Extending by zero from `s` to `t ⊇ s` and restricting back to `s` is the identity. -/
@[simp]
theorem restrict₂_extendByZero₂ (h : s ⊆ t) (f : ∀ i : s, π i) :
    restrict₂ h (extendByZero₂ t f) = f :=
  funext fun i ↦ extendByZero₂_of_mem f _ i.property

/-- A function on `t` vanishing off `s ⊆ t` is the extension by zero of its restriction to `s`. -/
theorem extendByZero₂_restrict₂ (h : s ⊆ t) {f : ∀ i : t, π i}
    (hf : ∀ i : t, i.val ∉ s → f i = 0) : extendByZero₂ t (restrict₂ h f) = f :=
  funext fun i ↦ by
    by_cases hi : i.val ∈ s
    · rw [extendByZero₂_of_mem _ _ hi, restrict₂]
    · rw [extendByZero₂_of_notMem _ _ hi, hf i hi]

/-- The extension by zero of a function vanishing off `u` vanishes off `u`. -/
theorem extendByZero₂_eq_zero_of_forall {u : Finset ι} {f : ∀ i : s, π i}
    (hf : ∀ i : s, i.val ∉ u → f i = 0) {i : t} (hi : i.val ∉ u) : extendByZero₂ t f i = 0 := by
  by_cases h : i.val ∈ s
  · rw [extendByZero₂_of_mem _ _ h, hf _ hi]
  · rw [extendByZero₂_of_notMem _ _ h]

end ExtendByZero

section ExtendByZeroPreorder

variable [DecidableEq ι] [∀ i, Zero (π i)] [∀ i, Preorder (π i)] {f : ∀ i : s, π i}

/-- The extension by zero of a nonnegative function is nonnegative. -/
theorem extendByZero₂_nonneg (hf : ∀ i, 0 ≤ f i) (i : t) : 0 ≤ extendByZero₂ t f i := by
  by_cases h : i.val ∈ s
  · rw [extendByZero₂_of_mem _ _ h]
    exact hf ⟨i, h⟩
  · rw [extendByZero₂_of_notMem _ _ h]

/-- The extension by zero of `f` is positive exactly at the indices of `s` where `f` is. -/
theorem extendByZero₂_pos_iff {i : t} :
    0 < extendByZero₂ t f i ↔ ∃ h : i.val ∈ s, 0 < f ⟨i, h⟩ := by
  by_cases h : i.val ∈ s
  · simp only [extendByZero₂_of_mem _ _ h, h, exists_true_left]
  · simp only [extendByZero₂_of_notMem _ _ h, lt_irrefl, h, IsEmpty.exists_iff]

end ExtendByZeroPreorder

/-- The number of functions from the elements of `s` outside `t` to a finite type `S` is
`Fintype.card S ^ (s \ t).card`. -/
theorem card_fun_subtype_notMem {S : Type*} [DecidableEq ι] [Fintype S] (s t : Finset ι) :
    Fintype.card ({i : s // (i : ι) ∉ t} → S) = Fintype.card S ^ (s \ t).card := by
  rw [Fintype.card_fun, ← Fintype.card_coe (s \ t)]
  congr 1
  exact Fintype.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ s) (· ∉ t)).trans
    (Equiv.subtypeEquivRight fun _ ↦ mem_sdiff.symm))

end Finset

namespace Equiv

open _root_.Finset

variable {ι : Type*} [DecidableEq ι] (π : ι → Type*) {s t u : Finset ι}

/-- Restricting `Equiv.piFinsetUnion π h (f, g)` to `s` gives `f`. -/
@[simp]
theorem restrict₂_piFinsetUnion_left (h : Disjoint s t) (x : (∀ i : s, π i) × ∀ i : t, π i) :
    restrict₂ subset_union_left (piFinsetUnion π h x) = x.1 :=
  funext fun i ↦ piFinsetUnion_left π h i.property _

/-- Restricting `Equiv.piFinsetUnion π h (f, g)` to `t` gives `g`. -/
@[simp]
theorem restrict₂_piFinsetUnion_right (h : Disjoint s t) (x : (∀ i : s, π i) × ∀ i : t, π i) :
    restrict₂ subset_union_right (piFinsetUnion π h x) = x.2 :=
  funext fun i ↦ piFinsetUnion_right π h i.property _

/-- The inverse of `Equiv.piFinsetUnion` takes the restrictions to the two pieces. -/
@[simp]
theorem piFinsetUnion_symm_apply (h : Disjoint s t) (f : ∀ i : (s ∪ t : Finset ι), π i) :
    (piFinsetUnion π h).symm f = (restrict₂ subset_union_left f, restrict₂ subset_union_right f) :=
  (piFinsetUnion π h).symm_apply_eq.2 <| restrict₂_union_ext (by simp) (by simp)

/-- **Gluing is associative.** For pairwise disjoint `s`, `t` and `u`, gluing `f` with the gluing
of `g` and `k` and gluing the gluing of `f` and `g` with `k` give the same function, through the
identification of `s ∪ (t ∪ u)` with `(s ∪ t) ∪ u`. -/
theorem restrict₂_piFinsetUnion_assoc (hst : Disjoint s t) (hsu : Disjoint s u)
    (htu : Disjoint t u) (f : ∀ i : s, π i) (g : ∀ i : t, π i) (k : ∀ i : u, π i) :
    restrict₂ (union_assoc s t u).le
        (piFinsetUnion π (disjoint_union_right.2 ⟨hst, hsu⟩) (f, piFinsetUnion π htu (g, k))) =
      piFinsetUnion π (disjoint_union_left.2 ⟨hsu, htu⟩) (piFinsetUnion π hst (f, g), k) := by
  funext ⟨i, hi⟩
  rcases mem_union.1 hi with hi | hu
  · rcases mem_union.1 hi with hs | ht
    · simp only [restrict₂, piFinsetUnion_left π _ hs, piFinsetUnion_left π _ (mem_union_left t hs)]
    · simp only [restrict₂, piFinsetUnion_right π _ (mem_union_left u ht),
        piFinsetUnion_left π _ ht, piFinsetUnion_left π _ (mem_union_right s ht),
        piFinsetUnion_right π _ ht]
  · simp only [restrict₂, piFinsetUnion_right π _ (mem_union_right t hu),
      piFinsetUnion_right π _ hu]

end Equiv

namespace TauCeti

/-- A function on a set `X` of dependent functions whose values depend only on the coordinates in
the finite set `s` factors through the restriction to `s`. -/
theorem exists_eq_comp_restrict_of_forall_eq {ι E : Type*} {π : ι → Type*} {X : Set (∀ i, π i)}
    {s : Finset ι} [Nonempty E] {f : X → E}
    (hf : ∀ x y : X, (∀ i ∈ s, x.val i = y.val i) → f x = f y) :
    ∃ g : (∀ i : s, π i) → E, f = g ∘ s.restrict ∘ Subtype.val :=
  (Function.factorsThrough_iff f).1 fun x y h ↦ hf x y fun i hi ↦ congrFun h ⟨i, hi⟩

variable {ι S : Type*} [Fintype ι]

/-- The configurations of the region `Finset.univ` are the configurations of the whole register. -/
def univConfigEquiv : (↥(Finset.univ : Finset ι) → S) ≃ (ι → S) :=
  (Equiv.subtypeUnivEquiv Finset.mem_univ).arrowCongr (.refl _)

/-- Evaluating `univConfigEquiv s` at a site `i` reads `s` at `⟨i, Finset.mem_univ i⟩`. -/
@[simp]
theorem univConfigEquiv_apply (s : ↥(Finset.univ : Finset ι) → S) (i : ι) :
    univConfigEquiv s i = s ⟨i, Finset.mem_univ i⟩ := by
  simp [univConfigEquiv]

/-- A configuration of the whole register, read on the region `Finset.univ`. -/
@[simp]
theorem univConfigEquiv_symm_apply (s : ι → S) (i : ↥(Finset.univ : Finset ι)) :
    univConfigEquiv.symm s i = s i := by
  simp [univConfigEquiv]

/-- A configuration of the whole register, read on the region `Finset.univ` and restricted to `A`,
is its restriction to `A`. -/
@[simp]
theorem restrict₂_univConfigEquiv_symm (A : Finset ι) (s : ι → S) :
    Finset.restrict₂ (π := fun _ ↦ S) (Finset.subset_univ A) (univConfigEquiv.symm s) =
      A.restrict s := by
  funext i
  rw [Finset.restrict₂_def, Finset.restrict_def]
  exact univConfigEquiv_symm_apply s _

end TauCeti
