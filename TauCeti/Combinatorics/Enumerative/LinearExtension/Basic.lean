/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Comparable
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Order.Extension.Fintype

/-!
# Linear extensions of a finite poset as words

A linear extension of a finite poset `P` with `n` elements lists the elements of `P` so that smaller
elements come first: it is a bijection `w : Fin n ≃ P` such that `w a < w b` only if `a < b`. This
file names the type of these bijections, `TauCeti.LinExt P n`. It is a reducible abbreviation of the
subtype `{w : Fin n ≃ P // StrictMono w.symm}`, so statements about that subtype apply to it.

The definition makes sense for a preorder `P`, where only the strict order has to be respected.

## Main definitions

* `TauCeti.LinExt P n`: the linear extensions of `P`, as bijections `Fin n ≃ P`.
* `TauCeti.LinExt.init`: the linear extension left after deleting the last letter.
* `TauCeti.LinExt.cast`: the change of the number of letters in the type of a linear extension to an
  equal number.
* `TauCeti.LinExt.equivSurjectiveOrderHom`: the linear extensions of a partial order with `n`
  elements are its surjective order-preserving maps to `Fin n`.
* `TauCeti.LinExt.equivMonotone`: the linear extensions of a partial order are its monotone
  bijections with `Fin n`.
* `OrderIso.linExtCongr`: an order isomorphism `P ≃o Q` carries linear extensions of `P` to linear
  extensions of `Q`.
* `TauCeti.LinExt.dualEquiv`: reversing a linear extension of `P` gives a linear extension of the
  opposite order `Pᵒᵈ`.

## Main results

* `TauCeti.LinExt.comp_val_injective`: for an injective labelling `γ` of `P`, a linear extension
  `w` is determined by its label word `γ ∘ w`.
* `TauCeti.LinExt.nonempty`: a finite preorder has a linear extension. For `n = Fintype.card P` this
  is also an instance.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Cambridge University Press, 2012,
  §3.5, and §3.20 for the reversal `w*`.
* `TauCeti.LinExt.equivSurjectiveOrderHom` is adapted from
  `numLinearExtensions_eq_numSurjOrderPreservingMaps` in
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, file
  `EnumerativeCombinatorics/Poset/LinearExtension.lean`, by Colin Defant (Apache-2.0).
* The reversal is `EnumerativeCombinatorics.exists_dualLabel_labelFn_eq` in
  AxiomMath/EnumerativeCombinatorics (Colin Defant, Apache-2.0),
  `EnumerativeCombinatorics/Poset/Promotion/PromotionEvacuation.lean` at commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, stated there for label functions `P → ℕ`.
-/

public section

namespace TauCeti

/-- The linear extensions of `P`, as bijections `w : Fin n ≃ P` listing the elements of `P` so that
`w a < w b` only if `a < b`; equivalently, the position `w.symm` is strictly monotone. There are
none unless `P` has exactly `n` elements. This is not Mathlib's `LinearExtension P`, a copy of `P`
with one chosen linear order. -/
abbrev LinExt (P : Type*) [Preorder P] (n : ℕ) : Type _ :=
  {w : Fin n ≃ P // StrictMono w.symm}

namespace LinExt

variable {P : Type*} {n : ℕ}

/-- Delete the last letter of a linear extension and restrict the preorder to the other letters. -/
def init [Preorder P] (w : LinExt P (n + 1)) :
    LinExt {x : P // x ≠ w.val (Fin.last n)} n :=
  ⟨(finSuccAboveEquiv (Fin.last n)).trans
    (w.val.subtypeEquiv fun _ => w.val.injective.ne_iff.symm), by
      intro x y h
      simpa only [Equiv.symm_trans_apply, finSuccAboveEquiv_symm_apply_last,
        Equiv.subtypeEquiv_symm, Equiv.subtypeEquiv_apply, Fin.lt_def, Fin.val_castLT] using
        w.property (Subtype.coe_lt_coe.mpr h)⟩

@[simp]
theorem coe_val_init_apply [Preorder P] (w : LinExt P (n + 1)) (i : Fin n) :
    (w.init.val i).val = w.val i.castSucc := by
  simp [init, finSuccAboveEquiv_apply]

@[simp]
theorem castSucc_symm_val_init_apply [Preorder P] (w : LinExt P (n + 1))
    (x : {x : P // x ≠ w.val (Fin.last n)}) :
    (w.init.val.symm x).castSucc = w.val.symm x.val := by
  apply w.val.injective
  simp [← coe_val_init_apply]

/-- In a linear extension, a smaller element comes earlier. -/
theorem lt_of_apply_lt [Preorder P] (w : LinExt P n) {a b : Fin n} (h : w.val a < w.val b) :
    a < b := by
  simpa using w.property h

/-- Linear extensions are equal when they list every element at the same position. -/
theorem ext_symm [Preorder P] {v w : LinExt P n} (h : ∀ x, v.val.symm x = w.val.symm x) : v = w :=
  Subtype.ext <| Equiv.symm_bijective.injective <| Equiv.ext h

/-- Two elements of a partial order are incomparable exactly when the one that comes earlier in a
linear extension is not smaller than the other. -/
theorem incompRel_iff_not_lt [PartialOrder P] (w : LinExt P n) {a b : Fin n} (hab : a < b) :
    IncompRel (· ≤ ·) (w.val a) (w.val b) ↔ ¬ w.val a < w.val b := by
  have hnle : ¬ w.val b ≤ w.val a := fun hle =>
    hab.not_gt (w.lt_of_apply_lt (hle.lt_of_ne (w.val.injective.ne hab.ne')))
  exact ⟨IncompRel.not_lt, (not_le_iff_lt_or_incompRel.1 hnle).resolve_left⟩

/-- **Label words determine linear extensions**: for an injective labelling `γ : P → L`, distinct
linear extensions `w` have distinct label words `γ ∘ w`. So, by `Nat.card_range_of_injective`, the
label words of the linear extensions of `P` are as many as the linear extensions. -/
theorem comp_val_injective [Preorder P] {L : Type*} {γ : P → L} (hγ : Function.Injective γ) :
    Function.Injective fun w : LinExt P n => γ ∘ w.val :=
  hγ.comp_left.comp (DFunLike.coe_injective.comp Subtype.val_injective)

section cast

variable [Preorder P] {m k : ℕ}

/-- Change the number `m` of letters in `w : LinExt P m` to an equal number `n`. The word stays the
same. -/
protected def cast (w : LinExt P m) (h : m = n) : LinExt P n :=
  ⟨(finCongr h.symm).trans w.val, fun _ _ hxy => w.property hxy⟩

@[simp]
theorem val_cast_apply (w : LinExt P m) (h : m = n) (a : Fin n) :
    (w.cast h).val a = w.val (a.cast h.symm) :=
  (rfl)

@[simp]
theorem symm_val_cast_apply (w : LinExt P m) (h : m = n) (x : P) :
    (w.cast h).val.symm x = (w.val.symm x).cast h :=
  (rfl)

@[simp]
theorem cast_rfl (w : LinExt P n) : w.cast rfl = w :=
  (rfl)

@[simp]
theorem cast_cast (w : LinExt P m) (h : m = n) (h' : n = k) :
    (w.cast h).cast h' = w.cast (h.trans h') :=
  (rfl)

end cast

section OrderHom

variable [PartialOrder P]

/-- The linear extensions of a partial order `P` with `n` elements are the surjective
order-preserving maps `P →o Fin n`: a linear extension goes to the map giving the position of each
element. -/
noncomputable def equivSurjectiveOrderHom (hn : Nat.card P = n) :
    LinExt P n ≃ {f : P →o Fin n // Function.Surjective f} :=
  Equiv.ofBijective
    (fun w => ⟨⟨w.val.symm, w.property.monotone⟩, w.val.symm.surjective⟩) <| by
      refine ⟨fun v w hvw => ext_symm fun x => DFunLike.congr_fun (congrArg Subtype.val hvw) x,
        fun ⟨f, hf⟩ => ?_⟩
      have hbij : Function.Bijective f := by
        cases finite_or_infinite P
        · exact hf.bijective_of_nat_card_le (by rw [hn, Nat.card_fin])
        · -- then `n = Nat.card P = 0`, and there is no map from `P` to `Fin 0`
          obtain rfl : 0 = n := Nat.card_eq_zero_of_infinite.symm.trans hn
          exact ⟨fun x => (f x).elim0, hf⟩
      exact ⟨⟨(Equiv.ofBijective f hbij).symm, f.monotone.strictMono_of_injective hbij.injective⟩,
        rfl⟩

/-- The order-preserving map of a linear extension gives the position of each element. -/
@[simp]
theorem equivSurjectiveOrderHom_apply (hn : Nat.card P = n) (w : LinExt P n) (x : P) :
    (equivSurjectiveOrderHom hn w).val x = w.val.symm x :=
  (rfl)

/-- In the linear extension of a surjective order-preserving map `f`, the element `x` has position
`f x`. -/
@[simp]
theorem equivSurjectiveOrderHom_symm_symm_apply (hn : Nat.card P = n)
    (f : {f : P →o Fin n // Function.Surjective f}) (x : P) :
    ((equivSurjectiveOrderHom hn).symm f).val.symm x = f.val x := by
  rw [← equivSurjectiveOrderHom_apply hn, Equiv.apply_symm_apply]

/-- The linear extensions of a partial order `P` are the monotone bijections of `P` with `Fin n`: a
linear extension goes to the bijection giving the position of each element. -/
def equivMonotone (P : Type*) [PartialOrder P] (n : ℕ) :
    LinExt P n ≃ {e : P ≃ Fin n // Monotone e} :=
  (Equiv.symmEquiv (Fin n) P).subtypeEquiv fun w =>
    ⟨StrictMono.monotone, fun h => h.strictMono_of_injective w.symm.injective⟩

/-- The monotone bijection of a linear extension gives the position of each element. -/
@[simp]
theorem val_equivMonotone_apply (w : LinExt P n) : (equivMonotone P n w).val = w.val.symm :=
  (rfl)

/-- The linear extension of a monotone bijection `e` lists the element `e.symm a` at place `a`. -/
@[simp]
theorem val_equivMonotone_symm_apply (e : {e : P ≃ Fin n // Monotone e}) :
    ((equivMonotone P n).symm e).val = e.val.symm :=
  (rfl)

end OrderHom

/-- **A finite preorder has a linear extension.** Only its strict order has to be respected. -/
theorem nonempty [Preorder P] [Fintype P] (hn : Fintype.card P = n) :
    Nonempty (LinExt P n) := by
  -- in the opposite order, listing larger elements first lists smaller elements of `P` first
  obtain ⟨e, he⟩ := Fintype.exists_equiv_fin_lt_of_lt (OrderDual.toDual : P → Pᵒᵈ) hn
  exact ⟨⟨e, fun s t hst => he _ _ (by simpa using hst)⟩⟩

/-- A finite preorder `P` has a linear extension, with positions in `Fin (Fintype.card P)`. -/
instance [Preorder P] [Fintype P] : Nonempty (LinExt P (Fintype.card P)) :=
  LinExt.nonempty rfl

end LinExt

end TauCeti

namespace OrderIso

open TauCeti

variable {P Q R : Type*} [Preorder P] [Preorder Q] [Preorder R] {n : ℕ}

/-- An order isomorphism `e : P ≃o Q` carries the linear extensions of `P` to those of `Q`, by
applying `e` to each letter. -/
def linExtCongr (e : P ≃o Q) (n : ℕ) : LinExt P n ≃ LinExt Q n :=
  ((Equiv.refl (Fin n)).equivCongr e.toEquiv).subtypeEquiv fun _ =>
    ⟨fun h => h.comp e.symm.strictMono, fun h x y hxy => by simpa using h (e.strictMono hxy)⟩

@[simp]
theorem val_linExtCongr_apply (e : P ≃o Q) (w : LinExt P n) (a : Fin n) :
    (e.linExtCongr n w).val a = e (w.val a) :=
  (rfl)

@[simp]
theorem symm_val_linExtCongr_apply (e : P ≃o Q) (w : LinExt P n) (x : Q) :
    (e.linExtCongr n w).val.symm x = w.val.symm (e.symm x) :=
  (rfl)

@[simp]
theorem linExtCongr_symm (e : P ≃o Q) (n : ℕ) :
    (e.linExtCongr n).symm = e.symm.linExtCongr n :=
  (rfl)

@[simp]
theorem linExtCongr_refl (P : Type*) [Preorder P] (n : ℕ) :
    (OrderIso.refl P).linExtCongr n = Equiv.refl (LinExt P n) :=
  (rfl)

@[simp]
theorem linExtCongr_trans (e : P ≃o Q) (f : Q ≃o R) (n : ℕ) :
    (e.linExtCongr n).trans (f.linExtCongr n) = (e.trans f).linExtCongr n :=
  (rfl)

@[simp]
theorem linExtCongr_cast (e : P ≃o Q) {m : ℕ} (w : LinExt P m) (h : m = n) :
    e.linExtCongr n (w.cast h) = (e.linExtCongr m w).cast h :=
  (rfl)

end OrderIso

namespace TauCeti

namespace LinExt

variable {P : Type*} {n : ℕ}

/-- Reversal of words, `w ↦ w*`, as an equivalence between the linear extensions of `P` and those of
the opposite order `Pᵒᵈ`. -/
def dualEquiv (P : Type*) [Preorder P] (n : ℕ) : LinExt P n ≃ LinExt Pᵒᵈ n :=
  (Fin.revPerm.equivCongr OrderDual.toDual).subtypeEquiv fun _ =>
    ⟨fun h _ _ hxy => Fin.rev_lt_rev.2 (h (OrderDual.ofDual_lt_ofDual.2 hxy)),
      fun h _ _ hxy => Fin.rev_lt_rev.1 (h (OrderDual.toDual_lt_toDual.2 hxy))⟩

section dualEquiv

variable [Preorder P]

@[simp]
theorem val_dualEquiv_apply (w : LinExt P n) (a : Fin n) :
    (dualEquiv P n w).val a = OrderDual.toDual (w.val a.rev) :=
  (rfl)

@[simp]
theorem val_dualEquiv_symm_apply (w : LinExt Pᵒᵈ n) (a : Fin n) :
    ((dualEquiv P n).symm w).val a = OrderDual.ofDual (w.val a.rev) :=
  (rfl)

/-- The position of an element in the reversed word. -/
@[simp]
theorem symm_val_dualEquiv_apply (w : LinExt P n) (x : Pᵒᵈ) :
    (dualEquiv P n w).val.symm x = (w.val.symm (OrderDual.ofDual x)).rev :=
  (rfl)

/-- The position of an element in the reversed word. -/
@[simp]
theorem symm_val_dualEquiv_symm_apply (w : LinExt Pᵒᵈ n) (x : P) :
    ((dualEquiv P n).symm w).val.symm x = (w.val.symm (OrderDual.toDual x)).rev :=
  (rfl)

/-- Reversing a word twice gives the word back, as a word in `Pᵒᵈᵒᵈ`. -/
@[simp]
theorem dualEquiv_dualEquiv (w : LinExt P n) :
    dualEquiv Pᵒᵈ n (dualEquiv P n w) = (OrderIso.dualDual P).linExtCongr n w :=
  Subtype.ext <| Equiv.ext fun a => by simp

/-- Reversal of words is natural in `P`. -/
@[simp]
theorem dualEquiv_linExtCongr {Q : Type*} [Preorder Q] (e : P ≃o Q) (w : LinExt P n) :
    dualEquiv Q n (e.linExtCongr n w) = e.dual.linExtCongr n (dualEquiv P n w) :=
  Subtype.ext <| Equiv.ext fun a => by simp

@[simp]
theorem dualEquiv_cast {m : ℕ} (w : LinExt P m) (h : m = n) :
    dualEquiv P n (w.cast h) = (dualEquiv P m w).cast h := by
  subst h
  simp

end dualEquiv

end LinExt

end TauCeti
