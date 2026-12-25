/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Comparable
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Linear extensions of a finite poset as words

A linear extension of a finite poset `P` with `n` elements lists the elements of `P` so that smaller
elements come first: it is a bijection `w : Fin n ≃ P` such that `w a < w b` only if `a < b`. This
file names the type of these bijections, `TauCeti.LinExt P n`. It is a reducible abbreviation of the
subtype `{w : Fin n ≃ P // StrictMono w.symm}`, so statements about that subtype apply to it.

The definition makes sense for a preorder `P`, where only the strict order has to be respected.

## Main definitions

* `TauCeti.LinExt P n`: the linear extensions of `P`, as bijections `Fin n ≃ P`.
* `TauCeti.LinExt.equivSurjectiveOrderHom`: the linear extensions of a partial order with `n`
  elements are its surjective order-preserving maps to `Fin n`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Cambridge University Press, 2012,
  §3.5.
* `TauCeti.LinExt.equivSurjectiveOrderHom` is adapted from
  `numLinearExtensions_eq_numSurjOrderPreservingMaps` in
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, file
  `EnumerativeCombinatorics/Poset/LinearExtension.lean`, by Colin Defant (Apache-2.0).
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

/-- In a linear extension, a smaller element comes earlier. -/
theorem lt_of_apply_lt [Preorder P] (w : LinExt P n) {a b : Fin n} (h : w.val a < w.val b) :
    a < b := by
  simpa using w.property h

/-- Two elements of a partial order are incomparable exactly when the one that comes earlier in a
linear extension is not smaller than the other. -/
theorem incompRel_iff_not_lt [PartialOrder P] (w : LinExt P n) {a b : Fin n} (hab : a < b) :
    IncompRel (· ≤ ·) (w.val a) (w.val b) ↔ ¬ w.val a < w.val b := by
  have hnle : ¬ w.val b ≤ w.val a := fun hle =>
    hab.not_gt (w.lt_of_apply_lt (hle.lt_of_ne (w.val.injective.ne hab.ne')))
  exact ⟨IncompRel.not_lt, (not_le_iff_lt_or_incompRel.1 hnle).resolve_left⟩

section OrderHom

variable [PartialOrder P]

/-- The linear extensions of a partial order `P` with `n` elements are the surjective
order-preserving maps `P →o Fin n`: a linear extension goes to the map giving the position of each
element. -/
noncomputable def equivSurjectiveOrderHom (hn : Nat.card P = n) :
    LinExt P n ≃ {f : P →o Fin n // Function.Surjective f} :=
  Equiv.ofBijective
    (fun w => ⟨⟨w.val.symm, w.property.monotone⟩, w.val.symm.surjective⟩) <| by
      refine ⟨fun v w hvw => Subtype.ext <| Equiv.symm_bijective.injective <| Equiv.ext fun x =>
        DFunLike.congr_fun (congrArg Subtype.val hvw) x, fun ⟨f, hf⟩ => ?_⟩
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

end OrderHom

end LinExt

end TauCeti
