/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Prod.Lex.Basic
import TauCeti.Data.Fin.Tuple.Sort
import TauCeti.RingTheory.Polynomial.Roots
import TauCeti.Topology.Order.FiniteFamily

/-!
# The lexicographic chamber of complex tuples

`TauCeti.lexChamber n` is the set of tuples `z : Fin n → ℂ` that are strictly increasing for the
lexicographic order of `(Re z, Im z)`. Every tuple of distinct complex numbers has exactly one
reordering in it (`Function.Injective.exists_comp_perm_mem_lexChamber`,
`TauCeti.eq_of_comp_perm_mem_lexChamber`), so it is a fundamental domain for the permutation
action on tuples with distinct entries; in particular two tuples in the chamber with the same
entries are equal (`TauCeti.eq_of_mem_lexChamber_of_prod_eq`). Tuples with strictly increasing real
parts are interior points of the chamber (`StrictMono.mem_interior_lexChamber_of_re`).
-/

public section

open Set Polynomial

namespace TauCeti

variable {n : ℕ}

/-- The tuples of complex numbers that are strictly increasing for the lexicographic order of
`(Re z, Im z)`. Every tuple of distinct complex numbers has exactly one reordering in it. -/
def lexChamber (n : ℕ) : Set (Fin n → ℂ) :=
  {z | StrictMono fun i ↦ toLex ((z i).re, (z i).im)}

/-- Membership in the lexicographic chamber. -/
@[simp]
theorem mem_lexChamber_iff {z : Fin n → ℂ} :
    z ∈ lexChamber n ↔ StrictMono fun i ↦ toLex ((z i).re, (z i).im) :=
  Iff.rfl

/-- A tuple in the lexicographic chamber has distinct entries. -/
theorem injective_of_mem_lexChamber {z : Fin n → ℂ} (hz : z ∈ lexChamber n) :
    Function.Injective z :=
  fun _ _ h ↦ hz.injective (congrArg (fun w : ℂ ↦ toLex (w.re, w.im)) h)

/-- At most one reordering of a tuple lies in the lexicographic chamber. -/
theorem eq_of_comp_perm_mem_lexChamber {z : Fin n → ℂ} {σ τ : Equiv.Perm (Fin n)}
    (hσ : z ∘ σ ∈ lexChamber n) (hτ : z ∘ τ ∈ lexChamber n) : σ = τ := by
  -- Both `σ` and `τ` are the sorting permutation of the lexicographic keys of `z`.
  let k (i : Fin n) : ℝ ×ₗ ℝ := toLex ((z i).re, (z i).im)
  have hσk : StrictMono (k ∘ σ) := mem_lexChamber_iff.1 hσ
  have hk : Function.Injective k := hσk.injective.of_comp_right σ.surjective
  exact ((Tuple.strictMono_comp_perm_iff_sort_eq hk σ).1 hσk).symm.trans
    ((Tuple.strictMono_comp_perm_iff_sort_eq hk τ).1 (mem_lexChamber_iff.1 hτ))

/-- Two tuples in the lexicographic chamber that are the roots of the same polynomial, with
multiplicity, are equal. -/
theorem eq_of_mem_lexChamber_of_prod_eq {z w : Fin n → ℂ} (hz : z ∈ lexChamber n)
    (hw : w ∈ lexChamber n) (h : ∏ i, (X - C (z i)) = ∏ i, (X - C (w i))) : z = w := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_prod_X_sub_C_eq_prod_X_sub_C h
  obtain rfl : w = z ∘ σ := funext hσ
  rw [eq_of_comp_perm_mem_lexChamber hw (τ := Equiv.refl _) hz, Equiv.coe_refl, Function.comp_id]

/-- Every tuple of distinct complex numbers has a reordering in the lexicographic chamber. -/
theorem _root_.Function.Injective.exists_comp_perm_mem_lexChamber {z : Fin n → ℂ}
    (hz : Function.Injective z) : ∃ σ : Equiv.Perm (Fin n), z ∘ σ ∈ lexChamber n :=
  ⟨Tuple.sort _,
    Tuple.strictMono_comp_sort ((toLex.injective.comp Complex.equivRealProd.injective).comp hz)⟩

/-- A tuple with strictly increasing real parts is an interior point of the lexicographic
chamber. -/
theorem _root_.StrictMono.mem_interior_lexChamber_of_re {z : Fin n → ℂ}
    (hz : StrictMono fun i ↦ (z i).re) : z ∈ interior (lexChamber n) := by
  -- Strictly increasing real parts are strictly decreasing ones in the order dual.
  have hopen : IsOpen {w : Fin n → ℂ | StrictMono fun i ↦ (w i).re} :=
    (isOpen_setOf_strictAnti (Y := ℝᵒᵈ)).preimage
      (continuous_pi fun i ↦ continuous_toDual.comp (Complex.continuous_re.comp
        (continuous_apply i)))
  refine interior_maximal ?_ hopen hz
  exact fun w hw _ _ hij ↦ Prod.Lex.toLex_lt_toLex.2 (Or.inl (hw hij))

end TauCeti
