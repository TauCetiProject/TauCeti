/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Equivalence relations on `ℕ`

Congruence modulo `k + 1` on `ℕ` is the kernel `Setoid.ker (Fin.ofNat (k + 1))` of reduction into
`Fin (k + 1)`. This file counts its classes and their elements.

An equivalence relation on `ℕ` restricts, by `Setoid.comap Fin.val`, to an equivalence relation on
each initial segment `Fin n`. The restrictions are compatible with shortening the segment, and
together they determine the relation.

## Main results

* `Setoid.infinite_setOf_ker_finOfNat`: every class of congruence modulo `k + 1` is infinite.
* `Setoid.enatCard_quotient_ker_finOfNat`: congruence modulo `k + 1` has `k + 1` classes.
* `Setoid.comap_castLE_comap_val`, `Setoid.comap_castSucc_comap_val`: restricting a restriction to
  a shorter initial segment gives the restriction to that segment.
* `Setoid.eq_of_forall_comap_val_eq`: an equivalence relation on `ℕ` is determined by its
  restrictions to the initial segments.
* `Setoid.preimage_comap_val_eq_preimage_comap_castLE`,
  `Setoid.preimage_comap_val_eq_preimage_comap_castSucc`, `Setoid.preimage_comap_val_injective`:
  an event determined by the restriction to an initial segment is determined by the restriction
  to any longer one, and determines the set of restrictions it allows.
* `Setoid.preimage_comap_val_zero`: the restriction to the empty initial segment gives no
  information.
-/
public section

namespace Setoid

/-- Congruence modulo `k + 1` on `ℕ` has infinite classes. -/
theorem infinite_setOf_ker_finOfNat (k x : ℕ) :
    {x' | ker (Fin.ofNat (k + 1)) x x'}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun t : ℕ => x + (k + 1) * t)
    (fun a b h => by simpa using h) fun t => ?_
  simp [ker_def, Fin.ext_iff]

/-- Congruence modulo `k + 1` on `ℕ` has `k + 1` classes. -/
theorem enatCard_quotient_ker_finOfNat (k : ℕ) :
    ENat.card (Quotient (ker (Fin.ofNat (k + 1)))) = k + 1 := by
  rw [ENat.card_congr (quotientKerEquivOfSurjective (Fin.ofNat (k + 1))
    fun j => ⟨j, Fin.ofNat_val_eq_self j⟩)]
  simp

/-- Restricting to the first `m` labels a partition already restricted to the first `n ≥ m`
labels gives its restriction to the first `m` labels. -/
@[simp]
theorem comap_castLE_comap_val {m n : ℕ} (h : m ≤ n) (r : Setoid ℕ) :
    comap (Fin.castLE h) (comap (Fin.val : Fin n → ℕ) r) = comap Fin.val r :=
  Setoid.ext fun _ _ => Iff.rfl

/-- Deleting the last label of the restriction to `n + 1` labels gives the restriction to `n`
labels. -/
@[simp]
theorem comap_castSucc_comap_val {n : ℕ} (r : Setoid ℕ) :
    comap Fin.castSucc (comap (Fin.val : Fin (n + 1) → ℕ) r) = comap Fin.val r :=
  Setoid.ext fun _ _ => Iff.rfl

/-- A partition of `ℕ` is determined by its restrictions to the initial segments. -/
theorem eq_of_forall_comap_val_eq {r r' : Setoid ℕ}
    (h : ∀ n, comap (Fin.val : Fin n → ℕ) r = comap Fin.val r') : r = r' := by
  ext a b
  have hab := (Setoid.ext_iff.1 (h (max a b + 1))) ⟨a, by omega⟩ ⟨b, by omega⟩
  simpa only [comap_rel] using hab

/-- An event determined by the restriction to the first `m` labels is also determined by the
restriction to the first `n ≥ m` labels. -/
theorem preimage_comap_val_eq_preimage_comap_castLE {m n : ℕ} (h : m ≤ n)
    (S : Set (Setoid (Fin m))) :
    comap Fin.val ⁻¹' S = comap (Fin.val : Fin n → ℕ) ⁻¹' (comap (Fin.castLE h) ⁻¹' S) := by
  ext r
  simp only [Set.mem_preimage, comap_castLE_comap_val]

/-- An event determined by the restriction to the first `n` labels is also determined by the
restriction to the first `n + 1` labels. -/
theorem preimage_comap_val_eq_preimage_comap_castSucc {n : ℕ} (S : Set (Setoid (Fin n))) :
    comap Fin.val ⁻¹' S = comap (Fin.val : Fin (n + 1) → ℕ) ⁻¹' (comap Fin.castSucc ⁻¹' S) := by
  ext r
  simp only [Set.mem_preimage, comap_castSucc_comap_val]

/-- Every partition of `ℕ` restricts to the only partition of the empty initial segment. -/
@[simp]
theorem preimage_comap_val_zero (p : Setoid (Fin 0)) :
    comap (Fin.val : Fin 0 → ℕ) ⁻¹' {p} = Set.univ :=
  Set.eq_univ_of_forall fun _ =>
    Set.mem_preimage.2 (Set.mem_singleton_iff.2 (Setoid.ext fun i => i.elim0))

/-- An event determined by the restriction to the first `n` labels determines the set of
restrictions it allows, since every partition of `Fin n` extends to a partition of `ℕ`. -/
theorem preimage_comap_val_injective (n : ℕ) :
    Function.Injective fun S : Set (Setoid (Fin n)) => comap (Fin.val : Fin n → ℕ) ⁻¹' S :=
  Set.preimage_injective.2 (comap_surjective _ Fin.val_injective)

end Setoid
