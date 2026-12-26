/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Basic.Finite.Defs
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Tactic.Abel
import TauCeti.GroupTheory.NoncommPiCoprod

/-!
# Potentials of closed functions on the edges of an integer lattice

Let `ι` be finite and let `c i x`, for `i : ι` and `x : ι → ℤ`, be elements of a commutative
group `G`, thought of as the values of a multiplicative one-cochain on the edges from `x` to
`x + eᵢ` of the lattice `ℤ^ι`. A *potential* of `c` is a function `f` on the lattice with
`f (x + eᵢ) = c i x * f x` for all `i` and `x`, so that `c` is the multiplicative forward difference
of `f`. This file shows that `c` has a potential exactly when it is *closed*: around every square
of the lattice the two products of its values agree
(`TauCeti.exists_forall_apply_add_single_eq_mul_iff`). This is the vanishing of the first
cohomology of `ℤ^ι` with its cubical structure.

The step maps `(x, g) ↦ (x + eᵢ, c i x * g)` are permutations of `(ι → ℤ) × G`, and `c` is closed
exactly when they commute. In that case they generate an action of the group `ℤ^ι`, and the orbit
of `(0, 1)` is the graph of a potential.

## Main results

* `TauCeti.exists_forall_apply_add_single_eq_mul_iff`: a cochain on the edges of `ℤ^ι` has a
  potential if and only if it is closed.
-/

public section

namespace TauCeti

variable {ι G : Type*} [DecidableEq ι] [CommGroup G]

/-- The step in the direction `i`: the permutation `(x, g) ↦ (x + eᵢ, c i x * g)`. -/
private def potentialStep (c : ι → (ι → ℤ) → G) (i : ι) : Equiv.Perm ((ι → ℤ) × G) where
  toFun p := (p.1 + Pi.single i 1, c i p.1 * p.2)
  invFun p := (p.1 - Pi.single i 1, (c i (p.1 - Pi.single i 1))⁻¹ * p.2)
  left_inv p := by simp
  right_inv p := by simp

private theorem commute_potentialStep {c : ι → (ι → ℤ) → G}
    (hc : ∀ i j x, c i x * c j (x + Pi.single i 1) = c j x * c i (x + Pi.single j 1)) (i j : ι) :
    Commute (potentialStep c i) (potentialStep c j) := by
  refine Equiv.ext fun p ↦ Prod.ext ?_ ?_
  · simp only [Equiv.Perm.mul_apply, potentialStep, Equiv.coe_fn_mk]
    abel
  · simp only [Equiv.Perm.mul_apply, potentialStep, Equiv.coe_fn_mk, ← mul_assoc]
    rw [mul_comm (c i _), mul_comm (c j (_ + _)), hc j i]

/-- The powers of the step in the direction `i` translate the lattice in that direction. -/
private theorem potentialStep_zpow_apply_fst (c : ι → (ι → ℤ) → G) (i : ι) (n : ℤ)
    (p : (ι → ℤ) × G) : ((potentialStep c i ^ n) p).1 = p.1 + Pi.single i n := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih, Pi.single_add]
    simp only [potentialStep, Equiv.coe_fn_mk]
    abel
  | pred n ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, Pi.single_sub]
    simp only [potentialStep, Equiv.Perm.inv_def, Equiv.coe_fn_symm_mk]
    abel

/-- **Closed functions on the edges of an integer lattice are exact.** For a function `c` on the
edges of the lattice `ℤ^ι` with values in a commutative group, where `c i x` is the value on the
edge from `x` to `x + eᵢ`, there is a function `f` on the lattice with `f (x + eᵢ) = c i x * f x`
if and only if the two products of values of `c` around every square of the lattice agree. -/
theorem exists_forall_apply_add_single_eq_mul_iff [Finite ι] {c : ι → (ι → ℤ) → G} :
    (∃ f : (ι → ℤ) → G, ∀ i x, f (x + Pi.single i 1) = c i x * f x) ↔
      ∀ i j x, c i x * c j (x + Pi.single i 1) = c j x * c i (x + Pi.single j 1) := by
  constructor
  · rintro ⟨f, hf⟩ i j x
    have h (i j : ι) : c i x * c j (x + Pi.single i 1) =
        f (x + Pi.single i 1 + Pi.single j 1) / f x := by
      rw [hf j, hf i, eq_div_iff_mul_eq', mul_left_comm, mul_comm (c i x), mul_comm (c i x)]
      ac_rfl
    rw [h i j, h j i, add_right_comm]
  intro hc
  have := Fintype.ofFinite ι
  -- The commuting steps generate an action `Φ` of the group `ℤ^ι`.
  let Φ : (ι → Multiplicative ℤ) →* Equiv.Perm ((ι → ℤ) × G) :=
    zpowersPiHom (potentialStep c) (commute_potentialStep hc)
  have hΦ (i : ι) : Φ (Pi.mulSingle i (Multiplicative.ofAdd 1)) = potentialStep c i :=
    zpowersPiHom_mulSingle _ _ i
  -- It acts on the lattice by translations.
  have hfst (y : ι → Multiplicative ℤ) : ∀ p, (Φ y p).1 = p.1 + fun i ↦ (y i).toAdd := by
    induction y using Pi.mulSingle_induction with
    | one => simp [Pi.zero_def]
    | mul y z hy hz =>
      intro p
      ext j
      simp [hy, hz, add_left_comm, add_comm]
    | mulSingle i m =>
      intro p
      have hm : (Pi.mulSingle i m : ι → Multiplicative ℤ) =
          Pi.mulSingle i (Multiplicative.ofAdd 1) ^ m.toAdd := by
        rw [← Pi.mulSingle_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
      rw [hm, map_zpow, hΦ, potentialStep_zpow_apply_fst]
      ext j
      obtain rfl | h := eq_or_ne j i <;> simp [*]
  refine ⟨fun x ↦ (Φ (fun i ↦ Multiplicative.ofAdd (x i)) (0, 1)).2, fun i x ↦ ?_⟩
  have hadd : (fun j ↦ Multiplicative.ofAdd ((x + Pi.single i 1 : ι → ℤ) j)) =
      Pi.mulSingle i (Multiplicative.ofAdd 1) * fun j ↦ Multiplicative.ofAdd (x j) := by
    ext j
    obtain rfl | h := eq_or_ne j i <;> simp [*, add_comm]
  beta_reduce
  rw [hadd, map_mul, Equiv.Perm.mul_apply, hΦ]
  have hx := hfst (fun i ↦ Multiplicative.ofAdd (x i)) (0, 1)
  simp only [zero_add, toAdd_ofAdd] at hx
  simp only [potentialStep, Equiv.coe_fn_mk, hx]

end TauCeti
