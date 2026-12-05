/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.Fin.Tuple.Basic
public import TauCeti.Combinatorics.Expanders.RotationMap.Basic

import TauCeti.Data.Fin.Tuple.Basic

/-!
# Powers of rotation maps

A rotation map sends a vertex and an outgoing port to the next vertex and its arrival port.
Its `t`-th power follows a tuple of `t` outgoing ports and returns the arrival ports in
reverse order. When the original rotation map is involutive, that tuple retraces the walk.

Summing or averaging an endpoint function over the port tuples amounts to iterating the
corresponding one-step operation. Using the matrices from `RotationMap.Basic`,
`adjCount_rotationPower` and `normAdj_rotationPower` identify the adjacency-count and normalized
adjacency matrices of a walk with powers of the respective one-step matrices.

## References

* O. Reingold, S. Vadhan and A. Wigderson, *Entropy waves, the zig-zag graph product, and new
  constant-degree expanders*, Annals of Mathematics 155 (2002), §2.3.
  [arXiv:math/0406038](https://arxiv.org/abs/math/0406038)
-/

public section

open scoped BigOperators Matrix

namespace TauCeti

variable {V P : Type*}

/-- Follow the outgoing ports in order, and return the final vertex with the arrival
ports in reverse order. -/
def rotationPower (R : V × P → V × P) :
    (t : ℕ) → V × (Fin t → P) → V × (Fin t → P)
  | 0, x => x
  | t + 1, (v, k) =>
    let step := R (v, k 0)
    let rest := rotationPower R t (step.1, Fin.tail k)
    (rest.1, Fin.snoc rest.2 step.2)

variable (R : V × P → V × P)

/-- A walk of length zero stays at its starting vertex and leaves its empty tuple unchanged. -/
@[simp] theorem rotationPower_zero (x : V × (Fin 0 → P)) :
    rotationPower R 0 x = x := (rfl)

/-- Take the first step of a walk and append its arrival port after those of the remaining walk. -/
@[simp] theorem rotationPower_succ (t : ℕ) (x : V × (Fin (t + 1) → P)) :
    rotationPower R (t + 1) x =
      let step := R (x.1, x.2 0)
      let rest := rotationPower R t (step.1, Fin.tail x.2)
      (rest.1, Fin.snoc rest.2 step.2) := (rfl)

/-- Appending an outgoing port extends the walk by one step and prepends its arrival port. -/
theorem rotationPower_succ_snoc (t : ℕ) (v : V) (k : Fin t → P) (i : P) :
    rotationPower R (t + 1) (v, Fin.snoc k i) =
      let rest := rotationPower R t (v, k)
      let step := R (rest.1, i)
      (step.1, Fin.cons step.2 rest.2) := by
  induction t generalizing v with
  | zero =>
    simp only [rotationPower_succ, Fin.snoc_zero, rotationPower_zero]
    congr 1
    funext j
    rw [Fin.eq_zero j, Fin.cons_zero]
  | succ t ih =>
    rw [rotationPower_succ]
    dsimp only
    rw [Fin.tail_snoc, Fin.snoc_apply_zero, ih, rotationPower_succ]
    simp only [Fin.cons_snoc_eq_snoc_cons]

/-- If each step can be reversed by its arrival port, the powered rotation is involutive. -/
theorem rotationPower_involutive {R : V × P → V × P} (hR : Function.Involutive R) (t : ℕ) :
    Function.Involutive (rotationPower R t) := by
  induction t with
  | zero =>
    intro x
    simp
  | succ t ih =>
    rintro ⟨v, k⟩
    rw [rotationPower_succ R t (v, k)]
    dsimp only
    rw [rotationPower_succ_snoc]
    simp only [Prod.mk.eta]
    rw [ih ((R (v, k 0)).1, Fin.tail k)]
    simp only [Prod.mk.eta]
    rw [hR (v, k 0)]
    simp only [Fin.cons_self_tail]

/-- The sum of an endpoint function over length-`t` walks is the `t`-fold iterate of summing
over one-step endpoints. -/
theorem sum_rotationPower_fst {A : Type*} [AddCommMonoid A] [Fintype P]
    (t : ℕ) (f : V → A) (v : V) :
    (∑ k : Fin t → P, f (rotationPower R t (v, k)).1) =
      ((fun (g : V → A) w ↦ ∑ i : P, g (R (w, i)).1)^[t] f) v := by
  induction t generalizing v with
  | zero => simp
  | succ t ih =>
    rw [← (Fin.consEquiv fun _ ↦ P).sum_comp, Fintype.sum_prod_type,
      Function.iterate_succ_apply']
    simp only [Fin.consEquiv_apply, rotationPower_succ, Fin.cons_zero, Fin.tail_cons, ih]

/-- The uniform average of an endpoint function over length-`t` walks is the `t`-fold iterate
of averaging over one-step endpoints. -/
theorem expect_rotationPower_fst {A : Type*} [AddCommMonoid A] [Module ℚ≥0 A] [Fintype P]
    (t : ℕ) (f : V → A) (v : V) :
    (𝔼 k : Fin t → P, f (rotationPower R t (v, k)).1) =
      ((fun (g : V → A) w ↦ 𝔼 i : P, g (R (w, i)).1)^[t] f) v := by
  induction t generalizing v with
  | zero => simp
  | succ t ih =>
    rw [← Fintype.expect_equiv (Fin.consEquiv fun _ ↦ P) _ _ (fun _ ↦ rfl),
      ← Finset.univ_product_univ,
      Finset.expect_product, Function.iterate_succ_apply']
    simp only [Fin.consEquiv_apply, rotationPower_succ, Fin.cons_zero, Fin.tail_cons, ih]

/-- Counting walks of length `t` gives the `t`-th power of the adjacency-count matrix,
including the identity at `t = 0` (Reingold–Vadhan–Wigderson, §2.3). -/
theorem adjCount_rotationPower [DecidableEq V] [Fintype V] [Fintype P] (t : ℕ) :
    adjCount (rotationPower R t) = adjCount R ^ t := by
  have hstep (g : V → ℕ) : (fun v ↦ ∑ i : P, g (R (v, i)).1) = adjCount R *ᵥ g := by
    funext v
    rw [← Finset.sum_fiberwise' Finset.univ (fun i : P ↦ (R (v, i)).1) g]
    simp only [Matrix.mulVec, dotProduct, adjCount_apply, Finset.sum_const, nsmul_eq_mul,
      Nat.cast_id]
  have hwalk (n : ℕ) (g : V → ℕ) :
      ((fun (f : V → ℕ) v ↦ ∑ i : P, f (R (v, i)).1)^[n] g) = adjCount R ^ n *ᵥ g := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', hstep, ih, Matrix.mulVec_mulVec, pow_succ']
  ext v w
  have h := sum_rotationPower_fst R t (Pi.single w (1 : ℕ)) v
  rw [hwalk, Matrix.mulVec_single_one, Matrix.col_apply] at h
  simpa only [Pi.single_apply, Finset.sum_boole, Nat.cast_id, adjCount_apply] using h

/-- The normalized adjacency matrix of `rotationPower R t` is the `t`-th power of
`normAdj R`, even when the port type is empty. -/
theorem normAdj_rotationPower [DecidableEq V] [Fintype V] [Fintype P] (t : ℕ) :
    normAdj (rotationPower R t) = normAdj R ^ t := by
  have hnorm {Q : Type _} [Fintype Q] (S : V × Q → V × Q) :
      normAdj S = (Fintype.card Q : ℝ)⁻¹ • (Nat.castRingHom ℝ).mapMatrix (adjCount S) := by
    ext v w
    simp only [normAdj_apply, Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Nat.coe_castRingHom, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hcard : (Fintype.card (Fin t → P) : ℝ)⁻¹ = ((Fintype.card P : ℝ)⁻¹) ^ t := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, inv_pow]
  rw [hnorm (rotationPower R t), hnorm R]
  rw [adjCount_rotationPower, map_pow, smul_pow, hcard]

end TauCeti
