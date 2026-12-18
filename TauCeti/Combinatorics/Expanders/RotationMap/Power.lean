/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.Fin.Tuple.Basic
public import TauCeti.Combinatorics.Expanders.RotationMap.Spectral

import Mathlib.LinearAlgebra.Eigenspace.Basic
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

For an involution, the spectral parameter of the power is the power of the spectral parameter,
`λ(Rᵗ) = λ(R)ᵗ` for `t ≠ 0` (`TauCeti.secondEigenvalue_rotationPower`). The upper bound
`TauCeti.secondEigenvalue_rotationPower_le` holds for every `t`: on vectors of coordinate sum
zero, `Mᵗ` has operator norm at most `λ(R)ᵗ`, where `M` is the normalized adjacency matrix. The
lower bound applies `Mᵗ` to an eigenvector of coordinate sum zero whose eigenvalue has absolute
value `λ(R)` (`TauCeti.isGreatest_secondEigenvalue`). The upper bound fails without
involutivity: for the directed triangle `(v, 0) ↦ (v + 1, 0)`, `λ(R) = λ(R²) = 1/2`, so
`λ(R²) > λ(R)²`.

## References

* O. Reingold, S. Vadhan and A. Wigderson, *Entropy waves, the zig-zag graph product, and new
  constant-degree expanders*, Annals of Mathematics 155 (2002), §2.3 and Proposition 2.3.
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
  have hwalk (n : ℕ) (g : V → ℕ) :
      ((fun (f : V → ℕ) v ↦ ∑ i : P, f (R (v, i)).1)^[n] g) = adjCount R ^ n *ᵥ g := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hcast : (Nat.cast : ℕ → ℕ) = id := funext Nat.cast_id
      rw [Function.iterate_succ_apply', ← adjCount_mulVec R, hcast, Matrix.map_id]
      rw [ih, Matrix.mulVec_mulVec, pow_succ']
  ext v w
  have h := sum_rotationPower_fst R t (Pi.single w (1 : ℕ)) v
  rw [hwalk, Matrix.mulVec_single_one, Matrix.col_apply] at h
  simpa only [Pi.single_apply, Finset.sum_boole, Nat.cast_id, adjCount_apply] using h

/-- The normalized adjacency matrix of `rotationPower R t` is the `t`-th power of
`normAdj R`, even when the port type is empty. -/
theorem normAdj_rotationPower [DecidableEq V] [Fintype V] [Fintype P] (t : ℕ) :
    normAdj (rotationPower R t) = normAdj R ^ t := by
  have hcard : (Fintype.card (Fin t → P) : ℝ)⁻¹ = ((Fintype.card P : ℝ)⁻¹) ^ t := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, inv_pow]
  rw [normAdj_eq_inv_card_smul_map_adjCount, normAdj_eq_inv_card_smul_map_adjCount R]
  rw [adjCount_rotationPower, hcard, smul_pow, ← Nat.coe_castRingHom, Matrix.map_pow]

variable [DecidableEq V] [Fintype V] [Fintype P] {R}

/-- On vectors of coordinate sum zero, the `t`-th power of the normalized adjacency matrix of an
involution keeps the coordinate sum zero and has Euclidean operator norm at most
`secondEigenvalue R ^ t`. -/
private theorem norm_toLp_normAdj_pow_mulVec_le (hR : Function.Involutive R) (t : ℕ)
    {x : V → ℝ} (hx : ∑ v, x v = 0) :
    ∑ v, (normAdj R ^ t *ᵥ x) v = 0 ∧
      ‖WithLp.toLp 2 (normAdj R ^ t *ᵥ x)‖ ≤ secondEigenvalue R ^ t * ‖WithLp.toLp 2 x‖ := by
  induction t with
  | zero => simp [hx]
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ', mul_assoc]
    exact ⟨sum_normAdj_mulVec_eq_zero hR ih.1, (norm_toLp_normAdj_mulVec_le hR ih.1).trans
      (mul_le_mul_of_nonneg_left ih.2 (secondEigenvalue_nonneg R))⟩

/-- The spectral parameter of the `t`-th power of an involution is at most the `t`-th power of
its spectral parameter. This holds for every `t`, including `t = 0`. -/
theorem secondEigenvalue_rotationPower_le (hR : Function.Involutive R) (t : ℕ) :
    secondEigenvalue (rotationPower R t) ≤ secondEigenvalue R ^ t := by
  rw [secondEigenvalue_le_iff, normAdj_rotationPower]
  intro x hx hx1
  have hsq : ‖WithLp.toLp 2 x‖ ^ 2 ≤ 1 := by rwa [EuclideanSpace.real_norm_sq_eq]
  have hpow : 0 ≤ secondEigenvalue R ^ t := pow_nonneg (secondEigenvalue_nonneg R) t
  calc |x ⬝ᵥ (normAdj R ^ t *ᵥ x)|
      = |inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 (normAdj R ^ t *ᵥ x))| := by
        rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
    _ ≤ ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 (normAdj R ^ t *ᵥ x)‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖WithLp.toLp 2 x‖ * (secondEigenvalue R ^ t * ‖WithLp.toLp 2 x‖) :=
        mul_le_mul_of_nonneg_left (norm_toLp_normAdj_pow_mulVec_le hR t hx).2 (norm_nonneg _)
    _ = secondEigenvalue R ^ t * ‖WithLp.toLp 2 x‖ ^ 2 := by ring
    _ ≤ secondEigenvalue R ^ t := mul_le_of_le_one_right hpow hsq

/-- The spectral parameter of the `t`-th power of an involution is the `t`-th power of its
spectral parameter, for `t ≠ 0` (Reingold–Vadhan–Wigderson, Proposition 2.3, stated there as an
upper bound). At `t = 0` the power is the identity, whose parameter is `0` on at most one vertex,
while `secondEigenvalue R ^ 0 = 1`. -/
theorem secondEigenvalue_rotationPower (hR : Function.Involutive R) {t : ℕ} (ht : t ≠ 0) :
    secondEigenvalue (rotationPower R t) = secondEigenvalue R ^ t := by
  refine le_antisymm (secondEigenvalue_rotationPower_le hR t) ?_
  cases subsingleton_or_nontrivial V
  · rw [secondEigenvalue_eq_zero_of_subsingleton, zero_pow ht]
    exact secondEigenvalue_nonneg _
  obtain ⟨⟨μ, x, hx0, hx, hμ, hμR⟩, -⟩ := isGreatest_secondEigenvalue hR
  have hv : Module.End.HasEigenvector (normAdj R).mulVecLin μ x :=
    Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 hμ, hx0⟩
  have hμt : normAdj R ^ t *ᵥ x = μ ^ t • x := by
    rw [← Matrix.mulVecLin_apply, Matrix.mulVecLin_pow, hv.pow_apply]
  rw [hμR, ← abs_pow]
  exact abs_le_secondEigenvalue_of_mulVec_eq_smul _ hx0 hx (by rw [normAdj_rotationPower, hμt])

end TauCeti
