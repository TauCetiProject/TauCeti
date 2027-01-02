/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Box
public import TauCeti.LinearAlgebra.Matrix.Charpoly.NegIndex

/-!
# The Morse count of an excursion set of a box

Let `g` be a function on `ℝⁿ` and `R = ∏ᵢ [0, Lᵢ]` a box. The Morse count of the excursion set
`{t ∈ R | u ≤ g t}` is an alternating count of the critical points of `g` on the faces of `R`:

`∑_{faces J} ∑_k (-1)^(dim J - k) #{t ∈ J critical for g on J, u ≤ g t, with outward normal
derivatives of g positive and index k}`.

Suppose that every `Lᵢ > 0`, that `g` is `C²`, and that at every critical point of the restriction
of `g` to a face the Hessian along the face is nonsingular, the normal derivatives are nonzero and
the value of `g` is not `u`. Then this count is the Euler characteristic of the excursion set
(Adler–Taylor, §9.4); that identity is not proved here. The mean of the count for a stationary
Gaussian field is computed by the Kac–Rice formula. This file sets up the vocabulary of that count.

* The faces of `R` are indexed by the set `S` of free coordinates and, for the fixed coordinates,
  a choice `ε` of the end `Lᵢ` (`ε i = true`) or `0` (`ε i = false`). The open faces
  `TauCeti.boxFace L S ε` of `TauCeti.Analysis.InnerProductSpace.Euclidean.Box` cover `R`
  (`TauCeti.iUnion_boxFace`), and distinct faces are disjoint when every `Lᵢ` is nonzero
  (`TauCeti.disjoint_boxFace_of_free_ne`, `TauCeti.disjoint_boxFace_of_end_ne`).
* The partial derivatives are the coordinate derivatives
  `TauCeti.coordinateDeriv [i] g t = Dg(t) eᵢ` of `ℝⁿ = TauCeti.CoordinateSpace n`, and the second
  ones `TauCeti.coordinateDeriv [i, j] g t = ∂ᵢ ∂ⱼ g(t)`. As for `fderiv`,
  `coordinateDeriv [i] g t` is `0` where `g` is not differentiable at `t`, and
  `coordinateDeriv [i, j] g t` is `0` where `coordinateDeriv [j] g` is not differentiable at `t`.
  The first ones are the coordinates of the gradient
  (`TauCeti.gradient_apply_eq_fderiv_apply_single`).
* The index of a critical point is `Matrix.negIndex` of the Hessian along the face, the number of
  its negative eigenvalues.

On a face with `|S|` free coordinates the index is at most `|S|`
(`TauCeti.boxCriticalCount_eq_zero_of_card_lt`), which is why the Morse count sums `k` over
`0, …, |S|` only. A box in `ℝ⁰` is a point, and its Morse count is `1` or `0` according as the
point lies in the excursion set or not (`TauCeti.morseEulerCount_fin_zero`).

## Main definitions

* `TauCeti.gradientHessian g t`: the gradient of `g` at `t` and the entries of its Hessian on and
  above the diagonal, each listed once.
* `TauCeti.boxCriticalCount g u L S ε k`: the number of critical points of index `k` of `g` on the
  face `(S, ε)`, above the level `u` and with positive outward normal derivatives.
* `TauCeti.morseEulerCount g u L`: the Morse count of the excursion set `{g ≥ u}` of the box.

## References

* R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer Monographs in Mathematics,
  Springer, 2007, (9.4.1)–(9.4.5), pp. 211–212. There the index is that of `-g` and the
  orientation of a fixed coordinate is `2 εᵢ - 1`.
* B. Braams, lean-MSSS, `MSSS/RandomFields/Excursion.lean`, gives an earlier definition of the
  coordinate derivatives, the gradient and the Hessian entries.
-/

public section

open Set

namespace TauCeti

section GradientHessian

variable {n : ℕ}

/-- The gradient of `g` at `t` together with the entries `∂ᵢ ∂ⱼ g(t)`, `i ≤ j`, of its Hessian on
and above the diagonal. For a `C²` function the Hessian is symmetric, so every entry is listed
exactly once; this is the vector whose joint law is assumed nondegenerate in the Kac–Rice formula
for critical points. -/
noncomputable def gradientHessian (g : CoordinateSpace n → ℝ) (t : CoordinateSpace n) :
    Fin n ⊕ {ij : Fin n × Fin n // ij.1 ≤ ij.2} → ℝ :=
  Sum.elim (fun i ↦ coordinateDeriv [i] g t) fun ij ↦ coordinateDeriv [ij.val.1, ij.val.2] g t

@[simp]
theorem gradientHessian_inl (g : CoordinateSpace n → ℝ) (t : CoordinateSpace n) (i : Fin n) :
    gradientHessian g t (.inl i) = coordinateDeriv [i] g t :=
  (rfl)

@[simp]
theorem gradientHessian_inr (g : CoordinateSpace n → ℝ) (t : CoordinateSpace n)
    (ij : {ij : Fin n × Fin n // ij.1 ≤ ij.2}) :
    gradientHessian g t (.inr ij) = coordinateDeriv [ij.val.1, ij.val.2] g t :=
  (rfl)

end GradientHessian

section MorseCount

variable {n : ℕ}

/-- The number of points `t` of the face `(S, ε)` of the box `∏ᵢ [0, Lᵢ]` at which `u ≤ g t`, the
derivatives of `g` along the face vanish, the outward normal derivatives are positive (`∂ᵢ g(t) > 0`
at the coordinates fixed at `Lᵢ`, `∂ᵢ g(t) < 0` at those fixed at `0`), and the Hessian of `g` along
the face has index `k`. -/
noncomputable def boxCriticalCount (g : CoordinateSpace n → ℝ) (u : ℝ) (L : Fin n → ℝ)
    (S : Finset (Fin n)) (ε : {i // i ∉ S} → Bool) (k : ℕ) : ℕ∞ :=
  {t | t ∈ boxFace L S ε ∧ u ≤ g t ∧ (∀ i ∈ S, coordinateDeriv [i] g t = 0) ∧
    (∀ i : {i // i ∉ S},
      if ε i then 0 < coordinateDeriv [(i : Fin n)] g t
      else coordinateDeriv [(i : Fin n)] g t < 0) ∧
    (Matrix.of fun i j : S ↦ coordinateDeriv [(i : Fin n), (j : Fin n)] g t).negIndex = k}.encard

theorem boxCriticalCount_def (g : CoordinateSpace n → ℝ) (u : ℝ) (L : Fin n → ℝ)
    (S : Finset (Fin n)) (ε : {i // i ∉ S} → Bool) (k : ℕ) :
    boxCriticalCount g u L S ε k =
      {t | t ∈ boxFace L S ε ∧ u ≤ g t ∧ (∀ i ∈ S, coordinateDeriv [i] g t = 0) ∧
        (∀ i : {i // i ∉ S}, if ε i then 0 < coordinateDeriv [(i : Fin n)] g t
          else coordinateDeriv [(i : Fin n)] g t < 0) ∧
        (Matrix.of fun i j : S ↦
          coordinateDeriv [(i : Fin n), (j : Fin n)] g t).negIndex = k}.encard :=
  (rfl)

/-- On a face with `|S|` free coordinates there are no critical points of index above `|S|`. -/
theorem boxCriticalCount_eq_zero_of_card_lt {g : CoordinateSpace n → ℝ} {u : ℝ} {L : Fin n → ℝ}
    {S : Finset (Fin n)} (ε : {i // i ∉ S} → Bool) {k : ℕ} (hk : S.card < k) :
    boxCriticalCount g u L S ε k = 0 := by
  rw [boxCriticalCount_def, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
  rintro t ⟨-, -, -, -, ht⟩
  have h := Matrix.negIndex_le_card
    (Matrix.of fun i j : S ↦ coordinateDeriv [(i : Fin n), (j : Fin n)] g t)
  rw [ht, Fintype.card_coe] at h
  exact absurd hk (not_lt.mpr h)

/-- The **Morse count** of the excursion set `{t | u ≤ g t}` of the box `∏ᵢ [0, Lᵢ]`: the sum over
the faces `(S, ε)` and the indices `k ≤ |S|` of `(-1)^(|S| - k)` times the number
`boxCriticalCount g u L S ε k` of critical points of `g` of index `k` on the face, above `u` and
with positive outward normal derivatives. An infinite count contributes `0`. -/
noncomputable def morseEulerCount (g : CoordinateSpace n → ℝ) (u : ℝ) (L : Fin n → ℝ) : ℤ :=
  ∑ S : Finset (Fin n), ∑ ε : {i // i ∉ S} → Bool, ∑ k ∈ Finset.range (S.card + 1),
    (-1) ^ (S.card - k) * ((boxCriticalCount g u L S ε k).toNat : ℤ)

theorem morseEulerCount_def (g : CoordinateSpace n → ℝ) (u : ℝ) (L : Fin n → ℝ) :
    morseEulerCount g u L = ∑ S : Finset (Fin n), ∑ ε : {i // i ∉ S} → Bool,
      ∑ k ∈ Finset.range (S.card + 1),
        (-1) ^ (S.card - k) * ((boxCriticalCount g u L S ε k).toNat : ℤ) :=
  (rfl)

/-- The Morse count of a box in `ℝ⁰`, which is a single point, is `1` if the point lies in the
excursion set and `0` otherwise. -/
theorem morseEulerCount_fin_zero (g : CoordinateSpace 0 → ℝ) (u : ℝ) (L : Fin 0 → ℝ) :
    morseEulerCount g u L = if u ≤ g 0 then 1 else 0 := by
  have hS : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := Finset.univ_unique
  have hface (ε : {i // i ∉ (∅ : Finset (Fin 0))} → Bool) :
      boxCriticalCount g u L ∅ ε 0 = {t | u ≤ g t}.encard := by
    simp [boxCriticalCount_def, mem_boxFace_iff, IsEmpty.forall_iff]
  have hpt : {t : CoordinateSpace 0 | u ≤ g t} = if u ≤ g 0 then {0} else ∅ := by
    ext t
    rw [Subsingleton.elim t 0]
    split_ifs with h <;> simp [h]
  rw [morseEulerCount_def, hS, Finset.sum_singleton, Fintype.sum_unique]
  simp only [Finset.card_empty, zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
    pow_zero, one_mul, hface, hpt]
  split_ifs <;> simp

end MorseCount

end TauCeti
