/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import TauCeti.Analysis.Calculus.CoordinateDeriv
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
  `TauCeti.boxFace L S ε` cover `R` (`TauCeti.iUnion_boxFace`), and distinct faces are disjoint when
  every `Lᵢ` is nonzero (`TauCeti.disjoint_boxFace_of_free_ne`,
  `TauCeti.disjoint_boxFace_of_end_ne`).
* The partial derivatives are the coordinate derivatives
  `TauCeti.coordinateDeriv [i] g t = Dg(t) eᵢ` of `ℝⁿ = TauCeti.CoordinateSpace n`, and the second
  ones `TauCeti.coordinateDeriv [i, j] g t`; these are the roadmap's `coordDeriv i g t` and
  `coordDeriv i (coordDeriv j g) t`. As for `fderiv`, they vanish where `g` is not differentiable,
  and the first ones are the coordinates of the gradient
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
* `TauCeti.boxFace L S ε`: an open face of the box `∏ᵢ [0, Lᵢ]`.
* `TauCeti.boxCriticalCount g u L S ε k`: the number of critical points of index `k` of `g` on the
  face `(S, ε)`, above the level `u` and with positive outward normal derivatives; this is the
  roadmap's `criticalCount`.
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

variable {ι : Type*}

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

section BoxFace

variable {L : ι → ℝ} {S S' : Finset ι} {ε : {i // i ∉ S} → Bool} {t : EuclideanSpace ℝ ι}

/-- The open face of the box `∏ᵢ [0, Lᵢ]` with free coordinates `S`: the coordinates in `S` range
over the open intervals `(0, Lᵢ)`, and each other coordinate is fixed at `Lᵢ` if `ε i` holds and at
`0` otherwise. -/
def boxFace (L : ι → ℝ) (S : Finset ι) (ε : {i // i ∉ S} → Bool) : Set (EuclideanSpace ℝ ι) :=
  {t | (∀ i ∈ S, 0 < t i ∧ t i < L i) ∧ ∀ i : {i // i ∉ S}, t i = if ε i then L i else 0}

@[simp]
theorem mem_boxFace_iff :
    t ∈ boxFace L S ε ↔
      (∀ i ∈ S, 0 < t i ∧ t i < L i) ∧ ∀ i : {i // i ∉ S}, t i = if ε i then L i else 0 :=
  Iff.rfl

/-- A point of a face has its free coordinates exactly at the coordinates where it lies strictly
between `0` and `Lᵢ`. -/
theorem mem_iff_of_mem_boxFace (ht : t ∈ boxFace L S ε) (i : ι) :
    i ∈ S ↔ 0 < t i ∧ t i < L i := by
  refine ⟨fun hi ↦ ht.1 i hi, fun h ↦ by_contra fun hi ↦ ?_⟩
  have hti := ht.2 ⟨i, hi⟩
  split_ifs at hti <;> rw [hti] at h
  · exact lt_irrefl _ h.2
  · exact lt_irrefl _ h.1

/-- A point lies on at most one set of free coordinates. -/
theorem eq_of_mem_boxFace_of_mem_boxFace {ε' : {i // i ∉ S'} → Bool} (ht : t ∈ boxFace L S ε)
    (ht' : t ∈ boxFace L S' ε') : S = S' := by
  ext i
  rw [mem_iff_of_mem_boxFace ht, mem_iff_of_mem_boxFace ht']

/-- Faces with different free coordinates are disjoint. -/
theorem disjoint_boxFace_of_free_ne {ε' : {i // i ∉ S'} → Bool} (h : S ≠ S') :
    Disjoint (boxFace L S ε) (boxFace L S' ε') :=
  Set.disjoint_left.mpr fun _ ht ht' ↦ h (eq_of_mem_boxFace_of_mem_boxFace ht ht')

/-- Faces with the same free coordinates and different ends are disjoint, provided the fixed
coordinates have two distinct ends `0 ≠ Lᵢ`. -/
theorem disjoint_boxFace_of_end_ne {ε' : {i // i ∉ S} → Bool} (hL : ∀ i ∉ S, L i ≠ 0)
    (h : ε ≠ ε') :
    Disjoint (boxFace L S ε) (boxFace L S ε') := by
  refine Set.disjoint_left.mpr fun t ht ht' ↦ h (funext fun i ↦ ?_)
  have h₁ := ht.2 i
  have h₂ := ht'.2 i
  have hLi := hL i i.property
  cases hε : ε i <;> cases hε' : ε' i <;> simp_all

/-- A face lies in the box when its fixed coordinates have nonnegative sides. -/
theorem boxFace_subset (hL : ∀ i ∉ S, 0 ≤ L i) :
    boxFace L S ε ⊆ {t : EuclideanSpace ℝ ι | ∀ i, t i ∈ Icc 0 (L i)} := by
  intro t ht i
  by_cases hi : i ∈ S
  · exact ⟨(ht.1 i hi).1.le, (ht.1 i hi).2.le⟩
  · rw [ht.2 ⟨i, hi⟩]
    split_ifs
    · exact ⟨hL i hi, le_rfl⟩
    · exact ⟨le_rfl, hL i hi⟩

/-- **The faces cover the box.** The box `∏ᵢ [0, Lᵢ]` with nonnegative sides is the union of its
open faces. -/
theorem iUnion_boxFace [Finite ι] (hL : ∀ i, 0 ≤ L i) :
    ⋃ (S : Finset ι) (ε : {i // i ∉ S} → Bool), boxFace L S ε =
      {t : EuclideanSpace ℝ ι | ∀ i, t i ∈ Icc 0 (L i)} := by
  refine Subset.antisymm (iUnion₂_subset fun S ε ↦ boxFace_subset fun i _ ↦ hL i) fun t ht ↦ ?_
  classical
  have := Fintype.ofFinite ι
  let S : Finset ι := {i | 0 < t i ∧ t i < L i}
  refine mem_iUnion₂.mpr ⟨S, fun i ↦ decide (t i = L i), ?_, fun i ↦ ?_⟩
  · exact fun i hi ↦ (Finset.mem_filter.mp hi).2
  · have hi : ¬(0 < t i ∧ t i < L i) := by simpa [S] using i.property
    obtain ⟨h₀, h₁⟩ := ht i
    by_cases hL' : t i = L i
    · simp [hL']
    · simp only [hL', decide_false, Bool.false_eq_true, ↓reduceIte]
      exact (h₀.eq_or_lt.resolve_right fun h ↦ hi ⟨h, h₁.lt_of_ne hL'⟩).symm

/-- The face with every coordinate free is the interior of the box. -/
theorem boxFace_univ [Fintype ι] (ε : {i // i ∉ (Finset.univ : Finset ι)} → Bool) :
    boxFace L Finset.univ ε = {t : EuclideanSpace ℝ ι | ∀ i, 0 < t i ∧ t i < L i} := by
  ext t
  simp [mem_boxFace_iff]

end BoxFace

section MorseCount

variable {n : ℕ}

/-- The number of points `t` of the face `(S, ε)` of the box `∏ᵢ [0, Lᵢ]` at which `u ≤ g t`, the
derivatives of `g` along the face vanish, the outward normal derivatives are positive (`∂ᵢ g(t) > 0`
at the coordinates fixed at `Lᵢ`, `∂ᵢ g(t) < 0` at those fixed at `0`), and the Hessian of `g` along
the face has index `k`. This is the count `criticalCount` of the roadmap; the name
`TauCeti.criticalCount` is taken by the count of critical points of a function on a manifold. -/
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
      {t : CoordinateSpace 0 | t ∈ boxFace L ∅ ε ∧ u ≤ g t ∧
        (∀ i ∈ (∅ : Finset (Fin 0)), coordinateDeriv [i] g t = 0) ∧
        (∀ i : {i // i ∉ (∅ : Finset (Fin 0))}, if ε i then 0 < coordinateDeriv [(i : Fin 0)] g t
          else coordinateDeriv [(i : Fin 0)] g t < 0) ∧
        (Matrix.of fun i j : (∅ : Finset (Fin 0)) ↦
          coordinateDeriv [(i : Fin 0), (j : Fin 0)] g t).negIndex = 0} =
        {t | u ≤ g t} := by
    ext t
    simp [mem_boxFace_iff, IsEmpty.forall_iff]
  have hpt : {t : CoordinateSpace 0 | u ≤ g t} = if u ≤ g 0 then {0} else ∅ := by
    ext t
    rw [Subsingleton.elim t 0]
    split_ifs with h <;> simp [h]
  rw [morseEulerCount_def, hS, Finset.sum_singleton, Fintype.sum_unique]
  simp only [Finset.card_empty, zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
    pow_zero, one_mul, boxCriticalCount_def, hface, hpt]
  split_ifs <;> simp

end MorseCount

end TauCeti
