/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.Algebra.Quaternion.Matching.Basic
import TauCeti.Algebra.Quaternion.CentralSimple
import TauCeti.LinearAlgebra.Matrix.Charpoly.Discriminant
import TauCeti.NumberTheory.LocalField.QuadraticForm.Isotropy

/-!
# Matching conjugacy classes over a nonarchimedean local field

Let `K` be a nonarchimedean local field in which `2` is invertible, and let `D = ℍ[K,a,b]` with
`a, b ∈ Kˣ`. Every quadratic extension of `K` embeds in `D`, so every elliptic element of `GL₂(K)`
matches an element of `Dˣ`. When `D` is a division algebra, matching is therefore a bijection from
the noncentral conjugacy classes of `Dˣ` to the elliptic conjugacy classes of `GL₂(K)`. It is along
this bijection that the local Jacquet–Langlands correspondence compares characters.

The existence statement comes from quadratic forms. An element of `GL₂(K)` of discriminant `δ` is
matched when the pure norm form `⟨-a, -b, ab⟩` represents `-δ/4`. The determinant of that form is a
square, and a ternary form of square determinant represents `-x` for every nonsquare `x`.

## Main results

* `TauCeti.QuaternionAlgebra.exists_isMatching_of_isNonarchimedeanLocalField`: every elliptic matrix
  is matched by a quaternion.
* `TauCeti.QuaternionAlgebra.bijOn_matchingClass_of_isNonarchimedeanLocalField`: the bijection
  between conjugacy classes, for a division algebra.

## References

* H. Jacquet, R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer (1970), §15.
* J.-P. Serre, *A Course in Arithmetic*, Chapter IV, §2.2.
-/

public section

open scoped _root_.Quaternion

namespace TauCeti.QuaternionAlgebra

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Invertible (2 : K)] (a b : Kˣ)

/-- Over a nonarchimedean local field in which `2` is invertible, every elliptic `2 × 2` matrix is
matched by an element of `ℍ[K,a,b]`, whether the algebra is split or not. -/
theorem exists_isMatching_of_isNonarchimedeanLocalField {M : Matrix (Fin 2) (Fin 2) K}
    (hM : Irreducible M.charpoly) :
    ∃ x : ℍ[K,(a : K),(b : K)], _root_.QuaternionAlgebra.IsMatching x M := by
  have h2 : (2 : K) ≠ 0 := Invertible.ne_zero 2
  have : NeZero (2 : K) := ⟨h2⟩
  rw [Matrix.irreducible_charpoly_fin_two_iff, Matrix.discr_fin_two] at hM
  have h4 : (4 : K) ≠ 0 := by simpa [show (4 : K) = 2 * 2 by norm_num] using h2
  -- `x` is a quarter of the discriminant
  have hx : M.trace ^ 2 / 4 - M.det ≠ 0 := fun h ↦ hM ⟨0, by field_simp at h; linear_combination h⟩
  let x : Kˣ := Units.mk0 _ hx
  have hsq : ¬IsSquare (x * (![-a, -b, a * b] 0 * ![-a, -b, a * b] 1 * ![-a, -b, a * b] 2)) := by
    rintro ⟨s, hs⟩
    have hs' : (M.trace ^ 2 / 4 - M.det) * (a * b) ^ 2 = (s : K) ^ 2 := by
      have := congrArg Units.val hs
      simp only [Matrix.cons_val, Units.val_mul, Units.val_neg, x, Units.val_mk0] at this
      linear_combination this
    refine hM ⟨2 * s / (a * b), ?_⟩
    have ha := a.ne_zero
    have hb := b.ne_zero
    field_simp at hs' ⊢
    linear_combination hs'
  have h := neg_mem_unitValueSet_presentedForm_three_of_not_isSquare ![-a, -b, a * b] x hsq
  rw [_root_.QuaternionAlgebra.exists_isMatching_iff_represents,
    (_root_.QuaternionAlgebra.pureNormFormIsometryEquivWeightedSumSquares _ _).represents_iff]
  have hw : (fun i ↦ ((![-a, -b, a * b] i : Kˣ) : K)) = ![-(a : K), -b, a * b] :=
    funext fun i ↦ by fin_cases i <;> simp
  rw [QuadraticMap.mem_unitValueSet, presentedForm_eq_weightedSumSquares_coe] at h
  simpa [hw, x] using h

/-- **The bijection between conjugacy classes over a local field.** For a quaternion division
algebra `D` over a nonarchimedean local field `K` in which `2` is invertible, matching is a
bijection from the noncentral conjugacy classes of `Dˣ` to the elliptic conjugacy classes of
`GL₂(K)`. -/
theorem bijOn_matchingClass_of_isNonarchimedeanLocalField [IsDomain ℍ[K,(a : K),(b : K)]] :
    Set.BijOn (_root_.QuaternionAlgebra.matchingClass (a : K) 0 (b : K))
      (ConjClasses.noncenter ℍ[K,(a : K),(b : K)]ˣ) (ellipticConjClasses K) :=
  _root_.QuaternionAlgebra.bijOn_matchingClass fun _ hg ↦
    exists_isMatching_of_isNonarchimedeanLocalField a b hg

end TauCeti.QuaternionAlgebra
