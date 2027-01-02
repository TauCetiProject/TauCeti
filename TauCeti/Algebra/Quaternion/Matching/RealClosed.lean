/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.Matching.Basic
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Discriminant
import TauCeti.Algebra.Quaternion.CentralSimple

/-!
# Matching conjugacy classes over a real closed field

Let `R` be a real closed field, for instance `ℝ`, and let `D = ℍ[R,a,b]` with `a, b < 0`, for
instance the Hamilton quaternions. Every elliptic element of `GL₂(R)`, one with negative
discriminant, matches an element of `Dˣ`, so matching is a bijection from the noncentral conjugacy
classes of `Dˣ` to the elliptic conjugacy classes of `GL₂(R)`. This is the archimedean counterpart
of `TauCeti/NumberTheory/LocalField/Quaternion/Matching.lean`.

## Main results

* `TauCeti.QuaternionAlgebra.exists_isMatching_of_isRealClosed`: every elliptic matrix is matched by
  a quaternion.
* `TauCeti.QuaternionAlgebra.bijOn_matchingClass_of_isRealClosed`: the bijection between conjugacy
  classes.
-/

public section

open scoped _root_.Quaternion

namespace TauCeti.QuaternionAlgebra

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] {a b : R}

/-- Over a real closed field, every elliptic `2 × 2` matrix is matched by an element of `ℍ[R,a,b]`
as soon as the pure norm form `⟨-a, -b, ab⟩` has a positive coefficient. This is so whenever `a` and
`b` are nonzero, whether the algebra is split or not. -/
theorem exists_isMatching_of_isRealClosed (h : a < 0 ∨ b < 0 ∨ 0 < a * b)
    {M : Matrix (Fin 2) (Fin 2) R}
    (hM : M.IsElliptic) : ∃ x : ℍ[R,a,b], _root_.QuaternionAlgebra.IsMatching x M := by
  rw [Matrix.IsElliptic, Matrix.discr_fin_two] at hM
  have key {c : R} (hc : 0 < c) : ∃ y, M.det - M.trace ^ 2 / 4 = c * y ^ 2 := by
    obtain ⟨y, hy⟩ := IsRealClosed.nonneg_iff_isSquare.1 <|
      show 0 ≤ (M.det - M.trace ^ 2 / 4) / c from div_nonneg (by linarith) hc.le
    exact ⟨y, by rw [div_eq_iff hc.ne'] at hy; rw [hy]; ring⟩
  rw [_root_.QuaternionAlgebra.exists_isMatching_iff_represents, QuadraticMap.represents_iff]
  rcases h with ha | hb | hab
  · obtain ⟨y, hy⟩ := key (neg_pos.2 ha)
    exact ⟨⟨⟨0, y, 0, 0⟩, by simp⟩,
      by rw [_root_.QuaternionAlgebra.pureNormForm_apply_coordinates, hy]; ring⟩
  · obtain ⟨y, hy⟩ := key (neg_pos.2 hb)
    exact ⟨⟨⟨0, 0, y, 0⟩, by simp⟩,
      by rw [_root_.QuaternionAlgebra.pureNormForm_apply_coordinates, hy]; ring⟩
  · obtain ⟨y, hy⟩ := key hab
    exact ⟨⟨⟨0, 0, 0, y⟩, by simp⟩,
      by rw [_root_.QuaternionAlgebra.pureNormForm_apply_coordinates, hy]; ring⟩

/-- **The bijection between conjugacy classes over a real closed field.** For the quaternion
division algebra `D = ℍ[R,a,b]` with `a, b < 0`, matching is a bijection from the noncentral
conjugacy classes of `Dˣ` to the elliptic conjugacy classes of `GL₂(R)`. -/
theorem bijOn_matchingClass_of_isRealClosed (ha : a < 0) (hb : b < 0) :
    Set.BijOn (_root_.QuaternionAlgebra.matchingClass a 0 b) (ConjClasses.noncenter ℍ[R,a,b]ˣ)
      (ellipticConjClasses R) := by
  have : IsDomain ℍ[R,a,b] := (_root_.QuaternionAlgebra.isDomain_iff_anisotropic_normForm a 0 b).2
    (_root_.QuaternionAlgebra.posDef_normForm_of_neg ha hb).anisotropic
  have : Algebra.IsCentral R ℍ[R,a,b] := isCentral_of_j_sq_ne_zero_or_discr_ne_zero (.inl hb.ne)
  exact _root_.QuaternionAlgebra.bijOn_matchingClass fun _ hg ↦
    exists_isMatching_of_isRealClosed (.inl ha) (Matrix.isElliptic_iff_irreducible_charpoly.2 hg)

end TauCeti.QuaternionAlgebra
