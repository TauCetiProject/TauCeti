/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Derivation.Gauge.Basic
import Mathlib.Algebra.Lie.SemiDirect

/-!
# The curvature of a pair of connections under gauge transformations

Let `D` and `D'` be derivations of a Lie algebra `L` over a commutative `ℚ`-algebra. The bracket of
two connections `D + A` and `D' + A'`, computed in the semidirect sum of `L` and its derivations, is
`⁅D, D'⁆ + C` with the **curvature** `C = D A' - D' A + ⁅A, A'⁆`. The gauge transformation by an
`ad`-nilpotent `x ∈ L` is the restriction of the automorphism `exp (ad x)` of the semidirect sum, so
it carries `⁅D, D'⁆ + C` to the bracket of the two transformed connections
(`LieDerivation.apply_expGauge_sub_apply_expGauge_add_lie`).

If `D` and `D'` commute and `C = 0`, then the transformed pair is flat too. This is used in the
following form: if `D' A = 0`, then the derivative along `D'` of the family `D.expGauge x A` is an
infinitesimal gauge transformation, with the parameter `D'.expGauge x 0`
(`LieDerivation.apply_expGauge_of_apply_eq_zero`).

The infinitesimal version of the covariance is that the derivations which commute with `D` and
change `D + A` by an infinitesimal gauge transformation are closed under the bracket
(`LieDerivation.lie_apply_eq_apply_add_lie`).

## Main results

* `LieDerivation.apply_expGauge_sub_apply_expGauge_add_lie`: the curvature of the transformed pair.
* `LieDerivation.apply_expGauge_of_apply_eq_zero`: the derivative of a gauge transform of a constant
  connection.
* `LieDerivation.lie_apply_eq_apply_add_lie`: the bracket of two infinitesimal gauge
  transformations.
-/

public section

open TauCeti

namespace LieDerivation

variable {K L : Type*} [CommRing K] [Algebra ℚ K] [LieRing L] [LieAlgebra K L]
  (D D' : LieDerivation K L L) {x : L}

open LieAlgebra.SemiDirectSum in
/-- The gauge transformation by `exp x` of the connection `D + A` is the action of `exp (ad x)` on
the element `D + A` of the semidirect sum of `L` and its derivations. -/
private theorem zero_expGauge_inl (hx : IsNilpotent (LieAlgebra.ad K L x))
    (hx' : IsNilpotent (LieAlgebra.ad K (L ⋊⁅(LieHom.id : LieDerivation K L L →ₗ⁅K⁆ _)⁆ _)
      (inl LieHom.id x))) (A : L) :
    (0 : LieDerivation K _ _).expGauge (inl LieHom.id x) ⟨A, D⟩ =
      (⟨D.expGauge x A, D⟩ : L ⋊⁅(LieHom.id : LieDerivation K L L →ₗ⁅K⁆ _)⁆ _) := by
  have h := (inl (LieHom.id : LieDerivation K L L →ₗ⁅K⁆ _) : L →ₗ[K] _).map_expGauge_add (D := D)
    (D' := 0) (x' := inl LieHom.id x) (z := inr LieHom.id D) (by simp) (by simp) hx hx' A
  simpa using h.symm

open LieAlgebra.SemiDirectSum in
/-- **The curvature of a pair of connections is covariant.** The bracket of the gauge transforms of
`D + A` and `D' + A'` by `exp x` is the gauge transform of the bracket
`⁅D, D'⁆ + (D A' - D' A + ⁅A, A'⁆)` of the two connections. The content is the case of an
`ad`-nilpotent `x`, since otherwise `LieDerivation.expGauge` is the identity by convention. -/
theorem apply_expGauge_sub_apply_expGauge_add_lie (x A A' : L) :
    D (D'.expGauge x A') - D' (D.expGauge x A) + ⁅D.expGauge x A, D'.expGauge x A'⁆ =
      ⁅D, D'⁆.expGauge x (D A' - D' A + ⁅A, A'⁆) := by
  by_cases hx : IsNilpotent (LieAlgebra.ad K L x)
  swap
  · simp only [expGauge_of_not_isNilpotent _ hx]
  let ψ : LieDerivation K L L →ₗ⁅K⁆ LieDerivation K L L := LieHom.id
  let := ratLieAlgebra K (L ⋊⁅ψ⁆ LieDerivation K L L)
  have hx' : IsNilpotent (LieAlgebra.ad K (L ⋊⁅ψ⁆ LieDerivation K L L) (inl ψ x)) := by
    obtain ⟨N, hN⟩ := hx
    refine ⟨N + 1, LinearMap.ext fun ⟨y, E⟩ ↦ ?_⟩
    have h (n : ℕ) (y : L) : (LieAlgebra.ad K (L ⋊⁅ψ⁆ LieDerivation K L L) (inl ψ x) ^ n)
        (inl ψ y) = inl ψ ((LieAlgebra.ad K L x ^ n) y) := by
      induction n generalizing y with
      | zero => simp
      | succ n ih => rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ← ih]; simp
    have h1 : LieAlgebra.ad K (L ⋊⁅ψ⁆ LieDerivation K L L) (inl ψ x) ⟨y, E⟩ =
        inl ψ (⁅x, y⁆ - E x) := by
      simp [ψ]
    rw [pow_succ, mul_apply_eq_comp, h1, h, hN]
    simp
  have key (z w : L ⋊⁅ψ⁆ LieDerivation K L L) :
      (0 : LieDerivation K _ _).expGauge (inl ψ x) ⁅z, w⁆ =
      ⁅(0 : LieDerivation K _ _).expGauge (inl ψ x) z,
        (0 : LieDerivation K _ _).expGauge (inl ψ x) w⁆ := by
    simp only [zero_expGauge hx', LieEquiv.map_lie]
  have h := key ⟨A, D⟩ ⟨A', D'⟩
  rw [zero_expGauge_inl D hx hx', zero_expGauge_inl D' hx hx', lie_eq_mk, lie_eq_mk,
    zero_expGauge_inl _ hx hx'] at h
  have h' := congrArg LieAlgebra.SemiDirectSum.left h
  simp only [ψ, LieHom.id_apply] at h'
  rw [sub_add_eq_add_sub, add_comm (D _), ← h']
  congr 1
  abel

/-- **The derivative of a gauge transform of a constant connection.** Let `D'` commute with `D` and
let `D' A = 0`. Then the derivative along `D'` of the gauge transform `a` of `A` by `exp x` is the
infinitesimal gauge transformation `D ξ + ⁅a, ξ⁆`, where `ξ = D'.expGauge x 0` is minus the right
logarithmic derivative of `exp x` along `D'`. -/
theorem apply_expGauge_of_apply_eq_zero (hD : ⁅D, D'⁆ = 0) {A : L} (x : L) (hA : D' A = 0) :
    D' (D.expGauge x A) = D (D'.expGauge x 0) + ⁅D.expGauge x A, D'.expGauge x 0⁆ := by
  have h := D.apply_expGauge_sub_apply_expGauge_add_lie D' x A 0
  rw [hD, map_zero, hA, lie_zero, sub_zero, add_zero,
    LieDerivation.expGauge_of_apply_eq_lie (A := 0) 0 (by simp)] at h
  rw [sub_add_eq_add_sub, sub_eq_zero] at h
  exact h.symm

omit [Algebra ℚ K] in
/-- **Infinitesimal gauge transformations are closed under the bracket.** Let `E` and `E'` commute
with `D` and change the connection `D + A` by the infinitesimal gauge transformations along `x` and
`y`. Then `⁅E, E'⁆` changes it by the one along `E y - E' x + ⁅x, y⁆`. -/
theorem lie_apply_eq_apply_add_lie {D E E' : LieDerivation K L L} (hE : ⁅D, E⁆ = 0)
    (hE' : ⁅D, E'⁆ = 0) {A x y : L} (hx : E A = D x + ⁅A, x⁆) (hy : E' A = D y + ⁅A, y⁆) :
    ⁅E, E'⁆ A = D (E y - E' x + ⁅x, y⁆) + ⁅A, E y - E' x + ⁅x, y⁆⁆ := by
  have hcomm {F : LieDerivation K L L} (hF : ⁅D, F⁆ = 0) (v : L) : F (D v) = D (F v) := by
    rw [← sub_eq_zero, ← neg_eq_zero, neg_sub, ← LieDerivation.commutator_apply, hF,
      LieDerivation.zero_apply]
  simp only [LieDerivation.commutator_apply, hx, hy, map_add, map_sub, hcomm hE, hcomm hE',
    LieDerivation.apply_lie_eq_add, lie_add, lie_sub, add_lie, leibniz_lie A x y]
  rw [← lie_skew x (D y), ← lie_skew x ⁅A, y⁆]
  abel

end LieDerivation
