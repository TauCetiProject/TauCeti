/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import TauCeti.AlgebraicGeometry.CyclicCover.CoordinateRing
import TauCeti.RingTheory.RamificationInertia.Bijective

/-!
# Rational points of an affine cyclic cover

For a point `(a, b)` on `y ^ n = f(x)` over a field `K`, `pointIdeal` is the kernel of
Mathlib's `AdjoinRoot.evalEval`. The criterion `mem_pointIdeal_iff` tests vanishing at
`(a, b)` without choosing a polynomial representative. This nonzero maximal ideal lies
over `(X - a)` with residue degree one and is coprime to `(y)` exactly when `b ≠ 0`.

`TauCeti.AlgebraicGeometry.CyclicCover.XSubT` uses these facts to evaluate the x − T
map on divisors supported on affine `K`-rational points away from `y = 0`. For the map see
E. F. Schaefer, *Computing a Selmer group of a Jacobian using functions on the curve*,
Math. Ann. 310 (1998), 447–471, Lemma 2.1 and Proposition 3.3.
-/

public section

open Polynomial AdjoinRoot

namespace TauCeti.CyclicCover

/-- The polynomial `y ^ n - f(x)` vanishes at `(a, b)` if `b ^ n = f(a)`. -/
theorem evalEval_X_pow_sub_C_eq_zero {R : Type*} [Ring R] {n : ℕ} {f : R[X]} {a b : R}
    (h : b ^ n = f.eval a) : (X ^ n - C f).evalEval a b = 0 := by
  simp only [Polynomial.evalEval, eval_sub, eval_X_pow, ← map_pow, eval_C, h, sub_self]

variable {K : Type*} [Field K] {n : ℕ} {f : K[X]} {a b : K} (h : b ^ n = f.eval a)

/-- The ideal of functions on `y ^ n = f(x)` vanishing at the rational point `(a, b)`. -/
noncomputable def pointIdeal : Ideal (CoordinateRing K n f) :=
  RingHom.ker (AdjoinRoot.evalEval (evalEval_X_pow_sub_C_eq_zero h))

/-- The point ideal is the kernel of evaluation at `(a, b)`. -/
theorem pointIdeal_def :
    pointIdeal h = RingHom.ker (AdjoinRoot.evalEval (evalEval_X_pow_sub_C_eq_zero h)) := (rfl)

/-- A function belongs to the point ideal exactly when it vanishes at the point. -/
theorem mem_pointIdeal_iff {z : CoordinateRing K n f} :
    z ∈ pointIdeal h ↔ AdjoinRoot.evalEval (evalEval_X_pow_sub_C_eq_zero h) z = 0 := by
  rw [pointIdeal_def, RingHom.mem_ker]

/-- A polynomial represents a member of the point ideal exactly when it vanishes there. -/
@[simp↓]
theorem mk_mem_pointIdeal_iff (g : K[X][X]) :
    mk _ g ∈ pointIdeal h ↔ g.evalEval a b = 0 := by
  rw [mem_pointIdeal_iff, AdjoinRoot.evalEval_mk]

-- Give these cases priority because the general rule runs before mk_C and mk_self.
/-- A coefficient represents an element of the point ideal iff it vanishes at `a`. -/
@[simp↓ high]
theorem mk_C_mem_pointIdeal_iff (g : K[X]) :
    mk _ (C g) ∈ pointIdeal h ↔ g.eval a = 0 := by
  rw [mk_mem_pointIdeal_iff, evalEval_C]

/-- The defining polynomial represents zero at every point of the cover. -/
@[simp↓ high]
theorem mk_self_mem_pointIdeal : mk _ (X ^ n - C f) ∈ pointIdeal h := by
  rw [mk_self]
  exact Ideal.zero_mem _

/-- A polynomial in the first coordinate belongs to the point ideal iff it vanishes at `a`. -/
@[simp↓]
theorem of_mem_pointIdeal_iff (g : K[X]) :
    of _ g ∈ pointIdeal h ↔ g.eval a = 0 := by
  rw [← mk_C, mk_C_mem_pointIdeal_iff]

/-- The coordinate `y` belongs to the point ideal exactly when `b = 0`. -/
@[simp]
theorem root_mem_pointIdeal_iff : root _ ∈ pointIdeal h ↔ b = 0 := by
  rw [← mk_X, mk_mem_pointIdeal_iff, evalEval_X]

/-- The ideal of a rational point is maximal. -/
instance isMaximal_pointIdeal : (pointIdeal h).IsMaximal := by
  rw [pointIdeal_def]
  apply RingHom.ker_isMaximal_of_surjective
  apply Function.Surjective.of_comp (g := mk (X ^ n - C f))
  simpa only [Function.comp_def, AdjoinRoot.evalEval_mk] using evalEval_surjective a b

/-- The point ideal is coprime to `(y)` exactly when the second coordinate is nonzero. -/
@[simp]
theorem isCoprime_pointIdeal_span_root_iff :
    IsCoprime (pointIdeal h) (Ideal.span {root _}) ↔ b ≠ 0 := by
  rw [Ideal.isCoprime_iff_codisjoint, ← (isMaximal_pointIdeal h).out.not_le_iff_codisjoint,
    Ideal.span_singleton_le_iff_mem, root_mem_pointIdeal_iff]

/-- The point `(a, b)` lies over the point `a` of the affine line. -/
@[simp]
theorem under_pointIdeal :
    (pointIdeal h).under K[X] = Ideal.span {X - C a} := by
  ext g
  simp [← ker_evalRingHom, RingHom.mem_ker]

/-- The ideal of a rational point is nonzero. -/
@[simp]
theorem pointIdeal_ne_bot : pointIdeal h ≠ ⊥ := by
  by_cases hn : n = 0
  · -- When the equation is independent of y, the function y − b still separates points.
    subst n
    have h' : (b + 1) ^ 0 = f.eval a := by simpa using h
    intro he
    have hle : pointIdeal h ≤ pointIdeal h' := he.le.trans bot_le
    have hm : mk _ (X - CC b) ∈ pointIdeal h := by simp
    simpa using hle hm
  have : NeZero n := ⟨hn⟩
  apply Ideal.ne_bot_of_liesOver_of_ne_bot (p := (pointIdeal h).under K[X])
  rw [under_pointIdeal, ne_eq, Ideal.span_singleton_eq_bot]
  exact X_sub_C_ne_zero _

/-- The residue degree of a rational point over its x-coordinate is one. -/
@[simp]
theorem inertiaDeg_pointIdeal :
    (pointIdeal h).inertiaDeg K[X] = 1 := by
  -- The composite K[X] → R → K is evaluation at a, hence has residue degree one.
  rw [pointIdeal_def]
  generalize_proofs hp
  let : Algebra K[X] K := (evalRingHom a).toAlgebra
  let : Algebra (CoordinateRing K n f) K := (AdjoinRoot.evalEval hp).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := K[X]) (S := CoordinateRing K n f) (A := K)
    fun g ↦ by
      simp [RingHom.algebraMap_toAlgebra, ← mk_C, AdjoinRoot.evalEval_mk, evalEval_C]
  rw [RingHom.ker_eq_comap_bot, ← RingHom.algebraMap_toAlgebra (AdjoinRoot.evalEval hp),
    ← Ideal.under_def]
  apply Nat.eq_one_of_dvd_one
  calc
    _ ∣ (⊥ : Ideal K).inertiaDeg K[X] := Ideal.inertiaDeg_below_dvd _ _
    _ = 1 := by
      apply Ideal.inertiaDeg_eq_one_of_surjective
      rw [RingHom.algebraMap_toAlgebra, coe_evalRingHom]
      exact eval_surjective a

end TauCeti.CyclicCover
