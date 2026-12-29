/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RamificationInertia.Inertia
public import TauCeti.Algebra.Polynomial.Bivariate.Basic
public import TauCeti.AlgebraicGeometry.CyclicCover.CoordinateRing
import TauCeti.RingTheory.RamificationInertia.Bijective
import TauCeti.RingTheory.Ideal.CodimensionOne

/-!
# Rational points of an affine cyclic cover

For a point `(a, b)` on `y ^ n = f(x)` over a field `K`, `pointIdeal` is the kernel of
Mathlib's `AdjoinRoot.evalEval`. The criterion `mem_pointIdeal_iff` tests vanishing at
`(a, b)` without choosing a polynomial representative. This nonzero maximal ideal lies
over `(X - a)` with residue degree one and is coprime to `(y)` exactly when `b ≠ 0`.
It is a non-zero-divisor in the semiring of ideals (`pointIdeal_mem_nonZeroDivisors`).

`TauCeti.AlgebraicGeometry.CyclicCover.XSubT` uses these facts to evaluate the x − T
map on divisors supported on affine `K`-rational points away from `y = 0`. For the map see
E. F. Schaefer, *Computing a Selmer group of a Jacobian using functions on the curve*,
Math. Ann. 310 (1998), 447–471, Lemma 2.1 and Proposition 3.3.
-/

public section

open Polynomial AdjoinRoot
open scoped nonZeroDivisors

namespace TauCeti.CyclicCover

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

/-- The point ideal determines both coordinates of the rational point. -/
@[simp]
theorem pointIdeal_inj {a' b' : K} (h' : b' ^ n = f.eval a') :
    pointIdeal h = pointIdeal h' ↔ a = a' ∧ b = b' := by
  constructor
  · intro he
    have hx : of _ (X - C a') ∈ pointIdeal h := by
      rw [he, of_mem_pointIdeal_iff, eval_sub, eval_X, eval_C, sub_self]
    have hy : mk _ (X - C (C b')) ∈ pointIdeal h := by
      rw [he, mk_mem_pointIdeal_iff, evalEval_sub, evalEval_X, evalEval_C, eval_C, sub_self]
    rw [mk_mem_pointIdeal_iff, evalEval_sub, evalEval_X, evalEval_C, eval_C, sub_eq_zero] at hy
    exact ⟨by simpa [sub_eq_zero] using hx, hy⟩
  · rintro ⟨rfl, rfl⟩
    rfl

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

/-- The point ideal is a non-zero-divisor in the semiring of ideals. -/
@[simp]
theorem pointIdeal_mem_nonZeroDivisors : pointIdeal h ∈ (Ideal (CoordinateRing K n f))⁰ := by
  refine mem_nonZeroDivisors_iff_left.mpr fun I hI ↦ ?_
  rw [Ideal.zero_eq_bot] at hI ⊢
  refine eq_bot_iff.mpr fun z hz ↦ ?_
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective z
  -- Both coordinate differences annihilate g modulo the equation. Their gcd is one.
  have hd (p : K[X][X]) (hp : mk _ p ∈ pointIdeal h) : X ^ n - C f ∣ p * g := by
    rw [← AdjoinRoot.mk_eq_zero, map_mul, ← Ideal.mem_bot, ← hI]
    exact Ideal.mul_mem_mul hp hz
  rw [Ideal.mem_bot, AdjoinRoot.mk_eq_zero]
  classical
  have hg := dvd_gcd (hd (X - C (C b)) (by simp [evalEval_C])) (hd (C (X - C a)) (by simp))
  rwa [(gcd_mul_right' _ _ _).dvd_iff_dvd_right, (irreducible_X_sub_C _).gcd_eq_one_iff.mpr
    (by simp [dvd_iff_isRoot, IsRoot.def, X_sub_C_ne_zero]), one_mul] at hg

/-- The ideal of a rational point is nonzero. -/
@[simp]
theorem pointIdeal_ne_bot : pointIdeal h ≠ ⊥ := by
  have := nontrivial_of_ne _ _ (isMaximal_pointIdeal h).ne_top
  rw [← Ideal.zero_eq_bot]
  exact nonZeroDivisors.ne_zero (pointIdeal_mem_nonZeroDivisors h)

/-- The residue degree of a rational point over its x-coordinate is one. -/
@[simp]
theorem inertiaDeg_pointIdeal :
    (pointIdeal h).inertiaDeg K[X] = 1 := by
  rw [pointIdeal_def]
  apply Ideal.inertiaDeg_ker_eq_one_of_surjective_comp
  -- The composite K[X] → R → K evaluates at a.
  simpa only [RingHom.coe_comp, Function.comp_def, AdjoinRoot.algebraMap_eq, ← mk_C,
    AdjoinRoot.evalEval_mk, evalEval_C] using eval_surjective a

/-- The quotient by a rational point ideal has dimension one over the constant field. -/
@[simp]
theorem finrank_quotient_pointIdeal :
    Module.finrank K (CoordinateRing K n f ⧸ pointIdeal h) = 1 := by
  have hφ (c : K) : AdjoinRoot.evalEval (evalEval_X_pow_sub_C_eq_zero h)
      (algebraMap K (CoordinateRing K n f) c) = algebraMap K K c := by
    rw [AdjoinRoot.algebraMap_eq', RingHom.comp_apply, Polynomial.algebraMap_eq, ← mk_C,
      AdjoinRoot.evalEval_mk, evalEval_C, eval_C, Algebra.algebraMap_self_apply]
  let φ : CoordinateRing K n f →ₐ[K] K :=
    { AdjoinRoot.evalEval (evalEval_X_pow_sub_C_eq_zero h) with commutes' := hφ }
  rw [pointIdeal_def]
  exact φ.finrank_quotient_ker

/-- Contracting the ideal of `(a, b)` along the ring automorphism `y ↦ ζ y`
gives the ideal of `(a, ζ b)`. -/
theorem comap_pointIdeal (σ : CoordinateRing K n f ≃ₐ[K[X]] CoordinateRing K n f)
    {ζ : K} (hσ : σ (root _) = algebraMap K _ ζ * root _)
    (h' : (ζ * b) ^ n = f.eval a) :
    (pointIdeal h).comap σ.toRingEquiv = pointIdeal h' := by
  rw [pointIdeal_def, pointIdeal_def, RingHom.comap_ker]
  congr 1
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro g
    simp only [RingHom.comp_apply, RingHom.coe_coe, AlgEquiv.coe_toRingEquiv]
    rw [← AdjoinRoot.algebraMap_eq, σ.commutes, AdjoinRoot.algebraMap_eq, ← mk_C,
      AdjoinRoot.evalEval_mk, AdjoinRoot.evalEval_mk, evalEval_C, evalEval_C]
  · simp only [RingHom.comp_apply, RingHom.coe_coe, AlgEquiv.coe_toRingEquiv, hσ, map_mul]
    rw [IsScalarTower.algebraMap_apply K K[X], Polynomial.algebraMap_eq,
      AdjoinRoot.algebraMap_eq, ← mk_C, ← mk_X]
    simp only [AdjoinRoot.evalEval_mk, evalEval_X, evalEval_C, eval_C]

end TauCeti.CyclicCover
