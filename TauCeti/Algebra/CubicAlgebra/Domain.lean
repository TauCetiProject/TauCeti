/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CubicAlgebra.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.Cubic.BinaryForm
import TauCeti.Algebra.Polynomial.Cubic.ProjectiveZeros.FractionRing

/-!
# Zero divisors in the cubic algebra of a binary cubic form

Let `f(u, v) = a u³ + b u² v + c u v² + d v³` be a binary cubic form over a commutative ring `R`
and `R(f) = f.CubicAlgebra` its cubic algebra. This file shows that `R(f)` has zero divisors
exactly when `f` has a linear factor, in the following forms.

* Over a field `K`, `R(f)` is a field if and only if `f` has no zero on the projective line
  `ℙ¹(K)`. The zero form vanishes on all of `ℙ¹(K)`, so this includes `f ≠ 0`.
* Over an integral domain `R`, `R(f)` is an integral domain if and only if `f(x, y) ≠ 0` for every
  nonzero `(x, y) ∈ R²`.
* Over an integral domain `R` with fraction field `K`, `R(f)` is an integral domain if and only if
  the rational algebra `R(f) ⊗ K`, the cubic algebra of `f` over `K`, is a field. For `R = ℤ`
  this says that the irreducible integral binary cubic forms are those whose cubic rings are
  orders in cubic number fields.

## Implementation notes

The element `ω` satisfies `ω³ - b ω² + ac ω - a² d = 0`, and the polynomial on the left is
`f(t, -a) / a`. A zero `(x, y)` of `f` with `y ≠ 0` produces the root `-ax / y` of this cubic;
splitting off the corresponding linear factor gives a factorization of `a² f(x, y)` in `R(f)`
whose two factors are nonzero when `a ≠ 0`. A zero with `y = 0` forces `a = 0`, and then
`ωθ = -ad = 0`. Conversely, if `f` has no projective zero over a field `K`, then `a ≠ 0`, the
cubic is irreducible, and `ω` generates `R(f)`, which is therefore isomorphic to the field
`K[t] / (t³ - b t² + ac t - a² d)`.

## Main results

* `Cubic.CubicAlgebra.omega_pow_three`: `ω³ = b ω² - ac ω + a² d`.
* `Cubic.CubicAlgebra.isField_iff_projectiveZeros_eq_empty`: over a field, `R(f)` is a field iff
  `f` has no zero on `ℙ¹(K)`.
* `Cubic.CubicAlgebra.isDomain_iff_forall_eval_ne_zero`: over an integral domain, `R(f)` is an
  integral domain iff `f` has no nonzero zero in `R²`.
* `Cubic.CubicAlgebra.isField_map_iff_isDomain`: over an integral domain with fraction field `K`,
  the cubic algebra of `f` over `K` is a field iff `R(f)` is an integral domain.

## References

* M. Bhargava, A. Shankar and J. Tsimerman, *On the Davenport–Heilbronn theorems and second order
  terms*, Invent. Math. **193** (2013), 439–499, Proposition 11 and its proof.
-/

public section

open Polynomial

namespace Cubic

namespace CubicAlgebra

variable {R : Type*} [CommRing R] {P : Cubic R}

/-- The basis vector `ω` is a root of `t³ - b t² + ac t - a² d`, the cubic `f(t, -a) / a`. -/
theorem omega_pow_three :
    ω P ^ 3 = P.b • ω P ^ 2 - (P.a * P.c) • ω P + algebraMap R P.CubicAlgebra (P.a ^ 2 * P.d) := by
  ext <;> simp [pow_succ, re_mul, imOmega_mul, imTheta_mul] <;> ring

/-- **A zero of `f` gives a factorization in `R(f)`.** For `x, y ∈ R`, the product of
`yω + ax` and `y² ω² - y(ax + by) ω + a(ax² + bxy + cy²)` is `a² f(x, y)`. When `y ≠ 0` the
first factor is `y (ω - r)` for the root `r = -ax / y` of `t³ - b t² + ac t - a² d`, and the
second is `y²` times the complementary quadratic factor evaluated at `ω`. -/
private theorem mul_eq_algebraMap_mul_eval (x y : R) :
    (y • ω P + algebraMap R P.CubicAlgebra (P.a * x)) *
        (y ^ 2 • ω P ^ 2 - (y * (P.a * x + P.b * y)) • ω P +
          algebraMap R P.CubicAlgebra (P.a * (P.a * x ^ 2 + P.b * x * y + P.c * y ^ 2))) =
      algebraMap R P.CubicAlgebra
        (P.a ^ 2 * MvPolynomial.eval ![x, y] (P.toPoly.homogenize 3)) := by
  have h := omega_pow_three (P := P)
  simp only [Algebra.smul_def, map_mul, map_add, map_pow] at h ⊢
  rw [eval_homogenize_toPoly]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul, map_pow]
  linear_combination (algebraMap R P.CubicAlgebra y) ^ 3 * h

/-- If `f` has no zero on `ℙ¹(K)`, then `a ≠ 0`, the cubic `t³ - b t² + ac t - a² d` satisfied by
`ω` has no root in `K`, and `ω` generates `R(f)`, which is therefore isomorphic to the field
obtained by adjoining a root of this irreducible cubic. -/
private theorem isField_of_projectiveZeros_eq_empty {K : Type*} [Field K] {P : Cubic K}
    (h : P.projectiveZeros = ∅) : IsField P.CubicAlgebra := by
  have hzero (v : Fin 2 → K) (hv : v ≠ 0) : MvPolynomial.eval v (P.toPoly.homogenize 3) ≠ 0 :=
    fun h0 ↦ by simpa [h] using (mk_mem_projectiveZeros_iff v hv).mpr h0
  have ha : P.a ≠ 0 := by
    simpa [eval_homogenize_toPoly] using hzero ![1, 0] (by simp)
  let g : K[X] := (⟨1, -P.b, P.a * P.c, -(P.a ^ 2 * P.d)⟩ : Cubic K).toPoly
  -- A root `r` of `g` would give the zero `(r, -a)` of `f`, since `f(r, -a) = a g(r)`.
  have hg : Irreducible g := by
    refine irreducible_of_degree_le_three_of_not_isRoot
      (by simp [g]) fun r hr ↦ hzero ![r, -P.a] (by simp [ha]) ?_
    rw [IsRoot.def] at hr
    simp only [g, toPoly, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hr
    rw [eval_homogenize_toPoly]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination P.a * hr
  have : Fact (Irreducible g) := ⟨hg⟩
  let φ : AdjoinRoot g →ₐ[K] P.CubicAlgebra :=
    AdjoinRoot.liftAlgHom g (Algebra.ofId K P.CubicAlgebra) (ω P) (by
      simp [g, toPoly, omega_pow_three, Algebra.smul_def]
      ring)
  have hω : ω P ∈ φ.range := ⟨AdjoinRoot.root g, AdjoinRoot.liftAlgHom_root _ _ _ _⟩
  have hθ : θ P ∈ φ.range := by
    have : θ P = P.a⁻¹ • (algebraMap K _ (-(P.a * P.c)) + P.b • ω P - ω P * ω P) := by
      rw [omega_mul_omega]
      ext <;> simp [ha]
    rw [this]
    exact Subalgebra.smul_mem _ (sub_mem (add_mem (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.smul_mem _ hω _)) (Subalgebra.mul_mem _ hω hω)) _
  have hsurj : Function.Surjective φ := fun x ↦ by
    rw [← algebraMap_add_smul_omega_add_smul_theta x]
    exact add_mem (add_mem (Subalgebra.algebraMap_mem _ _) (Subalgebra.smul_mem _ hω _))
      (Subalgebra.smul_mem _ hθ _)
  exact MulEquiv.isField (Field.toIsField _)
    (AlgEquiv.ofBijective φ ⟨φ.toRingHom.injective, hsurj⟩).symm.toRingEquiv.toMulEquiv

/-- **The domain criterion.** Over an integral domain `R`, the cubic algebra `R(f)` is an integral
domain iff `f(x, y) ≠ 0` for every nonzero `(x, y) ∈ R²`. In particular the cubic algebra of the
zero form is not a domain. Bhargava–Shankar–Tsimerman, Proposition 11. -/
theorem isDomain_iff_forall_eval_ne_zero [IsDomain R] :
    IsDomain P.CubicAlgebra ↔
      ∀ v : Fin 2 → R, v ≠ 0 → MvPolynomial.eval v (P.toPoly.homogenize 3) ≠ 0 := by
  refine ⟨fun hdom v hv h ↦ ?_, fun h ↦ ?_⟩
  · by_cases ha : P.a = 0
    · -- The zero `(1 : 0)` of `f` makes `ωθ = -ad` vanish.
      have hωθ := omega_mul_theta (P := P)
      rw [ha, zero_mul, neg_zero, map_zero] at hωθ
      rcases mul_eq_zero.mp hωθ with h0 | h0
      · simpa using congr_arg imOmega h0
      · simpa using congr_arg imTheta h0
    · -- Otherwise `y ≠ 0`, and the factorization of `a² f(x, y) = 0` has nonzero factors.
      have hy : v 1 ≠ 0 := fun hy ↦ hv <| by
        rw [eval_homogenize_toPoly, hy] at h
        have hx : v 0 = 0 := by simpa [ha] using h
        ext i; fin_cases i <;> simp [hx, hy]
      have hprod := mul_eq_algebraMap_mul_eval (P := P) (v 0) (v 1)
      rw [show ![v 0, v 1] = v by ext i; fin_cases i <;> rfl, h, mul_zero, map_zero] at hprod
      rcases mul_eq_zero.mp hprod with h0 | h0
      · simpa [hy] using congr_arg imOmega h0
      · have := congr_arg imTheta h0
        simp [pow_two, imTheta_mul] at this
        tauto
  · let K := FractionRing R
    have hK : IsField (P.map (algebraMap R K)).CubicAlgebra :=
      isField_of_projectiveZeros_eq_empty (projectiveZeros_map_eq_empty_iff.mpr h)
    have := hK.isDomain
    exact (mapRingHom_injective _ (IsFractionRing.injective R K)).isDomain (mapRingHom _ P)

/-- **The field criterion.** Over a field `K`, the cubic algebra `R(f)` is a field iff `f` has no
zero on the projective line `ℙ¹(K)`. Since the zero form vanishes everywhere, this includes
`f ≠ 0`. Bhargava–Shankar–Tsimerman, Proposition 11. -/
theorem isField_iff_projectiveZeros_eq_empty {K : Type*} [Field K] {P : Cubic K} :
    IsField P.CubicAlgebra ↔ P.projectiveZeros = ∅ := by
  refine ⟨fun h ↦ Set.eq_empty_of_forall_notMem fun z hz ↦ ?_,
    isField_of_projectiveZeros_eq_empty⟩
  exact isDomain_iff_forall_eval_ne_zero.mp h.isDomain z.rep z.rep_ne_zero
    ((mem_projectiveZeros_iff_eval_rep z).mp hz)

/-- **Domains and fields.** Over an integral domain `R` with fraction field `K`, the cubic algebra
`R(f)` is an integral domain iff the cubic algebra of `f` over `K`, which is `R(f) ⊗ K`, is a
field. For `R = ℤ`, the cubic rings that are domains are the orders in cubic number fields. -/
theorem isField_map_iff_isDomain {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] :
    IsField (P.map (algebraMap R K)).CubicAlgebra ↔ IsDomain P.CubicAlgebra := by
  have : IsDomain R :=
    (IsFractionRing.isDomain_iff_isField (R := R) (K := K)).mpr (Field.toIsField K)
  rw [isField_iff_projectiveZeros_eq_empty, projectiveZeros_map_eq_empty_iff,
    isDomain_iff_forall_eval_ne_zero]

end CubicAlgebra

end Cubic
