/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Cyclic
import Mathlib.FieldTheory.Galois.Infinite
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.IsAlgClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul

/-!
# Rational cyclic `3`-isogenies and the `j`-invariant

The modular curve `X₀(3)` has genus zero, with a coordinate `u` in which the `j`-map reads
`j = (u + 27)(u + 3)³ / u` (the numerator is `TauCeti.lemosNumerator 3`). This file proves the
corresponding necessary condition on an elliptic curve: if `E` over a field `F` of characteristic
zero has a rational cyclic `3`-isogeny, then there is `u ∈ F` with `u ≠ 0` and

`j(E) · u = (u + 27)(u + 3)³`.

The parameter `u` comes from a rational root of the `3`-division polynomial. In characteristic
zero, `E` has a rational cyclic `3`-isogeny exactly when `Ψ₃` has a root in `F`
(`WeierstrassCurve.hasCyclicIsogeny_three_iff_exists_eval_Ψ₃_eq_zero`): the kernel is `{0, ±P}`
for a point `P` of order `3`, and it is Galois-stable exactly when the common `x`-coordinate of
`±P` is rational. Over any field, a root `x` of `Ψ₃` gives the relation
(`WeierstrassCurve.exists_j_mul_eq_of_eval_Ψ₃_eq_zero`). Translating `x` to `0` makes `b₈ = 0`,
so `b₂b₆ = b₄²`; then `Δ = b₄³ - 27b₆²` and `c₄b₆² = b₄(b₄³ - 24b₆²)`, and `u = Δ / b₆²` works.
No point of order `3` need be rational, and the special values are included: on `Y² + Y = X³`
the root `x = 0` gives `j = 0` and `u = -27`.

## Main results

* `WeierstrassCurve.exists_j_mul_eq_of_eval_Ψ₃_eq_zero`: over any field, a root of `Ψ₃` gives
  `u ≠ 0` with `j · u = (u + 27)(u + 3)³`.
* `WeierstrassCurve.hasCyclicIsogeny_three_iff_exists_eval_Ψ₃_eq_zero`: in characteristic zero,
  `E` has a rational cyclic `3`-isogeny exactly when `Ψ₃` has a root in `F`.
* `WeierstrassCurve.exists_j_mul_eq_of_hasCyclicIsogeny_three`: in characteristic zero, a rational
  cyclic `3`-isogeny gives `u ≠ 0` with `j · u = (u + 27)(u + 3)³`.

## References

* A. J. Barrios, *Explicit classification of isogeny graphs of rational elliptic curves*,
  arXiv:2208.05603v1 (2022), Theorem 2.3 and Table 1, p. 6.
* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], Exercise 3.7 (division
  polynomials).
-/

public section

open scoped WeierstrassCurve

namespace WeierstrassCurve

variable {F : Type*} [Field F]

/-- The relation when `0` is a root of `Ψ₃`, that is, when `b₈ = 0`: then `u = Δ / b₆²`. -/
private theorem exists_j_mul_eq_of_b₈_eq_zero (W : WeierstrassCurve F) [W.IsElliptic]
    (h : W.b₈ = 0) : ∃ u : F, u ≠ 0 ∧ W.j * u = (u + 27) * (u + 3) ^ 3 := by
  have hrel : W.b₂ * W.b₆ = W.b₄ ^ 2 := by linear_combination 4 * h - W.b_relation
  have hΔ : W.Δ = W.b₄ ^ 3 - 27 * W.b₆ ^ 2 := by
    rw [Δ, h]
    linear_combination (9 * W.b₄) * hrel
  have hΔ₀ : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  have hb₆ : W.b₆ ≠ 0 := by
    intro h₆
    rw [h₆, mul_zero, eq_comm, pow_eq_zero_iff two_ne_zero] at hrel
    exact hΔ₀ (by rw [hΔ, hrel, h₆]; ring)
  have hc : W.c₄ * W.b₆ ^ 2 = W.b₄ * (W.b₄ ^ 3 - 24 * W.b₆ ^ 2) := by
    rw [c₄]
    linear_combination (W.b₂ * W.b₆ + W.b₄ ^ 2) * hrel
  refine ⟨W.Δ / W.b₆ ^ 2, div_ne_zero hΔ₀ (pow_ne_zero 2 hb₆), ?_⟩
  have h27 : W.Δ / W.b₆ ^ 2 + 27 = W.b₄ ^ 3 / W.b₆ ^ 2 := by
    rw [hΔ]; field_simp; ring
  have h3 : W.Δ / W.b₆ ^ 2 + 3 = (W.b₄ ^ 3 - 24 * W.b₆ ^ 2) / W.b₆ ^ 2 := by
    rw [hΔ]; field_simp; ring
  rw [j_eq, h27, h3]
  field_simp
  linear_combination (W.c₄ ^ 2 * W.b₆ ^ 4 + W.c₄ * W.b₆ ^ 2 * W.b₄ * (W.b₄ ^ 3 - 24 * W.b₆ ^ 2) +
    (W.b₄ * (W.b₄ ^ 3 - 24 * W.b₆ ^ 2)) ^ 2) * hc

/-- **A root of the `3`-division polynomial gives a point of `X₀(3)`**: if `Ψ₃(x) = 0` for some
`x ∈ F`, then `j · u = (u + 27)(u + 3)³` for some nonzero `u ∈ F`. This holds over every field. -/
theorem exists_j_mul_eq_of_eval_Ψ₃_eq_zero (W : WeierstrassCurve F) [W.IsElliptic] {x : F}
    (hx : W.Ψ₃.eval x = 0) : ∃ u : F, u ≠ 0 ∧ W.j * u = (u + 27) * (u + 3) ^ 3 := by
  let C : VariableChange F := ⟨1, x, 0, 0⟩
  have h : (C • W).b₈ = 0 := by
    rw [variableChange_b₈, ← hx]
    simp only [C, Ψ₃, inv_one, Units.val_one, one_pow, one_mul, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    ring
  obtain ⟨u, hu, hj⟩ := exists_j_mul_eq_of_b₈_eq_zero (C • W) h
  exact ⟨u, hu, by rwa [variableChange_j] at hj⟩

section CharZero

variable [CharZero F] (E : WeierstrassCurve F) [E.IsElliptic]

/-- **Rational cyclic `3`-isogenies are rational roots of `Ψ₃`**, in characteristic zero: `E` has a
rational cyclic `3`-isogeny exactly when its `3`-division polynomial has a root in `F`. The kernel
`{0, ±P}` is Galois-stable exactly when the common `x`-coordinate of `±P` is rational. -/
theorem hasCyclicIsogeny_three_iff_exists_eval_Ψ₃_eq_zero :
    E.HasCyclicIsogeny 3 ↔ ∃ x : F, E.Ψ₃.eval x = 0 := by
  classical
  have hΨ (x : F) : (E⁄(AlgebraicClosure F)).Ψ₃.eval (algebraMap F _ x) =
      algebraMap F _ (E.Ψ₃.eval x) := by
    rw [baseChange, map_Ψ₃, Polynomial.eval_map, Polynomial.eval₂_at_apply]
  rw [hasCyclicIsogeny_iff_exists_point]
  constructor
  · rintro ⟨_ | ⟨x, y, hxy⟩, -, hP, hσ⟩
    · rw [← Affine.Point.zero_def, addOrderOf_zero] at hP
      omega
    have h3 := hP ▸ addOrderOf_nsmul_eq_zero (Affine.Point.some _ _ hxy)
    -- The `x`-coordinate of the generator is fixed by every automorphism, hence rational.
    have hfix (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) : σ x = x := by
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hσ σ)
      rw [← mod_addOrderOf_zsmul, hP, pointGaloisAction_apply, Affine.Point.map_some] at hk
      have h2 : (2 : ℤ) • Affine.Point.some _ _ hxy = -Affine.Point.some _ _ hxy :=
        eq_neg_of_add_eq_zero_left (by rw [← h3]; module)
      rcases (by omega : k % ((3 : ℕ) : ℤ) = 0 ∨ k % ((3 : ℕ) : ℤ) = 1 ∨
        k % ((3 : ℕ) : ℤ) = 2) with hk' | hk' | hk' <;> rw [hk'] at hk
      · simp at hk
      · rw [one_zsmul, Affine.Point.some.injEq] at hk
        exact hk.1.symm
      · rw [h2, Affine.Point.neg_some, Affine.Point.some.injEq] at hk
        exact hk.1.symm
    obtain ⟨x₀, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr hfix
    refine ⟨x₀, (algebraMap F (AlgebraicClosure F)).injective ?_⟩
    rw [← hΨ, map_zero]
    exact (eval_Ψ₃_eq_zero_iff_nsmul_eq_zero _ hxy).mpr h3
  · rintro ⟨x₀, hx₀⟩
    obtain ⟨y, hy⟩ := (E⁄(AlgebraicClosure F)).toAffine.exists_point_on_curve
      (algebraMap F _ x₀)
    have hns := Affine.equation_iff_nonsingular.mp hy
    have h3 : 3 • Affine.Point.some _ _ hns = 0 :=
      (eval_Ψ₃_eq_zero_iff_nsmul_eq_zero _ hns).mp (by rw [hΨ, hx₀, map_zero])
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    refine ⟨_, three_pos, addOrderOf_eq_prime h3 (Affine.Point.some_ne_zero _), fun σ ↦ ?_⟩
    -- The image of the point has the same `x`-coordinate, so it is the point or its negative.
    rw [pointGaloisAction_apply, Affine.Point.map_some]
    generalize_proofs hns'
    rcases Affine.Y_eq_of_X_eq hns'.1 hy (σ.commutes x₀) with h | h
    · convert AddSubgroup.mem_zmultiples (Affine.Point.some _ _ hns) using 1
      rw [Affine.Point.some.injEq]
      exact ⟨σ.commutes x₀, h⟩
    · convert neg_mem (AddSubgroup.mem_zmultiples (Affine.Point.some _ _ hns)) using 1
      rw [Affine.Point.neg_some, Affine.Point.some.injEq]
      exact ⟨σ.commutes x₀, h⟩

variable {E} in
/-- **A rational cyclic `3`-isogeny gives a point of `X₀(3)`**, in characteristic zero: if `E` has
a rational cyclic `3`-isogeny, then `j · u = (u + 27)(u + 3)³` for some nonzero `u ∈ F`. Here
`(u + 27)(u + 3)³ / u` is the `j`-map of the genus-zero curve `X₀(3)` (Barrios, Theorem 2.3 and
Table 1); no point of the kernel need be rational. -/
theorem exists_j_mul_eq_of_hasCyclicIsogeny_three (h : E.HasCyclicIsogeny 3) :
    ∃ u : F, u ≠ 0 ∧ E.j * u = (u + 27) * (u + 3) ^ 3 := by
  obtain ⟨x, hx⟩ := (hasCyclicIsogeny_three_iff_exists_eval_Ψ₃_eq_zero E).mp h
  exact E.exists_j_mul_eq_of_eval_Ψ₃_eq_zero hx

end CharZero

end WeierstrassCurve
