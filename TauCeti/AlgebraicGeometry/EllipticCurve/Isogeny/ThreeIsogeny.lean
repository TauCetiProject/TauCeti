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
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.JInvariant
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul

/-!
# Rational cyclic `3`-isogenies and the `j`-invariant

Let `E` be an elliptic curve over a field `F` of characteristic zero. A rational cyclic
`3`-isogeny out of `E` (`WeierstrassCurve.HasCyclicIsogeny E 3`) is the same as a subgroup
`{O, P, -P}` of order `3` of `E(F^alg)` stable under `Gal(F^alg/F)`. Every automorphism sends `P`
to `±P`, which have the same abscissa, so the abscissa of `P` is a root in `F` of the
`3`-division polynomial `Ψ₃`. Conversely a root `x ∈ F` of `Ψ₃` is the abscissa of a point `P` of
order `3` over `F^alg`, the two points above `x` are `±P`, and `{O, P, -P}` is Galois-stable. So
`E` has a rational cyclic `3`-isogeny exactly when `Ψ₃` has a root in `F`
(`WeierstrassCurve.hasCyclicIsogeny_three_iff`).

At such a root the `j`-invariant of `E` lies on the `j`-line of `X₀(3)`
(`WeierstrassCurve.exists_isUnit_j_mul_eq_of_eval_Ψ₃_eq_zero`). Hence a curve with a rational
cyclic `3`-isogeny has a nonzero `u ∈ F` with

`j · u = (u + 27)(u + 3)³`

(`WeierstrassCurve.exists_j_mul_eq_of_hasCyclicIsogeny_three`). This is a necessary condition on
`j` only: it includes `j = 0`, attained at `u = -3` and `u = -27`, and it does not produce a
rational generator of the kernel.

## Main results

* `WeierstrassCurve.exists_eval_Ψ₃_eq_zero_of_hasCyclicIsogeny_three`,
  `WeierstrassCurve.hasCyclicIsogeny_three_of_eval_Ψ₃_eq_zero`,
  `WeierstrassCurve.hasCyclicIsogeny_three_iff`: in characteristic zero, `E` has a rational cyclic
  `3`-isogeny exactly when `Ψ₃` has a root in `F`.
* `WeierstrassCurve.exists_j_mul_eq_of_hasCyclicIsogeny_three`: the `j`-invariant of a curve with
  a rational cyclic `3`-isogeny is `(u + 27)(u + 3)³ / u` for some nonzero `u ∈ F`.

## References

* A. J. Barrios, *Explicit classification of isogeny graphs of rational elliptic curves*,
  arXiv:2208.05603v1 (2022), Theorem 2.3 and Table 1, for the parametrisation of `j` on `X₀(3)`.
* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.4.12 and Exercise 3.7.
-/

public section

open Polynomial
open scoped WeierstrassCurve

namespace WeierstrassCurve

variable {F : Type*} [Field F] [CharZero F] (E : WeierstrassCurve F) [E.IsElliptic]

/-- **A rational cyclic `3`-isogeny gives a rational root of `Ψ₃`**, in characteristic zero: the
abscissa of a generator of the Galois-stable kernel is fixed by every automorphism of `F^alg/F`. -/
theorem exists_eval_Ψ₃_eq_zero_of_hasCyclicIsogeny_three (h : E.HasCyclicIsogeny 3) :
    ∃ x : F, E.Ψ₃.eval x = 0 := by
  classical
  obtain ⟨P, -, hP, hσ⟩ := (hasCyclicIsogeny_iff_exists_point E).mp h
  have h3 : 3 • P = 0 := hP ▸ addOrderOf_nsmul_eq_zero P
  rcases P with _ | ⟨x, y, hxy⟩
  · rw [← Affine.Point.zero_def, addOrderOf_zero] at hP
    exact absurd hP (by norm_num)
  -- Every automorphism `σ` sends `P` to `k • P` with `k ∈ {0, 1, 2}`, hence to `0`, `P` or `-P`;
  -- the first is impossible and the other two have abscissa `x`.
  have hfix (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) : σ x = x := by
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hσ σ)
    rw [pointGaloisAction_apply, Affine.Point.map_some, ← mod_addOrderOf_zsmul, hP] at hk
    have h2 : (2 : ℤ) • Affine.Point.some x y hxy = -Affine.Point.some x y hxy := by
      rw [eq_neg_iff_add_eq_zero, ← h3]
      abel
    rcases (by omega : k % (3 : ℕ) = 0 ∨ k % (3 : ℕ) = 1 ∨ k % (3 : ℕ) = 2) with hk' | hk' | hk'
    · rw [hk', zero_zsmul] at hk
      exact absurd hk.symm (Affine.Point.some_ne_zero _)
    · rw [hk', one_zsmul, Affine.Point.some.injEq] at hk
      exact hk.1.symm
    · rw [hk', h2, Affine.Point.neg_some, Affine.Point.some.injEq] at hk
      exact hk.1.symm
  obtain ⟨x₀, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr hfix
  have h₀ := (eval_Ψ₃_eq_zero_iff_nsmul_eq_zero _ hxy).mpr h3
  rw [baseChange, map_Ψ₃, eval_map_apply] at h₀
  exact ⟨x₀, (algebraMap F (AlgebraicClosure F)).injective (h₀.trans (map_zero _).symm)⟩

/-- **A rational root of `Ψ₃` gives a rational cyclic `3`-isogeny**, in characteristic zero: a
point `P` of `E(F^alg)` above the root has order `3`, and every automorphism of `F^alg/F` sends it
to the other point `±P` with the same abscissa. -/
theorem hasCyclicIsogeny_three_of_eval_Ψ₃_eq_zero {x : F} (hx : E.Ψ₃.eval x = 0) :
    E.HasCyclicIsogeny 3 := by
  classical
  obtain ⟨y, hy⟩ := (E⁄(AlgebraicClosure F)).toAffine.exists_point_on_curve
    (algebraMap F (AlgebraicClosure F) x)
  have hns := (E⁄(AlgebraicClosure F)).toAffine.equation_iff_nonsingular.mp hy
  have h3 : 3 • Affine.Point.some _ _ hns = 0 := by
    rw [← eval_Ψ₃_eq_zero_iff_nsmul_eq_zero, baseChange, map_Ψ₃, eval_map_apply, hx, map_zero]
  refine (hasCyclicIsogeny_iff_exists_point E).mpr
    ⟨_, three_pos, addOrderOf_eq_prime h3 (Affine.Point.some_ne_zero hns), fun σ ↦ ?_⟩
  rw [pointGaloisAction_apply, Affine.Point.map_some]
  -- `σ` fixes the abscissa, so it sends the ordinate `y` to `y` or to `negY x y`.
  have hσx : σ.toAlgHom (algebraMap F (AlgebraicClosure F) x) =
      algebraMap F (AlgebraicClosure F) x := σ.toAlgHom.commutes x
  rcases Affine.Y_eq_of_X_eq ((E.toAffine.baseChange_nonsingular σ.toAlgHom.injective _ _).mpr
    hns).1 hy hσx with hσy | hσy
  · convert AddSubgroup.mem_zmultiples (Affine.Point.some _ _ hns) using 1
    rw [Affine.Point.some.injEq]
    exact ⟨hσx, hσy⟩
  · convert neg_mem (AddSubgroup.mem_zmultiples (Affine.Point.some _ _ hns)) using 1
    rw [Affine.Point.neg_some, Affine.Point.some.injEq]
    exact ⟨hσx, hσy⟩

/-- **Rational cyclic `3`-isogenies are rational roots of `Ψ₃`**, in characteristic zero: `E` has
a rational cyclic `3`-isogeny exactly when its `3`-division polynomial has a root in `F`. -/
theorem hasCyclicIsogeny_three_iff : E.HasCyclicIsogeny 3 ↔ ∃ x : F, E.Ψ₃.eval x = 0 :=
  ⟨E.exists_eval_Ψ₃_eq_zero_of_hasCyclicIsogeny_three,
    fun ⟨_, hx⟩ ↦ E.hasCyclicIsogeny_three_of_eval_Ψ₃_eq_zero hx⟩

/-- **The `j`-invariant of a curve with a rational cyclic `3`-isogeny**, in characteristic zero:
there is a nonzero `u ∈ F` with `j u = (u + 27)(u + 3)³`, the `j`-map of the modular curve
`X₀(3)` in its Hauptmodul `u`. -/
theorem exists_j_mul_eq_of_hasCyclicIsogeny_three (h : E.HasCyclicIsogeny 3) :
    ∃ u : F, u ≠ 0 ∧ E.j * u = (u + 27) * (u + 3) ^ 3 := by
  obtain ⟨x, hx⟩ := E.exists_eval_Ψ₃_eq_zero_of_hasCyclicIsogeny_three h
  obtain ⟨u, hu, hj⟩ := E.exists_isUnit_j_mul_eq_of_eval_Ψ₃_eq_zero hx
  exact ⟨u, hu.ne_zero, hj⟩

end WeierstrassCurve
