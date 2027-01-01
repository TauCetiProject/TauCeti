/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Basic
import Mathlib.Algebra.MvPolynomial.Polynomial
import TauCeti.Algebra.Polynomial.Eval.IntCast
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Degree
import TauCeti.AlgebraicGeometry.AbelianVariety.EulerCharacteristic
import TauCeti.AlgebraicGeometry.AbelianVariety.PullbackMulBy
import TauCeti.RingTheory.MvPolynomial.Evaluation.Curve
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# The Riemann–Roch theorem for abelian varieties

Let `A` be an abelian variety of dimension `g` over a field `K`, of any characteristic, and `c` the
class of a line bundle on `A`. The Riemann–Roch theorem says that

`(c^g) = g! · χ(A, c)`,

where `(c^g)` is the self-intersection number of `c`, that is, the numerical intersection number
`TauCeti.AlgebraicGeometry.LineBundleClass.eulerIntersectionNumber` of `g` copies of `c`. It is the
degree of `c₁(c)^g ∩ [A]` by `TauCeti.AlgebraicGeometry.Chow.degree_c1Prod_fundamentalClass`.

Equivalently `χ(A, c^m) = m^g · χ(A, c)` for every integer `m`: by Snapper's theorem
`m ↦ χ(A, c^m)` is a polynomial of degree at most `g`, whose coefficient of `m^g` is `(c^g) / g!`,
and on an abelian variety its other coefficients vanish.

The proof uses neither Chern classes nor the general Hirzebruch–Riemann–Roch theorem. Pullback along
a homomorphism `f` between abelian varieties of the same dimension multiplies Euler characteristics
by `deg f`. For multiplication by `n`, which has degree `n^{2g}`, the theorem of the cube gives

`χ(A, c^{m n (n + 1) / 2} ⊗ ([-1]^* c)^{m n (n - 1) / 2}) = n^{2g} · χ(A, c^m)`.

The Euler characteristic of `c^a ⊗ ([-1]^* c)^b` is a polynomial `p(a, b)` of total degree at most
`g`, so the left side is a polynomial in `n` of degree at most `2g`. Its coefficient of `n^{2g}` is
the value of the homogeneous component of degree `g` of `p` at `(m / 2, m / 2)`, which is
homogeneous of degree `g` in `m`.

## Main declarations

* `TauCeti.AlgebraicGeometry.AbelianVariety.twistedEulerChar_trivial_zpow`:
  `χ(A, c^m) = m^g · χ(A, c)`, with the case `m = -1`
  `TauCeti.AlgebraicGeometry.AbelianVariety.twistedEulerChar_trivial_inv`.
* `AbelianVariety.eulerIntersectionNumber_const_eq_factorial_mul_twistedEulerChar`:
  the Riemann–Roch theorem.

## References

* D. Mumford, *Abelian Varieties*, §12, Theorem 2 and §16, the Riemann–Roch theorem.
* J. S. Milne, [*Abelian Varieties*, §13](https://www.jmilne.org/math/xnotes/AVs.pdf),
  Theorem 13.3.
-/

public section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Nat

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open LineBundleClass Scheme.Modules

universe u

variable {K : Type u} [Field K]

/-- The Euler characteristic of `[n]^* c^m`, written with the theorem of the cube, is
`n^{2g} · χ(A, c^m)`. -/
private theorem twistedEulerChar_trivial_zpow_mul_zpow (A : AbelianVariety K) {g : ℕ}
    (hg : A.dim = g) (c : LineBundleClass A.toScheme) (n m : ℤ) :
    let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
    twistedEulerChar K (InvertibleSheaf.trivial A.toScheme).obj
        (c ^ (n * (n + 1) / 2 * m) *
          LineBundleClass.pullback ι[A.toOver].left c ^ (n * (n - 1) / 2 * m)) =
      n ^ (2 * g) * twistedEulerChar K (InvertibleSheaf.trivial A.toScheme).obj (c ^ m) := by
  have h := twistedEulerChar_trivial_pullback_toSchemeHom (mulBy A n) le_rfl (c ^ m)
  have hdeg : ((n.natAbs ^ (2 * g) : ℕ) : ℤ) = n ^ (2 * g) := by
    rw [Nat.cast_pow, Int.natCast_natAbs, (even_two_mul g).pow_abs]
  rw [pullback_zpow, pullback_toSchemeHom_mulBy, deg_mulBy_of_dim_eq A hg, hdeg] at h
  simpa only [mul_zpow, ← zpow_mul] using h

/-- If a polynomial `p` of total degree at most `g` takes the value `n^{2g} F(m)` at
`(m n (n + 1) / 2, m n (n - 1) / 2)` for all integers `m` and `n`, then `F(m)` is a multiple of
`m^g`. -/
private theorem exists_forall_eq_pow_mul_of_eval_eq {p : MvPolynomial (Fin 2) ℚ} {g : ℕ}
    (hp : p.totalDegree ≤ g) {F : ℤ → ℚ}
    (hF : ∀ m n : ℤ,
      p.eval ![(m : ℚ) / 2 * (n ^ 2 + n), (m : ℚ) / 2 * (n ^ 2 - n)] = n ^ (g * 2) * F m) :
    ∃ e : ℚ, ∀ m : ℤ, F m = m ^ g * e := by
  refine ⟨(p.homogeneousComponent g).eval₂ (.id ℚ) fun _ ↦ 1 / 2, fun m ↦ ?_⟩
  -- Restrict `p` to the curve `γ(n) = (m n (n + 1) / 2, m n (n - 1) / 2)`.
  let γ : Fin 2 → Polynomial ℚ := ![.C (m / 2 : ℚ) * (.X ^ 2 + .X), .C (m / 2 : ℚ) * (.X ^ 2 - .X)]
  have hγ (i : Fin 2) : (γ i).natDegree ≤ 2 := by
    fin_cases i <;> simp only [γ] <;> dsimp <;> compute_degree
  have hγ₂ (i : Fin 2) : (γ i).coeff 2 = m * (1 / 2) := by
    fin_cases i <;> simp [γ, Polynomial.coeff_X] <;> ring
  have hcurve : MvPolynomial.eval₂Hom (Polynomial.C.comp (.id ℚ)) γ p =
      .C (F m) * .X ^ (g * 2) := by
    refine Polynomial.eq_of_forall_ge_intCast_eval_eq (N := 0) fun n _ ↦ ?_
    have hγn : (fun i ↦ (γ i).eval (n : ℚ)) =
        ![(m : ℚ) / 2 * (n ^ 2 + n), (m : ℚ) / 2 * (n ^ 2 - n)] := by
      funext i
      fin_cases i <;> simp [γ]
    have hC : (Polynomial.evalRingHom (n : ℚ)).comp (Polynomial.C.comp (.id ℚ)) = .id ℚ :=
      RingHom.ext fun _ ↦ Polynomial.eval_C
    simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.polynomial_eval_eval₂, hC, hγn,
      MvPolynomial.eval₂_id, hF, Polynomial.eval_C_mul, Polynomial.eval_X_pow]
    exact mul_comm _ _
  -- Compare the coefficients of `n^{2g}`.
  have h := p.coeff_eval₂Hom_C_comp_of_totalDegree_le (RingHom.id ℚ) γ hγ two_pos hp
  rw [hcurve, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl] at h
  simp only [hγ₂] at h
  rw [h, (p.homogeneousComponent_isHomogeneous g).eval₂_const_mul]

/-- On an abelian variety of dimension `g`, the function `m ↦ χ(A, c^m)` is a multiple of `m^g`. -/
private theorem exists_forall_twistedEulerChar_trivial_zpow_eq (A : AbelianVariety K) {g : ℕ}
    (hg : A.dim = g) (c : LineBundleClass A.toScheme) :
    let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
    ∃ e : ℚ, ∀ m : ℤ,
      (twistedEulerChar K (InvertibleSheaf.trivial A.toScheme).obj (c ^ m) : ℚ) = m ^ g * e := by
  let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
  -- `A.toScheme ↘ Spec K` is by definition the structure morphism given by the local instance.
  have : IsProper (A.toScheme ↘ Spec (.of K)) := A.isProper
  dsimp only
  -- `p(a, b)` is the Euler characteristic of `c^a ⊗ ([-1]^* c)^b`.
  obtain ⟨p, hp, hpv⟩ := exists_mvPolynomial_eval_eq_twistedEulerChar K
    (InvertibleSheaf.trivial A.toScheme).obj ![c, LineBundleClass.pullback ι[A.toOver].left c]
    ((topologicalKrullDim_subspace_le _ _).trans hg.le)
  refine exists_forall_eq_pow_mul_of_eval_eq hp fun m n ↦ ?_
  have h := A.twistedEulerChar_trivial_zpow_mul_zpow hg c n m
  dsimp only at h
  have hv := hpv ![n * (n + 1) / 2 * m, n * (n - 1) / 2 * m]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h] at hv
  have hγ : ![(m / 2 * (n ^ 2 + n) : ℚ), m / 2 * (n ^ 2 - n)] =
      fun i ↦ ((![n * (n + 1) / 2 * m, n * (n - 1) / 2 * m] i : ℤ) : ℚ) := by
    have h₁ : (2 : ℤ) ∣ n * (n + 1) := (Int.even_mul_succ_self n).two_dvd
    have h₂ : (2 : ℤ) ∣ n * (n - 1) := (Int.even_mul_pred_self n).two_dvd
    funext i
    fin_cases i <;> simp [Int.cast_div h₁, Int.cast_div h₂] <;> ring
  rw [hγ, hv, mul_comm g 2, Int.cast_mul, Int.cast_pow]

/-- **Euler characteristics of powers.** On an abelian variety `A` of dimension `g`,
`χ(A, c^m) = m^g · χ(A, c)` for every line-bundle class `c` and every integer `m`. -/
theorem twistedEulerChar_trivial_zpow (A : AbelianVariety K) {g : ℕ} (hg : A.dim = g)
    (c : LineBundleClass A.toScheme) (m : ℤ) :
    let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
    twistedEulerChar K (InvertibleSheaf.trivial A.toScheme).obj (c ^ m) =
      m ^ g * twistedEulerChar K (InvertibleSheaf.trivial A.toScheme).obj c := by
  let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
  dsimp only
  obtain ⟨e, he⟩ := A.exists_forall_twistedEulerChar_trivial_zpow_eq hg c
  have h := he 1
  rw [zpow_one, Int.cast_one, one_pow, one_mul] at h
  exact_mod_cast h ▸ he m

/-- On an abelian variety `A` of dimension `g`, `χ(A, c⁻¹) = (-1)^g · χ(A, c)` for every line-bundle
class `c`. -/
theorem twistedEulerChar_trivial_inv (A : AbelianVariety K) {g : ℕ} (hg : A.dim = g)
    (c : LineBundleClass A.toScheme) :
    let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
    twistedEulerChar K (InvertibleSheaf.trivial A.toScheme).obj c⁻¹ =
      (-1) ^ g * twistedEulerChar K (InvertibleSheaf.trivial A.toScheme).obj c := by
  simpa using A.twistedEulerChar_trivial_zpow hg c (-1)

/-- **The Riemann–Roch theorem for abelian varieties.** On an abelian variety `A` of dimension `g`
over a field, `(c^g) = g! · χ(A, c)` for every line-bundle class `c`, where the self-intersection
number `(c^g)` of `c` is the numerical intersection number of `g` copies of `c`. -/
theorem eulerIntersectionNumber_const_eq_factorial_mul_twistedEulerChar (A : AbelianVariety K)
    {g : ℕ} (hg : A.dim = g) (c : LineBundleClass A.toScheme) :
    let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
    eulerIntersectionNumber K (fun _ : Fin g ↦ c) =
      g ! * twistedEulerChar K (InvertibleSheaf.trivial A.toScheme).obj c := by
  let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
  dsimp only
  have hpow (n : ℕ) := A.twistedEulerChar_trivial_zpow hg c n
  dsimp only at hpow
  -- The polynomial of Snapper's theorem is `χ(A, c) X^g`.
  have h : (LineBundleClass.eulerIntersectionNumber K (fun _ : Fin g ↦ c) : ℚ) = _ :=
    LineBundleClass.coe_eulerIntersectionNumber_const_eq_factorial_mul_coeff K
      (Polynomial.natDegree_C_mul_X_pow_le (twistedEulerChar K _ c : ℚ) _) fun n _ ↦ by
        rw [← zpow_natCast, hpow, Polynomial.eval_C_mul, Polynomial.eval_X_pow, Fintype.card_fin]
        push_cast
        ring
  rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl, Fintype.card_fin] at h
  exact_mod_cast h

end TauCeti.AlgebraicGeometry.AbelianVariety
