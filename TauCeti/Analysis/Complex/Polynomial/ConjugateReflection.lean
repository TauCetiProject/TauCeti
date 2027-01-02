/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
-- Proof-only: the values, roots and root multiplicities of reflected polynomials.
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic

/-!
# The conjugate reflection of a complex polynomial

For a complex polynomial `P` of degree at most `N`, the conjugate reflection
`reflect N (P.map conj)` is the polynomial `X ^ N * conj (P ((conj X)⁻¹))`. This file computes its
values at nonzero points and the root multiplicities of `q * reflect N (q.map conj)`. It also
records the symmetry of the coefficients and of the roots of a polynomial that is equal to its
conjugate reflection, and the conjugate reflections of the factored products
`∏ i ∈ s, (X - x i)` and `∏ i ∈ s, (1 - conj (x i) * X)`, evaluated at a nonzero point.

Under the name `reversedPoly n p`, the conjugate reflection is the reversed polynomial `p*` of the
theory of orthogonal polynomials on the unit circle; this file gives its algebraic API.

## Main definitions

* `TauCeti.reversedPoly n p`: the reversed polynomial `reflect n (p.map conj)`.

## Main statements

* `Polynomial.eval_reflect_map_conj`: for `P.natDegree ≤ N` and `x ≠ 0`, the conjugate reflection
  takes the value `x ^ N * conj (P ((conj x)⁻¹))` at `x`.
* `Polynomial.rootMultiplicity_mul_reflect_map_conj`: for `q.natDegree ≤ N` and `α ≠ 0`, the
  multiplicity of `α` as a root of `q * reflect N (q.map conj)` is the sum of the multiplicities
  of `α` and `(conj α)⁻¹` as roots of `q`.
* `Polynomial.C_mul_mul_reflect_map_conj`: replacing `q` by `C c * q` multiplies
  `q * reflect N (q.map conj)` by `C (c * conj c)`.
* `Polynomial.coeff_sub_eq_conj_coeff_of_reflect_map_conj_eq`: if `reflect N (P.map conj) = P`,
  then `P.coeff (N - i) = conj (P.coeff i)` for `i ≤ N`.
* `Polynomial.isRoot_inv_conj_of_reflect_map_conj_eq`: if moreover `P.natDegree ≤ N`, then the
  roots of `P` come in pairs `ζ`, `(conj ζ)⁻¹`.
* `Polynomial.norm_pow_natDegree_mul_norm_eval_inv_conj_le`: if all roots of `P` lie in the closed
  unit disc, then outside of it `P` dominates its conjugate reflection.
* `TauCeti.eval_reversedPoly_of_ne_zero`: for `p.natDegree ≤ n` and `x ≠ 0`,
  `reversedPoly n p` takes the value `x ^ n * conj (p ((conj x)⁻¹))` at `x`.
* `TauCeti.reversedPoly_reversedPoly`: the reversal of a fixed degree is an involution.
* `TauCeti.eval_reversedPoly_natDegree_ne_zero` and `TauCeti.isCoprime_reversedPoly_natDegree`: if
  all zeros of `p` lie in the open unit disc, then `reversedPoly p.natDegree p` has no zero in the
  closed disc and is coprime to `p`.
* `TauCeti.pow_card_mul_conj_prod_inv_conj_sub` and
  `TauCeti.pow_card_mul_conj_prod_one_sub_conj_mul_inv_conj`: the conjugate reflection
  `z ^ #s * conj (P ((conj z)⁻¹))` exchanges the products `∏ i ∈ s, (z - x i)` and
  `∏ i ∈ s, (1 - conj (x i) * z)` for `z ≠ 0`.
-/

public section

open ComplexConjugate

namespace Polynomial

/-- For a complex polynomial `P` of degree at most `N` and `x ≠ 0`, the conjugate reflection
`reflect N (P.map conj)` takes the value `x ^ N * conj (P ((conj x)⁻¹))` at `x`. -/
theorem eval_reflect_map_conj {P : ℂ[X]} {N : ℕ} (hP : P.natDegree ≤ N) {x : ℂ}
    (hx : x ≠ 0) :
    (reflect N (P.map (starRingEnd ℂ))).eval x = x ^ N * conj (P.eval (conj x)⁻¹) := by
  have h := eval_reflect_comp_X_sub_C (a₀ := 0) (d := N) (P := P.map (starRingEnd ℂ))
    (by rwa [natDegree_map]) hx
  simp only [C_0, sub_zero, comp_X] at h
  rw [h, ← eval_map_apply, map_inv₀, starRingEnd_self_apply]

/-- For `q` of degree at most `N` and `α ≠ 0`, the multiplicity of `α` as a root of
`q * reflect N (q.map conj)` is the sum of the multiplicities of `α` and `(conj α)⁻¹` as roots
of `q`. -/
theorem rootMultiplicity_mul_reflect_map_conj {N : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ N) {α : ℂ}
    (hα : α ≠ 0) :
    (q * reflect N (q.map (starRingEnd ℂ))).rootMultiplicity α =
      q.rootMultiplicity α + q.rootMultiplicity (conj α)⁻¹ := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  have hr : reflect N (q.map (starRingEnd ℂ)) ≠ 0 := by
    rw [Ne, reflect_eq_zero_iff]
    exact Polynomial.map_ne_zero hq0
  rw [rootMultiplicity_mul (mul_ne_zero hq0 hr),
    rootMultiplicity_reflect_eq_inv _ (by rwa [natDegree_map]) hα,
    eq_rootMultiplicity_map (starRingEnd ℂ).injective (conj α)⁻¹, map_inv₀, starRingEnd_self_apply]

/-- Replacing `q` by `C c * q` multiplies `q * reflect N (q.map conj)` by `C (c * conj c)`. -/
theorem C_mul_mul_reflect_map_conj (N : ℕ) (c : ℂ) (q : ℂ[X]) :
    C c * q * reflect N ((C c * q).map (starRingEnd ℂ)) =
      C (c * conj c) * (q * reflect N (q.map (starRingEnd ℂ))) := by
  rw [Polynomial.map_mul, map_C, reflect_C_mul, C_mul]
  ring

/-- A complex polynomial `P` with `reflect N (P.map conj) = P` has
`P.coeff (N - i) = conj (P.coeff i)` for `i ≤ N`. -/
theorem coeff_sub_eq_conj_coeff_of_reflect_map_conj_eq {N : ℕ} {P : ℂ[X]}
    (h : reflect N (P.map (starRingEnd ℂ)) = P) {i : ℕ} (hi : i ≤ N) :
    P.coeff (N - i) = conj (P.coeff i) := by
  conv_lhs => rw [← h]
  rw [coeff_reflect, revAt_le (Nat.sub_le N i), Nat.sub_sub_self hi, coeff_map]

/-- The roots of a complex polynomial `P` of degree at most `N` with
`reflect N (P.map conj) = P` come in pairs `ζ`, `(conj ζ)⁻¹`. -/
theorem isRoot_inv_conj_of_reflect_map_conj_eq {N : ℕ} {P : ℂ[X]} (hP : P.natDegree ≤ N)
    (h : reflect N (P.map (starRingEnd ℂ)) = P) {ζ : ℂ} (hζ : P.IsRoot ζ) :
    P.IsRoot (conj ζ)⁻¹ := by
  rcases eq_or_ne ζ 0 with rfl | hζ0
  · simpa using hζ
  rw [← h, isRoot_reflect_inv_iff _ (by rwa [natDegree_map]) ((_root_.map_ne_zero _).2 hζ0),
    isRoot_map_iff (starRingEnd ℂ).injective]
  exact hζ

/-- **A necessary condition for all roots to lie in the closed unit disc.** If all roots of a
complex polynomial `P` of degree `n` have norm at most `1`, then
`‖w‖ ^ n * ‖P ((conj w)⁻¹)‖ ≤ ‖P w‖` for `1 ≤ ‖w‖`: the conjugate reflection of `P` is dominated
by `P` outside the unit disc. -/
theorem norm_pow_natDegree_mul_norm_eval_inv_conj_le {P : ℂ[X]} (hP : ∀ z ∈ P.roots, ‖z‖ ≤ 1)
    {w : ℂ} (hw : 1 ≤ ‖w‖) : ‖w‖ ^ P.natDegree * ‖P.eval (conj w)⁻¹‖ ≤ ‖P.eval w‖ := by
  have hw0 : conj w ≠ 0 := (_root_.map_ne_zero _).2 (norm_pos_iff.1 (one_pos.trans_le hw))
  -- the inequality for one root
  have key (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖w‖ * ‖(conj w)⁻¹ - z‖ ≤ ‖w - z‖ := by
    have h : ‖w‖ * ‖(conj w)⁻¹ - z‖ = ‖1 - conj w * z‖ := by
      rw [← Complex.norm_conj w, ← norm_mul, mul_sub, mul_inv_cancel₀ hw0]
    rw [h, Complex.norm_one_sub_conj_mul_comm]
    exact TauCeti.norm_one_sub_conj_mul_le_norm_sub_of_norm_le_one_of_one_le_norm hz hw
  have hs := IsAlgClosed.splits P
  rw [hs.eval_eq_prod_roots, hs.eval_eq_prod_roots, norm_mul, norm_mul, Multiset.norm_prod_map,
    Multiset.norm_prod_map, hs.natDegree_eq_card_roots, mul_left_comm]
  gcongr
  calc ‖w‖ ^ Multiset.card P.roots * (P.roots.map fun z ↦ ‖(conj w)⁻¹ - z‖).prod
      = (P.roots.map fun z ↦ ‖w‖ * ‖(conj w)⁻¹ - z‖).prod := by
        rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
    _ ≤ (P.roots.map fun z ↦ ‖w - z‖).prod :=
        Multiset.prod_map_le_prod_map₀ _ _
          (fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun z hz ↦ key z (hP z hz)

end Polynomial

namespace TauCeti

open Polynomial

/-- The reversed polynomial of degree `n`: the coefficients of `p` are conjugated and reflected
at `n`, so that `reversedPoly n p = zⁿ conj (p (1 / conj z))` when `p.natDegree ≤ n`. -/
noncomputable def reversedPoly (n : ℕ) (p : ℂ[X]) : ℂ[X] :=
  (p.map (starRingEnd ℂ)).reflect n

theorem reversedPoly_def (n : ℕ) (p : ℂ[X]) :
    reversedPoly n p = (p.map (starRingEnd ℂ)).reflect n := (rfl)

@[simp]
theorem coeff_reversedPoly (n : ℕ) (p : ℂ[X]) (i : ℕ) :
    (reversedPoly n p).coeff i = conj (p.coeff (revAt n i)) := by
  rw [reversedPoly_def, coeff_reflect, coeff_map]

/-- The constant coefficient of `reversedPoly n p` is the conjugate of the coefficient of `Xⁿ`
in `p`. -/
theorem coeff_zero_reversedPoly (n : ℕ) (p : ℂ[X]) :
    (reversedPoly n p).coeff 0 = conj (p.coeff n) := by
  rw [coeff_reversedPoly, revAt_zero]

@[simp]
theorem reversedPoly_zero (n : ℕ) : reversedPoly n 0 = 0 := by
  simp [reversedPoly_def]

@[simp]
theorem reversedPoly_add (n : ℕ) (p q : ℂ[X]) :
    reversedPoly n (p + q) = reversedPoly n p + reversedPoly n q := by
  simp [reversedPoly_def]

@[simp]
theorem reversedPoly_sub (n : ℕ) (p q : ℂ[X]) :
    reversedPoly n (p - q) = reversedPoly n p - reversedPoly n q := by
  simp [reversedPoly_def]

@[simp]
theorem reversedPoly_neg (n : ℕ) (p : ℂ[X]) : reversedPoly n (-p) = -reversedPoly n p := by
  simp [reversedPoly_def]

@[simp]
theorem reversedPoly_C_mul (n : ℕ) (c : ℂ) (p : ℂ[X]) :
    reversedPoly n (C c * p) = C (conj c) * reversedPoly n p := by
  simp [reversedPoly_def]

/-- The reversal of degree `n` maps a constant `c` to `conj c * Xⁿ`. -/
@[simp]
theorem reversedPoly_C (n : ℕ) (c : ℂ) : reversedPoly n (C c) = C (conj c) * X ^ n := by
  simp [reversedPoly_def, reflect_C]

/-- The reversal of degree `n` maps `1` to `Xⁿ`. -/
@[simp]
theorem reversedPoly_one (n : ℕ) : reversedPoly n 1 = X ^ n := by
  simp [reversedPoly_def]

/-- The reversal of degree `n` maps `Xᵏ` to `Xⁿ⁻ᵏ` for `k ≤ n`. -/
@[simp]
theorem reversedPoly_X_pow {n k : ℕ} (hk : k ≤ n) : reversedPoly n (X ^ k) = X ^ (n - k) := by
  simp [reversedPoly_def, revAt_le hk]

/-- The reversal of degree `n + 1` maps `X` to `Xⁿ`. -/
@[simp]
theorem reversedPoly_X (n : ℕ) : reversedPoly (n + 1) X = X ^ n := by
  simpa using reversedPoly_X_pow (n := n + 1) (Nat.le_add_left 1 n)

/-- The reversal of a fixed degree is an involution. -/
@[simp]
theorem reversedPoly_reversedPoly (n : ℕ) (p : ℂ[X]) :
    reversedPoly n (reversedPoly n p) = p := by
  ext i
  simp [revAt_invol]

theorem natDegree_reversedPoly_le {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    (reversedPoly n p).natDegree ≤ n :=
  natDegree_reflect_le.trans (max_le le_rfl (by rwa [natDegree_map]))

/-- Raising the degree index by one absorbs a factor `X`. -/
theorem reversedPoly_succ_X_mul {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    reversedPoly (n + 1) (X * p) = reversedPoly n p := by
  rw [reversedPoly_def, reversedPoly_def, Polynomial.map_mul, map_X, add_comm,
    reflect_mul X _ natDegree_X_le (by rwa [natDegree_map]), reflect_one_X, one_mul]

/-- Reversing at degree `n + 1` a polynomial reversed at degree `n` gives back `X * p`. -/
theorem reversedPoly_succ_reversedPoly {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    reversedPoly (n + 1) (reversedPoly n p) = X * p := by
  rw [← reversedPoly_succ_X_mul hp, reversedPoly_reversedPoly]

/-- For `p.natDegree ≤ n` and `x ≠ 0`, `reversedPoly n p` takes the value
`x ^ n * conj (p ((conj x)⁻¹))` at `x`. -/
theorem eval_reversedPoly_of_ne_zero {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) {x : ℂ}
    (hx : x ≠ 0) : (reversedPoly n p).eval x = x ^ n * conj (p.eval (conj x)⁻¹) := by
  rw [reversedPoly_def, eval_reflect_map_conj hp hx]

/-- If all zeros of `p` lie in the open unit disc, then `reversedPoly p.natDegree p` has no zero in
the closed unit disc: the zeros are reflected in the unit circle. -/
theorem eval_reversedPoly_natDegree_ne_zero {p : ℂ[X]} (hp : ∀ z, p.IsRoot z → ‖z‖ < 1) {w : ℂ}
    (hw : ‖w‖ ≤ 1) : (reversedPoly p.natDegree p).eval w ≠ 0 := by
  rcases eq_or_ne w 0 with rfl | hw0
  · have hp0 : p ≠ 0 := by
      rintro rfl
      simpa using hp 1 (by simp)
    rw [← coeff_zero_eq_eval_zero, coeff_zero_reversedPoly, coeff_natDegree]
    simpa using hp0
  · rw [eval_reversedPoly_of_ne_zero le_rfl hw0]
    refine mul_ne_zero (pow_ne_zero _ hw0) ((_root_.map_ne_zero _).2 fun h ↦ ?_)
    have h1 := hp _ (IsRoot.def.2 h)
    rw [norm_inv, Complex.norm_conj] at h1
    exact h1.not_ge ((one_le_inv₀ (norm_pos_iff.2 hw0)).2 hw)

/-- A polynomial `p` with all zeros in the open unit disc is coprime to its reversed polynomial
`reversedPoly p.natDegree p`, whose zeros lie outside the closed disc. -/
theorem isCoprime_reversedPoly_natDegree {p : ℂ[X]} (hp : ∀ z, p.IsRoot z → ‖z‖ < 1) :
    IsCoprime p (reversedPoly p.natDegree p) := by
  refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).2 fun z ↦ ?_
  simp only [coe_aeval_eq_eval]
  exact or_iff_not_imp_left.2 fun hz ↦
    eval_reversedPoly_natDegree_ne_zero hp (hp z (IsRoot.def.2 (not_not.1 hz))).le

variable {ι : Type*}

/-- For `z ≠ 0`, the conjugate reflection of `∏ i ∈ s, (z - x i)` is
`∏ i ∈ s, (1 - conj (x i) * z)`: scaling the conjugate of `∏ i ∈ s, ((conj z)⁻¹ - x i)` by
`z ^ #s` gives the latter product. -/
theorem pow_card_mul_conj_prod_inv_conj_sub {z : ℂ} (hz : z ≠ 0) (s : Finset ι) (x : ι → ℂ) :
    z ^ s.card * conj (∏ i ∈ s, ((conj z)⁻¹ - x i)) = ∏ i ∈ s, (1 - conj (x i) * z) := by
  rw [map_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_sub, map_inv₀, Complex.conj_conj]
  field_simp

/-- For `z ≠ 0`, the conjugate reflection of `∏ i ∈ s, (1 - conj (x i) * z)` is
`∏ i ∈ s, (z - x i)`: scaling the conjugate of `∏ i ∈ s, (1 - conj (x i) * (conj z)⁻¹)` by
`z ^ #s` gives the latter product. -/
theorem pow_card_mul_conj_prod_one_sub_conj_mul_inv_conj {z : ℂ} (hz : z ≠ 0) (s : Finset ι)
    (x : ι → ℂ) :
    z ^ s.card * conj (∏ i ∈ s, (1 - conj (x i) * (conj z)⁻¹)) = ∏ i ∈ s, (z - x i) := by
  rw [map_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_sub, map_mul, map_inv₀, Complex.conj_conj, Complex.conj_conj, map_one]
  field_simp

end TauCeti
