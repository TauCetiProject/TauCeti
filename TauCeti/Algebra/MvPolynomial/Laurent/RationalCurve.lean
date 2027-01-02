/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Laurent.InitialForm
public import TauCeti.FieldTheory.RatFunc.Specialization
import TauCeti.Algebra.BigOperators.ZPow

/-!
# Laurent polynomials on rational curves in the torus

Let `k` be a field. A family `c : K → (RatFunc k)ˣ` of nonzero rational functions is a rational
curve in the torus, and `TauCeti.LaurentRing.aeval c f` is the restriction of a Laurent polynomial
`f` to it. If every coordinate `c i` has a nonzero value `x i` at `ε`, the curve has the point `x`
of the torus at `ε`. Then the restriction of `f` has no pole at `ε`
(`TauCeti.LaurentRing.aeval_mem_regularSubring`), and its value there is `f(x)`
(`TauCeti.LaurentRing.eval_aeval_ratFunc`).

Some condition on `c` at `ε` is needed, since the value of a rational function at a pole is `0` by
convention: for the curve `c = t` in one variable and `f = X⁻¹`, the restriction `t⁻¹` has a pole at
`0`.

A curve may also leave the torus at a parameter, say at `0`. Suppose that the `i`-th coordinate has
order `νᵢ` and leading coefficient `aᵢ` at `0`, in the sense that `t ^ (-νᵢ) cᵢ(t)` has the value
`aᵢ ≠ 0` there. If `m` is the least weight of an exponent of `f` for the weight vector `ν`, then
`t ^ (-m) f(c(t))` has no pole at `0` (`TauCeti.LaurentRing.X_zpow_mul_aeval_mem_regularSubring`),
and its value there is the value at `a` of the initial form of `f` for `ν`
(`TauCeti.LaurentRing.eval_zero_X_zpow_mul_aeval`).
-/

public section

open AddMonoidAlgebra TauCeti.RationalSpecialization

namespace TauCeti.LaurentRing

variable {k K : Type*} [Field k] {c : K → (RatFunc k)ˣ} {ε : k} {x : K → kˣ}

/-- If the coordinates of a rational curve in the torus have nonzero values at `ε`, the restriction
of a Laurent polynomial to the curve lifts to the functions regular at `ε`, and the value of the
lift is the value of the Laurent polynomial at the point of the curve. -/
private theorem exists_regularEval_eq_aeval (h : ∀ i, RatFunc.eval (RingHom.id k) ε (c i) = x i)
    (f : LaurentRing k K) :
    ∃ r : regularSubring ε, (r : RatFunc k) = aeval c f ∧ regularEval ε r = aeval x f := by
  have hne (i : K) : RatFunc.eval (RingHom.id k) ε (c i) ≠ 0 := h i ▸ (x i).ne_zero
  have hu (i : K) : IsUnit (⟨c i, mem_regularSubring_of_eval_ne_zero (hne i)⟩ : regularSubring ε) :=
    isUnit_iff_regularEval_ne_zero.2 (by simpa using hne i)
  let evalHom : regularSubring ε →ₐ[k] k :=
    { regularEval ε with commutes' := fun a ↦ by simp }
  have hcoe := aeval_unique ((IsScalarTower.toAlgHom k (regularSubring ε) (RatFunc k)).comp
    (aeval fun i ↦ (hu i).unit)) c fun i ↦ by simp [Algebra.algebraMap_ofSubring]
  have heval := aeval_unique (evalHom.comp (aeval fun i ↦ (hu i).unit)) x fun i ↦ by
    simpa [evalHom] using h i
  exact ⟨aeval (fun i ↦ (hu i).unit) f, DFunLike.congr_fun hcoe f, DFunLike.congr_fun heval f⟩

/-- If the coordinates of a rational curve in the torus have nonzero values at `ε`, the restriction
of a Laurent polynomial to the curve has no pole at `ε`. -/
theorem aeval_mem_regularSubring (h : ∀ i, RatFunc.eval (RingHom.id k) ε (c i) ≠ 0)
    (f : LaurentRing k K) : aeval c f ∈ regularSubring ε := by
  obtain ⟨r, hr, -⟩ := exists_regularEval_eq_aeval (x := fun i ↦ Units.mk0 _ (h i))
    (fun _ ↦ rfl) f
  exact hr ▸ r.property

/-- **Specialization on a rational curve.** If the coordinates of a rational curve in the torus have
the nonzero values `x i` at `ε`, the restriction of a Laurent polynomial `f` to the curve has the
value `f(x)` at `ε`. -/
theorem eval_aeval_ratFunc (h : ∀ i, RatFunc.eval (RingHom.id k) ε (c i) = x i)
    (f : LaurentRing k K) : RatFunc.eval (RingHom.id k) ε (aeval c f) = aeval x f := by
  obtain ⟨r, hr, hr'⟩ := exists_regularEval_eq_aeval h f
  rw [← hr, ← regularEval_apply, hr']

/-! ### Curves leaving the torus -/

variable {ν : K → ℤ} {a : K → kˣ}

/-- A monomial on a curve `c`: the power of `t` given by its weight for `ν`, times the monomial on
the curve with coordinates `t ^ (-νᵢ) cᵢ`. -/
private theorem aeval_single_eq_X_zpow_mul (ν : K → ℤ) (c : K → (RatFunc k)ˣ) (α : K →₀ ℤ) (r : k) :
    aeval c (single α r) = RatFunc.X ^ Finsupp.weight ν α *
      aeval (fun i ↦ Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ (-ν i) * c i) (single α r) := by
  have hpow (u : (RatFunc k)ˣ) :
      (α.prod fun i n ↦ (u ^ (-ν i)) ^ n) = u ^ (-Finsupp.weight ν α) := by
    simp only [Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, ← zpow_mul, smul_eq_mul,
      Finset.prod_zpow_eq_zpow_sum, mul_comm (-ν _), mul_neg, Finset.sum_neg_distrib]
  simp only [aeval_single, mul_zpow, Finsupp.prod_mul, hpow, Units.val_mul,
    Units.val_zpow_eq_zpow_val, Units.val_mk0, mul_smul_comm]
  rw [← mul_assoc, ← zpow_add₀ RatFunc.X_ne_zero, add_neg_cancel, zpow_zero, one_mul]

/-- If `t ^ (-νᵢ) cᵢ` has the value `aᵢ` at `0` and `m` is the least weight of an exponent of `f`,
the function `t ^ (-m) f(c(t))` lifts to the functions regular at `0`, and the value of the lift at
`0` is the value at `a` of the initial form of `f`. -/
private theorem exists_regularEval_eq_aeval_initialForm
    (h : ∀ i, RatFunc.eval (RingHom.id k) 0 (RatFunc.X ^ (-ν i) * (c i : RatFunc k)) = a i)
    (f : LaurentRing k K) :
    ∃ r : regularSubring (0 : k),
      (r : RatFunc k) = RatFunc.X ^ (-minWeight ν f.coeff.support) * aeval c f ∧
      regularEval 0 r = aeval a (initialForm ν f) := by
  choose r hr hr' using fun α : K →₀ ℤ ↦ exists_regularEval_eq_aeval
    (c := fun i ↦ Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ (-ν i) * c i) (ε := 0) (x := a)
    (fun i ↦ by simpa only [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0] using h i)
    (single α (f.coeff α))
  have hX : (RatFunc.X : RatFunc k) ∈ regularSubring (0 : k) := by simp
  set m := minWeight ν f.coeff.support
  refine ⟨∑ α ∈ f.coeff.support, ⟨RatFunc.X, hX⟩ ^ (Finsupp.weight ν α - m).toNat * r α, ?_, ?_⟩
  · conv_rhs => rw [← sum_coeff_single f, Finsupp.sum, map_sum, Finset.mul_sum]
    rw [AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hm : 0 ≤ Finsupp.weight ν α - m := sub_nonneg.2 (minWeight_le hα)
    rw [aeval_single_eq_X_zpow_mul ν, ← hr, ← mul_assoc, ← zpow_add₀ RatFunc.X_ne_zero,
      neg_add_eq_sub, Subring.coe_mul, Subring.coe_pow, ← zpow_natCast, Int.toNat_of_nonneg hm]
  · have hsum : initialForm ν f =
        ∑ α ∈ f.coeff.support, single α ((initialForm ν f).coeff α) := by
      conv_lhs => rw [← sum_coeff_single (initialForm ν f)]
      exact Finsupp.sum_of_support_subset _ support_initialForm_subset _ (by simp)
    rw [hsum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [map_mul, map_pow, hr', regularEval_apply, RatFunc.eval_X]
    obtain h | h := (minWeight_le (ν := ν) hα).eq_or_lt
    · rw [coeff_initialForm_of_forall_le fun β hβ ↦ h ▸ minWeight_le hβ, ← h]
      simp [m]
    · obtain ⟨β, hβ, hβm⟩ := exists_weight_eq_minWeight ν ⟨α, hα⟩
      rw [coeff_initialForm_eq_zero_of_lt hβ (hβm ▸ h), zero_pow (by omega)]
      simp

/-- If the coordinates of a rational curve in the torus have orders `νᵢ` at `0`, in the sense that
`t ^ (-νᵢ) cᵢ` has a nonzero value there, the restriction to the curve of a Laurent polynomial has
order at least the least weight of its exponents for `ν`. -/
theorem X_zpow_mul_aeval_mem_regularSubring
    (h : ∀ i, RatFunc.eval (RingHom.id k) 0 (RatFunc.X ^ (-ν i) * (c i : RatFunc k)) ≠ 0)
    (f : LaurentRing k K) :
    RatFunc.X ^ (-minWeight ν f.coeff.support) * aeval c f ∈ regularSubring (0 : k) := by
  obtain ⟨r, hr, -⟩ := exists_regularEval_eq_aeval_initialForm (a := fun i ↦ Units.mk0 _ (h i))
    (fun _ ↦ rfl) f
  exact hr ▸ r.property

/-- **The initial form on a rational curve.** Let the coordinates of a rational curve `c` in the
torus have orders `νᵢ` and leading coefficients `aᵢ` at `0`, in the sense that `t ^ (-νᵢ) cᵢ` has
the value `aᵢ` there. If `m` is the least weight of an exponent of `f`, the value of
`t ^ (-m) f(c(t))` at `t = 0` is the value at `a` of the initial form of `f` for `ν`. -/
theorem eval_zero_X_zpow_mul_aeval
    (h : ∀ i, RatFunc.eval (RingHom.id k) 0 (RatFunc.X ^ (-ν i) * (c i : RatFunc k)) = a i)
    (f : LaurentRing k K) :
    RatFunc.eval (RingHom.id k) 0 (RatFunc.X ^ (-minWeight ν f.coeff.support) * aeval c f) =
      aeval a (initialForm ν f) := by
  obtain ⟨r, hr, hr'⟩ := exists_regularEval_eq_aeval_initialForm h f
  rw [← hr, ← regularEval_apply, hr']

end TauCeti.LaurentRing
