/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.Algebra.MvPolynomial.Laurent.InitialForm
public import TauCeti.Algebra.MvPolynomial.Laurent.RationalCurve
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.RingTheory.HahnSeries.Inverse
import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# Families of Laurent polynomials with a zero escaping to infinity

Let `k` be a field, `ν : K → ℤ` a weight vector and `a`, `b` two points of the torus. The rational
curve `TauCeti.LaurentRing.degenerationCurve ν a b`, with coordinates `t ^ νᵢ (aᵢ + (bᵢ - aᵢ) t)`,
passes through `b` at `t = 1`. At `t = 0` its `i`-th coordinate has order `νᵢ` and leading
coefficient `aᵢ`, so for `ν ≠ 0` the curve leaves the torus there.

Suppose that the initial form of `f` for `ν` vanishes at `a`, and that `g` vanishes at `b`. Then `f`
and `g` are the members at `t = 0` and `t = 1` of a family `h`, a Laurent polynomial with
coefficients in `k[t]` and exponents among those of `f` and `g`, such that `h` vanishes along the
curve (`TauCeti.LaurentRing.exists_aeval_degenerationCurve_eq_zero`).

The curve does not depend on `f` and `g`, so the statement applies to all equations of a system at
once. If the initial system of `f₁, …, fₙ` for some `ν ≠ 0` has a common zero `a` on the torus, and
`g₁, …, gₙ` has a common zero `b`, then the system `f` is the member at `t = 0` of a family that has
a common zero moving along the curve, equal to `b` at `t = 1` and lost to infinity at `t = 0`. This
is how Bernstein shows that such a system `f` has fewer isolated zeros on the torus than the mixed
volume of its Newton polytopes, if that is not zero.

## Main definitions

* `TauCeti.LaurentRing.degenerationCurve`: the curve `t ↦ (t ^ νᵢ (aᵢ + (bᵢ - aᵢ) t))ᵢ`.

## Main results

* `TauCeti.LaurentRing.order_degenerationCurve`, `TauCeti.LaurentRing.eval_one_degenerationCurve`:
  the order at `0` and the value at `1` of the coordinates of the curve.
* `TauCeti.LaurentRing.eval_zero_aeval_degenerationCurve`: the restriction of `f` to the curve
  begins at `t = 0` with the value at `a` of the initial form of `f` for `ν`.
* `TauCeti.LaurentRing.exists_aeval_degenerationCurve_eq_zero`: the family joining `f` to `g`.

## Implementation notes

Mondal takes the family `t ^ (-m) (f(c(t)) g - g(c(t)) f)`, with `c` the curve and `m` the least
weight of an exponent of `f`. Its member at `t = 0` is a nonzero multiple of `f`, and its member at
`t = 1` a nonzero multiple of `g`, only if the initial form of `g` does not vanish at `a` and `f`
does not vanish at `b`, so he first moves `g` and `b` into general position. Here the family
`(1 - t) f + t g` is corrected instead by a multiple of one monomial of least weight, and no such
condition is needed.

## References

* D. N. Bernstein, *The number of roots of a system of equations*, Funct. Anal. Appl. 9 (1975),
  183–185.
* P. Mondal, *How many zeroes? Counting the number of solutions of systems of polynomials via
  geometry at infinity*, CMS/CAIMS Books in Mathematics 2, Springer, 2021 (arXiv:1806.05346v1),
  §3.4.4, equations (11) and (12).
-/

public section

open AddMonoidAlgebra Polynomial TauCeti.RationalSpecialization

open scoped LaurentSeries _root_.RatFunc

namespace TauCeti.LaurentRing

variable {k K : Type*} [Field k]

section Curve

variable (ν : K → ℤ) (a b : K → kˣ)

/-- The polynomial `a + (b - a) t` is nonzero for `a ≠ 0`. -/
private theorem C_add_C_mul_X_ne_zero (a b : kˣ) :
    (C (a : k) + C (b - a : k) * Polynomial.X : k[X]) ≠ 0 :=
  fun h ↦ a.ne_zero (by simpa using congrArg (eval 0) h)

/-- The rational curve in the torus with coordinates `t ^ νᵢ (aᵢ + (bᵢ - aᵢ) t)`, for a weight
vector `ν` and points `a`, `b` of the torus. At `t = 1` it passes through `b`, and at `t = 0` its
coordinates have orders `νᵢ` and leading coefficients `aᵢ`. (Mondal, equation (11).) -/
noncomputable def degenerationCurve (i : K) : (RatFunc k)ˣ :=
  Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ ν i *
    Units.mk0 (algebraMap k[X] (RatFunc k) (C (a i : k) + C (b i - a i : k) * Polynomial.X))
      (RatFunc.algebraMap_ne_zero (C_add_C_mul_X_ne_zero _ _))

/-- The formula for the coordinates of the curve. -/
theorem val_degenerationCurve (i : K) :
    (degenerationCurve ν a b i : RatFunc k) =
      RatFunc.X ^ ν i *
        algebraMap k[X] (RatFunc k) (C (a i : k) + C (b i - a i : k) * Polynomial.X) := by
  simp [degenerationCurve]

/-- The `i`-th coordinate of the curve has order `ν i` at `0`. -/
@[simp]
theorem order_degenerationCurve (i : K) :
    ((degenerationCurve ν a b i : RatFunc k) : k⸨X⸩).order = ν i := by
  have hX : ((RatFunc.X : RatFunc k) : k⸨X⸩) ≠ 0 :=
    (_root_.map_ne_zero (algebraMap (RatFunc k) k⸨X⸩)).2 RatFunc.X_ne_zero
  have hp := RatFunc.algebraMap_ne_zero (C_add_C_mul_X_ne_zero (a i) (b i))
  rw [val_degenerationCurve, map_mul, map_zpow₀, HahnSeries.order_mul (zpow_ne_zero _ hX)
    ((_root_.map_ne_zero (algebraMap (RatFunc k) k⸨X⸩)).2 hp), HahnSeries.order_zpow, RatFunc.coe_X,
    HahnSeries.order_single one_ne_zero, ← RatFunc.coePolynomial_eq_algebraMap, ← RatFunc.coe_coe,
    PowerSeries.order_coe, PowerSeries.order_zero_of_isUnit]
  · simp
  · simp [PowerSeries.isUnit_iff_constantCoeff]

/-- The curve with weight `0` passes through `a` at the parameter `0`. -/
private theorem eval_zero_degenerationCurve_zero (i : K) :
    RatFunc.eval (RingHom.id k) 0 (degenerationCurve 0 a b i) = a i := by
  simp only [val_degenerationCurve, Pi.zero_apply, zpow_zero, one_mul, RatFunc.eval_algebraMap]
  simp

/-- The curve passes through `b` at the parameter `1`. -/
@[simp]
theorem eval_one_degenerationCurve (i : K) :
    RatFunc.eval (RingHom.id k) 1 (degenerationCurve ν a b i) = b i := by
  rw [val_degenerationCurve, eval_zpow_mul_of_eval_ne_zero (by simp), RatFunc.eval_algebraMap]
  simp

/-- A monomial on the curve: the power of `t` given by its weight, times the monomial on the curve
for the weight `0`. -/
private theorem aeval_degenerationCurve_single (α : K →₀ ℤ) (r : k) :
    aeval (degenerationCurve ν a b) (single α r) =
      RatFunc.X ^ Finsupp.weight ν α * aeval (degenerationCurve 0 a b) (single α r) := by
  have hpow (u : (RatFunc k)ˣ) :
      (α.prod fun i n ↦ (u ^ ν i) ^ n) = u ^ Finsupp.weight ν α := by
    simp only [Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, ← zpow_mul, smul_eq_mul,
      Finset.prod_zpow_eq_zpow_sum, mul_comm (ν _)]
  simp only [aeval_single, degenerationCurve, mul_zpow, Finsupp.prod_mul, hpow, Units.val_mul,
    Units.val_zpow_eq_zpow_val, Units.val_mk0, mul_smul_comm]
  simp [Finsupp.prod]

/-- If `m` is the least weight of an exponent of `f`, the function `t ^ (-m) f(c(t))` lifts to the
functions regular at `0`, and the value of the lift at `0` is `(in_ν f)(a)`. -/
private theorem exists_regularEval_eq_aeval_initialForm (f : LaurentRing k K) :
    ∃ r : regularSubring (0 : k),
      (r : RatFunc k) =
        RatFunc.X ^ (-minWeight ν f.coeff.support) * aeval (degenerationCurve ν a b) f ∧
      regularEval 0 r = aeval a (initialForm ν f) := by
  have ha := eval_zero_degenerationCurve_zero a b
  let r (α : K →₀ ℤ) : regularSubring (0 : k) :=
    ⟨aeval (degenerationCurve 0 a b) (single α (f.coeff α)),
      aeval_mem_regularSubring (fun i ↦ ha i ▸ (a i).ne_zero) _⟩
  have hr (α : K →₀ ℤ) : regularEval 0 (r α) = aeval a (single α (f.coeff α)) := by
    rw [regularEval_apply, eval_aeval_ratFunc ha]
  have hX : (RatFunc.X : RatFunc k) ∈ regularSubring (0 : k) := by simp
  set m := minWeight ν f.coeff.support
  refine ⟨∑ α ∈ f.coeff.support, ⟨RatFunc.X, hX⟩ ^ (Finsupp.weight ν α - m).toNat * r α, ?_, ?_⟩
  · conv_rhs => rw [← sum_coeff_single f, Finsupp.sum, map_sum, Finset.mul_sum]
    rw [AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hm : 0 ≤ Finsupp.weight ν α - m := sub_nonneg.2 (minWeight_le hα)
    rw [aeval_degenerationCurve_single, ← mul_assoc, ← zpow_add₀ RatFunc.X_ne_zero,
      neg_add_eq_sub, Subring.coe_mul, Subring.coe_pow, ← zpow_natCast, Int.toNat_of_nonneg hm]
  · have hsum : initialForm ν f =
        ∑ α ∈ f.coeff.support, single α ((initialForm ν f).coeff α) := by
      conv_lhs => rw [← sum_coeff_single (initialForm ν f)]
      exact Finsupp.sum_of_support_subset _ support_initialForm_subset _ (by simp)
    rw [hsum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [map_mul, map_pow, hr, regularEval_apply, RatFunc.eval_X]
    obtain h | h := (minWeight_le (ν := ν) hα).eq_or_lt
    · rw [coeff_initialForm_of_forall_le fun β hβ ↦ h ▸ minWeight_le hβ, ← h]
      simp [m]
    · obtain ⟨β, hβ, hβm⟩ := exists_weight_eq_minWeight ν ⟨α, hα⟩
      rw [coeff_initialForm_eq_zero_of_lt hβ (hβm ▸ h), zero_pow (by omega)]
      simp

/-- On the curve with weight `ν` at `0`, a Laurent polynomial `f` has order at least the least
weight of its exponents. -/
theorem X_zpow_mul_aeval_degenerationCurve_mem_regularSubring (f : LaurentRing k K) :
    RatFunc.X ^ (-minWeight ν f.coeff.support) * aeval (degenerationCurve ν a b) f ∈
      regularSubring (0 : k) := by
  obtain ⟨r, hr, -⟩ := exists_regularEval_eq_aeval_initialForm ν a b f
  exact hr ▸ r.property

/-- **The initial form on the curve.** If `c` is the curve with weight `ν` and leading coefficients
`a` at `0`, and `m` is the least weight of an exponent of `f`, then the value of `t ^ (-m) f(c(t))`
at `t = 0` is the value at `a` of the initial form of `f` for `ν`. -/
theorem eval_zero_aeval_degenerationCurve (f : LaurentRing k K) :
    RatFunc.eval (RingHom.id k) 0
        (RatFunc.X ^ (-minWeight ν f.coeff.support) * aeval (degenerationCurve ν a b) f) =
      aeval a (initialForm ν f) := by
  obtain ⟨r, hr, hr'⟩ := exists_regularEval_eq_aeval_initialForm ν a b f
  rw [← hr, ← regularEval_apply, hr']

end Curve

/-! ### The family -/

/-- The restriction of a Laurent polynomial to a rational curve does not change if its coefficients
are viewed as constant polynomials. -/
private theorem aeval_mapAlgHom_ofId (c : K → (RatFunc k)ˣ) (f : LaurentRing k K) :
    aeval c (mapAlgHom (K →₀ ℤ) (Algebra.ofId k k[X]) f) = aeval c f :=
  DFunLike.congr_fun (aeval_unique (((aeval (R := k[X]) c).restrictScalars k).comp
    (mapAlgHom (K →₀ ℤ) (Algebra.ofId k k[X]))) c fun i ↦ by simp [X_def]) f

/-- If `m` is at most the weight of every exponent of `f`, then `t ^ (-m) f(c(t))` is regular at
`t = 0`, and it vanishes there if the initial form of `f` vanishes at `a`. -/
private theorem X_zpow_mul_aeval_degenerationCurve_of_le {ν : K → ℤ} {a : K → kˣ} (b : K → kˣ)
    {f : LaurentRing k K} {m : ℤ} (hm : ∀ α ∈ f.coeff.support, m ≤ Finsupp.weight ν α) :
    RatFunc.X ^ (-m) * aeval (degenerationCurve ν a b) f ∈ regularSubring (0 : k) ∧
      (aeval a (initialForm ν f) = 0 → RatFunc.eval (RingHom.id k) 0
        (RatFunc.X ^ (-m) * aeval (degenerationCurve ν a b) f) = 0) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have hle : m ≤ minWeight ν f.coeff.support :=
    (Finset.Nonempty.le_minWeight_iff (by simpa [Finsupp.support_nonempty_iff] using hf)).2 hm
  obtain ⟨r, hr, hr'⟩ := exists_regularEval_eq_aeval_initialForm ν a b f
  have hX : (RatFunc.X : RatFunc k) ∈ regularSubring (0 : k) := by simp
  let s : regularSubring (0 : k) := ⟨RatFunc.X, hX⟩ ^ (minWeight ν f.coeff.support - m).toNat * r
  have hs : (s : RatFunc k) = RatFunc.X ^ (-m) * aeval (degenerationCurve ν a b) f := by
    rw [Subring.coe_mul, Subring.coe_pow, hr, ← zpow_natCast,
      Int.toNat_of_nonneg (sub_nonneg.2 hle), ← mul_assoc, ← zpow_add₀ RatFunc.X_ne_zero]
    congr 2
    ring
  refine ⟨hs ▸ s.property, fun h ↦ ?_⟩
  rw [← hs, ← regularEval_apply, map_mul, hr', h, mul_zero]

/-- If `F` and `G` are regular at `ε`, so is `(1 - t) F + t G`, with the expected value. -/
private theorem one_sub_X_mul_add_X_mul_mem_and_eval {ε : k} {F G : RatFunc k}
    (hF : F ∈ regularSubring ε) (hG : G ∈ regularSubring ε) :
    (1 - RatFunc.X) * F + RatFunc.X * G ∈ regularSubring ε ∧
      RatFunc.eval (RingHom.id k) ε ((1 - RatFunc.X) * F + RatFunc.X * G) =
        (1 - ε) * RatFunc.eval (RingHom.id k) ε F + ε * RatFunc.eval (RingHom.id k) ε G := by
  have hX : RatFunc.X ∈ regularSubring ε := by simp
  refine ⟨add_mem (mul_mem (sub_mem (one_mem _) hX) hF) (mul_mem hX hG), ?_⟩
  have h : regularEval ε ((1 - ⟨_, hX⟩) * ⟨F, hF⟩ + ⟨_, hX⟩ * ⟨G, hG⟩) =
      (1 - regularEval ε ⟨_, hX⟩) * regularEval ε ⟨F, hF⟩ +
        regularEval ε ⟨_, hX⟩ * regularEval ε ⟨G, hG⟩ := by
    rw [map_add, map_mul, map_mul, map_sub, map_one]
  simpa only [regularEval_apply, RatFunc.eval_X, Subring.coe_add, Subring.coe_mul,
    AddSubgroupClass.coe_sub, Subring.coe_one] using h

/-- If the initial form of `f` vanishes at `a`, the quotient of `(1 - t) f + t g` by a monomial
`x ^ γ` of least weight, restricted to the curve, is regular at `t = 0` and vanishes there. -/
private theorem div_aeval_degenerationCurve_single_zero {ν : K → ℤ} {a : K → kˣ} (b : K → kˣ)
    {f g : LaurentRing k K} (hf : aeval a (initialForm ν f) = 0) {γ : K →₀ ℤ}
    (hγf : ∀ α ∈ f.coeff.support, Finsupp.weight ν γ ≤ Finsupp.weight ν α)
    (hγg : ∀ α ∈ g.coeff.support, Finsupp.weight ν γ ≤ Finsupp.weight ν α) :
    ((1 - RatFunc.X) * aeval (degenerationCurve ν a b) f +
        RatFunc.X * aeval (degenerationCurve ν a b) g) /
          aeval (degenerationCurve ν a b) (single γ (1 : k)) ∈ regularSubring (0 : k) ∧
      RatFunc.eval (RingHom.id k) 0 (((1 - RatFunc.X) * aeval (degenerationCurve ν a b) f +
        RatFunc.X * aeval (degenerationCurve ν a b) g) /
          aeval (degenerationCurve ν a b) (single γ (1 : k))) = 0 := by
  set c := degenerationCurve ν a b
  set m := Finsupp.weight ν γ
  obtain ⟨hF, hF₀⟩ := X_zpow_mul_aeval_degenerationCurve_of_le (a := a) b hγf
  obtain ⟨hG, -⟩ := X_zpow_mul_aeval_degenerationCurve_of_le (a := a) b hγg
  obtain ⟨hmem, heval⟩ := one_sub_X_mul_add_X_mul_mem_and_eval hF hG
  have hW : RatFunc.eval (RingHom.id k) 0 (RatFunc.X ^ (-m) * aeval c (single γ (1 : k))) ≠ 0 := by
    have h := eval_zero_aeval_degenerationCurve ν a b (single γ (1 : k))
    rw [coeff_single, Finsupp.support_single _ one_ne_zero, minWeight_singleton,
      initialForm_single] at h
    rw [h, Ne, aeval_single_eq_zero_iff]
    simp
  have hr : ((1 - RatFunc.X) * aeval c f + RatFunc.X * aeval c g) / aeval c (single γ (1 : k)) =
      ((1 - RatFunc.X) * (RatFunc.X ^ (-m) * aeval c f) +
        RatFunc.X * (RatFunc.X ^ (-m) * aeval c g)) /
          (RatFunc.X ^ (-m) * aeval c (single γ (1 : k))) := by
    rw [← mul_div_mul_left _ _ (zpow_ne_zero (-m) (RatFunc.X_ne_zero (K := k)))]
    ring
  rw [hr]
  refine ⟨div_mem_regularSubring hmem hW, ?_⟩
  rw [eval_div_of_eval_ne_zero hW, heval, hF₀ hf, mul_zero, zero_mul, zero_add, zero_div]

/-- If `g` vanishes at `b`, the quotient of `(1 - t) f + t g` by a monomial, restricted to the
curve, is regular at `t = 1` and vanishes there. -/
private theorem div_aeval_degenerationCurve_single_one (ν : K → ℤ) (a : K → kˣ) {b : K → kˣ}
    (f : LaurentRing k K) {g : LaurentRing k K} (hg : aeval b g = 0) (γ : K →₀ ℤ) :
    ((1 - RatFunc.X) * aeval (degenerationCurve ν a b) f +
        RatFunc.X * aeval (degenerationCurve ν a b) g) /
          aeval (degenerationCurve ν a b) (single γ (1 : k)) ∈ regularSubring (1 : k) ∧
      RatFunc.eval (RingHom.id k) 1 (((1 - RatFunc.X) * aeval (degenerationCurve ν a b) f +
        RatFunc.X * aeval (degenerationCurve ν a b) g) /
          aeval (degenerationCurve ν a b) (single γ (1 : k))) = 0 := by
  have hb := eval_one_degenerationCurve ν a b
  have hreg (p : LaurentRing k K) : aeval (degenerationCurve ν a b) p ∈ regularSubring (1 : k) :=
    aeval_mem_regularSubring (fun i ↦ hb i ▸ (b i).ne_zero) p
  obtain ⟨hmem, heval⟩ := one_sub_X_mul_add_X_mul_mem_and_eval (hreg f) (hreg g)
  have hW : RatFunc.eval (RingHom.id k) 1
      (aeval (degenerationCurve ν a b) (single γ (1 : k))) ≠ 0 := by
    rw [eval_aeval_ratFunc hb, Ne, aeval_single_eq_zero_iff]
    simp
  refine ⟨div_mem_regularSubring hmem hW, ?_⟩
  rw [eval_div_of_eval_ne_zero hW, heval, eval_aeval_ratFunc hb g, hg, sub_self, zero_mul, mul_zero,
    zero_add, zero_div]

/-- **A family with a zero escaping to infinity.** Let `f` and `g` be Laurent polynomials over a
field `k`, such that the initial form of `f` for the weight vector `ν` vanishes at the point `a` of
the torus, and `g` vanishes at the point `b`. Then there is a family `h`, a Laurent polynomial with
coefficients in `k[t]` and exponents among those of `f` and `g`, which specializes to `f` at `t = 0`
and to `g` at `t = 1`, and which vanishes along the curve `t ↦ (t ^ νᵢ (aᵢ + (bᵢ - aᵢ) t))ᵢ` that
passes through `b` at `t = 1` and has order `ν` at `t = 0`. (Compare Mondal, equation (12).) -/
theorem exists_aeval_degenerationCurve_eq_zero {ν : K → ℤ} {a b : K → kˣ} {f g : LaurentRing k K}
    (hf : aeval a (initialForm ν f) = 0) (hg : aeval b g = 0) :
    ∃ h : LaurentRing k[X] K,
      (h.coeff.support : Set (K →₀ ℤ)) ⊆ f.coeff.support ∪ g.coeff.support ∧
      mapAlgHom (K →₀ ℤ) (Polynomial.aeval (R := k) 0) h = f ∧
      mapAlgHom (K →₀ ℤ) (Polynomial.aeval (R := k) 1) h = g ∧
      aeval (degenerationCurve ν a b) h = 0 := by
  classical
  rcases (f.coeff.support ∪ g.coeff.support).eq_empty_or_nonempty with hS | hS
  · obtain ⟨rfl, rfl⟩ : f = 0 ∧ g = 0 := by simpa [Finset.union_eq_empty] using hS
    exact ⟨0, by simp⟩
  -- `r` is the quotient of `(1 - t) f + t g` by a monomial `x ^ γ` of least weight on the curve
  obtain ⟨γ, hγ, hγm⟩ := exists_weight_eq_minWeight ν hS
  have hle {α : K →₀ ℤ} (hα : α ∈ f.coeff.support ∪ g.coeff.support) :
      Finsupp.weight ν γ ≤ Finsupp.weight ν α := hγm ▸ minWeight_le hα
  have h₀ := div_aeval_degenerationCurve_single_zero b hf
    (fun α hα ↦ hle (Finset.mem_union_left _ hα)) fun α hα ↦ hle (Finset.mem_union_right _ hα)
  have h₁ := div_aeval_degenerationCurve_single_one ν a f hg γ
  set c := degenerationCurve ν a b
  have hW : aeval c (single γ (1 : k)) ≠ 0 := by simp
  obtain ⟨r, hr⟩ : ∃ r, ((1 - RatFunc.X) * aeval c f + RatFunc.X * aeval c g) /
      aeval c (single γ (1 : k)) = r := ⟨_, rfl⟩
  rw [hr, mem_regularSubring_iff, RatFunc.eval_id_eq_div] at h₀ h₁
  obtain ⟨hd₀, hn₀⟩ := h₀
  obtain ⟨hd₁, hn₁⟩ := h₁
  rw [div_eq_zero_iff, or_iff_left hd₀] at hn₀
  rw [div_eq_zero_iff, or_iff_left hd₁] at hn₁
  -- `q` has the values at `0` and `1` inverse to those of the denominator of `r`
  let q : k[X] := C (r.denom.eval 0)⁻¹ +
    C ((r.denom.eval 1)⁻¹ - (r.denom.eval 0)⁻¹) * Polynomial.X
  have hq₀ : q.eval 0 * r.denom.eval 0 = 1 := by simp [q, hd₀]
  have hq₁ : q.eval 1 * r.denom.eval 1 = 1 := by simp [q, hd₁]
  let ι : LaurentRing k K →ₐ[k] LaurentRing k[X] K := mapAlgHom (K →₀ ℤ) (Algebra.ofId k k[X])
  refine ⟨(q * r.denom * (1 - Polynomial.X)) • ι f + (q * r.denom * Polynomial.X) • ι g -
    (q * r.num) • ι (single γ 1), fun α hα ↦ ?_, ?_, ?_, ?_⟩
  · by_contra h
    simp only [Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff, not_or, not_not] at h hα
    have hαγ : γ ≠ α := by
      rintro rfl
      simp [h.1, h.2] at hγ
    exact hα (by simp [ι, h.1, h.2, hαγ])
  · ext α
    simp [ι, Algebra.ofId_apply, Polynomial.coe_aeval_eq_eval, hn₀, hq₀]
  · ext α
    simp [ι, Algebra.ofId_apply, Polynomial.coe_aeval_eq_eval, hn₁, hq₁]
  · have hrn := RatFunc.num_div_denom r
    rw [div_eq_iff (RatFunc.algebraMap_ne_zero r.denom_ne_zero)] at hrn
    rw [div_eq_iff hW] at hr
    simp only [ι, map_sub, map_add, map_smul, aeval_mapAlgHom_ofId]
    simp only [Algebra.smul_def, map_mul, map_sub, map_one, RatFunc.algebraMap_X, hrn]
    linear_combination (algebraMap k[X] (RatFunc k) q * algebraMap k[X] (RatFunc k) r.denom) * hr

end TauCeti.LaurentRing
