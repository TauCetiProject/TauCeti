/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Differential.RatFunc.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Basic
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
public import TauCeti.FieldTheory.RatFunc.LeadingCoeff
import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.CoefficientField
import TauCeti.FieldTheory.RatFunc.Degree

/-!
# Residues of the canonical differential on `k(x)`

Let `η` be the canonical Weil differential of the rational function field `k(x)`, the
differential classically written `dx` (`TauCeti.ratFuncWeilDifferential`).  At every rational
place its local component is a residue of a Laurent expansion:

* at the place `P_a` of `x - a`, with the uniformizer `x - a`, `η_{P_a} (z) = res_{P_a, x - a} (z)`;
* at the place at infinity, with the uniformizer `x⁻¹`, `η_{P_∞} (z) = -res_{P_∞, x⁻¹} (x² z)`.

These are the two faces of `η_P (z) = res_P (z dx)`: `dx = d(x - a)`, while `dx = -x² d(x⁻¹)`.
This is the rational-function-field case of Stichtenoth's identification of local components
with residues, and the base case from which it is transported to a separable extension of
`k(x)` along the cotrace.

If `z` is regular at every finite place except the place `P_q` of an irreducible
polynomial `q`, then `η_{P_q} (z) = -η_{P_∞} (z)`. In particular, this applies to
`z = r / q^n`. The component at infinity vanishes when the degree of `z` is at most
`-2` and is minus its leading coefficient when the degree is `-1`. Consequently,
the component of `r / q^n` at `P_q` is zero if the numerator degree is at least
two below the denominator degree and is the quotient of the leading coefficients
if the numerator degree is one below.

Feeding the identification back into the abstract residue theorem gives the **residue theorem
for `k(x)`**: if every pole of `z` is a rational place, then
`∑_{a ∈ k} res_{P_a, x - a} (z) = res_{P_∞, x⁻¹} (x² z)`, the classical statement that the
residues of `z dx` over `ℙ¹(k)` sum to zero.  Over an algebraically closed field every place is
rational, and the hypothesis disappears.

## Main results

The declarations below are in the `TauCeti` namespace.

* `repartitionDualComponent_ratFuncWeilDifferential_infty`:
  `η_{P_∞} (z) = -res_{P_∞, x⁻¹} (x² z)`.
* `repartitionDualComponent_ratFuncWeilDifferential_infty_eq_zero_of_intDegree_le`
  gives vanishing at infinity for degree at most `-2`.
* `repartitionDualComponent_ratFuncWeilDifferential_infty_eq_neg_leadingCoeffHom_of_intDegree_eq`
  gives minus the leading coefficient at infinity for degree `-1`.
* `repartitionDualComponent_ratFuncWeilDifferential_adicOfIrreducible_eq_neg_infty`
  pairs the components at `P_q` and infinity when `z` is regular at all other places.
* `repartitionDualComponent_ratFuncWeilDifferential_adicOfIrreducible_div_pow_eq_neg_infty`
  specializes this identity to `r / q^n`.
* `repartitionDualComponent_ratFuncWeilDifferential_adicOfIrreducible_div_pow_eq_zero`
  gives vanishing at `P_q` when `r.natDegree + 2 ≤ n * q.natDegree`.
* `repartitionDualComponent_ratFuncWeilDifferential_adicOfIrreducible_div_pow_eq_leadingCoeff_div`
  gives `r.leadingCoeff / q.leadingCoeff ^ n` when `r.natDegree + 1 = n * q.natDegree`.
* `repartitionDualComponent_ratFuncWeilDifferential_adicOfIrreducible_X_sub_C`:
  `η_{P_a} (z) = res_{P_a, x - a} (z)`.
* `finsum_residue_adicOfIrreducible_X_sub_C`: the residue theorem for a rational
  function whose poles are rational places.
* `finsum_residue_adicOfIrreducible_X_sub_C_of_isAlgClosed`: the residue theorem for
  `k(x)` over an algebraically closed field.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Proposition 1.7.4, Theorem 4.3.2(d) and Corollary 4.3.3.
-/

public section

open Polynomial

namespace TauCeti

open Place

variable {k : Type*} [Field k]

/-! ### The local component at infinity -/

/-- **The local component of `dx` at infinity is a residue** (Stichtenoth, Theorem 4.3.2(d), for
`k(x)`): `η_{P_∞} (z) = -res_{P_∞, x⁻¹} (x² z)`, which is `res_{P_∞} (z dx)` since
`dx = -x² d(x⁻¹)`. -/
theorem repartitionDualComponent_ratFuncWeilDifferential_infty (z : RatFunc k) :
    repartitionDualComponent (ratFuncWeilDifferential k) (infty k) z =
      -(infty k).residue (degree_infty k) ord_infty_inv_X (RatFunc.X ^ 2 * z) := by
  have hX0 : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  -- `x²` lies in `𝔪_∞^(-2)`, so it carries `𝔪_∞^2` into the valuation ring.
  have hX2 : (RatFunc.X : RatFunc k) ^ 2 ∈ (infty k).filtration (-2) := by
    rw [mem_filtration_iff_le_ord _ (pow_ne_zero 2 hX0), ord_pow, ord_infty, RatFunc.intDegree_X]
    norm_num
  let g : RatFunc k →ₗ[k] k :=
    -((infty k).residue (degree_infty k) ord_infty_inv_X ∘ₗ
      LinearMap.mulLeft k (RatFunc.X ^ 2))
  -- Both sides are `k`-linear in `z`, vanish once `z` vanishes to high enough order at `P_∞`,
  -- and agree on the powers of `x⁻¹`, so they are equal by `Place.linearMap_ext_zpow`.
  refine LinearMap.congr_fun
    (?_ : repartitionDualComponent (ratFuncWeilDifferential k) (infty k) = g) z
  refine (infty k).linearMap_ext_zpow (degree_infty k) ord_infty_inv_X (m := 2)
    (fun w hw ↦ ?_) (fun j _ ↦ ?_)
  · -- Both sides vanish on `𝔪_∞^2`: the divisor of `η` is `-2 · P_∞`, and `x² w` is integral.
    have hint : RatFunc.X ^ 2 * w ∈ (infty k).integers := by
      simpa using (infty k).mul_mem_filtration hX2 hw
    rw [repartitionDualComponent_apply_eq_zero_of_le (isGreatest_ratFuncWeilDifferential k).1
      (infty k) (by simpa using hw)]
    simp [g, residue_eq_zero_of_mem_integers _ _ _ hint]
  · -- On `x⁻ʲ` both sides are `-1` for `j = 1` and `0` otherwise.
    have hpow : (RatFunc.X : RatFunc k) ^ 2 * (RatFunc.X⁻¹) ^ j = (RatFunc.X⁻¹) ^ (j - 2) := by
      rw [inv_zpow', inv_zpow', ← zpow_natCast, ← zpow_add₀ hX0]
      congr 1
      omega
    rw [inv_zpow', repartitionDualComponent_ratFuncWeilDifferential_zpow]
    simp only [g, LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, ← inv_zpow',
      hpow, residue_zpow_uniformizer]
    split_ifs <;> first | omega | simp

/-- A rational function of degree at most `-2` has no residue at infinity as a
coefficient of `dx`. -/
theorem repartitionDualComponent_ratFuncWeilDifferential_infty_eq_zero_of_intDegree_le
    {z : RatFunc k} (hz : z.intDegree ≤ -2) :
    repartitionDualComponent (ratFuncWeilDifferential k) (infty k) z = 0 := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  have hmem : (RatFunc.X ^ 2 * z : RatFunc k) ∈ (infty k).integers := by
    rw [mem_integers_iff_ord_nonneg, ord_infty, RatFunc.intDegree_mul
      (pow_ne_zero _ RatFunc.X_ne_zero) hz0, pow_two, RatFunc.intDegree_mul
      RatFunc.X_ne_zero RatFunc.X_ne_zero, RatFunc.intDegree_X]
    omega
  rw [repartitionDualComponent_ratFuncWeilDifferential_infty,
    residue_eq_zero_of_mem_integers _ _ _ hmem, neg_zero]

/-- At degree `-1`, the residue of `z dx` at infinity is minus the leading
coefficient of the rational function `z`. -/
theorem
    repartitionDualComponent_ratFuncWeilDifferential_infty_eq_neg_leadingCoeffHom_of_intDegree_eq
    {z : RatFunc k} (hz : z.intDegree = -1) :
    repartitionDualComponent (ratFuncWeilDifferential k) (infty k) z =
      -RatFunc.leadingCoeffHom z := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hdeg : (RatFunc.X * z).intDegree = 0 := by
    rw [RatFunc.intDegree_mul RatFunc.X_ne_zero hz0, RatFunc.intDegree_X, hz]
    norm_num
  have hmem : RatFunc.X * z ∈ (infty k).integers := by
    rw [mem_integers_iff_ord_nonneg, ord_infty, hdeg]
    simp
  let u : (infty k).integers := ⟨RatFunc.X * z, hmem⟩
  have hu : (u : RatFunc k) * (RatFunc.X⁻¹)⁻¹ = RatFunc.X ^ 2 * z := by
    simp only [u, inv_inv, pow_two]
    ring
  have := (infty k).isSeparable_residueField_of_degree_eq_one (degree_infty k)
  rw [repartitionDualComponent_ratFuncWeilDifferential_infty, neg_inj, ← hu]
  apply (algebraMap k (infty k).ResidueField).injective
  rw [← (infty k).residueResidueField_eq_algebraMap_residue
      ord_infty_inv_X (degree_infty k),
    (infty k).residueResidueField_mul_inv_uniformizer ord_infty_inv_X u,
    residue_infty_eq_algebraMap_leadingCoeff (x := u) hdeg]
  congr 1
  rw [← RatFunc.leadingCoeffHom_apply]
  simp [u]

/-! ### Finite places and polynomial fractions -/

/-- If a rational function is regular at all finite places except the place of `q`,
the local components of its differential at that place and infinity sum to zero. -/
theorem repartitionDualComponent_ratFuncWeilDifferential_adicOfIrreducible_eq_neg_infty
    {q : k[X]} (hq : Irreducible q) (z : RatFunc k)
    (hz : ∀ P : Place k (RatFunc k), P ≠ adicOfIrreducible hq → P ≠ infty k →
      z ∈ P.integers) :
    repartitionDualComponent (ratFuncWeilDifferential k) (adicOfIrreducible hq) z =
      -repartitionDualComponent (ratFuncWeilDifferential k) (infty k) z := by
  classical
  have hsum := finsum_repartitionDualComponent_eq_zero (IsFunctionField.ratFunc k)
    (ratFuncWeilDifferential_mem k) z
  rw [finsum_eq_sum_of_support_subset _ (s := {adicOfIrreducible hq, infty k}) (fun P hP ↦ by
    by_contra hmem
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hmem
    exact hP (repartitionDualComponent_ratFuncWeilDifferential_of_ne_infty hmem.2
      (hz P hmem.1 hmem.2))),
    Finset.sum_pair (adicOfIrreducible_ne_infty hq)] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

/-- A fraction with denominator a power of `q` has opposite local components
at the place of `q` and at infinity. -/
theorem repartitionDualComponent_ratFuncWeilDifferential_adicOfIrreducible_div_pow_eq_neg_infty
    {q : k[X]} (hq : Irreducible q) (r : k[X]) (n : ℕ) :
    repartitionDualComponent (ratFuncWeilDifferential k) (adicOfIrreducible hq)
        (algebraMap k[X] (RatFunc k) r / (algebraMap k[X] (RatFunc k) q) ^ n) =
      -repartitionDualComponent (ratFuncWeilDifferential k) (infty k)
        (algebraMap k[X] (RatFunc k) r / (algebraMap k[X] (RatFunc k) q) ^ n) :=
  repartitionDualComponent_ratFuncWeilDifferential_adicOfIrreducible_eq_neg_infty hq _
    (algebraMap_div_pow_mem_integers_of_ne hq r n)

/-- The residue of `r/q^n dx` at the place of an irreducible `q` is zero when
the numerator has degree at least two less than the denominator. -/
theorem repartitionDualComponent_ratFuncWeilDifferential_adicOfIrreducible_div_pow_eq_zero
    {q : k[X]} (hq : Irreducible q) {r : k[X]} {n : ℕ}
    (hdeg : r.natDegree + 2 ≤ n * q.natDegree) :
    repartitionDualComponent (ratFuncWeilDifferential k) (adicOfIrreducible hq)
      (algebraMap k[X] (RatFunc k) r / (algebraMap k[X] (RatFunc k) q) ^ n) = 0 := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  rw [repartitionDualComponent_ratFuncWeilDifferential_adicOfIrreducible_div_pow_eq_neg_infty,
    repartitionDualComponent_ratFuncWeilDifferential_infty_eq_zero_of_intDegree_le, neg_zero]
  rw [RatFunc.intDegree_algebraMap_div_pow hr hq.ne_zero]
  omega

/-- When the numerator has degree one less than the denominator, the residue at
the place of an irreducible `q` is the quotient of their leading coefficients. -/
theorem
    repartitionDualComponent_ratFuncWeilDifferential_adicOfIrreducible_div_pow_eq_leadingCoeff_div
    {q : k[X]} (hq : Irreducible q) {r : k[X]} {n : ℕ}
    (hdeg : r.natDegree + 1 = n * q.natDegree) :
    repartitionDualComponent (ratFuncWeilDifferential k) (adicOfIrreducible hq)
      (algebraMap k[X] (RatFunc k) r / (algebraMap k[X] (RatFunc k) q) ^ n) =
      r.leadingCoeff / q.leadingCoeff ^ n := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  rw [repartitionDualComponent_ratFuncWeilDifferential_adicOfIrreducible_div_pow_eq_neg_infty,
    repartitionDualComponent_ratFuncWeilDifferential_infty_eq_neg_leadingCoeffHom_of_intDegree_eq,
    neg_neg, ← map_pow, RatFunc.leadingCoeffHom_div_algebraMap, leadingCoeff_pow]
  rw [RatFunc.intDegree_algebraMap_div_pow hr hq.ne_zero]
  omega

/-- The local component of `dx` at `P_a` on the powers of `x - a`: `1` on `(x - a)⁻¹` and `0`
on every other power. -/
private theorem repartitionDualComponent_ratFuncWeilDifferential_X_sub_C_zpow (a : k) (n : ℤ) :
    repartitionDualComponent (ratFuncWeilDifferential k)
        (adicOfIrreducible (irreducible_X_sub_C a)) ((RatFunc.X - RatFunc.C a) ^ n) =
      if n = -1 then 1 else 0 := by
  classical
  set Pa := adicOfIrreducible (irreducible_X_sub_C a)
  have hPa : Pa ≠ infty k := adicOfIrreducible_ne_infty _
  rcases le_or_gt 0 n with hn | hn
  · -- A nonnegative power is integral at `P_a`.
    rw [ite_eq_right (by omega)]
    refine repartitionDualComponent_ratFuncWeilDifferential_of_ne_infty hPa ?_
    rw [mem_integers_iff_ord_nonneg, ord_zpow, ord_adicOfIrreducible_X_sub_C_self]
    simpa using hn
  -- Express the negative power as a fraction with numerator one.
  have hpow : (RatFunc.X - RatFunc.C a) ^ n =
      algebraMap k[X] (RatFunc k) (1 : k[X]) /
        (algebraMap k[X] (RatFunc k) (X - C a)) ^ n.natAbs := by
    have habs : n = -(n.natAbs : ℤ) := by omega
    rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
    simpa only [zpow_neg, zpow_natCast, map_one, one_div] using
      congrArg (fun j : ℤ ↦ (algebraMap k[X] (RatFunc k) (X - C a)) ^ j) habs
  rw [hpow]
  split_ifs with he
  · have hm : n.natAbs = 1 := by omega
    rw [hm,
      repartitionDualComponent_ratFuncWeilDifferential_adicOfIrreducible_div_pow_eq_leadingCoeff_div
      (irreducible_X_sub_C a) (by simp only [natDegree_one, natDegree_X_sub_C, one_mul, zero_add]),
      leadingCoeff_one, leadingCoeff_X_sub_C, one_pow, div_one]
  · exact repartitionDualComponent_ratFuncWeilDifferential_adicOfIrreducible_div_pow_eq_zero
      (irreducible_X_sub_C a) (by
        rw [natDegree_one, natDegree_X_sub_C, mul_one]
        omega)

/-- **The local component of `dx` at the place of `x - a` is a residue** (Stichtenoth,
Theorem 4.3.2(d), for `k(x)`): `η_{P_a} (z) = res_{P_a, x - a} (z)`, which is
`res_{P_a} (z dx)` since `dx = d(x - a)`. -/
theorem repartitionDualComponent_ratFuncWeilDifferential_adicOfIrreducible_X_sub_C (a : k)
    (z : RatFunc k) :
    repartitionDualComponent (ratFuncWeilDifferential k)
        (adicOfIrreducible (irreducible_X_sub_C a)) z =
      (adicOfIrreducible (irreducible_X_sub_C a)).residue (degree_adicOfIrreducible_X_sub_C a)
        (ord_adicOfIrreducible_X_sub_C_self a) z := by
  -- Both sides are `k`-linear in `z`, vanish on the functions integral at `P_a`, and agree on
  -- the powers of `x - a`, so they are equal by `Place.linearMap_ext_zpow`.
  refine LinearMap.congr_fun ?_ z
  refine (adicOfIrreducible (irreducible_X_sub_C a)).linearMap_ext_zpow
    (degree_adicOfIrreducible_X_sub_C a) (ord_adicOfIrreducible_X_sub_C_self a) (m := 0)
    (fun w hw ↦ ?_) (fun j _ ↦ ?_)
  · -- Both sides vanish on the functions integral at `P_a`.
    rw [mem_filtration_zero_iff] at hw
    rw [repartitionDualComponent_ratFuncWeilDifferential_of_ne_infty
      (adicOfIrreducible_ne_infty _) hw, residue_eq_zero_of_mem_integers _ _ _ hw]
  · rw [repartitionDualComponent_ratFuncWeilDifferential_X_sub_C_zpow, residue_zpow_uniformizer]

/-! ### The residue theorem -/

/-- **The residue theorem for `k(x)`** (Stichtenoth, Corollary 4.3.3, for `k(x)`): if every pole
of `z` is a rational place, then the residues of `z dx` over `ℙ¹(k)` sum to zero, in the form
`∑_{a ∈ k} res_{P_a, x - a} (z) = res_{P_∞, x⁻¹} (x² z)`.

The hypothesis is needed: over `ℚ`, `z = 2x / (x² - 2)` is integral at every place `P_a`, so the
left side vanishes, while `res_{P_∞, x⁻¹} (x² z) = 2`; the missing residue sits at the place of
`x² - 2`, which has degree two. -/
theorem finsum_residue_adicOfIrreducible_X_sub_C {z : RatFunc k}
    (hz : ∀ P : Place k (RatFunc k), P.degree ≠ 1 → z ∈ P.integers) :
    ∑ᶠ a : k, (adicOfIrreducible (irreducible_X_sub_C a)).residue
        (degree_adicOfIrreducible_X_sub_C a) (ord_adicOfIrreducible_X_sub_C_self a) z =
      (infty k).residue (degree_infty k) ord_infty_inv_X (RatFunc.X ^ 2 * z) := by
  set f : Place k (RatFunc k) → k :=
    fun P ↦ repartitionDualComponent (ratFuncWeilDifferential k) P z
  set g : k → Place k (RatFunc k) := fun a ↦ adicOfIrreducible (irreducible_X_sub_C a)
  have hfin : (Function.support f).Finite := by
    simpa [f] using finite_support_repartitionDualComponent_apply (ratFuncWeilDifferential_mem k)
      ⟨_, const_mem_repartitionSpace (IsFunctionField.ratFunc k) z⟩
  -- Off the rational places, `z` is integral, so its local component vanishes.
  have hsupp : ∀ P ∈ Function.support f, P ∈ insert (infty k) (Set.range g) := by
    intro P hP
    by_contra hmem
    simp only [Set.mem_insert_iff, Set.mem_range, not_or, not_exists] at hmem
    refine hP (repartitionDualComponent_ratFuncWeilDifferential_of_ne_infty hmem.1 (hz P ?_))
    intro hdeg
    rcases eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C hdeg with h | ⟨a, h⟩
    exacts [hmem.1 h, hmem.2 a h.symm]
  have hinf : infty k ∉ Set.range g := by
    rintro ⟨a, h⟩
    exact adicOfIrreducible_ne_infty _ h
  have hsum := finsum_repartitionDualComponent_eq_zero (IsFunctionField.ratFunc k)
    (ratFuncWeilDifferential_mem k) z
  rw [← finsum_mem_univ, finsum_mem_inter_support_eq' f _ _ fun P hP ↦
      iff_of_true (Set.mem_univ P) (hsupp P hP),
    finsum_mem_insert' f hinf (hfin.subset Set.inter_subset_right),
    finsum_mem_range (adicOfIrreducible_X_sub_C_injective (k := k))] at hsum
  simp only [f, repartitionDualComponent_ratFuncWeilDifferential_infty,
    repartitionDualComponent_ratFuncWeilDifferential_adicOfIrreducible_X_sub_C] at hsum
  linear_combination hsum

/-- **The residue theorem for `k(x)` over an algebraically closed field** (Stichtenoth,
Corollary 4.3.3, for `k(x)`): `∑_{a ∈ k} res_{P_a, x - a} (z) = res_{P_∞, x⁻¹} (x² z)` for every
rational function `z`. -/
theorem finsum_residue_adicOfIrreducible_X_sub_C_of_isAlgClosed [IsAlgClosed k]
    (z : RatFunc k) :
    ∑ᶠ a : k, (adicOfIrreducible (irreducible_X_sub_C a)).residue
        (degree_adicOfIrreducible_X_sub_C a) (ord_adicOfIrreducible_X_sub_C_self a) z =
      (infty k).residue (degree_infty k) ord_infty_inv_X (RatFunc.X ^ 2 * z) :=
  finsum_residue_adicOfIrreducible_X_sub_C fun P hP ↦
    absurd (P.degree_eq_one_of_isAlgClosed_of_isFunctionField (IsFunctionField.ratFunc k)) hP

end TauCeti
