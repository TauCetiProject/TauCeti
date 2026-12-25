/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Groupoid.Mass.Extended
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.ClassNumber
public import TauCeti.FieldTheory.FunctionField.Zeta.TorsionMass
import TauCeti.RingTheory.PowerSeries.ENNReal

/-!
# Values of the zeta function of a function field, and the mass of torsion sheaves

Let `F / k` be an algebraic function field over a finite field with `q` elements, and let `A_n` be
the number of its effective divisors of degree `n`. This file evaluates the zeta series at
nonnegative reals: `Z_F(t) = ∑ₙ A_n tⁿ`, as an element of `ℝ≥0∞` (`TauCeti.zetaValue k F t`).

The number of effective divisors in the class of `D` is at most the number of elements of the
Riemann–Roch space `L(D)`, and there are at most `h` classes of degree `n`, with `h` the class
number. So `A_n ≤ h * q ^ (n + c)`, with `c` the degree over `k` of the field of constants of `F`,
and `Z_F(t)` is finite for `t < q⁻¹`. In particular the values `Z_F(q ^ (-i))` with `i ≥ 2` are
finite.

These values give the mass of torsion sheaves on the complete regular curve with function field `F`.
For the mass `vol(Coh_{0,l})` of the torsion sheaves of degree `l`,

`∑_{l ≥ 0} vol(Coh_{0,l}) tˡ = ∏_{i ≥ 1} Z_F(q ^ (-i) t)`

at every finite `t`, and both sides are finite for `t < 1`. The identity of formal power series is
`TauCeti.hasProd_rescale_zetaSeries`.

## Main definitions

* `TauCeti.zetaValue k F t`: the value `Z_F(t)` in `ℝ≥0∞`.

## Main results

* `TauCeti.effectiveDivisorCount_le`: `A_n ≤ h * q ^ (n + c)`.
* `TauCeti.zetaValue_ne_top`: `Z_F(t)` is finite for `t < q⁻¹`.
* `TauCeti.hasProd_zetaValue`: the mass of torsion sheaves as a product of zeta values.
* `TauCeti.tsum_groupoidEMass_torsionSheafOfDegree_mul_pow_ne_top`: finiteness for `t < 1`.
* `TauCeti.tprod_zetaValue_inv_pow_ne_top`: `∏_{i > r} Z_F(q ^ (-i))` is finite for `r ≥ 1`.

## References

* O. Schiffmann, *Indecomposable vector bundles and stable Higgs bundles over smooth projective
  curves*, Ann. of Math. **183** (2016), 297–362, §4.2, Theorem 4.1.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section V.1.
-/

public section

open Finset PowerSeries
open scoped ENNReal

universe v u

namespace TauCeti

open AlgebraicGeometry

section Defs

variable (k : Type v) (F : Type u) [Field k] [Field F] [Algebra k F]

/-- **The value `Z_F(t) = ∑ₙ A_n tⁿ` of the zeta series** of a function field at `t : ℝ≥0∞`, where
`A_n` is the number of effective divisors of degree `n`. It is `∞` where the series diverges. -/
noncomputable def zetaValue (t : ℝ≥0∞) : ℝ≥0∞ :=
  ∑' n, (effectiveDivisorCount k F n : ℝ≥0∞) * t ^ n

theorem zetaValue_def (t : ℝ≥0∞) :
    zetaValue k F t = ∑' n, (effectiveDivisorCount k F n : ℝ≥0∞) * t ^ n := (rfl)

/-- The zeta value is monotone. -/
theorem zetaValue_mono : Monotone (zetaValue k F) := fun s t h ↦ by
  rw [zetaValue_def, zetaValue_def]
  gcongr

private theorem zetaValue_eq_evalAt (t : ℝ≥0∞) :
    zetaValue k F t = (mk fun n ↦ (effectiveDivisorCount k F n : ℝ≥0∞)).evalAt t := by
  simp [zetaValue_def, evalAt_def]

end Defs

variable {k : Type v} {F : Type u} [Field k] [Field F] [Algebra k F]

/-- The value at `0` is `1`. -/
@[simp]
theorem zetaValue_zero (hF : IsFunctionField k F) : zetaValue k F 0 = 1 := by
  simp [zetaValue_eq_evalAt, effectiveDivisorCount_zero hF]

/-- All values of the zeta function are at least `1`, the contribution of the zero divisor. -/
theorem one_le_zetaValue (hF : IsFunctionField k F) (t : ℝ≥0∞) : 1 ≤ zetaValue k F t :=
  (zetaValue_zero hF).symm.trans_le (zetaValue_mono k F zero_le)

variable [Finite k]

/-- The effective divisors in the class of `D` are the divisors `div z + D` with `z ∈ L(D)` nonzero,
so there are at most `#L(D)` of them. -/
private theorem card_le_of_subset_completeLinearSystem (hF : IsFunctionField k F)
    {D : Divisor k F} {s : Finset (Divisor k F)}
    (hs : ↑s ⊆ (Place.orderSystem hF).completeLinearSystem D) :
    #s ≤ Nat.card k ^ Divisor.dim D := by
  classical
  have := finiteDimensional_riemannRochSpace hF D
  have := Module.finite_of_finite k (M := riemannRochSpace D)
  let g (z : riemannRochSpace D) : Divisor k F :=
    if h : (z : F) = 0 then D else Divisor.principal hF (Units.mk0 z h) + D
  have hsub : (s : Set (Divisor k F)) ⊆ Set.range g := fun E hE ↦ by
    obtain ⟨hE0, y, hy⟩ :=
      (Place.orderSystem hF).mem_completeLinearSystem_iff_exists_principalDivisor.mp (hs hE)
    have hE' : Divisor.principal hF y.toMul + D = E := by
      rw [hy, Divisor.principalDivisor_eq, add_comm]
    refine ⟨⟨y.toMul, (mem_riemannRochSpace_units_iff hF).mpr (hE' ▸ hE0)⟩, ?_⟩
    simp [g, hE']
  rw [Divisor.dim_def, ← Module.natCard_eq_pow_finrank, ← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard hsub (Set.finite_range g)).trans (Finite.card_range_le g)

/-- **A bound for the number of effective divisors of degree `n`**: it is at most `h * q ^ (n + c)`,
with `h` the class number, `q` the number of elements of `k` and `c` the degree over `k` of the
field of constants of `F`. -/
theorem effectiveDivisorCount_le (hF : IsFunctionField k F) (n : ℕ) :
    effectiveDivisorCount k F n ≤
      Divisor.classNumber hF * Nat.card k ^ (n + Module.finrank k (algebraicClosure k F)) := by
  classical
  have hs := (Divisor.finite_setOf_nonneg_degree_le hF n).subset
    (t := {D : Divisor k F | 0 ≤ D ∧ Divisor.degree D = n}) fun _ hD ↦ ⟨hD.1, hD.2.le⟩
  have ht := Divisor.finite_preimage_degreeClass_singleton hF
    (Divisor.finite_ker_degreeClass hF) n
  have hle := card_le_mul_card_image_of_maps_to (s := hs.toFinset) (t := ht.toFinset)
    (f := (Place.orderSystem hF).divisorClass) (fun D hD ↦ by simpa using (hs.mem_toFinset.mp hD).2)
    (Nat.card k ^ (n + Module.finrank k (algebraicClosure k F))) fun c hc ↦ ?_
  · rw [effectiveDivisorCount_def, Set.ncard_eq_toFinset_card _ hs, mul_comm]
    refine hle.trans (Nat.mul_le_mul_left _ ?_)
    -- The classes of degree `n` form a coset of `Cl⁰(F)` if there are any.
    rw [← Set.ncard_eq_toFinset_card _ ht]
    rcases Set.eq_empty_or_nonempty (Divisor.degreeClass hF ⁻¹' {(n : ℤ)}) with h | ⟨c, hc⟩
    · simp [h]
    · rw [← Set.mem_singleton_iff.mp hc, Divisor.classNumber_def]
      exact (Nat.card_congr ((Divisor.degreeClass hF).fiberEquivKer c)).le
  · rcases eq_empty_or_nonempty {D ∈ hs.toFinset | (Place.orderSystem hF).divisorClass D = c}
      with h | ⟨D, hD⟩
    · simp [h]
    · obtain ⟨hD', rfl⟩ := mem_filter.mp hD
      obtain ⟨hD0, hDn⟩ := hs.mem_toFinset.mp hD'
      refine (card_le_of_subset_completeLinearSystem hF (D := D) fun E hE ↦ ?_).trans
        (Nat.pow_le_pow_right Nat.card_pos ?_)
      · obtain ⟨hE, hED⟩ := mem_filter.mp hE
        exact (Place.orderSystem hF).mem_completeLinearSystem_iff_divisorClass.mpr
          ⟨(hs.mem_toFinset.mp hE).1, hED.symm⟩
      · have := Divisor.dim_le_degree_posPart_add_finrank hF D
        rw [posPart_of_nonneg hD0, hDn] at this
        exact_mod_cast this

/-- **The zeta series converges for `t < q⁻¹`.** -/
theorem zetaValue_ne_top (hF : IsFunctionField k F) {t : ℝ≥0∞} (ht : t < (Nat.card k : ℝ≥0∞)⁻¹) :
    zetaValue k F t ≠ ∞ := by
  set c := Module.finrank k (algebraicClosure k F)
  have hqt : Nat.card k * t < 1 := by
    rw [mul_comm]
    exact ENNReal.mul_lt_of_lt_div (by rwa [one_div])
  have hle (n : ℕ) : (effectiveDivisorCount k F n : ℝ≥0∞) * t ^ n ≤
      Divisor.classNumber hF * Nat.card k ^ c * (Nat.card k * t) ^ n := calc
    _ ≤ ((Divisor.classNumber hF * Nat.card k ^ (n + c) : ℕ) : ℝ≥0∞) * t ^ n := by
      gcongr
      exact effectiveDivisorCount_le hF n
    _ = _ := by push_cast; ring
  rw [zetaValue_def]
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  refine ENNReal.mul_ne_top (by finiteness) (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hqt).ne')

/-! ### Torsion sheaves -/

/-- The extended mass of the torsion sheaves of degree `l` is their mass. -/
theorem groupoidEMass_torsionSheafOfDegree (hF : IsFunctionField k F) (l : ℕ) :
    groupoidEMass (torsionSheafOfDegree k F l).FullSubcategory =
      ENNReal.ofReal (groupoidMass (torsionSheafOfDegree k F l).FullSubcategory : ℝ) :=
  have := finite_isomorphismClasses_torsionSheafOfDegree hF l
  groupoidEMass_eq_ofReal

variable (k) in
private theorem inv_natCard_lt_one : (Nat.card k : ℝ≥0∞)⁻¹ < 1 :=
  ENNReal.inv_lt_one.mpr (by exact_mod_cast Finite.one_lt_card)

private theorem coeff_mk_groupoidEMass_ne_top (hF : IsFunctionField k F) (l : ℕ) :
    coeff l (mk fun l ↦ groupoidEMass (torsionSheafOfDegree k F l).FullSubcategory) ≠ ∞ := by
  rw [coeff_mk, groupoidEMass_torsionSheafOfDegree hF]
  exact ENNReal.ofReal_ne_top

private theorem constantCoeff_mk_groupoidEMass (hF : IsFunctionField k F) :
    constantCoeff (mk fun l ↦ groupoidEMass (torsionSheafOfDegree k F l).FullSubcategory) = 1 := by
  simp [groupoidEMass_torsionSheafOfDegree hF, groupoidMass_torsionSheafOfDegree_zero hF]

/-- The functional equation of the mass series of torsion sheaves, over `ℝ≥0∞`. -/
private theorem mk_groupoidEMass_eq_mul (hF : IsFunctionField k F) :
    (mk fun l ↦ groupoidEMass (torsionSheafOfDegree k F l).FullSubcategory) =
      rescale (Nat.card k : ℝ≥0∞)⁻¹ (mk fun n ↦ (effectiveDivisorCount k F n : ℝ≥0∞)) *
        rescale (Nat.card k : ℝ≥0∞)⁻¹
          (mk fun l ↦ groupoidEMass (torsionSheafOfDegree k F l).FullSubcategory) := by
  have hq0 : (Nat.card k : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  ext l
  have h := congrArg (fun x : ℚ ↦ ENNReal.ofReal x)
    (natCard_pow_mul_groupoidMass_torsionSheafOfDegree hF l)
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast] at h
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun p _ ↦
      mul_nonneg (by positivity) (Rat.cast_nonneg.mpr (groupoidMass_nonneg _)),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast] at h
  have hl : groupoidEMass (torsionSheafOfDegree k F l).FullSubcategory =
      ((Nat.card k : ℝ≥0∞)⁻¹) ^ l * ∑ p ∈ antidiagonal l, (effectiveDivisorCount k F p.1 : ℝ≥0∞) *
        groupoidEMass (torsionSheafOfDegree k F p.2).FullSubcategory := by
    simp_rw [groupoidEMass_torsionSheafOfDegree hF]
    rw [← one_mul (ENNReal.ofReal _), ← ENNReal.inv_mul_cancel (pow_ne_zero l hq0) (by simp),
      mul_assoc, h, ENNReal.inv_pow]
    exact congrArg _ (sum_congr rfl fun p _ ↦ by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast])
  rw [coeff_mk, coeff_mul, hl, mul_sum]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [coeff_rescale, coeff_rescale, coeff_mk, coeff_mk, ← mem_antidiagonal.mp hp, pow_add]
  ring

/-- **The mass of torsion sheaves as a product of zeta values**:
`∑_{l ≥ 0} vol(Coh_{0,l}) tˡ = ∏_{i ≥ 1} Z_F(q ^ (-i) t)` in `ℝ≥0∞`, for every finite `t`
(Schiffmann, Theorem 4.1). -/
theorem hasProd_zetaValue (hF : IsFunctionField k F) {t : ℝ≥0∞} (ht : t ≠ ∞) :
    HasProd (fun i : ℕ ↦ zetaValue k F ((Nat.card k : ℝ≥0∞)⁻¹ ^ (i + 1) * t))
      (∑' l, groupoidEMass (torsionSheafOfDegree k F l).FullSubcategory * t ^ l) := by
  simpa only [zetaValue_eq_evalAt, evalAt_def, coeff_mk, smul_eq_mul] using
    hasProd_evalAt_of_eq_rescale_mul_rescale (inv_natCard_lt_one k)
      (constantCoeff_mk_groupoidEMass hF) (coeff_mk_groupoidEMass_ne_top hF)
      (mk_groupoidEMass_eq_mul hF) ht

/-- The mass series of torsion sheaves converges for `t < 1`. -/
theorem tsum_groupoidEMass_torsionSheafOfDegree_mul_pow_ne_top (hF : IsFunctionField k F)
    {t : ℝ≥0∞} (ht : t < 1) :
    ∑' l, groupoidEMass (torsionSheafOfDegree k F l).FullSubcategory * t ^ l ≠ ∞ := by
  have h := evalAt_ne_top_of_eq_rescale_mul_rescale (inv_natCard_lt_one k)
    (constantCoeff_mk_groupoidEMass hF) (coeff_mk_groupoidEMass_ne_top hF)
    (mk_groupoidEMass_eq_mul hF) ht.ne_top (by
      rw [← zetaValue_eq_evalAt]
      refine zetaValue_ne_top hF ?_
      simpa using ENNReal.mul_lt_mul_right (a := (Nat.card k : ℝ≥0∞)⁻¹) (by simp)
        (by simp [Nat.card_pos.ne']) ht)
  simpa only [evalAt_def, coeff_mk, smul_eq_mul] using h

/-- The mass series of torsion sheaves at `q ^ (-r)` is the product of the values `Z_F(q ^ (-i))`
over `i > r`. -/
theorem tsum_groupoidEMass_torsionSheafOfDegree_mul_inv_pow (hF : IsFunctionField k F) (r : ℕ) :
    ∑' l, groupoidEMass (torsionSheafOfDegree k F l).FullSubcategory *
        ((Nat.card k : ℝ≥0∞)⁻¹ ^ r) ^ l =
      ∏' i : ℕ, zetaValue k F ((Nat.card k : ℝ≥0∞)⁻¹ ^ (i + 1 + r)) := by
  simp only [pow_add _ (_ + 1) r]
  exact (hasProd_zetaValue hF (ENNReal.pow_ne_top (by simp [Nat.card_pos.ne']))).tprod_eq.symm

/-- The product of the zeta values `Z_F(q ^ (-i))` over `i > r` is finite when `r` is positive. -/
theorem tprod_zetaValue_inv_pow_ne_top (hF : IsFunctionField k F) {r : ℕ} (hr : r ≠ 0) :
    ∏' i : ℕ, zetaValue k F ((Nat.card k : ℝ≥0∞)⁻¹ ^ (i + 1 + r)) ≠ ∞ := by
  rw [← tsum_groupoidEMass_torsionSheafOfDegree_mul_inv_pow hF]
  exact tsum_groupoidEMass_torsionSheafOfDegree_mul_pow_ne_top hF
    (pow_lt_one₀ zero_le (inv_natCard_lt_one k) hr)

end TauCeti
