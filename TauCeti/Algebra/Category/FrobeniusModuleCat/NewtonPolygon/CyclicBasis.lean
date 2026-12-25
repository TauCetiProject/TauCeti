/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.NewtonPolygon.Basic
public import TauCeti.LinearAlgebra.Basis.AddValuation
public import TauCeti.LinearAlgebra.Determinant.AddValuation
import TauCeti.LinearAlgebra.Determinant.Update
import Mathlib.Tactic.Linarith

/-!
# Newton slopes from a weighted cyclic basis

Cramer's rule bounds cyclic coefficients by comparing determinants of iterates.
Full multiplicity at `t` is equivalent to sharp determinant and entry bounds
in a weighted basis and the expected valuation of the constant coefficient
(`slopeMultiplicity_eq_iff_valuation_cyclicOperator_coeff_zero_eq_and_exists_basis`).
At slope zero the Frobenius matrix is integral and the system determinant has valuation zero.
-/

public section

open CategoryTheory Module Multiplicative SkewMonoidAlgebra

namespace TauCeti.FrobeniusModuleCat

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
attribute [local instance] skewLaurentNatAction

open scoped ChangeOfRings
universe u
section
variable {K : Type u} [CommRing K] [MulSemiringAction (Multiplicative ℤ) K]
local notation "σ" => MulSemiringAction.toRingEquiv (Multiplicative ℤ) K (ofAdd (1 : ℤ))

variable (v : ShiftInvariantValuation K) {M : FrobeniusModuleCat
      (MulSemiringAction.toRingEquiv (Multiplicative ℤ) K (ofAdd (1 : ℤ)) : K →+* K)}
    {n : ℕ} {x : M.carrier}
    (h : IsCyclicVector K M.frobenius.toAddMonoidHom n x)

/-- If all row slopes are at least `t`, the product of the cyclic determinant and
coefficient `j` has valuation at least the determinant bound plus `(n - j) * t`. -/
theorem le_valuation_det_mul_cyclicOperator_coeff (B : Basis (Fin n) K M.carrier)
    (b s : Fin n → ℝ)
    (hD : ∀ i j, ↑(b i - b j + s i) ≤ v.val (B.repr (M.frobenius (B j)) i))
    (hx : ∀ i, ↑(b i) ≤ v.val (B.repr x i)) (t : ℝ) (ht : ∀ i, t ≤ s i) (j : Fin n) :
    ↑((∑ i, b i) + ((n : ℝ) - 1) / 2 * ∑ i, s i - (∑ i, ∑ k, |s i - s k|) / 4 +
      ((n : ℝ) - j.val) * t) ≤ v.val (B.det h.basis * (cyclicOperator h).coeff j.val) := by
  rw [coeff_cyclicOperator, dite_eq_left j.isLt, mul_neg, AddValuation.map_neg,
    ← Basis.coord_apply, Basis.det_mul_coord_eq_det_update]
  let d : Fin n → ℝ := fun k ↦ if k = j then ((n : ℝ) - j.val) * t else 0
  let y : Fin n → M.carrier := fun k ↦ if k = j then M.frobenius^[n - j.val] x else x
  have he : Function.update (⇑h.basis) j (M.frobenius^[n] x) =
      fun k ↦ M.frobenius^[k.val] (y k) := by
    funext k
    by_cases hk : k = j
    · subst k
      simp only [Function.update_self, y, ite_true, ← Function.iterate_add_apply,
        Nat.add_sub_of_le j.isLt.le]
    · simp [y, hk, h.basis_apply_frobenius]
  rw [he, show ((n : ℝ) - j.val) * t = ∑ k, d k by simp [d]]
  have hmin := Finset.sum_sum_Iio_min_eq_sub_sum_abs_sub s
  rw [Fintype.card_fin] at hmin
  rw [add_sub_assoc, ← hmin]
  have hv := fun z ↦ (v.prop (ofAdd (1 : ℤ)) z).symm.le
  apply B.le_addValuation_det_iterate_family v.val (σ : K →+* K) hv M.frobenius b s hD y d
  intro i k
  by_cases hk : k = j
  · have hl (u w : Fin n) : B.repr (M.frobenius (B w)) u ≠ 0 →
        ↑(b u - b w + t) ≤ v.val (B.repr (M.frobenius (B w)) u) ∧ t ≤ t :=
      fun _ ↦ ⟨le_trans (WithTop.coe_le_coe.mpr (add_le_add_right (ht u) _)) (hD u w), le_rfl⟩
    simpa [y, d, hk, nsmul_eq_mul, Nat.cast_sub j.isLt.le] using
      B.le_addValuation_repr_iterate v.val (σ : K →+* K) hv M.frobenius b (fun _ ↦ t) hl x hx
        (n - j.val) i
  · simpa [d, y, hk] using hx i

/-- The excess valuation of the cyclic determinant above the row bound is nonnegative.
It bounds the possible shortfall of every coefficient below the predicted line. -/
theorem exists_nonneg_le_valuation_cyclicOperator_coeff
    (B : Basis (Fin n) K M.carrier) (b s : Fin n → ℝ)
    (hD : ∀ i j, ↑(b i - b j + s i) ≤ v.val (B.repr (M.frobenius (B j)) i))
    (hx : ∀ i, ↑(b i) ≤ v.val (B.repr x i)) (t : ℝ) (ht : ∀ i, t ≤ s i) :
    ∃ d : ℝ, 0 ≤ d ∧
        v.val (B.det h.basis) =
          ↑((∑ i, b i) + ((n : ℝ) - 1) / 2 * ∑ i, s i - (∑ i, ∑ k, |s i - s k|) / 4 + d) ∧
        ∀ j : Fin n, ↑(((n : ℝ) - j.val) * t - d) ≤ v.val ((cyclicOperator h).coeff j.val) := by
  let c := (∑ i, b i) + ((n : ℝ) - 1) / 2 * ∑ i, s i - (∑ i, ∑ k, |s i - s k|) / 4
  have hl : ↑c ≤ v.val (B.det h.basis) := by
    rw [show ⇑h.basis = fun i ↦ M.frobenius^[i.val] x from funext h.basis_apply_frobenius]
    simpa only [c, Finset.sum_sum_Iio_min_eq_sub_sum_abs_sub, Fintype.card_fin,
      ← add_sub_assoc] using
      B.le_addValuation_det_iterate v.val (σ : K →+* K)
        (fun z ↦ (v.prop (ofAdd (1 : ℤ)) z).symm.le) M.frobenius b s hD x hx
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp
    (v.val.ne_top_of_isUnit (B.isUnit_det h.basis))
  rw [← hr, WithTop.coe_le_coe] at hl
  refine ⟨r - c, sub_nonneg.mpr hl, ?_, fun j ↦ ?_⟩
  · rw [← hr, WithTop.coe_eq_coe]
    exact (add_sub_cancel c r).symm
  have hu := le_valuation_det_mul_cyclicOperator_coeff v h B b s hD hx t ht j
  rw [AddValuation.map_mul, ← hr] at hu
  apply WithTop.le_of_add_le_add_left (WithTop.coe_ne_top (a := r))
  rw [← WithTop.coe_add, show r + (((n : ℝ) - j.val) * t - (r - c)) =
    c + ((n : ℝ) - j.val) * t by ring]
  exact hu

end

variable {K : Type u} [Field K] [MulSemiringAction (Multiplicative ℤ) K]
local notation "σ" => MulSemiringAction.toRingEquiv (Multiplicative ℤ) K (ofAdd (1 : ℤ))

variable (v : ShiftInvariantValuation K) {M : FrobeniusModuleCat
      (MulSemiringAction.toRingEquiv (Multiplicative ℤ) K (ofAdd (1 : ℤ)) : K →+* K)}
    {n : ℕ} {x : M.carrier}
    (h : IsCyclicVector K M.frobenius.toAddMonoidHom n x)

/-- Slope `t` has full multiplicity iff the constant coefficient has valuation `n * t`
and each coefficient `j < n` has valuation at least `(n - j) * t`. -/
theorem slopeMultiplicity_eq_iff_valuation_cyclicOperator_coeff (t : ℝ) :
    M.slopeMultiplicity v (hasCyclicPresentation_of_isCyclicVector h) t = n ↔
      v.val ((cyclicOperator h).coeff 0) = ↑((n : ℝ) * t) ∧
      ∀ j : Fin n, ↑(((n : ℝ) - j.val) * t) ≤ v.val ((cyclicOperator h).coeff j.val) := by
  let P := SkewPolynomial.toLaurent K (cyclicOperator h)
  have hc := SkewPolynomial.coeff_toLaurent_natCast (cyclicOperator h)
  have h0 : P.coeff (ofAdd 0) = (cyclicOperator h).coeff 0 := by simpa using hc 0
  have hn : v.val (P.coeff (ofAdd (n : ℤ))) = 0 := by
    rw [hc, coeff_cyclicOperator_self, AddValuation.map_one]
  have line (j : ℕ) : (n : ℝ) * t + -t * ((j : ℤ) : ℝ) = ((n : ℝ) - j) * t := by
    push_cast; ring
  conv_lhs => rhs; rw [← degWidth_toLaurent_cyclicOperator h]
  rw [slopeMultiplicity_eq_of_isCyclicVector v h,
    newtonSlopeMultiplicity_eq_degWidth_iff_exists_forall_le
      (exists_valuation_coeff_ne_top (toLaurent_cyclicOperator_ne_zero h) v.val),
    laurentInfDegree_toLaurent_cyclicOperator, laurentSupDegree_toLaurent_cyclicOperator, h0, hn]
  simp only [Int.cast_zero, mul_zero, add_zero, Int.cast_natCast, ← WithTop.coe_zero,
    WithTop.coe_eq_coe]
  constructor
  · rintro ⟨c, hz, he, hb⟩
    obtain rfl : c = (n : ℝ) * t := by linarith
    refine ⟨hz, fun j ↦ ?_⟩
    simpa only [line, hc] using hb (j.val : ℤ)
  · rintro ⟨hz, hb⟩
    refine ⟨_, hz, by ring, fun i ↦ ?_⟩
    by_cases hi : P.coeff (ofAdd i) = 0
    · rw [hi, AddValuation.map_zero]; exact le_top
    have H := laurentInfDegree_le_and_le_laurentSupDegree_of_coeff_ne_zero hi
    simp only [P, laurentInfDegree_toLaurent_cyclicOperator,
      laurentSupDegree_toLaurent_cyclicOperator] at H
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le H.1
    rw [line]
    by_cases hj : j = n
    · subst j; simp
    rw [hc]
    exact hb ⟨j, by omega⟩

private theorem sum_cyclic_weights (n : ℕ) (t : ℝ) :
    (∑ i : Fin n, -((i.val : ℝ) * t)) + ((n : ℝ) - 1) / 2 * (n * t) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
    linarith

/-- If slope `t` has full multiplicity `n`, the cyclic basis has weights `-i * t`
making Frobenius raise the weight cutoff by `t`. -/
theorem le_valuation_repr_frobenius_basis_of_slopeMultiplicity_eq (t : ℝ)
    (hm : M.slopeMultiplicity v (hasCyclicPresentation_of_isCyclicVector h) t = n)
    (i j : Fin n) :
    ↑(-((i.val : ℝ) * t) - -((j.val : ℝ) * t) + t) ≤
      v.val (h.basis.repr (M.frobenius (h.basis j)) i) := by
  by_cases hne : h.basis.repr (M.frobenius (h.basis j)) i = 0
  · simp [hne]
  rw [h.basis_apply_frobenius, ← Function.iterate_succ_apply' M.frobenius j.val x] at hne ⊢
  by_cases hj : j.val + 1 < n
  · let k : Fin n := ⟨j.val + 1, hj⟩
    rw [← h.basis_apply_frobenius k, Basis.repr_self, Finsupp.single_apply] at hne ⊢
    have hi : k = i := by_contra fun hn ↦ hne (ite_eq_right (Ne.symm hn))
    subst i
    simp [k, AddValuation.map_one, add_mul]
  · have H := ((slopeMultiplicity_eq_iff_valuation_cyclicOperator_coeff v h t).mp hm).2 i
    rw [coeff_cyclicOperator, dite_eq_left i.isLt, AddValuation.map_neg] at H
    have he : j.val.succ = n := by omega
    rw [he, show -((i.val : ℝ) * t) - -((j.val : ℝ) * t) + t = ((n : ℝ) - i.val) * t by
      rw [← congrArg (Nat.cast : ℕ → ℝ) he, Nat.cast_succ]; ring]
    exact H

private theorem le_valuation_repr_cyclicVector (t : ℝ) (i : Fin n) :
    ↑(-((i.val : ℝ) * t)) ≤ v.val (h.basis.repr x i) := by
  let z : Fin n := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  have he : x = h.basis z := by simp [z, h.basis_apply_frobenius]
  rw [congrArg h.basis.repr he, Basis.repr_self, Finsupp.single_apply]
  split
  · rename_i hi; simp [show i.val = 0 from congrArg Fin.val hi, AddValuation.map_one]
  · simp

/-- A cyclic module has full multiplicity at `t` exactly when the constant coefficient of
the cyclic operator has valuation `n * t` and there is a basis with weights bounding the
coordinates of `x` from below and Frobenius growth at least `t` for which
the cyclic determinant attains the valuation bound. -/
theorem slopeMultiplicity_eq_iff_valuation_cyclicOperator_coeff_zero_eq_and_exists_basis
    (t : ℝ) :
    M.slopeMultiplicity v (hasCyclicPresentation_of_isCyclicVector h) t = n ↔
      v.val ((cyclicOperator h).coeff 0) = ↑((n : ℝ) * t) ∧
      ∃ (B : Basis (Fin n) K M.carrier) (b : Fin n → ℝ),
        (∀ i j, ↑(b i - b j + t) ≤ v.val (B.repr (M.frobenius (B j)) i)) ∧
        (∀ i, ↑(b i) ≤ v.val (B.repr x i)) ∧
        v.val (B.det h.basis) = ↑((∑ i, b i) + ((n : ℝ) - 1) / 2 * (n * t)) := by
  constructor
  · intro hm
    refine ⟨((slopeMultiplicity_eq_iff_valuation_cyclicOperator_coeff v h t).mp hm).1,
      h.basis, fun i ↦ -((i.val : ℝ) * t),
      le_valuation_repr_frobenius_basis_of_slopeMultiplicity_eq v h t hm,
      le_valuation_repr_cyclicVector v h t, ?_⟩
    rw [Basis.det_self, AddValuation.map_one, sum_cyclic_weights, WithTop.coe_zero]
  · rintro ⟨h0, B, b, hD, hx, hd⟩
    obtain ⟨d, _, he, hc⟩ := exists_nonneg_le_valuation_cyclicOperator_coeff v h B b
      (fun _ ↦ t) hD hx t (fun _ ↦ le_rfl)
    simp only [hd, sub_self, abs_zero, Finset.sum_const_zero, zero_div, sub_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      WithTop.coe_eq_coe] at he
    have hz : d = 0 := by linarith
    refine (slopeMultiplicity_eq_iff_valuation_cyclicOperator_coeff v h t).mpr ⟨h0, ?_⟩
    simpa only [hz, sub_zero] using hc

/-- Full slope multiplicity is detected by the determinant and the growth of
Frobenius in the cyclic basis with weights `-i * t`. -/
theorem slopeMultiplicity_eq_iff_valuation_det_systemMatrix_eq_and_forall_le (t : ℝ) :
    M.slopeMultiplicity v (hasCyclicPresentation_of_isCyclicVector h) t = n ↔
      v.val (M.systemMatrix h.basis).val.det = ↑(-((n : ℝ) * t)) ∧
      ∀ i j, ↑(-((i.val : ℝ) * t) - -((j.val : ℝ) * t) + t) ≤
        v.val (h.basis.repr (M.frobenius (h.basis j)) i) := by
  have he := newtonDegree_eq_untop₀_valuation_cyclicOperator_coeff_zero v h
  rw [newtonDegree_eq_neg_untop₀_valuation_det_systemMatrix_of_isCyclicVector v h h.basis] at he
  have hdet := v.val.ne_top_of_isUnit (Matrix.isUnits_det_units (M.systemMatrix h.basis))
  have hconst := (AddValuation.ne_top_iff v.val).mpr (coeff_cyclicOperator_zero_ne_zero h)
  constructor
  · intro hm
    refine ⟨?_, le_valuation_repr_frobenius_basis_of_slopeMultiplicity_eq v h t hm⟩
    rw [((slopeMultiplicity_eq_iff_valuation_cyclicOperator_coeff v h t).mp hm).1,
      WithTop.untop₀_coe] at he
    rw [← he, neg_neg]; exact (WithTop.coe_untop₀_of_ne_top hdet).symm
  · rintro ⟨hd, hF⟩
    rw [hd, WithTop.untop₀_coe, neg_neg] at he
    apply (slopeMultiplicity_eq_iff_valuation_cyclicOperator_coeff_zero_eq_and_exists_basis
      v h t).mpr
    refine ⟨?_, h.basis, fun i ↦ -((i.val : ℝ) * t), hF,
      le_valuation_repr_cyclicVector v h t, ?_⟩
    · rw [he, WithTop.coe_untop₀_of_ne_top hconst]
    · rw [Basis.det_self, AddValuation.map_one, sum_cyclic_weights, WithTop.coe_zero]

/-- A cyclic module has only slope zero exactly when Frobenius preserves the
lattice of its cyclic basis and the system determinant has valuation zero. -/
theorem slopeMultiplicity_eq_iff_valuation_det_systemMatrix_eq_zero_and_forall_nonneg :
    M.slopeMultiplicity v (hasCyclicPresentation_of_isCyclicVector h) 0 = n ↔
      v.val (M.systemMatrix h.basis).val.det = 0 ∧
      ∀ i j, 0 ≤ v.val (h.basis.repr (M.frobenius (h.basis j)) i) := by
  simpa using slopeMultiplicity_eq_iff_valuation_det_systemMatrix_eq_and_forall_le v h 0

end TauCeti.FrobeniusModuleCat
