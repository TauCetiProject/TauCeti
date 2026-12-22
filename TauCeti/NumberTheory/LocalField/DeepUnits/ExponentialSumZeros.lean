/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Finite.Basic
public import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Basic

import TauCeti.Algebra.LinearRecurrence.ExponentialPolynomial
import TauCeti.Data.Set.Finite
import TauCeti.NumberTheory.LocalField.DeepUnits.PowerSeries
import TauCeti.NumberTheory.LocalField.FiniteExtension.PadicNorm
import TauCeti.NumberTheory.LocalField.UnitFiltration.Graded
import TauCeti.RingTheory.PowerSeries.Weierstrass.Strassmann

/-!
# Finiteness of zeros of exponential polynomials over p-adic fields

On the deep-unit filtration, integer powers are values of restricted exponential series.
Strassmann's theorem gives finitely many zeros unless the interpolating series is identically
zero. For distinct bases, `TauCeti.eq_zero_of_sum_eval_mul_pow_eq_zero` excludes that case
as soon as one coefficient polynomial is nonzero.

For bases of valuation one, pass to a common positive power in the deep filtration and
interpolate on each residue class of exponents.

## References

* C. Lech, *A note on recurring series*, Arkiv för Matematik 2 (1953), 417–421, §§1–2.
-/

public section

open Finset Polynomial ValuativeRel

namespace TauCeti

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {p : ℕ} [Fact p.Prime] [hL : FinitePadicExtension L p]
  {ι : Type*} [Fintype ι] {P : ι → L[X]} {u : ι → Lˣ}

/-- A nontrivial exponential polynomial with distinct bases in the deep-unit filtration of a
finite extension of `ℚ_[p]` has finitely many integer zeros. The depth condition is
`e < (p - 1) * d`, where `e` is the absolute ramification index. -/
theorem finite_setOf_sum_eval_mul_zpow_eq_zero_of_mem_unitFiltration {d : ℕ}
    (hd : absoluteRamificationIndex L p < (p - 1) * d)
    (hu : ∀ i, u i ∈ unitFiltration L d) (hinj : Function.Injective u) (hP : P ≠ 0) :
    {m : ℤ | ∑ i, (P i).eval (m : L) * (u i : L) ^ m = 0}.Finite := by
  classical
  have := FinitePadicExtension.charZero L p
  let _ := padicNormedField L p
  let _ := padicNormedAlgebra L p
  have : IsUltrametricDist L := .of_normedAlgebra ℚ_[p]
  let f (i : ι) := PowerSeries.rescale (NormedSpace.log (u i : L)) (PowerSeries.exp L)
  have hrest (i : ι) : (f i).IsRestricted 1 := isRestricted_rescale_log_exp hd (hu i)
  have hpoly (i : ι) : (P i : PowerSeries L).IsRestricted 1 :=
    PowerSeries.isRestricted_polynomial _
  let F := ∑ i, (P i : PowerSeries L) * f i
  have hF : F.IsRestricted 1 := MvPowerSeries.IsRestricted.sum fun i _ ↦ (hpoly i).mul (hrest i)
  have heval (m : ℤ) : F.evalAt (m : L) = ∑ i, (P i).eval (m : L) * (u i : L) ^ m := by
    have hm := IsUltrametricDist.norm_intCast_le_one L m
    rw [PowerSeries.IsRestricted.evalAt_sum _ (fun i _ ↦ (hpoly i).mul (hrest i)) hm]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [(hpoly i).evalAt_mul (hrest i) hm, PowerSeries.evalAt_coe, Polynomial.coe_aeval_eq_eval,
      evalAt_rescale_log_exp_intCast hd (hu i) m]
  have hF0 : F ≠ 0 := by
    intro hzero
    let v (i : ι) : L := u i
    have hv : Function.Injective v := Units.val_injective.comp hinj
    let Q : L → L[X] := Function.extend v P 0
    have hvanish (n : ℕ) : ∑ θ ∈ univ.image v, (Q θ).eval (n : L) * θ ^ n = 0 := by
      rw [sum_image hv.injOn]
      simpa only [Q, hv.extend_apply, v, Int.cast_natCast, zpow_natCast, hzero,
        PowerSeries.evalAt_zero] using (heval (n : ℤ)).symm
    have hbase (θ : L) (hθ : θ ∈ univ.image v) : θ ≠ 0 := by
      obtain ⟨i, -, rfl⟩ := mem_image.mp hθ
      exact (u i).ne_zero
    have hcoeff := eq_zero_of_sum_eval_mul_pow_eq_zero hbase hvanish
    exact hP (funext fun i ↦ by
      simpa only [Q, hv.extend_apply, Pi.zero_apply] using
        hcoeff (v i) (mem_image_of_mem v (mem_univ i)))
  refine (hF.finite_setOf_norm_le_and_evalAt_eq_zero (L := L) hF0).preimage
    Int.cast_injective.injOn |>.subset ?_
  intro m hm
  exact ⟨IsUltrametricDist.norm_intCast_le_one L m, (heval m).trans hm⟩

variable (p) in
include hL in
/-- Over a finite extension of `ℚ_[p]`, a nontrivial exponential polynomial with unit bases
has finitely many integer zeros if the bases remain distinct on taking any positive power. -/
theorem finite_setOf_sum_eval_mul_zpow_eq_zero_of_valuation_eq_one
    (hu : ∀ i, valuation L (u i : L) = 1)
    (hinj : ∀ n : ℕ, 0 < n → Function.Injective fun i ↦ u i ^ n) (hP : P ≠ 0) :
    {m : ℤ | ∑ i, (P i).eval (m : L) * (u i : L) ^ m = 0}.Finite := by
  have := FinitePadicExtension.charZero L p
  let d := absoluteRamificationIndex L p + 1
  have hp : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  have hd : absoluteRamificationIndex L p < (p - 1) * d :=
    (Nat.lt_succ_self _).trans_le (Nat.le_mul_of_pos_left _ hp)
  let N := (unitFiltration L d).relIndex (unitFiltration L 0)
  have hN : 0 < N := Nat.pos_of_ne_zero Subgroup.relIndex_ne_zero
  have hdeep (i : ι) : u i ^ N ∈ unitFiltration L d :=
    Subgroup.pow_relIndex_mem _ ((mem_unitFiltration_zero _).mpr (hu i))
  -- On each residue class r + Nℤ the powered bases admit a restricted interpolant.
  refine Set.Finite.of_finite_residue_classes (Int.ofNat_ne_zero.mpr hN.ne') fun r ↦ ?_
  -- Substitute the affine index into each coefficient polynomial and absorb the base's r-th power.
  let A : L[X] := C (N : L) * X + C (r : L)
  let Q (i : ι) := (P i).comp A * C ((u i : L) ^ r)
  have hA : A.natDegree = 1 := natDegree_linear (Nat.cast_ne_zero.mpr hN.ne')
  have hQ : Q ≠ 0 := by
    intro hz
    apply hP
    funext i
    have hcomp : (P i).comp A = 0 := (mul_eq_zero.mp (congrFun hz i)).resolve_right
      (C_ne_zero.mpr (zpow_ne_zero _ (u i).ne_zero))
    rcases comp_eq_zero_iff.mp hcomp with h | ⟨-, h⟩
    · exact h
    · rw [h, natDegree_C] at hA
      exact (Nat.zero_ne_one hA).elim
  have hfin :=
    finite_setOf_sum_eval_mul_zpow_eq_zero_of_mem_unitFiltration hd hdeep (hinj N hN) hQ
  refine hfin.subset fun q hq ↦ ?_
  have hterm (i : ι) : (Q i).eval (q : L) * ((u i ^ N : Lˣ) : L) ^ q =
      (P i).eval ((r + (N : ℤ) * q : ℤ) : L) * (u i : L) ^ (r + (N : ℤ) * q) := by
    have hpow := congrArg (fun v : Lˣ ↦ (v : L)) (zpow_mul (u i) (N : ℤ) q)
    simp only [zpow_natCast, Units.val_zpow_eq_zpow_val] at hpow
    simp only [Q, A, eval_mul, eval_comp, eval_add, eval_C, eval_X, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, zpow_add₀ (u i).ne_zero, hpow, mul_assoc, add_comm]
  simpa only [Set.mem_ofPred_eq, hterm] using hq

end TauCeti
