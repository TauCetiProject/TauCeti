/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Finite.Basic
public import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Basic

import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.Data.Set.Finite
import TauCeti.NumberTheory.LocalField.DeepUnits.PowerSeries
import TauCeti.NumberTheory.LocalField.FiniteExtension.PadicNorm
import TauCeti.NumberTheory.LocalField.UnitFiltration.Graded
import TauCeti.RingTheory.PowerSeries.Weierstrass.Strassmann

/-!
# Finiteness of zeros of simple exponential sums over p-adic fields

On the deep-unit filtration, integer powers are values of restricted exponential series.
Strassmann's theorem gives finitely many zeros unless the interpolating series is identically
zero. For distinct bases, evaluation at consecutive integers and the Vandermonde determinant
exclude that case for a nonzero coefficient vector.

For bases of valuation one, pass to a common positive power in the deep filtration and
interpolate on each residue class of exponents.

## References

* C. Lech, *A note on recurring series*, Arkiv för Matematik 2 (1953), 417–421.
-/

public section

open Finset ValuativeRel

namespace TauCeti

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {p : ℕ} [Fact p.Prime] [hL : FinitePadicExtension L p]
  {ι : Type*} [Fintype ι] {a : ι → L} {u : ι → Lˣ}

/-- A nontrivial exponential sum with distinct bases in the deep-unit filtration of a finite
extension of `ℚ_[p]` has finitely many integer zeros. The depth condition is
`e < (p - 1) * d`, where `e` is the absolute ramification index. -/
theorem finite_setOf_sum_mul_zpow_eq_zero_of_mem_unitFiltration {d : ℕ}
    (hd : absoluteRamificationIndex L p < (p - 1) * d)
    (hu : ∀ i, u i ∈ unitFiltration L d) (hinj : Function.Injective u) (ha : a ≠ 0) :
    {m : ℤ | ∑ i, a i * (u i : L) ^ m = 0}.Finite := by
  have := FinitePadicExtension.charZero L p
  let _ := padicNormedField L p
  let _ := padicNormedAlgebra L p
  have : IsUltrametricDist L := .of_normedAlgebra ℚ_[p]
  let f (i : ι) := PowerSeries.rescale (NormedSpace.log (u i : L)) (PowerSeries.exp L)
  have hrest (i : ι) : (f i).IsRestricted 1 := isRestricted_rescale_log_exp hd (hu i)
  let F := ∑ i, a i • f i
  have hF : F.IsRestricted 1 := MvPowerSeries.IsRestricted.sum fun i _ ↦ (hrest i).smul _
  have heval (m : ℤ) : F.evalAt (m : L) = ∑ i, a i * (u i : L) ^ m := by
    have hm := IsUltrametricDist.norm_intCast_le_one L m
    rw [PowerSeries.IsRestricted.evalAt_sum _ (fun i _ ↦ (hrest i).smul _) hm]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [(hrest i).evalAt_smul _ hm, evalAt_rescale_log_exp_intCast hd (hu i) m, smul_eq_mul]
  have hF0 : F ≠ 0 := by
    intro hzero
    let e := (Fintype.equivFin ι).symm
    have hV : (fun i ↦ a (e i)) = 0 :=
      Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
        (Units.val_injective.comp (hinj.comp e.injective)) fun j ↦ by
          calc
            _ = ∑ i, a i * (u i : L) ^ (j : ℕ) :=
              Fintype.sum_equiv e _ _ fun _ ↦ rfl
            _ = F.evalAt (((j : ℕ) : ℤ) : L) := by
              simpa only [zpow_natCast] using (heval (j : ℕ)).symm
            _ = 0 := by rw [hzero, PowerSeries.evalAt_zero]
    exact ha (funext fun i ↦ by simpa using congrFun hV (e.symm i))
  refine (hF.finite_setOf_norm_le_and_evalAt_eq_zero (L := L) hF0).preimage
    Int.cast_injective.injOn |>.subset ?_
  intro m hm
  exact ⟨IsUltrametricDist.norm_intCast_le_one L m, (heval m).trans hm⟩

include hL in
/-- Over a finite extension of `ℚ_[p]`, a nontrivial simple exponential sum with unit bases
has finitely many integer zeros if the bases remain distinct on taking any positive power. -/
theorem finite_setOf_sum_mul_zpow_eq_zero_of_valuation_eq_one
    (hu : ∀ i, valuation L (u i : L) = 1)
    (hinj : ∀ n : ℕ, 0 < n → Function.Injective fun i ↦ u i ^ n) (ha : a ≠ 0) :
    {m : ℤ | ∑ i, a i * (u i : L) ^ m = 0}.Finite := by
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
  have hfin :
      {q : ℤ | ∑ i, (a i * (u i : L) ^ r) * ((u i ^ N : Lˣ) : L) ^ q = 0}.Finite := by
    refine finite_setOf_sum_mul_zpow_eq_zero_of_mem_unitFiltration hd hdeep (hinj N hN) ?_
    intro hz
    exact ha (funext fun i ↦
      (mul_eq_zero.mp (congrFun hz i)).resolve_right (zpow_ne_zero _ (u i).ne_zero))
  refine hfin.subset fun q hq ↦ ?_
  have hterm (i : ι) : (a i * (u i : L) ^ r) * ((u i ^ N : Lˣ) : L) ^ q =
      a i * (u i : L) ^ (r + (N : ℤ) * q) := by
    calc
      _ = a i * ((u i ^ (r + (N : ℤ) * q) : Lˣ) : L) := by
        simp only [zpow_add, zpow_mul, zpow_natCast, Units.val_mul, Units.val_zpow_eq_zpow_val,
          mul_assoc]
      _ = _ := by rw [Units.val_zpow_eq_zpow_val]
  simpa only [Set.mem_ofPred_eq, hterm] using hq

end TauCeti
