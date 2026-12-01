/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Finite.Lattice
public import TauCeti.Algebra.LinearRecurrence.Nondegenerate
public import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.Algebra.LinearRecurrence.ClosedForm
import TauCeti.NumberTheory.LocalField.DeepUnits.PowerSeries
import TauCeti.NumberTheory.LocalField.FiniteExtension.PadicNorm
import TauCeti.NumberTheory.LocalField.UnitFiltration.Graded
import TauCeti.NumberTheory.NumberField.AdjoinPair
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.LocalGlobal.FinitePadicExtension
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.SelmerGroup
import TauCeti.RingTheory.PowerSeries.Weierstrass.Strassmann

/-!
# Finiteness of zeros of simple exponential sums via p-adic interpolation

On the deep-unit filtration, integer powers are values of restricted exponential series.
Strassmann's theorem gives finitely many zeros unless the interpolating series is identically
zero. For distinct bases, evaluation at consecutive integers and the Vandermonde determinant
exclude that case for a nonzero coefficient vector.

For bases of valuation one, pass to a common positive power in the deep filtration, and
interpolate on each residue class of exponents. Over a number field one can complete at a
finite place where all the bases have valuation one.

Algebraic bases in a larger field descend to a single number field. A linear functional over
that number field transfers the coefficients while preserving a nonzero coefficient.
This yields finiteness for nonzero solutions of nondegenerate linear recurrences with
separable characteristic polynomial over algebraic extensions of the rationals.

## References

* C. Lech, *A note on recurring series*, Arkiv för Matematik 2 (1953), 417–421.
-/

public section

open Finset ValuativeRel

namespace TauCeti

section Local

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
  have hN' : 0 < (N : ℤ) := Int.natCast_pos.mpr hN
  have hdeep (i : ι) : u i ^ N ∈ unitFiltration L d :=
    Subgroup.pow_relIndex_mem _ ((mem_unitFiltration_zero _).mpr (hu i))
  -- On each residue class r + Nℤ the powered bases admit a restricted interpolant.
  let zeros (r : ℤ) := {q : ℤ | ∑ i, (a i * (u i : L) ^ r) * ((u i ^ N : Lˣ) : L) ^ q = 0}
  have hfin (r : ℤ) : (zeros r).Finite := by
    refine finite_setOf_sum_mul_zpow_eq_zero_of_mem_unitFiltration hd hdeep (hinj N hN) ?_
    intro hz
    exact ha (funext fun i ↦
      (mul_eq_zero.mp (congrFun hz i)).resolve_right (zpow_ne_zero _ (u i).ne_zero))
  refine ((Set.finite_iUnion fun r : Finset.Ico (0 : ℤ) N ↦
    (hfin r).image fun q ↦ (r : ℤ) + N * q)).subset ?_
  intro m hm
  have hr : m % N ∈ Finset.Ico (0 : ℤ) N :=
    Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hN'.ne', Int.emod_lt_of_pos _ hN'⟩
  have hdiv : m % N + N * (m / N) = m := by
    simpa only [mul_comm] using Int.emod_add_ediv_mul m N
  refine Set.mem_iUnion.mpr ⟨⟨_, hr⟩, m / N, ?_, hdiv⟩
  have hterm (i : ι) : (a i * (u i : L) ^ (m % N)) * ((u i ^ N : Lˣ) : L) ^ (m / N) =
      a i * (u i : L) ^ m := by
    rw [mul_assoc, ← Units.val_zpow_eq_zpow_val (u i ^ N), ← zpow_natCast (u i), ← zpow_mul,
      Units.val_zpow_eq_zpow_val, ← zpow_add₀ (u i).ne_zero, hdiv]
  simpa only [zeros, Set.mem_ofPred_eq, hterm] using hm

end Local

/-- **Simple Skolem–Mahler–Lech over number fields.** A nontrivial simple exponential sum
whose bases are nonzero and have no root-of-unity quotients between distinct indices has
finitely many integer zeros. -/
theorem finite_setOf_sum_mul_zpow_eq_zero_of_numberField {K ι : Type*} [Field K]
    [NumberField K] [Fintype ι] {a : ι → K} {u : ι → Kˣ}
    (hinj : ∀ n : ℕ, 0 < n → Function.Injective fun i ↦ u i ^ n) (ha : a ≠ 0) :
    {m : ℤ | ∑ i, a i * (u i : K) ^ m = 0}.Finite := by
  open IsDedekindDomain NumberField in
  have hfinite :
      (⋃ i, {v : HeightOneSpectrum (𝓞 K) | v.valuation K (u i : K) ≠ 1}).Finite :=
    Set.finite_iUnion fun i ↦ HeightOneSpectrum.finite_setOfPred_valuation_ne_one (u i).ne_zero
  obtain ⟨v, hv⟩ := hfinite.exists_notMem
  let L := v.adicCompletion K
  let p := Rat.HeightOneSpectrum.primesEquiv (v.under (𝓞 ℚ))
  have : Fact (p : ℕ).Prime := ⟨p.property⟩
  let _ : FinitePadicExtension L p := v.finitePadicExtension
  let f := algebraMap K L
  let w (i : ι) : Lˣ := Units.map f.toMonoidHom (u i)
  have hw (i : ι) : valuation L (w i : L) = 1 := by
    refine (mem_unitFiltration_zero _).mp ((v.unitsMap_algebraMap_mem_unitFiltration_zero_iff
      (u i)).mpr ?_)
    exact not_not.mp fun hi ↦ hv (Set.mem_iUnion.mpr ⟨i, hi⟩)
  have hwInj (n : ℕ) (hn : 0 < n) : Function.Injective fun i ↦ w i ^ n := by
    intro i j hij
    apply hinj n hn
    exact Units.map_injective f.injective (by simpa only [w, map_pow] using hij)
  have hfa : (fun i ↦ f (a i)) ≠ 0 := fun h ↦ ha (funext fun i ↦
    f.injective ((congrFun h i).trans (map_zero f).symm))
  refine (finite_setOf_sum_mul_zpow_eq_zero_of_valuation_eq_one (p := p) hw hwInj hfa).subset ?_
  intro m hm
  simpa only [Set.mem_ofPred_eq, w, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, map_sum, map_mul, map_zpow₀, map_zero] using congrArg f hm

/-- A nontrivial simple exponential sum with algebraic bases that remain distinct under every
positive power has finitely many integer zeros. Its coefficients may belong to any extension
field of `ℚ`. -/
theorem finite_setOf_sum_mul_zpow_eq_zero_of_isAlgebraic {K ι : Type*} [Field K] [CharZero K]
    [Fintype ι] {a : ι → K} {u : ι → Kˣ} (huAlg : ∀ i, IsAlgebraic ℚ (u i : K))
    (hinj : ∀ n : ℕ, 0 < n → Function.Injective fun i ↦ u i ^ n) (ha : a ≠ 0) :
    {m : ℤ | ∑ i, a i * (u i : K) ^ m = 0}.Finite := by
  obtain ⟨E, hE, y, hy⟩ := exists_numberField_comp huAlg
  let f := algebraMap E K
  have hv (i : ι) : f (y i) = (u i : K) := congrFun hy i
  let w (i : ι) : Eˣ := Units.mk0 (y i) fun h ↦
    (u i).ne_zero (by rw [← hv i, h, map_zero])
  have hw (i : ι) : Units.map f.toMonoidHom (w i) = u i := Units.ext (hv i)
  have hwinj (n : ℕ) (hn : 0 < n) : Function.Injective fun i ↦ w i ^ n := by
    intro i j h
    apply hinj n hn
    simpa only [map_pow, hw] using congrArg (Units.map f.toMonoidHom) h
  -- All powers of the bases act as scalars for the coefficient field of the linear functional.
  obtain ⟨j, hj⟩ := Function.ne_iff.mp ha
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero E hj
  have hb0 : (fun i ↦ φ (a i)) ≠ 0 := fun h ↦ hφ (congrFun h j)
  refine (finite_setOf_sum_mul_zpow_eq_zero_of_numberField hwinj hb0).subset ?_
  intro m hm
  have hterm (i : ι) : φ (a i * (u i : K) ^ m) = φ (a i) * (w i : E) ^ m := by
    calc
      _ = φ (y i ^ m • a i) := by
        rw [Algebra.smul_def, map_zpow₀, hv, mul_comm]
      _ = _ := by simp only [map_smul, smul_eq_mul, w, Units.val_mk0, mul_comm]
  simpa only [Set.mem_ofPred_eq, map_sum, hterm, map_zero] using congrArg φ hm

end TauCeti

namespace LinearRecurrence

open Polynomial

/-- A nonzero sequence satisfying a nondegenerate linear recurrence with separable
characteristic polynomial over an algebraic extension of `ℚ` has finitely many zeros. -/
theorem finite_setOf_eq_zero_of_isNondegenerate {K : Type*} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] (E : LinearRecurrence K) (hnd : E.IsNondegenerate)
    (hsep : E.charPoly.Separable) {u : ℕ → K} (hu : E.IsSolution u) (hu0 : u ≠ 0) :
    {m : ℕ | u m = 0}.Finite := by
  classical
  let L := AlgebraicClosure K
  let f := algebraMap K L
  have : Algebra.IsAlgebraic ℚ L := .trans ℚ K L
  -- Take the simple-root closed form in the algebraic closure, including nonsplit recurrences.
  let E' : LinearRecurrence L := ⟨E.order, f ∘ E.coeffs⟩
  have hc : E'.charPoly = E.charPoly.map f := by
    simp [charPoly, E', Polynomial.map_sum, map_monomial]
  have hu' : E'.IsSolution (f ∘ u) := fun n ↦ by
    simpa [E', map_sum, map_mul] using congrArg f (hu n)
  obtain ⟨a, -, heq⟩ := E'.exists_eq_sum_mul_pow
    (IsAlgClosed.splits _) (hc ▸ nodup_roots (hsep.map (f := f))) hu'
  let s := E'.charPoly.roots.toFinset
  have hr (i : s) : (i : L) ∈ E.charPoly.rootSet L := by
    rw [rootSet_def, aroots_def, ← hc]
    exact Finset.mem_coe.mpr i.property
  let w (i : s) : Lˣ := Units.mk0 i (hnd.root_ne_zero (hr i))
  have hw (n : ℕ) (hn : 0 < n) : Function.Injective fun i ↦ w i ^ n := by
    intro i j hij
    by_contra hne
    apply (isNondegenerate_iff_pow E).mp hnd |>.2 (hr i) (hr j) (Subtype.val_injective.ne hne) n hn
    simpa only [Units.val_pow_eq_pow_val, w, Units.val_mk0] using
      congrArg (fun x : Lˣ ↦ (x : L)) hij
  have hsum (n : ℕ) : f (u n) = ∑ i : s, a i * (w i : L) ^ (n : ℤ) := by
    calc
      _ = ∑ θ ∈ s, a θ * θ ^ n := heq n
      _ = _ := by
        rw [← Finset.sum_coe_sort s]
        simp only [w, Units.val_mk0, zpow_natCast]
  have ha : (fun i : s ↦ a i) ≠ 0 := by
    intro h
    have hzero (i : s) : a i = 0 := congrFun h i
    refine hu0 (funext fun n ↦ f.injective ?_)
    simpa only [hzero, zero_mul, Finset.sum_const_zero, map_zero, Pi.zero_apply] using hsum n
  have hz := TauCeti.finite_setOf_sum_mul_zpow_eq_zero_of_isAlgebraic
    (fun i ↦ Algebra.IsAlgebraic.isAlgebraic (w i : L)) hw ha
  refine (hz.preimage (Nat.cast_injective (R := ℤ)).injOn).subset fun n hn ↦ ?_
  exact (hsum n).symm.trans ((congrArg f hn).trans (map_zero f))

end LinearRecurrence
