/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.Algebra.LinearRecurrence.Nondegenerate

import Mathlib.Data.Set.Finite.Lattice
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Algebra.LinearRecurrence.ClosedForm
import TauCeti.NumberTheory.LocalField.DeepUnits.ExponentialSumZeros
import TauCeti.NumberTheory.NumberField.AdjoinPair
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.LocalGlobal.FinitePadicExtension
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.SelmerGroup

/-!
# Simple Skolem–Mahler–Lech for algebraic bases

Over a number field one can complete at a finite place where all the bases have valuation one
and apply the local finiteness theorem obtained by p-adic interpolation.

Algebraic bases in a larger field descend to a single number field. A linear functional over
that number field transfers the coefficients while preserving a nonzero coefficient.
This yields finiteness for nonzero solutions of nondegenerate linear recurrences with
algebraic coefficients and separable characteristic polynomial over any characteristic-zero
field.

## References

* C. Lech, *A note on recurring series*, Arkiv för Matematik 2 (1953), 417–421.
-/

public section

open Finset ValuativeRel

namespace TauCeti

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
  have hwval (i : ι) : (w i : L) = f (u i) := Units.coe_map f.toMonoidHom (u i)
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
  refine (finite_setOf_sum_mul_zpow_eq_zero_of_valuation_eq_one p hw hwInj hfa).subset ?_
  intro m hm
  simpa only [Set.mem_ofPred_eq, hwval, map_sum, map_mul, map_zpow₀, map_zero] using congrArg f hm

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

/-- A nonzero sequence over a characteristic-zero field has finitely many zeros if it satisfies
a nondegenerate linear recurrence with coefficients algebraic over `ℚ` and separable
characteristic polynomial. -/
theorem finite_setOf_eq_zero_of_isNondegenerate_of_isAlgebraic {K : Type*} [Field K] [CharZero K]
    (E : LinearRecurrence K) (hnd : E.IsNondegenerate) (hsep : E.charPoly.Separable)
    (hcoeffs : ∀ i, IsAlgebraic ℚ (E.coeffs i)) {u : ℕ → K} (hu : E.IsSolution u) (hu0 : u ≠ 0) :
    {m : ℕ | u m = 0}.Finite := by
  classical
  let L := AlgebraicClosure K
  let f := algebraMap K L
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
  -- Descend the characteristic polynomial to the number field of the recurrence coefficients.
  obtain ⟨A, hA, c, hc₀⟩ := TauCeti.exists_numberField_comp hcoeffs
  let E₀ : LinearRecurrence A := ⟨E.order, c⟩
  have hc₀' (i : Fin E.order) : algebraMap A K (c i) = E.coeffs i := congrFun hc₀ i
  have hmap : E₀.charPoly.map (algebraMap A K) = E.charPoly := by
    simp [charPoly, E₀, Polynomial.map_sum, map_monomial, hc₀']
  have hwAlg (i : s) : IsAlgebraic ℚ (w i : L) := by
    simp only [w, Units.val_mk0]
    refine (isAlgebraic_of_mem_rootSet (p := E₀.charPoly) ?_).restrictScalars ℚ
    simpa only [← hmap, rootSet_map] using hr i
  have hz := TauCeti.finite_setOf_sum_mul_zpow_eq_zero_of_isAlgebraic hwAlg hw ha
  refine (hz.preimage (Nat.cast_injective (R := ℤ)).injOn).subset fun n hn ↦ ?_
  exact (hsum n).symm.trans ((congrArg f hn).trans (map_zero f))

end LinearRecurrence
