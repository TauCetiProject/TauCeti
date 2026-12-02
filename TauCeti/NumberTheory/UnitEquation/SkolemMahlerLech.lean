/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Finite.Basic
public import TauCeti.Algebra.LinearRecurrence.Nondegenerate

import Mathlib.Analysis.Normed.Ring.WithAbs
import TauCeti.Algebra.LinearRecurrence.ClosedForm
import TauCeti.NumberTheory.LocalField.DeepUnits.ExponentialSumZeros
import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.Padics.FinitelyGeneratedField

/-!
# Simple Skolem–Mahler–Lech

A nontrivial simple exponential sum over a characteristic-zero field has finitely many
integer zeros if distinct bases remain distinct under every positive power. The finitely
generated field of its coefficients and bases embeds into a finite extension of a p-adic
field with all bases mapping to units, where p-adic interpolation gives finiteness.

The closed form over the algebraic closure then gives finiteness of the zero set of a
nonzero solution of a nondegenerate linear recurrence with separable characteristic
polynomial.

## References

* C. Lech, *A note on recurring series*, Arkiv för Matematik 2 (1953), 417–421.
-/

public section

open Finset ValuativeRel

namespace TauCeti

/-- A nontrivial simple exponential sum over a finitely generated characteristic-zero field
has finitely many integer zeros if the bases remain distinct under every positive power. -/
private theorem finite_setOf_sum_mul_zpow_eq_zero_of_essFiniteType {K ι : Type*} [Field K]
    [CharZero K] [Algebra.EssFiniteType ℚ K] [Fintype ι] {a : ι → K} {u : ι → Kˣ}
    (hinj : ∀ n : ℕ, 0 < n → Function.Injective fun i ↦ u i ^ n) (ha : a ≠ 0) :
    {m : ℤ | ∑ i, a i * (u i : K) ^ m = 0}.Finite := by
  classical
  obtain ⟨p, hp, L, hL, f, hf⟩ := exists_algHom_padic_of_essFiniteType
    (univ.image fun i ↦ (u i : K)) (by simp)
  let _ := algebraicExtensionValuativeRel ℚ_[p] L
  let _ := algebraicExtensionNormedFieldTopology ℚ_[p] L
  let _ := algebraicExtensionNormedField ℚ_[p] L
  have := algebraicExtension_valuativeExtension ℚ_[p] L
  have := finiteExtension_isNonarchimedeanLocalField ℚ_[p] L
  let g : K →+* L := f.toRingHom
  let w : ι → Lˣ := fun i ↦ Units.map g.toMonoidHom (u i)
  have hwval (i : ι) : (w i : L) = g (u i) := Units.coe_map g.toMonoidHom (u i)
  -- The ambient norm and the local-field norm both extend the norm on the p-adics.
  let v := (NormedField.toAbsoluteValue (PadicAlgCl p)).under L
  have hv (x : L) : v x = ‖x‖ :=
    algebraicExtensionNormedField_norm_unique ℚ_[p] (f := v)
      (fun y ↦ by
        simp only [v, AbsoluteValue.under_apply, NormedField.toAbsoluteValue_apply,
          ← IsScalarTower.algebraMap_apply, PadicAlgCl.norm_extends]
        rw [← coe_nnNorm, ← Padic.normalizedAbsoluteValue_eq_nnnorm p y]
        norm_cast) x
  have hw (i : ι) : valuation L (w i : L) = 1 := by
    have hn : ‖(w i : L)‖ = 1 := (hv _).symm.trans (hf _ (mem_image_of_mem _ (mem_univ i)))
    rw [← map_one (valuation L), ← (valuation L).veq_iff_eq]
    simp [veq_def, hn]
  have hwinj (n : ℕ) (hn : 0 < n) : Function.Injective fun i ↦ w i ^ n := by
    intro i j hij
    apply hinj n hn
    apply Units.map_injective (f := g.toMonoidHom) g.injective
    simpa only [w, map_pow] using hij
  have hfa : (fun i ↦ g (a i)) ≠ 0 := fun h ↦ ha (funext fun i ↦
    g.injective ((congrFun h i).trans (map_zero g).symm))
  refine (finite_setOf_sum_mul_zpow_eq_zero_of_valuation_eq_one p hw hwinj hfa).subset ?_
  intro m hm
  simpa only [Set.mem_ofPred_eq, hwval, map_sum, map_mul, map_zpow₀, map_zero] using congrArg g hm

/-- A nontrivial simple exponential sum over a characteristic-zero field has finitely many
integer zeros if its nonzero bases remain distinct under every positive power. -/
theorem finite_setOf_sum_mul_zpow_eq_zero {K ι : Type*} [Field K] [CharZero K] [Fintype ι]
    {a : ι → K} {u : ι → Kˣ}
    (hinj : ∀ n : ℕ, 0 < n → Function.Injective fun i ↦ u i ^ n) (ha : a ≠ 0) :
    {m : ℤ | ∑ i, a i * (u i : K) ^ m = 0}.Finite := by
  classical
  let s := univ.image a ∪ univ.image (fun i ↦ (u i : K))
  let E := IntermediateField.adjoin ℚ (s : Set K)
  have : Algebra.EssFiniteType ℚ E := IntermediateField.essFiniteType_iff.mpr
    (IntermediateField.fg_adjoin_finset s)
  let a' (i : ι) : E :=
    ⟨a i, IntermediateField.subset_adjoin ℚ _ (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))⟩
  let u' (i : ι) : Eˣ := Units.mk0
    ⟨u i, IntermediateField.subset_adjoin ℚ _ (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))⟩
    (fun h ↦ (u i).ne_zero (congrArg E.subtype h))
  have ha'val (i : ι) : E.subtype (a' i) = a i := rfl
  have hu'val (i : ι) : E.subtype (u' i : E) = (u i : K) := rfl
  have hu' (i : ι) : Units.map E.subtype.toMonoidHom (u' i) = u i := Units.ext (hu'val i)
  have hinj' (n : ℕ) (hn : 0 < n) : Function.Injective fun i ↦ u' i ^ n := by
    intro i j hij
    apply hinj n hn
    simpa only [map_pow, hu'] using congrArg (Units.map E.subtype.toMonoidHom) hij
  have ha' : a' ≠ 0 := fun h ↦ ha (funext fun i ↦ by
    simpa only [ha'val, Pi.zero_apply, map_zero] using congrArg E.subtype (congrFun h i))
  refine (finite_setOf_sum_mul_zpow_eq_zero_of_essFiniteType hinj' ha').subset fun m hm ↦ ?_
  apply E.subtype.injective
  simpa only [Set.mem_ofPred_eq, map_sum, map_mul, map_zpow₀, map_zero, ha'val, hu'val]
    using hm

end TauCeti

namespace LinearRecurrence

open Polynomial

/-- **Simple Skolem–Mahler–Lech.** A nonzero solution of a nondegenerate linear recurrence
over a characteristic-zero field has finitely many zeros if the characteristic polynomial
is separable. -/
theorem IsNondegenerate.finite_setOf_eq_zero {K : Type*} [Field K] [CharZero K]
    {E : LinearRecurrence K} (hnd : E.IsNondegenerate) (hsep : E.charPoly.Separable)
    {u : ℕ → K} (hu : E.IsSolution u) (hu0 : u ≠ 0) :
    {m : ℕ | u m = 0}.Finite := by
  classical
  let L := AlgebraicClosure K
  let f := algebraMap K L
  let E' := E.map f
  have hc : E'.charPoly = E.charPoly.map f := E.charPoly_map f
  have h0 : E'.charPoly.coeff 0 ≠ 0 := by
    rw [hc, coeff_map]
    exact (map_ne_zero f).mpr hnd.coeff_zero_ne_zero
  obtain ⟨P, hP, heq⟩ := E'.exists_eq_sum_eval_mul_pow (IsAlgClosed.splits _) h0 (hu.map f)
  have hnodup := nodup_roots (hc ▸ hsep.map (f := f))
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
  -- At a simple root, the polynomial coefficient has degree less than one.
  have hconst (i : s) : P i = C ((P i).coeff 0) := by
    have hi := Multiset.mem_toFinset.mp i.property
    have hdeg := hP i hi
    rw [← count_roots, Multiset.count_eq_one_of_mem hnodup hi] at hdeg
    rcases eq_or_ne (P i) 0 with hz | hz
    · simp [hz]
    apply eq_C_of_natDegree_le_zero
    exact Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt hz).mpr hdeg)
  have hsum (n : ℕ) : f (u n) = ∑ i : s, (P i).coeff 0 * (w i : L) ^ (n : ℤ) := by
    have heval (i : s) : (P i).eval (n : L) = (P i).coeff 0 := by
      simpa only [eval_C] using congrArg (eval (n : L)) (hconst i)
    calc
      _ = ∑ θ ∈ s, (P θ).eval (n : L) * θ ^ n := heq n
      _ = _ := by
        rw [← Finset.sum_coe_sort s]
        simp only [heval, w, Units.val_mk0, zpow_natCast]
  have ha : (fun i : s ↦ (P i).coeff 0) ≠ 0 := by
    intro h
    have hzero (i : s) : (P i).coeff 0 = 0 := congrFun h i
    refine hu0 (funext fun n ↦ f.injective ?_)
    simpa only [hzero, zero_mul, Finset.sum_const_zero, map_zero, Pi.zero_apply] using hsum n
  have hz := TauCeti.finite_setOf_sum_mul_zpow_eq_zero hw ha
  refine (hz.preimage (Nat.cast_injective (R := ℤ)).injOn).subset fun n hn ↦ ?_
  exact (hsum n).symm.trans ((congrArg f hn).trans (map_zero f))

end LinearRecurrence
