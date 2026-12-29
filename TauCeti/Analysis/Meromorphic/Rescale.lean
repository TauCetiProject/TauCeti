/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
import TauCeti.Algebra.Algebra.Equiv
public import TauCeti.Analysis.Meromorphic.LaurentSeries
public import TauCeti.Analysis.Meromorphic.Pullback
public import TauCeti.RingTheory.LaurentSeries.Rescale
public import TauCeti.RingTheory.LaurentSeries.Valuation.Basic
public import TauCeti.Topology.ContinuousOn.PuncturedNhds

/-!
# Rescaling meromorphic germs at zero

Pullback by `z ↦ q z` acts on the field of meromorphic germs for each unit `q`.
Laurent expansion intertwines this action with formal rescaling, including on germs
with a pole. Thus the fixed germs for a unit of infinite order are precisely the scalars.
The powers of `q` define a `Multiplicative ℤ` action on germs via `rescaleAction`.
The order of a germ defines a real additive valuation `orderValuation` invariant under this action.

For the complex coefficient fields see Ramis, Sauloy and Zhang,
*Local analytic classification of q-difference equations*, §2.1.1.
We use the meromorphic pullback and the Taylor series substitution formula
`TauCeti.taylorSeries_comp_mul_left`.
-/

public noncomputable section

open Filter Function HahnSeries Topology

namespace TauCeti.meromorphicGerms

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

private def pullbackMul (q : 𝕜ˣ) : meromorphicGerms 𝕜 0 →ₐ[𝕜] meromorphicGerms 𝕜 0 :=
  { pullback (fun z ↦ (q : 𝕜) * z) (by fun_prop) (mul_zero _)
      (by
        simpa only [mul_zero] using
          (continuous_const_mul (q : 𝕜)).continuousAt.tendsto_nhdsNE (x := 0)
            (mul_right_injective₀ q.ne_zero)) with
    commutes' := fun c ↦ by apply pullback_algebraMap }

private def pullbackMulHom : 𝕜ˣ →* (meromorphicGerms 𝕜 0 →ₐ[𝕜] meromorphicGerms 𝕜 0) where
  toFun := pullbackMul
  map_one' := AlgHom.ext fun φ ↦ by
    obtain ⟨f, hf, rfl⟩ := exists_mk φ
    simp [pullbackMul, Function.comp_def]
  map_mul' q r := AlgHom.ext fun φ ↦ by
    obtain ⟨f, hf, rfl⟩ := exists_mk φ
    simp [AlgHom.mul_apply, pullbackMul, Function.comp_def, mul_assoc, mul_left_comm]

/-- The action of units by pullback of a meromorphic germ at zero along `z ↦ q z`. -/
def rescale : 𝕜ˣ →* (meromorphicGerms 𝕜 0 ≃ₐ[𝕜] meromorphicGerms 𝕜 0) :=
  (AlgEquiv.algHomUnitsEquiv 𝕜 _).toMonoidHom.comp pullbackMulHom.toHomUnits

/-- Rescaling composes the underlying punctured germ with multiplication by the unit. -/
@[simp]
theorem coe_rescale (q : 𝕜ˣ) (φ : meromorphicGerms 𝕜 0) :
    (rescale q φ : Germ (𝓝[≠] (0 : 𝕜)) 𝕜) =
      (φ : Germ (𝓝[≠] (0 : 𝕜)) 𝕜).compTendsto (fun z ↦ (q : 𝕜) * z)
        (by
          simpa only [mul_zero] using
            (continuous_const_mul (q : 𝕜)).continuousAt.tendsto_nhdsNE (x := 0)
              (mul_right_injective₀ q.ne_zero)) := by
  rw [rescale, AlgEquiv.algHomUnitsEquiv_comp_toHomUnits_apply]
  simp [pullbackMulHom, pullbackMul]

/-- On representatives, rescaling is precomposition with multiplication by the unit. -/
@[simp]
theorem rescale_mk (q : 𝕜ˣ) (f : 𝕜 → 𝕜) (hf : MeromorphicAt f 0) :
    rescale q (mk f hf) = mk (fun z ↦ f (q * z))
      (MeromorphicAt.comp_analyticAt (f := f) (g := fun z : 𝕜 ↦ (q : 𝕜) * z)
        (by simpa using hf) (by fun_prop)) := by
  apply Subtype.ext
  simp only [coe_rescale, coe_mk, Germ.coe_compTendsto, Function.comp_def]

/-- Rescaling multiplies the local coordinate by `q`. -/
@[simp]
theorem rescale_coordinate (q : 𝕜ˣ) :
    rescale q (coordinate (0 : 𝕜)) = algebraMap 𝕜 _ (q : 𝕜) * coordinate 0 := by
  rw [coordinate_eq_mk 0, rescale_mk, ← mk_const, ← mk_mul, mk_eq_mk_iff]
  exact .of_forall fun z ↦ by simp

/-- Laurent expansion at zero intertwines analytic and formal rescaling. -/
@[simp]
theorem laurentSeries_rescale (q : 𝕜ˣ) (φ : meromorphicGerms 𝕜 0) :
    laurentSeries 0 (rescale q φ) = LaurentSeries.rescale q (laurentSeries 0 φ) := by
  obtain ⟨N, h, hh, hrep⟩ := exists_eq_inv_pow_mul φ
  have hc : AnalyticAt 𝕜 h ((q : 𝕜) * 0) := by simpa using hh
  have hhq : AnalyticAt 𝕜 (fun z : 𝕜 ↦ h (q * z)) 0 := hc.comp (by fun_prop)
  have hp : (rescale q φ : Germ (𝓝[≠] (0 : 𝕜)) 𝕜) =
      (fun z ↦ ((z - 0) ^ N)⁻¹ * (((q : 𝕜) ^ N)⁻¹ * h (q * z)) : 𝕜 → 𝕜) := by
    rw [coe_rescale, hrep, Germ.coe_compTendsto]
    simp [Function.comp_def, mul_pow, mul_assoc]
  rw [laurentSeries_eq (analyticAt_const.mul hhq) hp, laurentSeries_eq hh hrep,
    taylorSeries_mul analyticAt_const hhq, taylorSeries_comp_mul_left hc]
  simp [-single_zero_mul_eq_smul, ← mul_assoc, single_mul_single]

/-- Entrywise Laurent expansion at zero intertwines analytic and formal rescaling of matrices. -/
theorem map_laurentSeries_map_rescale {m n : Type*}
    (q : 𝕜ˣ) (M : Matrix m n (meromorphicGerms 𝕜 0)) :
    (M.map (rescale q)).map (laurentSeries 0) =
      (M.map (laurentSeries 0)).map (LaurentSeries.rescale q) :=
  Matrix.map_comm M (laurentSeries_rescale q)

/-- Rescaling preserves the meromorphic order, including for the zero germ. -/
@[simp]
theorem order_rescale (q : 𝕜ˣ) (φ : meromorphicGerms 𝕜 0) : order (rescale q φ) = order φ := by
  rw [← orderTop_laurentSeries, laurentSeries_rescale, LaurentSeries.orderTop_rescale,
    orderTop_laurentSeries]

section

variable (q : 𝕜ˣ) (b : ℤ)

/-- Dilation of germs restricted to a fixed order bound. -/
def rescaleOrderGE : Module.End 𝕜 (orderGE (0 : 𝕜) b) :=
  (rescale q).toLinearMap.restrict fun x hx ↦ by
    simpa only [AlgEquiv.toLinearMap_apply, mem_orderGE, order_rescale] using hx

@[simp]
theorem rescaleOrderGE_apply (x : orderGE (0 : 𝕜) b) :
    (rescaleOrderGE q b x).val = rescale q x.val := by rfl

@[simp]
theorem rescaleOrderGE_one : rescaleOrderGE (1 : 𝕜ˣ) b = 1 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [rescaleOrderGE_apply, map_one]
  rfl

theorem rescaleOrderGE_mul (r : 𝕜ˣ) :
    rescaleOrderGE (q * r) b = rescaleOrderGE q b * rescaleOrderGE r b := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [mul_apply_eq_comp, rescaleOrderGE_apply, rescaleOrderGE_apply,
    rescaleOrderGE_apply, map_mul]
  rfl

end

/-- An infinite-order rescaling fixes exactly the constant meromorphic germs at zero. -/
theorem rescale_eq_self_iff_mem_range_algebraMap {q : 𝕜ˣ} (hq : ¬ IsOfFinOrder q)
    (φ : meromorphicGerms 𝕜 0) :
    rescale q φ = φ ↔ φ ∈ Set.range (algebraMap 𝕜 _) := by
  constructor
  · intro hφ
    obtain ⟨c, hc⟩ := (LaurentSeries.rescale_eq_self_iff_mem_range_C hq
      (laurentSeries 0 φ)).mp (by rw [← laurentSeries_rescale, hφ])
    exact ⟨c, laurentSeries_injective (a := 0) (by
      rwa [AlgHom.commutes, _root_.LaurentSeries.algebraMap_apply])⟩
  · rintro ⟨c, rfl⟩
    exact (rescale q).commutes c

/-- Rescaling preserves the principal part precisely when it fixes each exponent
in the negative support. -/
theorem order_rescale_sub_nonneg_iff (q : 𝕜ˣ) (F : meromorphicGerms 𝕜 0) :
    0 ≤ order (rescale q F - F) ↔
      ∀ n : ℤ, n < 0 → (laurentSeries 0 F).coeff n ≠ 0 → q ^ n = 1 := by
  rw [← orderTop_laurentSeries, map_sub, laurentSeries_rescale, HahnSeries.le_orderTop_iff_forall]
  refine forall_congr' fun n ↦ ?_
  rw [HahnSeries.coeff_sub, LaurentSeries.coeff_rescale, ← sub_one_mul,
    mul_eq_zero, sub_eq_zero, Units.val_eq_one]
  simp only [WithTop.coe_lt_zero, Ne, imp_iff_or_not, not_not, or_comm]

/-- At infinite order the additive difference detects every pole. -/
theorem order_rescale_sub_nonneg_iff_of_not_isOfFinOrder {q : 𝕜ˣ} (hq : ¬ IsOfFinOrder q)
    (F : meromorphicGerms 𝕜 0) : 0 ≤ order (rescale q F - F) ↔ 0 ≤ order F := by
  rw [order_rescale_sub_nonneg_iff, ← orderTop_laurentSeries, HahnSeries.le_orderTop_iff_forall]
  simp only [WithTop.coe_lt_zero]
  exact ⟨fun h n hn ↦ by
    by_contra hne
    exact hq (isOfFinOrder_iff_zpow_eq_one.mpr ⟨n, hn.ne, h n hn hne⟩),
    fun h n hn hne ↦ (hne (h n hn)).elim⟩

/-- A rescaling eigenvector has zero Laurent coefficients outside its eigencharacter. -/
theorem coeff_eq_zero_of_rescale_eq_smul {p : 𝕜ˣ} {g : meromorphicGerms 𝕜 0} {u : 𝕜} {k : ℤ}
    (h : rescale p g = u • g) (hne : ↑(p ^ k) ≠ u) :
    (laurentSeries (0 : 𝕜) g).coeff k = 0 := by
  apply LaurentSeries.coeff_eq_zero_of_rescale_eq_smul (p := p) (u := u)
  · rw [← laurentSeries_rescale, h]
    ext n
    rw [coeff_laurentSeries_smul, HahnSeries.coeff_smul, smul_eq_mul]
  · exact hne

local notation "K" => meromorphicGerms 𝕜 0

/-- Dilation of germs by powers of a unit. The generator acts definitionally by
`rescale q`, so a module for that endomorphism needs no change of scalars. -/
@[expose, instance_reducible]
def rescaleAction (q : 𝕜ˣ) : MulSemiringAction (Multiplicative ℤ) K :=
  let χ := (zpowersHom 𝕜ˣ q).copy
    (fun a ↦ if a = Multiplicative.ofAdd 1 then q else q ^ a.toAdd) (by
      funext a
      by_cases ha : a = Multiplicative.ofAdd 1 <;> simp [ha])
  MulSemiringAction.compHom K (rescale.comp χ)

@[simp] theorem rescaleAction_smul (q : 𝕜ˣ) (a : Multiplicative ℤ) (f : K) :
    letI := rescaleAction q
    a • f = rescale (q ^ a.toAdd) f := by
  let _ := rescaleAction q
  -- Unfold compHom and the copied power map, whose value at the generator is
  -- definitionally q. This exposes the conditional hidden by the local action.
  change rescale (if a = Multiplicative.ofAdd 1 then q else q ^ a.toAdd) f = _
  by_cases ha : a = Multiplicative.ofAdd 1 <;> simp [ha]

/-- Order of a germ, viewed as a real additive valuation invariant under dilation. -/
def orderValuation (q : 𝕜ˣ) :
    letI := rescaleAction q
    ShiftInvariantValuation K := by
  letI := rescaleAction q
  refine ⟨(LaurentSeries.realAddVal 𝕜).comap (laurentSeries 0).toRingHom, ?_⟩
  intro a z
  rw [rescaleAction_smul, AddValuation.comap_apply, AddValuation.comap_apply,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  rw [LaurentSeries.realAddVal_apply, LaurentSeries.realAddVal_apply,
    orderTop_laurentSeries, orderTop_laurentSeries, order_rescale]

@[simp] theorem orderValuation_apply (q : 𝕜ˣ) (z : K) :
    (orderValuation q).val z = (order z).map (fun k : ℤ ↦ (k : ℝ)) := by
  simp only [orderValuation, AddValuation.comap_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom]
  rw [LaurentSeries.realAddVal_apply, orderTop_laurentSeries]

/-- The nonnegative part of the shift-invariant valuation consists of germs of
nonnegative order, including the zero germ. -/
theorem orderValuation_nonneg_iff (q : 𝕜ˣ) (z : K) :
    0 ≤ (orderValuation q).val z ↔ 0 ≤ order z := by
  rw [orderValuation_apply]
  cases order z <;> simp

/-- Dilation by an infinite-order unit induces an infinite-order ring automorphism under
`rescaleAction`. -/
theorem not_isOfFinOrder_rescaleAction_one {q : 𝕜ˣ} (hq : ¬ IsOfFinOrder q) :
    letI := rescaleAction q
    ¬ IsOfFinOrder
      (MulSemiringAction.toRingEquiv (Multiplicative ℤ) K (Multiplicative.ofAdd 1)) := by
  let := rescaleAction q
  intro hfin
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hpow_apply (k : ℕ) (f : K) :
      ((MulSemiringAction.toRingEquiv (Multiplicative ℤ) K (Multiplicative.ofAdd 1)) ^ k) f =
        rescale (q ^ k) f := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ', RingAut.mul_apply, ih,
        MulSemiringAction.toRingEquiv_apply_apply, rescaleAction_smul, toAdd_ofAdd, zpow_one,
        map_mul, AlgEquiv.mul_apply]
  have he := congrArg (fun e : K ≃+* K ↦ e (coordinate (0 : 𝕜))) hpow
  rw [hpow_apply, rescale_coordinate, RingAut.one_apply] at he
  have h1 : algebraMap 𝕜 K ((q ^ n : 𝕜ˣ) : 𝕜) = 1 :=
    mul_right_cancel₀ (coordinate_ne_zero (0 : 𝕜)) (by simpa using he)
  exact hq (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨n, hn, Units.ext ((algebraMap 𝕜 K).injective (by simpa using h1))⟩)

end TauCeti.meromorphicGerms
