/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import TauCeti.Data.ZMod.CappedValuation
public import TauCeti.NumberTheory.ArithmeticStatistics.FormDensity.LocalDensity

import TauCeti.Algebra.MvPolynomial.Eval
import TauCeti.Data.ZMod.Divisibility
import TauCeti.LinearAlgebra.Unimodular
import TauCeti.NumberTheory.ArithmeticStatistics.FormDensity.HenselLifting

/-!
# Gradient-valuation strata of forms modulo `p ^ r`

For a form `f_a` of degree `d` with coefficient vector `a` modulo `p ^ r`, a primitive zero `x` of
`f_a` is sorted by the capped valuation (`TauCeti.ZMod.cappedValuation`) of the gradient
`∇f_a(x) = (∂f_a/∂Xᵢ(x))ᵢ`: it is `0` at a nonsingular zero and `r` when the gradient vanishes
modulo `p ^ r`. The gradient stratum `R^{(e)}(p ^ r)` (`FormDensity.gradientStratum`) consists of
the primitive coefficient vectors `a` such that `f_a` has a primitive zero whose gradient has capped
valuation `e`.

The strata are defined existentially, so they overlap: a form can have zeros of several gradient
valuations. They are empty for `e > r` (`FormDensity.gradientStratum_eq_empty_of_lt`), and together
the strata `e = 0, …, r` cover the primitive coefficient vectors whose form has a primitive zero
(`FormDensity.biUnion_range_gradientStratum`). Membership depends only on the hypersurface: it is
invariant under scaling `a` by a unit (`FormDensity.smul_mem_gradientStratum_iff`).

On the stratum `R^{(e)}(p ^ r)` the local density is bounded below,
`σ(a; p ^ r) ≥ p ^ (-(e + 1) n)` for forms in `n + 1` variables
(`FormDensity.inv_pow_le_localDensity_of_mem_gradientStratum`). This follows from a count of the
primitive zeros of `f_a` near a primitive zero `x` whose gradient has capped valuation `e`
(`FormDensity.pow_le_pow_mul_card_primitiveZeros_of_cappedValuation_eq`). At the cap `e = r` the
zero `x` alone suffices. For `e < r` one chooses integral representatives `F` of `f_a` and `x'` of
`x`, which satisfy `F(x') ≡ 0 mod p ^ r` but need not satisfy `F(x') = 0`, and counts the
primitive zeros congruent to `x` modulo `p ^ (e + 1)` by Hensel lifting at the fixed gradient
valuation `e` (`FormDensity.pow_le_pow_mul_card_gradientValuationSolutions`).

## References

* T. Browning, P. Le Boudec, W. Sawin, *The Hasse principle for random Fano hypersurfaces*,
  arXiv:2006.02356v1, §5.2, (5.17)–(5.18) and Lemma 5.7.
-/

public section

open Finset MvPolynomial

namespace TauCeti.FormDensity

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {p : ℕ}

section Stratum

variable [NeZero p] {r d e : ℕ}

variable (σ p r d e) in
/-- The gradient stratum `R^{(e)}(p ^ r)`: the primitive coefficient vectors `a` modulo `p ^ r` of
forms `f_a` of degree `d` in the variables `σ` such that `f_a` has a primitive zero `x` at which the
gradient `∇f_a(x) = (∂f_a/∂Xᵢ(x))ᵢ` has capped valuation `e`. -/
noncomputable def gradientStratum : Finset (Monomials σ d → ZMod (p ^ r)) := by
  classical
  exact (primitiveVectors _ _).filter fun a ↦
    ∃ x ∈ primitiveZeros a, ZMod.cappedValuation (fun i ↦ eval x (pderiv i (form a))) = e

/-- A coefficient vector lies in `R^{(e)}(p ^ r)` when it is primitive and its form has a primitive
zero whose gradient has capped valuation `e`. -/
@[simp]
theorem mem_gradientStratum {a : Monomials σ d → ZMod (p ^ r)} :
    a ∈ gradientStratum σ p r d e ↔ a ∈ primitiveVectors _ _ ∧
      ∃ x ∈ primitiveZeros a, ZMod.cappedValuation (fun i ↦ eval x (pderiv i (form a))) = e := by
  simp only [gradientStratum, mem_filter]

/-- The gradient strata consist of primitive coefficient vectors. -/
theorem gradientStratum_subset_primitiveVectors :
    gradientStratum σ p r d e ⊆ primitiveVectors _ _ :=
  fun _ ha ↦ (mem_gradientStratum.mp ha).1

/-- The strata above the cap are empty: a capped valuation modulo `p ^ r` is at most `r`. -/
theorem gradientStratum_eq_empty_of_lt (h : r < e) : gradientStratum σ p r d e = ∅ := by
  refine eq_empty_of_forall_notMem fun a ha ↦ ?_
  obtain ⟨-, x, -, hx⟩ := mem_gradientStratum.mp ha
  exact h.not_ge (hx ▸ ZMod.cappedValuation_le _)

/-- A primitive coefficient vector lies in some gradient stratum exactly when its form has a
primitive zero. -/
theorem exists_mem_gradientStratum_iff {a : Monomials σ d → ZMod (p ^ r)} :
    (∃ e, a ∈ gradientStratum σ p r d e) ↔
      a ∈ primitiveVectors _ _ ∧ (primitiveZeros a).Nonempty := by
  constructor
  · rintro ⟨e, ha⟩
    obtain ⟨ha, x, hx, -⟩ := mem_gradientStratum.mp ha
    exact ⟨ha, x, hx⟩
  · rintro ⟨ha, x, hx⟩
    exact ⟨_, mem_gradientStratum.mpr ⟨ha, x, hx, rfl⟩⟩

/-- **The gradient strata cover the locally soluble forms (5.18).** The strata `e = 0, …, r` cover
the primitive coefficient vectors modulo `p ^ r` whose form has a primitive zero. They overlap in
general, so their cardinalities do not add up to the number of such vectors. -/
theorem biUnion_range_gradientStratum :
    (range (r + 1)).biUnion (gradientStratum σ p r d) =
      (primitiveVectors _ _).filter fun a ↦ (primitiveZeros a).Nonempty := by
  ext a
  rw [mem_biUnion, mem_filter, ← exists_mem_gradientStratum_iff]
  refine ⟨fun ⟨e, _, ha⟩ ↦ ⟨e, ha⟩, fun ⟨e, ha⟩ ↦ ⟨e, mem_range.mpr ?_, ha⟩⟩
  by_contra! h
  rw [gradientStratum_eq_empty_of_lt (Nat.lt_of_succ_le h)] at ha
  exact notMem_empty a ha

/-- Scaling the coefficient vector by a unit does not change the gradient strata it lies in, which
therefore depend only on the hypersurface `f_a = 0`. -/
theorem smul_mem_gradientStratum_iff {u : ZMod (p ^ r)} (hu : IsUnit u)
    {a : Monomials σ d → ZMod (p ^ r)} :
    u • a ∈ gradientStratum σ p r d e ↔ a ∈ gradientStratum σ p r d e := by
  have hgrad (x : σ → ZMod (p ^ r)) :
      (fun i ↦ eval x (pderiv i (form (u • a)))) = u • fun i ↦ eval x (pderiv i (form a)) := by
    funext i
    simp [form_smul, smul_eval]
  have hprim : u • a ∈ primitiveVectors _ _ ↔ a ∈ primitiveVectors _ _ := by
    simpa only [mem_primitiveVectors, IsUnit.unit_spec, Units.smul_def] using
      Units.isUnimodular_smul_iff hu.unit (m := a)
  simp only [mem_gradientStratum, hprim, primitiveZeros_smul_of_isUnit hu, hgrad,
    ZMod.cappedValuation_smul_of_isUnit hu]

end Stratum

section LowerBound

variable {r d e : ℕ}

/-- **Primitive zeros near a zero of gradient valuation `e`.** Let `p` be prime. If the form `f_a`
in the variables `σ` has a primitive zero `x` modulo `p ^ r` at which the gradient has capped
valuation `e`, then `f_a` has at least `p ^ ((r - e - 1)(#σ - 1))` primitive zeros modulo `p ^ r`,
in the form `p ^ (r (#σ - 1)) ≤ p ^ ((e + 1)(#σ - 1)) · #{b primitive : f_a(b) = 0}`. -/
theorem pow_le_pow_mul_card_primitiveZeros_of_cappedValuation_eq [hp : Fact p.Prime]
    {a : Monomials σ d → ZMod (p ^ r)} {x : σ → ZMod (p ^ r)} (hx : x ∈ primitiveZeros a)
    (hxe : ZMod.cappedValuation (fun i ↦ eval x (pderiv i (form a))) = e) :
    p ^ (r * (Fintype.card σ - 1)) ≤
      p ^ ((e + 1) * (Fintype.card σ - 1)) * #(primitiveZeros a) := by
  rcases (hxe ▸ ZMod.cappedValuation_le _ : e ≤ r).eq_or_lt with rfl | her
  · -- At the top stratum `e = r`, the zero `x` alone suffices.
    calc p ^ (e * (Fintype.card σ - 1))
        ≤ p ^ ((e + 1) * (Fintype.card σ - 1)) * 1 := by
          rw [mul_one]
          exact Nat.pow_le_pow_right hp.out.pos (Nat.mul_le_mul_right _ e.le_succ)
      _ ≤ _ := Nat.mul_le_mul_left _ (card_pos.mpr ⟨x, hx⟩)
  -- Below the cap, lift `a` and `x` to an integral form `F` and an integral point `x'`.
  set F : MvPolynomial σ ℤ := form fun m ↦ ((a m).val : ℤ)
  set x' : σ → ℤ := fun i ↦ ((x i).val : ℤ)
  have hmap : map (Int.castRingHom (ZMod (p ^ r))) F = form a := by
    rw [map_form]
    congr 1
    funext m
    simp
  have hF (b : σ → ZMod (p ^ r)) : aeval b F = eval b (form a) := by
    rw [aeval_eq_eval₂_intCastRingHom, ← eval_map, hmap]
  have hxx : (fun j ↦ (x' j : ZMod (p ^ r))) = x := funext fun j ↦ by simp [x']
  have hgrad (i : σ) : eval x (pderiv i (form a)) = (eval x' (pderiv i F) : ZMod (p ^ r)) := by
    rw [← aeval_intCast_eq_intCast_eval, hxx, aeval_eq_eval₂_intCastRingHom, ← eval_map,
      ← pderiv_map, hmap]
  -- The gradient of `F` at `x'` has `p`-adic valuation exactly `e`, and `F(x') ≡ 0 mod p ^ r`.
  obtain ⟨hdvd, hndvd⟩ := (ZMod.cappedValuation_eq_iff_natCast_pow_dvd_of_lt _ her).mp hxe
  simp only [hgrad, ZMod.natCast_pow_dvd_intCast_iff her.le,
    ZMod.natCast_pow_dvd_intCast_iff (Nat.succ_le_of_lt her)] at hdvd hndvd
  have hFx : (p : ℤ) ^ r ∣ eval x' F := by
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← aeval_intCast_eq_intCast_eval, hxx,
      hF]
    exact (mem_primitiveZeros.mp hx).2
  -- The solutions congruent to `x'` modulo `p ^ (e + 1)` are primitive zeros of `f_a`.
  refine (pow_le_pow_mul_card_gradientValuationSolutions her hdvd hndvd
    ((pow_dvd_pow _ (min_le_left _ _)).trans hFx)).trans
    (Nat.mul_le_mul_left _ (card_le_card fun b hb ↦ ?_))
  rw [mem_gradientValuationSolutions_iff_of_dvd_of_not_dvd her hdvd hndvd, hF,
    Int.cast_zero] at hb
  refine mem_primitiveZeros.mpr ⟨mem_primitiveVectors_of_natCast_pow_dvd_sub e.succ_ne_zero
    (mem_primitiveZeros.mp hx).1 fun i ↦ ?_, hb.2⟩
  simpa [x'] using hb.1 i

/-- **The local density is bounded below on a gradient stratum.** Let `p` be prime. If the
coefficient vector `a` of a form in `n + 1` variables lies in the gradient stratum
`R^{(e)}(p ^ r)`, that is `f_a` has a primitive zero modulo `p ^ r` at which the gradient has capped
valuation `e`, then `σ(a; p ^ r) ≥ p ^ (-(e + 1) n)`. -/
theorem inv_pow_le_localDensity_of_mem_gradientStratum [Fact p.Prime] {n : ℕ}
    {a : Monomials (Fin (n + 1)) d → ZMod (p ^ r)}
    (ha : a ∈ gradientStratum (Fin (n + 1)) p r d e) :
    ((p : ℝ) ^ ((e + 1) * n))⁻¹ ≤ localDensity a := by
  obtain ⟨-, x, hx, hxe⟩ := mem_gradientStratum.mp ha
  have h := pow_le_pow_mul_card_primitiveZeros_of_cappedValuation_eq hx hxe
  rw [Fintype.card_fin, Nat.add_sub_cancel] at h
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  rw [localDensity_def, ZMod.card, Nat.cast_pow, ← pow_mul, inv_le_iff_one_le_mul₀ (by positivity),
    div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
  exact_mod_cast h.trans_eq (mul_comm _ _)

end LowerBound

end TauCeti.FormDensity
