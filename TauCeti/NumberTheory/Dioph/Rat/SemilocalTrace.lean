/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Dioph.Rat.QuaternionTrace
public import TauCeti.NumberTheory.Quaternion.Ramification.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.Algebra.Group.Even
import TauCeti.Data.ZMod.Two
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic
import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.Discriminant
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.LocalField.QuadraticForm.Representation
import TauCeti.NumberTheory.NumberField.Global.Approximation.Rat
import TauCeti.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.NumberTheory.Padics.SerreSigns
import TauCeti.NumberTheory.Padics.Squares
import TauCeti.NumberTheory.QuadraticForm.Global.Isotropy
import TauCeti.NumberTheory.QuadraticForm.Global.Predicates
import TauCeti.NumberTheory.Quaternion.Definite
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# The local trace and semilocal integrality theorem over `ℚ`

This file determines the quaternion trace set `TauCeti.quaternionTraceSet a b` ($S_{a,b}$) and the
semilocal trace set `TauCeti.semilocalTraceSet a b` ($T_{a,b} = S_{a,b} + S_{a,b}$) for
`a, b : ℚˣ`:

* Over `ℝ`, when `a < 0` and `b < 0`, `S_{a,b} = [-2, 2]`; otherwise `S_{a,b} = ℝ`.
* Over any nonarchimedean local field `K` with `2` invertible, if `(a, b)_K = -1`, then
  `t ∈ S_{a,b}` if and only if `t² - 4 = 0` or `t² - 4` is not a square in `K`; otherwise
  `S_{a,b} = K`.
* Over `ℚ`, Hasse–Minkowski identifies `S_{a,b}` as the intersection of its local counterparts,
  and weak approximation shows that `T_{a,b}` consists of the rationals that are `p`-adically
  integral at every prime `p` where `ℍ[ℚ,a,b]` ramifies, together with the real bound `|x| ≤ 4`
  when `a < 0` and `b < 0`.
* For a sum `T_{a,b} + T_{c,d}` with at least one of `a, b, c, d` positive, the real restriction
  disappears and `T_{a,b} + T_{c,d}` consists of the rationals that are `p`-adically integral at
  every prime where both `ℍ[ℚ,a,b]` and `ℍ[ℚ,c,d]` ramify.

## Main results

* `TauCeti.mem_quaternionTraceSet_real_iff_of_neg` and
  `TauCeti.quaternionTraceSet_real_eq_univ_of_pos`: the real trace set.
* `TauCeti.mem_quaternionTraceSet_iff_of_hilbertSymbol_eq_neg_one`: the trace set over a
  nonarchimedean local field in which `2` is invertible, when `(a, b)_K = -1`.
* `TauCeti.mem_quaternionTraceSet_rat_iff_local` and `TauCeti.mem_quaternionTraceSet_rat_iff`:
  Hasse–Minkowski characterization of `S_{a,b}` over `ℚ`.
* `TauCeti.mem_semilocalTraceSet_rat_iff`, `TauCeti.mem_semilocalTraceSet_iff_of_pos`,
  `TauCeti.mem_semilocalTraceSet_iff_of_neg`,
  `TauCeti.semilocalTraceSet_eq_univ_of_ramifiedFinitePlaces_eq_empty`, and
  `TauCeti.mem_semilocalTraceUnits_rat_iff`: Koenigsmann's characterization of `T_{a,b}` and
  `T_{a,b}ˣ`.
* `TauCeti.mem_add_semilocalTraceSet_iff`: the intersection formula for `T_{a,b} + T_{c,d}`.

## References

* J. Koenigsmann, *Defining `ℤ` in `ℚ`*, Ann. of Math. 183 (2016), Proposition 6, pp. 76–78, and
  Remark 8(a), pp. 79–80.
-/

public section

open IsDedekindDomain NumberField NumberField.InfinitePlace QuadraticMap
open scoped Quaternion Pointwise

namespace TauCeti

/-! ### Local trace sets over `ℝ` -/

/-- Over `ℝ`, when both `a` and `b` are negative, `t ∈ S_{a,b}` if and only if `|t| ≤ 2`. -/
theorem mem_quaternionTraceSet_real_iff_of_neg {a b : ℝ} (ha : a < 0) (hb : b < 0) (t : ℝ) :
    t ∈ quaternionTraceSet a b ↔ |t| ≤ 2 := by
  rw [mem_quaternionTraceSet_iff_exists_coords]
  constructor
  · rintro ⟨x₁, x₂, x₃, x₄, rfl, h⟩
    have hx₁ : x₁ ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg x₂, sq_nonneg x₃, sq_nonneg x₄, mul_pos_of_neg_of_neg ha hb]
    have ht : (2 * x₁) ^ 2 ≤ 2 ^ 2 := by nlinarith
    exact abs_le_of_sq_le_sq ht (by norm_num)
  · intro ht
    have hnonneg : 0 ≤ (1 - (t / 2) ^ 2) / (-a) :=
      div_nonneg (by nlinarith [abs_le.mp ht]) (by linarith)
    refine ⟨t / 2, Real.sqrt ((1 - (t / 2) ^ 2) / (-a)), 0, 0, by ring, ?_⟩
    rw [Real.sq_sqrt hnonneg]
    have ha0 : a ≠ 0 := ha.ne
    field_simp
    ring

/-- Over `ℝ`, when `a` or `b` is positive, `S_{a,b} = ℝ`. -/
theorem quaternionTraceSet_real_eq_univ_of_pos {a b : ℝˣ} (h : 0 < (a : ℝ) ∨ 0 < (b : ℝ)) :
    quaternionTraceSet (a : ℝ) b = Set.univ := by
  let : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  exact quaternionTraceSet_eq_univ_of_hilbertSymbol_eq_one
    ((hilbertSymbol_real_eq_one_iff a b).mpr h)

/-! ### Local trace sets over a nonarchimedean local field -/

/-- Over a nonarchimedean local field `K` with `2` invertible, if `ℍ[K,a,b]` is a division algebra
(equivalently `(a, b)_K = -1`), then `t ∈ S_{a,b}` if and only if `t² - 4 = 0` or `t² - 4` is not
a square in `K`. -/
theorem mem_quaternionTraceSet_iff_of_hilbertSymbol_eq_neg_one {K : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Invertible (2 : K)]
    {a b : Kˣ} (hab : hilbertSymbol a b = -1) (t : K) :
    t ∈ quaternionTraceSet (a : K) b ↔ t ^ 2 - 4 = 0 ∨ ¬IsSquare (t ^ 2 - 4) := by
  have h2 : (2 : K) ≠ 0 := Invertible.ne_zero 2
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  rw [mem_quaternionTraceSet_iff_represents]
  have hrel : (t / 2) ^ 2 - 1 = 0 ↔ t ^ 2 - 4 = 0 := by
    have : t ^ 2 - 4 = 4 * ((t / 2) ^ 2 - 1) := by field_simp; ring
    rw [this, mul_eq_zero, or_iff_right h4]
  by_cases hz : t ^ 2 - 4 = 0
  · rw [hrel.mpr hz]; exact ⟨fun _ ↦ Or.inl hz, fun _ ↦ represents_zero _⟩
  let c : Kˣ := Units.mk0 ((t / 2) ^ 2 - 1) (mt hrel.mp hz)
  let w : Fin 3 → Kˣ := ![a, b, -(a * b)]
  let Q : QuadraticForm K (Fin 3 → K) := weightedSumSquares K (fun i ↦ (w i : K))
  have hQw : Q = weightedSumSquares K ![(a : K), b, -((a : K) * b)] := by congr 1
  have hQnd : Q.Nondegenerate :=
    nondegenerate_weightedSumSquares_iff.mpr fun i ↦ (w i).isUnit.isRegular
  have hQaniso : Q.Anisotropic :=
    hQw ▸ (hilbertSymbol_eq_neg_one_iff_anisotropic_weightedSumSquares_neg_mul a b).mp hab
  have hdiscr : RegularFormClass.discr (formClass Q hQnd) = squareClass (-1 : Kˣ) := by
    rw [discr_formClass_weightedSumSquares w hQnd, Fin.prod_univ_three]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hunit : a * b * -(a * b) = (a * b) ^ 2 * (-1) := Units.ext (by push_cast; ring)
    rw [hunit, squareClass_sq_mul]
  have hiff : c ∉ Q.unitValueSet ↔ IsSquare (c : K) := by
    rw [QuadraticForm.notMem_unitValueSet_iff_anisotropic_and_squareClass_eq_of_finrank_eq_three
      Q hQnd (Module.finrank_fin_fun K) c, hdiscr, and_iff_right hQaniso]
    have hneg : squareClass (-1 : Kˣ) + squareClass (-1 : Kˣ) = 0 := by
      rw [← squareClass_mul, neg_one_mul, neg_neg, squareClass_one]
    rw [hneg, squareClass_eq_zero_iff, Units.isSquare_coe_iff]
  have hsq_eq : IsSquare (t ^ 2 - 4) ↔ IsSquare (c : K) := by
    have : t ^ 2 - 4 = (2 : K) ^ 2 * c := by simp only [c, Units.val_mk0]; field_simp; ring
    rw [this, (IsUnit.mk0 _ h2).isSquare_sq_mul_iff]
  rw [← hQw, show (t / 2) ^ 2 - 1 = (c : K) from rfl, ← mem_unitValueSet,
    or_iff_right hz, hsq_eq]
  exact (not_iff_comm.mp hiff).symm

/-! ### `p`-adic integrality and local sum decomposition -/

private theorem coe_sq_sub_four {p : ℕ} [Fact p.Prime] (u : ℤ_[p]) :
    ((u ^ 2 - 4 : ℤ_[p]) : ℚ_[p]) = (u : ℚ_[p]) ^ 2 - 4 := by
  rw [PadicInt.coe_sub, PadicInt.coe_pow]
  norm_cast

private theorem norm_le_one_of_sq_sub_four_eq_zero_or_not_isSquare {p : ℕ} [Fact p.Prime]
    {t : ℚ_[p]} (ht : t ^ 2 - 4 = 0 ∨ ¬IsSquare (t ^ 2 - 4)) : ‖t‖ ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have ht0 : t ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hgt)
  have ht2_gt : 1 < ‖t ^ 2‖ := by rw [norm_pow]; nlinarith
  have h4_le : ‖(4 : ℚ_[p])‖ ≤ 1 := by
    rw [show (4 : ℚ_[p]) = ((4 : ℤ) : ℚ_[p]) by norm_num]; exact Padic.norm_int_le_one 4
  have hne : t ^ 2 - 4 ≠ 0 := fun h ↦ by
    have : ‖t ^ 2‖ = ‖(4 : ℚ_[p])‖ := by rw [sub_eq_zero.mp h]
    linarith
  have hc_norm : ‖-(t⁻¹) ^ 2‖ < 1 := by
    rw [norm_neg, norm_pow, norm_inv]
    have hinv : ‖t‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
    nlinarith [inv_nonneg.mpr (norm_nonneg t)]
  let c : ℤ_[p] := Padic.lift (-(t⁻¹) ^ 2) hc_norm.le
  have hc : c ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits, PadicInt.norm_def, PadicInt.coe_lift]
    exact hc_norm
  have h1 : IsSquare (1 + 4 * -(t⁻¹) ^ 2) := by
    have h := (HenselianRing.isSquare_one_add_four_mul_of_mem hc).map
      (PadicInt.Coe.ringHom (p := p))
    rwa [map_add, map_one, map_mul, map_ofNat, PadicInt.Coe.ringHom_apply, PadicInt.coe_lift] at h
  have hsq : IsSquare (t ^ 2 - 4) := by
    have heq : t ^ 2 - 4 = t ^ 2 * (1 + 4 * -(t⁻¹) ^ 2) := by field_simp; ring
    rw [heq, (IsUnit.mk0 t ht0).isSquare_sq_mul_iff]
    exact h1
  exact ht.elim hne fun hns ↦ hns hsq

private theorem not_isSquare_sq_sub_four_padicTwo_of_toZMod_eq_one {u : ℤ_[2]}
    (hu : PadicInt.toZMod u = 1) :
    ¬IsSquare ((u : ℚ_[2]) ^ 2 - 4) := by
  have hu_unit : IsUnit u := (isUnit_map_iff PadicInt.toZMod u).mp (hu ▸ isUnit_one)
  have hm : PadicInt.toZModPow 3 (u ^ 2 - 4) = 5 := by
    rw [map_sub, map_pow, _root_.sq, PadicInt.isUnit_iff_toZModPow_three_mul_self.mp hu_unit,
      map_ofNat]
    decide
  have hunit : IsUnit (u ^ 2 - 4) := (isUnit_map_iff PadicInt.toZMod _).mp
    (isUnit_iff_ne_zero.mpr (by rw [map_sub, map_pow, hu, map_ofNat]; decide))
  intro hsq
  have hmem := (isSquare_coe_iff_mem_unitsPrincipal_three hunit.unit).mp
    (by rwa [IsUnit.unit_spec, coe_sq_sub_four u])
  rw [mem_unitsPrincipal_iff_toZModPow, IsUnit.unit_spec, hm] at hmem
  revert hmem; decide

private theorem exists_not_isSquare_sq_sub_four_padicTwo {x : ℚ_[2]} (hx : ‖x‖ ≤ 1) :
    ∃ s : ℚ_[2], ¬IsSquare (s ^ 2 - 4) ∧ ¬IsSquare ((x - s) ^ 2 - 4) := by
  let x₀ : ℤ_[2] := Padic.lift x hx
  have hx₀ : (x₀ : ℚ_[2]) = x := PadicInt.coe_lift hx
  have hneg4 : ¬IsSquare (-4 : ℚ_[2]) := by
    rw [show (-4 : ℚ_[2]) = (2 : ℚ_[2]) ^ 2 * (-1) by norm_num,
      (IsUnit.mk0 (2 : ℚ_[2]) (by norm_num)).isSquare_sq_mul_iff]
    exact Padic.not_isSquare_neg_one_of_mod_four_ne_one 2 (by decide)
  rcases ZMod.eq_zero_or_eq_one (PadicInt.toZMod x₀) with h0 | h1
  · refine ⟨1, ?_, ?_⟩
    · simpa using not_isSquare_sq_sub_four_padicTwo_of_toZMod_eq_one (u := 1) (by simp)
    · have hu : PadicInt.toZMod (x₀ - 1) = 1 := by rw [map_sub, h0, map_one]; decide
      have hsub := not_isSquare_sq_sub_four_padicTwo_of_toZMod_eq_one hu
      rwa [PadicInt.coe_sub, PadicInt.coe_one, hx₀] at hsub
  · refine ⟨0, by simpa using hneg4, ?_⟩
    simpa [hx₀] using not_isSquare_sq_sub_four_padicTwo_of_toZMod_eq_one h1

private theorem not_isSquare_sq_sub_four_of_not_isSquare_toZMod {p : ℕ} [Fact p.Prime]
    {u : ℤ_[p]} (hns : ¬IsSquare ((PadicInt.toZMod u) ^ 2 - 4)) :
    ¬IsSquare ((u : ℚ_[p]) ^ 2 - 4) := by
  intro hsq
  apply hns
  have : IsIntegrallyClosedIn ℤ_[p] ℚ_[p] :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn ℚ_[p]).mp inferInstance
  have hsq' : IsSquare (u ^ 2 - 4) :=
    (IsIntegrallyClosedIn.isSquare_algebraMap_iff (R := ℤ_[p]) (A := ℚ_[p])).mp
      (by rwa [PadicInt.algebraMap_apply, coe_sq_sub_four u])
  simpa [map_sub, map_pow, map_ofNat] using hsq'.map PadicInt.toZMod

private theorem not_isSquare_sq_sub_four_of_eq_two_mul_add_p_mul {p : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) {ε c u : ℤ_[p]} (hε : ε ^ 2 = 1) (hc : PadicInt.toZMod c ≠ 0)
    (hu : u = 2 * ε + (p : ℤ_[p]) * c) :
    ¬IsSquare ((u : ℚ_[p]) ^ 2 - 4) := by
  have hfac : u ^ 2 - 4 = (p : ℤ_[p]) * (c * (4 * ε + (p : ℤ_[p]) * c)) := by
    rw [hu]; linear_combination 4 * hε
  have hz_unit : PadicInt.toZMod (c * (4 * ε + (p : ℤ_[p]) * c)) ≠ 0 := by
    have hpz : PadicInt.toZMod (p : ℤ_[p]) = 0 := by simp
    rw [map_mul, map_add, map_mul, map_mul, map_ofNat, hpz, zero_mul, add_zero]
    have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
    have h4 : (4 : ZMod p) ≠ 0 := by rw [show (4 : ZMod p) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
    have hε0 : PadicInt.toZMod ε ≠ 0 := fun h0 ↦ by
      have := congrArg PadicInt.toZMod hε
      rw [map_pow, h0, zero_pow (by norm_num), map_one] at this
      exact zero_ne_one this
    exact mul_ne_zero hc (mul_ne_zero h4 hε0)
  have hunit : IsUnit (c * (4 * ε + (p : ℤ_[p]) * c)) :=
    (isUnit_map_iff PadicInt.toZMod _).mp (isUnit_iff_ne_zero.mpr hz_unit)
  have hcoe : (u : ℚ_[p]) ^ 2 - 4 =
      (p : ℚ_[p]) * ((c * (4 * ε + (p : ℤ_[p]) * c) : ℤ_[p]) : ℚ_[p]) := by
    rw [← coe_sq_sub_four u, hfac, PadicInt.coe_mul, PadicInt.coe_natCast]
  have hnorm : ‖(u : ℚ_[p]) ^ 2 - 4‖ = ‖(p : ℚ_[p])‖ := by
    rw [hcoe, norm_mul, ← PadicInt.norm_def,
      show ‖c * (4 * ε + (p : ℤ_[p]) * c)‖ = 1 from
        by simpa [IsUnit.unit_spec] using PadicInt.norm_units hunit.unit,
      mul_one]
  exact Padic.not_isSquare_of_odd_valuation_of_norm_eq
    (by rw [Padic.valuation_p]; exact odd_one) hnorm

private theorem two_mul_card_goodResidues_gt {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    p < 2 * (Finset.univ.filter fun t : ZMod p ↦ t = 2 ∨ t = -2 ∨ ¬IsSquare (t ^ 2 - 4)).card := by
  classical
  let B : Finset (ZMod p) := Finset.univ.filter fun t ↦ t = 2 ∨ t = -2 ∨ ¬IsSquare (t ^ 2 - 4)
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have h2ne : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero hchar
  have htwo_ne : (2 : ZMod p) ≠ -2 := fun h ↦ mul_ne_zero h2ne h2ne (by linear_combination h)
  have hchi_sum : ∑ t : ZMod p, quadraticChar (ZMod p) (t ^ 2 - 4) = -1 := by
    have h := sum_quadraticChar_add_mul_add hchar (2 : ZMod p) (-2)
    rw [ite_eq_right htwo_ne] at h
    convert h using 2 with t
    rw [← map_mul]; congr 1; ring
  have hsub : Bᶜ ⊆ Finset.univ.filter fun t : ZMod p ↦ quadraticChar (ZMod p) (t ^ 2 - 4) = 1 := by
    intro t ht
    simp only [B, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or, not_not] at ht
    have hne : t ^ 2 - 4 ≠ 0 := fun h0 ↦
      (mul_eq_zero.mp (by linear_combination h0 : (t - 2) * (t + 2) = 0)).elim
        (fun h ↦ ht.1 (sub_eq_zero.mp h)) (fun h ↦ ht.2.1 (eq_neg_of_add_eq_zero_left h))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (quadraticChar_one_iff_isSquare hne).mpr ht.2.2⟩
  have hcompl_le : 2 * (Bᶜ.card : ℤ) ≤ (p : ℤ) - 1 := calc
    2 * (Bᶜ.card : ℤ)
      ≤ 2 * ((Finset.univ.filter fun t : ZMod p ↦
          quadraticChar (ZMod p) (t ^ 2 - 4) = 1).card : ℤ) := by
        exact_mod_cast Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)
    _ = ∑ t : ZMod p, 2 * (if quadraticChar (ZMod p) (t ^ 2 - 4) = 1 then (1 : ℤ) else 0) := by
        rw [← Finset.mul_sum, Finset.sum_boole]
    _ = ∑ t : ZMod p, (1 + quadraticChar (ZMod p) (t ^ 2 - 4) -
          if t ^ 2 - 4 = 0 then (1 : ℤ) else 0) := by
        congr 1; funext t; exact two_mul_ite_quadraticChar_eq_one (t ^ 2 - 4)
    _ ≤ ∑ t : ZMod p, (1 + quadraticChar (ZMod p) (t ^ 2 - 4)) := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        split_ifs <;> omega
    _ = (p : ℤ) - 1 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card p, hchi_sum]
        norm_num; ring
  have hsum : (B.card : ℤ) + (Bᶜ.card : ℤ) = p := by
    exact_mod_cast (by simp [ZMod.card p] : B.card + Bᶜ.card = p)
  have hlt : p < 2 * B.card := by exact_mod_cast (by omega : (p : ℤ) < 2 * B.card)
  convert hlt

private theorem exists_add_eq_mem_goodResidues {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (a : ZMod p) :
    ∃ t₁ t₂ : ZMod p, t₁ + t₂ = a ∧
      (t₁ = 2 ∨ t₁ = -2 ∨ ¬IsSquare (t₁ ^ 2 - 4)) ∧
      (t₂ = 2 ∨ t₂ = -2 ∨ ¬IsSquare (t₂ ^ 2 - 4)) := by
  classical
  let B : Finset (ZMod p) := Finset.univ.filter fun t ↦ t = 2 ∨ t = -2 ∨ ¬IsSquare (t ^ 2 - 4)
  have hB_big : p < 2 * B.card := two_mul_card_goodResidues_gt hp
  have hcard_im : (B.image fun t ↦ a - t).card = B.card :=
    Finset.card_image_of_injective _ (fun _ _ hxy ↦ by linear_combination -hxy)
  have hinter : (B ∩ B.image (fun t ↦ a - t)).Nonempty :=
    Finset.inter_nonempty_of_card_lt_card_add_card (Finset.subset_univ _) (Finset.subset_univ _)
      (by rw [Finset.card_univ, ZMod.card p, hcard_im]; omega)
  obtain ⟨t₁, ht₁⟩ := hinter
  rw [Finset.mem_inter, Finset.mem_image] at ht₁
  obtain ⟨ht₁B, t₂, ht₂B, hsub⟩ := ht₁
  exact ⟨t₁, t₂, by rw [← hsub]; ring, (Finset.mem_filter.mp ht₁B).2, (Finset.mem_filter.mp ht₂B).2⟩

private theorem exists_not_isSquare_sq_sub_four_both_pm_two {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (x₀ : ℤ_[p]) {ε₁ ε₂ : ℤ_[p]} (hε₁ : ε₁ ^ 2 = 1) (hε₂ : ε₂ ^ 2 = 1)
    (hdvd : (p : ℤ_[p]) ∣ x₀ - (2 * ε₁ + 2 * ε₂)) :
    ∃ s : ℚ_[p], ¬IsSquare (s ^ 2 - 4) ∧ ¬IsSquare (((x₀ : ℚ_[p]) - s) ^ 2 - 4) := by
  obtain ⟨k, hk⟩ := hdvd
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  have hlt : ({0, PadicInt.toZMod k} : Finset (ZMod p)).card <
      (Finset.univ : Finset (ZMod p)).card := by
    rw [Finset.card_univ, ZMod.card p]; exact lt_of_le_of_lt Finset.card_le_two (by omega)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  let c₀ : ℤ_[p] := (c.val : ℤ_[p])
  have hc₀ : PadicInt.toZMod c₀ = c := by simp [c₀]
  let s₀ : ℤ_[p] := 2 * ε₁ + (p : ℤ_[p]) * c₀
  have hx₀s : x₀ - s₀ = 2 * ε₂ + (p : ℤ_[p]) * (k - c₀) := by dsimp only [s₀]; linear_combination hk
  have hkc : PadicInt.toZMod (k - c₀) ≠ 0 := by rw [map_sub, hc₀, sub_ne_zero]; exact Ne.symm hc.2
  refine ⟨s₀, not_isSquare_sq_sub_four_of_eq_two_mul_add_p_mul hp hε₁ (hc₀ ▸ hc.1) rfl, ?_⟩
  rw [← PadicInt.coe_sub]
  exact not_isSquare_sq_sub_four_of_eq_two_mul_add_p_mul hp hε₂ hkc hx₀s

private theorem exists_not_isSquare_sq_sub_four_mixed {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (x₀ : ℤ_[p]) {ε : ℤ_[p]} (hε : ε ^ 2 = 1)
    (hns : ¬IsSquare ((PadicInt.toZMod (x₀ - 2 * ε)) ^ 2 - 4)) :
    ∃ s : ℚ_[p], ¬IsSquare (s ^ 2 - 4) ∧ ¬IsSquare (((x₀ : ℚ_[p]) - s) ^ 2 - 4) := by
  let s₀ : ℤ_[p] := 2 * ε + (p : ℤ_[p]) * 1
  have hto : PadicInt.toZMod (x₀ - s₀) = PadicInt.toZMod (x₀ - 2 * ε) := by
    simp [s₀]
  refine ⟨s₀, not_isSquare_sq_sub_four_of_eq_two_mul_add_p_mul hp hε (by simp) rfl, ?_⟩
  rw [← PadicInt.coe_sub]
  exact not_isSquare_sq_sub_four_of_not_isSquare_toZMod (hto ▸ hns)

private theorem exists_not_isSquare_sq_sub_four_odd {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {x : ℚ_[p]} (hx : ‖x‖ ≤ 1) :
    ∃ s : ℚ_[p], ¬IsSquare (s ^ 2 - 4) ∧ ¬IsSquare ((x - s) ^ 2 - 4) := by
  let x₀ : ℤ_[p] := Padic.lift x hx
  have hx₀ : (x₀ : ℚ_[p]) = x := PadicInt.coe_lift hx
  obtain ⟨t₁, t₂, hsum, ht₁, ht₂⟩ := exists_add_eq_mem_goodResidues hp (PadicInt.toZMod x₀)
  have lift_eps {t : ZMod p} (ht : t = 2 ∨ t = -2) :
      ∃ ε : ℤ_[p], ε ^ 2 = 1 ∧ PadicInt.toZMod (2 * ε) = t := by
    rcases ht with rfl | rfl
    · exact ⟨1, one_pow 2, by rw [mul_one, map_ofNat]⟩
    · exact ⟨-1, by ring, by rw [mul_neg, mul_one, map_neg, map_ofNat]⟩
  rw [← hx₀]
  by_cases h₁ : t₁ = 2 ∨ t₁ = -2
  · obtain ⟨ε₁, hε₁, hε₁t⟩ := lift_eps h₁
    by_cases h₂ : t₂ = 2 ∨ t₂ = -2
    · obtain ⟨ε₂, hε₂, hε₂t⟩ := lift_eps h₂
      exact exists_not_isSquare_sq_sub_four_both_pm_two hp x₀ hε₁ hε₂ (by
        rw [← PadicInt.toZMod_eq_zero_iff_dvd, map_sub, map_add, hε₁t, hε₂t, hsum, sub_self])
    · have hns₂ : ¬IsSquare (t₂ ^ 2 - 4) := (ht₂.resolve_left (by tauto)).resolve_left (by tauto)
      have hto : PadicInt.toZMod (x₀ - 2 * ε₁) = t₂ := by rw [map_sub, hε₁t, ← hsum]; ring
      exact exists_not_isSquare_sq_sub_four_mixed hp x₀ hε₁ (hto ▸ hns₂)
  · have hns₁ : ¬IsSquare (t₁ ^ 2 - 4) := (ht₁.resolve_left (by tauto)).resolve_left (by tauto)
    by_cases h₂ : t₂ = 2 ∨ t₂ = -2
    · obtain ⟨ε₂, hε₂, hε₂t⟩ := lift_eps h₂
      have hto : PadicInt.toZMod (x₀ - 2 * ε₂) = t₁ := by rw [map_sub, hε₂t, ← hsum]; ring
      obtain ⟨s, hs₁, hs₂⟩ := exists_not_isSquare_sq_sub_four_mixed hp x₀ hε₂ (hto ▸ hns₁)
      exact ⟨(x₀ : ℚ_[p]) - s, hs₂, by simpa only [sub_sub_cancel] using hs₁⟩
    · have hns₂ : ¬IsSquare (t₂ ^ 2 - 4) := (ht₂.resolve_left (by tauto)).resolve_left (by tauto)
      let s₀ : ℤ_[p] := (t₁.val : ℤ_[p])
      have hto₁ : PadicInt.toZMod s₀ = t₁ := by simp [s₀]
      have hto₂ : PadicInt.toZMod (x₀ - s₀) = t₂ := by rw [map_sub, hto₁, ← hsum]; ring
      refine ⟨s₀, not_isSquare_sq_sub_four_of_not_isSquare_toZMod (hto₁ ▸ hns₁), ?_⟩
      rw [← PadicInt.coe_sub]
      exact not_isSquare_sq_sub_four_of_not_isSquare_toZMod (hto₂ ▸ hns₂)

private theorem exists_not_isSquare_sq_sub_four_and_not_isSquare_sub_sq_sub_four (p : ℕ)
    [Fact p.Prime] {x : ℚ_[p]} (hx : ‖x‖ ≤ 1) :
    ∃ s : ℚ_[p], ¬IsSquare (s ^ 2 - 4) ∧ ¬IsSquare ((x - s) ^ 2 - 4) := by
  rcases eq_or_ne p 2 with rfl | hp
  · exact exists_not_isSquare_sq_sub_four_padicTwo hx
  · exact exists_not_isSquare_sq_sub_four_odd hp hx

/-! ### Hasse–Minkowski characterization of `S_{a,b}` over `ℚ` -/

-- `Rat.HeightOneSpectrum.adicCompletion.padicEquiv` is stated for
-- `HeightOneSpectrum.instAlgebraAdicCompletion`, whereas elaboration on `v.adicCompletion ℚ` can
-- find `DivisionRing.toRatAlgebra`; we pin the instance inside this helper.
private noncomputable def adicCompletionPadicEquiv (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.adicCompletion ℚ ≃+* ℚ_[Rat.HeightOneSpectrum.primesEquiv v] :=
  let _ : Algebra ℚ (v.adicCompletion ℚ) := HeightOneSpectrum.instAlgebraAdicCompletion _ ℚ v
  (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toAlgEquiv.toRingEquiv

private theorem represents_weightedSumSquares_map_iff_mem_quaternionTraceSet
    {B : Type*} [Field B] [Invertible (2 : B)] (φ : ℚ →+* B) (a b : ℚˣ) (t : ℚ) :
    Represents (weightedSumSquares B fun i ↦ φ (![(a : ℚ), b, -((a : ℚ) * b)] i))
        (φ ((t / 2) ^ 2 - 1)) ↔
      (t : B) ∈ quaternionTraceSet (a : B) b := by
  rw [mem_quaternionTraceSet_iff_represents]
  have hw : (fun i ↦ φ (![(a : ℚ), b, -((a : ℚ) * b)] i)) = ![(a : B), b, -((a : B) * b)] := by
    funext i
    fin_cases i
    · exact eq_ratCast φ (a : ℚ)
    · exact eq_ratCast φ (b : ℚ)
    · change φ (-((a : ℚ) * b)) = -((a : B) * b)
      rw [map_neg, map_mul, eq_ratCast, eq_ratCast]
  rw [hw]
  simp only [map_sub, map_pow, map_div₀, map_one, map_ofNat, eq_ratCast]

/-- A rational number belongs to `S_{a,b}` over `ℚ` if and only if it belongs to `S_{a,b}` over
`ℚ_[p]` for every prime `p` and over `ℝ`. -/
theorem mem_quaternionTraceSet_rat_iff_local (a b : ℚˣ) (t : ℚ) :
    t ∈ quaternionTraceSet (a : ℚ) b ↔
      (∀ (p : ℕ) [Fact p.Prime], (t : ℚ_[p]) ∈ quaternionTraceSet (a : ℚ_[p]) b) ∧
        (t : ℝ) ∈ quaternionTraceSet (a : ℝ) b := by
  let w : Fin 3 → ℚ := ![(a : ℚ), b, -((a : ℚ) * b)]
  rw [mem_quaternionTraceSet_iff_represents, QuadraticForm.represents_iff_locallyRepresentsScalar,
    QuadraticForm.locallyRepresentsScalar_weightedSumSquares_iff_of_ringEquiv
      adicCompletionPadicEquiv w]
  refine and_congr ?_ ?_
  · constructor
    · intro h p hp
      obtain ⟨v, hv⟩ := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).surjective ⟨p, hp.out⟩
      obtain rfl : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val hv
      let _ : Invertible (2 : ℚ_[Rat.HeightOneSpectrum.primesEquiv v]) :=
        invertibleOfNonzero two_ne_zero
      let φ : ℚ →+* ℚ_[Rat.HeightOneSpectrum.primesEquiv v] :=
        (adicCompletionPadicEquiv v).toRingHom.comp
          (@algebraMap ℚ (v.adicCompletion ℚ) _ _
            (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v))
      have hvv : Represents (weightedSumSquares ℚ_[Rat.HeightOneSpectrum.primesEquiv v]
          fun i ↦ φ (![(a : ℚ), b, -((a : ℚ) * b)] i)) (φ ((t / 2) ^ 2 - 1)) := by
        simpa only [φ, w, RingHom.comp_apply, RingEquiv.coe_toRingHom] using h v
      exact (represents_weightedSumSquares_map_iff_mem_quaternionTraceSet φ a b t).mp hvv
    · intro h v
      let _ : Fact (Rat.HeightOneSpectrum.primesEquiv v : ℕ).Prime :=
        ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩
      let _ : Invertible (2 : ℚ_[Rat.HeightOneSpectrum.primesEquiv v]) :=
        invertibleOfNonzero two_ne_zero
      let φ : ℚ →+* ℚ_[Rat.HeightOneSpectrum.primesEquiv v] :=
        (adicCompletionPadicEquiv v).toRingHom.comp
          (@algebraMap ℚ (v.adicCompletion ℚ) _ _
            (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v))
      have hvv := (represents_weightedSumSquares_map_iff_mem_quaternionTraceSet φ a b t).mpr (h _)
      simpa only [φ, w, RingHom.comp_apply, RingEquiv.coe_toRingHom] using hvv
  · exact ⟨fun h ↦ (represents_weightedSumSquares_map_iff_mem_quaternionTraceSet
        (embedding_of_isReal Rat.isReal_infinitePlace) a b t).mp
        (h ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩),
      fun h u ↦ (represents_weightedSumSquares_map_iff_mem_quaternionTraceSet
        (embedding_of_isReal u.property) a b t).mpr h⟩

/-- Over `ℚ`, `t ∈ S_{a,b}` if and only if at every prime `p` where `ℍ[ℚ,a,b]` ramifies,
`t² - 4` is zero or a nonsquare in `ℚ_[p]`, and `|t| ≤ 2` when `a` and `b` are both negative. -/
theorem mem_quaternionTraceSet_rat_iff (a b : ℚˣ) (t : ℚ) :
    t ∈ quaternionTraceSet (a : ℚ) b ↔
      (∀ (p : ℕ) [Fact p.Prime], QuaternionAlgebra.IsRamifiedAtPrime a b p →
          (t : ℚ_[p]) ^ 2 - 4 = 0 ∨ ¬IsSquare ((t : ℚ_[p]) ^ 2 - 4)) ∧
        ((a : ℚ) < 0 ∧ (b : ℚ) < 0 → |t| ≤ 2) := by
  rw [mem_quaternionTraceSet_rat_iff_local]
  refine and_congr (forall_congr' fun p ↦ forall_congr' fun _ ↦ ?_) ?_
  · let ap : ℚ_[p]ˣ := Units.map (algebraMap ℚ ℚ_[p]).toMonoidHom a
    let bp : ℚ_[p]ˣ := Units.map (algebraMap ℚ ℚ_[p]).toMonoidHom b
    have hap : (ap : ℚ_[p]) = (a : ℚ_[p]) := by simp [ap]
    have hbp : (bp : ℚ_[p]) = (b : ℚ_[p]) := by simp [bp]
    by_cases hram : QuaternionAlgebra.IsRamifiedAtPrime a b p
    · have hsym : hilbertSymbol ap bp = -1 := by
        simpa [QuaternionAlgebra.isRamifiedAtPrime_def, ap, bp] using hram
      rw [← hap, ← hbp, mem_quaternionTraceSet_iff_of_hilbertSymbol_eq_neg_one hsym]
      exact ⟨fun h _ ↦ h, fun h ↦ h hram⟩
    · have h1 : hilbertSymbol ap bp = 1 :=
        (Int.units_eq_one_or (hilbertSymbol ap bp)).resolve_right
          (by simpa [QuaternionAlgebra.isRamifiedAtPrime_def, ap, bp] using hram)
      simp only [hram, IsEmpty.forall_iff, iff_true]
      rw [← hap, ← hbp, quaternionTraceSet_eq_univ_of_hilbertSymbol_eq_one h1]
      exact Set.mem_univ _
  · by_cases hneg : (a : ℚ) < 0 ∧ (b : ℚ) < 0
    · rw [mem_quaternionTraceSet_real_iff_of_neg
        (by exact_mod_cast hneg.1) (by exact_mod_cast hneg.2)]
      exact ⟨fun h _ ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h hneg⟩
    · have hpos : 0 < (a : ℝ) ∨ 0 < (b : ℝ) := by
        push Not at hneg
        rcases lt_or_gt_of_ne a.ne_zero with ha | ha
        · exact Or.inr (by exact_mod_cast lt_of_le_of_ne (hneg ha) b.ne_zero.symm)
        · exact Or.inl (by exact_mod_cast ha)
      let ar : ℝˣ := Units.map (algebraMap ℚ ℝ).toMonoidHom a
      let br : ℝˣ := Units.map (algebraMap ℚ ℝ).toMonoidHom b
      have har : (ar : ℝ) = (a : ℝ) := by simp [ar]
      have hbr : (br : ℝ) = (b : ℝ) := by simp [br]
      rw [← har, ← hbr, quaternionTraceSet_real_eq_univ_of_pos (by rwa [har, hbr])]
      simp [hneg]

/-! ### Koenigsmann's semilocal integrality theorem (Proposition 6 and Remark 8(a)) -/

private noncomputable def ramifiedPrimes (a b : ℚˣ) : Finset Nat.Primes :=
  (QuaternionAlgebra.ramifiedFinitePlaces a b).map
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).toEmbedding

private theorem mem_ramifiedPrimes {a b : ℚˣ} {p : Nat.Primes} :
    p ∈ ramifiedPrimes a b ↔ QuaternionAlgebra.IsRamifiedAtPrime a b p := by
  simp only [ramifiedPrimes, Finset.mem_map_equiv, QuaternionAlgebra.mem_ramifiedFinitePlaces]
  obtain ⟨v, hv⟩ := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).surjective p
  rw [← hv, Equiv.symm_apply_apply, ← QuaternionAlgebra.isRamifiedAtPrime_natGenerator_iff v]
  rfl

private theorem exists_interior_trace_split (a b : ℚˣ) (x : ℚ)
    (hpadic : ∀ (p : ℕ) [Fact p.Prime], QuaternionAlgebra.IsRamifiedAtPrime a b p →
      ‖(x : ℚ_[p])‖ ≤ 1)
    (hlt : (a : ℚ) < 0 ∧ (b : ℚ) < 0 → |x| < 4) :
    ∃ s : ℚ,
      (∀ (p : ℕ) [Fact p.Prime], QuaternionAlgebra.IsRamifiedAtPrime a b p →
        ¬IsSquare ((s : ℚ_[p]) ^ 2 - 4) ∧ ¬IsSquare (((x - s : ℚ) : ℚ_[p]) ^ 2 - 4)) ∧
      ((a : ℚ) < 0 ∧ (b : ℚ) < 0 → |s| ≤ 2 ∧ |x - s| ≤ 2) := by
  let S := ramifiedPrimes a b
  let U : ∀ p : S, Set ℚ_[p.val] := fun p ↦
    {s | ¬IsSquare (s ^ 2 - 4) ∧ ¬IsSquare (((x : ℚ_[p.val]) - s) ^ 2 - 4)}
  let V : Set ℝ :=
    if (a : ℚ) < 0 ∧ (b : ℚ) < 0 then Set.Ioo (max (-2) ((x : ℝ) - 2)) (min 2 ((x : ℝ) + 2))
    else Set.univ
  have hUopen : ∀ p : S, IsOpen (U p) := fun p ↦ by
    have hopen := Padic.isOpen_setOf_not_isSquare p.val
    exact (hopen.preimage (by fun_prop)).inter (hopen.preimage (by fun_prop))
  have hUne : ∀ p : S, (U p).Nonempty := fun p ↦ by
    obtain ⟨s, hs₁, hs₂⟩ := exists_not_isSquare_sq_sub_four_and_not_isSquare_sub_sq_sub_four
      p.val (hpadic p.val (mem_ramifiedPrimes.mp p.property))
    exact ⟨s, hs₁, hs₂⟩
  have hVopen : IsOpen V := by dsimp only [V]; split_ifs <;> [exact isOpen_Ioo; exact isOpen_univ]
  have hVne : V.Nonempty := by
    dsimp only [V]; split_ifs with hneg
    · have hxlt : -4 < (x : ℝ) ∧ (x : ℝ) < 4 := by exact_mod_cast abs_lt.mp (hlt hneg)
      exact Set.nonempty_Ioo.mpr (by
        simp only [max_lt_iff, lt_min_iff]; constructor <;> constructor <;> linarith)
    · exact Set.univ_nonempty
  obtain ⟨s, hsU, hsV⟩ := GlobalNumberFields.exists_rat_mem_padic_and_real S U V
    hUopen hUne hVopen hVne
  refine ⟨s, fun p hp hram ↦ ?_, fun hneg ↦ ?_⟩
  · have hv := hsU ⟨⟨p, hp.out⟩, mem_ramifiedPrimes.mpr hram⟩
    exact ⟨hv.1, by simpa [Rat.cast_sub] using hv.2⟩
  · simp only [V, hneg, and_self, ↓reduceIte, Set.mem_Ioo, max_lt_iff, lt_min_iff] at hsV
    exact ⟨abs_le.mpr ⟨by exact_mod_cast hsV.1.1.le, by exact_mod_cast hsV.2.1.le⟩,
      abs_le.mpr ⟨by exact_mod_cast (by linarith : (-2 : ℝ) ≤ (x : ℝ) - s),
        by exact_mod_cast (by linarith : (x : ℝ) - s ≤ 2)⟩⟩

private theorem mem_semilocalTraceSet_of_local_interior (a b : ℚˣ) (x : ℚ)
    (hpadic : ∀ (p : ℕ) [Fact p.Prime], QuaternionAlgebra.IsRamifiedAtPrime a b p →
      ‖(x : ℚ_[p])‖ ≤ 1)
    (hlt : (a : ℚ) < 0 ∧ (b : ℚ) < 0 → |x| < 4) :
    x ∈ semilocalTraceSet (a : ℚ) b := by
  obtain ⟨s, hpadic_s, hreal_s⟩ := exists_interior_trace_split a b x hpadic hlt
  refine mem_semilocalTraceSet_iff.mpr ⟨s, ?_, x - s, ?_, add_sub_cancel s x⟩
  · rw [mem_quaternionTraceSet_rat_iff]
    exact ⟨fun p _ hram ↦ Or.inr (hpadic_s p hram).1, fun hneg ↦ (hreal_s hneg).1⟩
  · rw [mem_quaternionTraceSet_rat_iff]
    exact ⟨fun p _ hram ↦ Or.inr (hpadic_s p hram).2, fun hneg ↦ (hreal_s hneg).2⟩

/-- **Koenigsmann's Proposition 6.** For `a, b ∈ ℚˣ`, `T_{a,b} = S_{a,b} + S_{a,b}` consists of the
rational numbers that are `p`-adically integral at every prime `p` where `ℍ[ℚ,a,b]` is ramified,
together with `|x| ≤ 4` when both `a` and `b` are negative. -/
theorem mem_semilocalTraceSet_rat_iff (a b : ℚˣ) (x : ℚ) :
    x ∈ semilocalTraceSet (a : ℚ) b ↔
      (∀ (p : ℕ) [Fact p.Prime], QuaternionAlgebra.IsRamifiedAtPrime a b p →
          ‖(x : ℚ_[p])‖ ≤ 1) ∧
        ((a : ℚ) < 0 ∧ (b : ℚ) < 0 → |x| ≤ 4) := by
  constructor
  · intro hx
    obtain ⟨s, hs, t, ht, rfl⟩ := mem_semilocalTraceSet_iff.mp hx
    rw [mem_quaternionTraceSet_rat_iff] at hs ht
    refine ⟨fun p _ hram ↦ ?_, fun hneg ↦ ?_⟩
    · rw [Rat.cast_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        (norm_le_one_of_sq_sub_four_eq_zero_or_not_isSquare (hs.1 p hram))
        (norm_le_one_of_sq_sub_four_eq_zero_or_not_isSquare (ht.1 p hram)))
    · linarith [abs_add_le s t, hs.2 hneg, ht.2 hneg]
  · rintro ⟨hpadic, hreal⟩
    by_cases hbd : (a : ℚ) < 0 ∧ (b : ℚ) < 0 ∧ (x = 4 ∨ x = -4)
    · rcases hbd with ⟨_, _, rfl | rfl⟩
      · exact four_mem_semilocalTraceSet _ _
      · simp
    · exact mem_semilocalTraceSet_of_local_interior a b x hpadic fun hneg ↦
        lt_of_le_of_ne (hreal hneg) fun heq ↦
          hbd ⟨hneg.1, hneg.2, eq_or_eq_neg_of_abs_eq heq⟩

/-- When `a > 0` or `b > 0`, `T_{a,b}` is the intersection of `ℤ_(p)` over all primes `p` at which
`ℍ[ℚ,a,b]` ramifies. -/
theorem mem_semilocalTraceSet_iff_of_pos (a b : ℚˣ) (h : 0 < (a : ℚ) ∨ 0 < (b : ℚ)) (x : ℚ) :
    x ∈ semilocalTraceSet (a : ℚ) b ↔
      ∀ (p : ℕ) [Fact p.Prime], QuaternionAlgebra.IsRamifiedAtPrime a b p → ‖(x : ℚ_[p])‖ ≤ 1 := by
  rw [mem_semilocalTraceSet_rat_iff]
  have hnot : ¬((a : ℚ) < 0 ∧ (b : ℚ) < 0) := by
    rintro ⟨ha, hb⟩; exact h.elim (fun h ↦ by linarith) (fun h ↦ by linarith)
  simp [hnot]

/-- When `a < 0` and `b < 0`, `T_{a,b}` is the intersection of `[-4, 4]` with `ℤ_(p)` over all
primes `p` at which `ℍ[ℚ,a,b]` ramifies. -/
theorem mem_semilocalTraceSet_iff_of_neg (a b : ℚˣ) (ha : (a : ℚ) < 0) (hb : (b : ℚ) < 0) (x : ℚ) :
    x ∈ semilocalTraceSet (a : ℚ) b ↔
      (∀ (p : ℕ) [Fact p.Prime], QuaternionAlgebra.IsRamifiedAtPrime a b p →
          ‖(x : ℚ_[p])‖ ≤ 1) ∧ |x| ≤ 4 := by
  rw [mem_semilocalTraceSet_rat_iff]; simp [ha, hb]

/-- Over `ℚ`, `x ∈ T_{a,b}ˣ` if and only if `x ≠ 0`, `‖(x : ℚ_[p])‖ = 1` at every prime `p`
where `ℍ[ℚ,a,b]` ramifies, and `|x| ≤ 4 ∧ |x⁻¹| ≤ 4` when both `a` and `b` are negative. -/
theorem mem_semilocalTraceUnits_rat_iff (a b : ℚˣ) (x : ℚ) :
    x ∈ semilocalTraceUnits (a : ℚ) b ↔
      x ≠ 0 ∧
        (∀ (p : ℕ) [Fact p.Prime], QuaternionAlgebra.IsRamifiedAtPrime a b p →
          ‖(x : ℚ_[p])‖ = 1) ∧
        ((a : ℚ) < 0 ∧ (b : ℚ) < 0 → |x| ≤ 4 ∧ |x⁻¹| ≤ 4) := by
  rw [mem_semilocalTraceUnits_iff, mem_semilocalTraceSet_rat_iff, mem_semilocalTraceSet_rat_iff]
  constructor
  · rintro ⟨hx0, ⟨hxp, hxr⟩, ⟨hxp', hxr'⟩⟩
    refine ⟨hx0, fun p _ hram ↦ ?_, fun hneg ↦ ⟨hxr hneg, hxr' hneg⟩⟩
    have hpos : 0 < ‖(x : ℚ_[p])‖ := norm_pos_iff.mpr (Rat.cast_ne_zero.mpr hx0)
    have hinv := hxp' p hram
    rw [Rat.cast_inv, norm_inv] at hinv
    exact le_antisymm (hxp p hram) ((inv_le_one₀ hpos).mp hinv)
  · rintro ⟨hx0, hnorm, hreal⟩
    refine ⟨hx0, ⟨fun p _ hram ↦ (hnorm p hram).le, fun hneg ↦ (hreal hneg).1⟩,
      ⟨fun p _ hram ↦ ?_, fun hneg ↦ (hreal hneg).2⟩⟩
    rw [Rat.cast_inv, norm_inv, hnorm p hram, inv_one]

/-- If `ℍ[ℚ,a,b]` is unramified at every prime (hence also at `ℝ` by parity), then `T_{a,b} = ℚ`. -/
theorem semilocalTraceSet_eq_univ_of_ramifiedFinitePlaces_eq_empty (a b : ℚˣ)
    (h : QuaternionAlgebra.ramifiedFinitePlaces a b = ∅) :
    semilocalTraceSet (a : ℚ) b = Set.univ := by
  have hnot_neg : ¬((a : ℚ) < 0 ∧ (b : ℚ) < 0) := by
    rw [← QuaternionAlgebra.isTotallyDefinite_rat_iff,
      QuaternionAlgebra.isTotallyDefinite_rat_iff_odd_card_ramifiedFinitePlaces, h]
    simp
  ext x
  simp only [Set.mem_univ, iff_true, mem_semilocalTraceSet_rat_iff, hnot_neg, IsEmpty.forall_iff,
    and_true]
  intro p hp hram
  have hmem : (⟨p, hp.out⟩ : Nat.Primes) ∈ ramifiedPrimes a b := mem_ramifiedPrimes.mpr hram
  rw [ramifiedPrimes, h, Finset.map_empty] at hmem
  exact (Finset.notMem_empty _ hmem).elim

private theorem exists_add_semilocal_split (a b c d : ℚˣ) (x : ℚ) :
    ∃ y : ℚ,
      (∀ (p : ℕ) [Fact p.Prime], QuaternionAlgebra.IsRamifiedAtPrime a b p →
        ‖(y : ℚ_[p])‖ ≤ 1) ∧
      (∀ (p : ℕ) [Fact p.Prime], QuaternionAlgebra.IsRamifiedAtPrime c d p →
        ¬QuaternionAlgebra.IsRamifiedAtPrime a b p → ‖((x - y : ℚ) : ℚ_[p])‖ ≤ 1) ∧
      |x - y| ≤ 4 := by
  classical
  let S₁ := ramifiedPrimes a b
  let S₂ := ramifiedPrimes c d
  let U : ∀ p : ↥(S₁ ∪ S₂), Set ℚ_[p.val] := fun p ↦
    if p.val ∈ S₁ then Metric.closedBall 0 1
    else Metric.closedBall (x : ℚ_[p.val]) 1
  obtain ⟨y, hyU, hyV⟩ := GlobalNumberFields.exists_rat_mem_padic_and_real (S₁ ∪ S₂) U
    (Set.Ioo ((x : ℝ) - 4) (x + 4))
    (fun p ↦ by
      dsimp only [U]
      split_ifs <;> exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero)
    (fun p ↦ by
      dsimp only [U]; split_ifs
      · exact ⟨0, by simp [Metric.mem_closedBall]⟩
      · exact ⟨x, by simp [Metric.mem_closedBall]⟩)
    isOpen_Ioo ⟨x, by linarith, by linarith⟩
  have hU₁ {q : Nat.Primes} (hq : q ∈ S₁) :
      U ⟨q, Finset.mem_union_left S₂ hq⟩ = Metric.closedBall 0 1 :=
    ite_eq_left hq
  have hU₂ {q : Nat.Primes} (hq₂ : q ∈ S₂) (hq₁ : q ∉ S₁) :
      U ⟨q, Finset.mem_union_right S₁ hq₂⟩ = Metric.closedBall (x : ℚ_[q]) 1 :=
    ite_eq_right hq₁
  refine ⟨y, fun p hp hram ↦ ?_, fun p hp hram₂ hnot₁ ↦ ?_, ?_⟩
  · have hp₁ : (⟨p, hp.out⟩ : Nat.Primes) ∈ S₁ := mem_ramifiedPrimes.mpr hram
    have hyp := hyU ⟨⟨p, hp.out⟩, Finset.mem_union_left S₂ hp₁⟩
    rw [hU₁ hp₁, Metric.mem_closedBall, dist_zero_right] at hyp
    convert hyp
  · have hp₂ : (⟨p, hp.out⟩ : Nat.Primes) ∈ S₂ := mem_ramifiedPrimes.mpr hram₂
    have hp₁ : (⟨p, hp.out⟩ : Nat.Primes) ∉ S₁ := mt mem_ramifiedPrimes.mp hnot₁
    have hyp := hyU ⟨⟨p, hp.out⟩, Finset.mem_union_right S₁ hp₂⟩
    rw [hU₂ hp₂ hp₁, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hyp
    rw [Rat.cast_sub]
    convert hyp
  · exact abs_le.mpr ⟨by exact_mod_cast (by linarith [hyV.2] : (-4 : ℝ) ≤ (x : ℝ) - y),
      by exact_mod_cast (by linarith [hyV.1] : (x : ℝ) - y ≤ 4)⟩

private theorem mem_add_semilocalTraceSet_iff_left_pos (a b c d : ℚˣ)
    (hpos : 0 < (a : ℚ) ∨ 0 < (b : ℚ)) (x : ℚ) :
    x ∈ semilocalTraceSet (a : ℚ) b + semilocalTraceSet (c : ℚ) d ↔
      ∀ (p : ℕ) [Fact p.Prime], QuaternionAlgebra.IsRamifiedAtPrime a b p →
        QuaternionAlgebra.IsRamifiedAtPrime c d p → ‖(x : ℚ_[p])‖ ≤ 1 := by
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩ p _ hab hcd
    rw [Rat.cast_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      (((mem_semilocalTraceSet_rat_iff a b y).mp hy).1 p hab)
      (((mem_semilocalTraceSet_rat_iff c d z).mp hz).1 p hcd))
  · intro hcommon
    obtain ⟨y, hy₁, hxy₂, hreal⟩ := exists_add_semilocal_split a b c d x
    refine ⟨y, (mem_semilocalTraceSet_iff_of_pos a b hpos y).mpr hy₁, x - y, ?_,
      add_sub_cancel y x⟩
    refine (mem_semilocalTraceSet_rat_iff c d (x - y)).mpr ⟨fun p _ hram₂ ↦ ?_, fun _ ↦ hreal⟩
    by_cases hram₁ : QuaternionAlgebra.IsRamifiedAtPrime a b p
    · rw [Rat.cast_sub, sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (by rw [norm_neg]; exact max_le (hcommon p hram₁ hram₂) (hy₁ p hram₁))
    · exact hxy₂ p hram₂ hram₁

/-- **Koenigsmann's Remark 8(a).** When at least one of `a, b, c, d ∈ ℚˣ` is positive, the sum
`T_{a,b} + T_{c,d}` consists of the rational numbers that are `p`-adically integral at every prime
`p` where both `ℍ[ℚ,a,b]` and `ℍ[ℚ,c,d]` are ramified. -/
theorem mem_add_semilocalTraceSet_iff (a b c d : ℚˣ)
    (hpos : 0 < (a : ℚ) ∨ 0 < (b : ℚ) ∨ 0 < (c : ℚ) ∨ 0 < (d : ℚ)) (x : ℚ) :
    x ∈ semilocalTraceSet (a : ℚ) b + semilocalTraceSet (c : ℚ) d ↔
      ∀ (p : ℕ) [Fact p.Prime], QuaternionAlgebra.IsRamifiedAtPrime a b p →
        QuaternionAlgebra.IsRamifiedAtPrime c d p → ‖(x : ℚ_[p])‖ ≤ 1 := by
  rcases hpos with ha | hb | hc | hd
  · exact mem_add_semilocalTraceSet_iff_left_pos a b c d (Or.inl ha) x
  · exact mem_add_semilocalTraceSet_iff_left_pos a b c d (Or.inr hb) x
  · rw [add_comm, mem_add_semilocalTraceSet_iff_left_pos c d a b (Or.inl hc) x]
    exact forall_congr' fun p ↦ forall_congr' fun _ ↦
      ⟨fun h h1 h2 ↦ h h2 h1, fun h h1 h2 ↦ h h2 h1⟩
  · rw [add_comm, mem_add_semilocalTraceSet_iff_left_pos c d a b (Or.inr hd) x]
    exact forall_congr' fun p ↦ forall_congr' fun _ ↦
      ⟨fun h h1 h2 ↦ h h2 h1, fun h h1 h2 ↦ h h2 h1⟩

end TauCeti
