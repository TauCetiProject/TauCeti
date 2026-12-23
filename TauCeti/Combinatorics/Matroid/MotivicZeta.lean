/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Combinatorics.Matroid.CharacteristicPolynomial.Basic
public import TauCeti.Combinatorics.Matroid.Initial
import Mathlib.Tactic.LinearCombination

/-!
# The motivic zeta functions of a matroid

Let `M` be a matroid with finite ground set `E`, of rank `r`, and write `q` for the variable
`LaurentPolynomial.T 1` of `ℤ[q, q⁻¹]`. For a weight `w : E → ℕ`, let `M_w = M.initial w` be the
initial matroid of the bases of maximum weight, `wt_M(w) = M.maxBaseWeight w` the maximum weight of
a base, and `|w| = ∑_{e ∈ E} w e`. The motivic zeta functions of `M` are the formal power series in
`T` with coefficients in `ℤ[q, q⁻¹]`

* `Z_M = ∑_{w ∈ ℕ^E} χ_{M_w}(q) q^{-r - wt_M(w)} T^{|w|}` (`Matroid.motivicZeta`),
* `Z_M^0 = ∑_{w ∈ ℤ_{>0}^E} χ_{M_w}(q) q^{-r - wt_M(w)} T^{|w|}` (`Matroid.localMotivicZeta`),
* `\bar{Z}_M = ∑_{v ∈ ℤ^E / ℤ 1} \bar{χ}_{M_v}(q) q^{-(r - 1) - wt_M(v)} T^{|v|}`
  (`Matroid.reducedMotivicZeta`),

where `χ` and `\bar{χ}` are the characteristic and reduced characteristic polynomials. In the
reduced series a class of integer weights modulo the constant weights is represented by its unique
member with minimum coordinate zero, that is, by a weight `v : E → ℕ` vanishing somewhere on
`E`; the exponents `wt_M(v)` and `|v|` are computed on this representative. Weights are functions
`α → ℕ` vanishing off `E`, so the coefficient of `T^n` is a finite sum over
`Finset.piAntidiag E n`, the weights of total weight `n`.

The three series are related as follows. A weight with positive coordinates is a weight with
nonnegative coordinates shifted by the constant weight `1`, which preserves `M_w` and raises
`wt_M(w)` by `r` and `|w|` by `|E|`, so `Z_M^0 = q^{-r} T^{|E|} Z_M`
(`Matroid.localMotivicZeta_eq`). The weights with a zero coordinate on `E` are the normalized
representatives, and `χ_M = (q - 1) \bar{χ}_M` for a nonempty ground set, so
`Z_M = Z_M^0 + (1 - q⁻¹) \bar{Z}_M` (`Matroid.motivicZeta_eq_localMotivicZeta_add`). Together,
`(1 - q^{-r} T^{|E|}) Z_M = (1 - q⁻¹) \bar{Z}_M` (`Matroid.one_sub_mul_motivicZeta`).

The convention for the initial matroid maximizes the weight of a base, and `M_w` keeps every element
of `E`, including those that become loops.

## Main definitions

* `Matroid.motivicZeta`, `Matroid.localMotivicZeta`, `Matroid.reducedMotivicZeta`: the global,
  local and reduced motivic zeta functions.

## Main results

* `Matroid.coeff_motivicZeta`, `Matroid.coeff_localMotivicZeta`,
  `Matroid.coeff_reducedMotivicZeta`: the coefficients as finite sums over weights.
* `Matroid.localMotivicZeta_eq`, `Matroid.motivicZeta_eq_localMotivicZeta_add`,
  `Matroid.one_sub_mul_motivicZeta`, `Matroid.one_sub_mul_localMotivicZeta`: the relations between
  the global, local and reduced zeta functions.

## References

* D. Jensen, M. Kutler and J. Usatine, *The motivic zeta functions of a matroid*,
  arXiv:1910.01291v1, Definition 1.1 and §3, in particular Proposition 3.3.
-/

public section

open Finset

namespace Matroid

variable {α : Type*} (M : Matroid α) [M.Finite]

open Classical in
/-- The motivic zeta function `Z_M = ∑_{w ∈ ℕ^E} χ_{M_w}(q) q^{-r - wt_M(w)} T^{|w|}` of a matroid
`M` with finite ground set `E` and rank `r`, a power series in `T` over `ℤ[q, q⁻¹]`. The weights
`w` vanish off `E`, `M_w = M.initial w` and `wt_M(w) = M.maxBaseWeight w`. -/
noncomputable def motivicZeta : PowerSeries (LaurentPolynomial ℤ) :=
  PowerSeries.mk fun n ↦ ∑ w ∈ piAntidiag M.ground_finite.toFinset n,
    Polynomial.toLaurent (M.initial w).characteristicPolynomial *
      LaurentPolynomial.T (-((M.eRank.toNat + M.maxBaseWeight w : ℕ) : ℤ))

open Classical in
/-- The local motivic zeta function `Z_M^0 = ∑_{w ∈ ℤ_{>0}^E} χ_{M_w}(q) q^{-r - wt_M(w)} T^{|w|}`
of a matroid `M` with finite ground set `E` and rank `r`: the part of `Matroid.motivicZeta` from
the weights that are positive on all of `E`. -/
noncomputable def localMotivicZeta : PowerSeries (LaurentPolynomial ℤ) :=
  PowerSeries.mk fun n ↦ ∑ w ∈ piAntidiag M.ground_finite.toFinset n with ∀ e ∈ M.E, w e ≠ 0,
    Polynomial.toLaurent (M.initial w).characteristicPolynomial *
      LaurentPolynomial.T (-((M.eRank.toNat + M.maxBaseWeight w : ℕ) : ℤ))

open Classical in
/-- The reduced motivic zeta function
`\bar{Z}_M = ∑_{v ∈ ℤ^E / ℤ 1} \bar{χ}_{M_v}(q) q^{-(r - 1) - wt_M(v)} T^{|v|}` of a matroid
`M` with finite ground set `E` and rank `r`. Each class of integer weights modulo the constant
weights is represented by its unique member with minimum coordinate zero: a weight `v : α → ℕ`
vanishing off `E` and at some element of `E` (`Matroid.existsUnique_weight_eq_add_const`).
Here `\bar{χ}` is the reduced characteristic polynomial. -/
noncomputable def reducedMotivicZeta : PowerSeries (LaurentPolynomial ℤ) :=
  PowerSeries.mk fun n ↦ ∑ v ∈ piAntidiag M.ground_finite.toFinset n with ∃ e ∈ M.E, v e = 0,
    Polynomial.toLaurent (M.initial v).reducedCharacteristicPolynomial *
      LaurentPolynomial.T (1 - ((M.eRank.toNat + M.maxBaseWeight v : ℕ) : ℤ))

/-- **Normalized representatives of weights modulo constants.** If the ground set `E` is
nonempty, every integer weight `u` differs on `E` by a unique constant from a unique weight
`v : α → ℕ` that vanishes off `E` and at some element of `E`. These weights `v` index the reduced
motivic zeta function; `u` and `v` have the same initial matroid (`Matroid.initial_congr`). -/
theorem existsUnique_weight_eq_add_const (hE : M.E.Nonempty) (u : α → ℤ) :
    ∃! v : α → ℕ, (∀ e ∉ M.E, v e = 0) ∧ (∃ e ∈ M.E, v e = 0) ∧
      ∃ c : ℤ, ∀ e ∈ M.E, u e = v e + c := by
  classical
  obtain ⟨m, hm, hmin⟩ := M.ground_finite.toFinset.exists_min_image u (by simpa using hE)
  simp only [Set.Finite.mem_toFinset] at hm hmin
  refine ⟨fun e ↦ if e ∈ M.E then (u e - u m).toNat else 0,
    ⟨fun e he ↦ by simp [he], ⟨m, hm, by simp [hm]⟩, ⟨u m, fun e he ↦ ?_⟩⟩, ?_⟩
  · simp only [he, ite_true]
    have := hmin e he
    omega
  · rintro v ⟨hv0, ⟨e₀, he₀, hve₀⟩, c, hc⟩
    -- The constant `c` is the minimum `u m` of `u` on the ground set.
    have hcm : c = u m := le_antisymm (by have := hc m hm; omega)
      (by have := hc e₀ he₀; have := hmin e₀ he₀; omega)
    funext e
    by_cases he : e ∈ M.E
    · have := hc e he
      simp only [he, ite_true]
      omega
    · simp [he, hv0 e he]

open Classical in
/-- The coefficient of `T^n` in the motivic zeta function is a finite sum over the weights `w`
on the ground set of total weight `n`. -/
theorem coeff_motivicZeta (n : ℕ) :
    PowerSeries.coeff n M.motivicZeta = ∑ w ∈ piAntidiag M.ground_finite.toFinset n,
      Polynomial.toLaurent (M.initial w).characteristicPolynomial *
        LaurentPolynomial.T (-((M.eRank.toNat + M.maxBaseWeight w : ℕ) : ℤ)) := by
  rw [motivicZeta, PowerSeries.coeff_mk]

open Classical in
/-- The coefficient of `T^n` in the local motivic zeta function is a finite sum over the weights
of total weight `n` that are positive on the ground set. -/
theorem coeff_localMotivicZeta (n : ℕ) :
    PowerSeries.coeff n M.localMotivicZeta =
      ∑ w ∈ piAntidiag M.ground_finite.toFinset n with ∀ e ∈ M.E, w e ≠ 0,
        Polynomial.toLaurent (M.initial w).characteristicPolynomial *
          LaurentPolynomial.T (-((M.eRank.toNat + M.maxBaseWeight w : ℕ) : ℤ)) := by
  rw [localMotivicZeta, PowerSeries.coeff_mk]

open Classical in
/-- The coefficient of `T^n` in the reduced motivic zeta function is a finite sum over the
normalized weights of total weight `n`: those vanishing at some element of the ground set. -/
theorem coeff_reducedMotivicZeta (n : ℕ) :
    PowerSeries.coeff n M.reducedMotivicZeta =
      ∑ v ∈ piAntidiag M.ground_finite.toFinset n with ∃ e ∈ M.E, v e = 0,
        Polynomial.toLaurent (M.initial v).reducedCharacteristicPolynomial *
          LaurentPolynomial.T (1 - ((M.eRank.toNat + M.maxBaseWeight v : ℕ) : ℤ)) := by
  rw [reducedMotivicZeta, PowerSeries.coeff_mk]

/-- The constant coefficient of the motivic zeta function is `χ_M(q) q^{-r}`, from the zero
weight. -/
@[simp] theorem constantCoeff_motivicZeta :
    PowerSeries.constantCoeff M.motivicZeta =
      Polynomial.toLaurent M.characteristicPolynomial *
        LaurentPolynomial.T (-(M.eRank.toNat : ℤ)) := by
  classical
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_motivicZeta]
  simp

/-- Shifting a weight `w` on the ground set by the constant weight `1` preserves the initial
matroid and raises the maximum weight of a base by the rank. -/
private theorem initial_add_indicator_ground (w : α → ℕ) :
    M.initial (w + M.E.indicator 1) = M.initial w ∧
      M.maxBaseWeight (w + M.E.indicator 1) = M.maxBaseWeight w + M.eRank.toNat := by
  have h : Set.EqOn (w + M.E.indicator 1) (fun e ↦ w e + 1) M.E := fun e he ↦ by
    simp [Set.indicator_of_mem he]
  refine ⟨?_, ?_⟩
  · rw [← M.initial_add_const w 1]
    exact initial_congr fun e he f hf ↦ by rw [h he, h hf]
  · rw [maxBaseWeight_congr h, maxBaseWeight_add_const, smul_eq_mul, mul_one]

/-- **The local zeta function in terms of the global one.** The weights positive on the ground
set `E` are the shifts by the constant weight `1` of the weights on `E`, so
`Z_M^0 = q^{-r} T^{|E|} Z_M`. -/
theorem localMotivicZeta_eq :
    M.localMotivicZeta = PowerSeries.C (LaurentPolynomial.T (-(M.eRank.toNat : ℤ))) *
      PowerSeries.X ^ M.E.ncard * M.motivicZeta := by
  classical
  set s := M.ground_finite.toFinset
  have hmem {e : α} : e ∈ s ↔ e ∈ M.E := M.ground_finite.mem_toFinset
  refine PowerSeries.ext fun n ↦ ?_
  rw [mul_comm (PowerSeries.C _), mul_assoc, PowerSeries.coeff_X_pow_mul',
    Set.ncard_eq_toFinset_card M.E M.ground_finite, coeff_localMotivicZeta]
  split_ifs with hn
  · rw [PowerSeries.coeff_C_mul, coeff_motivicZeta, mul_sum]
    symm
    -- Shift by the constant weight `1` on the ground set, with inverse the truncated subtraction.
    refine sum_nbij' (· + M.E.indicator 1) (fun w e ↦ w e - 1) (fun w hw ↦ ?_) (fun w hw ↦ ?_)
      (fun w hw ↦ ?_) (fun w hw ↦ ?_) (fun w _ ↦ ?_)
    · simp only [mem_piAntidiag, mem_filter, Pi.add_apply] at hw ⊢
      refine ⟨⟨?_, fun e he ↦ ?_⟩, fun e he ↦ by simp [Set.indicator_of_mem he]⟩
      · rw [sum_add_distrib, hw.1, sum_congr rfl fun e he ↦ Set.indicator_of_mem (hmem.1 he) 1]
        simp only [Pi.one_apply, sum_const, smul_eq_mul, mul_one]
        exact Nat.sub_add_cancel hn
      · by_cases heE : e ∈ M.E
        · exact hmem.2 heE
        · exact hw.2 e (by simpa [Set.indicator_of_notMem heE] using he)
    · simp only [mem_piAntidiag, mem_filter] at hw ⊢
      refine ⟨?_, fun e he ↦ hw.1.2 e (by omega)⟩
      rw [sum_tsub_distrib s fun e he ↦ Nat.one_le_iff_ne_zero.2 (hw.2 e (hmem.1 he)), hw.1.1,
        sum_const, smul_eq_mul, mul_one]
    · simp only [mem_piAntidiag] at hw
      funext e
      by_cases heE : e ∈ M.E
      · simp [Set.indicator_of_mem heE]
      · have : w e = 0 := by_contra fun h ↦ heE (hmem.1 (hw.2 e h))
        simp [Set.indicator_of_notMem heE, this]
    · simp only [mem_piAntidiag, mem_filter] at hw
      funext e
      by_cases heE : e ∈ M.E
      · have := hw.2 e heE
        simp only [Pi.add_apply, Set.indicator_of_mem heE, Pi.one_apply]
        omega
      · have : w e = 0 := by_contra fun h ↦ heE (hmem.1 (hw.1.2 e h))
        simp [Set.indicator_of_notMem heE, this]
    · obtain ⟨h1, h2⟩ := M.initial_add_indicator_ground w
      simp only [h1, h2]
      rw [mul_left_comm, ← LaurentPolynomial.T_add]
      congr 2
      push_cast
      ring
  · refine sum_eq_zero fun w hw ↦ absurd ?_ hn
    simp only [mem_filter, mem_piAntidiag] at hw
    rw [← hw.1.1, card_eq_sum_ones]
    exact sum_le_sum fun e he ↦ Nat.one_le_iff_ne_zero.2 (hw.2 e (hmem.1 he))

/-- **The global zeta function in terms of the local and reduced ones.** A weight on the ground
set either is positive everywhere on it or is a normalized representative of its class modulo the
constant weights, and `χ_{M_v} = (q - 1) \bar{χ}_{M_v}`, so `Z_M = Z_M^0 + (1 - q⁻¹) \bar{Z}_M`. -/
theorem motivicZeta_eq_localMotivicZeta_add :
    M.motivicZeta = M.localMotivicZeta +
      PowerSeries.C (1 - LaurentPolynomial.T (-1)) * M.reducedMotivicZeta := by
  classical
  refine PowerSeries.ext fun n ↦ ?_
  rw [map_add, PowerSeries.coeff_C_mul, coeff_motivicZeta, coeff_localMotivicZeta,
    coeff_reducedMotivicZeta, mul_sum,
    ← sum_filter_add_sum_filter_not _ (fun w ↦ ∀ e ∈ M.E, w e ≠ 0)]
  congr 1
  simp only [not_forall, not_not, exists_prop]
  refine sum_congr rfl fun v hv ↦ ?_
  obtain ⟨e, he, -⟩ := (mem_filter.1 hv).2
  set N : ℤ := ((M.eRank.toNat + M.maxBaseWeight v : ℕ) : ℤ)
  have hT : (LaurentPolynomial.T (-1) * LaurentPolynomial.T 1 : LaurentPolynomial ℤ) = 1 := by
    rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
  rw [← (M.initial v).X_sub_one_mul_reducedCharacteristicPolynomial (by simpa using ⟨e, he⟩),
    map_mul, map_sub, Polynomial.toLaurent_X, map_one, sub_eq_add_neg (1 : ℤ),
    LaurentPolynomial.T_add]
  linear_combination
    (Polynomial.toLaurent (M.initial v).reducedCharacteristicPolynomial *
      LaurentPolynomial.T (-N)) * hT

/-- **Relation between the global and reduced zeta functions:**
`(1 - q^{-r} T^{|E|}) Z_M = (1 - q⁻¹) \bar{Z}_M`. -/
theorem one_sub_mul_motivicZeta :
    (1 - PowerSeries.C (LaurentPolynomial.T (-(M.eRank.toNat : ℤ))) *
        PowerSeries.X ^ M.E.ncard) * M.motivicZeta =
      PowerSeries.C (1 - LaurentPolynomial.T (-1)) * M.reducedMotivicZeta := by
  rw [sub_mul, one_mul, ← localMotivicZeta_eq]
  conv_lhs => rw [motivicZeta_eq_localMotivicZeta_add]
  ring

/-- **Relation between the local and reduced zeta functions:**
`(1 - q^{-r} T^{|E|}) Z_M^0 = q^{-r} T^{|E|} (1 - q⁻¹) \bar{Z}_M`. -/
theorem one_sub_mul_localMotivicZeta :
    (1 - PowerSeries.C (LaurentPolynomial.T (-(M.eRank.toNat : ℤ))) *
        PowerSeries.X ^ M.E.ncard) * M.localMotivicZeta =
      PowerSeries.C (LaurentPolynomial.T (-(M.eRank.toNat : ℤ))) * PowerSeries.X ^ M.E.ncard *
        (PowerSeries.C (1 - LaurentPolynomial.T (-1)) * M.reducedMotivicZeta) := by
  rw [localMotivicZeta_eq, ← one_sub_mul_motivicZeta]
  ring

end Matroid
