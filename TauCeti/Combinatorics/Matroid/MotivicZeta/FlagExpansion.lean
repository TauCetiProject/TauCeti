/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.Combinatorics.Matroid.Initial.Flag
public import TauCeti.Combinatorics.Matroid.MotivicZeta.Basic
import TauCeti.Algebra.Order.BigOperators.Sum.Indicator
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Combinatorics.Matroid.CharacteristicPolynomial.Tutte
import TauCeti.Combinatorics.Matroid.Initial.CharacteristicPolynomial
import TauCeti.Order.Chain
import TauCeti.RingTheory.PowerSeries.ChainExpansion

/-!
# The flag expansion of the motivic zeta functions of a matroid

Let `M` be a matroid of rank `r` with finite ground set `E`. A flag is a chain `𝓕` of flats of `M`,
none of which is the minimal flat, the set of loops. Write `M_𝓕` for its initial matroid
`M.flagInitial 𝓕`, and for a flat `F` put

`A_F = (q - 1) q^{-r(F)} T^{|F|} / (1 - q^{-r(F)} T^{|F|})`,

a power series in `T` over `ℤ[q, q⁻¹]` (`Matroid.motivicZetaFactor`). The polynomial
`(q - 1)^{|𝓕|}` divides the characteristic polynomial `χ_{M_𝓕}`, and it divides the reduced
characteristic polynomial `\bar{χ}_{M_𝓕}` if `E ∉ 𝓕`. The motivic zeta functions of `M` are the
finite sums

* `Z_M = q^{-r} ∑_𝓕 (χ_{M_𝓕}(q) / (q - 1)^{|𝓕|}) ∏_{F ∈ 𝓕} A_F` over all flags,
* `Z_M^0 = q^{-r} ∑_𝓕 (χ_{M_𝓕}(q) / (q - 1)^{|𝓕|}) ∏_{F ∈ 𝓕} A_F` over the flags containing `E`,
  for `E` nonempty,
* `\bar{Z}_M = q^{-(r - 1)} ∑_𝓕 (\bar{χ}_{M_𝓕}(q) / (q - 1)^{|𝓕|}) ∏_{F ∈ 𝓕} A_F` over the flags
  omitting `E`.

So the three series are rational functions of `T`, with the common denominator
`∏_F (1 - q^{-r(F)} T^{|F|})` over the flats `F` other than the minimal one. For a matroid with a
loop, both sides of the formulas vanish.

A weight `w : E → ℕ` is `∑_{F ∈ 𝓕} c_F 1_F` for a unique chain `𝓕` of nonempty subsets of `E` and
unique positive integers `c_F`. For this weight `M_w = M_𝓕`, `wt_M(w) = ∑_F r(F) c_F` and
`|w| = ∑_F |F| c_F`, so the weights with a given chain contribute a product of geometric series
(`PowerSeries.mk_sum_piAntidiag_eq_sum_chains`). If a member of `𝓕` is not a flat, `M_𝓕` has a loop
and its characteristic polynomial is zero.

## Main definitions

* `Matroid.flatFlags`: the finite set of chains of flats other than the minimal flat.
* `Matroid.motivicZetaFactor`: the factor `A_F`.

## Main results

* `Matroid.motivicZeta_eq_sum_flatFlags`, `Matroid.localMotivicZeta_eq_sum_flatFlags`,
  `Matroid.reducedMotivicZeta_eq_sum_flatFlags`: the expansions over flags.
* `Matroid.exists_coe_eq_prod_mul_motivicZeta`, `Matroid.exists_coe_eq_prod_mul_localMotivicZeta`,
  `Matroid.exists_coe_eq_prod_mul_reducedMotivicZeta`: rationality of the zeta functions.

## References

* D. Jensen, M. Kutler and J. Usatine, *The motivic zeta functions of a matroid*,
  arXiv:1910.01291v1, Theorem 3.1.
-/

public section

open Finset

namespace Matroid

variable {α : Type*} (M : Matroid α) [M.Finite]

/-! ### Flags of flats -/

open Classical in
/-- The flags of flats of a matroid `M` with finite ground set: the finite set of all chains of
flats of `M` other than the minimal flat `M.loops`. The empty chain is included, and the ground set
may be a member. -/
noncomputable def flatFlags : Finset (Finset (Set α)) :=
  {𝓕 ∈ M.ground_finite.finite_subsets.toFinset.powerset |
    IsChain (· ⊆ ·) (𝓕 : Set (Set α)) ∧ ∀ F ∈ 𝓕, M.IsFlat F ∧ F ≠ M.loops}

variable {M} in
@[simp] theorem mem_flatFlags {𝓕 : Finset (Set α)} :
    𝓕 ∈ M.flatFlags ↔
      IsChain (· ⊆ ·) (𝓕 : Set (Set α)) ∧ ∀ F ∈ 𝓕, M.IsFlat F ∧ F ≠ M.loops := by
  simp only [flatFlags, mem_filter, mem_powerset, and_iff_right_iff_imp]
  exact fun h F hF ↦ by simpa using (h.2 F hF).1.subset_ground

theorem empty_mem_flatFlags : ∅ ∈ M.flatFlags := by
  simp

/-- A flat other than the minimal flat is nonempty. -/
private theorem IsFlat.nonempty_of_ne_loops {M : Matroid α} {F : Set α} (hF : M.IsFlat F)
    (h : F ≠ M.loops) : F.Nonempty := by
  rw [← Set.ne_empty_iff_nonempty]
  rintro rfl
  exact h (Set.subset_empty_iff.1 hF.loops_subset).symm

/-! ### The factor of a flat -/

/-- The factor `A_F = (q - 1) q^{-r(F)} T^{|F|} / (1 - q^{-r(F)} T^{|F|})` of a set `F` in the flag
expansion of the motivic zeta functions, a power series in `T` over `ℤ[q, q⁻¹]`. For `F` finite and
nonempty the denominator has constant term `1` and the quotient is taken in the ring of power
series, see `Matroid.one_sub_mul_motivicZetaFactor`. -/
noncomputable def motivicZetaFactor (F : Set α) : PowerSeries (LaurentPolynomial ℤ) :=
  PowerSeries.C (LaurentPolynomial.T 1 - 1) *
    (PowerSeries.C (LaurentPolynomial.T (-((M.eRk F).toNat : ℤ))) * PowerSeries.X ^ F.ncard *
      PowerSeries.invOfUnit
        (1 - PowerSeries.C (LaurentPolynomial.T (-((M.eRk F).toNat : ℤ))) *
          PowerSeries.X ^ F.ncard) 1)

omit [M.Finite] in
theorem motivicZetaFactor_def (F : Set α) :
    M.motivicZetaFactor F = PowerSeries.C (LaurentPolynomial.T 1 - 1) *
      (PowerSeries.C (LaurentPolynomial.T (-((M.eRk F).toNat : ℤ))) * PowerSeries.X ^ F.ncard *
        PowerSeries.invOfUnit
          (1 - PowerSeries.C (LaurentPolynomial.T (-((M.eRk F).toNat : ℤ))) *
            PowerSeries.X ^ F.ncard) 1) := (rfl)

omit [M.Finite] in
/-- The factor `A_F` satisfies `(1 - q^{-r(F)} T^{|F|}) A_F = (q - 1) q^{-r(F)} T^{|F|}`. -/
theorem one_sub_mul_motivicZetaFactor {F : Set α} (hF : F.Nonempty) (hfin : F.Finite) :
    (1 - PowerSeries.C (LaurentPolynomial.T (-((M.eRk F).toNat : ℤ))) * PowerSeries.X ^ F.ncard) *
        M.motivicZetaFactor F =
      PowerSeries.C (LaurentPolynomial.T 1 - 1) *
        (PowerSeries.C (LaurentPolynomial.T (-((M.eRk F).toNat : ℤ))) *
          PowerSeries.X ^ F.ncard) := by
  have h := PowerSeries.mul_invOfUnit
    (1 - PowerSeries.C (LaurentPolynomial.T (-((M.eRk F).toNat : ℤ)) : LaurentPolynomial ℤ) *
      PowerSeries.X ^ F.ncard) 1 (by simp [((Set.ncard_pos hfin).2 hF).ne'])
  rw [motivicZetaFactor_def]
  linear_combination PowerSeries.C (LaurentPolynomial.T 1 - 1) *
    (PowerSeries.C (LaurentPolynomial.T (-((M.eRk F).toNat : ℤ))) * PowerSeries.X ^ F.ncard) * h

/-! ### The expansion -/

omit [M.Finite] in
variable {M} in
/-- If `(q - 1)^{|𝓕|}` divides a polynomial, it can be moved into the factors `A_F`. -/
private theorem C_divByMonic_mul_prod_motivicZetaFactor {Q : Polynomial ℤ} {𝓕 : Finset (Set α)}
    (hQ : (Polynomial.X - 1) ^ #𝓕 ∣ Q) :
    PowerSeries.C (Polynomial.toLaurent (Q /ₘ (Polynomial.X - 1) ^ #𝓕)) *
        ∏ F ∈ 𝓕, M.motivicZetaFactor F =
      PowerSeries.C (Polynomial.toLaurent Q) * ∏ F ∈ 𝓕,
        (PowerSeries.C (LaurentPolynomial.T (-((M.eRk F).toNat : ℤ))) * PowerSeries.X ^ F.ncard *
          PowerSeries.invOfUnit
            (1 - PowerSeries.C (LaurentPolynomial.T (-((M.eRk F).toNat : ℤ))) *
              PowerSeries.X ^ F.ncard) 1) := by
  obtain ⟨Q, rfl⟩ := hQ
  have hmonic : ((Polynomial.X - 1 : Polynomial ℤ) ^ #𝓕).Monic :=
    (Polynomial.monic_X_sub_C (1 : ℤ)).pow _
  rw [Polynomial.mul_divByMonic_cancel_left Q hmonic]
  simp only [motivicZetaFactor_def, prod_mul_distrib, prod_const, map_mul, map_pow, map_sub,
    Polynomial.toLaurent_X, map_one]
  ring

variable {M} in
/-- The common step of the three expansions. Let `ψ` be a function of weights which on
`∑_{F ∈ 𝓕} c_F 1_F` is `P(𝓕) q^{b - ∑_F r(F) c_F}` if the chain `𝓕` satisfies `p`, and zero
otherwise. If `P(𝓕)` is divisible by `(q - 1)^{|𝓕|}`, and is zero when `M_𝓕` has a loop, the
generating series of `ψ` is a sum over the flags of flats satisfying `p`. -/
private theorem mk_sum_eq_sum_flatFlags [DecidableEq α] {p : Finset (Set α) → Prop}
    [DecidablePred p] {P : Finset (Set α) → Polynomial ℤ} {b : ℤ}
    {ψ : (α → ℕ) → LaurentPolynomial ℤ}
    (hψ : ∀ 𝓕 : Finset (Set α), IsChain (· ⊆ ·) (𝓕 : Set (Set α)) →
      (∀ F ∈ 𝓕, F.Nonempty) → (∀ F ∈ 𝓕, F ⊆ M.E) → ∀ c : Set α → ℕ, (∀ F ∈ 𝓕, 0 < c F) →
      ψ (∑ F ∈ 𝓕, F.indicator fun _ ↦ c F) = if p 𝓕 then
        Polynomial.toLaurent (P 𝓕) *
          LaurentPolynomial.T (b - (∑ F ∈ 𝓕, (M.eRk F).toNat * c F : ℕ)) else 0)
    (hdvd : ∀ 𝓕 : Finset (Set α), IsChain (· ⊆ ·) (𝓕 : Set (Set α)) →
      (∀ F ∈ 𝓕, F.Nonempty) → (∀ F ∈ 𝓕, F ⊆ M.E) → p 𝓕 → (Polynomial.X - 1) ^ #𝓕 ∣ P 𝓕)
    (hzero : ∀ 𝓕, ¬ (M.flagInitial 𝓕).Loopless → P 𝓕 = 0) :
    PowerSeries.mk (fun n ↦ ∑ w ∈ piAntidiag M.ground_finite.toFinset n, ψ w) =
      PowerSeries.C (LaurentPolynomial.T b) * ∑ 𝓕 ∈ M.flatFlags with p 𝓕,
        PowerSeries.C (Polynomial.toLaurent (P 𝓕 /ₘ (Polynomial.X - 1) ^ #𝓕)) *
          ∏ F ∈ 𝓕, M.motivicZetaFactor F := by
  classical
  -- First expand over all chains of nonempty subsets of the ground set.
  let S : Finset (Finset (Set α)) := {𝓕 ∈ M.ground_finite.finite_subsets.toFinset.powerset |
    IsChain (· ⊆ ·) (𝓕 : Set (Set α)) ∧ ∀ F ∈ 𝓕, F.Nonempty}
  have hS (𝓕) : 𝓕 ∈ S ↔ IsChain (· ⊆ ·) (𝓕 : Set (Set α)) ∧
      ∀ F ∈ 𝓕, F.Nonempty ∧ F ⊆ M.ground_finite.toFinset := by
    simp only [S, mem_filter, mem_powerset, Set.Finite.coe_toFinset, subset_iff,
      Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    grind
  have hS' {𝓕} (h : 𝓕 ∈ S) : IsChain (· ⊆ ·) (𝓕 : Set (Set α)) ∧ (∀ F ∈ 𝓕, F.Nonempty) ∧
      ∀ F ∈ 𝓕, F ⊆ M.E := by
    have h := (hS 𝓕).1 h
    exact ⟨h.1, fun F hF ↦ (h.2 F hF).1, fun F hF ↦ by simpa using (h.2 F hF).2⟩
  have hflags {𝓕} (h : 𝓕 ∈ M.flatFlags) : 𝓕 ∈ S := by
    obtain ⟨hchain, hF⟩ := mem_flatFlags.1 h
    exact (hS 𝓕).2 ⟨hchain, fun F h ↦ ⟨(hF F h).1.nonempty_of_ne_loops (hF F h).2,
      by simpa using (hF F h).1.subset_ground⟩⟩
  rw [PowerSeries.mk_sum_piAntidiag_eq_sum_chains M.ground_finite.toFinset hS ψ
    (fun 𝓕 ↦ if p 𝓕 then Polynomial.toLaurent (P 𝓕) * LaurentPolynomial.T b else 0)
    (fun F ↦ LaurentPolynomial.T (-((M.eRk F).toNat : ℤ)))]
  swap
  · intro 𝓕 h𝓕 c hc
    obtain ⟨hchain, hne, hE⟩ := hS' h𝓕
    rw [hψ 𝓕 hchain hne hE c hc, ite_mul, zero_mul]
    simp_rw [LaurentPolynomial.T_pow]
    rw [← LaurentPolynomial.T_sum, mul_assoc, ← LaurentPolynomial.T_add]
    congr 3
    push_cast
    rw [sub_eq_add_neg, ← sum_neg_distrib]
    exact congrArg _ (sum_congr rfl fun F _ ↦ by ring)
  -- The terms of the chains that are not flags of flats vanish.
  rw [mul_sum]
  symm
  refine sum_subset_zero_on_sdiff (fun 𝓕 h𝓕 ↦ hflags (mem_filter.1 h𝓕).1) (fun 𝓕 h𝓕 ↦ ?_)
    fun 𝓕 h𝓕 ↦ ?_
  · obtain ⟨h𝓕S, hnot⟩ := mem_sdiff.1 h𝓕
    obtain ⟨hchain, hne, hE⟩ := hS' h𝓕S
    split_ifs with hp
    · rw [hzero 𝓕 fun hl ↦ hnot (mem_filter.2 ⟨mem_flatFlags.2 ⟨hchain, fun F hF ↦ ?_⟩, hp⟩)]
      · simp
      · obtain ⟨hM, hflat⟩ := (flagInitial_loopless_iff hchain hE).1 hl
        exact ⟨hflat F hF, by rw [M.loops_eq_empty]; exact (hne F hF).ne_empty⟩
    · simp
  · obtain ⟨h𝓕, hp⟩ := mem_filter.1 h𝓕
    obtain ⟨hchain, hne, hE⟩ := hS' (hflags h𝓕)
    rw [C_divByMonic_mul_prod_motivicZetaFactor (hdvd 𝓕 hchain hne hE hp), ite_eq_left hp, map_mul]
    ring

variable {M} in
/-- A matroid with a loop has zero characteristic polynomial. -/
private theorem characteristicPolynomial_eq_zero_of_not_loopless (h : ¬ M.Loopless) :
    M.characteristicPolynomial = 0 := by
  rw [loopless_iff_forall_not_isLoop] at h
  push Not at h
  obtain ⟨e, -, he⟩ := h
  exact M.characteristicPolynomial_eq_zero_of_isLoop he

/-- **Flag expansion of the motivic zeta function.** For a matroid `M` of rank `r` with finite
ground set, `Z_M = q^{-r} ∑_𝓕 (χ_{M_𝓕}(q) / (q - 1)^{|𝓕|}) ∏_{F ∈ 𝓕} A_F`, the sum over all chains
`𝓕` of flats other than the minimal flat. The division is exact by
`Matroid.X_sub_one_pow_dvd_characteristicPolynomial_flagInitial`. -/
theorem motivicZeta_eq_sum_flatFlags :
    M.motivicZeta = PowerSeries.C (LaurentPolynomial.T (-(M.eRank.toNat : ℤ))) *
      ∑ 𝓕 ∈ M.flatFlags,
        PowerSeries.C (Polynomial.toLaurent
          ((M.flagInitial 𝓕).characteristicPolynomial /ₘ (Polynomial.X - 1) ^ #𝓕)) *
          ∏ F ∈ 𝓕, M.motivicZetaFactor F := by
  classical
  have h := mk_sum_eq_sum_flatFlags (M := M) (p := fun _ ↦ True)
    (P := fun 𝓕 ↦ (M.flagInitial 𝓕).characteristicPolynomial) (b := -(M.eRank.toNat : ℤ))
    (ψ := fun w ↦ Polynomial.toLaurent (M.initial w).characteristicPolynomial *
      LaurentPolynomial.T (-((M.eRank.toNat + M.maxBaseWeight w : ℕ) : ℤ)))
    (fun 𝓕 hchain _ _ c hc ↦ ?_)
    (fun 𝓕 hchain hne hE _ ↦
      X_sub_one_pow_dvd_characteristicPolynomial_flagInitial hchain hE
        fun h ↦ Set.not_nonempty_empty (hne _ h))
    (fun 𝓕 ↦ characteristicPolynomial_eq_zero_of_not_loopless)
  · rw [filter_true] at h
    rw [← h]
    ext1 n
    rw [coeff_motivicZeta, PowerSeries.coeff_mk]
  · simp only [initial_sum_indicator hchain hc, ite_true,
      maxBaseWeight_sum_indicator hchain fun F hF ↦ (hc F hF).le, smul_eq_mul]
    congr 2
    push_cast
    ring

/-- For a chain `𝓕` of subsets of a nonempty set `E` and positive coefficients `c`, the weight
`∑_{F ∈ 𝓕} c_F 1_F` is nonzero on all of `E` if and only if `E ∈ 𝓕`. -/
private theorem forall_sum_indicator_ne_zero_iff {E : Set α} (hE : E.Nonempty)
    {𝓕 : Finset (Set α)} (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α))) (hsub : ∀ F ∈ 𝓕, F ⊆ E)
    {c : Set α → ℕ} (hc : ∀ F ∈ 𝓕, 0 < c F) :
    (∀ e ∈ E, (∑ F ∈ 𝓕, F.indicator fun _ ↦ c F) e ≠ 0) ↔ E ∈ 𝓕 := by
  simp only [sum_indicator_apply_ne_zero_iff hc]
  refine ⟨fun h ↦ ?_, fun h e he ↦ ⟨E, h, he⟩⟩
  obtain ⟨e, he⟩ := hE
  obtain ⟨F, hF, -⟩ := h e he
  obtain ⟨G, hG, hmax⟩ := h𝓕.exists_isGreatest 𝓕.finite_toSet ⟨F, hF⟩
  suffices E ⊆ G from (hsub G hG).antisymm this ▸ hG
  intro x hx
  obtain ⟨F, hF, hxF⟩ := h x hx
  exact hmax hF hxF

/-- **Flag expansion of the local motivic zeta function.** For a matroid `M` of rank `r` with finite
nonempty ground set `E`, `Z_M^0 = q^{-r} ∑_𝓕 (χ_{M_𝓕}(q) / (q - 1)^{|𝓕|}) ∏_{F ∈ 𝓕} A_F`, the sum
over the chains `𝓕` of flats other than the minimal flat that contain `E`. For `E` empty the left
side is `1` and the sum is empty. -/
theorem localMotivicZeta_eq_sum_flatFlags [DecidableEq (Set α)] (hE : M.E.Nonempty) :
    M.localMotivicZeta = PowerSeries.C (LaurentPolynomial.T (-(M.eRank.toNat : ℤ))) *
      ∑ 𝓕 ∈ M.flatFlags with M.E ∈ 𝓕,
        PowerSeries.C (Polynomial.toLaurent
          ((M.flagInitial 𝓕).characteristicPolynomial /ₘ (Polynomial.X - 1) ^ #𝓕)) *
          ∏ F ∈ 𝓕, M.motivicZetaFactor F := by
  classical
  rw [← mk_sum_eq_sum_flatFlags (ψ := fun w ↦ if ∀ e ∈ M.ground_finite.toFinset, w e ≠ 0 then
      Polynomial.toLaurent (M.initial w).characteristicPolynomial *
        LaurentPolynomial.T (-((M.eRank.toNat + M.maxBaseWeight w : ℕ) : ℤ)) else 0)
    (fun 𝓕 hchain _ hsub c hc ↦ ?_)
    (fun 𝓕 hchain hne hsub _ ↦
      X_sub_one_pow_dvd_characteristicPolynomial_flagInitial hchain hsub
        fun h ↦ Set.not_nonempty_empty (hne _ h))
    (fun 𝓕 ↦ characteristicPolynomial_eq_zero_of_not_loopless)]
  · ext1 n
    rw [coeff_localMotivicZeta, PowerSeries.coeff_mk, sum_filter]
  · simp only [Set.Finite.mem_toFinset, forall_sum_indicator_ne_zero_iff hE hchain hsub hc,
      initial_sum_indicator hchain hc,
      maxBaseWeight_sum_indicator hchain fun F hF ↦ (hc F hF).le, smul_eq_mul]
    congr 3
    push_cast
    ring

/-- **Flag expansion of the reduced motivic zeta function.** For a matroid `M` of rank `r` with
finite ground set `E`,
`\bar{Z}_M = q^{-(r - 1)} ∑_𝓕 (\bar{χ}_{M_𝓕}(q) / (q - 1)^{|𝓕|}) ∏_{F ∈ 𝓕} A_F`, the sum over the
chains `𝓕` of flats other than the minimal flat that omit `E`. The division is exact by
`Matroid.X_sub_one_pow_dvd_reducedCharacteristicPolynomial_flagInitial`. -/
theorem reducedMotivicZeta_eq_sum_flatFlags [DecidableEq (Set α)] :
    M.reducedMotivicZeta = PowerSeries.C (LaurentPolynomial.T (1 - (M.eRank.toNat : ℤ))) *
      ∑ 𝓕 ∈ M.flatFlags with M.E ∉ 𝓕,
        PowerSeries.C (Polynomial.toLaurent
          ((M.flagInitial 𝓕).reducedCharacteristicPolynomial /ₘ (Polynomial.X - 1) ^ #𝓕)) *
          ∏ F ∈ 𝓕, M.motivicZetaFactor F := by
  classical
  rw [← mk_sum_eq_sum_flatFlags (ψ := fun v ↦ if ∃ e ∈ M.ground_finite.toFinset, v e = 0 then
      Polynomial.toLaurent (M.initial v).reducedCharacteristicPolynomial *
        LaurentPolynomial.T (1 - ((M.eRank.toNat + M.maxBaseWeight v : ℕ) : ℤ)) else 0)
    (fun 𝓕 hchain _ hsub c hc ↦ ?_)
    (fun 𝓕 hchain hne hsub hE ↦
      X_sub_one_pow_dvd_reducedCharacteristicPolynomial_flagInitial hchain hsub hE
        fun h ↦ Set.not_nonempty_empty (hne _ h))
    (fun 𝓕 h ↦ by rw [reducedCharacteristicPolynomial_def,
      characteristicPolynomial_eq_zero_of_not_loopless h, Polynomial.zero_divByMonic])]
  · ext1 n
    rw [coeff_reducedMotivicZeta, PowerSeries.coeff_mk, sum_filter]
  · rcases M.E.eq_empty_or_nonempty with hE | hE
    · have h : (M.flagInitial 𝓕).reducedCharacteristicPolynomial = 0 := by
        simp [ground_eq_empty_iff.1 ((M.flagInitial_ground 𝓕).trans hE)]
      simp [hE, h]
    · have h := (forall_sum_indicator_ne_zero_iff hE hchain hsub hc).not
      push Not at h
      simp only [Set.Finite.mem_toFinset, h, initial_sum_indicator hchain hc,
        maxBaseWeight_sum_indicator hchain fun F hF ↦ (hc F hF).le, smul_eq_mul]
      congr 3
      push_cast
      ring

/-! ### Rationality -/

variable {M} in
omit [M.Finite] in
/-- Multiplying a finite sum of products of the factors `A_F` by the product of their denominators
gives a polynomial in `T`. -/
private theorem exists_coe_eq_prod_mul_sum {D : Finset (Set α)} {S : Finset (Finset (Set α))}
    (hS : ∀ 𝓕 ∈ S, ∀ F ∈ 𝓕, F ∈ D ∧ F.Nonempty ∧ F.Finite)
    (a : LaurentPolynomial ℤ) (f : Finset (Set α) → LaurentPolynomial ℤ) :
    ∃ P : Polynomial (LaurentPolynomial ℤ), (P : PowerSeries (LaurentPolynomial ℤ)) =
      (∏ F ∈ D, (1 - PowerSeries.C (LaurentPolynomial.T (-((M.eRk F).toNat : ℤ))) *
        PowerSeries.X ^ F.ncard)) *
      (PowerSeries.C a * ∑ 𝓕 ∈ S, PowerSeries.C (f 𝓕) * ∏ F ∈ 𝓕, M.motivicZetaFactor F) := by
  classical
  let A := (Polynomial.coeToPowerSeries.ringHom (R := LaurentPolynomial ℤ)).range
  have hC (x) : PowerSeries.C x ∈ A := ⟨Polynomial.C x, Polynomial.coe_C x⟩
  have hX : PowerSeries.X ∈ A := ⟨Polynomial.X, Polynomial.coe_X⟩
  have hu (F : Set α) : PowerSeries.C (LaurentPolynomial.T (-((M.eRk F).toNat : ℤ))) *
      PowerSeries.X ^ F.ncard ∈ A := mul_mem (hC _) (pow_mem hX _)
  change _ ∈ A
  rw [mul_left_comm, mul_sum]
  refine mul_mem (hC _) (sum_mem fun 𝓕 h𝓕 ↦ ?_)
  rw [mul_left_comm, ← prod_sdiff fun F hF ↦ (hS 𝓕 h𝓕 F hF).1, mul_assoc, ← prod_mul_distrib]
  refine mul_mem (hC _) (mul_mem (prod_mem fun F _ ↦ sub_mem (one_mem _) (hu F))
    (prod_mem fun F hF ↦ ?_))
  obtain ⟨-, hne, hfin⟩ := hS 𝓕 h𝓕 F hF
  rw [M.one_sub_mul_motivicZetaFactor hne hfin]
  exact mul_mem (hC _) (hu F)

variable {M} in
/-- **Rationality of the motivic zeta function.** The product of `1 - q^{-r(F)} T^{|F|}` over the
flats `F` other than the minimal flat, or over a larger finite set of nonempty subsets of the ground
set, is a denominator of `Z_M`: its product with `Z_M` is a polynomial in `T` over `ℤ[q, q⁻¹]`. -/
theorem exists_coe_eq_prod_mul_motivicZeta {D : Finset (Set α)}
    (hD : ∀ F, M.IsFlat F → F ≠ M.loops → F ∈ D) :
    ∃ P : Polynomial (LaurentPolynomial ℤ), (P : PowerSeries (LaurentPolynomial ℤ)) =
      (∏ F ∈ D, (1 - PowerSeries.C (LaurentPolynomial.T (-((M.eRk F).toNat : ℤ))) *
        PowerSeries.X ^ F.ncard)) * M.motivicZeta := by
  rw [motivicZeta_eq_sum_flatFlags]
  refine exists_coe_eq_prod_mul_sum (fun 𝓕 h𝓕 F hF ↦ ?_) _ _
  obtain ⟨hflat, hne⟩ := (mem_flatFlags.1 h𝓕).2 F hF
  exact ⟨hD F hflat hne, hflat.nonempty_of_ne_loops hne,
    M.ground_finite.subset hflat.subset_ground⟩

variable {M} in
/-- **Rationality of the local motivic zeta function**, with the same denominators as for
`Matroid.exists_coe_eq_prod_mul_motivicZeta`. The ground set may be empty. -/
theorem exists_coe_eq_prod_mul_localMotivicZeta {D : Finset (Set α)}
    (hD : ∀ F, M.IsFlat F → F ≠ M.loops → F ∈ D) :
    ∃ P : Polynomial (LaurentPolynomial ℤ), (P : PowerSeries (LaurentPolynomial ℤ)) =
      (∏ F ∈ D, (1 - PowerSeries.C (LaurentPolynomial.T (-((M.eRk F).toNat : ℤ))) *
        PowerSeries.X ^ F.ncard)) * M.localMotivicZeta := by
  obtain ⟨P, hP⟩ := exists_coe_eq_prod_mul_motivicZeta hD
  refine ⟨Polynomial.C (LaurentPolynomial.T (-(M.eRank.toNat : ℤ))) * Polynomial.X ^ M.E.ncard * P,
    ?_⟩
  rw [localMotivicZeta_eq, Polynomial.coe_mul, hP, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_pow, Polynomial.coe_X]
  ring

variable {M} in
/-- **Rationality of the reduced motivic zeta function.** The product of `1 - q^{-r(F)} T^{|F|}`
over the flats `F` other than the minimal flat and the ground set, or over a larger finite set of
nonempty subsets of the ground set, is a denominator of `\bar{Z}_M`. -/
theorem exists_coe_eq_prod_mul_reducedMotivicZeta {D : Finset (Set α)}
    (hD : ∀ F, M.IsFlat F → F ≠ M.loops → F ≠ M.E → F ∈ D) :
    ∃ P : Polynomial (LaurentPolynomial ℤ), (P : PowerSeries (LaurentPolynomial ℤ)) =
      (∏ F ∈ D, (1 - PowerSeries.C (LaurentPolynomial.T (-((M.eRk F).toNat : ℤ))) *
        PowerSeries.X ^ F.ncard)) * M.reducedMotivicZeta := by
  classical
  rw [reducedMotivicZeta_eq_sum_flatFlags]
  refine exists_coe_eq_prod_mul_sum (fun 𝓕 h𝓕 F hF ↦ ?_) _ _
  obtain ⟨h𝓕, hE⟩ := mem_filter.1 h𝓕
  obtain ⟨hflat, hne⟩ := (mem_flatFlags.1 h𝓕).2 F hF
  exact ⟨hD F hflat hne (ne_of_mem_of_not_mem hF hE), hflat.nonempty_of_ne_loops hne,
    M.ground_finite.subset hflat.subset_ground⟩

end Matroid
