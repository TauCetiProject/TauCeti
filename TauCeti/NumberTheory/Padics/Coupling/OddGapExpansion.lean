/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Topology.UniformSpace.DiscreteUniformity
import TauCeti.Data.Nat.OddGap
import TauCeti.RingTheory.PowerSeries.PiTopology

/-!
# Odd gap expansion of a Frobenius power series

`TauCeti.hasSum_odd_gap_frobenius_monomials` expands the `(p + 1)`-st power of
`X + X^(p^2) + X^(p^4) + ⋯` in prime characteristic `p`. Each term is indexed by the
smaller of two Frobenius indices and their odd difference. This is the monomial
expansion used for the exponent of a CM theta function at an inert prime.

The expansion generalizes `New.primePowerSeries_even_pow` and
`New.hasSum_primePowerSeries_odd_mul_even` in `grh/src/Lib/General/Algebra/SeriesCongruences.lean`
of [lsernau/grh-lean][reference] (Apache 2.0, Copyright 2026 Anthropic, PBC).
These are used by `New.CMLattice.exists_eq_exponentSeries_dvd_sub_tsum_of_inert` in
`grh/src/New/Derivatives/FormalGroup/Exponent.lean`.
We use Mathlib's coefficientwise summation and binomial identity in prime characteristic
and Tau Ceti's `oddGapEquiv` and `hasSum_X_pow_mk_range`.

[reference]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open scoped PowerSeries.WithPiTopology

namespace TauCeti

open PowerSeries

open Classical in
/-- Over a semiring of prime characteristic `p`, the monomials
`(X ^ (p ^ e) * X) ^ (p ^ j)` over odd `e` and all `j` converge coefficientwise to
the `(p + 1)`-st power of the series with monomials `X ^ (p ^ (2 * j))`. -/
theorem hasSum_odd_gap_frobenius_monomials {R : Type*} [Semiring R] [topR : TopologicalSpace R]
    {p : ℕ} [Fact p.Prime] [CharP R p] :
    HasSum (fun x : {e : ℕ // Odd e} × ℕ ↦ ((X : R⟦X⟧) ^ p ^ x.1.val * X) ^ p ^ x.2)
      (mk (fun n ↦ if n ∈ Set.range (fun j : ℕ ↦ p ^ (2 * j)) then 1 else 0) ^ (p + 1)) := by
  let Y : R⟦X⟧ := mk fun n ↦ if n ∈ Set.range (fun j : ℕ ↦ p ^ (2 * j)) then 1 else 0
  let term (x : {e : ℕ // Odd e} × ℕ) : R⟦X⟧ := (X ^ p ^ x.1.val * X) ^ p ^ x.2
  -- Prove coefficientwise convergence first with discrete coefficients, where we can
  -- multiply the sums, and then pass to the given topology.
  let t := @UniformSpace.toTopologicalSpace R ⊥
  suffices h : @HasSum _ _ _ (@WithPiTopology.instTopologicalSpace R t)
      term (Y ^ (p + 1)) (SummationFilter.unconditional _) by
    refine (@WithPiTopology.hasSum_iff_hasSum_coeff R topR _ _ _ _).mpr fun n ↦ ?_
    have hn := (@WithPiTopology.hasSum_iff_hasSum_coeff R t _ _ _ _).mp h n
    have ht : t ≤ topR := by
      have heq : t = ⊥ := UniformSpace.toTopologicalSpace_bot
      rw [heq]
      exact bot_le
    simpa only [AddMonoidHom.coe_id, Function.id_comp, id_eq] using
      @HasSum.map R _ R _ t _ _ _ _ topR hn _ _ _
        (AddMonoidHom.id R) (continuous_id_of_le ht)
  let : UniformSpace R := ⊥
  let : TopologicalSpace R := t
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have heven : HasSum (fun j : ℕ ↦ (X : R⟦X⟧) ^ p ^ (2 * j)) Y := by
    apply hasSum_X_pow_mk_range
    exact (Nat.pow_right_injective hp).comp (fun a b h ↦ by lia)
  have : CharP R⟦X⟧ p := charP_of_injective_ringHom C_injective p
  have hodd : HasSum (fun j : ℕ ↦ (X : R⟦X⟧) ^ p ^ (2 * j + 1)) (Y ^ p) := by
    have hfin (s : Finset ℕ) :
        (∑ j ∈ s, (X : R⟦X⟧) ^ p ^ (2 * j)) ^ p =
          ∑ j ∈ s, (X : R⟦X⟧) ^ p ^ (2 * j + 1) := by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty, zero_pow (by lia : p ≠ 0)]
      | insert i s hi ih =>
        have hcomm := ((∑ j ∈ s, (X : R⟦X⟧) ^ p ^ (2 * j)).commute_X_pow
          (p ^ (2 * i))).symm
        rw [Finset.sum_insert hi, add_pow_char_of_commute p hcomm, ih, Finset.sum_insert hi]
        rw [← pow_mul, ← pow_succ]
    -- Pass the finite-sum identity to the limit; the power map is not additive on all series.
    simpa only [HasSum, Function.comp_def, hfin] using ((continuous_pow p).tendsto Y).comp heven
  have hpair (n : ℕ) :
      {x : ℕ × ℕ | p ^ (2 * x.1 + 1) + p ^ (2 * x.2) = n}.Finite := by
    refine ((Set.finite_Iic n).prod (Set.finite_Iic n)).subset ?_
    rintro ⟨i, j⟩ h
    have hi := Nat.lt_pow_self (n := 2 * i + 1) hp
    have hj := Nat.lt_pow_self (n := 2 * j) hp
    have heq : p ^ (2 * i + 1) + p ^ (2 * j) = n := h
    refine ⟨Set.mem_Iic.mpr ?_, Set.mem_Iic.mpr ?_⟩ <;> lia
  have hprod := hodd.mul heven (by
    simpa only [← pow_add] using summable_X_pow_of_finite_fibers (R := R) hpair)
  have hgap := (oddGapEquiv.hasSum_iff).mpr hprod
  simpa only [Function.comp_def, term, ← pow_add, oddGapEquiv_pow_add_pow, ← pow_succ,
    ← pow_mul] using hgap

end TauCeti
