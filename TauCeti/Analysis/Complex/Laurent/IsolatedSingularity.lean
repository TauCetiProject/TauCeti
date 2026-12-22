/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Meromorphic.Order
public import TauCeti.Analysis.Complex.Laurent.Expansion

/-!
# Isolated singularities and Laurent coefficients

Let `f` have a Laurent series `∑ aₙ (z - c)ⁿ` on a punctured disc about `c`, of any radius. The
type of the singularity of `f` at `c` can be read off from the negative-degree coefficients:

* it is removable exactly when they all vanish
  (`TauCeti.HasLaurentSeriesOnAnnulus.exists_analyticAt_eventuallyEq_iff`);
* `f` is meromorphic at `c` of order `m` exactly when `aₘ` is the nonzero coefficient of least
  degree, so a pole of order `m` corresponds to the lowest degree `-m`;
* it is essential, that is, `f` is not meromorphic at `c`, exactly when infinitely many
  negative-degree coefficients are nonzero.

At a pole the negative part of the Laurent series is therefore a finite sum. The coefficients are
those of the given expansion, so for `f` holomorphic on a punctured disc they may be computed as
`TauCeti.circleLaurentCoeff f c ρ` on any circle in it, not only on small ones.

## Main results

* `TauCeti.HasLaurentSeriesOnAnnulus.meromorphicAt_and_le_meromorphicOrderAt_iff`
* `TauCeti.HasLaurentSeriesOnAnnulus.meromorphicAt_and_meromorphicOrderAt_eq_iff`
* `TauCeti.HasLaurentSeriesOnAnnulus.meromorphicAt_iff_finite`
* `TauCeti.HasLaurentSeriesOnAnnulus.laurentNegPart_eq_sum_range_of_le_meromorphicOrderAt`

## References

* John B. Conway, *Functions of One Complex Variable I*, Graduate Texts in Mathematics 11,
  Springer, 2nd edition, 1978, Chapter V, §1.
* A. Rainer, *Advanced Complex Analysis*, lecture notes, Theorem 7.6.
-/

public section

open Complex Set Metric Filter
open scoped ENNReal Topology

namespace TauCeti

namespace HasLaurentSeriesOnAnnulus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {f : ℂ → E} {a : ℤ → E} {c : ℂ} {R : ℝ≥0∞}

/-- If the coefficients of degree below `m` vanish, then near `c` the function is `(z - c) ^ m`
times a function analytic at `c` whose value there is the coefficient of degree `m`. -/
theorem exists_analyticAt_eq_zpow_smul (h : HasLaurentSeriesOnAnnulus f a c 0 R) {m : ℤ}
    (ha : ∀ n < m, a n = 0) :
    ∃ g : ℂ → E, AnalyticAt ℂ g c ∧ g c = a m ∧ ∀ᶠ z in 𝓝[≠] c, f z = (z - c) ^ m • g z := by
  have h' := h.sub_zpow_smul_series (-m)
  obtain ⟨g, hg, hfg⟩ := h'.exists_analyticAt_eventuallyEq_iff.2 fun k => ha _ (by omega)
  refine ⟨g, hg, by simpa using (h'.coeff_zero_eq_of_analyticAt hg hfg).symm, ?_⟩
  filter_upwards [hfg, self_mem_nhdsWithin] with z hz hzc
  rw [← hz, smul_smul, ← zpow_add₀ (sub_ne_zero.2 hzc), add_neg_cancel, zpow_zero, one_smul]

/-- `f` is meromorphic at `c` of order at least `m` if and only if its Laurent coefficients of
degree below `m` vanish. -/
theorem meromorphicAt_and_le_meromorphicOrderAt_iff (h : HasLaurentSeriesOnAnnulus f a c 0 R)
    {m : ℤ} : MeromorphicAt f c ∧ (m : WithTop ℤ) ≤ meromorphicOrderAt f c ↔
      ∀ n < m, a n = 0 := by
  refine ⟨fun ⟨hf, hm⟩ n hn => ?_, fun ha => ?_⟩
  · -- Dividing by `(z - c) ^ m` leaves a nonnegative order, hence a removable singularity.
    have hz : MeromorphicAt ((· - c) ^ (-m) : ℂ → ℂ) c := by fun_prop
    have hord : 0 ≤ meromorphicOrderAt (((· - c) ^ (-m) : ℂ → ℂ) • f) c := by
      rw [meromorphicOrderAt_smul hz hf, meromorphicOrderAt_zpow_id_sub_const]
      calc (0 : WithTop ℤ) = ((-m : ℤ) : WithTop ℤ) + (m : ℤ) := by
            rw [← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero]
        _ ≤ _ := by gcongr
    have hcoeff := (h.sub_zpow_smul_series (-m)).exists_analyticAt_eventuallyEq_iff.1
      ((hz.smul hf).meromorphicOrderAt_nonneg_iff.1 hord) (m - n - 1).toNat
    rwa [show -(((m - n - 1).toNat : ℤ) + 1) - -m = n by omega] at hcoeff
  · obtain ⟨g, hg, -, hfg⟩ := h.exists_analyticAt_eq_zpow_smul ha
    have hz : MeromorphicAt ((· - c) ^ m : ℂ → ℂ) c := by fun_prop
    have hfg' : f =ᶠ[𝓝[≠] c] ((· - c) ^ m : ℂ → ℂ) • g := hfg
    refine ⟨(hz.smul hg.meromorphicAt).congr hfg'.symm, ?_⟩
    rw [meromorphicOrderAt_congr hfg', meromorphicOrderAt_smul hz hg.meromorphicAt,
      meromorphicOrderAt_zpow_id_sub_const]
    exact le_add_of_nonneg_right hg.meromorphicOrderAt_nonneg

/-- `f` is meromorphic at `c` of order `m` if and only if `m` is the least degree in which its
Laurent coefficients do not vanish. For `m < 0` this is the case of a pole of order `-m`. -/
theorem meromorphicAt_and_meromorphicOrderAt_eq_iff (h : HasLaurentSeriesOnAnnulus f a c 0 R)
    {m : ℤ} : MeromorphicAt f c ∧ meromorphicOrderAt f c = m ↔
      a m ≠ 0 ∧ ∀ n < m, a n = 0 := by
  constructor
  · rintro ⟨hf, hm⟩
    have ha := h.meromorphicAt_and_le_meromorphicOrderAt_iff.1 ⟨hf, hm.ge⟩
    refine ⟨fun ham => ?_, ha⟩
    have hle := (h.meromorphicAt_and_le_meromorphicOrderAt_iff (m := m + 1)).2 fun n hn =>
      (Int.lt_add_one_iff.1 hn).lt_or_eq.elim (ha n) fun hnm => hnm ▸ ham
    rw [hm, WithTop.coe_le_coe] at hle
    omega
  · rintro ⟨ham, ha⟩
    have hf := (h.meromorphicAt_and_le_meromorphicOrderAt_iff.2 ha).1
    obtain ⟨g, hg, hgc, hfg⟩ := h.exists_analyticAt_eq_zpow_smul ha
    exact ⟨hf, (meromorphicOrderAt_eq_int_iff hf).2 ⟨g, hg, hgc ▸ ham, hfg⟩⟩

/-- `f` is meromorphic at `c` if and only if only finitely many of its negative-degree Laurent
coefficients are nonzero. Equivalently, the singularity is essential if and only if infinitely many
of them are nonzero. -/
theorem meromorphicAt_iff_finite (h : HasLaurentSeriesOnAnnulus f a c 0 R) :
    MeromorphicAt f c ↔ {k : ℕ | a (-((k : ℤ) + 1)) ≠ 0}.Finite := by
  refine ⟨fun hf => ?_, fun hfin => ?_⟩
  · obtain ⟨m, hm⟩ : ∃ m : ℤ, (m : WithTop ℤ) ≤ meromorphicOrderAt f c := by
      cases meromorphicOrderAt f c with
      | top => exact ⟨0, le_top⟩
      | coe m => exact ⟨m, le_rfl⟩
    have ha := h.meromorphicAt_and_le_meromorphicOrderAt_iff.1 ⟨hf, hm⟩
    refine (finite_Iio (-m).toNat).subset fun k hk => ?_
    by_contra hkm
    exact hk (ha _ (by simp only [mem_Iio] at hkm; omega))
  · obtain ⟨N, hN⟩ := hfin.bddAbove
    refine (h.meromorphicAt_and_le_meromorphicOrderAt_iff (m := -(N + 1))).2 (fun n hn => ?_) |>.1
    by_contra hne
    have := hN (a := (-n - 1).toNat)
      (by rwa [mem_ofPred_eq, show -(((-n - 1).toNat : ℤ) + 1) = n by omega])
    omega

/-- If `f` is meromorphic at `c` with a pole of order at most `m`, then the negative part of its
Laurent series is the finite sum of the terms of degrees `-1, …, -m`. -/
theorem laurentNegPart_eq_sum_range_of_le_meromorphicOrderAt
    (h : HasLaurentSeriesOnAnnulus f a c 0 R) (hf : MeromorphicAt f c) {m : ℕ}
    (hm : ((-(m : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f c) (w : ℂ) :
    laurentNegPart a c w =
      ∑ k ∈ Finset.range m, (w - c) ^ (-((k : ℤ) + 1)) • a (-((k : ℤ) + 1)) :=
  laurentNegPart_eq_sum_range (h.meromorphicAt_and_le_meromorphicOrderAt_iff.1 ⟨hf, hm⟩) c w

end HasLaurentSeriesOnAnnulus

end TauCeti
