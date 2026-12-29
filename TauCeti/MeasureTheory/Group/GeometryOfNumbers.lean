/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Lebesgue.Encard

/-!
# Blichfeldt's principle with multiplicity, and Minkowski's theorem for the integer lattice

Mathlib states Blichfeldt's principle and Minkowski's convex body theorem for an arbitrary
countable group acting with a fundamental domain. This file adds the counting form of Blichfeldt's
principle: a point of the fundamental domain `s` has at least `μ t / μ s` translates in `t`,
because the number of translates of a point in `t`, integrated over `s`, is `μ t`. It is the form
of the principle that gives Minkowski's first theorem as a lower bound for the number of lattice
points of a box, rather than for the existence of one.

The file also states Minkowski's theorem for a `ZLattice` in terms of its covolume, with no
fundamental domain in the statement.

It records the most common instance of Minkowski's theorem as well: the integer lattice `ℤ^η`
in `η → ℝ` with Lebesgue measure, whose unit cube has volume one. The statement produces an
integer vector directly, which is the form used in Diophantine approximation.

## Main results

* `MeasureTheory.IsFundamentalDomain.exists_measure_le_mul_encard`,
  `MeasureTheory.IsAddFundamentalDomain.exists_measure_le_mul_encard`: some point `x` of a
  fundamental domain `s` satisfies `μ t ≤ μ s * #{g | g • x ∈ t}`.
* `ZLattice.exists_ne_zero_mem_of_two_pow_mul_covolume_le`: a compact convex symmetric set of
  measure at least `2 ^ n * covolume L` contains a nonzero point of the full lattice `L`.
* `MeasureTheory.exists_ne_zero_int_vec_mem_of_two_pow_le_volume`: a compact convex symmetric
  set `s ⊆ η → ℝ` of volume at least `2 ^ |η|` contains a nonzero integer vector.

## References

* H. F. Blichfeldt, *A new principle in the geometry of numbers, with some applications*,
  Trans. Amer. Math. Soc. 15 (1914), 227–235.
-/

public section

open Module
open scoped ENNReal

namespace MeasureTheory

/-- **Blichfeldt's principle with multiplicity.** If `s` is a fundamental domain of nonzero
measure for a countable group `G` acting on `α` with an invariant measure `μ`, and `t` is a
null-measurable set of finite measure, some point `x ∈ s` has at least `μ t / μ s` translates
`g • x` in `t`. The number of translates of `x` in `t`, integrated over `s`, is `μ t`. -/
@[to_additive IsAddFundamentalDomain.exists_measure_le_mul_encard
/-- **Blichfeldt's principle with multiplicity.** If `s` is a fundamental domain of
nonzero measure for a countable additive group `G` acting on `α` with an invariant measure `μ`,
and `t` is a null-measurable set of finite measure, some point `x ∈ s` has at least `μ t / μ s`
translates `g +ᵥ x` in `t`. The number of translates of `x` in `t`, integrated over `s`, is
`μ t`. -/]
theorem IsFundamentalDomain.exists_measure_le_mul_encard {G α : Type*} [Group G] [MulAction G α]
    [MeasurableSpace α] [MeasurableConstSMul G α] [Countable G] {s t : Set α} {μ : Measure α}
    [SMulInvariantMeasure G α μ] (h : IsFundamentalDomain G s μ) (ht : NullMeasurableSet t μ)
    (hs : μ s ≠ 0) (ht' : μ t ≠ ∞) :
    ∃ x ∈ s, μ t ≤ μ s * {g : G | g • x ∈ t}.encard := by
  -- reduce to a measurable subset `t'` of `t` of the same measure, which has fewer translates
  obtain ⟨t', htt', ht'm, ht'e⟩ := ht.exists_measurable_subset_ae_eq
  rw [← measure_congr ht'e] at ht' ⊢
  suffices ∃ x ∈ s, μ t' ≤ μ s * {g : G | g • x ∈ t'}.encard by
    obtain ⟨x, hx, hle⟩ := this
    refine ⟨x, hx, hle.trans ?_⟩
    gcongr
  -- the number of translates of `x` in `t'`, integrated over `s`, is `μ t'`
  have hint : ∫⁻ x in s, ({g : G | g • x ∈ t'}.encard : ℝ≥0∞) ∂μ = μ t' := by
    rw [lintegral_encard_setOf_eq_tsum _ fun g ↦ ht'm.preimage (measurable_const_smul g),
      h.measure_eq_tsum t', ← (Equiv.inv G).tsum_eq]
    refine tsum_congr fun g ↦ ?_
    rw [Measure.restrict_apply₀' h.nullMeasurableSet]
    congr 1
    ext x
    simp [Set.mem_smul_set_iff_inv_smul_mem]
  by_cases hs' : μ s = ∞
  · rcases eq_or_ne (μ t') 0 with ht0 | ht0
    · obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero hs
      exact ⟨x, hx, by simp [ht0]⟩
    -- some point of `s` has a translate in `t'`, since the count does not integrate to zero
    obtain ⟨x, hx, hx0⟩ : ∃ x ∈ s, ({g : G | g • x ∈ t'}.encard : ℝ≥0∞) ≠ 0 := by
      by_contra! H
      rw [← hint, lintegral_congr_ae ((ae_restrict_mem₀ h.nullMeasurableSet).mono H),
        lintegral_zero] at ht0
      exact ht0 rfl
    exact ⟨x, hx, by rw [hs', ENNReal.top_mul hx0]; exact le_top⟩
  · -- the count is at least its mean `μ t' / μ s` at some point of `s`
    obtain ⟨x, hx, hle⟩ := exists_notMem_null_laverage_le (μ := μ.restrict s) (N := sᶜ)
      (by simpa using hs) (hint ▸ ht') (ae_iff.mp (ae_restrict_mem₀ h.nullMeasurableSet))
    refine ⟨x, not_not.mp hx, ?_⟩
    rw [setLAverage_eq, hint, ENNReal.div_le_iff_le_mul (.inl hs) (.inl hs')] at hle
    rwa [mul_comm]

/-- **Minkowski's convex body theorem for a full lattice, in terms of the covolume.** Let `L` be a
full lattice of a real normed space `E` of positive dimension `n`. A compact convex set `s`,
symmetric about the origin, of measure at least `2 ^ n * covolume L` contains a nonzero point of
`L`. -/
theorem _root_.ZLattice.exists_ne_zero_mem_of_two_pow_mul_covolume_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {μ : Measure E} [μ.IsAddHaarMeasure] {s : Set E} (h_symm : ∀ x ∈ s, -x ∈ s)
    (h_conv : Convex ℝ s) (h_cpt : IsCompact s)
    (h : 2 ^ finrank ℝ E * ZLattice.covolume L μ ≤ μ.real s) :
    ∃ x ∈ L, x ≠ 0 ∧ x ∈ s := by
  have hfund := ZLattice.isAddFundamentalDomain (Free.chooseBasis ℤ L) μ
  have : Countable L.toAddSubgroup := inferInstanceAs (Countable L)
  have : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
  have hfin := ((ZSpan.fundamentalDomain_isBounded
    ((Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L)).measure_lt_top (μ := μ)).ne
  obtain ⟨⟨x, hx⟩, hx0, hxs⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
    (L := L.toAddSubgroup) hfund h_symm h_conv h_cpt (by
      rw [ZLattice.covolume_eq_measure_fundamentalDomain L μ hfund] at h
      rw [← ENNReal.toReal_le_toReal (by finiteness) h_cpt.measure_ne_top]
      simpa [measureReal_def, mul_comm] using h)
  exact ⟨x, hx, fun h0 ↦ hx0 (Subtype.ext h0), hxs⟩

/-- **Minkowski's convex body theorem for the integer lattice.** A compact convex set
`s ⊆ η → ℝ`, symmetric about the origin, of volume at least `2 ^ |η|` contains a nonzero integer
vector. -/
theorem exists_ne_zero_int_vec_mem_of_two_pow_le_volume {η : Type*} [Fintype η] [Nonempty η]
    {s : Set (η → ℝ)} (h_symm : ∀ x ∈ s, -x ∈ s) (h_conv : Convex ℝ s) (h_cpt : IsCompact s)
    (h : 2 ^ Fintype.card η ≤ volume s) :
    ∃ z : η → ℤ, z ≠ 0 ∧ (fun k ↦ (z k : ℝ)) ∈ s := by
  set b := Pi.basisFun ℝ η
  have : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))
  obtain ⟨⟨v, hv⟩, hv0, hvs⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
    (ZSpan.isAddFundamentalDomain' b volume) h_symm h_conv h_cpt (by
      rw [ZSpan.fundamentalDomain_pi_basisFun, Real.volume_pi_Ico, finrank_fintype_fun_eq_card]
      simpa using h)
  choose z hz using fun k ↦ by simpa [b] using (b.mem_span_iff_repr_mem ℤ v).1 hv k
  have hvz : v = fun k ↦ (z k : ℝ) := funext fun k ↦ (hz k).symm
  subst hvz
  exact ⟨z, fun h0 ↦ hv0 (Subtype.ext (funext fun k ↦ by simp [h0])), hvs⟩

end MeasureTheory
