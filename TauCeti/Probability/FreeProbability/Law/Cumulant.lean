/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.FreeProbability.Cumulant.Series
public import TauCeti.Probability.FreeProbability.Law.AdditiveConvolution
public import TauCeti.Probability.FreeProbability.Semicircular.Law
import TauCeti.MeasureTheory.Function.EssSup.Basic
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Probability.FreeProbability.Cumulant.Exponential
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.Bounded
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# Free cumulants of a measure

The free cumulants `κ_n(μ)` of a measure `μ` on `ℝ` are the free cumulants of the variable `x`
for the moment functional `p ↦ ∫ p dμ` on real polynomials: they are computed from the moments
`m_k(μ) = ∫ x ^ k dμ` by Möbius inversion on the lattice of noncrossing partitions, and conversely
`m_n(μ) = ∑_{π ∈ NC(n)} ∏_{B ∈ π} κ_{|B|}(μ)`. In particular `κ₁(μ)` is the mean and `κ₂(μ)` the
variance of `μ`.

For a selfadjoint element `a` of a C⋆-algebra with a positive functional `φ`, the free cumulants
of the law `μ_a` are those of `a`, so that they do not depend on the realization of a law. Since
free cumulants are additive on free elements, they linearize free additive convolution:
`κ_n(μ ⊞ ν) = κ_n(μ) + κ_n(ν)` and `κ_n(μ^{⊞N}) = N κ_n(μ)` for `n ≥ 1`. A compactly supported
probability measure is determined by its free cumulants, so these identities compute free
convolutions; for instance the semicircle laws, whose only nonzero cumulants are the mean and the
variance, form a semigroup:
`semicircleReal c v ⊞ semicircleReal d w = semicircleReal (c + d) (v + w)`.

## Main definitions

* `MeasureTheory.Measure.freeCumulant μ n`: the `n`-th free cumulant `κ_n(μ)` of `μ`.

## Main results

* `MeasureTheory.Measure.coeff_rSeries_eq_freeCumulant`: the free cumulants `κ_{n+1}(μ)` are the
  coefficients of the R-series of `μ`.
* `MeasureTheory.Measure.integral_pow_card_eq_sum_prod_freeCumulant`: the moment–cumulant
  formula `m_n(μ) = ∑_{π ∈ NC(n)} ∏_{B ∈ π} κ_{|B|}(μ)`.
* `MeasureTheory.Measure.freeCumulant_eq_of_forall_integral_pow_eq_sum_prod`: the free cumulants
  are the only sequence satisfying the moment–cumulant formula.
* `MeasureTheory.Measure.freeCumulant_eq_sum_mu_mul_prod_integral_pow`: its inversion
  `κ_n(μ) = ∑_{π ∈ NC(n)} μ(π, 1_n) ∏_{B ∈ π} m_{|B|}(μ)`.
* `MeasureTheory.Measure.abs_freeCumulant_le`: the free cumulants of a probability measure
  concentrated on `[-r, r]` satisfy `|κ_n(μ)| ≤ (16 r) ^ n`.
* `PositiveLinearMap.ofReal_freeCumulant_law` and
  `PositiveLinearMap.freeCumulant_const_eq_ofReal_freeCumulant_law`: `κ_n(μ_a) = κ_n(a, …, a)`.
* `MeasureTheory.Measure.ext_of_forall_freeCumulant_eq`: compactly supported probability
  measures with the same free cumulants are equal.
* `MeasureTheory.Measure.freeCumulant_freeConv`: `κ_n(μ ⊞ ν) = κ_n(μ) + κ_n(ν)`.
* `MeasureTheory.Measure.freeCumulant_freeConvPow`: `κ_n(μ^{⊞N}) = N κ_n(μ)`.
* `MeasureTheory.Measure.freeCumulant_map_const_mul` and
  `MeasureTheory.Measure.freeCumulant_map_add_const`: the free cumulants of dilations and
  translations.
* `MeasureTheory.Measure.freeCumulant_dirac` and
  `MeasureTheory.Measure.freeCumulant_semicircleReal`: the free cumulants of point masses and of
  semicircle laws.
* `MeasureTheory.Measure.semicircleReal_freeConv_semicircleReal` and
  `MeasureTheory.Measure.freeConvPow_semicircleReal`: free convolutions of semicircle laws.

## Implementation notes

Defining `κ_n(μ)` through the moment functional on `ℝ[X]`, rather than through a chosen operator
realization of `μ`, makes the definition independent of choices and meaningful for every measure;
for a measure without finite moments the Bochner integrals, and hence the cumulants, are junk
values. As for free cumulants of words, `κ₀(μ) = 1` carries no meaning.

## References

* A. Nica, R. Speicher, *Lectures on the Combinatorics of Free Probability*, Lectures 11 and 12.
-/

public section

noncomputable section

open Finset MeasureTheory NNReal Polynomial PositiveLinearMap PowerSeries TauCeti
  TauCeti.Probability
open scoped ComplexOrder

namespace MeasureTheory.Measure

variable (μ : Measure ℝ)

/-- The **free cumulant** `κ_n(μ)` of a measure `μ` on `ℝ`: the free cumulant of the constant
word `(x, …, x)` of length `n` for the moment functional `p ↦ ∫ p dμ` on real polynomials. For a
selfadjoint element `a` of a C⋆-algebra it is the free cumulant `κ_n(a, …, a)` of `a` whenever `μ`
is the law of `a` (`PositiveLinearMap.ofReal_freeCumulant_law`). The value `κ₀(μ) = 1` carries no
meaning (`freeCumulant_zero`). -/
def freeCumulant (n : ℕ) : ℝ :=
  TauCeti.freeCumulant (fun p : ℝ[X] => ∫ x, p.eval x ∂μ) (fun _ : Fin n => (X : ℝ[X])) univ

/-- The free cumulants of `μ` are the coefficients of the free cumulant series of `x` for the
moment functional of `μ`. -/
theorem coeff_freeCumulantSeries_eq_freeCumulant (n : ℕ) :
    coeff n (freeCumulantSeries (fun p : ℝ[X] => ∫ x, p.eval x ∂μ) X) = μ.freeCumulant n := by
  rw [coeff_freeCumulantSeries, freeCumulant]

/-- The free cumulants `κ_{n+1}(μ)` of `μ` are the coefficients of the R-series of `x` for the
moment functional of `μ`. -/
theorem coeff_rSeries_eq_freeCumulant (n : ℕ) :
    coeff n (rSeries (fun p : ℝ[X] => ∫ x, p.eval x ∂μ) X) = μ.freeCumulant (n + 1) := by
  rw [coeff_rSeries, freeCumulant]

/-- The moment series of `x` for the moment functional of `μ` has the moments `∫ xⁿ dμ` of `μ` as
coefficients. -/
theorem momentSeries_eq_mk :
    momentSeries (fun p : ℝ[X] => ∫ x, p.eval x ∂μ) X = PowerSeries.mk fun n => ∫ x, x ^ n ∂μ := by
  ext n
  simp [coeff_momentSeries]

/-- The free cumulant of the constant word `(x, …, x)` along a finite set `s` of positions, for
the moment functional of `μ`, is `κ_{#s}(μ)`. -/
theorem freeCumulant_const_X {α : Type*} [LinearOrder α] (s : Finset α) :
    TauCeti.freeCumulant (fun p : ℝ[X] => ∫ x, p.eval x ∂μ) (fun _ => X) s =
      μ.freeCumulant #s := by
  rw [freeCumulant_const_eq_coeff_freeCumulantSeries, coeff_freeCumulantSeries_eq_freeCumulant]

/-- The free cumulant `κ₀(μ)` of the empty word is `1`. -/
@[simp]
theorem freeCumulant_zero : μ.freeCumulant 0 = 1 := by
  rw [freeCumulant, univ_eq_empty, freeCumulant_empty]

/-- The first free cumulant of `μ` is its mean `∫ x dμ`. -/
@[simp]
theorem freeCumulant_one : μ.freeCumulant 1 = ∫ x, x ∂μ := by
  rw [← coeff_freeCumulantSeries_eq_freeCumulant, coeff_one_freeCumulantSeries]
  simp

/-- The second free cumulant of `μ` is its variance `∫ x ^ 2 dμ - (∫ x dμ) ^ 2`. -/
theorem freeCumulant_two : μ.freeCumulant 2 = ∫ x, x ^ 2 ∂μ - (∫ x, x ∂μ) ^ 2 := by
  rw [← coeff_freeCumulantSeries_eq_freeCumulant, coeff_two_freeCumulantSeries]
  simp

/-- **The moment–cumulant formula for a measure.** For a nonempty finite set `s` of positions,
`∫ x ^ #s dμ = ∑_{π ∈ NC(s)} ∏_{B ∈ π} κ_{#B}(μ)`. -/
theorem integral_pow_card_eq_sum_prod_freeCumulant {α : Type*} [LinearOrder α] {s : Finset α}
    (hs : s.Nonempty) :
    ∫ x, x ^ #s ∂μ = ∑ π : NoncrossingPartition s, ∏ B ∈ π.val.parts, μ.freeCumulant #B := by
  simpa only [eval_pow, eval_X, freeCumulant_const_X] using
    apply_pow_card_eq_sum_prod_freeCumulant (fun p : ℝ[X] => ∫ x, p.eval x ∂μ) X hs

/-- **Free cumulants are determined by the moment–cumulant formula.** If the moments of `μ` are
given by the moment–cumulant formula for a sequence `c`,
`∫ x ^ n dμ = ∑_{π ∈ NC(n)} ∏_{B ∈ π} c #B` for every `n ≥ 1`, then `κ_n(μ) = c n` for every
`n ≥ 1`. -/
theorem freeCumulant_eq_of_forall_integral_pow_eq_sum_prod {c : ℕ → ℝ}
    (h : ∀ n, n ≠ 0 → ∫ x, x ^ n ∂μ =
      ∑ π : NoncrossingPartition (univ : Finset (Fin n)), ∏ B ∈ π.val.parts, c #B)
    {n : ℕ} (hn : n ≠ 0) : μ.freeCumulant n = c n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have hmc := μ.integral_pow_card_eq_sum_prod_freeCumulant (s := (univ : Finset (Fin n)))
    univ_nonempty
  rw [card_univ, Fintype.card_fin, h n hn] at hmc
  have htop : (⊤ : NoncrossingPartition (univ : Finset (Fin n))).val.parts = {univ} := by
    rw [NoncrossingPartition.coe_top, Finpartition.parts_top univ_nonempty.ne_empty]
  -- Apart from the one-block partition, every block is a proper subset, where the induction
  -- hypothesis applies.
  have hrest : ∀ π ∈ (univ : Finset (NoncrossingPartition (univ : Finset (Fin n)))).erase ⊤,
      ∏ B ∈ π.val.parts, c #B = ∏ B ∈ π.val.parts, μ.freeCumulant #B := by
    intro π hπ
    refine Finset.prod_congr rfl fun B hB =>
      (ih #B ?_ (π.val.nonempty_of_mem_parts hB).card_ne_zero).symm
    refine (card_lt_card (ssubset_of_subset_of_ne (subset_univ B) fun hBu => ?_)).trans_eq
      (by rw [card_univ, Fintype.card_fin])
    exact (mem_erase.1 hπ).1 (Subtype.ext ((Finpartition.eq_top_of_mem_parts (hBu ▸ hB)).trans
      NoncrossingPartition.coe_top.symm))
  rw [← add_sum_erase _ _ (mem_univ ⊤), ← add_sum_erase _ _ (mem_univ ⊤),
    Finset.sum_congr rfl hrest,
    htop, prod_singleton, prod_singleton, card_univ, Fintype.card_fin] at hmc
  exact (add_right_cancel hmc).symm

/-- **Free cumulants in terms of moments.** The free cumulant `κ_n(μ)` is the sum over the
noncrossing partitions `π` of `{0, …, n - 1}` of the Möbius function `μ(π, 1_n)` of the lattice of
noncrossing partitions times the product of the moments `∫ x ^ #B dμ` over the blocks `B` of `π`.
In particular `κ_n(μ)` is a polynomial in the moments of `μ` of order at most `n`. -/
theorem freeCumulant_eq_sum_mu_mul_prod_integral_pow (n : ℕ) :
    μ.freeCumulant n = ∑ π : NoncrossingPartition (univ : Finset (Fin n)),
      IncidenceAlgebra.mu ℝ π ⊤ * ∏ B ∈ π.val.parts, ∫ x, x ^ #B ∂μ := by
  rw [freeCumulant, freeCumulant_eq_sum_mu_mul_partitionMoment]
  simp only [partitionMoment_const, eval_pow, eval_X]

/-- **Growth of free cumulants.** The free cumulants of a probability measure concentrated on
`[-r, r]` satisfy `|κ_n(μ)| ≤ (16 r) ^ n`. -/
theorem abs_freeCumulant_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {r : ℝ}
    (hμ : ∀ᵐ x ∂μ, |x| ≤ r) (n : ℕ) : |μ.freeCumulant n| ≤ (16 * r) ^ n := by
  have h := norm_freeCumulant_const_le_pow (fun p : ℝ[X] => ∫ x, p.eval x ∂μ) X
    (s := (univ : Finset (Fin n))) (nonneg_of_ae_abs_le hμ) fun k _ _ ↦ by
      simpa using abs_integral_pow_le hμ k
  rwa [freeCumulant_const_X, card_univ, Fintype.card_fin, Real.norm_eq_abs] at h

/-- **Free cumulants determine compactly supported laws.** Two compactly supported probability
measures on `ℝ` with the same free cumulants `κ_n` for `n ≥ 1` are equal. -/
theorem ext_of_forall_freeCumulant_eq {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : IsCompact μ.support) (hν : IsCompact ν.support)
    (h : ∀ n, n ≠ 0 → μ.freeCumulant n = ν.freeCumulant n) : μ = ν := by
  refine TauCeti.Measure.ext_of_forall_integral_pow_eq_of_support (hμ.union hν)
    (measure_mono_null (Set.compl_subset_compl.2 Set.subset_union_left) measure_compl_support)
    (measure_mono_null (Set.compl_subset_compl.2 Set.subset_union_right) measure_compl_support)
    fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have hs : (univ : Finset (Fin n)).Nonempty := univ_nonempty
  simpa only [card_univ, Fintype.card_fin] using
    (integral_pow_card_eq_sum_prod_freeCumulant μ hs).trans
      ((Finset.sum_congr rfl fun π _ => Finset.prod_congr rfl fun B hB =>
        h #B (π.val.nonempty_of_mem_parts hB).card_ne_zero).trans
        (integral_pow_card_eq_sum_prod_freeCumulant ν hs).symm)

/-- The moment functional of the point mass `δ_c` gives `x` the moments of the scalar `c` for
evaluation at `c`. -/
theorem momentSeries_dirac (c : ℝ) :
    momentSeries (fun p : ℝ[X] => ∫ x, p.eval x ∂dirac c) X =
      momentSeries (leval c) (algebraMap ℝ ℝ[X] c) := by
  ext k
  simp

/-- The free cumulants of the point mass `δ_c` are `κ₁(δ_c) = c` and `κ_n(δ_c) = 0` for
`n ≥ 2`. -/
@[simp]
theorem freeCumulant_dirac (c : ℝ) {n : ℕ} (hn : n ≠ 0) :
    (dirac c).freeCumulant n = if n = 1 then c else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [← coeff_freeCumulantSeries_eq_freeCumulant, coeff_succ_freeCumulantSeries,
    rSeries_congr _ _ fun k _ => congrArg (coeff k) (momentSeries_dirac c),
    rSeries_algebraMap (by simp), PowerSeries.coeff_C]
  simp

/-- **Free cumulants under dilations.** Dilating a measure by `r` multiplies its `n`-th free
cumulant by `r ^ n`: `κ_n(μ ∘ (r ·)⁻¹) = r ^ n κ_n(μ)`. -/
@[simp]
theorem freeCumulant_map_const_mul (r : ℝ) (n : ℕ) :
    (μ.map (r * ·)).freeCumulant n = r ^ n * μ.freeCumulant n := by
  -- A linear functional on `ℝ[X]` with the moments of `μ`, so that the cumulants are multilinear.
  let ψ : ℝ[X] →ₗ[ℝ] ℝ := lsum fun k => (∫ x, x ^ k ∂μ) • LinearMap.id
  have hψ (k : ℕ) : ψ ((X : ℝ[X]) ^ k) = ∫ x, x ^ k ∂μ := by
    simp [ψ, X_pow_eq_monomial]
  have h1 : momentSeries (fun p : ℝ[X] => ∫ x, p.eval x ∂μ.map (r * ·)) X =
      momentSeries ψ (r • (X : ℝ[X])) := by
    ext k
    rw [coeff_momentSeries, coeff_momentSeries, _root_.smul_pow, map_smul, hψ, smul_eq_mul,
      ← integral_pow_map_const_mul]
    simp
  have h2 : momentSeries (fun p : ℝ[X] => ∫ x, p.eval x ∂μ) X = momentSeries ψ X := by
    ext k
    rw [coeff_momentSeries, coeff_momentSeries, hψ]
    simp
  rw [← coeff_freeCumulantSeries_eq_freeCumulant, ← coeff_freeCumulantSeries_eq_freeCumulant,
    freeCumulantSeries_congr _ _ fun k _ => congrArg (coeff k) h1,
    freeCumulantSeries_congr _ _ fun k _ => congrArg (coeff k) h2, coeff_freeCumulantSeries,
    coeff_freeCumulantSeries, freeCumulant_smul ψ (fun _ => r) (fun _ => X)]
  simp

/-- The free cumulants `κ_n` of the zero measure vanish for `n ≥ 1`. -/
@[simp]
theorem freeCumulant_zero_measure {n : ℕ} (hn : n ≠ 0) : (0 : Measure ℝ).freeCumulant n = 0 := by
  simpa [zero_pow hn] using freeCumulant_map_const_mul (0 : Measure ℝ) 0 n

end MeasureTheory.Measure

namespace PositiveLinearMap

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (φ : A →ₚ[ℂ] ℂ)
  {a : A}

/-- **The free cumulants of a law are those of its realizations.** For a selfadjoint element `a`
of a C⋆-algebra, the free cumulants of its law `μ_a` with respect to a positive functional `φ`
are the free cumulants `κ_n(a, …, a)` of `a` for `φ`. -/
theorem ofReal_freeCumulant_law (ha : IsSelfAdjoint a) (n : ℕ) :
    ((law φ a).freeCumulant n : ℂ) = freeCumulant φ.toLinearMap (fun _ : Fin n => a) univ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [univ_eq_empty]
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  -- The moments of `a` are given by the moment–cumulant formula for the cumulants of `μ_a`.
  rw [freeCumulant_const_eq_of_forall_apply_pow φ.toLinearMap
    (fun k => ((law φ a).freeCumulant k : ℂ)) univ_nonempty ?_, card_univ, Fintype.card_fin]
  intro t _ ht
  rw [coe_toLinearMap, ← ofReal_integral_pow_law φ ha,
    Measure.integral_pow_card_eq_sum_prod_freeCumulant _ ht]
  simp

/-- For a selfadjoint element `a` of a C⋆-algebra, the free cumulant of the constant word
`(a, …, a)` along a finite set `s` of positions in a linear order is the free cumulant
`κ_{|s|}(μ_a)` of the law of `a`. -/
theorem freeCumulant_const_eq_ofReal_freeCumulant_law (ha : IsSelfAdjoint a) {α : Type*}
    [LinearOrder α] (s : Finset α) :
    freeCumulant φ.toLinearMap (fun _ : α => a) s = ((law φ a).freeCumulant #s : ℂ) := by
  rw [freeCumulant_const_eq_coeff_freeCumulantSeries, coeff_freeCumulantSeries,
    ofReal_freeCumulant_law φ ha]

end PositiveLinearMap

namespace MeasureTheory.Measure

/-- **Free cumulants linearize free convolution.** For compactly supported probability measures
`μ` and `ν` on `ℝ` and `n ≥ 1`, `κ_n(μ ⊞ ν) = κ_n(μ) + κ_n(ν)`. -/
theorem freeCumulant_freeConv {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsCompact μ.support) (hν : IsCompact ν.support) {n : ℕ} (hn : n ≠ 0) :
    (μ.freeConv ν).freeCumulant n = μ.freeCumulant n + ν.freeCumulant n := by
  have : ∀ i, IsProbabilityMeasure (![μ, ν] i) := Fin.forall_fin_two.2 ⟨‹_›, ‹_›⟩
  obtain ⟨A, _, _, _, φ, a, hφ, ha, hfree, hlaw, -⟩ :=
    exists_isFreelyIndependentElements_law_eq ![μ, ν] (Fin.forall_fin_two.2 ⟨hμ, hν⟩)
  have h0 : law φ (a 0) = μ := hlaw 0
  have h1 : law φ (a 1) = ν := hlaw 1
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  apply Complex.ofReal_injective
  rw [← h0, ← h1, ← hfree.law_add hφ (by decide : (0 : Fin 2) ≠ 1) (ha 0) (ha 1),
    Complex.ofReal_add, ofReal_freeCumulant_law φ ((ha 0).add (ha 1)),
    ofReal_freeCumulant_law φ (ha 0), ofReal_freeCumulant_law φ (ha 1)]
  exact hfree.freeCumulant_add hφ (by decide) univ_nonempty

/-- **Free cumulants of free convolution powers.** For a compactly supported probability measure
`μ` on `ℝ` and `n ≥ 1`, `κ_n(μ^{⊞N}) = N κ_n(μ)`. -/
theorem freeCumulant_freeConvPow {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) {n : ℕ} (hn : n ≠ 0) (N : ℕ) :
    (μ.freeConvPow N).freeCumulant n = N * μ.freeCumulant n := by
  induction N with
  | zero => simp [freeCumulant_dirac 0 hn]
  | succ N ih =>
    have := isProbabilityMeasure_freeConvPow hμ N
    rw [freeConvPow_succ, freeCumulant_freeConv (isCompact_support_freeConvPow μ N) hμ hn, ih]
    push_cast
    ring

/-- **Free cumulants under translations.** Translating a compactly supported probability measure
by `c` shifts its mean by `c` and leaves its other free cumulants unchanged: for `n ≥ 1`,
`κ_n(μ ∘ (· + c)⁻¹) = κ_n(μ) + c` if `n = 1` and `κ_n(μ)` otherwise. -/
theorem freeCumulant_map_add_const {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) (c : ℝ) {n : ℕ} (hn : n ≠ 0) :
    (μ.map (· + c)).freeCumulant n = μ.freeCumulant n + if n = 1 then c else 0 := by
  rw [← freeConv_dirac μ hμ, freeCumulant_freeConv hμ (isCompact_support_dirac c) hn,
    freeCumulant_dirac c hn]

/-- The free cumulants of the semicircle law of centre `c` and variance `v` are `κ₁ = c`,
`κ₂ = v` and `κ_n = 0` for `n ≥ 3`. -/
@[simp]
theorem freeCumulant_semicircleReal (c : ℝ) (v : ℝ≥0) {n : ℕ} (hn : n ≠ 0) :
    (semicircleReal c v).freeCumulant n = if n = 1 then c else if n = 2 then (v : ℝ) else 0 := by
  rcases eq_or_ne n 1 with rfl | hn1
  · simp [integral_id_semicircleReal]
  obtain ⟨A, _, _, _, φ, a, -, ha, -, hlaw, -⟩ :=
    exists_isFreelyIndependentElements_law_eq (fun _ : Unit => semicircleReal c v)
      fun _ => isCompact_support_semicircleReal c v
  obtain ⟨-, -, hκ⟩ := (law_eq_semicircleReal_iff_freeCumulant φ (ha ()) c v).1
    (hlaw ())
  apply Complex.ofReal_injective
  rw [← hlaw (), ofReal_freeCumulant_law φ (ha ()), hκ n (by omega)]
  split_ifs <;> simp

/-- **Semicircle laws form a semigroup under free convolution.**
`semicircleReal c v ⊞ semicircleReal d w = semicircleReal (c + d) (v + w)`. -/
@[simp]
theorem semicircleReal_freeConv_semicircleReal (c d : ℝ) (v w : ℝ≥0) :
    (semicircleReal c v).freeConv (semicircleReal d w) = semicircleReal (c + d) (v + w) := by
  have hcv := isCompact_support_semicircleReal c v
  have hdw := isCompact_support_semicircleReal d w
  have := isProbabilityMeasure_freeConv hcv hdw
  refine ext_of_forall_freeCumulant_eq (isCompact_support_freeConv _ _)
    (isCompact_support_semicircleReal _ _) fun n hn => ?_
  rw [freeCumulant_freeConv hcv hdw hn, freeCumulant_semicircleReal _ _ hn,
    freeCumulant_semicircleReal _ _ hn, freeCumulant_semicircleReal _ _ hn]
  split_ifs <;> simp

/-- The free convolution powers of a semicircle law are semicircle laws:
`(semicircleReal c v)^{⊞N} = semicircleReal (N c) (N v)`. -/
@[simp]
theorem freeConvPow_semicircleReal (c : ℝ) (v : ℝ≥0) (N : ℕ) :
    (semicircleReal c v).freeConvPow N = semicircleReal (N * c) (N * v) := by
  have hcv := isCompact_support_semicircleReal c v
  have := isProbabilityMeasure_freeConvPow hcv N
  refine ext_of_forall_freeCumulant_eq (isCompact_support_freeConvPow _ _)
    (isCompact_support_semicircleReal _ _) fun n hn => ?_
  rw [freeCumulant_freeConvPow hcv hn, freeCumulant_semicircleReal _ _ hn,
    freeCumulant_semicircleReal _ _ hn]
  split_ifs <;> simp

end MeasureTheory.Measure
