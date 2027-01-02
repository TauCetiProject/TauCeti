/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.VonMisesFisher.MaximumLikelihood
public import Mathlib.Analysis.SpecialFunctions.Artanh
import TauCeti.Probability.Distributions.VonMisesFisher.MeanResultantLength
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Bessel.ComplexI
import TauCeti.Analysis.Normed.Module.Normalize

/-!
# Existence and uniqueness of the von Mises–Fisher maximum likelihood estimate

For a finite sample `x : ι → sphere (0 : E) 1` on the unit sphere of a finite-dimensional real
inner product space `E`, `TauCeti.Probability.vmfLogLikelihood` is maximized over unit directions
`m` and concentrations `κ ≥ 0`. Writing `S = ∑ i, (x i : E)` for the resultant and
`n = Fintype.card ι` for the sample size, the triangle inequality gives `0 ≤ ‖S‖ ≤ n`.

This file builds on the mean resultant length `TauCeti.Probability.vmfMeanResultantLength` and
the likelihood criterion `TauCeti.Probability.isMaxOn_vmfLogLikelihood_iff` (both valid in every
positive dimension, including dimension one) to develop the inversion of `A_d` and the existence
and uniqueness theory of the MLE in every dimension (including `d = 0` and `d = 1`):

* `TauCeti.Probability.vmfMeanResultantLength_eq_zero_iff`: for `κ ≥ 0`, `A_d(κ) = 0 ↔ κ = 0` in
  every dimension `d : ℕ`.
* `TauCeti.Probability.bijOn_vmfMeanResultantLength_Ici` and
  `TauCeti.Probability.existsUnique_vmfMeanResultantLength_eq_iff`: for every `d > 0`, `A_d` maps
  `[0, ∞)` bijectively onto `[0, 1)`.
* `TauCeti.Probability.vmfMeanResultantLengthInv`: the inverse `A_d⁻¹ : [0, 1) → [0, ∞)` (totalized
  to `0` outside the range via `Function.extend`), proved strictly increasing, continuous on
  `[0, 1)`, diverging to `+∞` as `r → 1⁻`, and equal to `Real.artanh r` on `[0, ∞)` in dimension
  one.
* `TauCeti.Probability.isMaxOn_vmfLogLikelihood_iff_snd_eq_zero`,
  `TauCeti.Probability.isMaxOn_vmfLogLikelihood_iff_eq_vmfMeanResultantLengthInv`,
  `TauCeti.Probability.not_isMaxOn_vmfLogLikelihood_of_norm_sum_eq_card`, and
  `TauCeti.Probability.vmfLogLikelihood_pos_of_isMaxOn`: complete characterizations of maximizers
  in the balanced (`S = 0`), interior (`0 < ‖S‖ < n`), and aligned (`‖S‖ = n`) regimes.
* `TauCeti.Probability.exists_isMaxOn_vmfLogLikelihood_iff`: for a nonempty sample, a maximizer
  exists if and only if `‖S‖ < n`.
* `TauCeti.Probability.existsUnique_isMaxOn_vmfLogLikelihood_iff` and
  `TauCeti.Probability.existsUnique_isMax_vmfLogLikelihood_iff`: a unique maximizer over `κ ≥ 0`
  exists if and only if `0 < ‖S‖ < n`.

## References

* A. Banerjee, I. S. Dhillon, J. Ghosh and S. Sra, *Clustering on the unit hypersphere
  using von Mises–Fisher distributions*, J. Mach. Learn. Res. 6 (2005), 1345–1382,
  Section 2.2 and Appendix A.1.
* K. V. Mardia and P. E. Jupp, *Directional Statistics*, Wiley (2000), Section 10.3.1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Real Set Filter
open scoped RealInnerProductSpace Topology

namespace TauCeti.Probability

section MeanResultantLengthInversion

/-- At nonnegative concentration, the mean resultant length vanishes if and only if the
concentration is zero, in every dimension. -/
theorem vmfMeanResultantLength_eq_zero_iff (d : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) :
    vmfMeanResultantLength d κ = 0 ↔ κ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rcases hκ.eq_or_lt with rfl | hpos
  · rfl
  rcases d.eq_zero_or_pos with rfl | hd
  · rw [vmfMeanResultantLength_zero_left] at h
    exact absurd h (inv_pos.mpr (vmfMeanResultantLength_pos two_pos hpos)).ne'
  · exact absurd h (vmfMeanResultantLength_pos hd hpos).ne'

/-- In every dimension `d : ℕ`, the mean resultant length is injective on `[0, ∞)`. -/
private theorem injective_vmfMeanResultantLength_Ici (d : ℕ) :
    Function.Injective (fun κ : Ici (0 : ℝ) ↦ vmfMeanResultantLength d κ) := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
  apply Subtype.ext
  rcases d.eq_zero_or_pos with rfl | hd
  · simp only [vmfMeanResultantLength_zero_left, inv_inj] at hab
    exact (strictMonoOn_vmfMeanResultantLength two_pos).injOn ha hb hab
  · exact (strictMonoOn_vmfMeanResultantLength hd).injOn ha hb hab

/-- In every positive dimension `d > 0`, the mean resultant length maps `[0, ∞)` bijectively onto
`[0, 1)`. -/
theorem bijOn_vmfMeanResultantLength_Ici {d : ℕ} (hd : 0 < d) :
    BijOn (vmfMeanResultantLength d) (Ici 0) (Ico 0 1) :=
  ⟨fun κ hκ ↦ ⟨vmfMeanResultantLength_nonneg hd hκ, vmfMeanResultantLength_lt_one hd κ⟩,
    (strictMonoOn_vmfMeanResultantLength hd).injOn,
    (image_vmfMeanResultantLength_Ici hd).symm.subset⟩

/-- In every positive dimension `d > 0`, the equation `A_d(κ) = r` has a unique nonnegative
solution `κ` if and only if `0 ≤ r < 1`. -/
theorem existsUnique_vmfMeanResultantLength_eq_iff {d : ℕ} (hd : 0 < d) (r : ℝ) :
    (∃! κ : ℝ, 0 ≤ κ ∧ vmfMeanResultantLength d κ = r) ↔ 0 ≤ r ∧ r < 1 := by
  have hbij := bijOn_vmfMeanResultantLength_Ici hd
  constructor
  · rintro ⟨κ, ⟨hκ, rfl⟩, -⟩
    exact hbij.mapsTo hκ
  · intro hr
    obtain ⟨κ, hκ, hκr⟩ := hbij.surjOn hr
    exact ⟨κ, ⟨hκ, hκr⟩, fun κ' ⟨hκ', hκ'r⟩ ↦ hbij.injOn hκ' hκ (hκ'r.trans hκr.symm)⟩

/-- In every positive dimension `d > 0`, the equation `A_d(κ) = r` has a unique positive solution
`κ` if and only if `0 < r < 1`. -/
theorem existsUnique_pos_vmfMeanResultantLength_eq_iff {d : ℕ} (hd : 0 < d) (r : ℝ) :
    (∃! κ : ℝ, 0 < κ ∧ vmfMeanResultantLength d κ = r) ↔ 0 < r ∧ r < 1 := by
  constructor
  · rintro ⟨κ, ⟨hκ, rfl⟩, -⟩
    exact ⟨vmfMeanResultantLength_pos hd hκ, vmfMeanResultantLength_lt_one hd κ⟩
  · rintro ⟨hr0, hr1⟩
    obtain ⟨κ, ⟨hκ, hκr⟩, huniq⟩ :=
      (existsUnique_vmfMeanResultantLength_eq_iff hd r).mpr ⟨hr0.le, hr1⟩
    have hκpos : 0 < κ := hκ.lt_of_ne' fun h0 ↦ by
      rw [h0, vmfMeanResultantLength_zero] at hκr
      exact hr0.ne hκr
    exact ⟨κ, ⟨hκpos, hκr⟩, fun κ' ⟨hκ', hκ'r⟩ ↦ huniq κ' ⟨hκ'.le, hκ'r⟩⟩

/-- The inverse of the mean resultant length `A_d` on `[0, 1)`: returns the unique nonnegative
concentration `κ` with `vmfMeanResultantLength d κ = r` whenever a nonnegative preimage exists,
and `0` otherwise. -/
def vmfMeanResultantLengthInv (d : ℕ) : ℝ → ℝ :=
  Function.extend (fun κ : Ici (0 : ℝ) ↦ vmfMeanResultantLength d κ) Subtype.val (fun _ ↦ 0)

/-- In every dimension, `A_d⁻¹ (A_d κ) = κ` for `κ ≥ 0`. -/
theorem vmfMeanResultantLengthInv_vmfMeanResultantLength (d : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) :
    vmfMeanResultantLengthInv d (vmfMeanResultantLength d κ) = κ :=
  (injective_vmfMeanResultantLength_Ici d).extend_apply Subtype.val (fun _ ↦ 0) ⟨κ, hκ⟩

/-- The inverse mean resultant length is always nonnegative. -/
theorem vmfMeanResultantLengthInv_nonneg (d : ℕ) (r : ℝ) :
    0 ≤ vmfMeanResultantLengthInv d r := by
  by_cases h : ∃ κ : Ici (0 : ℝ), vmfMeanResultantLength d κ = r
  · rcases h with ⟨⟨κ, hκ⟩, rfl⟩
    simpa [vmfMeanResultantLengthInv_vmfMeanResultantLength d hκ] using hκ
  · rw [vmfMeanResultantLengthInv, Function.extend_apply' _ _ _ h]

/-- At `r = 0`, the inverse mean resultant length is `0` in every dimension. -/
@[simp]
theorem vmfMeanResultantLengthInv_zero (d : ℕ) : vmfMeanResultantLengthInv d 0 = 0 := by
  simpa using vmfMeanResultantLengthInv_vmfMeanResultantLength d le_rfl

/-- In positive dimension, the inverse mean resultant length vanishes outside `[0, 1)`. -/
theorem vmfMeanResultantLengthInv_eq_zero_of_notMem_Ico {d : ℕ} (hd : 0 < d) {r : ℝ}
    (hr : r ∉ Ico 0 1) : vmfMeanResultantLengthInv d r = 0 :=
  Function.extend_apply' _ _ _ fun ⟨κ, hκ⟩ ↦
    hr (hκ ▸ (bijOn_vmfMeanResultantLength_Ici hd).mapsTo κ.property)

/-- In positive dimension, `A_d (A_d⁻¹ r) = r` for `0 ≤ r < 1`. -/
theorem vmfMeanResultantLength_vmfMeanResultantLengthInv {d : ℕ} (hd : 0 < d) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    vmfMeanResultantLength d (vmfMeanResultantLengthInv d r) = r := by
  obtain ⟨κ, hκ, rfl⟩ := (image_vmfMeanResultantLength_Ici hd).symm.subset ⟨hr0, hr1⟩
  rw [vmfMeanResultantLengthInv_vmfMeanResultantLength d hκ]

/-- In positive dimension, for `0 ≤ r < 1` and `κ ≥ 0`, `A_d⁻¹ r = κ` if and only if
`A_d κ = r`. -/
theorem vmfMeanResultantLengthInv_eq_iff {d : ℕ} (hd : 0 < d) {r κ : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hκ : 0 ≤ κ) :
    vmfMeanResultantLengthInv d r = κ ↔ vmfMeanResultantLength d κ = r := by
  constructor
  · rintro rfl
    exact vmfMeanResultantLength_vmfMeanResultantLengthInv hd hr0 hr1
  · rintro rfl
    exact vmfMeanResultantLengthInv_vmfMeanResultantLength d hκ

/-- In positive dimension, `A_d⁻¹ r > 0` for `0 < r < 1`. -/
theorem vmfMeanResultantLengthInv_pos {d : ℕ} (hd : 0 < d) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    0 < vmfMeanResultantLengthInv d r := by
  refine (vmfMeanResultantLengthInv_nonneg d r).lt_of_ne' fun h0 ↦ ?_
  have h := vmfMeanResultantLength_vmfMeanResultantLengthInv hd hr0.le hr1
  rw [h0, vmfMeanResultantLength_zero] at h
  exact hr0.ne h

/-- In positive dimension, the inverse mean resultant length is strictly increasing on
`[0, 1)`. -/
theorem strictMonoOn_vmfMeanResultantLengthInv {d : ℕ} (hd : 0 < d) :
    StrictMonoOn (vmfMeanResultantLengthInv d) (Ico 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  by_contra hle
  have hmono := (strictMonoOn_vmfMeanResultantLength hd).monotoneOn
    (vmfMeanResultantLengthInv_nonneg d r₂) (vmfMeanResultantLengthInv_nonneg d r₁) (not_lt.mp hle)
  rw [vmfMeanResultantLength_vmfMeanResultantLengthInv hd hr₂.1 hr₂.2,
    vmfMeanResultantLength_vmfMeanResultantLengthInv hd hr₁.1 hr₁.2] at hmono
  exact hlt.not_ge hmono

/-- In every dimension, the inverse mean resultant length is continuous on `[0, 1)` (at `d = 0`
it is identically zero on `[0, 1)`). -/
theorem continuousOn_vmfMeanResultantLengthInv (d : ℕ) :
    ContinuousOn (vmfMeanResultantLengthInv d) (Ico 0 1) := by
  rcases d.eq_zero_or_pos with rfl | hd
  · refine (continuousOn_const (c := (0 : ℝ))).congr fun r hr ↦ ?_
    rcases hr.1.eq_or_lt with rfl | hrpos
    · exact vmfMeanResultantLengthInv_zero 0
    · refine Function.extend_apply' _ _ _ fun ⟨⟨κ, hκ⟩, hκr⟩ ↦ ?_
      rcases hκ.eq_or_lt with rfl | hκpos
      · rw [vmfMeanResultantLength_zero] at hκr
        exact hrpos.ne hκr
      · rw [vmfMeanResultantLength_zero_left] at hκr
        have hgt : 1 < (vmfMeanResultantLength 2 κ)⁻¹ :=
          (one_lt_inv₀ (vmfMeanResultantLength_pos two_pos hκpos)).mpr
            (vmfMeanResultantLength_lt_one two_pos κ)
        linarith [hr.2]
  · let e : Ici (0 : ℝ) ≃o Ico (0 : ℝ) 1 :=
      { toFun := fun κ ↦ ⟨vmfMeanResultantLength d κ.val,
          (bijOn_vmfMeanResultantLength_Ici hd).mapsTo κ.property⟩
        invFun := fun r ↦ ⟨vmfMeanResultantLengthInv d r.val,
          vmfMeanResultantLengthInv_nonneg d r.val⟩
        left_inv := fun κ ↦ Subtype.ext <|
          vmfMeanResultantLengthInv_vmfMeanResultantLength d κ.property
        right_inv := fun r ↦ Subtype.ext <|
          vmfMeanResultantLength_vmfMeanResultantLengthInv hd r.property.1 r.property.2
        map_rel_iff' := fun {a b} ↦
          (strictMonoOn_vmfMeanResultantLength hd).le_iff_le a.property b.property }
    exact continuousOn_iff_continuous_domRestrict.mpr
      (continuous_subtypeVal.comp e.symm.toHomeomorph.continuous)

/-- In positive dimension, the inverse mean resultant length diverges to `+∞` as `r → 1⁻`. -/
theorem tendsto_vmfMeanResultantLengthInv_nhdsLT_one {d : ℕ} (hd : 0 < d) :
    Tendsto (vmfMeanResultantLengthInv d) (𝓝[<] 1) atTop := by
  refine tendsto_atTop.mpr fun M ↦ ?_
  set K := max M 0
  have hK0 : 0 ≤ K := le_max_right M 0
  filter_upwards [Ioo_mem_nhdsLT (vmfMeanResultantLength_lt_one hd K)] with r hr
  have hr0 : 0 ≤ r := (vmfMeanResultantLength_nonneg hd hK0).trans hr.1.le
  have hlt := strictMonoOn_vmfMeanResultantLengthInv hd
    ⟨vmfMeanResultantLength_nonneg hd hK0, vmfMeanResultantLength_lt_one hd K⟩
    ⟨hr0, hr.2⟩ hr.1
  rw [vmfMeanResultantLengthInv_vmfMeanResultantLength d hK0] at hlt
  exact (le_max_left M 0).trans hlt.le

/-- In dimension one, the inverse mean resultant length agrees with `Real.artanh` on `[0, ∞)`
(both vanish on `[1, ∞)`). -/
theorem vmfMeanResultantLengthInv_one {r : ℝ} (hr0 : 0 ≤ r) :
    vmfMeanResultantLengthInv 1 r = artanh r := by
  rcases lt_or_ge r 1 with hr1 | hr1
  · exact (vmfMeanResultantLengthInv_eq_iff one_pos hr0 hr1 (artanh_nonneg hr0)).mpr
      ((vmfMeanResultantLength_one (artanh_nonneg hr0)).trans
        (tanh_artanh ⟨by linarith, hr1⟩))
  · rw [vmfMeanResultantLengthInv_eq_zero_of_notMem_Ico one_pos fun h ↦ hr1.not_gt h.2,
      artanh_eq_zero_iff.mpr (Or.inr (Or.inr hr1))]

end MeanResultantLengthInversion

section MaximumLikelihoodExistence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]

/-- Simultaneously negating the direction and concentration leaves `vmfLogLikelihood` unchanged,
as both determine the same natural parameter `κ • m`. -/
@[simp]
theorem vmfLogLikelihood_neg_neg (x : ι → sphere (0 : E) 1) (m : sphere (0 : E) 1) (κ : ℝ) :
    vmfLogLikelihood x (-m) (-κ) = vmfLogLikelihood x m κ := by
  have h : (-κ) • ((-m : sphere (0 : E) 1) : E) = κ • (m : E) := by
    rw [coe_neg_sphere, smul_neg, neg_smul, neg_neg]
  rw [vmfLogLikelihood_def, vmfLogLikelihood_def, h]

/-- Simultaneously negating the direction and concentration preserves maximality of
`vmfLogLikelihood` over nonnegative concentrations. -/
theorem isMaxOn_vmfLogLikelihood_neg_neg_iff (x : ι → sphere (0 : E) 1)
    (p : sphere (0 : E) 1 × ℝ) :
    IsMaxOn (fun q : sphere (0 : E) 1 × ℝ ↦ vmfLogLikelihood x q.1 q.2) {q | 0 ≤ q.2}
        (-p.1, -p.2) ↔
      IsMaxOn (fun q : sphere (0 : E) 1 × ℝ ↦ vmfLogLikelihood x q.1 q.2) {q | 0 ≤ q.2} p := by
  simp only [isMaxOn_iff, vmfLogLikelihood_neg_neg]

/-- For a nonempty sample with zero resultant, a pair `(m, κ)` maximizes the log-likelihood over
nonnegative concentrations if and only if `κ = 0`. -/
theorem isMaxOn_vmfLogLikelihood_iff_snd_eq_zero [Nonempty ι]
    (x : ι → sphere (0 : E) 1) (hS : ∑ i, (x i : E) = 0) (p : sphere (0 : E) 1 × ℝ) :
    IsMaxOn (fun q : sphere (0 : E) 1 × ℝ ↦ vmfLogLikelihood x q.1 q.2) {q | 0 ≤ q.2} p ↔
      p.2 = 0 := by
  wlog hp : 0 ≤ p.2 generalizing p
  · rw [← isMaxOn_vmfLogLikelihood_neg_neg_iff x p, this (-p.1, -p.2) (by linarith), neg_eq_zero]
  rw [isMaxOn_vmfLogLikelihood_iff_integral_eq x p hp, hS, smul_zero,
    integral_coe_vonMisesFisherMeasure p.1 hp, smul_eq_zero,
    or_iff_left (ne_zero_of_mem_sphere one_ne_zero p.1),
    vmfMeanResultantLength_eq_zero_iff _ hp]

/-- When `0 < ‖S‖ < n`, a feasible pair maximizes the log-likelihood if and only if its direction
is `S / ‖S‖` and its concentration is `A_d⁻¹(‖S‖ / n)`. -/
theorem isMaxOn_vmfLogLikelihood_iff_eq_vmfMeanResultantLengthInv (x : ι → sphere (0 : E) 1)
    (hS : 0 < ‖∑ i, (x i : E)‖) (hSn : ‖∑ i, (x i : E)‖ < Fintype.card ι)
    (p : sphere (0 : E) 1 × ℝ) (hp : 0 ≤ p.2) :
    IsMaxOn (fun q : sphere (0 : E) 1 × ℝ ↦ vmfLogLikelihood x q.1 q.2) {q | 0 ≤ q.2} p ↔
      ((p.1 : E) = ‖∑ i, (x i : E)‖⁻¹ • ∑ i, (x i : E) ∧
        p.2 = vmfMeanResultantLengthInv (Module.finrank ℝ E)
          (‖∑ i, (x i : E)‖ / Fintype.card ι)) := by
  have : Nonempty ι := Finset.univ_nonempty_iff.mp
    (Finset.nonempty_of_sum_ne_zero (norm_pos_iff.mp hS))
  have : Nontrivial E := nontrivial_of_ne (p.1 : E) 0 (ne_zero_of_mem_sphere one_ne_zero p.1)
  have hn : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [isMaxOn_vmfLogLikelihood_iff x hS p hp, eq_comm (a := p.2),
    vmfMeanResultantLengthInv_eq_iff (Module.finrank_pos (R := ℝ) (M := E))
      (div_nonneg hS.le hn.le) ((div_lt_one hn).mpr hSn) hp]

/-- For a nonempty sample whose resultant has norm equal to the sample size, no pair maximizes the
log-likelihood over nonnegative concentrations. -/
theorem not_isMaxOn_vmfLogLikelihood_of_norm_sum_eq_card [Nonempty ι]
    (x : ι → sphere (0 : E) 1) (hS : ‖∑ i, (x i : E)‖ = Fintype.card ι)
    (p : sphere (0 : E) 1 × ℝ) :
    ¬ IsMaxOn (fun q : sphere (0 : E) 1 × ℝ ↦ vmfLogLikelihood x q.1 q.2) {q | 0 ≤ q.2} p := by
  wlog hp : 0 ≤ p.2 generalizing p
  · rw [← isMaxOn_vmfLogLikelihood_neg_neg_iff x p]
    exact this (-p.1, -p.2) (by linarith)
  intro hmax
  have : Nontrivial E := nontrivial_of_ne (p.1 : E) 0 (ne_zero_of_mem_sphere one_ne_zero p.1)
  have hn : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hSpos : 0 < ‖∑ i, (x i : E)‖ := hS.symm ▸ hn
  have hA := ((isMaxOn_vmfLogLikelihood_iff x hSpos p hp).mp hmax).2
  rw [hS, div_self hn.ne'] at hA
  exact (vmfMeanResultantLength_lt_one (Module.finrank_pos (R := ℝ) (M := E)) p.2).ne hA

/-- For a sample with nonzero resultant, the log-likelihood at any maximizer over nonnegative
concentrations is strictly positive. -/
theorem vmfLogLikelihood_pos_of_isMaxOn (x : ι → sphere (0 : E) 1)
    (hS : 0 < ‖∑ i, (x i : E)‖) {p : sphere (0 : E) 1 × ℝ}
    (hmax : IsMaxOn (fun q : sphere (0 : E) 1 × ℝ ↦ vmfLogLikelihood x q.1 q.2)
      {q | 0 ≤ q.2} p) :
    0 < vmfLogLikelihood x p.1 p.2 := by
  have h0 : 0 ≤ vmfLogLikelihood x p.1 p.2 := by
    simpa only [vmfLogLikelihood_zero] using
      isMaxOn_iff.mp hmax (p.1, 0) (Set.mem_ofPred_eq.mpr le_rfl)
  refine h0.lt_of_ne' fun heq ↦ ?_
  have hmax0 : IsMaxOn (fun q : sphere (0 : E) 1 × ℝ ↦ vmfLogLikelihood x q.1 q.2)
      {q | 0 ≤ q.2} (p.1, 0) :=
    isMaxOn_iff.mpr fun q hq ↦ by
      rw [vmfLogLikelihood_zero, ← heq]
      exact hmax hq
  have hA := ((isMaxOn_vmfLogLikelihood_iff x hS (p.1, 0) le_rfl).mp hmax0).2
  have : Nonempty ι := Finset.univ_nonempty_iff.mp
    (Finset.nonempty_of_sum_ne_zero (norm_pos_iff.mp hS))
  have hdiv : 0 < ‖∑ i, (x i : E)‖ / Fintype.card ι :=
    div_pos hS (Nat.cast_pos.mpr Fintype.card_pos)
  rw [vmfMeanResultantLength_zero] at hA
  exact hdiv.ne hA

/-- For a nonempty sample on the unit sphere, the von Mises–Fisher log-likelihood attains its
maximum over nonnegative concentrations if and only if `‖∑ xᵢ‖ < Fintype.card ι`. -/
theorem exists_isMaxOn_vmfLogLikelihood_iff [Nonempty ι] (x : ι → sphere (0 : E) 1) :
    (∃ p : sphere (0 : E) 1 × ℝ, 0 ≤ p.2 ∧
        IsMaxOn (fun q : sphere (0 : E) 1 × ℝ ↦ vmfLogLikelihood x q.1 q.2) {q | 0 ≤ q.2} p) ↔
      ‖∑ i, (x i : E)‖ < Fintype.card ι := by
  constructor
  · rintro ⟨p, -, hmax⟩
    have hle : ‖∑ i, (x i : E)‖ ≤ Fintype.card ι :=
      (norm_sum_le Finset.univ fun i ↦ (x i : E)).trans (by simp)
    exact hle.lt_of_ne fun heq ↦
      not_isMaxOn_vmfLogLikelihood_of_norm_sum_eq_card x heq p hmax
  · intro hSn
    rcases (norm_nonneg (∑ i, (x i : E))).eq_or_lt with hS0 | hSpos
    · let e : sphere (0 : E) 1 := x (Classical.arbitrary ι)
      exact ⟨(e, 0), le_rfl,
        (isMaxOn_vmfLogLikelihood_iff_snd_eq_zero x (norm_eq_zero.mp hS0.symm) (e, 0)).mpr rfl⟩
    · let m₀ : sphere (0 : E) 1 := sphereDirection (x (Classical.arbitrary ι)) (∑ i, (x i : E))
      let κ₀ := vmfMeanResultantLengthInv (Module.finrank ℝ E)
        (‖∑ i, (x i : E)‖ / Fintype.card ι)
      have hκ₀ : 0 ≤ κ₀ := vmfMeanResultantLengthInv_nonneg _ _
      exact ⟨(m₀, κ₀), hκ₀,
        (isMaxOn_vmfLogLikelihood_iff_eq_vmfMeanResultantLengthInv x hSpos hSn (m₀, κ₀) hκ₀).mpr
          ⟨by simpa only [NormedSpace.normalize] using
              coe_sphereDirection_of_ne_zero (x (Classical.arbitrary ι)) (norm_pos_iff.mp hSpos),
            rfl⟩⟩

/-- **Existence and uniqueness of the von Mises–Fisher MLE.** For any finite sample on the unit
sphere of a finite-dimensional real inner product space, the log-likelihood has a unique maximizer
over nonnegative concentrations if and only if `0 < ‖∑ xᵢ‖ < Fintype.card ι`. -/
theorem existsUnique_isMaxOn_vmfLogLikelihood_iff (x : ι → sphere (0 : E) 1) :
    (∃! p : sphere (0 : E) 1 × ℝ, 0 ≤ p.2 ∧
        IsMaxOn (fun q : sphere (0 : E) 1 × ℝ ↦ vmfLogLikelihood x q.1 q.2) {q | 0 ≤ q.2} p) ↔
      0 < ‖∑ i, (x i : E)‖ ∧ ‖∑ i, (x i : E)‖ < Fintype.card ι := by
  constructor
  · rintro ⟨p, ⟨hp, hmax⟩, huniq⟩
    have hSpos : 0 < ‖∑ i, (x i : E)‖ := by
      refine (norm_nonneg _).lt_of_ne' fun hS0 ↦ ?_
      have hmax0 : ∀ m : sphere (0 : E) 1,
          IsMaxOn (fun q : sphere (0 : E) 1 × ℝ ↦ vmfLogLikelihood x q.1 q.2)
            {q | 0 ≤ q.2} (m, 0) := fun m ↦ by
        rcases isEmpty_or_nonempty ι with _ | _
        · exact isMaxOn_iff.mpr fun _ _ ↦ by simp
        · exact (isMaxOn_vmfLogLikelihood_iff_snd_eq_zero x (norm_eq_zero.mp hS0) (m, 0)).mpr rfl
      have h1 : (p.1, (0 : ℝ)) = p := huniq (p.1, 0) ⟨le_rfl, hmax0 p.1⟩
      have h2 : (-p.1, (0 : ℝ)) = p := huniq (-p.1, 0) ⟨le_rfl, hmax0 (-p.1)⟩
      exact ne_neg_of_mem_unit_sphere ℝ p.1 (congrArg Prod.fst (h2.trans h1.symm)).symm
    have : Nonempty ι := Finset.univ_nonempty_iff.mp
      (Finset.nonempty_of_sum_ne_zero (norm_pos_iff.mp hSpos))
    exact ⟨hSpos, (exists_isMaxOn_vmfLogLikelihood_iff x).mp ⟨p, hp, hmax⟩⟩
  · rintro ⟨hSpos, hSn⟩
    have : Nonempty ι := Finset.univ_nonempty_iff.mp
      (Finset.nonempty_of_sum_ne_zero (norm_pos_iff.mp hSpos))
    obtain ⟨p₀, hp₀, hmax₀⟩ := (exists_isMaxOn_vmfLogLikelihood_iff x).mpr hSn
    obtain ⟨hm₀, hκ₀⟩ :=
      (isMaxOn_vmfLogLikelihood_iff_eq_vmfMeanResultantLengthInv x hSpos hSn p₀ hp₀).mp hmax₀
    refine ⟨p₀, ⟨hp₀, hmax₀⟩, fun p ⟨hp, hmax⟩ ↦ ?_⟩
    obtain ⟨hm, hκ⟩ :=
      (isMaxOn_vmfLogLikelihood_iff_eq_vmfMeanResultantLengthInv x hSpos hSn p hp).mp hmax
    exact Prod.ext (Subtype.ext (hm.trans hm₀.symm)) (hκ.trans hκ₀.symm)

/-- **Existence and uniqueness of the von Mises–Fisher MLE (inequality form).** Over `κ ≥ 0`,
a unique maximizer of `vmfLogLikelihood x` exists if and only if `0 < ‖∑ xᵢ‖ < Fintype.card ι`. -/
theorem existsUnique_isMax_vmfLogLikelihood_iff (x : ι → sphere (0 : E) 1) :
    (∃! p : sphere (0 : E) 1 × ℝ, 0 ≤ p.2 ∧
        ∀ q : sphere (0 : E) 1 × ℝ, 0 ≤ q.2 →
          vmfLogLikelihood x q.1 q.2 ≤ vmfLogLikelihood x p.1 p.2) ↔
      0 < ‖∑ i, (x i : E)‖ ∧ ‖∑ i, (x i : E)‖ < Fintype.card ι := by
  simpa only [isMaxOn_iff, Set.mem_ofPred_eq] using existsUnique_isMaxOn_vmfLogLikelihood_iff x

end MaximumLikelihoodExistence

section Examples

/-- Sharpness of `0 < d` in `bijOn_vmfMeanResultantLength_Ici` and
`existsUnique_vmfMeanResultantLength_eq_iff`: at `d = 0`, `A_0(κ) > 1` for every `κ > 0`, so
`1 / 2` has no nonnegative preimage. -/
example : ¬ (∃ κ : ℝ, 0 ≤ κ ∧ vmfMeanResultantLength 0 κ = 1 / 2) := by
  rintro ⟨κ, hκ, h⟩
  rcases hκ.eq_or_lt with rfl | hpos
  · norm_num at h
  · rw [vmfMeanResultantLength_zero_left] at h
    have hlt : vmfMeanResultantLength 2 κ < 1 := vmfMeanResultantLength_lt_one two_pos κ
    have hpos2 : 0 < vmfMeanResultantLength 2 κ := vmfMeanResultantLength_pos two_pos hpos
    have hgt : 1 < (vmfMeanResultantLength 2 κ)⁻¹ := (one_lt_inv₀ hpos2).mpr hlt
    linarith

/-- Sharpness of `0 < d` for monotonicity: `A_0` is strictly decreasing on `(0, ∞)`. -/
example : vmfMeanResultantLength 0 2 < vmfMeanResultantLength 0 1 := by
  rw [vmfMeanResultantLength_zero_left, vmfMeanResultantLength_zero_left]
  exact inv_strictAnti₀ (vmfMeanResultantLength_pos two_pos one_pos)
    (strictMonoOn_vmfMeanResultantLength two_pos zero_le_one zero_le_two one_lt_two)

/-- Sharpness of `0 ≤ κ` in `vmfMeanResultantLength_one` and
`vmfMeanResultantLength_eq_zero_iff`: at `d = 1` and `κ = -1`, `A_1(-1) = 0 ≠ tanh (-1)`. -/
example : vmfMeanResultantLength 1 (-1) = 0 ∧ vmfMeanResultantLength 1 (-1) ≠ tanh (-1) := by
  have h0 : vmfMeanResultantLength 1 (-1) = 0 := by
    rw [vmfMeanResultantLength_def, Nat.cast_one, besselI_one_half,
      sqrt_eq_zero_of_nonpos (div_nonpos_of_nonneg_of_nonpos (by norm_num)
        (mul_nonpos_of_nonneg_of_nonpos pi_pos.le (by norm_num))), zero_mul, zero_div]
  refine ⟨h0, ?_⟩
  rw [h0]
  exact (tanh_neg_iff.mpr (by norm_num : (-1 : ℝ) < 0)).ne'

/-- Sharpness of `[Nonempty ι]` in `exists_isMaxOn_vmfLogLikelihood_iff` and
`isMaxOn_vmfLogLikelihood_iff_snd_eq_zero`: on an empty sample in `ℝ`, `(1, 1)` maximizes the
log-likelihood even though `1 ≠ 0` and `¬ (‖∑ i, x i‖ < 0)`. -/
example (x : Fin 0 → sphere (0 : ℝ) 1) :
    IsMaxOn (fun q : sphere (0 : ℝ) 1 × ℝ ↦ vmfLogLikelihood x q.1 q.2) {q | 0 ≤ q.2}
      (⟨1, by simp⟩, 1) ∧ ¬ (‖∑ i, (x i : ℝ)‖ < Fintype.card (Fin 0)) :=
  ⟨isMaxOn_iff.mpr fun _ _ ↦ by simp, by simp⟩

/-- A single observation has `‖S‖ = 1 = n`, so no von Mises–Fisher MLE exists. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (u : sphere (0 : E) 1) :
    ¬ (∃ p : sphere (0 : E) 1 × ℝ, 0 ≤ p.2 ∧
        IsMaxOn (fun q : sphere (0 : E) 1 × ℝ ↦ vmfLogLikelihood (fun _ : Fin 1 ↦ u) q.1 q.2)
          {q | 0 ≤ q.2} p) := by
  rw [exists_isMaxOn_vmfLogLikelihood_iff]
  simp [norm_eq_of_mem_sphere u]

/-- Two antipodal observations have resultant `0`: every `(m, 0)` is a maximizer, so a maximizer
exists (`‖S‖ = 0 < 2`) but is not unique. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (u : sphere (0 : E) 1) :
    (∃ p : sphere (0 : E) 1 × ℝ, 0 ≤ p.2 ∧
        IsMaxOn (fun q : sphere (0 : E) 1 × ℝ ↦ vmfLogLikelihood ![u, -u] q.1 q.2)
          {q | 0 ≤ q.2} p) ∧
      ¬ (∃! p : sphere (0 : E) 1 × ℝ, 0 ≤ p.2 ∧
        IsMaxOn (fun q : sphere (0 : E) 1 × ℝ ↦ vmfLogLikelihood ![u, -u] q.1 q.2)
          {q | 0 ≤ q.2} p) := by
  rw [exists_isMaxOn_vmfLogLikelihood_iff, existsUnique_isMaxOn_vmfLogLikelihood_iff]
  have hS : (∑ i : Fin 2, (![u, -u] i : E)) = 0 := by simp [Fin.sum_univ_two]
  simp [hS]

/-- Two orthogonal unit vectors have resultant norm `√2 ∈ (0, 2)`, so a unique von Mises–Fisher
MLE exists. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {u v : sphere (0 : E) 1} (huv : ⟪(u : E), (v : E)⟫ = 0) :
    ∃! p : sphere (0 : E) 1 × ℝ, 0 ≤ p.2 ∧
      IsMaxOn (fun q : sphere (0 : E) 1 × ℝ ↦ vmfLogLikelihood ![u, v] q.1 q.2)
        {q | 0 ≤ q.2} p := by
  rw [existsUnique_isMaxOn_vmfLogLikelihood_iff]
  have hsum : ∑ i : Fin 2, (![u, v] i : E) = (u : E) + (v : E) := by simp [Fin.sum_univ_two]
  have hsq : ‖(u : E) + (v : E)‖ ^ 2 = 2 := by
    rw [norm_add_sq_real, norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere v, huv]
    norm_num
  rw [hsum, Fintype.card_fin]
  norm_num only
  refine ⟨?_, ?_⟩
  · by_contra hle
    have h0 : ‖(u : E) + (v : E)‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    rw [h0] at hsq
    norm_num at hsq
  · nlinarith [norm_nonneg ((u : E) + (v : E))]

/-- In dimension one (`E = ℝ`), the sample `![1, 1, -1]` has resultant `1` (`0 < 1 < 3`), and its
unique feasible MLE is `(1, log 2 / 2)`; moreover `(-1, -(log 2 / 2))` also attains the same
maximum over `{q | 0 ≤ q.2}`, showing sharpness of `0 ≤ p.2` in
`isMaxOn_vmfLogLikelihood_iff` and
`isMaxOn_vmfLogLikelihood_iff_eq_vmfMeanResultantLengthInv`. -/
example :
    let e : sphere (0 : ℝ) 1 := ⟨1, by simp⟩
    let x : Fin 3 → sphere (0 : ℝ) 1 := ![e, e, -e]
    IsMaxOn (fun q : sphere (0 : ℝ) 1 × ℝ ↦ vmfLogLikelihood x q.1 q.2) {q | 0 ≤ q.2}
        (e, log 2 / 2) ∧
      IsMaxOn (fun q : sphere (0 : ℝ) 1 × ℝ ↦ vmfLogLikelihood x q.1 q.2) {q | 0 ≤ q.2}
        (-e, -(log 2 / 2)) := by
  intro e x
  have hS : ∑ i : Fin 3, (x i : ℝ) = 1 := by simp [x, e, Fin.sum_univ_three]
  have hSpos : 0 < ‖∑ i : Fin 3, (x i : ℝ)‖ := by rw [hS]; norm_num
  have hSn : ‖∑ i : Fin 3, (x i : ℝ)‖ < Fintype.card (Fin 3) := by rw [hS]; norm_num
  have hκ : 0 ≤ log 2 / 2 := div_nonneg (log_nonneg one_le_two) zero_le_two
  have hmax : IsMaxOn (fun q : sphere (0 : ℝ) 1 × ℝ ↦ vmfLogLikelihood x q.1 q.2)
      {q | 0 ≤ q.2} (e, log 2 / 2) := by
    refine (isMaxOn_vmfLogLikelihood_iff_eq_vmfMeanResultantLengthInv x hSpos hSn
      (e, log 2 / 2) hκ).mpr ⟨by simp [hS, e], ?_⟩
    rw [Module.finrank_self, hS, norm_one, Fintype.card_fin, Nat.cast_ofNat,
      vmfMeanResultantLengthInv_one (by norm_num),
      artanh_eq_half_log (by constructor <;> norm_num)]
    norm_num [one_div_mul_eq_div]
  exact ⟨hmax, (isMaxOn_vmfLogLikelihood_neg_neg_iff x (e, log 2 / 2)).mpr hmax⟩

end Examples

end TauCeti.Probability
