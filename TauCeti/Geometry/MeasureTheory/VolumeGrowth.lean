/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.ApproximateTangentSpace
public import TauCeti.Geometry.MeasureTheory.Density
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Densities at infinity and Euclidean volume growth

Let `μ` be a measure on a pseudometric space `X`, read in dimension `k`. Its **upper density at
infinity** about `x₀ ∈ X` is

`Θ^{*k}(μ, ∞) = lim sup_{R → ∞} μ (B_R(x₀)) / (ω_k Rᵏ) ∈ [0, ∞]`

(`MeasureTheory.Measure.upperDensityAtTop`), and its **density at infinity** `Θ^k(μ, ∞)` is the
limit of these density ratios, when it exists (`MeasureTheory.Measure.HasDensityAtTop`). Both are
the large-radius counterparts of the upper density and the density at a point. The measure `μ` has
**Euclidean volume growth** in dimension `k` when `Θ^{*k}(μ, ∞) < ∞`
(`MeasureTheory.Measure.HasEuclideanVolumeGrowth`): the masses of balls of large radius `R` grow
at most like `Rᵏ`. A `k`-dimensional subspace has it, with density `1` at infinity about every
point, while for instance a helicoid in `ℝ³` does not have it in dimension `2`. It is the growth
condition under which the blow-downs `R⁻¹ (V - x₀)` of a varifold have bounded masses on bounded
sets as `R → ∞`, so that tangent cones at infinity can be extracted.

## Main results

* `MeasureTheory.Measure.upperDensityAtTop_eq_upperDensityAtTop` and
  `MeasureTheory.Measure.hasDensityAtTop_iff_hasDensityAtTop`: the upper density at infinity, and
  the existence and value of the density at infinity, do not depend on the centre, since
  `B_R(y) ⊆ B_{R + d(x, y)}(x)` and `(R + d(x, y))ᵏ / Rᵏ → 1`.
* `MeasureTheory.Measure.HasEuclideanVolumeGrowth.measure_lt_top_of_isBounded`: a measure with
  Euclidean volume growth is finite on bounded sets, in particular on compact sets
  (`MeasureTheory.Measure.HasEuclideanVolumeGrowth.isFiniteMeasureOnCompacts`).
* `MeasureTheory.Measure.exists_forall_measure_ball_le_iff`: there is `Λ < ∞` with
  `μ (B_R(x₀)) ≤ Λ Rᵏ` for every radius `R` exactly when `μ` has Euclidean volume growth and finite
  upper density `Θ^{*k}(μ, x₀)` at `x₀`; and every such `Λ` is at least
  `ω_k max (Θ^{*k}(μ, x₀), Θ^{*k}(μ, ∞))`
  (`MeasureTheory.Measure.unitBallVolume_mul_max_upperDensity_upperDensityAtTop_le`).
* `TauCeti.HasBoundedAreaRatios`: a family of measures has bounded area ratios when
  one `Λ < ∞` satisfies `μ_i (B_R(y)) ≤ Λ Rᵏ` for all members, centres and radii; equivalently the
  supremum of the area ratios is finite
  (`TauCeti.hasBoundedAreaRatios_iff_iSup_lt_top`). Every member then has Euclidean
  volume growth (`TauCeti.HasBoundedAreaRatios.hasEuclideanVolumeGrowth`).
* `TauCeti.hasBoundedAreaRatios_euclideanHausdorffMeasure_restrict_affineSubspace` and
  `TauCeti.hasBoundedAreaRatios_volume`: the affine subspaces of dimension `k` have
  uniformly bounded area ratios in dimension `k`, and Lebesgue measure on a Euclidean space has
  bounded area ratios in the dimension of the space.
* `MeasureTheory.Measure.upperDensityAtTop_blowUp`,
  `MeasureTheory.Measure.hasDensityAtTop_blowUp_iff`,
  `MeasureTheory.Measure.hasEuclideanVolumeGrowth_blowUp_iff`,
  `MeasureTheory.Measure.forall_blowUp_ball_le_iff` and
  `TauCeti.hasBoundedAreaRatios_blowUp_iff`: on a real normed space, the dilations
  `μ_{x,r}(A) = r⁻ᵏ μ (x + r A)` (`MeasureTheory.Measure.blowUp`) have the same upper density and
  density at infinity as `μ`, and a bound `Λ Rᵏ` on all balls about `0` exactly when `μ` has one
  on all balls about `x`; dilating the members of a family, each about its own centre and at its
  own scale, does not affect whether the area ratios are bounded.
* `AffineSubspace.hasDensityAtTop_euclideanHausdorffMeasure_restrict`: for a nonempty
  `k`-dimensional affine subspace `s`, the measure `μHE[k]⌞s` has density `1` at infinity about
  every point of the space.

## Implementation notes

The density ratio is `MeasureTheory.Measure.densityRatio`, which vanishes at nonpositive radii,
and the limits are taken along `Filter.atTop` on the radius. The bound `μ (B_R(x₀)) ≤ Λ Rᵏ` is
stated for every real `R`: at `R ≤ 0` the ball is empty, so this is the same as asking it for
every `R > 0`.

## References

* L. Simon, *A Liouville-type theorem for stable minimal hypersurfaces*, Ars Inveniendi Analytica
  (2021), Paper No. 5, 1.9 (finite density at infinity).
-/

public section

noncomputable section

open Filter Metric MeasureTheory Set Topology Bornology
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

open TauCeti

section PseudoEMetricSpace

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]

/-- The `k`-dimensional **upper density at infinity** `Θ^{*k}(μ, ∞)` of `μ` about `x`: the upper
limit of the density ratio `μ (B_R(x)) / (ω_k R ^ k)` as `R → ∞`. In a pseudometric space it does
not depend on `x` (`MeasureTheory.Measure.upperDensityAtTop_eq_upperDensityAtTop`). -/
def upperDensityAtTop (μ : Measure X) (k : ℕ) (x : X) : ℝ≥0∞ :=
  limsup (μ.densityRatio k x) atTop

/-- The `k`-dimensional **density at infinity** `Θ^k(μ, ∞)` of `μ` about `x` exists and equals
`θ ∈ [0, ∞]`: the density ratio `μ (B_R(x)) / (ω_k R ^ k)` tends to `θ` as `R → ∞`. In a
pseudometric space this does not depend on `x`
(`MeasureTheory.Measure.hasDensityAtTop_iff_hasDensityAtTop`). -/
def HasDensityAtTop (μ : Measure X) (k : ℕ) (x : X) (θ : ℝ≥0∞) : Prop :=
  Tendsto (μ.densityRatio k x) atTop (𝓝 θ)

variable {μ ν : Measure X} {k : ℕ} {x : X} {θ θ' : ℝ≥0∞}

theorem upperDensityAtTop_def (μ : Measure X) (k : ℕ) (x : X) :
    μ.upperDensityAtTop k x = limsup (μ.densityRatio k x) atTop :=
  (rfl)

theorem hasDensityAtTop_iff :
    μ.HasDensityAtTop k x θ ↔ Tendsto (μ.densityRatio k x) atTop (𝓝 θ) :=
  Iff.rfl

/-- The density at infinity is unique when it exists. -/
theorem HasDensityAtTop.unique (h : μ.HasDensityAtTop k x θ) (h' : μ.HasDensityAtTop k x θ') :
    θ = θ' :=
  tendsto_nhds_unique h h'

/-- Where the density at infinity exists, it is the upper density at infinity. -/
theorem HasDensityAtTop.upperDensityAtTop_eq (h : μ.HasDensityAtTop k x θ) :
    μ.upperDensityAtTop k x = θ :=
  h.limsup_eq

/-- Densities at infinity add. -/
theorem HasDensityAtTop.add_measure (hμ : μ.HasDensityAtTop k x θ)
    (hν : ν.HasDensityAtTop k x θ') : (μ + ν).HasDensityAtTop k x (θ + θ') := by
  rw [hasDensityAtTop_iff, funext (densityRatio_add_measure μ ν k x)]
  exact Tendsto.add hμ hν

/-- Densities at infinity scale with the measure. The case `c = ∞`, `θ = 0` is excluded: `∞` times
a positive density ratio is `∞`. -/
theorem HasDensityAtTop.smul_measure (h : μ.HasDensityAtTop k x θ) {c : ℝ≥0∞}
    (hc : θ ≠ 0 ∨ c ≠ ∞) : (c • μ).HasDensityAtTop k x (c * θ) := by
  rw [hasDensityAtTop_iff, funext (densityRatio_smul_measure c μ k x)]
  exact ENNReal.Tendsto.const_mul h hc

theorem hasDensityAtTop_zero (k : ℕ) (x : X) : (0 : Measure X).HasDensityAtTop k x 0 := by
  rw [hasDensityAtTop_iff, funext (densityRatio_zero k x)]
  exact tendsto_const_nhds

@[gcongr]
theorem upperDensityAtTop_mono (h : μ ≤ ν) (k : ℕ) (x : X) :
    μ.upperDensityAtTop k x ≤ ν.upperDensityAtTop k x :=
  limsup_le_limsup (Eventually.of_forall (densityRatio_mono h k x))

@[simp]
theorem upperDensityAtTop_zero (k : ℕ) (x : X) : (0 : Measure X).upperDensityAtTop k x = 0 := by
  simp [upperDensityAtTop_def, funext (densityRatio_zero (X := X) k x)]

theorem upperDensityAtTop_smul_measure {c : ℝ≥0∞} (hc : c ≠ ∞) (μ : Measure X) (k : ℕ) (x : X) :
    (c • μ).upperDensityAtTop k x = c * μ.upperDensityAtTop k x := by
  rw [upperDensityAtTop_def, funext (densityRatio_smul_measure c μ k x)]
  exact ENNReal.limsup_const_mul_of_ne_top hc

theorem upperDensityAtTop_add_measure_le (μ ν : Measure X) (k : ℕ) (x : X) :
    (μ + ν).upperDensityAtTop k x ≤ μ.upperDensityAtTop k x + ν.upperDensityAtTop k x := by
  rw [upperDensityAtTop_def, funext (densityRatio_add_measure μ ν k x)]
  exact ENNReal.limsup_add_le _ _

/-- If every density ratio about `x` is at most `c`, so is the upper density at infinity about
`x`. -/
theorem upperDensityAtTop_le_of_forall_densityRatio_le {c : ℝ≥0∞}
    (h : ∀ ρ, μ.densityRatio k x ρ ≤ c) : μ.upperDensityAtTop k x ≤ c :=
  limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall h)

end PseudoEMetricSpace

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ ν : Measure X} {k : ℕ}
  {x y : X} {θ : ℝ≥0∞}

/-! ### Independence of the centre -/

/-- The factor `(1 + d / R) ^ k = ((R + d) / R) ^ k` by which a ball of radius `R` about one point
is enlarged to a ball about another point at distance `d`; it tends to `1` as `R → ∞`. -/
private lemma tendsto_ofReal_one_add_div_pow (d : ℝ) (k : ℕ) :
    Tendsto (fun R : ℝ ↦ ENNReal.ofReal ((1 + d / R) ^ k)) atTop (𝓝 1) := by
  have h : Tendsto (fun R : ℝ ↦ (1 + d / R) ^ k) atTop (𝓝 ((1 + 0) ^ k)) :=
    ((tendsto_const_nhds.div_atTop tendsto_id).const_add 1).pow k
  simpa using (ENNReal.tendsto_ofReal h)

/-- The density ratio about `y` at radius `R > 0` is at most `(1 + d(x, y) / R) ^ k` times the
density ratio about `x` at radius `R + d(x, y)`, since `B_R(y) ⊆ B_{R + d(x, y)}(x)`. -/
private lemma densityRatio_le_ofReal_one_add_div_pow_mul (μ : Measure X) (k : ℕ) (x y : X)
    {R : ℝ} (hR : 0 < R) :
    μ.densityRatio k y R ≤
      ENNReal.ofReal ((1 + dist x y / R) ^ k) * μ.densityRatio k x (R + dist x y) := by
  have hA : eball y (ENNReal.ofReal R) ⊆ eball x (ENNReal.ofReal (R + dist x y)) := by
    rw [eball_ofReal, eball_ofReal]
    exact ball_subset_ball' (by rw [dist_comm])
  have h := measure_div_le_ofReal_div_pow_mul_densityRatio μ k hA hR
  rw [add_div, div_self hR.ne'] at h
  rw [densityRatio_def]
  exact h

/-- The density ratios about `y` are eventually bounded by those about `x` at a shifted radius, up
to a factor tending to `1`. -/
private lemma densityRatio_eventually_le (μ : Measure X) (k : ℕ) (x y : X) :
    ∀ᶠ R in atTop, μ.densityRatio k y R ≤
      ENNReal.ofReal ((1 + dist x y / R) ^ k) * (μ.densityRatio k x ∘ (· + dist x y)) R :=
  (eventually_gt_atTop 0).mono fun _ hR ↦ densityRatio_le_ofReal_one_add_div_pow_mul μ k x y hR

private lemma limsup_densityRatio_le (μ : Measure X) (k : ℕ) (x y : X) :
    limsup (μ.densityRatio k y) atTop ≤ limsup (μ.densityRatio k x) atTop := by
  have h1 := (tendsto_ofReal_one_add_div_pow (dist x y) k).limsup_eq
  calc limsup (μ.densityRatio k y) atTop
      ≤ limsup ((fun R ↦ ENNReal.ofReal ((1 + dist x y / R) ^ k)) *
          (μ.densityRatio k x ∘ (· + dist x y))) atTop :=
        limsup_le_limsup (densityRatio_eventually_le μ k x y)
    _ ≤ _ := ENNReal.limsup_mul_le' (by simp [h1]) (by simp [h1])
    _ = _ := by rw [h1, one_mul, limsup_comp, map_add_atTop_eq]

private lemma liminf_densityRatio_le (μ : Measure X) (k : ℕ) (x y : X) :
    liminf (μ.densityRatio k y) atTop ≤ liminf (μ.densityRatio k x) atTop := by
  have h1 := (tendsto_ofReal_one_add_div_pow (dist x y) k).limsup_eq
  calc liminf (μ.densityRatio k y) atTop
      ≤ liminf ((fun R ↦ ENNReal.ofReal ((1 + dist x y / R) ^ k)) *
          (μ.densityRatio k x ∘ (· + dist x y))) atTop :=
        liminf_le_liminf (densityRatio_eventually_le μ k x y)
    _ ≤ _ := ENNReal.liminf_mul_le (by simp [h1]) (by simp [h1])
    _ = _ := by rw [h1, one_mul, liminf_comp, map_add_atTop_eq]

/-- **The upper density at infinity does not depend on the centre.** -/
theorem upperDensityAtTop_eq_upperDensityAtTop (μ : Measure X) (k : ℕ) (x y : X) :
    μ.upperDensityAtTop k x = μ.upperDensityAtTop k y :=
  (limsup_densityRatio_le μ k y x).antisymm (limsup_densityRatio_le μ k x y)

/-- **The existence and the value of the density at infinity do not depend on the centre.** -/
theorem hasDensityAtTop_iff_hasDensityAtTop :
    μ.HasDensityAtTop k x θ ↔ μ.HasDensityAtTop k y θ := by
  suffices ∀ x y, μ.HasDensityAtTop k x θ → μ.HasDensityAtTop k y θ from ⟨this x y, this y x⟩
  intro x y h
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · rw [← h.liminf_eq]
    exact liminf_densityRatio_le μ k y x
  · rw [← h.limsup_eq]
    exact limsup_densityRatio_le μ k x y

/-! ### Euclidean volume growth -/

/-- A measure `μ` has **Euclidean volume growth** in dimension `k` when its upper density at
infinity `Θ^{*k}(μ, ∞)` is finite: the masses `μ (B_R(x))` grow at most like `Rᵏ` as `R → ∞`. The
condition does not depend on the centre `x`
(`MeasureTheory.Measure.hasEuclideanVolumeGrowth_iff`). -/
def HasEuclideanVolumeGrowth (μ : Measure X) (k : ℕ) : Prop :=
  ∀ x, μ.upperDensityAtTop k x < ∞

/-- Euclidean volume growth may be tested about any single point. -/
theorem hasEuclideanVolumeGrowth_iff (x : X) :
    μ.HasEuclideanVolumeGrowth k ↔ μ.upperDensityAtTop k x < ∞ :=
  ⟨fun h ↦ h x, fun h y ↦ upperDensityAtTop_eq_upperDensityAtTop μ k x y ▸ h⟩

theorem HasEuclideanVolumeGrowth.upperDensityAtTop_lt_top (h : μ.HasEuclideanVolumeGrowth k)
    (x : X) : μ.upperDensityAtTop k x < ∞ :=
  h x

/-- A measure whose density at infinity exists and is finite has Euclidean volume growth. -/
theorem HasDensityAtTop.hasEuclideanVolumeGrowth (h : μ.HasDensityAtTop k x θ) (hθ : θ ≠ ∞) :
    μ.HasEuclideanVolumeGrowth k :=
  (hasEuclideanVolumeGrowth_iff x).2 (h.upperDensityAtTop_eq ▸ hθ.lt_top)

theorem HasEuclideanVolumeGrowth.mono (h : ν.HasEuclideanVolumeGrowth k) (hμν : μ ≤ ν) :
    μ.HasEuclideanVolumeGrowth k := fun x ↦
  (upperDensityAtTop_mono hμν k x).trans_lt (h x)

theorem HasEuclideanVolumeGrowth.add (hμ : μ.HasEuclideanVolumeGrowth k)
    (hν : ν.HasEuclideanVolumeGrowth k) : (μ + ν).HasEuclideanVolumeGrowth k := fun x ↦
  (upperDensityAtTop_add_measure_le μ ν k x).trans_lt (ENNReal.add_lt_top.2 ⟨hμ x, hν x⟩)

theorem HasEuclideanVolumeGrowth.smul (h : μ.HasEuclideanVolumeGrowth k) {c : ℝ≥0∞}
    (hc : c ≠ ∞) : (c • μ).HasEuclideanVolumeGrowth k := fun x ↦ by
  rw [upperDensityAtTop_smul_measure hc]
  exact ENNReal.mul_lt_top hc.lt_top (h x)

/-- **A measure with Euclidean volume growth is finite on bounded sets.** -/
theorem HasEuclideanVolumeGrowth.measure_lt_top_of_isBounded (h : μ.HasEuclideanVolumeGrowth k)
    {s : Set X} (hs : IsBounded s) : μ s < ∞ := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, -⟩
  · simp
  obtain ⟨c, hc, hc'⟩ := exists_between (h x)
  obtain ⟨R₀, hR₀⟩ := hs.subset_ball x
  obtain ⟨R, hRc, hR⟩ := ((eventually_lt_of_limsup_lt hc).and (eventually_ge_atTop R₀)).exists
  calc μ s ≤ μ (ball x R) := measure_mono (hR₀.trans (ball_subset_ball hR))
    _ = μ.densityRatio k x R * (unitBallVolume k * ENNReal.ofReal R ^ k) :=
        (densityRatio_mul_unitBallVolume_mul_pow μ k x R).symm
    _ < ∞ := ENNReal.mul_lt_top (hRc.trans hc') (unitBallVolume_mul_ofReal_pow_ne_top k R).lt_top

/-- A measure with Euclidean volume growth is finite on compact sets. -/
theorem HasEuclideanVolumeGrowth.isFiniteMeasureOnCompacts (h : μ.HasEuclideanVolumeGrowth k) :
    IsFiniteMeasureOnCompacts μ :=
  ⟨fun _ hK ↦ h.measure_lt_top_of_isBounded hK.isBounded⟩

/-! ### Bounds on the masses of all balls about a point -/

/-- The masses of the balls about `x` are bounded by `Λ Rᵏ` exactly when the density ratios about
`x` are bounded by `Λ / ω_k`. -/
theorem forall_measure_ball_le_iff_forall_densityRatio_le {Λ : ℝ≥0∞} :
    (∀ R, μ (ball x R) ≤ Λ * ENNReal.ofReal R ^ k) ↔
      ∀ R, μ.densityRatio k x R ≤ Λ / unitBallVolume k := by
  refine forall_congr' fun R ↦ ?_
  rcases le_or_gt R 0 with hR | hR
  · simp [densityRatio_of_nonpos μ k x hR, ball_eq_empty.2 hR]
  rw [densityRatio_eq_measure_ball_div, ENNReal.div_le_iff
    (unitBallVolume_mul_ofReal_pow_ne_zero k hR) (unitBallVolume_mul_ofReal_pow_ne_top k R),
    ← mul_assoc, ENNReal.div_mul_cancel (unitBallVolume_ne_zero k) (unitBallVolume_ne_top k)]

/-- **Lower bound for a bound on all balls.** If `μ (B_R(x)) ≤ Λ Rᵏ` for every radius `R`, then
`Λ ≥ ω_k max (Θ^{*k}(μ, x), Θ^{*k}(μ, ∞))`. -/
theorem unitBallVolume_mul_max_upperDensity_upperDensityAtTop_le {Λ : ℝ≥0∞}
    (h : ∀ R, μ (ball x R) ≤ Λ * ENNReal.ofReal R ^ k) :
    unitBallVolume k * max (μ.upperDensity k x) (μ.upperDensityAtTop k x) ≤ Λ := by
  rw [forall_measure_ball_le_iff_forall_densityRatio_le] at h
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (.inl (unitBallVolume_ne_zero k))
    (.inl (unitBallVolume_ne_top k))]
  exact max_le (upperDensity_le_of_forall_densityRatio_le h)
    (upperDensityAtTop_le_of_forall_densityRatio_le h)

/-- If the upper density at `x` and the upper density at infinity about `x` are finite, the density
ratios about `x` are bounded, for all radii at once: by the bound near `0` on small radii, by the
bound near `∞` on large radii, and in between by comparison with one large ball. -/
private lemma exists_forall_densityRatio_le (h₀ : μ.upperDensity k x < ∞)
    (h₁ : μ.upperDensityAtTop k x < ∞) : ∃ c < ∞, ∀ R, μ.densityRatio k x R ≤ c := by
  obtain ⟨c₀, hc₀, hc₀'⟩ := exists_between h₀
  rw [upperDensity_def] at hc₀
  obtain ⟨ε, hε, hεc⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_lt_of_limsup_lt hc₀)
  obtain ⟨c₁, hc₁, hc₁'⟩ := exists_between h₁
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hc₁)
  set S := max R₁ ε
  have hS : 0 < S := hε.trans_le (le_max_right _ _)
  have hD : 1 ≤ ENNReal.ofReal ((S / ε) ^ k) :=
    ENNReal.one_le_ofReal.2 (one_le_pow₀ ((one_le_div hε).2 (le_max_right _ _)))
  refine ⟨c₀ + ENNReal.ofReal ((S / ε) ^ k) * c₁,
    ENNReal.add_lt_top.2 ⟨hc₀', ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc₁'⟩, fun R ↦ ?_⟩
  rcases le_or_gt R 0 with hR | hR
  · simp [densityRatio_of_nonpos μ k x hR]
  rcases lt_or_ge R ε with hRε | hRε
  · exact (hεc ⟨hR, hRε⟩).le.trans le_self_add
  refine le_trans ?_ le_add_self
  rcases le_total S R with hSR | hRS
  · exact (hR₁ R ((le_max_left _ _).trans hSR)).le.trans (le_mul_of_one_le_left' hD)
  -- In between, compare with the ball of radius `S`.
  have hA : eball x (ENNReal.ofReal R) ⊆ eball x (ENNReal.ofReal S) :=
    eball_subset_eball (ENNReal.ofReal_le_ofReal hRS)
  calc μ.densityRatio k x R
      ≤ ENNReal.ofReal ((S / R) ^ k) * μ.densityRatio k x S :=
        (densityRatio_def μ k x R).trans_le
          (measure_div_le_ofReal_div_pow_mul_densityRatio μ k hA hR)
    _ ≤ ENNReal.ofReal ((S / ε) ^ k) * c₁ := by
        gcongr
        exact (hR₁ S (le_max_left _ _)).le

/-- **Bounds on all balls about a point.** There is `Λ < ∞` with `μ (B_R(x)) ≤ Λ Rᵏ` for every
radius `R` exactly when `μ` has Euclidean volume growth and its upper density `Θ^{*k}(μ, x)` at `x`
is finite. -/
theorem exists_forall_measure_ball_le_iff (x : X) :
    (∃ Λ : ℝ≥0, ∀ R, μ (ball x R) ≤ Λ * ENNReal.ofReal R ^ k) ↔
      μ.HasEuclideanVolumeGrowth k ∧ μ.upperDensity k x < ∞ := by
  simp_rw [forall_measure_ball_le_iff_forall_densityRatio_le]
  constructor
  · rintro ⟨Λ, hΛ⟩
    have hc : (Λ : ℝ≥0∞) / unitBallVolume k < ∞ :=
      ENNReal.div_lt_top ENNReal.coe_ne_top (unitBallVolume_ne_zero k)
    exact ⟨(hasEuclideanVolumeGrowth_iff x).2
      ((upperDensityAtTop_le_of_forall_densityRatio_le hΛ).trans_lt hc),
      (upperDensity_le_of_forall_densityRatio_le hΛ).trans_lt hc⟩
  · rintro ⟨h₁, h₀⟩
    obtain ⟨c, hc, hcR⟩ := exists_forall_densityRatio_le h₀ (h₁ x)
    have hcω : c * unitBallVolume k ≠ ∞ := ENNReal.mul_ne_top hc.ne (unitBallVolume_ne_top k)
    refine ⟨(c * unitBallVolume k).toNNReal, fun R ↦ ?_⟩
    rw [ENNReal.coe_toNNReal hcω,
      ENNReal.mul_div_cancel_right (unitBallVolume_ne_zero k) (unitBallVolume_ne_top k)]
    exact hcR R

end PseudoMetricSpace

/-! ### Dilations -/

section BlowUp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {k : ℕ} {x : E} {r : ℝ} {θ : ℝ≥0∞}

/-- The density ratios of a dilation about `0` are those of `μ` about `x`, with the radius
multiplied by `r`. -/
private lemma densityRatio_blowUp_eq_comp (hr : 0 < r) :
    (μ.blowUp k x r).densityRatio k 0 = μ.densityRatio k x ∘ OrderIso.mulLeft₀ r hr :=
  funext fun ρ ↦ densityRatio_blowUp hr ρ

/-- A dilation `μ_{x,r}` has, about `0`, the upper density at infinity of `μ` about `x`. -/
theorem upperDensityAtTop_blowUp (hr : 0 < r) :
    (μ.blowUp k x r).upperDensityAtTop k 0 = μ.upperDensityAtTop k x := by
  rw [upperDensityAtTop_def, densityRatio_blowUp_eq_comp hr, limsup_comp, OrderIso.map_atTop,
    upperDensityAtTop_def]

/-- A dilation `μ_{x,r}` has a density at infinity about `0` exactly when `μ` has one about `x`,
and then the two agree. -/
theorem hasDensityAtTop_blowUp_iff (hr : 0 < r) :
    (μ.blowUp k x r).HasDensityAtTop k 0 θ ↔ μ.HasDensityAtTop k x θ := by
  rw [hasDensityAtTop_iff, densityRatio_blowUp_eq_comp hr, ← tendsto_map'_iff,
    OrderIso.map_atTop, hasDensityAtTop_iff]

/-- A dilation `μ_{x,r}` has Euclidean volume growth exactly when `μ` has. -/
theorem hasEuclideanVolumeGrowth_blowUp_iff (hr : 0 < r) :
    (μ.blowUp k x r).HasEuclideanVolumeGrowth k ↔ μ.HasEuclideanVolumeGrowth k := by
  rw [hasEuclideanVolumeGrowth_iff 0, hasEuclideanVolumeGrowth_iff x, upperDensityAtTop_blowUp hr]

/-- A dilation `μ_{x,r}` satisfies `μ_{x,r}(B_R(0)) ≤ Λ Rᵏ` for every radius exactly when
`μ (B_R(x)) ≤ Λ Rᵏ` for every radius. -/
theorem forall_blowUp_ball_le_iff (hr : 0 < r) {Λ : ℝ≥0∞} :
    (∀ R, μ.blowUp k x r (ball 0 R) ≤ Λ * ENNReal.ofReal R ^ k) ↔
      ∀ R, μ (ball x R) ≤ Λ * ENNReal.ofReal R ^ k := by
  simp_rw [forall_measure_ball_le_iff_forall_densityRatio_le, densityRatio_blowUp_eq_comp hr]
  exact (OrderIso.mulLeft₀ r hr).surjective.forall (p := fun R ↦ _ ≤ _) |>.symm

end BlowUp

end MeasureTheory.Measure

/-! ### Families with bounded area ratios -/

namespace TauCeti

open MeasureTheory.Measure Module

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {k : ℕ} {ι κ : Sort*}
  {μ ν : ι → Measure X}

/-- A family `(μ_i)` of measures has **bounded area ratios** in dimension `k` when one finite
constant `Λ` satisfies `μ_i (B_R(y)) ≤ Λ Rᵏ` for every index `i`, every centre `y` and every radius
`R`; for `R ≤ 0` the ball is empty. A single measure is a constant family. -/
def HasBoundedAreaRatios (μ : ι → Measure X) (k : ℕ) : Prop :=
  ∃ Λ : ℝ≥0, ∀ i y R, μ i (ball y R) ≤ Λ * ENNReal.ofReal R ^ k

/-- The defining bound: one finite constant for all members, centres and radii. -/
theorem hasBoundedAreaRatios_iff :
    HasBoundedAreaRatios μ k ↔ ∃ Λ : ℝ≥0, ∀ i y R, μ i (ball y R) ≤ Λ * ENNReal.ofReal R ^ k :=
  Iff.rfl

/-- A finite bound `Λ ∈ [0, ∞]` on the area ratios at the radii `R > 0` suffices for bounded area
ratios. -/
theorem HasBoundedAreaRatios.of_measure_ball_le {Λ : ℝ≥0∞} (hΛ : Λ ≠ ∞)
    (h : ∀ i y R, 0 < R → μ i (ball y R) ≤ Λ * ENNReal.ofReal R ^ k) :
    HasBoundedAreaRatios μ k := by
  lift Λ to ℝ≥0 using hΛ
  refine ⟨Λ, fun i y R ↦ ?_⟩
  rcases le_or_gt R 0 with hR | hR
  · simp [ball_eq_empty.2 hR]
  · exact h i y R hR

/-- A single measure, as a constant family, has bounded area ratios when one finite constant bounds
the area ratios at all centres and radii. -/
theorem hasBoundedAreaRatios_const_iff [Nonempty ι] {μ : Measure X} :
    HasBoundedAreaRatios (fun _ : ι ↦ μ) k ↔
      ∃ Λ : ℝ≥0, ∀ y R, μ (ball y R) ≤ Λ * ENNReal.ofReal R ^ k := by
  simp only [hasBoundedAreaRatios_iff, forall_const]

/-- A family has bounded area ratios exactly when the supremum of the area ratios
`R⁻ᵏ μ_i (B_R(y))` over all indices, centres and radii `R > 0` is finite. -/
theorem hasBoundedAreaRatios_iff_iSup_lt_top :
    HasBoundedAreaRatios μ k ↔
      ⨆ (i) (y) (R : ℝ) (_ : 0 < R), μ i (ball y R) / ENNReal.ofReal R ^ k < ∞ := by
  have hdiv {i y} {R : ℝ} (hR : 0 < R) {Λ : ℝ≥0∞} :
      μ i (ball y R) / ENNReal.ofReal R ^ k ≤ Λ ↔ μ i (ball y R) ≤ Λ * ENNReal.ofReal R ^ k :=
    ENNReal.div_le_iff (pow_ne_zero _ (ENNReal.ofReal_pos.2 hR).ne')
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  constructor
  · rintro ⟨Λ, hΛ⟩
    exact (iSup_le fun i ↦ iSup_le fun y ↦ iSup_le fun R ↦ iSup_le fun hR ↦
      (hdiv hR).2 (hΛ i y R)).trans_lt ENNReal.coe_lt_top
  · exact fun h ↦ .of_measure_ball_le h.ne fun i y R hR ↦ (hdiv hR).1 <|
      le_iSup_of_le i <| le_iSup_of_le y <| le_iSup_of_le R <| le_iSup_of_le hR le_rfl

/-- Bounded area ratios pass to a family of smaller measures. -/
theorem HasBoundedAreaRatios.mono (h : HasBoundedAreaRatios ν k) (hμν : ∀ i, μ i ≤ ν i) :
    HasBoundedAreaRatios μ k :=
  h.imp fun _ hΛ i y R ↦ (hμν i _).trans (hΛ i y R)

/-- Bounded area ratios pass to subfamilies, for instance to the restriction of a flow to a smaller
time interval. -/
theorem HasBoundedAreaRatios.comp (h : HasBoundedAreaRatios μ k) (f : κ → ι) :
    HasBoundedAreaRatios (fun j ↦ μ (f j)) k :=
  h.imp fun _ hΛ j ↦ hΛ (f j)

/-- The memberwise sum of two families with bounded area ratios has bounded area ratios. -/
theorem HasBoundedAreaRatios.add (hμ : HasBoundedAreaRatios μ k) (hν : HasBoundedAreaRatios ν k) :
    HasBoundedAreaRatios (fun i ↦ μ i + ν i) k := by
  obtain ⟨Λ, hΛ⟩ := hμ
  obtain ⟨Λ', hΛ'⟩ := hν
  refine ⟨Λ + Λ', fun i y R ↦ ?_⟩
  rw [add_apply, ENNReal.coe_add, add_mul]
  exact add_le_add (hΛ i y R) (hΛ' i y R)

/-- Bounded area ratios are preserved by a finite multiplicity. -/
theorem HasBoundedAreaRatios.smul (h : HasBoundedAreaRatios μ k) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    HasBoundedAreaRatios (fun i ↦ c • μ i) k := by
  obtain ⟨Λ, hΛ⟩ := h
  refine .of_measure_ball_le (ENNReal.mul_ne_top hc (ENNReal.coe_ne_top (r := Λ))) fun i y R _ ↦ ?_
  rw [smul_apply, smul_eq_mul, mul_assoc]
  gcongr
  exact hΛ i y R

/-- Every member of a family with bounded area ratios has Euclidean volume growth. -/
theorem HasBoundedAreaRatios.hasEuclideanVolumeGrowth (h : HasBoundedAreaRatios μ k) (i : ι) :
    (μ i).HasEuclideanVolumeGrowth k := by
  obtain ⟨Λ, hΛ⟩ := h
  exact fun y ↦ ((exists_forall_measure_ball_le_iff y).1 ⟨Λ, hΛ i y⟩).1 y

end PseudoMetricSpace

/-- Dilating each member of a family about its own centre `x_i` and at its own scale `r_i > 0` does
not affect whether the family has bounded area ratios. -/
theorem hasBoundedAreaRatios_blowUp_iff {ι : Sort*} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {k : ℕ} {μ : ι → Measure E} {x : ι → E}
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) :
    HasBoundedAreaRatios (fun i ↦ (μ i).blowUp k (x i) (r i)) k ↔ HasBoundedAreaRatios μ k := by
  -- The ball about `y` in the dilation about `x` is the ball about `0` in that about `x + r y`.
  have hball (i : ι) (y : E) (R : ℝ) : (μ i).blowUp k (x i) (r i) (ball y R) =
      (μ i).blowUp k (x i + r i • y) (r i) (ball 0 R) := by
    rw [blowUp_apply measurableSet_ball, blowUp_apply measurableSet_ball]
    congr 2
    ext z
    simp [dist_eq_norm, ← sub_sub, smul_sub, inv_smul_smul₀ (hr i).ne']
  simp_rw [hasBoundedAreaRatios_iff, hball, forall_blowUp_ball_le_iff (hr _)]
  exact exists_congr fun Λ ↦ forall_congr' fun i ↦
    (((add_left_surjective (x i)).comp (MulAction.surjective₀ (hr i).ne')).forall
      (p := fun y ↦ ∀ R, μ i (ball y R) ≤ Λ * ENNReal.ofReal R ^ k)).symm

/-- Lebesgue measure on a Euclidean space has bounded area ratios in the dimension of the space. -/
theorem hasBoundedAreaRatios_volume {ι : Sort*} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    HasBoundedAreaRatios (fun _ : ι ↦ (volume : Measure E)) (finrank ℝ E) :=
  .of_measure_ball_le (unitBallVolume_ne_top _) fun _ y _ hR ↦
    (volume_ball_eq_unitBallVolume_mul y hR).le

/-- The Hausdorff measures `μHE[k]⌞s_i` of a family of affine subspaces, each of dimension `k` or
empty, have uniformly bounded area ratios in dimension `k`. -/
theorem hasBoundedAreaRatios_euclideanHausdorffMeasure_restrict_affineSubspace {ι : Sort*}
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] [MeasurableSpace P] [BorelSpace P] {k : ℕ}
    {s : ι → AffineSubspace ℝ P} [∀ i, FiniteDimensional ℝ (s i).direction]
    (hs : ∀ i, Nonempty (s i) → finrank ℝ (s i).direction = k) :
    HasBoundedAreaRatios (fun i ↦ (μHE[k] : Measure P).restrict (s i)) k := by
  refine .of_measure_ball_le (unitBallVolume_ne_top k) fun i y R _ ↦ ?_
  rcases isEmpty_or_nonempty (s i) with h | h
  · simp [Set.eq_empty_of_isEmpty (s i : Set P)]
  · simpa only [hs i h] using (s i).euclideanHausdorffMeasure_restrict_apply_ball_le y R

end TauCeti

/-! ### Affine subspaces -/

namespace AffineSubspace

open MeasureTheory MeasureTheory.Measure TauCeti Module

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P] [MeasurableSpace P] [BorelSpace P]

/-- **An affine subspace has density `1` at infinity about every point**: for a nonempty
`k`-dimensional affine subspace `s`, the measure `μHE[k]⌞s` has `Θ^k(μHE[k]⌞s, ∞) = 1`, also about
points at positive distance from `s`, about which its density ratios are not constant. -/
theorem hasDensityAtTop_euclideanHausdorffMeasure_restrict (s : AffineSubspace ℝ P)
    [FiniteDimensional ℝ s.direction] [Nonempty s] (y : P) :
    (μHE[finrank ℝ s.direction].restrict (s : Set P)).HasDensityAtTop
      (finrank ℝ s.direction) y 1 := by
  obtain ⟨⟨q, hq⟩⟩ := ‹Nonempty s›
  refine (hasDensityAtTop_iff_hasDensityAtTop (x := q)).1 ?_
  exact tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun R hR ↦
    (densityRatio_euclideanHausdorffMeasure_restrict hq hR).symm)

/-- A `k`-dimensional affine subspace, possibly empty, has Euclidean volume growth in
dimension `k`. -/
theorem hasEuclideanVolumeGrowth_euclideanHausdorffMeasure_restrict (s : AffineSubspace ℝ P)
    [FiniteDimensional ℝ s.direction] :
    (μHE[finrank ℝ s.direction].restrict (s : Set P)).HasEuclideanVolumeGrowth
      (finrank ℝ s.direction) := by
  have h := hasBoundedAreaRatios_euclideanHausdorffMeasure_restrict_affineSubspace
    (s := fun _ : Unit ↦ s) fun _ _ ↦ rfl
  exact h.hasEuclideanVolumeGrowth ()

end AffineSubspace
