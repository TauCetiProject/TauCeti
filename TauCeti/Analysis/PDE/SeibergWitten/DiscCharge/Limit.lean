/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.DiscCharge.Continuous
public import TauCeti.Geometry.Symplectic.Manifold.LimitZeroCharge
public import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Limit
public import Mathlib.MeasureTheory.Measure.Hausdorff
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Disc
import TauCeti.MeasureTheory.Integral.Bochner.OperatorField
import TauCeti.Topology.Circle.Normalize
import TauCeti.Topology.Compactness.Compact

/-!
# The limit of the framed charges along a sequence of abelian Higgs pairs

Let `(bₖ, αₖ)` be a family of abelian Higgs pairs on a finite-dimensional real vector space `E`,
along a filter `l`, with cutoff currents `Θₖ = i F_{bₖ} + d(χ(|αₖ|²) τₖ)`
(`TauCeti.SeibergWitten.cutoffCurrent`). Suppose that

* the coefficients of the `Θₖ` converge as distributions, and
* every point off a set `Z ⊆ E` has a neighbourhood that eventually lies in the vacuum region
  `{χ(|αₖ|²) = 1}`.

Then the family of framing sections `αₖ` is a zero-charge limit with support `Z`
(`TauCeti.SeibergWitten.isZeroChargeLimit_of_tendsto`, see `TauCeti.IsZeroChargeLimit`). Off `Z`
the sections are eventually nonvanishing on compact sets. The framed charge of a disc `σ` cut off at
radius `ρ < 1` stabilizes whenever the whole preimage `σ⁻¹(Z)` lies in the open disc of some radius
`ρ₀ < ρ`: the zeros then eventually lie inside a circle of radius between `ρ₀` and `ρ`, which avoids
`σ⁻¹(Z)`. The framed charge is the winding number of `αₖ` along that circle
(`TauCeti.SeibergWitten.integral_cutoffCurrent_comp_closedBall_eq_two_pi_mul_degree`),
equivalently the zero charge of the disc (`ContinuousMap.zeroCharge_eq_degree_toBasedLoop`). Its
stabilization is `TauCeti.SeibergWitten.exists_int_eventually_degree_toBasedLoop_eq`.

The limit zero charges `TauCeti.limitZeroCharge l α Z` therefore obey the vacuum, homotopy,
degree and additivity laws of a positive cohomology assignment to `Z`
(`TauCeti.IsZeroChargeLimit.limitZeroCharge_eq_zero`,
`TauCeti.IsZeroChargeLimit.limitZeroCharge_eq_of_homotopy`,
`TauCeti.IsZeroChargeLimit.limitZeroCharge_comp`,
`TauCeti.IsZeroChargeLimit.limitZeroCharge_eq_sum`). Only the vacuum region and the convergence
of the currents enter: positivity of the charges of pseudoholomorphic discs is neither used nor
asserted. For Seiberg–Witten solutions at large parameter it is the separate input that makes the
limit zero charges a positive cohomology assignment
(`TauCeti.PositiveCohomologyAssignment.ofIsZeroChargeLimit`). No density bound on `Z` enters
anywhere.

For large-parameter fields the vacuum hypothesis comes from Taubes's off-zero bound
`w₊ ≤ (C / r) w₊ + C / r + C exp (-c R / h)`, `w₊ = max (1 - |α|²) 0`: when the zero sets of the
`αₖ` converge to `Z` in the sense of Kuratowski (`TauCeti.IsKuratowskiLimit`), every point off `Z`
has a neighbourhood on which eventually `|αₖ|² > σ`, which lies in the vacuum region when `χ = 1`
above `σ`. So the framing sections form a zero-charge limit with support the Kuratowski limit of
their zero sets (`TauCeti.SeibergWitten.isZeroChargeLimit_of_isKuratowskiLimit`). Since `E` has a
countable basis, every sequence of such fields has a subsequence whose zero sets have a Kuratowski
limit, a closed set `Z`, and along which the framing sections form a zero-charge limit with
support `Z` (`TauCeti.SeibergWitten.exists_strictMono_isKuratowskiLimit_and_isZeroChargeLimit`).
No compactness of the domain enters.

**Limits losing their mass.** If the cutoff currents tend to `0` as distributions, every limit
zero charge vanishes (`TauCeti.SeibergWitten.limitZeroCharge_eq_zero_of_tendsto_zero`): the
charges of a disc are pairings of `Θₖ` with a fixed mollified disc, so they tend to `0`, and being
eventually constant integers they are eventually `0`. This holds in particular when the mass
`∫_K |Θₖ|` on every compact set `K` tends to `0`
(`TauCeti.SeibergWitten.limitZeroCharge_eq_zero_of_tendsto_setIntegral_norm`). For large-parameter
solutions on a closed symplectic four-manifold, read in a chart, this is the situation of a label
`E` whose area `⟨c₁(E) ∪ [ω], [X]⟩` vanishes, such as a torsion label: the mass of `Θ` exceeds its
area, which is `2π` times that pairing, by at most `O(r^(-1/2))`
(`TauCeti.SeibergWitten.integral_norm_le_integral_inner_kahlerForm_add_div`). If moreover the
limit zero charges are positive on nonconstant pseudoholomorphic discs meeting `Z`, the hypothesis
of `TauCeti.PositiveCohomologyAssignment.ofIsZeroChargeLimit`, then no such disc with compact
preimage of `Z` meets `Z`. In a chart of dimension at least `4` such a disc passes through every
point of a closed set `Z` of locally finite two-dimensional Hausdorff measure
(`TauCeti.exists_isCompact_preimage_and_isPseudoholomorphicOn_of_mem`), so `Z` is then empty
(`TauCeti.SeibergWitten.eq_empty_of_tendsto_setIntegral_norm`).

## Main results

* `TauCeti.SeibergWitten.isZeroChargeLimit_of_tendsto`: cutoff currents converging as
  distributions, with vacuum off `Z`, give a zero-charge limit with support `Z`.
* `TauCeti.SeibergWitten.isZeroChargeLimit_of_isKuratowskiLimit` and
  `TauCeti.SeibergWitten.exists_strictMono_isKuratowskiLimit_and_isZeroChargeLimit`: the same for
  large-parameter fields, with support the Kuratowski limit of the zero sets.
* `TauCeti.SeibergWitten.limitZeroCharge_eq_zero_of_tendsto_zero`,
  `TauCeti.SeibergWitten.limitZeroCharge_eq_zero_of_tendsto_setIntegral_norm`: the limit zero
  charges of cutoff currents tending to `0`, or losing their mass on compact sets, vanish.
* `TauCeti.SeibergWitten.eq_empty_of_tendsto_setIntegral_norm`: a limit losing its mass, with
  limit zero charges positive on pseudoholomorphic discs, has empty support.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Proposition 5.6 and Lemma 6.2.
-/

public section

noncomputable section

open Complex Filter Set MeasureTheory Metric
open scoped Topology Real ContDiff Complex.UnitDisc Manifold
open TauCeti.Complex.UnitDisc

namespace TauCeti.SeibergWitten

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {χ : ℝ → ℝ} {l : Filter ι}
  {α : ι → C(E, ℂ)} {Z : Set E}

omit [NormedSpace ℝ E] in
/-- Off the set `Z`, where every point has a neighbourhood eventually in the vacuum region
`{χ(|αₖ|²) = 1}`, the framing sections eventually have no zero on every compact set missing `Z`. -/
private theorem eventually_forall_ne_zero_of_vacuum (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hvac : ∀ y ∉ Z, ∃ U ∈ 𝓝 y, ∀ᶠ k in l, ∀ x ∈ U, χ (normSq (α k x)) = 1) ⦃K : Set E⦄
    (hK : IsCompact K) (hKZ : Disjoint K Z) : ∀ᶠ k in l, ∀ y ∈ K, α k y ≠ 0 := by
  obtain ⟨U, -, hKU, hU⟩ :=
    hK.exists_isOpen_eventually_forall fun y hy ↦ hvac y (Set.disjoint_left.1 hKZ hy)
  filter_upwards [hU] with k hk y hy using ne_zero_of_cutoff_eq_one hχ₀ (hk y (hKU hy))

omit [NormedSpace ℝ E] in
/-- The zero charge of a disc `σ` cut off at radius `ρ` is eventually the framed charge of `σ ∘ D_ρ`
along a circle of radius `r` between `ρ₀` and `ρ`, when `σ` sends no point of norm at least `ρ₀`
into `Z`: that circle has an open neighbourhood of its image eventually in the vacuum region, and
eventually every zero of `αₖ ∘ σ ∘ D_ρ` lies inside it. -/
private theorem exists_isOpen_eventually_exists_zeroCharge_eq_degree (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hvac : ∀ y ∉ Z, ∃ U ∈ 𝓝 y, ∀ᶠ k in l, ∀ x ∈ U, χ (normSq (α k x)) = 1) {σ : C(𝔻, E)}
    {ρ₀ ρ r : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hr : 0 < r) (hρ₀r : ρ₀ < r) (hrρ : r < ρ)
    (hσ : ∀ z : 𝔻, σ z ∈ Z → ‖(z : ℂ)‖ < ρ₀) :
    ∃ U : Set E, IsOpen U ∧
      MapsTo (σ.comp (radialRetractionToUnitDisc ρ hρ hρ₁)) (sphere 0 r) U ∧
      (∀ᶠ k in l, ∀ y ∈ U, χ (normSq (α k y)) = 1) ∧
      ∀ᶠ k in l, ∃ u : C(Circle, Circle),
        (∀ ζ : Circle, (u ζ : ℂ) = α k (σ.comp (radialRetractionToUnitDisc ρ hρ hρ₁) (0 + r * ζ)) /
          ‖α k (σ.comp (radialRetractionToUnitDisc ρ hρ hρ₁) (0 + r * ζ))‖) ∧
        (α k).zeroCharge (σ.comp (discRetraction ρ hρ hρ₁)) = Circle.degree u.toBasedLoop := by
  -- Eventually the zeros of `αₖ ∘ σ ∘ D_ρ` have norm less than `ρ₀`.
  have hconf := eventually_forall_mem_of_apply_discRetraction_eq_zero
    (eventually_forall_ne_zero_of_vacuum hχ₀ hvac) hρ hρ₁
    (N := {z : 𝔻 | ‖(z : ℂ)‖ < ρ₀}) (Complex.UnitDisc.isOpen_setOf_norm_lt ρ₀)
    (fun z hz ↦ hz.trans (hρ₀r.trans hrρ)) hσ
  set σ' : C(ℂ, E) := σ.comp (radialRetractionToUnitDisc ρ hρ hρ₁)
  have hsph (ζ : Circle) : (0 : ℂ) + r * ζ ∈ sphere (0 : ℂ) r := by simp [abs_of_pos hr]
  -- The image of the circle misses `Z`, so it has an open neighbourhood eventually in the vacuum.
  have hKZ : Disjoint (σ' '' sphere 0 r) Z := by
    rw [Set.disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ hwZ
    have h' := hσ _ hwZ
    rw [norm_coe_radialRetractionToUnitDisc_apply, mem_sphere_zero_iff_norm.1 hw,
      min_eq_left hrρ.le] at h'
    exact hρ₀r.not_gt h'
  obtain ⟨U, hUo, hKU, hU⟩ :=
    ((isCompact_sphere 0 r).image σ'.continuous).exists_isOpen_eventually_forall fun y hy ↦
      hvac y (Set.disjoint_left.1 hKZ hy)
  refine ⟨U, hUo, fun w hw ↦ hKU ⟨w, hw, rfl⟩, hU, ?_⟩
  filter_upwards [hconf, hU] with k hkc hkU
  -- The boundary direction map of `αₖ ∘ σ'` along the circle of radius `r`.
  have hne' (ζ : Circle) : α k (σ' (0 + r * ζ)) ≠ 0 :=
    ne_zero_of_cutoff_eq_one hχ₀ (hkU _ (hKU ⟨_, hsph ζ, rfl⟩))
  let f' : C(Circle, ℂ) := ⟨fun ζ ↦ α k (σ' (0 + r * ζ)), by fun_prop⟩
  have hu (ζ : Circle) : (f'.normalizeToCircle hne' ζ : ℂ) =
      α k (σ' (0 + r * ζ)) / ‖α k (σ' (0 + r * ζ))‖ :=
    f'.coe_normalizeToCircle_apply _ ζ
  refine ⟨f'.normalizeToCircle hne', hu, ?_⟩
  exact ContinuousMap.zeroCharge_eq_degree_toBasedLoop (u := f'.normalizeToCircle hne') hr
    (closedBall_subset_ball (by linarith))
    (fun z hz ↦ mem_ball_zero_iff.2 ((hkc z hz).trans hρ₀r)) fun ζ hζ ↦ by
      rw [ContinuousMap.comp_apply, discRetraction_apply, Complex.UnitDisc.coe_mk]
      exact hu ζ

/-- **The framed charges of a family of abelian Higgs pairs have a limit.** Let `(bₖ, αₖ)` be
abelian Higgs pairs along a filter `l` whose cutoff currents `Θₖ` have coefficients converging as
distributions, and let every point off `Z` have a neighbourhood that eventually lies in the vacuum
region `{χ(|αₖ|²) = 1}`. Then the framing sections `αₖ` form a zero-charge limit with support `Z`:
they are eventually nonvanishing on every compact set missing `Z`, and the zero charges, that is
the framed charges, of every disc `σ` cut off at radius `ρ < 1` are eventually constant, when `σ`
sends no point of norm at least `ρ₀ < ρ` into `Z`. -/
theorem isZeroChargeLimit_of_tendsto [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] [l.NeBot] {b : ι → E → E [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : ∀ k, ContDiff ℝ 2 (α k)) (hb : ∀ k, ContDiff ℝ 1 (b k)) (hχ : ContDiff ℝ 1 χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hvac : ∀ y ∉ Z, ∃ U ∈ 𝓝 y, ∀ᶠ k in l, ∀ x ∈ U, χ (normSq (α k x)) = 1)
    (hlim : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ m : Fin 2 → E,
      ∃ L, Tendsto (fun k ↦ ∫ y, φ y * cutoffCurrent χ (b k) (α k) y m ∂μ) l (𝓝 L)) :
    IsZeroChargeLimit l α Z := by
  refine ⟨eventually_forall_ne_zero_of_vacuum hχ₀ hvac,
    fun σ ρ₀ ρ hρ hρ₁ hρ₀ hσ ↦ ?_⟩
  rcases le_or_gt ρ₀ 0 with hρ₀₀ | hρ₀₀
  · -- If `ρ₀ ≤ 0` there are eventually no zeros at all.
    refine ⟨0, ?_⟩
    filter_upwards [eventually_forall_mem_of_apply_discRetraction_eq_zero
      (eventually_forall_ne_zero_of_vacuum hχ₀ hvac) hρ hρ₁ (N := {z : 𝔻 | ‖(z : ℂ)‖ < ρ₀})
      (Complex.UnitDisc.isOpen_setOf_norm_lt ρ₀) (fun z hz ↦ hz.trans hρ₀) hσ] with k hk
    exact ContinuousMap.zeroCharge_eq_zero_of_forall_ne_zero fun z hz ↦
      (norm_nonneg _).not_gt ((hk z hz).trans_le hρ₀₀)
  -- The zero charges are the framed charges along a circle of radius `r` between `ρ₀` and `ρ`.
  obtain ⟨r, hρ₀r, hrρ⟩ := exists_between hρ₀
  obtain ⟨U, hUo, hKU, hU, hz⟩ := exists_isOpen_eventually_exists_zeroCharge_eq_degree hχ₀ hvac hρ
    hρ₁ (hρ₀₀.trans hρ₀r) hρ₀r hrρ hσ
  obtain ⟨n, hn⟩ := exists_int_eventually_degree_toBasedLoop_eq (μ := μ) (α := fun k ↦ α k)
    (z₀ := 0) (hρ₀₀.trans hρ₀r).le hα hb hχ hχ₀ (ContinuousMap.continuous _).continuousOn hUo
    hKU hU hlim
  refine ⟨n, ?_⟩
  filter_upwards [hn, hz] with k hk ⟨u, hu, hku⟩
  rw [hku, hk u hu]

/-- **The limit zero charges of a vanishing family vanish.** Let `(bₖ, αₖ)` be abelian Higgs pairs
along a filter `l` whose cutoff currents `Θₖ` tend to `0` as distributions, and let every point off
`Z` have a neighbourhood that eventually lies in the vacuum region `{χ(|αₖ|²) = 1}`. Then every
limit zero charge vanishes. The family is a zero-charge limit with support `Z` by
`TauCeti.SeibergWitten.isZeroChargeLimit_of_tendsto`, and the framed charge of every disc along a
circle avoiding `σ⁻¹(Z)` is eventually `0`
(`TauCeti.SeibergWitten.eventually_degree_toBasedLoop_eq_zero`). -/
theorem limitZeroCharge_eq_zero_of_tendsto_zero [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] [l.NeBot]
    {b : ι → E → E [⋀^Fin 1]→L[ℝ] ℝ} (hα : ∀ k, ContDiff ℝ 2 (α k))
    (hb : ∀ k, ContDiff ℝ 1 (b k)) (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hvac : ∀ y ∉ Z, ∃ U ∈ 𝓝 y, ∀ᶠ k in l, ∀ x ∈ U, χ (normSq (α k x)) = 1)
    (hlim : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ m : Fin 2 → E,
      Tendsto (fun k ↦ ∫ y, φ y * cutoffCurrent χ (b k) (α k) y m ∂μ) l (𝓝 0))
    (σ : C(𝔻, E)) : limitZeroCharge l α Z σ = 0 := by
  have h := isZeroChargeLimit_of_tendsto hα hb hχ hχ₀ hvac fun φ hφ hφc m ↦
    ⟨0, hlim φ hφ hφc m⟩
  by_cases hex : ∃ ρ₀, 0 ≤ ρ₀ ∧ ρ₀ < 1 ∧ ∀ z : 𝔻, σ z ∈ Z → ‖(z : ℂ)‖ < ρ₀
  · obtain ⟨ρ₀, hρ₀, hρ₀₁, hσ⟩ := hex
    -- Cut off at a radius `ρ` above `ρ₀`, and read the charge on a circle of radius between them.
    have hρ : 0 ≤ (ρ₀ + 1) / 2 := by linarith
    have hρ₁ : (ρ₀ + 1) / 2 < 1 := by linarith
    obtain ⟨r, hρ₀r, hrρ⟩ := exists_between (show ρ₀ < (ρ₀ + 1) / 2 by linarith)
    have hr : 0 < r := hρ₀.trans_lt hρ₀r
    obtain ⟨U, hUo, hKU, hU, hz⟩ := exists_isOpen_eventually_exists_zeroCharge_eq_degree hχ₀ hvac
      hρ hρ₁ hr hρ₀r hrρ hσ
    refine h.limitZeroCharge_eq_of_eventually hρ hρ₁ (hρ₀r.trans hrρ) hσ ?_
    filter_upwards [eventually_degree_toBasedLoop_eq_zero (μ := μ) (α := fun k ↦ α k) (z₀ := 0)
      hr.le hα hb hχ hχ₀ (ContinuousMap.continuous _).continuousOn hUo hKU hU hlim, hz]
      with k hk ⟨u, hu, hku⟩
    rw [hku, hk u hu]
  · exact limitZeroCharge_of_not_exists hex

/-- **The limit zero charges of a family losing its mass vanish.** Let `(bₖ, αₖ)` be abelian Higgs
pairs along a filter `l` such that the mass `∫_K |Θₖ|` of their cutoff currents on every compact
set `K` tends to `0`, and let every point off `Z` have a neighbourhood that eventually lies in the
vacuum region `{χ(|αₖ|²) = 1}`. Then every limit zero charge vanishes. -/
theorem limitZeroCharge_eq_zero_of_tendsto_setIntegral_norm [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] [l.NeBot]
    {b : ι → E → E [⋀^Fin 1]→L[ℝ] ℝ} (hα : ∀ k, ContDiff ℝ 2 (α k))
    (hb : ∀ k, ContDiff ℝ 1 (b k)) (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hvac : ∀ y ∉ Z, ∃ U ∈ 𝓝 y, ∀ᶠ k in l, ∀ x ∈ U, χ (normSq (α k x)) = 1)
    (hmass : ∀ K : Set E, IsCompact K →
      Tendsto (fun k ↦ ∫ y in K, ‖cutoffCurrent χ (b k) (α k) y‖ ∂μ) l (𝓝 0))
    (σ : C(𝔻, E)) : limitZeroCharge l α Z σ = 0 := by
  refine limitZeroCharge_eq_zero_of_tendsto_zero (μ := μ) hα hb hχ hχ₀ hvac
    (fun φ hφ hφc m ↦ ?_) σ
  -- Pair the cutoff currents on the support of `φ` with the operator field `φ • (· m)`, bounded
  -- by `sup |φ| ∏ |mᵢ|`; its pairings tend to `0` with the mass on that support.
  obtain ⟨C, hC⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  set K := tsupport φ
  have hK : IsCompact K := hφc
  have hΘ (k : ι) : Continuous (cutoffCurrent χ (b k) (α k)) :=
    (contDiff_cutoffCurrent (m := 0) (n := 1) (hα k) (hb k) hχ hχ₀ (by norm_num)).continuous
  have hm : ‖ContinuousAlternatingMap.apply ℝ E ℝ m‖ ≤ ∏ i, ‖m i‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun c ↦ by
      simpa [mul_comm] using c.le_opNorm m
  refine (tendsto_integral_clm_apply_of_integral_norm (μ := μ.restrict K)
    (ωn := fun _ y ↦ φ y • ContinuousAlternatingMap.apply ℝ E ℝ m)
    (un := fun k ↦ cutoffCurrent χ (b k) (α k)) (C := C * ∏ i, ‖m i‖)
    (.of_forall fun _ ↦ ae_of_all _ fun y ↦ by
      rw [norm_smul]
      exact mul_le_mul (hC y) hm (norm_nonneg _) ((norm_nonneg _).trans (hC y)))
    (.of_forall fun k ↦ (hΘ k).continuousOn.integrableOn_compact hK) (hmass K hK)).congr fun k ↦ ?_
  simp only [smul_apply, ContinuousAlternatingMap.apply_apply, smul_eq_mul]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]

/-- **A limit losing its mass has empty support.** Let `E` be a flat chart of dimension at least
`4` with a smooth almost complex structure `J`, and let `(bₖ, αₖ)` be abelian Higgs pairs along a
filter `l` such that the mass `∫_K |Θₖ|` of their cutoff currents on every compact set `K` tends
to `0`. Let every point off a closed set `Z` of locally finite two-dimensional Hausdorff measure
have a neighbourhood that eventually lies in the vacuum region `{χ(|αₖ|²) = 1}`. If the limit
zero charges are positive on the nonconstant `J`-holomorphic discs meeting `Z` with compact
preimage of `Z`, as for a positive cohomology assignment, then `Z` is empty: such a disc passes
through every point of `Z`, and its limit zero charge vanishes. -/
theorem eq_empty_of_tendsto_setIntegral_norm [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] [l.NeBot] (hE : 4 ≤ Module.finrank ℝ E)
    {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) E} {b : ι → E → E [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : ∀ k, ContDiff ℝ 2 (α k)) (hb : ∀ k, ContDiff ℝ 1 (b k)) (hχ : ContDiff ℝ 1 χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hvac : ∀ y ∉ Z, ∃ U ∈ 𝓝 y, ∀ᶠ k in l, ∀ x ∈ U, χ (normSq (α k x)) = 1)
    (hmass : ∀ K : Set E, IsCompact K →
      Tendsto (fun k ↦ ∫ y in K, ‖cutoffCurrent χ (b k) (α k) y‖ ∂μ) l (𝓝 0))
    (hZc : IsClosed Z) [IsLocallyFiniteMeasure (μH[2].restrict Z)]
    (hpos : ∀ (σ : C(𝔻, E)), IsCompact (σ ⁻¹' Z) → ∀ u : ℂ → E, (∀ z : 𝔻, u z = σ z) →
      IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
        (ball 0 1) → (∃ z w, σ z ≠ σ w) → (∃ z, σ z ∈ Z) → 0 < limitZeroCharge l α Z σ) :
    Z = ∅ := by
  refine eq_empty_of_forall_notMem fun y hy ↦ ?_
  obtain ⟨U, hU, hUZ⟩ := (μH[2].restrict Z).finiteAt_nhds y
  have hZU : μH[2] (extChartAt 𝓘(ℝ, E) y '' (Z ∩ U)) ≠ ⊤ := by
    rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, image_id, inter_comm]
    exact ne_top_of_le_ne_top hUZ.ne (Measure.le_restrict_apply _ _)
  obtain ⟨σ, hσ, hσ0, hnc, u, hu, hhol⟩ :=
    exists_isCompact_preimage_and_isPseudoholomorphicOn_of_mem hE J hZc hU hZU
  have h := hpos σ hσ u hu hhol hnc ⟨0, hσ0 ▸ hy⟩
  rw [limitZeroCharge_eq_zero_of_tendsto_setIntegral_norm (μ := μ) hα hb hχ hχ₀ hvac hmass σ] at h
  exact lt_irrefl _ h

/-- **The framed charges of large-parameter fields have a limit supported on the limit of the zero
sets.** Let `(bₖ, αₖ)` be abelian Higgs pairs along a nontrivial filter `l` whose cutoff currents
`Θₖ` have coefficients converging as distributions, built with a cutoff `χ` equal to one above
`σ < 1`. Let the sets `Zₖ` converge in the sense of Kuratowski to `Z`, while `rₖ → ∞` and
`hₖ → 0⁺`, and suppose that eventually Taubes's off-zero bound
`max (1 - |αₖ|²) 0 ≤ (C / rₖ) max (1 - |αₖ|²) 0 + C / rₖ + C exp (-c R / hₖ)` holds at every point
where `|αₖ|² ≤ σ`, for every radius `R ≥ c₀ hₖ` of an open ball about that point missing `Zₖ`.
Then the framing sections `αₖ` form a zero-charge limit with support `Z`. -/
theorem isZeroChargeLimit_of_isKuratowskiLimit [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] [l.NeBot]
    {b : ι → E → E [⋀^Fin 1]→L[ℝ] ℝ} (hα : ∀ k, ContDiff ℝ 2 (α k)) (hb : ∀ k, ContDiff ℝ 1 (b k))
    (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) {σ : ℝ} (hσ : σ < 1) (hχσ : EqOn χ 1 (Ioi σ))
    {Zs : ι → Set E} {r h : ι → ℝ} (C c c₀ : ℝ) (hc : 0 < c) (hr : Tendsto r l atTop)
    (hh : Tendsto h l (𝓝 0)) (hh₀ : ∀ᶠ k in l, 0 < h k) (hZ : IsKuratowskiLimit l Zs Z)
    (hbound : ∀ᶠ k in l, ∀ x, normSq (α k x) ≤ σ → ∀ R, c₀ * h k ≤ R →
      (∀ z ∈ Zs k, R ≤ dist x z) → max (1 - normSq (α k x)) 0 ≤
        C / r k * max (1 - normSq (α k x)) 0 + C / r k + C * Real.exp (-(c * R / h k)))
    (hlim : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ m : Fin 2 → E,
      ∃ L, Tendsto (fun k ↦ ∫ y, φ y * cutoffCurrent χ (b k) (α k) y m ∂μ) l (𝓝 L)) :
    IsZeroChargeLimit l α Z := by
  refine isZeroChargeLimit_of_tendsto hα hb hχ hχ₀ (fun y hy ↦ ?_) hlim
  obtain ⟨U, hU, hUσ⟩ := exists_mem_nhds_eventually_forall_lt_of_isKuratowskiLimit
    (s := fun k x ↦ normSq (α k x)) C c c₀ hc hσ hr hh hZ hh₀ hbound hy
  exact ⟨U, hU, hUσ.mono fun k hk x hx ↦ hχσ (hk x hx)⟩

/-- **Extraction of a limit of the zero sets and of the framed charges.** Let `(bₖ, αₖ)` be a
sequence of abelian Higgs pairs whose cutoff currents `Θₖ` have coefficients converging as
distributions, built with a cutoff `χ` equal to one above `σ < 1`, while `rₖ → ∞` and `hₖ → 0⁺`.
Suppose that eventually Taubes's off-zero bound holds at every point where `|αₖ|² ≤ σ`, relative to
the zero set of `αₖ`. Then there are a subsequence `φ` and a set `Z`, closed by
`TauCeti.IsKuratowskiLimit.isClosed`, such that the zero sets of the `α (φ k)` converge to `Z` in
the sense of Kuratowski and the framing sections `α (φ k)` form a zero-charge limit with
support `Z`. -/
theorem exists_strictMono_isKuratowskiLimit_and_isZeroChargeLimit [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {α : ℕ → C(E, ℂ)}
    {b : ℕ → E → E [⋀^Fin 1]→L[ℝ] ℝ} (hα : ∀ k, ContDiff ℝ 2 (α k))
    (hb : ∀ k, ContDiff ℝ 1 (b k)) (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) {σ : ℝ}
    (hσ : σ < 1) (hχσ : EqOn χ 1 (Ioi σ)) {r h : ℕ → ℝ} (C c c₀ : ℝ) (hc : 0 < c)
    (hr : Tendsto r atTop atTop) (hh : Tendsto h atTop (𝓝 0)) (hh₀ : ∀ᶠ k in atTop, 0 < h k)
    (hbound : ∀ᶠ k in atTop, ∀ x, normSq (α k x) ≤ σ → ∀ R, c₀ * h k ≤ R →
      (∀ z ∈ α k ⁻¹' {0}, R ≤ dist x z) → max (1 - normSq (α k x)) 0 ≤
        C / r k * max (1 - normSq (α k x)) 0 + C / r k + C * Real.exp (-(c * R / h k)))
    (hlim : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ m : Fin 2 → E,
      ∃ L, Tendsto (fun k ↦ ∫ y, φ y * cutoffCurrent χ (b k) (α k) y m ∂μ) atTop (𝓝 L)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z : Set E,
      IsKuratowskiLimit atTop (fun k ↦ α (φ k) ⁻¹' {0}) Z ∧ IsZeroChargeLimit atTop (α ∘ φ) Z := by
  obtain ⟨φ, hφ, Z, hZ⟩ := exists_strictMono_isKuratowskiLimit fun k ↦ α k ⁻¹' {0}
  have hφt := hφ.tendsto_atTop
  refine ⟨φ, hφ, Z, hZ, isZeroChargeLimit_of_isKuratowskiLimit (μ := μ) (b := b ∘ φ)
    (fun k ↦ hα (φ k)) (fun k ↦ hb (φ k)) hχ hχ₀ hσ hχσ C c c₀ hc (hr.comp hφt) (hh.comp hφt)
    (hφt.eventually hh₀) hZ (hφt.eventually hbound) fun ψ hψ hψc m ↦ ?_⟩
  obtain ⟨L, hL⟩ := hlim ψ hψ hψc m
  exact ⟨L, hL.comp hφt⟩

end TauCeti.SeibergWitten
