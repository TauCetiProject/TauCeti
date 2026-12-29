/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import TauCeti.Algebra.Order.Floor.Lattice
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Slutsky
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Measure.FiniteMeasure.WithDensity
import TauCeti.MeasureTheory.Measure.Lebesgue.Lattice

/-!
# From lattice local limits to convergence in distribution

Let `Y i` be random vectors with integer coordinates, `a i` centres and `h i` spans that tend to `0`
along a countably generated filter. The points `a i + h i * y`, for `y` with integer coordinates,
form a lattice whose cells have volume `|∏ r, h i r|` when the spans, of any sign, are nonzero.
Suppose that, for almost every `x`, the probability that `a i + h i * Y i` is the lattice point
`a i + h i * ⌊(x - a i) / h i⌋` next to `x`, divided by this volume, tends to `f x`. If `f` is the
density of a probability measure, then `a i + h i * Y i` converges in distribution to this measure
(`TauCeti.Probability.tendstoInDistribution_of_localLimit_lattice`). So a local limit theorem
contains the corresponding theorem on convergence in distribution.

The proof spreads the mass of each lattice point uniformly over its cell. The resulting densities
converge almost everywhere to `f`, so by Scheffé's theorem the resulting laws converge weakly, and
moving the mass back to the lattice points changes the coordinates by at most the spans, in absolute
value.

A local limit theorem is usually stated along all lattice points that tend to `x`. The points
`a i + h i * ⌊(x - a i) / h i⌋` do so by `TauCeti.tendsto_add_mul_floor_sub_div`.

## References

* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999, Theorem 3.3,
  p. 30.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace TauCeti.Probability

variable {κ : Type*} [Fintype κ] {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {Ω : ι → Type*}
  [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
  {Y : ∀ i, Ω i → κ → ℤ} {a h : ι → κ → ℝ} {f : (κ → ℝ) → ℝ} {Z : Ω' → κ → ℝ}

/-- The theorem below when all the spans are nonzero. -/
private theorem tendstoInDistribution_of_localLimit_lattice_of_forall_ne_zero
    (hY : ∀ i, AEMeasurable (Y i) (μ i)) (hh : ∀ i r, h i r ≠ 0)
    (hh0 : ∀ r, Tendsto (fun i ↦ h i r) l (𝓝 0))
    (hlim : ∀ᵐ x : κ → ℝ, Tendsto (fun i ↦ |∏ r, h i r|⁻¹ *
      (μ i).real {ω | Y i ω = fun r ↦ ⌊(x r - a i r) / h i r⌋}) l (𝓝 (f x)))
    (hZ : HasLaw Z (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) μ') :
    TendstoInDistribution (fun i ω r ↦ a i r + h i r * Y i ω r) l Z μ μ' := by
  -- `L i x` is the index of the cell of `x`, and `R i y` is the lattice point of index `y`.
  set L : ι → (κ → ℝ) → κ → ℤ := fun i x r ↦ ⌊(x r - a i r) / h i r⌋
  set R : ι → (κ → ℤ) → κ → ℝ := fun i y r ↦ a i r + h i r * y r
  have hL (i : ι) : Measurable (L i) := measurable_floor_sub_div _ _
  have hR (i : ι) : Measurable (R i) := .of_discrete
  -- The density `g i` spreads the mass of each lattice point uniformly over its cell.
  set g : ι → (κ → ℝ) → ℝ := fun i x ↦ |∏ r, h i r|⁻¹ * ((μ i).map (Y i)).real {L i x}
  set ρ : ι → Measure (κ → ℝ) := fun i ↦ volume.withDensity fun x ↦ ENNReal.ofReal (g i x)
  have hρ (i : ι) : (ρ i).map (L i) = (μ i).map (Y i) := by
    simp only [ρ, g, L, ENNReal.ofReal_mul (inv_nonneg.2 (abs_nonneg _)),
      ofReal_measureReal (measure_ne_top _ _)]
    exact Measure.map_withDensity_floor_sub_div _ _ (hh i)
  have hρ1 (i : ι) : IsProbabilityMeasure (ρ i) := by
    rw [← Measure.isProbabilityMeasure_map_iff (hL i).aemeasurable, hρ]
    exact (Measure.isProbabilityMeasure_map_iff (hY i)).2 inferInstance
  have hg (i : ι) : Measurable (g i) :=
    ((Measurable.of_discrete (f := fun y ↦ ((μ i).map (Y i)).real {y})).comp (hL i)).const_mul _
  -- By Scheffé's theorem, the vectors with these densities converge in distribution to `Z`.
  have hid : TendstoInDistribution (fun _ ↦ id) l Z ρ μ' :=
    tendstoInDistribution_of_hasLaw_withDensity (fun i ↦ (hg i).aemeasurable) (fun _ ↦ .id) hZ <|
      hlim.mono fun x hx ↦ hx.congr fun i ↦ by
        simp only [g, map_measureReal_apply_of_aemeasurable (hY i) (measurableSet_singleton _),
          preimage, mem_singleton_iff, L]
  -- Rounding to the lattice moves these vectors by at most the spans.
  have hRL : TendstoInDistribution (fun i ↦ R i ∘ L i) l Z ρ μ' := by
    refine hid.of_dist_le (c := fun i ↦ ‖h i‖) (fun i ↦ ((hR i).comp (hL i)).aemeasurable)
      (.of_forall fun i ↦ .of_forall fun x ↦ (dist_pi_le_iff (norm_nonneg _)).2 fun r ↦ ?_) ?_
    · have hr := norm_le_pi_norm (h i) r
      rw [Real.norm_eq_abs] at hr
      rw [Real.dist_eq]
      exact (abs_add_mul_floor_sub_div_sub_le _ (hh i r) _).trans hr
    · exact tendsto_zero_iff_norm_tendsto_zero.1 (tendsto_pi_nhds.2 hh0)
  have hLY (i : ι) : IdentDistrib (L i) (Y i) (ρ i) (μ i) := ⟨(hL i).aemeasurable, hY i, hρ i⟩
  exact hRL.congr_map (fun i ↦ (hR i).comp_aemeasurable (hY i)) hZ.aemeasurable
    (.of_forall fun i ↦ ((hLY i).comp (hR i)).map_eq) rfl

/-- **Lattice local limits give convergence in distribution** (Billingsley, Theorem 3.3). Let `Y i`
be random vectors with integer coordinates, `a i` centres and `h i` spans that tend to `0` along a
countably generated filter. Suppose that for almost every `x` the probability that
`Y i = ⌊(x - a i) / h i⌋`, divided by `|∏ r, h i r|`, tends to `f x`, and that `f` is the density of
the law of `Z`. Then `a i + h i * Y i` converges in distribution to `Z`. The spans may have any
sign, and need not be assumed nonzero: since the law of `Z` has mass `1`, they are eventually all
nonzero. -/
theorem tendstoInDistribution_of_localLimit_lattice (hY : ∀ i, AEMeasurable (Y i) (μ i))
    (hh0 : ∀ r, Tendsto (fun i ↦ h i r) l (𝓝 0))
    (hlim : ∀ᵐ x : κ → ℝ, Tendsto (fun i ↦ |∏ r, h i r|⁻¹ *
      (μ i).real {ω | Y i ω = fun r ↦ ⌊(x r - a i r) / h i r⌋}) l (𝓝 (f x)))
    (hZ : HasLaw Z (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) μ') :
    TendstoInDistribution (fun i ω r ↦ a i r + h i r * Y i ω r) l Z μ μ' := by
  have hne : ∀ᶠ i in l, ∀ r, h i r ≠ 0 := by
    -- Otherwise `f = 0` almost everywhere, and the law of `Z` would be `0`.
    by_contra hzero
    have hf : (fun x ↦ ENNReal.ofReal (f x)) =ᵐ[volume] 0 := hlim.mono fun x hx ↦ by
      have hfx : f x = 0 := tendsto_nhds_unique_of_frequently_eq hx tendsto_const_nhds <|
        (not_eventually.1 hzero).mono fun i hi ↦ by
          obtain ⟨r, hr⟩ := not_forall.1 hi
          simp [Finset.prod_eq_zero (Finset.mem_univ r) (not_not.1 hr)]
      simp [hfx]
    have := hZ.isProbabilityMeasure_iff.1 inferInstance
    exact this.ne_zero _ (withDensity_congr_ae hf |>.trans withDensity_zero)
  -- For the other indices, replace the spans by `1`.
  classical
  set h' : ι → κ → ℝ := fun i ↦ if ∀ r, h i r ≠ 0 then h i else 1
  have hh' : ∀ᶠ i in l, h' i = h i := hne.mono fun i hi ↦ ite_eq_left hi
  have key := tendstoInDistribution_of_localLimit_lattice_of_forall_ne_zero (a := a) (h := h') hY
    (fun i r ↦ by by_cases hi : ∀ r, h i r ≠ 0 <;> simp [h', hi])
    (fun r ↦ (hh0 r).congr' (hh'.mono fun i hi ↦ by simp only [hi]))
    (hlim.mono fun x hx ↦ hx.congr' (hh'.mono fun i hi ↦ by simp only [hi])) hZ
  exact key.congr_map (fun i ↦ (Measurable.of_discrete (f := fun (y : κ → ℤ) r ↦
    a i r + h i r * y r)).comp_aemeasurable (hY i)) hZ.aemeasurable
      (hh'.mono fun i hi ↦ by simp only [hi]) rfl

end TauCeti.Probability
