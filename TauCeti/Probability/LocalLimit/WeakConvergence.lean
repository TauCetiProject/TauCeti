/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Slutsky
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.MeasureTheory.Measure.FiniteMeasure.WithDensity
import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Topology.Algebra.Order.Floor

/-!
# From lattice local limits to convergence in distribution

Let `Y i` be random vectors with integer coordinates, `a i` centres and `h i` spans that tend to `0`
along a countably generated filter. The points `a i + h i * y`, for `y` with integer coordinates,
form a lattice whose cells have volume `∏ r, h i r` when the spans are positive. Suppose that, for
almost every `x`, the probability that `a i + h i * Y i` is the lattice point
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

variable {κ : Type*} [Fintype κ]

/-- Spreading the mass of each lattice point uniformly over its cell, and moving it back. -/
private theorem map_floor_withDensity (μ : Measure (κ → ℤ)) [IsFiniteMeasure μ] {a h : κ → ℝ}
    (hh : 0 < ∏ r, h r) :
    (volume.withDensity fun x : κ → ℝ ↦
      ENNReal.ofReal ((∏ r, h r)⁻¹ * μ.real {fun r ↦ ⌊(x r - a r) / h r⌋})).map
        (fun x r ↦ ⌊(x r - a r) / h r⌋) = μ := by
  have hvol := map_volume_floor_sub_div a fun r ↦
    Finset.prod_ne_zero_iff.1 hh.ne' r (Finset.mem_univ r)
  have hmap := Measure.map_withDensity_comp
    (g := fun y ↦ ENNReal.ofReal ((∏ r, h r)⁻¹ * μ.real {y}))
    (measurable_floor_sub_div a h).aemeasurable (μ := volume) Measurable.of_discrete.aemeasurable
  rw [hvol, abs_of_pos hh] at hmap
  refine hmap.trans (Measure.ext_of_singleton fun y ↦ ?_)
  rw [withDensity_apply_singleton .of_discrete, smul_apply, Measure.count_singleton,
    smul_eq_mul, mul_one, ← ENNReal.ofReal_mul (by positivity), mul_right_comm,
    inv_mul_cancel₀ hh.ne', one_mul, ofReal_measureReal]

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {Ω : ι → Type*}
  [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
  {Y : ∀ i, Ω i → κ → ℤ} {a h : ι → κ → ℝ} {f : (κ → ℝ) → ℝ} {Z : Ω' → κ → ℝ}

/-- The theorem below when all the cells have positive volume. -/
private theorem tendstoInDistribution_of_localLimit_lattice_of_forall_pos
    (hY : ∀ i, AEMeasurable (Y i) (μ i)) (hh : ∀ i, 0 < ∏ r, h i r)
    (hh0 : ∀ r, Tendsto (fun i ↦ h i r) l (𝓝 0))
    (hlim : ∀ᵐ x : κ → ℝ, Tendsto (fun i ↦ (∏ r, h i r)⁻¹ *
      (μ i).real {ω | Y i ω = fun r ↦ ⌊(x r - a i r) / h i r⌋}) l (𝓝 (f x)))
    (hZ : HasLaw Z (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) μ') :
    TendstoInDistribution (fun i ω r ↦ a i r + h i r * Y i ω r) l Z μ μ' := by
  -- `L i x` is the index of the cell of `x`, and `R i y` is the lattice point of index `y`.
  set L : ι → (κ → ℝ) → κ → ℤ := fun i x r ↦ ⌊(x r - a i r) / h i r⌋
  set R : ι → (κ → ℤ) → κ → ℝ := fun i y r ↦ a i r + h i r * y r
  have hL (i : ι) : Measurable (L i) := measurable_floor_sub_div _ _
  have hR (i : ι) : Measurable (R i) := .of_discrete
  -- The density `g i` spreads the mass of each lattice point uniformly over its cell.
  set g : ι → (κ → ℝ) → ℝ := fun i x ↦ (∏ r, h i r)⁻¹ * ((μ i).map (Y i)).real {L i x}
  set ρ : ι → Measure (κ → ℝ) := fun i ↦ volume.withDensity fun x ↦ ENNReal.ofReal (g i x)
  have hρ (i : ι) : (ρ i).map (L i) = (μ i).map (Y i) := map_floor_withDensity _ (hh i)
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
    · exact (abs_add_mul_floor_sub_div_sub_le _
        (Finset.prod_ne_zero_iff.1 (hh i).ne' r (Finset.mem_univ r)) _).trans
          (norm_le_pi_norm (h i) r)
    · exact tendsto_zero_iff_norm_tendsto_zero.1 (tendsto_pi_nhds.2 hh0)
  refine hRL.congr_map (fun i ↦ (hR i).comp_aemeasurable (hY i)) hZ.aemeasurable
    (.of_forall fun i ↦ ?_) rfl
  calc (ρ i).map (R i ∘ L i) = ((μ i).map (Y i)).map (R i) := by
        rw [← hρ, Measure.map_map (hR i) (hL i)]
    _ = (μ i).map (R i ∘ Y i) := AEMeasurable.map_map_of_aemeasurable (hR i).aemeasurable (hY i)

/-- **Lattice local limits give convergence in distribution** (Billingsley, Theorem 3.3). Let `Y i`
be random vectors with integer coordinates, `a i` centres and `h i` spans that tend to `0` along a
countably generated filter. Suppose that for almost every `x` the probability that
`Y i = ⌊(x - a i) / h i⌋`, divided by `∏ r, h i r`, tends to `f x`, and that `f` is the density of
the law of `Z`. Then `a i + h i * Y i` converges in distribution to `Z`. The spans need not be
assumed positive: since the law of `Z` has mass `1`, the products `∏ r, h i r` are eventually
positive. -/
theorem tendstoInDistribution_of_localLimit_lattice (hY : ∀ i, AEMeasurable (Y i) (μ i))
    (hh0 : ∀ r, Tendsto (fun i ↦ h i r) l (𝓝 0))
    (hlim : ∀ᵐ x : κ → ℝ, Tendsto (fun i ↦ (∏ r, h i r)⁻¹ *
      (μ i).real {ω | Y i ω = fun r ↦ ⌊(x r - a i r) / h i r⌋}) l (𝓝 (f x)))
    (hZ : HasLaw Z (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) μ') :
    TendstoInDistribution (fun i ω r ↦ a i r + h i r * Y i ω r) l Z μ μ' := by
  have hpos : ∀ᶠ i in l, 0 < ∏ r, h i r := by
    -- Otherwise `f ≤ 0` almost everywhere, and the law of `Z` would be `0`.
    by_contra hneg
    have hf : ∀ᵐ x : κ → ℝ, f x ≤ 0 := hlim.mono fun x hx ↦
      le_of_tendsto_of_frequently hx <| (not_eventually.1 hneg).mono fun i hi ↦
        mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 (not_lt.1 hi)) measureReal_nonneg
    have := hZ.isProbabilityMeasure_iff.1 inferInstance
    refine this.ne_zero _ ?_
    rw [withDensity_congr_ae (hf.mono fun x hx ↦ ENNReal.ofReal_of_nonpos hx)]
    exact withDensity_zero
  -- For the other indices, replace the spans by `1`.
  set h' : ι → κ → ℝ := fun i ↦ if 0 < ∏ r, h i r then h i else 1
  have hh' : ∀ᶠ i in l, h' i = h i := hpos.mono fun i hi ↦ ite_eq_left hi
  have key := tendstoInDistribution_of_localLimit_lattice_of_forall_pos (a := a) (h := h') hY
    (fun i ↦ by by_cases hi : 0 < ∏ r, h i r <;> simp [h', hi])
    (fun r ↦ (hh0 r).congr' (hh'.mono fun i hi ↦ by simp only [hi]))
    (hlim.mono fun x hx ↦ hx.congr' (hh'.mono fun i hi ↦ by simp only [hi])) hZ
  exact key.congr_map (fun i ↦ (Measurable.of_discrete (f := fun (y : κ → ℤ) r ↦
    a i r + h i r * y r)).comp_aemeasurable (hY i)) hZ.aemeasurable
      (hh'.mono fun i hi ↦ by simp only [hi]) rfl

end TauCeti.Probability
