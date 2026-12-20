/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.Analysis.Sobolev.Local.FirstOrder
import TauCeti.Analysis.Sobolev.W1p.BoundedMeanOscillation
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Function.MemLpLoc.Ball
import TauCeti.MeasureTheory.Integral.Average.InfEDist
import TauCeti.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Mean oscillation of critical local Sobolev maps on small balls

Let `E` be a nontrivial finite-dimensional real inner product space of dimension `d`, with an
additive Haar measure `μ`, and let `F` be a finite-dimensional real normed space. A map
`u : E → F` with a weak derivative `Du` has, on every ball `B` on which `u` and `Du` are `Lᵈ`,

`⨍_B ‖u - u_B‖ ≤ C ‖Du‖_{Lᵈ(B)}`,

with `C` depending only on `E`, `μ` and `F`, not on the radius of `B`
(`TauCeti.exists_setLAverage_enorm_sub_setAverage_ball_le`). For real-valued maps this is the
borderline embedding `W^{1,d} ⊆ BMO` (`TauCeti.W1p.setLAverage_enorm_value_sub_setAverage_ball_le`);
the vector-valued bound follows in the coordinates of a basis of `F`.

Suppose now that `u` takes values in a set `K ⊆ F` almost everywhere. An average of `u` with a
weight `ρ` of integral one, vanishing off a ball `B` and bounded by `c / μ(B)` there, such as a
mollification of `u` at a point, lies near `K`:

`infEDist (∫ ρ u) K ≤ (1 + c) C ‖Du‖_{Lᵈ(B)}`

(`TauCeti.exists_infEDist_integral_smul_le`). For `u ∈ W^{1,d}_loc(Ω; F)` the right side tends to
`0` with the radius, uniformly for centres in a compact subset of `Ω`
(`TauCeti.MemLpLoc.exists_pos_forall_eLpNorm_restrict_ball_le`). Hence all such averages over
small enough balls centred in a compact set lie in a prescribed neighbourhood of `K`
(`TauCeti.MemW1pLoc.exists_pos_forall_infEDist_integral_smul_lt`). This holds although `u` need
not be continuous at the critical exponent. For a compact submanifold `K`, the mollifications of
`u` therefore lie in a tubular neighbourhood of `K`, where the nearest-point retraction onto `K`
is smooth; composing with it gives smooth `K`-valued approximations of `u`.

## Main declarations

* `TauCeti.exists_setLAverage_enorm_sub_setAverage_ball_le`: the scale-invariant mean oscillation
  bound on balls for vector-valued maps.
* `TauCeti.exists_infEDist_integral_smul_le`: weighted averages over a ball of a map with values
  in `K` lie within a multiple of `‖Du‖_{Lᵈ(B)}` of `K`.
* `TauCeti.MemW1pLoc.exists_pos_forall_infEDist_integral_smul_lt`: for `u ∈ W^{1,d}_loc`, weighted
  averages over small balls centred in a compact set are uniformly close to `K`.

## References

* R. Schoen and K. Uhlenbeck, *Boundary regularity and the Dirichlet problem for harmonic maps*,
  J. Differential Geom. 18 (1983), 253–268, §4.
* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Lemma 3.2.
-/

public section

noncomputable section

open MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The real-valued case of `TauCeti.exists_setLAverage_enorm_sub_setAverage_ball_le`, with the
constant of `TauCeti.W1p.setLAverage_enorm_value_sub_setAverage_ball_le`. -/
private theorem setLAverage_enorm_sub_setAverage_ball_le_real {Ω : Opens E} {u : E → ℝ}
    {D : E → E →L[ℝ] ℝ} {x : E} {r : ℝ} (hB : ball x r ⊆ Ω) (hD : HasWeakFDerivOn μ Ω u D)
    (hu : MemLp u (finrank ℝ E) (μ.restrict (ball x r)))
    (hDp : MemLp D (finrank ℝ E) (μ.restrict (ball x r))) :
    ⨍⁻ y in ball x r, ‖u y - ⨍ z in ball x r, u z ∂μ‖ₑ ∂μ ≤
      2 ^ (finrank ℝ E + 1) * μ (ball (0 : E) 1) ^ (-(finrank ℝ E : ℝ)⁻¹) *
        eLpNorm D (finrank ℝ E) (μ.restrict (ball x r)) := by
  have : Fact (1 ≤ (finrank ℝ E : ℝ≥0∞)) := ⟨by exact_mod_cast finrank_pos⟩
  -- Represent `u` on the ball by an element of `W^{1,d}`.
  obtain ⟨v, hv, hgv⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    (Omega := ⟨ball x r, isOpen_ball⟩) hu hDp (hD.mono hB)
  -- `v` lives over `μ.restrict ⟨ball x r, _⟩`, whose coercion is `μ.restrict (ball x r)` by
  -- `Opens.coe_mk`; `rw` cannot rewrite it in `hv`, whose type mentions `v`.
  have hv' : W1p.value v =ᵐ[μ.restrict (ball x r)] u := hv
  have hgv' : W1p.gradient v =ᵐ[μ.restrict (ball x r)]
      fun y => (InnerProductSpace.toDual ℝ E).symm (D y) := hgv
  have h := W1p.setLAverage_enorm_value_sub_setAverage_ball_le rfl subset_rfl v
  have havg : ⨍ z in ball x r, W1p.value v z ∂μ = ⨍ z in ball x r, u z ∂μ := average_congr hv'
  have hosc : ⨍⁻ y in ball x r, ‖W1p.value v y - ⨍ z in ball x r, u z ∂μ‖ₑ ∂μ =
      ⨍⁻ y in ball x r, ‖u y - ⨍ z in ball x r, u z ∂μ‖ₑ ∂μ :=
    laverage_congr (hv'.mono fun y hy => by simp only [hy])
  rw [havg, hosc] at h
  refine h.trans_eq ?_
  congr 1
  exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) hDp.aestronglyMeasurable
    (hgv'.mono fun y hy => by rw [hy, LinearIsometryEquiv.norm_map])

omit [Nontrivial E] [BorelSpace E] in
/-- The constant of `TauCeti.W1p.setLAverage_enorm_value_sub_setAverage_ball_le` is finite. -/
private theorem two_pow_mul_measure_ball_rpow_ne_top :
    2 ^ (finrank ℝ E + 1) * μ (ball (0 : E) 1) ^ (-(finrank ℝ E : ℝ)⁻¹) ≠ ∞ := by
  refine ENNReal.mul_ne_top (by simp) ?_
  rw [ENNReal.rpow_neg]
  exact ENNReal.inv_ne_top.2
    (ENNReal.rpow_pos (measure_ball_pos μ 0 one_pos) measure_ball_lt_top.ne).ne'

variable [FiniteDimensional ℝ F]

/-- **The mean oscillation of a vector-valued critical Sobolev map on a ball.** There is a constant
`C`, depending only on `E`, `μ` and `F`, with the following property. Let `u : E → F` have a weak
derivative `D` on an open set `Ω`, and let `B = B(x, r) ⊆ Ω` be a ball on which `u` and `D` are
`Lᵈ`, where `d` is the dimension of `E`. Then `⨍_B ‖u - u_B‖ ≤ C ‖D‖_{Lᵈ(B)}`. The constant does
not depend on the radius: the bound is invariant under dilations. -/
theorem exists_setLAverage_enorm_sub_setAverage_ball_le :
    ∃ C : ℝ≥0, ∀ {Ω : Opens E} {u : E → F} {D : E → E →L[ℝ] F} {x : E} {r : ℝ},
      ball x r ⊆ Ω → HasWeakFDerivOn μ Ω u D →
      MemLp u (finrank ℝ E) (μ.restrict (ball x r)) →
      MemLp D (finrank ℝ E) (μ.restrict (ball x r)) →
      ⨍⁻ y in ball x r, ‖u y - ⨍ z in ball x r, u z ∂μ‖ₑ ∂μ ≤
        C * eLpNorm D (finrank ℝ E) (μ.restrict (ball x r)) := by
  set n := finrank ℝ E
  -- The constant of the real-valued bound.
  set K₀ : ℝ≥0∞ := 2 ^ (n + 1) * μ (ball (0 : E) 1) ^ (-(n : ℝ)⁻¹)
  have hK₀ : K₀ ≠ ∞ := two_pow_mul_measure_ball_rpow_ne_top
  -- Coordinates in a basis of `F`, and their action on derivatives.
  set b := Module.finBasis ℝ F
  set ℓ : Fin (finrank ℝ F) → F →L[ℝ] ℝ := fun i => (b.coord i).toContinuousLinearMap
  set L : Fin (finrank ℝ F) → (E →L[ℝ] F) →L[ℝ] E →L[ℝ] ℝ :=
    fun i => ContinuousLinearMap.compL ℝ E F ℝ (ℓ i)
  set A : Fin (finrank ℝ F) → ℝ →L[ℝ] F := fun i => (ContinuousLinearMap.id ℝ ℝ).smulRight (b i)
  refine ⟨∑ i, ‖A i‖₊ * K₀.toNNReal * ‖L i‖₊, fun {Ω u D x r} hB hD hu hDp => ?_⟩
  set B := ball x r
  have : IsFiniteMeasure (μ.restrict B) := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  set ν : Measure E := (μ B)⁻¹ • μ.restrict B
  have hint : Integrable u (μ.restrict B) := hu.integrable (by exact_mod_cast finrank_pos)
  -- The coordinates of `u` and of its average.
  set g : Fin (finrank ℝ F) → E → ℝ := fun i y => ℓ i (u y) - ⨍ z in B, ℓ i (u z) ∂μ
  have hsum : (fun y => u y - ⨍ z in B, u z ∂μ) = ∑ i, fun y => A i (g i y) := by
    funext y
    have hg (i : Fin (finrank ℝ F)) : g i y = ℓ i (u y - ⨍ z in B, u z ∂μ) := by
      rw [map_sub, ← (ℓ i).average_comp_comm hint]
    simp only [Finset.sum_apply, hg, A, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, ℓ, LinearMap.coe_toContinuousLinearMap', Basis.coord_apply]
    exact (b.sum_repr _).symm
  have hum : AEStronglyMeasurable u ν := hu.aestronglyMeasurable.smul_measure _
  -- Each coordinate satisfies the real-valued bound.
  have hcoord (i : Fin (finrank ℝ F)) :
      eLpNorm (g i) 1 ν ≤ K₀ * (‖L i‖ₑ * eLpNorm D n (μ.restrict B)) := by
    have hgm : AEStronglyMeasurable (g i) ν :=
      ((ℓ i).continuous.comp_aestronglyMeasurable hum).sub aestronglyMeasurable_const
    rw [eLpNorm_one_eq_lintegral_eNorm hgm, ← setLAverage_eq']
    refine (setLAverage_enorm_sub_setAverage_ball_le_real hB (hD.clm_comp (ℓ i))
      ((ℓ i).comp_memLp' hu) ((L i).comp_memLp' hDp)).trans ?_
    gcongr
    exact (L i).eLpNorm_comp_le
  calc ⨍⁻ y in B, ‖u y - ⨍ z in B, u z ∂μ‖ₑ ∂μ
      = eLpNorm (∑ i, fun y => A i (g i y)) 1 ν := by
        have hm : AEStronglyMeasurable (fun y => u y - ⨍ z in B, u z ∂μ) ν :=
          hum.sub aestronglyMeasurable_const
        rw [← hsum, eLpNorm_one_eq_lintegral_eNorm hm, setLAverage_eq']
    _ ≤ ∑ i, eLpNorm (fun y => A i (g i y)) 1 ν := eLpNorm_sum_le le_rfl
    _ ≤ ∑ i, ‖A i‖ₑ * (K₀ * (‖L i‖ₑ * eLpNorm D n (μ.restrict B))) := by
        gcongr with i
        exact (A i).eLpNorm_comp_le.trans (by gcongr; exact hcoord i)
    _ = (∑ i, ‖A i‖₊ * K₀.toNNReal * ‖L i‖₊ : ℝ≥0) * eLpNorm D n (μ.restrict B) := by
        push_cast
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [eNorm_eq_nnNorm, ENNReal.coe_toNNReal hK₀]
        ring

/-- **Weighted averages of a critical Sobolev map lie near its values.** There is a constant `C`,
depending only on `E`, `μ` and `F`, with the following property. Let `u : E → F` have a weak
derivative `D` on an open set `Ω`, let `B = B(x, r) ⊆ Ω` be a ball on which `u` and `D` are `Lᵈ`,
where `d` is the dimension of `E`, and let `u` take values in a set `K` almost everywhere on `B`.
If the weight `ρ` has integral `1`, vanishes off `B` and satisfies `|ρ| ≤ c / μ(B)` on `B`, then
the weighted average `∫ ρ u` lies within `(1 + c) C ‖D‖_{Lᵈ(B)}` of `K`. -/
theorem exists_infEDist_integral_smul_le :
    ∃ C : ℝ≥0, ∀ {Ω : Opens E} {u : E → F} {D : E → E →L[ℝ] F} {K : Set F} {x : E} {r : ℝ}
      {ρ : E → ℝ} {c : ℝ≥0}, ball x r ⊆ Ω → HasWeakFDerivOn μ Ω u D →
      MemLp u (finrank ℝ E) (μ.restrict (ball x r)) →
      MemLp D (finrank ℝ E) (μ.restrict (ball x r)) →
      (∀ᵐ y ∂μ.restrict (ball x r), u y ∈ K) → (∀ y ∉ ball x r, ρ y = 0) →
      (∀ y ∈ ball x r, ‖ρ y‖ ≤ c / μ.real (ball x r)) → ∫ y, ρ y ∂μ = 1 →
      infEDist (∫ y, ρ y • u y ∂μ) K ≤
        (1 + c) * C * eLpNorm D (finrank ℝ E) (μ.restrict (ball x r)) := by
  obtain ⟨C, hC⟩ := exists_setLAverage_enorm_sub_setAverage_ball_le (μ := μ) (E := E) (F := F)
  refine ⟨C, fun {Ω u D K x r ρ c} hB hD hu hDp huK hρs hρc hρ1 => ?_⟩
  refine (infEDist_integral_smul_le measurableSet_ball huK hρs hρc hρ1).trans ?_
  rw [mul_assoc]
  gcongr
  exact hC hB hD hu hDp

/-- **Weighted averages over small balls of a `W^{1,d}_loc` map lie near its values.** Let
`u ∈ W^{1,d}_loc(Ω; F)`, where `d` is the dimension of `E`, take values in a set `K` almost
everywhere on `Ω`, and let `S ⊆ Ω` be compact. For every `c ≥ 0` and `ε > 0` there is `r₀ > 0`
such that, for every ball `B = B(x, r)` with centre `x ∈ S` and radius `r ≤ r₀`, every average
`∫ ρ u` with a weight `ρ` of integral `1` that vanishes off `B` and satisfies `|ρ| ≤ c / μ(B)` on
`B` lies within `ε` of `K`. -/
theorem MemW1pLoc.exists_pos_forall_infEDist_integral_smul_lt {Ω : Opens E} {u : E → F}
    {K : Set F} (hu : MemW1pLoc (finrank ℝ E) Ω u μ) (huK : ∀ᵐ y ∂μ.restrict Ω, u y ∈ K)
    {S : Set E} (hS : IsCompact S) (hSΩ : S ⊆ Ω) (c : ℝ≥0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ r₀ > 0, ∀ x ∈ S, ∀ r ≤ r₀, ∀ ρ : E → ℝ, (∀ y ∉ ball x r, ρ y = 0) →
      (∀ y ∈ ball x r, ‖ρ y‖ ≤ c / μ.real (ball x r)) → ∫ y, ρ y ∂μ = 1 →
      infEDist (∫ y, ρ y • u y ∂μ) K < ε := by
  obtain ⟨C, hC⟩ := exists_infEDist_integral_smul_le (μ := μ) (E := E) (F := F)
  obtain ⟨D, hD, hDp⟩ := hu.exists_hasWeakFDerivOn
  -- Choose `η > 0` with `(1 + c) C η < ε`.
  obtain ⟨η, hη, hηε⟩ : ∃ η > 0, (1 + c) * C * η < ε := by
    obtain ⟨η, hη, h⟩ := ENNReal.exists_pos_mul_lt (a := (1 + c) * C) (b := ε)
      (ENNReal.mul_ne_top (by simp) ENNReal.coe_ne_top) hε.ne'
    exact ⟨η, hη, by rwa [mul_comm] at h⟩
  obtain ⟨δ, hδ, hδΩ⟩ := hS.exists_cthickening_subset_open Ω.isOpen hSΩ
  obtain ⟨r₁, hr₁, hr₁η⟩ := hDp.exists_pos_forall_eLpNorm_restrict_ball_le
    (by exact_mod_cast finrank_pos) (ENNReal.natCast_ne_top _) Ω.isOpen hS hSΩ hη
  refine ⟨min δ r₁, lt_min hδ hr₁, fun x hx r hrr₀ ρ hρs hρc hρ1 => ?_⟩
  -- The closed ball lies in the compact thickening of `S`, inside `Ω`.
  have hcB : closedBall x r ⊆ Ω :=
    (closedBall_subset_closedBall (hrr₀.trans (min_le_left _ _))).trans
      ((closedBall_subset_cthickening hx δ).trans hδΩ)
  have hBc : IsCompact (closure (ball x r)) := (isCompact_closedBall x r).of_isClosed_subset
    isClosed_closure (closure_ball_subset_closedBall)
  have hBΩ : closure (ball x r) ⊆ Ω := closure_ball_subset_closedBall.trans hcB
  calc infEDist (∫ y, ρ y • u y ∂μ) K
      ≤ (1 + c) * C * eLpNorm D (finrank ℝ E) (μ.restrict (ball x r)) :=
        hC (ball_subset_closedBall.trans hcB) hD
          (hu.memLpLoc.memLp_restrict_of_isCompact_closure hBc hBΩ)
          (hDp.memLp_restrict_of_isCompact_closure hBc hBΩ)
          (ae_restrict_of_ae_restrict_of_subset (ball_subset_closedBall.trans hcB) huK) hρs hρc
          hρ1
    _ ≤ (1 + c) * C * η := by
        gcongr
        exact hr₁η x hx r (hrr₀.trans (min_le_right _ _))
    _ < ε := hηε

end TauCeti
