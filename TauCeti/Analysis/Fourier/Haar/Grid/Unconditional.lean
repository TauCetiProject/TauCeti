/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.Grid.Maximal
public import TauCeti.Analysis.Fourier.Haar.RandomGrid.Representation
public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Line.Convergence
import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Line.Affine
import TauCeti.Analysis.Normed.Module.UMD.Randomized.Comparison
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Order.Filter.AtTopBot.Interval

/-!
# Unconditional convergence of dyadic shifts on the line

A finite set of cells can cut across generations and need not contain any complete
generation. The corresponding partial shift is the full shift of the matching Haar
projection of the input. Consequently the error is bounded by the product of the two
real-sign randomized martingale bounds times the error in the ordinary Haar expansion.

`tendsto_eLpNorm_sum_randomHaarShiftPiece_sub` identifies the unconditional sum in
Bochner `Lᵖ` with the almost-everywhere limit along scale windows. The cell indices use
the convention of `gridPiece`, so cell `(m, n)` belongs to `randomHaarShiftGeneration`
at scale `-m`. Every positive dilation and every realization of the grid digits is allowed.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1 (dyadic shifts).
-/

public noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {k : ℝ → ℝ} {f : ℝ → X} {r : ℝ}

/-- The shift contribution of cell `i` on a binary grid dilated by `r`. In units of
the cell length the left endpoint is the normalized offset plus the cell number. -/
def randomHaarShiftPiece (k : ℝ → ℝ) (f : ℝ → X) (r : ℝ) (i : ℤ × ℤ)
    (ω : ℤ → Fin 2) (x : ℝ) : X :=
  haarShiftTerm k (fun y ↦ f (((2 : ℝ) ^ (-i.1) * r) * y))
    (randomDyadicOffset ω (-i.1) / (2 : ℝ) ^ (-i.1) + i.2)
    (x / ((2 : ℝ) ^ (-i.1) * r))

/-- The single-cell shift in the coordinates of the unit interval. -/
theorem randomHaarShiftPiece_def (k : ℝ → ℝ) (f : ℝ → X) (r : ℝ) (i : ℤ × ℤ)
    (ω : ℤ → Fin 2) (x : ℝ) :
    randomHaarShiftPiece k f r i ω x =
      haarShiftTerm k (fun y ↦ f (((2 : ℝ) ^ (-i.1) * r) * y))
        (randomDyadicOffset ω (-i.1) / (2 : ℝ) ^ (-i.1) + i.2)
        (x / ((2 : ℝ) ^ (-i.1) * r)) := (rfl)

/-- The zero generator contributes nothing on each cell. -/
@[simp]
theorem randomHaarShiftPiece_zero_left (f : ℝ → X) (r : ℝ) (i : ℤ × ℤ)
    (ω : ℤ → Fin 2) (x : ℝ) : randomHaarShiftPiece 0 f r i ω x = 0 := by
  simp [randomHaarShiftPiece_def]

/-- Every cell coefficient of the zero input vanishes. -/
@[simp]
theorem randomHaarShiftPiece_zero_right (k : ℝ → ℝ) (r : ℝ) (i : ℤ × ℤ)
    (ω : ℤ → Fin 2) (x : ℝ) : randomHaarShiftPiece k (0 : ℝ → X) r i ω x = 0 := by
  simp [randomHaarShiftPiece_def, haarShiftTerm_def]

/-- In physical coordinates the shift pairs the input with the Haar step on the cell
and divides the coefficient by its length. -/
theorem randomHaarShiftPiece_eq_integral (k : ℝ → ℝ) (f : ℝ → X) (hr : 0 < r)
    (i : ℤ × ℤ) (ω : ℤ → Fin 2) (x : ℝ) :
    let a := r * dyadicGridPoint (fun m ↦ randomDyadicOffset ω (-m)) i.1 i.2
    let l := (2 : ℝ) ^ (-i.1) * r
    randomHaarShiftPiece k f r i ω x =
      k ((x - a) / l) • (l⁻¹ • ∫ y, haarStep ((y - a) / l) • f y) := by
  intro a l
  have ha : randomDyadicOffset ω (-i.1) / (2 : ℝ) ^ (-i.1) + i.2 = a / l := by
    simp only [a, l, dyadicGridPoint_def]
    field_simp
  rw [randomHaarShiftPiece_def, ha]
  exact haarShiftTerm_dilate k f (by positivity) a x

/-- At the left endpoint, the ordinary Haar projection is the signed average used
as the vector coefficient of a shift. -/
theorem haarPiece_left_eq_integral_haarStep_smul (hf : LocallyIntegrable f volume)
    (a : ℝ) {l : ℝ} (hl : 0 < l) :
    haarPiece a l f a = l⁻¹ • ∫ y, haarStep ((y - a) / l) • f y := by
  have he (y : ℝ) : haarStep ((y - a) / l) • f y =
      (Ico a (a + l / 2)).indicator f y - (Ico (a + l / 2) (a + l)).indicator f y := by
    simp only [haarStep_apply, indicator, mem_Ico, le_div_iff₀ hl, div_lt_iff₀ hl]
    split_ifs <;> simp <;> grind
  have hi (u v : ℝ) : Integrable ((Ico u v).indicator f) :=
    (integrable_indicator_iff measurableSet_Ico).2
      ((hf.integrableOn_isCompact isCompact_Icc).mono_set Ico_subset_Icc_self)
  simp_rw [he]
  rw [integral_sub (hi _ _) (hi _ _), integral_indicator measurableSet_Ico,
    integral_indicator measurableSet_Ico, haarPiece_def, ite_eq_left]
  exact ⟨le_rfl, by linarith⟩

/-- The cell shift depends on the input only through the matching ordinary grid
projection after undoing the dilation. -/
theorem randomHaarShiftPiece_eq_smul_gridPiece (k : ℝ → ℝ) (hf : LocallyIntegrable f volume)
    (hr : 0 < r) (i : ℤ × ℤ) (ω : ℤ → Fin 2) (x : ℝ) :
    let b := fun m ↦ randomDyadicOffset ω (-m)
    let a := dyadicGridPoint b i.1 i.2
    randomHaarShiftPiece k f r i ω x =
      k ((x - r * a) / ((2 : ℝ) ^ (-i.1) * r)) • gridPiece b i (fun t ↦ f (r * t)) a := by
  intro b a
  have he := haarPiece_comp_add_mul f 0 a ((2 : ℝ) ^ (-i.1)) hr a
  simp only [zero_add, mul_comm r ((2 : ℝ) ^ (-i.1))] at he
  rw [randomHaarShiftPiece_eq_integral k f hr, gridPiece_def, he,
    haarPiece_left_eq_integral_haarStep_smul hf _ (by positivity)]

/-- A generation is the single cell selected by the integer part of the normalized
coordinate, also at the grid points. -/
theorem randomHaarShiftGeneration_eq_randomHaarShiftPiece (hk : Function.support k ⊆ Ico 0 1)
    (f : ℝ → X) (r : ℝ) (j : ℤ) (ω : ℤ → Fin 2) (x : ℝ) :
    randomHaarShiftGeneration k f r j ω x =
      randomHaarShiftPiece k f r
        (-j, ⌊x / ((2 : ℝ) ^ j * r) - randomDyadicOffset ω j / (2 : ℝ) ^ j⌋) ω x := by
  simp only [randomHaarShiftGeneration_def, haarShiftGeneration_eq_haarShiftTerm_floor hk,
    randomHaarShiftPiece_def, neg_neg]

private theorem sum_randomHaarShiftPiece_filter (hk : Function.support k ⊆ Ico 0 1)
    (f : ℝ → X) (r : ℝ) (s : Finset (ℤ × ℤ)) (j : ℤ) (ω : ℤ → Fin 2) (x : ℝ) :
    let n := ⌊x / ((2 : ℝ) ^ j * r) - randomDyadicOffset ω j / (2 : ℝ) ^ j⌋
    (∑ i ∈ s with -i.1 = j, randomHaarShiftPiece k f r i ω x) =
      if (-j, n) ∈ s then randomHaarShiftPiece k f r (-j, n) ω x else 0 := by
  intro n
  rw [← Finset.sum_ite_eq' s (-j, n) (fun i ↦ randomHaarShiftPiece k f r i ω x),
    Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  rintro ⟨m, t⟩ _
  by_cases hm : -m = j
  · subst j
    simp only [neg_neg, ↓reduceIte, Prod.mk.injEq, true_and]
    split_ifs with ht
    · rfl
    have hz : k (x / ((2 : ℝ) ^ (-m) * r) -
        (randomDyadicOffset ω (-m) / (2 : ℝ) ^ (-m) + t)) = 0 := by
      by_contra h
      have hx := hk h
      exact ht (Int.floor_eq_iff.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩).symm
    simp only [randomHaarShiftPiece_def, haarShiftTerm_def, hz, zero_smul]
  · have hm' : m ≠ -j := by omega
    simp [hm, hm']

variable [CompleteSpace X] {p : ℝ≥0∞}

private theorem randomHaarShiftPiece_residual [Fact (1 ≤ p)] (hr : 0 < r)
    (ω : ℤ → Fin 2)
    (u : Lp X p (volume : Measure ℝ)) (hu : ⇑u =ᵐ[volume] fun t ↦ f (r * t))
    (s : Finset (ℤ × ℤ)) (i : ℤ × ℤ) (x : ℝ) :
    let D := gridHaarProjectionFamily ℝ X p (isDyadicOffset_randomDyadicOffset ω)
    let v := u - D.partialSum s u
    randomHaarShiftPiece k (fun y ↦ v (r⁻¹ * y)) r i ω x =
      if i ∈ s then 0 else randomHaarShiftPiece k f r i ω x := by
  intro D v
  have hf : LocallyIntegrable f volume := by
    simpa only [smul_eq_mul, mul_inv_cancel_left₀ hr.ne'] using
      (((Lp.memLp u).locallyIntegrable Fact.out).congr hu).comp_smul (inv_ne_zero hr.ne')
  have hv : LocallyIntegrable (fun y ↦ v (r⁻¹ * y)) volume :=
    ((Lp.memLp v).locallyIntegrable Fact.out).comp_smul (inv_ne_zero hr.ne')
  have hproj : D.component i v = if i ∈ s then 0 else D.component i u := by
    simp only [v, map_sub, D.component_partialSum]
    split <;> simp
  simp only [randomHaarShiftPiece_eq_smul_gridPiece k hv hr,
    randomHaarShiftPiece_eq_smul_gridPiece k hf hr, inv_mul_cancel_left₀ hr.ne']
  have hb := isDyadicOffset_randomDyadicOffset ω
  -- Applying the projection again recovers the pointwise representative from its Lᵖ class.
  have hfix (z : Lp X p (volume : Measure ℝ)) :
      gridPiece (fun m ↦ randomDyadicOffset ω (-m)) i (D.component i z) =
        gridPiece (fun m ↦ randomDyadicOffset ω (-m)) i z := by
    simp only [D, gridHaarProjectionFamily_component]
    rw [gridPiece_congr_ae
      (gridHaarProjection_ae_eq (𝕜 := ℝ) _ i z), hb.gridPiece_gridPiece, ite_eq_left rfl]
  rw [← gridPiece_congr_ae hu, ← hfix v, ← hfix u, hproj]
  split
  · rw [gridPiece_congr_ae (Lp.coeFn_zero X p volume)]
    simp [gridPiece_def, haarPiece_def]
  · rfl

private theorem sum_randomHaarShiftGeneration_residual [Fact (1 ≤ p)]
    (hk : Function.support k ⊆ Ico 0 1) (hr : 0 < r)
    (ω : ℤ → Fin 2)
    (u : Lp X p (volume : Measure ℝ)) (hu : ⇑u =ᵐ[volume] fun t ↦ f (r * t))
    (s : Finset (ℤ × ℤ)) (t : Finset ℤ) (hst : ∀ i ∈ s, -i.1 ∈ t) (x : ℝ) :
    let D := gridHaarProjectionFamily ℝ X p (isDyadicOffset_randomDyadicOffset ω)
    let v := u - D.partialSum s u
    (∑ j ∈ t, randomHaarShiftGeneration k (fun y ↦ v (r⁻¹ * y)) r j ω x) =
      (∑ j ∈ t, randomHaarShiftGeneration k f r j ω x) -
        ∑ i ∈ s, randomHaarShiftPiece k f r i ω x := by
  intro D v
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : ℤ × ℤ ↦ -i.1) hst
    (fun i ↦ randomHaarShiftPiece k f r i ω x), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sum_randomHaarShiftPiece_filter hk, randomHaarShiftGeneration_eq_randomHaarShiftPiece hk,
    randomHaarShiftGeneration_eq_randomHaarShiftPiece hk,
    randomHaarShiftPiece_residual hr ω u hu]
  split <;> simp

variable {d : ℕ} {c : ℕ → ℝ} {A B : ℝ≥0} {g : ℝ → X}
  (hk : ∀ u, k u = ∑ i ∈ Finset.range (2 ^ d), c i * haarStep (2 ^ d * u - i))
  (hc : ∀ i < 2 ^ d, |c i| ≤ 1) (hA : UMD.RandomBound X false p A)
  (hB : UMD.RandomBound X true p B) (hp_top : p ≠ ∞) (hf : MemLp f p volume)
  (hr : 0 < r) (ω : ℤ → Fin 2)
  (hg : ∀ᵐ x ∂volume, Tendsto (fun q : ℤ × ℤ ↦ ∑ j ∈ Finset.Ico q.1 q.2,
    randomHaarShiftGeneration k f r j ω x) (atBot ×ˢ atTop) (𝓝 (g x)))

include hk hc hA hB hp_top hr hg

/-- The error of a finite shift is controlled by the omitted ordinary Haar projections.
Here `u` represents the input in undilated coordinates, and `g` is the almost-everywhere
limit of the scale windows. The bound is uniform in the grid and the depth. -/
theorem eLpNorm_sub_sum_randomHaarShiftPiece_le [Fact (1 ≤ p)]
    (u : Lp X p (volume : Measure ℝ)) (hu : ⇑u =ᵐ[volume] fun t ↦ f (r * t))
    (s : Finset (ℤ × ℤ)) :
    let D := gridHaarProjectionFamily ℝ X p (isDyadicOffset_randomDyadicOffset ω)
    eLpNorm (g - fun x ↦ ∑ i ∈ s, randomHaarShiftPiece k f r i ω x) p volume ≤
      (A * B : ℝ≥0) * eLpNorm (fun y ↦ (u - D.partialSum s u) (r⁻¹ • y)) p volume := by
  intro D
  let v := u - D.partialSum s u
  have hv : MemLp (fun y ↦ v (r⁻¹ * y)) p volume :=
    (Lp.memLp v).comp_continuousLinearEquiv
      (LinearEquiv.smulOfNeZero ℝ ℝ r⁻¹ (inv_ne_zero hr.ne')).toContinuousLinearEquiv
  obtain ⟨w, -, hw, hlim⟩ :=
    exists_memLp_ae_tendsto_sum_randomHaarShiftGeneration hk hc hA hB Fact.out hp_top hv hr ω
  suffices he : (g - fun x ↦ ∑ i ∈ s, randomHaarShiftPiece k f r i ω x) =ᵐ[volume] w by
    rw [eLpNorm_congr_ae he]
    exact hw
  filter_upwards [hg, hlim] with x hx hx'
  refine tendsto_nhds_unique ((hx.sub_const _).congr' ?_) hx'
  filter_upwards [Finset.tendsto_Ico_atBot_prod_atTop.eventually
    (eventually_ge_atTop (s.image fun i ↦ -i.1))] with q hq
  exact (sum_randomHaarShiftGeneration_residual (support_subset_Ico_of_eq_sum_haarStep hk)
    hr ω u hu s _ (fun i hi ↦ hq (Finset.mem_image_of_mem _ hi))
    x).symm

include hf in
/-- **Unconditional convergence of Haar shifts on the line.** For every grid and positive
dilation, the net over arbitrary finite sets of cells converges in `Lᵖ` to the same limit
as the scale windows. Use `exists_tendsto_eLpNorm_ae_tendsto_sum_randomHaarShiftGeneration`
to obtain `g` with its norm bound and both scale-ordered convergence statements. -/
theorem tendsto_eLpNorm_sum_randomHaarShiftPiece_sub (hp : 1 < p) :
    Tendsto (fun s : Finset (ℤ × ℤ) ↦
      eLpNorm ((fun x ↦ ∑ i ∈ s, randomHaarShiftPiece k f r i ω x) - g) p volume)
      atTop (𝓝 0) := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  have hfr : MemLp (fun y ↦ f (r * y)) p volume :=
    hf.comp_continuousLinearEquiv (LinearEquiv.smulOfNeZero ℝ ℝ r hr.ne').toContinuousLinearEquiv
  let u := hfr.toLp _
  have hb := isDyadicOffset_randomDyadicOffset ω
  let D := gridHaarProjectionFamily ℝ X p hb
  have hu : Tendsto (fun s ↦ D.partialSum s u) atTop (𝓝 u) := by
    simp only [ProjectionFamily.partialSum_apply]
    exact ((hB.cubeBound hA).gridHaarProjectionFamily_unconditional hp hp_top hb).hasSum u
  have hv := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hu
  let C := ENNReal.ofReal (|r| ^ ((Module.finrank ℝ ℝ : ℝ) / p.toReal))
  have hC := ENNReal.Tendsto.const_mul (a := (↑(A * B) : ℝ≥0∞) * C) hv
    (Or.inr (by unfold C; finiteness))
  rw [mul_zero] at hC
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC
    (fun _ ↦ zero_le) fun s ↦ ?_
  rw [eLpNorm_sub_comm]
  refine (eLpNorm_sub_sum_randomHaarShiftPiece_le hk hc hA hB hp_top hr ω hg
    u (MemLp.coeFn_toLp hfr) s).trans ?_
  rw [Measure.eLpNorm_comp_inv_smul volume _ hr.ne', eLpNorm_congr_ae (Lp.coeFn_sub _ _),
    eLpNorm_sub_comm, mul_assoc]

end TauCeti
