/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Topology.Algebra.Module.Complement
import TauCeti.Analysis.Fredholm.VanishingStabilizer
import TauCeti.Analysis.Sobolev.Strip.Stabilizer

/-!
# Stabilizers of bounded support on the pair of pants

A Fredholm operator `D` on the pair of pants `S = ℂ ∖ {0, 1}`, with values in `Lᵖ(S, W)`, need not
be onto. Adjoining a finite-dimensional space `S₁` of sections that complements the range of `D`
makes the stabilized operator `(ξ, σ) ↦ D ξ + σ` onto. To glue the operator of a Floer cylinder
into an end of `D` along a long neck, and to compare the kernels of the glued operators with those
of the pieces, the sections of `S₁` must stay away from the neck, far out on the end.

* **Stabilizers of bounded support.** For `p ≠ ∞`, a Fredholm operator `D` from a Banach space into
  `Lᵖ(S, W)` has a stabilizer `S₁`, a topological complement of its range, whose sections all
  vanish beyond a common height `T` on each of the three ends: where the longitudinal positive end
  coordinate (`TauCeti.Floer.positiveEndCoord`) of some end exceeds `T`. The stabilized operator
  has a bounded linear right inverse
  (`ContinuousLinearMap.IsFredholm.exists_isTopCompl_forall_ae_eq_zero_pairOfPants`). The parts of
  `S` beyond the height `n` on some end decrease to the empty set, since a point of `S` has finite
  end coordinates, so this is an instance of the general
  `ContinuousLinearMap.IsFredholm.exists_isTopCompl_forall_ae_eq_zero_of_antitone`.
* **Gluing Fredholm pieces into an end.** Let `D` be a first-order operator on the pair of pants
  and `D_N` one on the cylinder `ℝ × S¹`, Fredholm from `W^{1,2}` to `L²`, with ends matching at the
  end `q`. Stabilizers `S₁` of `D` of bounded support and `S₂` of `D_N` vanishing for `|s|` large
  (`ContinuousLinearMap.IsFredholm.exists_isTopCompl_forall_ae_eq_zero`) stabilize every operator
  obtained by gluing `D_N` into the end `q` along a long neck, with right inverses bounded
  independently of the neck
  (`TauCeti.Floer.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing_of_isFredholm`,
  from `TauCeti.Floer.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing`). No
  surjectivity of the pieces is assumed.

This is the analogue on the pair of pants of the stabilizers of bounded support over the strip,
`ContinuousLinearMap.IsFredholm.exists_isTopCompl_forall_ae_eq_zero`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 3.1
  (stabilizing a Fredholm operator by a finite-dimensional space complementing its range) and
  Chapter 10 (linear gluing).
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of a pair of pants.
-/

public section

open Set Function Filter MeasureTheory TauCeti.ThricePuncturedSphere
open scoped ENNReal

namespace ContinuousLinearMap

open TauCeti.Floer

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Stabilizers of bounded support on the pair of pants.** For `p ≠ ∞`, a Fredholm operator `D`
from a Banach space into `Lᵖ(S, W)` on the pair of pants `S = ℂ ∖ {0, 1}` has a stabilizer `S₁`
that is a topological complement of the range of `D`, hence finite-dimensional and isomorphic to
the cokernel of `D`, whose sections all vanish beyond a common height `T` on every end `q`, where
the longitudinal positive end coordinate of `q` exceeds `T`. The stabilized operator
`(ξ, σ) ↦ D ξ + σ` has a bounded linear right inverse `Q`. -/
theorem IsFredholm.exists_isTopCompl_forall_ae_eq_zero_pairOfPants
    {D : E →L[ℝ] Lp W p (volume.restrict thricePuncturedSphereReal)} (hD : D.IsFredholm)
    (hp : p ≠ ∞) :
    ∃ S₁ : Submodule ℝ (Lp W p (volume.restrict thricePuncturedSphereReal)),
      S₁.IsTopCompl D.range ∧ FiniteDimensional ℝ S₁ ∧
      (∃ T : ℝ, ∀ η ∈ S₁, ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
        ∀ q, T < (positiveEndCoord q z).1 → η z = 0) ∧
      ∃ Q : Lp W p (volume.restrict thricePuncturedSphereReal) →L[ℝ] E × S₁,
        (D.coprod S₁.subtypeL).comp Q = ContinuousLinearMap.id ℝ _ := by
  -- The parts of `S` beyond the height `n` on some end.
  set s : ℕ → Set (ℝ × ℝ) :=
    fun n ↦ thricePuncturedSphereReal ∩ ⋃ q, {z | (n : ℝ) < (positiveEndCoord q z).1}
  have hs (n : ℕ) : MeasurableSet (s n) :=
    isOpen_thricePuncturedSphereReal.measurableSet.inter (MeasurableSet.iUnion fun q ↦
      measurableSet_lt measurable_const (measurable_positiveEndCoord q).fst)
  have hanti : Antitone s := fun m n hmn ↦ inter_subset_inter_right _ (iUnion_mono fun _ ↦
    ofPred_subset_ofPred.2 fun _ ↦ (Nat.cast_le.2 hmn).trans_lt)
  -- A point of `S` lies below some height on every end.
  have hempty : ⋂ n, s n = ∅ := by
    refine eq_empty_of_forall_notMem fun z hz ↦ ?_
    obtain ⟨b, hb⟩ := (finite_range fun q ↦ (positiveEndCoord q z).1).bddAbove
    obtain ⟨n, hn⟩ := exists_nat_ge b
    obtain ⟨-, hz⟩ := mem_iInter.1 hz n
    obtain ⟨q, hq⟩ := mem_iUnion.1 hz
    exact (lt_irrefl _) ((hn.trans_lt hq).trans_le (hb (mem_range_self q)))
  obtain ⟨S₁, hS, hfin, ⟨n, hn⟩, Q, hQ⟩ :=
    hD.exists_isTopCompl_forall_ae_eq_zero_of_antitone hs hanti hempty hp
  refine ⟨S₁, hS, hfin, ⟨n, fun η hη ↦ ?_⟩, Q, hQ⟩
  filter_upwards [hn η hη, ae_restrict_mem isOpen_thricePuncturedSphereReal.measurableSet] with
    z hz hzS q hq using hz ⟨hzS, mem_iUnion.2 ⟨q, hq⟩⟩

end ContinuousLinearMap

namespace TauCeti.Floer

open StripSobolev

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- **Gluing Fredholm pieces into an end of the pair of pants.** Let `D` be a first-order operator
on the pair of pants `S = ℂ ∖ {0, 1}`, realized from `W^{1,2}_0(S, V)` to `L²(S, W)` through an
essentially bounded coefficient field `M` on the conformal jets of the cylindrical weight, and let
`D_N` be a first-order operator on the cylinder `ℝ × S¹` with an essentially bounded coefficient
field `N`, from `W^{1,2}` to `L²`. Suppose that their ends match at the end `q` of `S`: read along
the positive end chart `φ'_q`, the coefficient field of `D` converges to `G(t)` as `s → +∞`, and
`N(s, t)` converges to `G(t)` as `s → -∞`, uniformly in `t`. Suppose that `D` and `D_N` are
Fredholm.

Then there are finite-dimensional stabilizers `S₁` and `S₂`, topological complements of the ranges
of `D` and `D_N`, and a height `T`, such that the sections of `S₁` vanish beyond `T` on every end
of `S`, those of `S₂` vanish for `s < -T`, and the stabilized operators `(ξ, σ) ↦ D ξ + σ` and
`(ξ, σ) ↦ D_N ξ + σ` have bounded linear right inverses `Q₁` and `Q₂`. With these stabilizers,
for every bound `B` there are `δ > 0`, `R₀` and `C` such that for every `R ≥ R₀` and every
first-order operator `D'` on `S` whose coefficient field `M'` is bounded by `B`, is within `δ` of
`M` where the height `s` on the end `q` is below `R`, and, read along `φ'_q`, is within `δ` of the
translate `N(s - 2R, t)` where `s ≥ R`, almost everywhere, the stabilized operator
`(ξ, σ₁, σ₂) ↦ D' ξ + j_R (σ₁, σ₂)` with the glued stabilizer
`j_R (σ₁, σ₂) = σ₁ + σ₂(· - 2R, ·)` (`TauCeti.ConformalBandChart.endGluedStabilizer`) has a
bounded linear right inverse of norm at most `C`. -/
theorem exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing_of_isFredholm
    (q : Puncture) {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (volume.restrict thricePuncturedSphereReal))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (positiveEndChart q (s, t))).comp
      ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop
        (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    (hD : ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).IsFredholm)
    (hDN : ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).IsFredholm) :
    ∃ (S₁ : Submodule ℝ (Lp W 2 (volume.restrict thricePuncturedSphereReal)))
      (S₂ : Submodule ℝ (Lp W 2 stripMeasure)),
      S₁.IsTopCompl ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
        (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).range ∧
      S₂.IsTopCompl ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).range ∧
      FiniteDimensional ℝ S₁ ∧ FiniteDimensional ℝ S₂ ∧
      ∃ T : ℝ, (∀ σ, ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
          ∀ q', T < (positiveEndCoord q' z).1 → S₁.subtypeL σ z = 0) ∧
        (∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → S₂.subtypeL σ ζ = 0) ∧
      ∃ (Q₁ : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × S₁)
        (Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂),
        (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
          (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
            S₁.subtypeL).comp Q₁ = ContinuousLinearMap.id ℝ _ ∧
        (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod
          S₂.subtypeL).comp Q₂ = ContinuousLinearMap.id ℝ _ ∧
        ∀ B : ℝ, ∃ δ > 0, ∃ R₀ C : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
          MemLp M' ∞ (volume.restrict thricePuncturedSphereReal) →
          (∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal), ‖M' z‖ ≤ B) →
          (∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
            (positiveEndCoord q z).1 < R → ‖M' z - M z‖ ≤ δ) →
          (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
            ‖(M' (positiveEndChart q ζ)).comp
                ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
              N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
          ∃ Q : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
              ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × (S₁ × S₂),
            (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
              (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
                ((positiveEndBandChart q).endGluedStabilizer S₁.subtypeL S₂.subtypeL R)).comp Q =
              ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C := by
  obtain ⟨S₁, hc₁, hS₁, ⟨T₁, hT₁⟩, Q₁, hQ₁⟩ :=
    hD.exists_isTopCompl_forall_ae_eq_zero_pairOfPants ENNReal.ofNat_ne_top
  obtain ⟨S₂, hc₂, hS₂, ⟨T₂, hT₂⟩, Q₂, hQ₂⟩ :=
    hDN.exists_isTopCompl_forall_ae_eq_zero ENNReal.ofNat_ne_top
  have hι₁ (σ : S₁) : ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
      ∀ q', max T₁ T₂ < (positiveEndCoord q' z).1 → S₁.subtypeL σ z = 0 := by
    filter_upwards [hT₁ σ σ.property] with z hz q' hq' using
      hz q' ((le_max_left T₁ T₂).trans_lt hq')
  have hι₂ := ae_subtypeL_eq_zero_of_lt_neg hT₂ (le_max_right T₁ T₂)
  exact ⟨S₁, S₂, hc₁, hc₂, hS₁, hS₂, max T₁ T₂, hι₁, hι₂, Q₁, Q₂, hQ₁, hQ₂,
    exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing q hM hN hMG hNG hι₂ hQ₁ hQ₂⟩

end TauCeti.Floer
