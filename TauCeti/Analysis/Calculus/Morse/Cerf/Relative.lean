/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Cerf.Persistence
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Cerf genericity relative to the ends of the parameter interval

A continuation between two Morse functions runs along a one-parameter family `f t : E → ℝ` whose
ends are fixed: near `t = 0` and `t = 1` the family is the given pair of Morse functions, so its
critical points there are nondegenerate. Cerf's theorem makes the family generic by subtracting a
polynomial of degree at most three, `f t - cubicPerturbation p`
(`TauCeti.ae_hasBirthDeathCriticalPointsOn_sub_cubicPerturbation`), but this moves the ends as
well. This file proves the relative version: the perturbation can be switched on only in the
interior of the parameter interval, by multiplying it with a cutoff `χ` of the parameter, without
losing genericity on a compact set, and keeping the family unchanged wherever `χ = 0`.

Consider the perturbed families `f t - χ t * cubicPerturbation p`. Where `χ` is identically `1`
near `t`, they are the families of Cerf's theorem, and almost every `p` is good there
(`TauCeti.ae_hasBirthDeathCriticalPointsOn_sub_mul_cubicPerturbation_of_eventuallyEq_one`, through
`TauCeti.HasBirthDeathCriticalPointsOn.congr_of_eventuallyEq`). On the closed set of parameters
where `χ` is not identically `1` nearby, where the factor `χ t` could spoil the transversality in
the parameter direction, we ask instead that `f` itself have only birth–death degeneracies, for
instance because its critical points there are nondegenerate
(`TauCeti.hasBirthDeathCriticalPointsOn_of_isNondegenerateCriticalPoint`). This is an open
condition in `p` (`TauCeti.isOpen_setOf_hasBirthDeathCriticalPointsOn_sub_mul_cubicPerturbation`),
so it survives every small enough perturbation. Together, on a compact set `K`, almost every
coefficient `p` of some neighbourhood of `0` is good on all of `K`
(`TauCeti.exists_mem_nhds_ae_hasBirthDeathCriticalPointsOn_sub_mul_cubicPerturbation`), and in
particular there are good coefficients of arbitrarily small norm
(`TauCeti.exists_norm_lt_hasBirthDeathCriticalPointsOn_sub_mul_cubicPerturbation`).

For a family with only birth–death degeneracies outside a parameter interval `(a, b)`, a smooth
cutoff equal to `1` on `[a, b]` and to `0` outside a larger interval `(a', b')` gives the relative
genericity statement: arbitrarily small perturbations, supported in parameters in `(a', b')`,
leave only birth–death degeneracies on `K`
(`TauCeti.exists_eqOn_zero_and_norm_lt_hasBirthDeathCriticalPointsOn_sub_mul_cubicPerturbation`).
Outside `(a', b')` the perturbed family is `f` itself, so the germs of the family at the ends of
the parameter interval are fixed.

## Main results

* `TauCeti.ae_hasBirthDeathCriticalPointsOn_sub_mul_cubicPerturbation_of_eventuallyEq_one`: where
  the cutoff is locally `1`, almost every cutoff cubic perturbation is good.
* `TauCeti.exists_mem_nhds_ae_hasBirthDeathCriticalPointsOn_sub_mul_cubicPerturbation`: almost
  every small cutoff cubic perturbation is good on a compact set.
* `TauCeti.exists_norm_lt_hasBirthDeathCriticalPointsOn_sub_mul_cubicPerturbation`: there are good
  cutoff cubic perturbations of arbitrarily small norm.
* `TauCeti.exists_eqOn_zero_and_norm_lt_hasBirthDeathCriticalPointsOn_sub_mul_cubicPerturbation`:
  relative genericity with the ends of the parameter interval fixed.

## References

* J. Cerf, *La stratification naturelle des espaces de fonctions différentiables réelles et le
  théorème de la pseudo-isotopie*, Publ. Math. IHÉS **39** (1970), 5–173, Chapter III.
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4 (generic one-parameter families and bifurcations).
-/

public section

open Function MeasureTheory Metric Set Filter
open scoped Topology ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : ℝ → E → ℝ} {χ : ℝ → ℝ} {K : Set (ℝ × E)}

/-- **Where the cutoff is locally `1`, almost every cutoff cubic perturbation leaves only
birth–death degeneracies.** Let `f` be a one-parameter family of functions on a finite-dimensional
real normed space, jointly `C⁴` at every point of a set `W ⊆ ℝ × E`, and `χ` a function of the
parameter equal to `1` near the parameter of every point of `W`. For a Haar measure `ν` on the
coefficients and `ν`-almost every `p`, the family `f t - χ t * cubicPerturbation p` has only
birth–death degeneracies on `W`: near `W` it is the family `f t - cubicPerturbation p` of
`TauCeti.ae_hasBirthDeathCriticalPointsOn_sub_cubicPerturbation`. -/
theorem ae_hasBirthDeathCriticalPointsOn_sub_mul_cubicPerturbation_of_eventuallyEq_one
    [MeasurableSpace (CubicCoefficients E)] [BorelSpace (CubicCoefficients E)]
    (ν : Measure (CubicCoefficients E)) [ν.IsAddHaarMeasure] {W : Set (ℝ × E)}
    (hf : ∀ z ∈ W, ContDiffAt ℝ 4 (uncurry f) z) (hχ : ∀ z ∈ W, χ =ᶠ[𝓝 z.1] 1) :
    ∀ᵐ p ∂ν, HasBirthDeathCriticalPointsOn (fun t y ↦ f t y - χ t * cubicPerturbation p y) W := by
  filter_upwards [ae_hasBirthDeathCriticalPointsOn_sub_cubicPerturbation ν hf] with p hp
  refine hp.congr_of_eventuallyEq fun z hz ↦ ?_
  filter_upwards [(hχ z hz).comp_tendsto continuousAt_fst] with w hw
  simp only [Function.comp_apply, Pi.one_apply] at hw
  simp [uncurry_def, hw]

/-- **Almost every small cutoff cubic perturbation leaves only birth–death degeneracies.** Let `f`
be a one-parameter family of functions on a finite-dimensional real normed space, jointly `C⁴` at
every point of a compact set `K ⊆ ℝ × E`, and `χ` a function of the parameter, `C³` at the
parameters of the points of `K`. Suppose that `f` has only birth–death degeneracies at the points
of `K` whose parameter does not lie in the interior of `{t | χ t = 1}`. Then for a Haar measure
`ν` on the coefficients there is a neighbourhood `U` of `0` such that for `ν`-almost every
`p ∈ U` the family `f t - χ t * cubicPerturbation p` has only birth–death degeneracies on `K`. -/
theorem exists_mem_nhds_ae_hasBirthDeathCriticalPointsOn_sub_mul_cubicPerturbation
    [MeasurableSpace (CubicCoefficients E)] [BorelSpace (CubicCoefficients E)]
    (ν : Measure (CubicCoefficients E)) [ν.IsAddHaarMeasure] (hK : IsCompact K)
    (hf : ∀ z ∈ K, ContDiffAt ℝ 4 (uncurry f) z) (hχ : ∀ z ∈ K, ContDiffAt ℝ 3 χ z.1)
    (h : HasBirthDeathCriticalPointsOn f (K ∩ {z | z.1 ∉ interior {t | χ t = 1}})) :
    ∃ U ∈ 𝓝 (0 : CubicCoefficients E), ∀ᵐ p ∂ν, p ∈ U →
      HasBirthDeathCriticalPointsOn (fun t y ↦ f t y - χ t * cubicPerturbation p y) K := by
  -- Away from the interior of `{χ = 1}`, the unperturbed family is good, and this persists.
  have hK₁ : IsCompact (K ∩ {z | z.1 ∉ interior {t | χ t = 1}}) :=
    hK.inter_right (isOpen_interior.isClosed_compl.preimage continuous_fst)
  refine ⟨_, (isOpen_setOf_hasBirthDeathCriticalPointsOn_sub_mul_cubicPerturbation hK₁
    (fun z hz ↦ (hf z hz.1).of_le (by norm_num)) fun z hz ↦ hχ z hz.1).mem_nhds
    (by simpa using h), ?_⟩
  -- On the interior of `{χ = 1}`, the perturbation is a plain cubic perturbation.
  filter_upwards [ae_hasBirthDeathCriticalPointsOn_sub_mul_cubicPerturbation_of_eventuallyEq_one ν
    (W := K ∩ {z | z.1 ∈ interior {t | χ t = 1}}) (fun z hz ↦ hf z hz.1)
    fun z hz ↦ mem_interior_iff_mem_nhds.1 hz.2] with p hp hpU
  rw [hasBirthDeathCriticalPointsOn_iff] at hp hpU ⊢
  intro z hz
  by_cases hzi : z.1 ∈ interior {t | χ t = 1}
  · exact hp ⟨hz, hzi⟩
  · exact hpU ⟨hz, hzi⟩

/-- **There are good cutoff cubic perturbations of arbitrarily small norm.** Under the hypotheses
of `TauCeti.exists_mem_nhds_ae_hasBirthDeathCriticalPointsOn_sub_mul_cubicPerturbation`, for every
`ε > 0` there is a coefficient `p` of norm less than `ε` for which
`f t - χ t * cubicPerturbation p` has only birth–death degeneracies on `K`. -/
theorem exists_norm_lt_hasBirthDeathCriticalPointsOn_sub_mul_cubicPerturbation (hK : IsCompact K)
    (hf : ∀ z ∈ K, ContDiffAt ℝ 4 (uncurry f) z) (hχ : ∀ z ∈ K, ContDiffAt ℝ 3 χ z.1)
    (h : HasBirthDeathCriticalPointsOn f (K ∩ {z | z.1 ∉ interior {t | χ t = 1}})) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ p : CubicCoefficients E, ‖p‖ < ε ∧
      HasBirthDeathCriticalPointsOn (fun t y ↦ f t y - χ t * cubicPerturbation p y) K := by
  borelize (CubicCoefficients E)
  obtain ⟨U, hU, hae⟩ := exists_mem_nhds_ae_hasBirthDeathCriticalPointsOn_sub_mul_cubicPerturbation
    Measure.addHaar hK hf hχ h
  have hpos : Measure.addHaar (U ∩ ball 0 ε) ≠ 0 :=
    (Measure.measure_pos_of_mem_nhds _ (inter_mem hU (ball_mem_nhds 0 hε))).ne'
  obtain ⟨p, ⟨hpU, hpε⟩, hp⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos
    (ae_restrict_of_ae hae)
  exact ⟨p, mem_ball_zero_iff.1 hpε, hp hpU⟩

/-- **Cerf genericity with the ends of the parameter interval fixed.** Let `f` be a one-parameter
family of functions on a finite-dimensional real normed space, jointly `C⁴` at every point of a
compact set `K ⊆ ℝ × E`, with only birth–death degeneracies at the points of `K` whose parameter
lies outside an interval `(a, b)`, for instance because its critical points there are
nondegenerate. Let `a' < a` and `b < b'`. Then there is a smooth cutoff `χ` with values in
`[0, 1]`, equal to `0` outside `(a', b')` and to `1` on `[a, b]`, and for every `ε > 0` there are
coefficients `p` of norm less than `ε` for which `f t - χ t * cubicPerturbation p` has only
birth–death degeneracies on `K`. For parameters outside `(a', b')` this family is `f t`, so the
germs of the family at the ends are unchanged. -/
theorem exists_eqOn_zero_and_norm_lt_hasBirthDeathCriticalPointsOn_sub_mul_cubicPerturbation
    (hK : IsCompact K) (hf : ∀ z ∈ K, ContDiffAt ℝ 4 (uncurry f) z) {a b a' b' : ℝ}
    (ha : a' < a) (hb : b < b') (h : HasBirthDeathCriticalPointsOn f (K ∩ {z | z.1 ∉ Ioo a b})) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ range χ ⊆ Icc 0 1 ∧ EqOn χ 0 (Ioo a' b')ᶜ ∧ EqOn χ 1 (Icc a b) ∧
      ∀ ε > 0, ∃ p : CubicCoefficients E, ‖p‖ < ε ∧
        HasBirthDeathCriticalPointsOn (fun t y ↦ f t y - χ t * cubicPerturbation p y) K := by
  have hd : Disjoint (Ioo a' b')ᶜ (Icc a b) :=
    disjoint_compl_left_iff_subset.2 (Icc_subset_Ioo ha hb)
  obtain ⟨χ, hχ, hχI, hχ₀, hχ₁⟩ :=
    exists_contDiff_zero_iff_one_iff_of_isClosed (n := ⊤) isOpen_Ioo.isClosed_compl isClosed_Icc hd
  refine ⟨χ, hχ, hχI, fun t ht ↦ (hχ₀ t).1 ht, fun t ht ↦ (hχ₁ t).1 ht, fun ε hε ↦
    exists_norm_lt_hasBirthDeathCriticalPointsOn_sub_mul_cubicPerturbation hK hf
      (fun z _ ↦ (hχ.of_le (by norm_num)).contDiffAt) (h.mono ?_) hε⟩
  -- The interval `(a, b)` lies in the interior of `{χ = 1}`, which contains `[a, b]`.
  refine inter_subset_inter_right _ fun z hz hzab ↦ hz ?_
  rw [← interior_Icc] at hzab
  exact interior_mono (fun t ht ↦ (hχ₁ t).1 ht) hzab

end TauCeti
