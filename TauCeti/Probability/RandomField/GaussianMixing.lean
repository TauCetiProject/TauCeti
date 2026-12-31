/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomField.Stationary
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.Dynamics.Ergodic.Action.Mixing.AsymptoticIndependence
import TauCeti.MeasureTheory.Constructions.BorelSpace.NullFrontier
import TauCeti.MeasureTheory.Constructions.Cylinder.SetSemiring
import TauCeti.MeasureTheory.MeasurableSpace.Pi.EventuallyEq
import TauCeti.Probability.Distributions.Gaussian.Continuity
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.RandomField.GaussianField.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Mixing of stationary Gaussian fields

A strictly stationary Gaussian field `Y` on an additive commutative group whose stationary
covariance tends to `0` is mixing: for events `A` and `B` of the product σ-algebra on paths,
`P(Y ∈ A, Y(· + h) ∈ B)` tends to `P(Y ∈ A) P(Y ∈ B)` (Maruyama's theorem).

## Main results

* `TauCeti.IsStrictlyStationary.tendsto_measureReal_inter_of_isGaussianProcess`: the theorem along
  any filter `l` on the group, if every translate `h ↦ C(h + u)` of the stationary covariance `C`
  tends to `0` along `l`; the event `Y ∈ A` may be replaced by any event of the probability space.
* `TauCeti.mixing_of_isGaussianProcess`: the theorem along the filter `cocompact G` of a
  topological group, if `C` tends to `0` at infinity.

Convergence of means and covariances gives weak convergence of finite-dimensional Gaussian laws,
also when they are degenerate, and hence convergence of the probabilities of boxes whose sides have
boundaries of probability `0`. Such boxes form a π-system that generates the product σ-algebra.

## References

* G. Maruyama, *The harmonic analysis of stationary stochastic processes*, Mem. Fac. Sci. Kyushu
  Univ. A 4 (1949), 45-106.
* R. J. Adler, *The Geometry of Random Fields*, Wiley, 1981.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace TauCeti

/-! ### Boxes with null boundary -/

/-- The measurable sets of real numbers whose boundary is a null set. -/
private abbrev nullFrontierSets (μ : Measure ℝ) : Set (Set ℝ) :=
  {s | MeasurableSet s ∧ μ (frontier s) = 0}

private theorem isPiSystem_nullFrontierSets (μ : Measure ℝ) : IsPiSystem (nullFrontierSets μ) :=
  fun _ hs _ ht _ ↦ ⟨hs.1.inter ht.1, null_frontier_inter hs.2 ht.2⟩

/-! ### Convergence of box probabilities -/

/-- If the means and covariances of finite Gaussian families `Z a` converge along `l` to those of
the Gaussian family `W`, then the probability that `Z a` lies in a box converges to that for `W`,
provided the boundary of each side is a null set for the corresponding `W i`. -/
private theorem tendsto_measureReal_box {α ι Ω Ω' : Type*} [Finite ι] [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {l : Filter α}
    {Z : α → ι → Ω → ℝ} {W : ι → Ω' → ℝ} (hZ : ∀ a, IsGaussianProcess (Z a) P)
    (hW : IsGaussianProcess W P')
    (hm : ∀ i, Tendsto (fun a ↦ P[Z a i]) l (𝓝 P'[W i]))
    (hc : ∀ i j, Tendsto (fun a ↦ cov[Z a i, Z a j; P]) l (𝓝 cov[W i, W j; P']))
    {s : ι → Set ℝ} (hs : ∀ i, s i ∈ nullFrontierSets (P'.map (W i))) :
    Tendsto (fun a ↦ P.real {ω | ∀ i, Z a i ω ∈ s i}) l (𝓝 (P'.real {ω | ∀ i, W i ω ∈ s i})) := by
  classical
  have := Fintype.ofFinite ι
  have := hW.isProbabilityMeasure
  have hE : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := by fun_prop
  have hZm (a : α) : AEMeasurable (fun ω ↦ WithLp.toLp 2 fun i ↦ Z a i ω) P :=
    hE.comp_aemeasurable (.of_eval (hZ a).aemeasurable)
  have hWm : AEMeasurable (fun ω ↦ WithLp.toLp 2 fun i ↦ W i ω) P' :=
    hE.comp_aemeasurable (.of_eval hW.aemeasurable)
  let S : Set (EuclideanSpace ℝ ι) := {x | ∀ i, x i ∈ s i}
  have hS : MeasurableSet S := by
    simp only [S, ofPred_forall]
    exact .iInter fun i ↦ (hs i).1.preimage (by fun_prop)
  -- The laws are the Gaussian laws with the given means and covariance matrices.
  have hZG (a : α) := (hZ a).map_toLp_eq_multivariateGaussian id
  have hWG := hW.map_toLp_eq_multivariateGaussian id
  simp only [id_eq] at hZG hWG
  have hpsd (a : α) : (Matrix.of fun i j ↦ cov[Z a i, Z a j; P]).PosSemidef :=
    have := (hZ a).isProbabilityMeasure
    (hZ a).isSecondOrderField.posSemidef_covariance
  have hlim := (TauCeti.Probability.continuous_multivariateGaussian.tendsto
    (WithLp.toLp 2 fun i ↦ P'[W i], ⟨_, hW.isSecondOrderField.posSemidef_covariance⟩)).comp
    (Tendsto.prodMk_nhds (((PiLp.continuous_toLp 2 fun _ : ι ↦ ℝ).tendsto _).comp
      (tendsto_pi_nhds.2 hm)) (tendsto_subtype_rng (f := fun a ↦ ⟨_, hpsd a⟩).2
        (tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ hc i j)))
  have key := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' (E := S) hlim ?_)
  · simp only [Function.comp_def, Measure.coe_toProbabilityMeasure, ← hZG, ← hWG] at key
    convert key using 2
    · exact (map_measureReal_apply_of_aemeasurable (hZm _) hS).symm
    · exact (map_measureReal_apply_of_aemeasurable hWm hS).symm
  · simp only [Measure.coe_toProbabilityMeasure, ← hWG, S, ofPred_forall]
    refine measure_frontier_iInter_eq_zero fun i ↦ measure_mono_null
      ((by fun_prop : Continuous fun x : EuclideanSpace ℝ ι ↦ x i).frontier_preimage_subset
        (s i)) ?_
    have h := (hs i).2
    rw [Measure.map_apply_of_aemeasurable (hW.aemeasurable i) isClosed_frontier.measurableSet] at h
    exact (Measure.map_apply_of_aemeasurable hWm
      (isClosed_frontier.measurableSet.preimage (by fun_prop))).trans h

/-! ### Mixing -/

/-- Two independent copies of a Gaussian field, restricted to `I` and to `J`, form a Gaussian
process. -/
private theorem isGaussianProcess_sumElim_prod {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : T → Ω → ℝ} (hY : IsGaussianProcess Y P) (I J : Finset T) :
    IsGaussianProcess (Sum.elim (fun (i : I) (p : Ω × Ω) ↦ Y i p.1) fun (j : J) p ↦ Y j p.2)
      (P.prod P) :=
  have := hY.isProbabilityMeasure
  IndepFun.isGaussianProcess
    ((hY.comp_right ((↑) : I → T)).comp_hasLaw measurePreserving_fst.hasLaw)
    ((hY.comp_right ((↑) : J → T)).comp_hasLaw measurePreserving_snd.hasLaw)
    (indepFun_prod₀ (.of_eval fun _ ↦ hY.aemeasurable _) (.of_eval fun _ ↦ hY.aemeasurable _))

variable {Ω G : Type*} [MeasurableSpace Ω] [AddCommGroup G] {P : Measure Ω} {Y : G → Ω → ℝ}

/-- Mixing on boxes with null boundary. -/
private theorem tendsto_measureReal_pi_inter {l : Filter G} (hY : IsGaussianProcess Y P)
    (hYs : IsStrictlyStationary Y P)
    (hC : ∀ u, Tendsto (fun h ↦ stationaryCov Y P (h + u)) l (𝓝 0)) (I J : Finset G)
    {s t : G → Set ℝ} (hs : ∀ i ∈ I, s i ∈ nullFrontierSets (P.map (Y i)))
    (ht : ∀ i ∈ J, t i ∈ nullFrontierSets (P.map (Y i))) :
    Tendsto (fun h ↦ P.real {ω | (∀ i ∈ I, Y i ω ∈ s i) ∧ ∀ j ∈ J, Y (j + h) ω ∈ t j}) l
      (𝓝 (P.real {ω | ∀ i ∈ I, Y i ω ∈ s i} * P.real {ω | ∀ j ∈ J, Y j ω ∈ t j})) := by
  have := hY.isProbabilityMeasure
  have h2 := hYs.isSecondOrderStationary hY.isSecondOrderField
  have hL (i : G) : MemLp (Y i) 2 P := (hY.hasGaussianLaw_eval i).memLp_two
  have hZ (h : G) : IsGaussianProcess (Sum.elim (fun i : I ↦ Y i) fun j : J ↦ Y (j + h)) P := by
    convert hY.comp_right (Sum.elim (fun i : I ↦ (i : G)) fun j : J ↦ (j : G) + h) using 1
    ext (_ | _) <;> rfl
  -- The limit is a pair of two independent copies of the field.
  have key := tendsto_measureReal_box (l := l) hZ (isGaussianProcess_sumElim_prod hY I J)
    (s := Sum.elim (fun i ↦ s i) fun j ↦ t j) ?_ ?_ ?_
  · simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Subtype.forall] at key
    convert key using 2
    rw [← measureReal_prod_prod]
    rfl
  · rintro (i | j)
    · simp only [Sum.elim_inl]
      rw [integral_fun_fst, probReal_univ, one_smul]
      exact tendsto_const_nhds
    · simp only [Sum.elim_inr, h2.integral_eq (j + _) j]
      rw [integral_fun_snd, probReal_univ, one_smul]
      exact tendsto_const_nhds
  · -- The cross-covariances tend to `0`, and those of each block do not depend on `h`.
    have hcross (i j : G) : Tendsto (fun h ↦ cov[Y i, Y (j + h); P]) l (𝓝 0) := by
      refine (hC (j - i)).congr fun h ↦ ?_
      rw [covariance_comm, h2.covariance_eq]
      congr 1
      abel
    rintro (i | j) (i' | j')
    · simp only [Sum.elim_inl]
      rw [measurePreserving_fst.hasLaw.covariance_fun_comp (hL _).aemeasurable (hL _).aemeasurable]
      exact tendsto_const_nhds
    · simp only [Sum.elim_inl, Sum.elim_inr]
      rw [covariance_fst_snd_prod (hL _) (hL _)]
      exact hcross i j'
    · simp only [Sum.elim_inl, Sum.elim_inr]
      rw [covariance_comm, covariance_fst_snd_prod (hL _) (hL _)]
      simpa only [covariance_comm] using hcross i' j
    · simp only [Sum.elim_inr, h2.covariance_add_add]
      rw [measurePreserving_snd.hasLaw.covariance_fun_comp (hL _).aemeasurable (hL _).aemeasurable]
      exact tendsto_const_nhds
  · rintro (i | j)
    · simp only [Sum.elim_inl]
      rw [((hasLaw_map (hL i).aemeasurable).fun_comp measurePreserving_fst.hasLaw).map_eq]
      exact hs i i.property
    · simp only [Sum.elim_inr]
      rw [((hasLaw_map (hL j).aemeasurable).fun_comp measurePreserving_snd.hasLaw).map_eq]
      exact ht j j.property

/-- The action of a group on the real-valued functions on it by translation of the argument. -/
private abbrev translationVAdd (G : Type*) [AddCommGroup G] : VAdd G (G → ℝ) :=
  ⟨fun h f t ↦ f (t + h)⟩

attribute [local instance] translationVAdd

/-- The translations of the paths are mixing for the law of `Y`. -/
private theorem addMixingAlong_map {l : Filter G} (hY : IsGaussianProcess Y P)
    (hYp : AEMeasurable (fun ω t ↦ Y t ω) P) (hYs : IsStrictlyStationary Y P)
    (hC : ∀ u, Tendsto (fun h ↦ stationaryCov Y P (h + u)) l (𝓝 0)) :
    AddMixingAlong G (G → ℝ) (P.map fun ω t ↦ Y t ω) l := by
  have := hY.isProbabilityMeasure
  have : MeasurableConstVAdd G (G → ℝ) :=
    ⟨fun h ↦ .of_eval fun t ↦ measurable_pi_apply (t + h)⟩
  have : VAddInvariantMeasure G (G → ℝ) (P.map fun ω t ↦ Y t ω) := ⟨fun h S hS ↦ by
    have hm := measurable_const_vadd (α := G → ℝ) h
    rw [← Measure.map_apply hm hS, AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hYp]
    exact congrArg (· S) ((isStrictlyStationary_iff_map_add hYp).1 hYs h)⟩
  refine .of_isPiSystem
    (MeasureTheory.generateFrom_squareCylinders_of_generateFrom
      (C := fun t ↦ nullFrontierSets (P.map (Y t)))
      (fun t ↦ BorelSpace.measurable_eq.trans (borel_eq_generateFrom_measure_frontier_eq_zero _))
      fun t ↦ ⟨univ, by simp⟩).symm
    (isPiSystem_squareCylinders (fun t ↦ isPiSystem_nullFrontierSets _) fun t ↦ by simp) ?_
  rintro _ ⟨I, s, hs, rfl⟩ _ ⟨J, t, ht, rfl⟩
  have hsm : MeasurableSet ((I : Set G).pi s) :=
    .pi I.countable_toSet fun i _ ↦ (hs i trivial).1
  have htm : MeasurableSet ((J : Set G).pi t) :=
    .pi J.countable_toSet fun i _ ↦ (ht i trivial).1
  simp_rw [map_measureReal_apply_of_aemeasurable hYp hsm,
    map_measureReal_apply_of_aemeasurable hYp htm,
    map_measureReal_apply_of_aemeasurable hYp (hsm.inter (htm.preimage (measurable_const_vadd _)))]
  exact tendsto_measureReal_pi_inter hY hYs hC I J (fun i _ ↦ hs i trivial) fun i _ ↦ ht i trivial

/-- **Mixing of stationary Gaussian fields along a filter.** Let `Y` be a strictly stationary
Gaussian field on an additive commutative group with stationary covariance `C`, and let `l` be a
filter on the group along which every translate `h ↦ C(h + u)` tends to `0`. Then for every event
`F`, which need not be determined by `Y`, and every event `B` of the product σ-algebra on paths,
`P(F, Y(· + h) ∈ B)` tends to `P(F) P(Y ∈ B)` along `l`. -/
theorem IsStrictlyStationary.tendsto_measureReal_inter_of_isGaussianProcess {l : Filter G}
    (hYs : IsStrictlyStationary Y P) (hY : IsGaussianProcess Y P)
    (hC : ∀ u, Tendsto (fun h ↦ stationaryCov Y P (h + u)) l (𝓝 0)) (F : Set Ω)
    {B : Set (G → ℝ)} (hB : MeasurableSet B) :
    Tendsto (fun h ↦ P.real (F ∩ {ω | (fun t ↦ Y (t + h) ω) ∈ B})) l
      (𝓝 (P.real F * P.real {ω | (fun t ↦ Y t ω) ∈ B})) := by
  -- Pass to a modification with measurable coordinates.
  let Z (t : G) : Ω → ℝ := (hY.aemeasurable t).mk
  have hYZ (t : G) : Y t =ᵐ[P] Z t := (hY.aemeasurable t).ae_eq_mk
  have hZs : IsStrictlyStationary Z P := isStrictlyStationary_iff.2 fun I h ↦ by
    have hc (k : G) : P.map (fun ω (t : I) ↦ Z ((t : G) + k) ω) =
        P.map fun ω (t : I) ↦ Y ((t : G) + k) ω := by
      refine Measure.map_congr ?_
      filter_upwards [ae_all_iff.2 fun t : I ↦ hYZ (t + k)] with ω hω
      exact funext fun t ↦ (hω t).symm
    have h0 := hc 0
    simp only [add_zero] at h0
    rw [hc, h0, isStrictlyStationary_iff.1 hYs I h]
  have hCZ (h : G) : stationaryCov Z P h = stationaryCov Y P h := by
    rw [stationaryCov_def, stationaryCov_def, covariance_congr_ae (hYZ h) (hYZ 0)]
  -- The events for `Y` and for `Z` agree almost surely, as `B` depends on countably many points.
  have hae {U V : G → Ω → ℝ} (h : ∀ t, U t =ᵐ[P] V t) :
      {ω | (fun t ↦ U t ω) ∈ B} =ᵐ[P] {ω | (fun t ↦ V t ω) ∈ B} := by
    refine eventuallyEqSet_iff.2 ?_
    filter_upwards [hB.mem.comp_eventuallyEq_of_forall (f := fun ω t ↦ U t ω)
      (f' := fun ω t ↦ V t ω) h] with ω hω
    exact iff_of_eq hω
  have hZm : Measurable fun ω t ↦ Z t ω := .of_eval fun t ↦ (hY.aemeasurable t).measurable_mk
  have := hY.isProbabilityMeasure
  have key := (addMixingAlong_map (hY.congr hYZ) hZm.aemeasurable hZs
    (by simpa only [hCZ] using hC)).tendsto_measureReal_inter (hasLaw_map hZm.aemeasurable) F hB
  rw [map_measureReal_apply hZm hB] at key
  rw [measureReal_congr (hae hYZ)]
  -- By definition of the action, `h` moves the path of `Z` to its translate by `h`.
  exact key.congr fun h ↦
    measureReal_congr (ae_eq_set_inter .rfl (hae fun t ↦ hYZ (t + h)).symm)

/-- **Mixing of stationary Gaussian fields** (Maruyama): a strictly stationary Gaussian field on a
topological additive commutative group whose stationary covariance tends to `0` at infinity is
mixing: for sets `A` and `B` of paths, with `B` in the product σ-algebra, `P(Y ∈ A, Y(· + h) ∈ B)`
tends to `P(Y ∈ A) P(Y ∈ B)` as `h` leaves the compact sets. On a compact group the filter
`cocompact` is trivial and the statement is vacuous. -/
theorem mixing_of_isGaussianProcess [TopologicalSpace G] [SeparatelyContinuousAdd G]
    (hY : IsGaussianProcess Y P) (hYs : IsStrictlyStationary Y P)
    (hC : Tendsto (stationaryCov Y P) (cocompact G) (𝓝 0)) (A : Set (G → ℝ)) {B : Set (G → ℝ)}
    (hB : MeasurableSet B) :
    Tendsto (fun h ↦ P.real {ω | (fun t ↦ Y t ω) ∈ A ∧ (fun t ↦ Y (t + h) ω) ∈ B})
      (cocompact G)
      (𝓝 (P.real {ω | (fun t ↦ Y t ω) ∈ A} * P.real {ω | (fun t ↦ Y t ω) ∈ B})) :=
  hYs.tendsto_measureReal_inter_of_isGaussianProcess hY
    (fun u ↦ hC.comp (Homeomorph.addRight u).isClosedEmbedding.tendsto_cocompact) _ hB

end TauCeti
