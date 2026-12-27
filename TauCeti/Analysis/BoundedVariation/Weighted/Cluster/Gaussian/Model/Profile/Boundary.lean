/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.Profile.Moment
public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Profile
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.MeasureMap.Diffeomorph
import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.Transport
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Probability.Distributions.Gaussian.NullSets
import TauCeti.Probability.Distributions.Gaussian.Projection

/-!
# Boundary behaviour of the Gaussian model profile

The model profile `I_m` (`TauCeti.modelProfile`) lives on the open simplex. This file extends it to
the closed simplex: the extension `TauCeti.closedModelProfile` has at a vector `v` the value of the
model profile of the positive entries of `v`, so that a face of the simplex carries the model
profile of fewer cells. The extension is continuous on the closed simplex, agrees with `I_m`
on the open simplex, and, for `q ≤ dim E + 1`, bounds the Gaussian isoperimetric profile of `q`
cells in `E` from above on the whole closed simplex.

## Main statements

* `TauCeti.closedModelProfile_eq_modelProfile_comp`: the face identity `I_m(v) = I_m(v_J)`, for
  `v` positive exactly on `J`, with `J` enumerated in any order;
* `TauCeti.closedModelProfile_eq_modelProfile`: on the open simplex the extension is `I_m`;
* `TauCeti.continuousOn_closedModelProfile`: the extension is continuous on the closed simplex;
* `TauCeti.isoperimetricProfile_le_closedModelProfile`: for `q ≤ dim E + 1`, the Gaussian
  isoperimetric profile is at most the extension on the closed simplex.

## Implementation notes

The continuity is proved by a compactness argument. Let `g` be a standard Gaussian vector in `ℝ^q`.
For a vector `u` of weights in `[0, 1]`, one of which is `1`, let `C_i(u)` be the event that
`u_i e^{g_i}` is larger than every other `u_j e^{g_j}`. For positive `u` this is the event that the
projection of `g` to the tangent space lies in the model cell `x + Ω^m_i`, with apex `x` the
projection of `−log u`; for `u` supported on `J` it only involves the coordinates in `J`, and is
the event of the `|J|`-cell model. By dominated convergence the probabilities `P(C_i(u))` and the
moments `E[g_i 1_{C_i(u)}]` are continuous in `u`, also at weights with zero entries. The first
give a continuous map of the compact set of weights onto the closed simplex, and by
`TauCeti.modelProfile_modelMeasureMap_eq_sum_setIntegral` the sum of the second is `√2` times the
value of the extension there. A continuous map from a compact space onto a Hausdorff space is a
quotient map, so the extension is continuous.

## References

* E. Milman, J. Neeman, *The Gaussian double-bubble and multi-bubble conjectures*,
  Ann. of Math. (2022), Lemma 2.3.
-/

public section

noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory Module
open scoped Topology RealInnerProductSpace

namespace TauCeti

variable {q k : ℕ}

/-! ### The extension and the face identity -/

/-- The **continuous extension of the model profile to the closed simplex**: the model profile of
the positive entries of `v`, listed in increasing order of their labels. On the open simplex it is
`TauCeti.modelProfile` (`TauCeti.closedModelProfile_eq_modelProfile`), on the closed simplex it is
continuous (`TauCeti.continuousOn_closedModelProfile`), and off the closed simplex its value has no
meaning. -/
def closedModelProfile (q : ℕ) (v : EuclideanSpace ℝ (Fin q)) : ℝ :=
  modelProfile (Finset.univ.filter fun i => 0 < v i).card
    (WithLp.toLp 2 fun a => v ((Finset.univ.filter fun i => 0 < v i).orderEmbOfFin rfl a))

/-- Unfolding `TauCeti.closedModelProfile`. -/
theorem closedModelProfile_def (q : ℕ) (v : EuclideanSpace ℝ (Fin q)) :
    closedModelProfile q v = modelProfile (Finset.univ.filter fun i => 0 < v i).card
      (WithLp.toLp 2 fun a => v ((Finset.univ.filter fun i => 0 < v i).orderEmbOfFin rfl a)) :=
  (rfl)

/-- **The face identity.** If `f` enumerates without repetition the labels at which `v` is
positive, then the extended model profile at `v` is the model profile at the vector `v ∘ f` of the
positive entries of `v`. -/
theorem closedModelProfile_eq_modelProfile_comp {v : EuclideanSpace ℝ (Fin q)} {f : Fin k → Fin q}
    (hf : Injective f) (h : ∀ i, 0 < v i ↔ i ∈ range f) :
    closedModelProfile q v = modelProfile k (WithLp.toLp 2 fun a => v (f a)) := by
  rw [closedModelProfile_def]
  set J := Finset.univ.filter fun i => 0 < v i with hJ
  have hJf : J = Finset.univ.map ⟨f, hf⟩ := by
    ext i
    simp [hJ, h i]
  have hk : J.card = k := by rw [hJf, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hJv (i : Fin q) (hi : i ∈ J) : 0 < v i := by simpa [hJ] using hi
  have hmem (a : Fin J.card) : J.orderEmbOfFin rfl a ∈ range f :=
    (h _).1 (hJv _ (J.orderEmbOfFin_mem rfl a))
  clear_value J
  subst hk
  choose σ hσ using hmem
  have hσi : Injective σ := fun a b hab =>
    (J.orderEmbOfFin rfl).injective (by rw [← hσ a, ← hσ b, hab])
  let τ : Equiv.Perm (Fin J.card) := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσi)
  rw [← τ.modelProfile_comp_perm (v := fun a => v (f a))]
  congr 2
  funext a
  exact congrArg v (hσ a).symm

/-- On the open simplex, the extended model profile is the model profile. -/
theorem closedModelProfile_eq_modelProfile {v : EuclideanSpace ℝ (Fin q)} (hv : ∀ i, 0 < v i) :
    closedModelProfile q v = modelProfile q v :=
  closedModelProfile_eq_modelProfile_comp (f := id) injective_id fun i => by simp [hv i]

/-- **Labels at which `v` is not positive can be dropped**: for every injective `f` whose range
contains the labels at which `v` is positive, the extended model profiles at `v` and at `v ∘ f`
agree. This is the face identity for the closed face of the labels in the range of `f`. -/
theorem closedModelProfile_comp {v : EuclideanSpace ℝ (Fin q)} {f : Fin k → Fin q}
    (hf : Injective f) (h : ∀ i, i ∉ range f → v i ≤ 0) :
    closedModelProfile k (WithLp.toLp 2 fun a => v (f a)) = closedModelProfile q v := by
  let J := Finset.univ.filter fun a => 0 < v (f a)
  have hJ : range (J.orderEmbOfFin rfl) = {a | 0 < v (f a)} := by simp [J]
  rw [closedModelProfile_eq_modelProfile_comp (v := WithLp.toLp 2 fun a => v (f a))
      (J.orderEmbOfFin rfl).injective fun i => by simp [hJ],
    closedModelProfile_eq_modelProfile_comp (hf.comp (J.orderEmbOfFin rfl).injective) fun i => ?_]
  · simp only [comp_apply]
  · rw [range_comp, hJ]
    refine ⟨fun hi => ?_, fun ⟨_, ha, hai⟩ => hai ▸ ha⟩
    obtain ⟨a, rfl⟩ := not_imp_comm.1 (h i) (not_le.2 hi)
    exact ⟨a, hi, rfl⟩

/-- **Permutation invariance of the extended model profile.** -/
@[simp]
theorem _root_.Equiv.Perm.closedModelProfile_comp_perm (σ : Equiv.Perm (Fin q)) (v : Fin q → ℝ) :
    closedModelProfile q (WithLp.toLp 2 (v ∘ σ)) = closedModelProfile q (WithLp.toLp 2 v) := by
  rw [← closedModelProfile_comp (v := WithLp.toLp 2 v) σ.injective fun i hi =>
    (hi (σ.surjective i)).elim]
  simp only [comp_def]

/-- The extended model profile vanishes at the vertices of the simplex. -/
@[simp]
theorem closedModelProfile_single (i : Fin q) :
    closedModelProfile q (EuclideanSpace.single i 1) = 0 := by
  rw [closedModelProfile_eq_modelProfile_comp (k := 1) (f := fun _ => i)
    (fun _ _ _ => Subsingleton.elim _ _) fun j => by
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simp [hj]]
  exact modelProfile_eq_zero_of_le_one le_rfl _

/-- The extended model profile is nonnegative. -/
theorem closedModelProfile_nonneg (v : EuclideanSpace ℝ (Fin q)) : 0 ≤ closedModelProfile q v := by
  rw [closedModelProfile_def]
  set k := (Finset.univ.filter fun i => 0 < v i).card
  set w : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 _
  by_cases hw : (∀ i, 0 < w i) ∧ ∑ i, w i = 1
  · rcases le_or_gt k 1 with hk | hk
    · exact (modelProfile_eq_zero_of_le_one hk w).ge
    · exact (modelProfile_pos hk hw.1 hw.2).le
  · exact (modelProfile_eq_zero hw).ge

/-- The labels at which a nonnegative vector is positive, enumerated without repetition. -/
private theorem exists_enum_pos {v : Fin q → ℝ} (hv : ∀ i, 0 ≤ v i) :
    ∃ (k : ℕ) (f : Fin k → Fin q), Injective f ∧ (∀ i, 0 < v i ↔ i ∈ range f) ∧
      ∀ i, i ∉ range f → v i = 0 := by
  let J := Finset.univ.filter fun i => 0 < v i
  have h (i : Fin q) : 0 < v i ↔ i ∈ range (J.orderEmbOfFin rfl) := by simp [J]
  exact ⟨J.card, J.orderEmbOfFin rfl, (J.orderEmbOfFin rfl).injective, h, fun i hi =>
    le_antisymm (not_lt.1 (mt (h i).1 hi)) (hv i)⟩

/-! ### Weighted maxima of a Gaussian vector -/

/-- The standard Gaussian measure on `ℝ^q`, as a product measure. -/
private abbrev gaussianPi (q : ℕ) : Measure (Fin q → ℝ) := Measure.pi fun _ => gaussianReal 0 1

/-- The event that `u_i e^{g_i}` is larger than every other `u_j e^{g_j}`. -/
private def weightCell (u : Fin q → ℝ) (i : Fin q) : Set (Fin q → ℝ) :=
  {g | ∀ j, j ≠ i → u j * Real.exp (g j) < u i * Real.exp (g i)}

private theorem measurableSet_weightCell (u : Fin q → ℝ) (i : Fin q) :
    MeasurableSet (weightCell u i) := by
  simp only [weightCell, ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt (by fun_prop) (by fun_prop)

/-- The projection of a vector of `ℝ^q` to the tangent space of the simplex. -/
private def tangentProj (q : ℕ) (g : Fin q → ℝ) : simplexTangent (Fin q) :=
  (simplexTangent (Fin q)).orthogonalProjectionOnto (WithLp.toLp 2 g)

private theorem tangentProj_eq_comp (q : ℕ) :
    tangentProj q = (simplexTangent (Fin q)).orthogonalProjectionOnto ∘ WithLp.toLp 2 := rfl

private theorem measurable_tangentProj : Measurable (tangentProj q) := by
  rw [tangentProj_eq_comp]
  exact (simplexTangent (Fin q)).orthogonalProjectionOnto.continuous.measurable.comp
    (WithLp.measurable_toLp 2 _)

private theorem map_tangentProj :
    (gaussianPi q).map (tangentProj q) = stdGaussian (simplexTangent (Fin q)) := by
  rw [← (simplexTangent (Fin q)).map_orthogonalProjectionOnto_stdGaussian,
    ← map_pi_eq_stdGaussian, Measure.map_map
      (simplexTangent (Fin q)).orthogonalProjectionOnto.continuous.measurable
      (WithLp.measurable_toLp 2 _), tangentProj_eq_comp]

private theorem tangentProj_sub (g : Fin q → ℝ) (i j : Fin q) :
    (tangentProj q g).val j - (tangentProj q g).val i = g j - g i := by
  rw [← inner_modelCellNormal, tangentProj,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, coe_modelCellNormal, inner_sub_right]
  simp [EuclideanSpace.inner_single_right]

private theorem sub_tangentProj (g : Fin q → ℝ) (i : Fin q) :
    g i - (tangentProj q g).val i = (q : ℝ)⁻¹ * ∑ j, g j := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos i).ne'
  have h : ∑ j, (g j - (tangentProj q g).val j) = q * (g i - (tangentProj q g).val i) := by
    rw [Finset.sum_congr rfl fun j _ =>
      show g j - (tangentProj q g).val j = g i - (tangentProj q g).val i by
        linarith [tangentProj_sub g i j]]
    simp [mul_sub]
  rw [Finset.sum_sub_distrib, mem_simplexTangent.1 (tangentProj q g).property, sub_zero] at h
  rw [h, inv_mul_cancel_left₀ hq]

/-- Two different coordinates of a Gaussian vector almost surely do not differ by a given
constant. -/
private theorem ae_sub_ne {i j : Fin q} (hij : j ≠ i) (c : ℝ) :
    ∀ᵐ g ∂gaussianPi q, g j - g i ≠ c := by
  have h : ∀ᵐ z ∂stdGaussian (simplexTangent (Fin q)), z.val j - z.val i ≠ c := by
    have hvol : ∀ᵐ z ∂(volume : Measure (simplexTangent (Fin q))), z.val j - z.val i ≠ c := by
      rw [ae_iff]
      simpa only [← inner_modelCellNormal, ne_eq, not_not] using
        Measure.addHaar_setOf_inner_eq volume (modelCellNormal_ne_zero hij) c
    exact Probability.stdGaussian_absolutelyContinuous_volume.ae_le hvol
  rw [← map_tangentProj] at h
  filter_upwards [ae_of_ae_map measurable_tangentProj.aemeasurable h] with g hg
  rwa [tangentProj_sub] at hg

/-- Integrals over the cells of a weighted maximum depend continuously on the weights, at every
vector of weights with a positive entry. -/
private theorem continuousAt_setIntegral_weightCell {F : (Fin q → ℝ) → ℝ}
    (hF : Integrable F (gaussianPi q)) {u₀ : Fin q → ℝ} {l : Fin q} (hl : 0 < u₀ l) (i : Fin q) :
    ContinuousAt (fun u => ∫ g in weightCell u i, F g ∂gaussianPi q) u₀ := by
  simp only [← integral_indicator (measurableSet_weightCell _ i)]
  refine continuousAt_of_dominated (bound := fun g => ‖F g‖)
    (Eventually.of_forall fun u =>
      hF.aestronglyMeasurable.indicator (measurableSet_weightCell u i))
    (Eventually.of_forall fun u => ae_of_all _ fun g => norm_indicator_le_norm_self _ _)
    hF.norm ?_
  have hties : ∀ᵐ g ∂gaussianPi q, ∀ j, j ≠ i → g j - g i ≠ Real.log (u₀ i / u₀ j) :=
    ae_all_iff.2 fun j => by
      by_cases hj : j = i
      · exact ae_of_all _ fun g hne => (hne hj).elim
      · filter_upwards [ae_sub_ne hj (Real.log (u₀ i / u₀ j))] with g hg _ using hg
  filter_upwards [hties] with g hg
  have hcont (j : Fin q) : ContinuousAt (fun u : Fin q → ℝ => u j * Real.exp (g j)) u₀ :=
    ((continuous_apply j).mul continuous_const).continuousAt
  by_cases hin : g ∈ weightCell u₀ i
  · -- All the strict inequalities persist near `u₀`.
    have hev : ∀ᶠ u in 𝓝 u₀, g ∈ weightCell u i :=
      eventually_all.2 fun j => by
        by_cases hj : j = i
        · exact Eventually.of_forall fun u hne => (hne hj).elim
        · filter_upwards [(hcont j).eventually_lt (hcont i) (hin j hj)] with u hu _ using hu
    exact continuousAt_const.congr
      (hev.mono fun u hu => (indicator_of_mem hu F).symm)
  · -- Some opposite strict inequality holds at `u₀`, and it persists.
    obtain ⟨j, hj⟩ : ∃ j, u₀ i * Real.exp (g i) < u₀ j * Real.exp (g j) := by
      by_contra! hall
      have hi : 0 < u₀ i := by
        have := (mul_pos hl (Real.exp_pos (g l))).trans_le (hall l)
        exact pos_of_mul_pos_left this (Real.exp_pos _).le
      refine hin fun j hj => (hall j).lt_of_ne fun heq => hg j hj ?_
      have hj0 : 0 < u₀ j :=
        pos_of_mul_pos_left (heq ▸ mul_pos hi (Real.exp_pos _)) (Real.exp_pos (g j)).le
      have hlog := congrArg Real.log heq
      rw [Real.log_mul hj0.ne' (Real.exp_pos _).ne', Real.log_mul hi.ne' (Real.exp_pos _).ne',
        Real.log_exp, Real.log_exp] at hlog
      rw [Real.log_div hi.ne' hj0.ne']
      linarith
    have hev : ∀ᶠ u in 𝓝 u₀, g ∉ weightCell u i := by
      filter_upwards [(hcont i).eventually_lt (hcont j) hj] with u hu hmem
      have hji : j ≠ i := by
        rintro rfl
        exact lt_irrefl _ hu
      exact lt_asymm hu (hmem j hji)
    exact continuousAt_const.congr
      (hev.mono fun u hu => (indicator_of_notMem hu F).symm)

private theorem integrable_gaussianPi_eval (j : Fin q) :
    Integrable (fun g : Fin q → ℝ => g j) (gaussianPi q) :=
  integrable_eval (μ := fun _ : Fin q => gaussianReal 0 1)
    ProbabilityTheory.IsGaussian.integrable_id

/-- For positive weights, the cell of the weighted maximum is a model cell. -/
private theorem weightCell_eq_preimage {u : Fin q → ℝ} (hu : ∀ i, 0 < u i)
    {x : simplexTangent (Fin q)}
    (hx : ∀ i j, x.val j - x.val i = Real.log (u i) - Real.log (u j)) (i : Fin q) :
    weightCell u i = tangentProj q ⁻¹' translatedModelCell x i := by
  ext g
  rw [mem_preimage, mem_translatedModelCell, mem_modelCell]
  refine forall_congr' fun j => forall_congr' fun _ => ?_
  rw [← Real.log_lt_log_iff (mul_pos (hu j) (Real.exp_pos _)) (mul_pos (hu i) (Real.exp_pos _)),
    Real.log_mul (hu j).ne' (Real.exp_pos _).ne', Real.log_mul (hu i).ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp]
  have h1 := hx i j
  have h2 := tangentProj_sub g i j
  simp only [Submodule.coe_sub, PiLp.sub_apply]
  constructor <;> intro h <;> linarith

private theorem disjoint_weightCell (u : Fin q → ℝ) :
    Pairwise (Disjoint on weightCell u) := fun i j hij =>
  disjoint_left.2 fun _ hi hj => lt_asymm (hi j hij.symm) (hj i hij)

/-- The measure vector of the cells of the weighted maximum. -/
private def weightMeasure (q : ℕ) (u : Fin q → ℝ) : EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 fun i => (gaussianPi q).real (weightCell u i)

private theorem weightMeasure_apply (u : Fin q → ℝ) (i : Fin q) :
    weightMeasure q u i = (gaussianPi q).real (weightCell u i) := by
  rw [weightMeasure, PiLp.toLp_apply]

/-- The sum of the first moments of the cells of the weighted maximum. -/
private def weightMoment (q : ℕ) (u : Fin q → ℝ) : ℝ :=
  (√2)⁻¹ * ∑ i, ∫ g in weightCell u i, g i ∂gaussianPi q

private theorem weightMeasure_eq_modelMeasureMap {u : Fin q → ℝ} (hu : ∀ i, 0 < u i)
    {x : simplexTangent (Fin q)}
    (hx : ∀ i j, x.val j - x.val i = Real.log (u i) - Real.log (u j)) :
    weightMeasure q u = modelMeasureMap q x := by
  ext i
  rw [weightMeasure_apply, measureReal_def, modelMeasureMap_apply, ← map_tangentProj,
    Measure.map_apply measurable_tangentProj (isOpen_translatedModelCell x i).measurableSet,
    ← weightCell_eq_preimage hu hx i]

private theorem weightMoment_eq_modelProfile {u : Fin q → ℝ} (hu : ∀ i, 0 < u i)
    {x : simplexTangent (Fin q)}
    (hx : ∀ i j, x.val j - x.val i = Real.log (u i) - Real.log (u j)) :
    weightMoment q u = modelProfile q (modelMeasureMap q x) := by
  obtain rfl | hq := q.eq_zero_or_pos
  · simp [weightMoment, modelProfile_eq_zero_of_le_one]
  have hint := integrable_gaussianPi_eval (q := q)
  have hmean : Integrable (fun g : Fin q → ℝ => (q : ℝ)⁻¹ * ∑ j, g j) (gaussianPi q) :=
    (integrable_finsetSum _ fun j _ => hint j).const_mul _
  rw [modelProfile_modelMeasureMap_eq_sum_setIntegral, weightMoment]
  congr 1
  have h (i : Fin q) : ∫ g in weightCell u i, g i ∂gaussianPi q =
      ∫ z in translatedModelCell x i, z.val i ∂stdGaussian (simplexTangent (Fin q)) +
        ∫ g in weightCell u i, (q : ℝ)⁻¹ * ∑ j, g j ∂gaussianPi q := by
    have hcoord : Continuous fun z : simplexTangent (Fin q) => z.val i := by fun_prop
    rw [← map_tangentProj, setIntegral_map (isOpen_translatedModelCell x i).measurableSet
      hcoord.aestronglyMeasurable measurable_tangentProj.aemeasurable,
      ← weightCell_eq_preimage hu hx i, ← integral_add _ hmean.integrableOn]
    · refine integral_congr_ae (ae_of_all _ fun g => ?_)
      simp only [← sub_tangentProj g i]
      ring
    · refine (((hint i).sub hmean).congr (ae_of_all _ fun g => ?_)).integrableOn
      simp only [Pi.sub_apply, ← sub_tangentProj g i]
      ring
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib,
    ← integral_iUnion_fintype (fun i => measurableSet_weightCell u i) (disjoint_weightCell u)
      fun i => hmean.integrableOn]
  have hone : (gaussianPi q).real (⋃ i, weightCell u i) = 1 := by
    rw [measureReal_iUnion_fintype (disjoint_weightCell u) fun i => measurableSet_weightCell u i,
      ← sum_modelMeasureMap hq x, ← weightMeasure_eq_modelMeasureMap hu hx]
    simp only [weightMeasure_apply]
  have hU : MeasurableSet (⋃ i, weightCell u i) :=
    MeasurableSet.iUnion fun i => measurableSet_weightCell u i
  have hae : ∀ᵐ g ∂gaussianPi q, g ∈ ⋃ i, weightCell u i :=
    mem_ae_iff.2 ((prob_compl_eq_zero_iff hU).2 ((ENNReal.toReal_eq_one_iff _).1 hone))
  rw [Measure.restrict_eq_self_of_ae_mem hae, integral_const_mul,
    integral_sum_pi (μ := fun _ : Fin q => gaussianReal 0 1) (f := fun _ x => x) fun _ =>
      IsGaussian.integrable_id]
  simp

/-! ### Weights with zero entries -/

private theorem weightCell_comp {u : Fin q → ℝ} {f : Fin k → Fin q} (hf : Injective f)
    (hu : ∀ a, 0 < u (f a)) (h0 : ∀ i, i ∉ range f → u i = 0) (a : Fin k) :
    weightCell u (f a) = (fun g b => g (f b)) ⁻¹' weightCell (fun b => u (f b)) a := by
  ext g
  refine ⟨fun hg b hb => hg (f b) (hf.ne hb), fun hg i hi => ?_⟩
  by_cases hr : i ∈ range f
  · obtain ⟨b, rfl⟩ := hr
    exact hg b fun hb => hi (congrArg f hb)
  · rw [h0 i hr, zero_mul]
    exact mul_pos (hu a) (Real.exp_pos _)

private theorem weightCell_eq_empty {u : Fin q → ℝ} {l : Fin q}
    (hl : 0 < u l) {i : Fin q} (hi : u i = 0) : weightCell u i = ∅ := by
  refine eq_empty_of_forall_notMem fun g hg => ?_
  have h := hg l (by rintro rfl; exact hl.ne' hi)
  rw [hi, zero_mul] at h
  exact lt_asymm h (mul_pos hl (Real.exp_pos _))

private theorem measurePreserving_comp {f : Fin k → Fin q} (hf : Injective f) :
    MeasurePreserving (fun (g : Fin q → ℝ) b => g (f b)) (gaussianPi q) (gaussianPi k) :=
  measurePreserving_pi_comp_embedding (fun _ : Fin q => gaussianReal 0 1) ⟨f, hf⟩

private theorem weightMeasure_comp {u : Fin q → ℝ} {f : Fin k → Fin q} (hf : Injective f)
    (hu : ∀ a, 0 < u (f a)) (h0 : ∀ i, i ∉ range f → u i = 0) (a : Fin k) :
    weightMeasure q u (f a) = weightMeasure k (fun b => u (f b)) a := by
  rw [weightMeasure_apply, weightMeasure_apply, weightCell_comp hf hu h0 a]
  exact (measurePreserving_comp hf).measureReal_preimage
    (measurableSet_weightCell _ a).nullMeasurableSet

private theorem weightMeasure_eq_zero {u : Fin q → ℝ} {l : Fin q} (hl : 0 < u l) {i : Fin q}
    (hi : u i = 0) : weightMeasure q u i = 0 := by
  simp [weightMeasure_apply, weightCell_eq_empty hl hi]

private theorem weightMoment_comp {u : Fin q → ℝ} {f : Fin k → Fin q} (hf : Injective f)
    (hu : ∀ a, 0 < u (f a)) (h0 : ∀ i, i ∉ range f → u i = 0) {l : Fin q} (hl : 0 < u l) :
    weightMoment q u = weightMoment k fun b => u (f b) := by
  rw [weightMoment, weightMoment, ← Fintype.sum_of_injective f hf _
    (fun i => ∫ g in weightCell u i, g i ∂gaussianPi q)
    (fun i hi => by simp only [weightCell_eq_empty hl (h0 i hi), setIntegral_empty])
    fun a => ?_]
  rw [weightCell_comp hf hu h0 a, ← (measurePreserving_comp hf).map_eq,
    setIntegral_map (measurableSet_weightCell _ a) (measurable_pi_apply a).aestronglyMeasurable
      (measurePreserving_comp hf).measurable.aemeasurable]

/-- At every vector of weights in the compact set, the measures of the cells form a point of the
closed simplex at which the extended model profile is the sum of the moments. -/
private theorem closedModelProfile_weightMeasure {u : Fin q → ℝ} (h0 : ∀ i, 0 ≤ u i) {l : Fin q}
    (hl : 0 < u l) :
    closedModelProfile q (weightMeasure q u) = weightMoment q u ∧
      (∀ i, 0 ≤ weightMeasure q u i) ∧ ∑ i, weightMeasure q u i = 1 := by
  obtain ⟨k, f, hf, hrange, hz⟩ := exists_enum_pos h0
  have hu (a : Fin k) : 0 < u (f a) := (hrange _).2 ⟨a, rfl⟩
  obtain ⟨b, -⟩ := (hrange l).1 hl
  -- The apex of the model cluster on the face of the positive weights.
  let x : simplexTangent (Fin k) := tangentProj _ fun a => -Real.log (u (f a))
  have hx (a b : Fin k) : x.val b - x.val a = Real.log (u (f a)) - Real.log (u (f b)) := by
    rw [tangentProj_sub]
    ring
  have hmeas (a : Fin k) : weightMeasure q u (f a) = modelMeasureMap k x a := by
    rw [weightMeasure_comp hf hu hz, weightMeasure_eq_modelMeasureMap hu hx]
  have hmeas0 (i : Fin q) (hi : i ∉ range f) : weightMeasure q u i = 0 :=
    weightMeasure_eq_zero hl (hz i hi)
  refine ⟨?_, fun i => weightMeasure_apply u i ▸ measureReal_nonneg, ?_⟩
  · rw [closedModelProfile_eq_modelProfile_comp hf fun i => ?_, weightMoment_comp hf hu hz hl,
      weightMoment_eq_modelProfile hu hx]
    · congr 1
      ext a
      exact hmeas a
    · refine ⟨fun hi => by_contra fun hr => hi.ne' (hmeas0 i hr), ?_⟩
      rintro ⟨a, rfl⟩
      rw [hmeas a]
      exact modelMeasureMap_pos x a
  · rw [← Fintype.sum_of_injective f hf _ (fun i => weightMeasure q u i) hmeas0 fun _ => rfl,
      Finset.sum_congr rfl fun a _ => hmeas a, sum_modelMeasureMap b.pos x]

/-- The compact set of weights in `[0, 1]`, one of which is `1`. -/
private def weightSet (q : ℕ) : Set (Fin q → ℝ) :=
  (univ.pi fun _ => Icc 0 1) ∩ ⋃ i, {u | u i = 1}

private theorem isCompact_weightSet (q : ℕ) : IsCompact (weightSet q) :=
  (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
    (isClosed_iUnion_of_finite fun i => isClosed_eq (continuous_apply i) continuous_const)

private theorem nonneg_of_mem_weightSet {u : Fin q → ℝ} (hu : u ∈ weightSet q) :
    (∀ i, 0 ≤ u i) ∧ ∃ l, 0 < u l := by
  obtain ⟨l, hl⟩ := mem_iUnion.1 hu.2
  exact ⟨fun i => (hu.1 i (mem_univ i)).1, l, by rw [show u l = 1 from hl]; exact one_pos⟩

private theorem continuousOn_weightMeasure : ContinuousOn (weightMeasure q) (weightSet q) := by
  intro u hu
  obtain ⟨-, l, hl⟩ := nonneg_of_mem_weightSet hu
  refine ((PiLp.continuous_toLp 2 _).continuousAt.comp
    (continuousAt_pi.2 fun i => ?_)).continuousWithinAt
  simpa using continuousAt_setIntegral_weightCell (integrable_const (1 : ℝ)) hl i

private theorem continuousOn_weightMoment : ContinuousOn (weightMoment q) (weightSet q) := by
  intro u hu
  obtain ⟨-, l, hl⟩ := nonneg_of_mem_weightSet hu
  exact (continuousAt_const.mul (tendsto_finsetSum _ fun i _ =>
    continuousAt_setIntegral_weightCell
      (integrable_gaussianPi_eval i) hl i)).continuousWithinAt

/-- Every point of the open simplex is the measure vector of the cells of a weighted maximum with
positive weights. -/
private theorem exists_weightMeasure_eq_of_pos {v : EuclideanSpace ℝ (Fin q)} (hv : ∀ i, 0 < v i)
    (hv1 : ∑ i, v i = 1) :
    ∃ u : Fin q → ℝ, (∀ i, 0 < u i) ∧ (∀ i, u i ≤ 1) ∧ (∃ m, u m = 1) ∧
      weightMeasure q u = v := by
  obtain ⟨x, hx, -⟩ := existsUnique_modelMeasureMap_eq hv hv1
  have : Nonempty (Fin q) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hv1
  obtain ⟨m, hm⟩ := Finite.exists_min fun a => x.val a
  refine ⟨fun a => Real.exp (x.val m - x.val a), fun a => Real.exp_pos _, fun a =>
    Real.exp_le_one_iff.2 (sub_nonpos.2 (hm a)), ⟨m, by simp⟩, ?_⟩
  rw [← hx]
  refine weightMeasure_eq_modelMeasureMap (fun a => Real.exp_pos _) fun a b => ?_
  rw [Real.log_exp, Real.log_exp]
  ring

/-- Every point of the closed simplex is the measure vector of the cells of a weighted maximum. -/
private theorem exists_weightMeasure_eq {v : EuclideanSpace ℝ (Fin q)} (hv : ∀ i, 0 ≤ v i)
    (hv1 : ∑ i, v i = 1) : ∃ u ∈ weightSet q, weightMeasure q u = v := by
  obtain ⟨k, f, hf, hrange, hz⟩ := exists_enum_pos hv
  obtain ⟨w, hw0, hw1, ⟨m, hm⟩, hwv⟩ :=
    exists_weightMeasure_eq_of_pos (v := WithLp.toLp 2 fun a => v (f a))
      (fun a => (hrange _).2 ⟨a, rfl⟩)
      ((Fintype.sum_of_injective f hf _ (fun i => v i) hz fun _ => rfl).trans hv1)
  let u : Fin q → ℝ := extend f w fun _ => 0
  have huf (a : Fin k) : u (f a) = w a := hf.extend_apply w _ a
  have hu0 (i : Fin q) (hi : i ∉ range f) : u i = 0 := extend_apply' w _ i hi
  have hpos (a : Fin k) : 0 < u (f a) := huf a ▸ hw0 a
  refine ⟨u, ⟨fun i _ => ?_, mem_iUnion.2 ⟨f m, (huf m).trans hm⟩⟩, ?_⟩
  · by_cases hi : i ∈ range f
    · obtain ⟨a, rfl⟩ := hi
      exact ⟨(hpos a).le, huf a ▸ hw1 a⟩
    · simp [hu0 i hi]
  · ext i
    by_cases hi : i ∈ range f
    · obtain ⟨a, rfl⟩ := hi
      simp only [weightMeasure_comp hf hpos hu0, huf, hwv]
    · rw [hz i hi, weightMeasure_eq_zero (hpos m) (hu0 i hi)]

/-! ### Regularity of the extension -/

/-- **The extension of the model profile is continuous on the closed simplex.** -/
theorem continuousOn_closedModelProfile (q : ℕ) :
    ContinuousOn (closedModelProfile q) {v | (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1} := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨weightMeasure q '' (weightSet q ∩ weightMoment q ⁻¹' t),
    (((isCompact_weightSet q).of_isClosed_subset
      (continuousOn_weightMoment.preimage_isClosed_of_isClosed (isCompact_weightSet q).isClosed ht)
      inter_subset_left).image_of_continuousOn
        (continuousOn_weightMeasure.mono inter_subset_left)).isClosed, ?_⟩
  ext v
  constructor
  · rintro ⟨hvt, hv⟩
    obtain ⟨u, hu, rfl⟩ := exists_weightMeasure_eq hv.1 hv.2
    obtain ⟨h0, l, hl⟩ := nonneg_of_mem_weightSet hu
    refine ⟨⟨u, ⟨hu, ?_⟩, rfl⟩, hv⟩
    rwa [mem_preimage, ← (closedModelProfile_weightMeasure h0 hl).1]
  · rintro ⟨⟨u, ⟨hu, hut⟩, rfl⟩, hv⟩
    obtain ⟨h0, l, hl⟩ := nonneg_of_mem_weightSet hu
    refine ⟨?_, hv⟩
    rwa [mem_preimage, (closedModelProfile_weightMeasure h0 hl).1]

/-- **The model profile tends to its extension at the boundary.** Along vectors of the open simplex
tending to a point `v` of the closed simplex, the model profile tends to the extension at `v`. For
`v` off the closed simplex there are no such vectors, and the statement is trivial. -/
theorem tendsto_modelProfile_closedModelProfile (v : EuclideanSpace ℝ (Fin q)) :
    Tendsto (modelProfile q) (𝓝[{w | (∀ i, 0 < w i) ∧ ∑ i, w i = 1}] v)
      (𝓝 (closedModelProfile q v)) := by
  have hsub : {w : EuclideanSpace ℝ (Fin q) | (∀ i, 0 < w i) ∧ ∑ i, w i = 1} ⊆
      {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} := fun w hw => ⟨fun i => (hw.1 i).le, hw.2⟩
  by_cases hv : v ∈ {w : EuclideanSpace ℝ (Fin q) | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  · exact ((continuousOn_closedModelProfile q v hv).mono_left (nhdsWithin_mono v hsub)).congr'
      (eventually_nhdsWithin_of_forall fun _ hw => closedModelProfile_eq_modelProfile hw.1)
  · have hclosed : IsClosed {w : EuclideanSpace ℝ (Fin q) | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} := by
      simp only [ofPred_and, ofPred_forall]
      exact (isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)).inter
        (isClosed_eq (by fun_prop) continuous_const)
    rw [notMem_closure_iff_nhdsWithin_eq_bot.1 fun h =>
      hv (hclosed.closure_subset_iff.2 hsub h)]
    exact tendsto_bot

/-- **For two cells the extension is the Gaussian isoperimetric function**: it is `I(v_0)` for
`v_0 + v_1 = 1`, with the value `I(0) = I(1) = 0` at the two vertices. -/
theorem closedModelProfile_two_eq_gaussianIsoperimetricProfile {v : EuclideanSpace ℝ (Fin 2)}
    (hv1 : ∑ i, v i = 1) :
    closedModelProfile 2 v = Probability.gaussianIsoperimetricProfile (v 0) := by
  rw [← modelProfile_two_eq_gaussianIsoperimetricProfile hv1]
  by_cases hpos : ∀ i, 0 < v i
  · exact closedModelProfile_eq_modelProfile hpos
  -- At most one entry is positive, and both sides vanish.
  have hcard : (Finset.univ.filter fun i => 0 < v i).card ≤ 1 := by
    have h : (Finset.univ.filter fun i => 0 < v i).card < Fintype.card (Fin 2) :=
      Finset.card_lt_univ_of_notMem (x := (not_forall.1 hpos).choose) (by
        simpa using (not_forall.1 hpos).choose_spec)
    rw [Fintype.card_fin] at h
    omega
  rw [modelProfile_eq_zero fun h => hpos h.1, closedModelProfile_def,
    modelProfile_eq_zero_of_le_one hcard]

/-! ### The upper bound for the isoperimetric profile -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The Gaussian isoperimetric profile is at most the extended model profile on the closed
simplex**, for `q ≤ dim E + 1`. On a face, a model cluster of the positive entries is a competitor
after adding empty cells. -/
theorem isoperimetricProfile_le_closedModelProfile (hqn : q ≤ finrank ℝ E + 1) {v : Fin q → ℝ}
    (hv : ∀ i, 0 ≤ v i) (hv1 : ∑ i, v i = 1) :
    isoperimetricProfile (gaussianWeight E) q v ≤
      ENNReal.ofReal (closedModelProfile q (WithLp.toLp 2 v)) := by
  obtain ⟨k, f, hf, hrange, hz⟩ := exists_enum_pos hv
  have hk : k ≤ q := by simpa using Fintype.card_le_of_injective f hf
  have hsum : ∑ a, (v ∘ f) a = 1 :=
    (Fintype.sum_of_injective f hf _ v hz fun _ => rfl).trans hv1
  rw [closedModelProfile_eq_modelProfile_comp hf hrange]
  exact (isoperimetricProfile_le_comp contDiff_gaussianWeight hf fun i hi => (hz i hi).le).trans
    (isoperimetricProfile_le_modelProfile (hk.trans hqn) (fun a => (hrange _).2 ⟨a, rfl⟩) hsum)

end TauCeti
