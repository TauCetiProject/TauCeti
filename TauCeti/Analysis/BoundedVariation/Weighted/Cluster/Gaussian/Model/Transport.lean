/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.Profile
public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.Simplicial
public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Profile
import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.MeasureMap.Diffeomorph
import TauCeti.Analysis.BoundedVariation.Weighted.Gaussian.Basic
import TauCeti.Analysis.InnerProductSpace.PiL2

/-!
# Transport of the Gaussian model profile

Every simplicial cluster has total Gaussian perimeter determined by its cell measures alone.
For `q ≥ 2`, every positive vector of length `q` and sum one is realized by a simplicial cluster
in any ambient space of dimension at least `q - 1`. The resulting
competitors give the upper bound for the Gaussian isoperimetric profile on the open simplex.
Relabelling their centres also gives permutation invariance of the model profile.

The restriction to the open simplex in `TauCeti.isoperimetricProfile_le_modelProfile` matters
because `TauCeti.modelProfile` is defined to be zero outside it.

## References

* E. Milman and J. Neeman, *The Gaussian double-bubble and multi-bubble conjectures*,
  Ann. of Math. 195 (2022), §2, Definition 2.2 and the comparison after Lemma 2.3.
-/

public section

open MeasureTheory ProbabilityTheory Module
open scoped ENNReal Real

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {q : ℕ} {v : Fin q → ℝ}

/-- **Transport of the model profile.** Every simplicial cluster with Gaussian cell measures
`v` has total perimeter `I_m(v)`, independently of its centres and the ambient dimension. -/
theorem modelProfile_eq_toReal_perimeter_simplicialCluster (hq : 2 ≤ q) {p : Fin q → E}
    {d : ℝ} (hd : 0 < d) (hp : ∀ i j, i ≠ j → ‖p i - p j‖ = d)
    (hv : ∀ i, (stdGaussian E).real ((simplicialCluster hq hd hp).cell i) = v i) :
    modelProfile q (WithLp.toLp 2 v) = (simplicialCluster hq hd hp).perimeter.toReal := by
  have hmap : modelMeasureMap q (simplicialApex p d) = WithLp.toLp 2 v := by
    ext i
    simpa only [simplicialCluster_cell, Measure.real, stdGaussian_strictVoronoiCell hd hp,
      modelMeasureMap_apply, PiLp.toLp_apply] using hv i
  rw [← hmap, modelProfile_modelMeasureMap_eq_toReal_perimeter hq,
    perimeter_simplicialCluster]

/-- **Realization of prescribed Gaussian cell measures.** For `2 ≤ q ≤ dim E + 1`, every
positive vector of sum one is the vector of cell measures of a simplicial cluster in `E`. -/
theorem exists_simplicialCluster_measureReal_cell_eq (hq : 2 ≤ q) (hqn : q ≤ finrank ℝ E + 1)
    (hv : ∀ i, 0 < v i) (hsum : ∑ i, v i = 1) :
    ∃ (p : Fin q → E) (d : ℝ) (hd : 0 < d) (hp : ∀ i j, i ≠ j → ‖p i - p j‖ = d),
      ∀ i, (stdGaussian E).real ((simplicialCluster hq hd hp).cell i) = v i := by
  obtain ⟨x, hx⟩ := (existsUnique_modelMeasureMap_eq (v := WithLp.toLp 2 v) hv hsum).exists
  obtain ⟨L⟩ : Nonempty (simplexTangent (Fin q) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E))) :=
    EuclideanSpace.nonempty_linearIsometry_iff_finrank_le.2 (by
      rw [finrank_simplexTangent, Fintype.card_fin, Fintype.card_fin]
      omega)
  let ι := (stdOrthonormalBasis ℝ E).repr.symm.toLinearIsometry.comp L
  refine ⟨fun k => ι (x + modelCellRay k), q * √2, by positivity,
    fun _ _ hij => norm_map_add_modelCellRay_sub ι x hij, fun i => ?_⟩
  rw [← cylinder_modelCluster, Measure.real, Cluster.stdGaussian_cylinder_cell, modelCluster_cell]
  rw [← modelMeasureMap_apply, hx, PiLp.toLp_apply]

/-- **Permutation invariance of the model profile**, including its zero extension off the
open simplex. -/
@[simp]
theorem _root_.Equiv.Perm.modelProfile_comp_perm (σ : Equiv.Perm (Fin q)) :
    modelProfile q (WithLp.toLp 2 (v ∘ σ)) = modelProfile q (WithLp.toLp 2 v) := by
  rcases le_or_gt q 1 with hq | hq
  · simp only [modelProfile_eq_zero_of_le_one hq]
  by_cases hv : (∀ i, 0 < v i) ∧ ∑ i, v i = 1
  · obtain ⟨p, d, hd, hp, hcell⟩ :=
      exists_simplicialCluster_measureReal_cell_eq (E := EuclideanSpace ℝ (Fin q)) hq
        (by simp) hv.1 hv.2
    have hp' : ∀ i j, i ≠ j → ‖(p ∘ σ) i - (p ∘ σ) j‖ = d :=
      fun i j hij => hp _ _ (σ.injective.ne hij)
    have hperm : simplicialCluster hq hd hp' = (simplicialCluster hq hd hp).permute σ := by
      refine Cluster.ext (funext fun i => ?_)
      rw [Cluster.permute_cell, simplicialCluster_cell, simplicialCluster_cell]
      ext y
      rw [mem_strictVoronoiCell, mem_strictVoronoiCell]
      conv_rhs => rw [← σ.forall_congr_right]
      simp
    have hcell' (i) : (stdGaussian _).real ((simplicialCluster hq hd hp').cell i) = (v ∘ σ) i := by
      simp only [hperm, Cluster.permute_cell, hcell, Function.comp_apply]
    rw [modelProfile_eq_toReal_perimeter_simplicialCluster hq hd hp' hcell',
      modelProfile_eq_toReal_perimeter_simplicialCluster hq hd hp hcell, hperm,
      Cluster.perimeter_permute]
  · have hv' : ¬((∀ i, 0 < (v ∘ σ) i) ∧ ∑ i, (v ∘ σ) i = 1) :=
      fun h => hv ⟨σ.forall_congr_right.mp h.1, (Equiv.sum_comp σ v).symm.trans h.2⟩
    rw [modelProfile_eq_zero (v := WithLp.toLp 2 (v ∘ σ)) hv',
      modelProfile_eq_zero (v := WithLp.toLp 2 v) hv]

/-- **The Gaussian isoperimetric profile is bounded above by the model profile** on the open
simplex for `q ≤ dim E + 1`. This includes the one-cell case, where both profiles vanish. -/
theorem isoperimetricProfile_le_modelProfile (hqn : q ≤ finrank ℝ E + 1)
    (hv : ∀ i, 0 < v i) (hsum : ∑ i, v i = 1) :
    isoperimetricProfile (gaussianWeight E) q v ≤
      ENNReal.ofReal (modelProfile q (WithLp.toLp 2 v)) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hsum)
  rcases (Nat.succ_le_of_lt hq).eq_or_lt with hq | hq
  · subst q
    rw [Fin.sum_univ_one] at hsum
    have : IsProbabilityMeasure (weightedMeasure (gaussianWeight E)) := by
      rw [weightedMeasure_def, withDensity_exp_neg_gaussianWeight]
      infer_instance
    have hv₁ : v = Pi.single 0 ((weightedMeasure (gaussianWeight E)).real Set.univ) := by
      ext i
      simp [Subsingleton.elim i 0, hsum]
    rw [hv₁, isoperimetricProfile_pi_single contDiff_gaussianWeight]
    exact bot_le
  obtain ⟨p, d, hd, hp, hcell⟩ := exists_simplicialCluster_measureReal_cell_eq hq hqn hv hsum
  rw [modelProfile_eq_toReal_perimeter_simplicialCluster hq hd hp hcell,
    ENNReal.ofReal_toReal (Cluster.perimeter_lt_top _).ne]
  refine isoperimetricProfile_le _ fun i => ?_
  rw [weightedMeasure_def, withDensity_exp_neg_gaussianWeight, ← hcell,
    ofReal_measureReal (measure_ne_top _ _)]

end TauCeti
