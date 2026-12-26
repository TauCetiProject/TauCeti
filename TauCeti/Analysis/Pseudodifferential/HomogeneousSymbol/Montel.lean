/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.Montel
public import TauCeti.Analysis.Pseudodifferential.HomogeneousSymbol.Topology
import TauCeti.Analysis.Calculus.ContDiff.Compactness
import TauCeti.Analysis.LocallyConvex.Bounded
import TauCeti.Analysis.LocallyConvex.WithSeminorms
import TauCeti.Analysis.Pseudodifferential.HomogeneousSymbol.Complete
import TauCeti.Analysis.Pseudodifferential.HomogeneousSymbol.IteratedFDeriv

/-!
# The homogeneous symbols form a Montel space

For finite-dimensional `V` and `W`, every closed bounded set of homogeneous symbols of degree `m`
on `ℝⁿ × ℝⁿ` with values in `V →L[ℂ] W` is compact
(`TauCeti.HomogeneousSymbol.instMontelSpace`). The derivatives of a bounded sequence are bounded
on compact sets of positions and nonzero frequencies, so by the Arzelà–Ascoli theorem a subsequence
converges there with all derivatives. In particular it is a Cauchy sequence for the seminorms
`p_{K,α,β}`, which only involve the frequencies of norm one, and the homogeneous symbols are
complete.

## References

* F. Trèves, *Topological Vector Spaces, Distributions and Kernels*, Chapter 34: the Montel property
  of the spaces of smooth functions.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
-/

public section

open Bornology Filter Set Topology
open scoped ContDiff
open TopologicalSpace (Compacts)

namespace TauCeti.HomogeneousSymbol

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] {m : ℝ}

/-- The derivatives of a bounded sequence of homogeneous symbols are bounded on compact sets of
positions and nonzero frequencies. -/
private theorem exists_forall_norm_iteratedFDeriv_le
    {u : ℕ → HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m}
    (hu : IsVonNBounded ℂ (range u)) {K : Set (CoordinateSpace n × CoordinateSpace n)}
    (hK : IsCompact K) (hK0 : ∀ p ∈ K, p.2 ≠ 0) (k : ℕ) :
    ∃ B : ℝ, ∀ j, ∀ p ∈ K, ‖iteratedFDeriv ℝ k (u j).coefficient p‖ ≤ B := by
  choose C hC using fun i : Compacts (CoordinateSpace n) × List (Fin n) × List (Fin n) ↦
    hu.bddAbove_image_seminorm (withSeminorms.continuous_seminorm i)
  have hu' (j K α β) : HomogeneousSymbol.seminorm K α β (u j) ≤ C (K, α, β) :=
    hC (K, α, β) ⟨u j, mem_range_self j, by rw [seminormFamily_apply]⟩
  let L : Compacts (CoordinateSpace n) := ⟨Prod.fst '' K, hK.image continuous_fst⟩
  let α (w : Fin k → Fin n ⊕ Fin n) := (List.ofFn w).filterMap Sum.getLeft?
  let β (w : Fin k → Fin n ⊕ Fin n) := (List.ofFn w).filterMap Sum.getRight?
  have hcont : ContinuousOn (fun p : CoordinateSpace n × CoordinateSpace n ↦
      ∑ w, C (L, α w, β w) * ‖p.2‖ ^ (m - (β w).length)) K :=
    continuousOn_finsetSum _ fun w _ ↦ continuousOn_const.mul
      (continuous_snd.norm.continuousOn.rpow_const fun p hp ↦
        Or.inl (norm_ne_zero_iff.2 (hK0 p hp)))
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨B, fun j p hp ↦ (norm_iteratedFDeriv_coefficient_le_sum (u j) k p.1 (hK0 p hp)).trans
    ((Finset.sum_le_sum fun w _ ↦ ?_).trans ((le_abs_self _).trans (hB p hp)))⟩
  exact (le_seminorm L (α w) (β w) (u j) ⟨p, hp, rfl⟩ (hK0 p hp)).trans
    (mul_le_mul_of_nonneg_right (hu' j _ _ _) (by positivity))

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

/-- **The homogeneous symbols form a Montel space.** For finite-dimensional `V` and `W`, every
closed bounded set of homogeneous symbols of degree `m` with values in `V →L[ℂ] W` is compact. -/
instance instMontelSpace :
    MontelSpace ℂ (HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m) where
  heine_borel s hsc hs := by
    have : FiniteDimensional ℝ (V →L[ℂ] W) := .trans ℝ ℂ _
    have : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
    have : (uniformity (HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W
        m)).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
    refine IsSeqCompact.isCompact fun u hu ↦ ?_
    have hΩ : IsOpen {p : CoordinateSpace n × CoordinateSpace n | p.2 ≠ 0} :=
      isOpen_ne_fun continuous_snd continuous_const
    obtain ⟨σ, hσ, g, -, hlim⟩ := hΩ.exists_strictMono_tendstoUniformlyOn_iteratedFDeriv
      (f := fun j ↦ (u j).coefficient)
      (fun j p hp ↦ ((u j).contDiffAt_coefficient hp).contDiffWithinAt)
      fun K hK hK0 k ↦ (exists_forall_norm_iteratedFDeriv_le (hs.subset (range_subset_iff.2 hu)) hK
        hK0 k).imp fun B hB ↦ .of_forall hB
    -- The subsequence is Cauchy for every seminorm, since the derivatives are uniformly Cauchy on
    -- compact sets of positions times the unit sphere.
    have hcau : CauchySeq (u ∘ σ) := by
      refine withSeminorms.cauchySeq_iff.2 fun ⟨K, α, β⟩ ε hε ↦ ?_
      let S := (K : Set (CoordinateSpace n)) ×ˢ Metric.sphere (0 : CoordinateSpace n) 1
      have hK0 (p) (hp : p ∈ S) : p.2 ≠ 0 :=
        ne_zero_of_norm_ne_zero (by simp [mem_sphere_zero_iff_norm.1 hp.2])
      obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.1
        (hlim (α.length + β.length) S (K.isCompact.prod (isCompact_sphere _ 1))
          hK0).uniformCauchySeqOn (ε / 2) (half_pos hε)
      refine ⟨N, fun i hi j hj ↦ ?_⟩
      rw [seminormFamily_apply]
      refine lt_of_le_of_lt ((seminorm_le_iff_norm_eq_one (half_pos hε).le).2 fun x hx ξ hξ ↦ ?_)
        (half_lt_self hε)
      have hp : (x, ξ) ∈ S := ⟨hx, mem_sphere_zero_iff_norm.2 hξ⟩
      refine (norm_mixedDeriv_coefficient_le _ α β x (hK0 _ hp)).trans ?_
      rw [iteratedFDeriv_coefficient_sub _ _ _ (hK0 _ hp), ← dist_eq_norm]
      exact (hN i hi j hj _ hp).le
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcau
    exact ⟨a, hsc.mem_of_tendsto ha (.of_forall fun j ↦ hu (σ j)), σ, hσ, ha⟩

end TauCeti.HomogeneousSymbol
