/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.Count
public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.Hodge
import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Pairing

/-!
# Witten's proof of the weak Morse inequalities

Let `f` be a smooth function with finitely many critical points on a compact oriented Riemannian
manifold `M` without boundary, modelled on `ℝⁿ`, and suppose that the metric is Euclidean near the
critical points, in Morse charts with disjoint images. Witten's analytic proof of the weak Morse
inequalities combines two facts about the Witten Laplacian `Δ_t` in degree `k`:

* for every `t`, the Witten-harmonic `k`-forms, the smooth forms with `Δ_t α = 0`, have dimension
  the `k`-th Betti number `b_k` (`TauCeti.finrank_wittenHarmonicForms`, the Hodge theorem for
  `Δ_t`);
* for large `t`, every space of smooth `k`-forms on which `∫_M ⟨Δ_t α, α⟩ vol ≤ t ∫_M |α|² vol`
  has dimension at most the number `c_k` of critical points of `f` of Morse index `k`
  (`TauCeti.eventually_exists_finrank_eq_ncard_and_forall_rank_le_ncard_wittenLaplacian`).

On the Witten-harmonic forms the quadratic form of `Δ_t` vanishes, so `b_k ≤ c_k`
(`TauCeti.finrank_deRhamCohomology_le_ncard_criticalPoints`). Here `b_k` is the dimension of de
Rham cohomology. The weak Morse inequalities for singular homology, proved by attaching handles
along the sublevel sets of a Morse function, are `TauCeti.IsMorse.finrank_singularHomology_le`.

## Main results

* `TauCeti.finrank_deRhamCohomology_le_ncard_criticalPoints`: Witten's weak Morse inequalities
  `b_k ≤ c_k` for de Rham cohomology.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692,
  Section 2.
* H. L. Cycon, R. G. Froese, W. Kirsch and B. Simon, *Schrödinger Operators*, Springer, 1987,
  Chapter 11 (Witten's proof of the Morse inequalities).
-/

public section

noncomputable section

open Bundle Filter Module
open scoped Manifold ContDiff

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [T2Space M] [CompactSpace M] {k l : ℕ}

/-- **Witten's weak Morse inequalities.** Let `f` be a smooth function with finitely many critical
points on a compact, oriented, Hausdorff Riemannian manifold `M` without boundary, of positive
dimension `n`, modelled on `ℝⁿ`. Suppose that the metric is Euclidean near the critical points:
each critical point `x` has a Morse chart `φₓ` (`TauCeti.MorseChart`) whose Euclidean chart
(`TauCeti.MorseBottChart.euclideanChart`) in the coordinates
`TauCeti.MorseBottChart.euclideanCoord` is a local Riemannian isometry, and the images of these
charts are pairwise disjoint. Then the `k`-th de Rham cohomology of `M` has dimension at most the
number of critical points of `f` of Morse index `k` (`TauCeti.manifoldMorseIndex`). -/
theorem finrank_deRhamCohomology_le_ncard_criticalPoints [NeZero n]
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (finrank ℝ (CoordinateSpace n))))
    (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hkl : k + l = finrank ℝ (CoordinateSpace n))
    (hfin : (criticalPoints 𝓘(ℝ, CoordinateSpace n) f).Finite)
    (φ : ∀ x : criticalPoints 𝓘(ℝ, CoordinateSpace n) f, MorseChart (CoordinateSpace n) f x)
    (hφ : ∀ x, IsLocalRiemannianIsometry
      𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ (CoordinateSpace n)))) 𝓘(ℝ, CoordinateSpace n)
      ((φ x).euclideanChart (φ x).euclideanCoord))
    (hdisj : Pairwise fun x y ↦ Disjoint (Set.range ((φ x).euclideanChart (φ x).euclideanCoord))
      (Set.range ((φ y).euclideanChart (φ y).euclideanCoord))) :
    finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M k) ≤
      {x ∈ criticalPoints 𝓘(ℝ, CoordinateSpace n) f |
        manifoldMorseIndex 𝓘(ℝ, CoordinateSpace n) f x = k}.ncard := by
  have : NeZero (finrank ℝ (CoordinateSpace n)) := ⟨by simpa using NeZero.ne n⟩
  obtain ⟨t, ⟨-, hup⟩, ht⟩ :=
    ((eventually_exists_finrank_eq_ncard_and_forall_rank_le_ncard_wittenLaplacian o f hkl hfin φ
      hφ hdisj one_pos).and (eventually_ge_atTop 0)).exists
  -- The quadratic form of `Δ_t` vanishes on the Witten-harmonic forms, of dimension `b_k`.
  rw [← finrank_wittenHarmonicForms o f t hkl]
  refine finrank_le_of_rank_le (hup _ fun α hα ↦ ?_)
  rw [(mem_wittenHarmonicForms o f t hkl α).1 hα, SmoothForm.integralTopForm_inner_zero_left]
  exact mul_nonneg ht
    (RoughForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg o α.val)

end TauCeti
