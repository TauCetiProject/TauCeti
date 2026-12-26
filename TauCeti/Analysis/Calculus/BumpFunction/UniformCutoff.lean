/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.Bounds

/-!
# Cutoffs whose derivatives are bounded uniformly in the set

For a set `A` in a finite-dimensional real normed space and `δ > 0` there is a smooth function that
is at least `1` on `A` and is supported in the `δ`-neighbourhood of `A`. This file records that the
derivatives of the cutoff can be bounded by a constant that depends only on `δ`, on the order and
on a bounded set containing `A`, and not on `A`.

The cutoff is a sum of translates of one bump function. The centres are those points of a fixed
finite `δ / 4`-net of the bounded set that are within `δ / 4` of `A`, so the number of summands
is bounded independently of `A`. The sum is not normalized: it is at least `1` on `A`, but it may
exceed `1`. That is what is needed when a nonnegative cutoff only has to dominate the indicator
of `A`.

## Main statements

* `Bornology.IsBounded.exists_forall_contDiff_cutoff_thickening`: the uniform cutoff;
* `Bornology.IsBounded.exists_forall_testFunction_cutoff_affineEquiv`: the uniform cutoff in the
  coordinates of an affine equivalence, as a test function, with a bound for its second derivatives.
-/

public section

open Set Metric
open scoped ContDiff

/-- **Uniform cutoffs.** Let `K` be a bounded set in a finite-dimensional real normed space, let
`δ > 0` and `N : ℕ`. There is a constant `D` such that every subset `A` of `K` has a nonnegative
smooth compactly supported cutoff `χ` which is at least `1` on `A`, has topological support in the
open `δ`-neighbourhood of `A`, and has all its derivatives of order at most `N` bounded by `D`. -/
theorem Bornology.IsBounded.exists_forall_contDiff_cutoff_thickening {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E}
    (hK : Bornology.IsBounded K) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ A ⊆ K, ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ x, 0 ≤ χ x) ∧ (∀ x ∈ A, 1 ≤ χ x) ∧ tsupport χ ⊆ thickening δ A ∧
      ∀ j ≤ N, ∀ x, ‖iteratedFDeriv ℝ j χ x‖ ≤ D := by
  classical
  have : ProperSpace E := FiniteDimensional.proper_real E
  let β : ContDiffBump (0 : E) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  obtain ⟨F, hF⟩ : ∃ F : Finset E, K ⊆ ⋃ p ∈ F, ball p (δ / 4) := by
    obtain ⟨F, hFfin, hF⟩ := totallyBounded_iff.1
      (hK.isCompact_closure.totallyBounded.subset subset_closure) (δ / 4) (by positivity)
    exact ⟨hFfin.toFinset, by simpa using hF⟩
  obtain ⟨B, hB0, hB⟩ := β.hasCompactSupport.exists_bound_iteratedFDeriv_of_contDiff (𝕜 := ℝ)
    (n := N) β.contDiff
  refine ⟨F.card * B, by positivity, fun A hAK => ?_⟩
  -- Only the centres close to `A` are used.
  let G : Finset E := F.filter fun p => p ∈ thickening (δ / 4) A
  have hsupp (p : E) : tsupport (fun x => β (x - p)) ⊆ closedBall p (δ / 2) := by
    refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    have : x - p ∈ ball (0 : E) β.rOut := β.support_eq ▸ hx
    exact ball_subset_closedBall (by simpa [dist_eq_norm, β] using this)
  have hcont (p : E) : ContDiff ℝ ∞ fun x => β (x - p) :=
    β.contDiff.comp (contDiff_id.sub contDiff_const)
  have htsupp : tsupport (fun x => ∑ p ∈ G, β (x - p)) ⊆ ⋃ p ∈ G, closedBall p (δ / 2) := by
    refine closure_minimal (fun x hx => ?_) (isClosed_biUnion_finset fun _ _ => isClosed_closedBall)
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    exact mem_iUnion₂.2 ⟨p, hp, hsupp p (subset_tsupport _ hne)⟩
  refine ⟨fun x => ∑ p ∈ G, β (x - p), ContDiff.sum fun p _ => hcont p, ?_,
    fun x => Finset.sum_nonneg fun p _ => β.nonneg, fun x hx => ?_, fun x hx => ?_,
    fun j hj x => ?_⟩
  · exact (G.isCompact_biUnion fun p _ => isCompact_closedBall p (δ / 2)).of_isClosed_subset
      (isClosed_tsupport _) htsupp
  · obtain ⟨p, hpF, hxp⟩ := mem_iUnion₂.1 (hF (hAK hx))
    have hpG : p ∈ G := Finset.mem_filter.2 ⟨hpF, mem_thickening_iff.2 ⟨x, hx, mem_ball'.1 hxp⟩⟩
    have hone : β (x - p) = 1 := β.one_of_mem_closedBall
      (by simpa [dist_eq_norm, β] using (mem_ball.1 hxp).le)
    exact hone ▸ Finset.single_le_sum (f := fun q => β (x - q)) (fun q _ => β.nonneg) hpG
  · obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (htsupp hx)
    obtain ⟨a, ha, hpa⟩ := mem_thickening_iff.1 (Finset.mem_filter.1 hp).2
    refine mem_thickening_iff.2 ⟨a, ha, (dist_triangle x p a).trans_lt ?_⟩
    linarith [mem_closedBall.1 hxp]
  · rw [iteratedFDeriv_sum fun p _ => (hcont p).of_le (by simp),
      Finset.sum_apply]
    calc ‖∑ p ∈ G, iteratedFDeriv ℝ j (fun x => β (x - p)) x‖ ≤ ∑ _p ∈ G, B :=
          norm_sum_le_of_le _ fun p _ => by
            simpa only [iteratedFDeriv_comp_sub] using hB j hj (x - p)
      _ = G.card * B := by simp
      _ ≤ F.card * B := by gcongr; exact F.filter_subset _

open TopologicalSpace LineDeriv in
open scoped Distributions in
/-- **Uniform cutoffs in affine coordinates.** Let `K` be a bounded set in a finite-dimensional real
normed space `F` and let `δ > 0`. There is a constant `D` with the following property. Let `T` be an
affine equivalence onto `F`, let `T` map a set `A` into `K`, and let the image of an open set `S`
contain the open `δ`-neighbourhood of `T '' A`. Then there is a nonnegative test function `ψ` on `S`
which is at least `1` on `A` and satisfies `|∂_e ∂_e ψ| ≤ D * ‖T.linear e‖ ^ 2` for every vector
`e`. -/
theorem Bornology.IsBounded.exists_forall_testFunction_cutoff_affineEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {K : Set F} (hK : Bornology.IsBounded K) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (T : E ≃ᵃ[ℝ] F) (A : Set E) (S : Opens E), T '' A ⊆ K →
      thickening δ (T '' A) ⊆ T '' S → ∃ ψ : 𝓓(S, ℝ), (∀ x, 0 ≤ ψ x) ∧ (∀ x ∈ A, 1 ≤ ψ x) ∧
        ∀ e x : E, |∂_{e} (∂_{e} ψ) x| ≤ D * ‖T.linear e‖ ^ 2 := by
  obtain ⟨D, hD0, hcut⟩ := hK.exists_forall_contDiff_cutoff_thickening hδ 2
  refine ⟨D, hD0, fun T A S hA hS => ?_⟩
  obtain ⟨χ, hχ, hχc, hχ0, hχ1, hχs, hχD⟩ := hcut (T '' A) hA
  let g : E →ᴬ[ℝ] F := T.toContinuousAffineEquiv.toContinuousAffineMap
  let V : Opens F := ⟨thickening δ (T '' A), isOpen_thickening⟩
  let ψ : 𝓓(S, ℝ) := (⟨χ, hχ, hχc, hχs⟩ : 𝓓(V, ℝ)).compOfIsProperMap g.contDiff.contDiffOn
    T.toContinuousAffineEquiv.toHomeomorph.isProperMap
      fun _ hz => T.injective.mem_set_image.1 (hS hz)
  have hψ : ⇑ψ = χ ∘ g := TestFunction.compOfIsProperMap_apply _ _ _ _
  refine ⟨ψ, fun x => hψ ▸ hχ0 _, fun x hx => hψ ▸ hχ1 _ (mem_image_of_mem T hx), fun e x => ?_⟩
  rw [sq, ← mul_assoc]
  exact ψ.norm_lineDerivOp_lineDerivOp_le_of_eq_comp hψ (hχ.of_le (by simp)).contDiffAt
    (hχD 2 le_rfl _) e e
