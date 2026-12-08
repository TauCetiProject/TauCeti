/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Opens
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.WithSeminorms
import Mathlib.Topology.Homotopy.Affine

/-!
# Homotopies of nearby differentiable families

For a compact embedded target, two weak Whitney-continuous families which are uniformly
close in value can be joined by a weak Whitney-continuous homotopy. The homotopy fixes
every parameter where the families agree.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §18.3.
* The loop-family formalizations in `frenzymath/lean-eval-submissions` and
  `frenzymath/PoincareConjecture`.
-/

public section

noncomputable section

open Filter Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold TauCeti.ManifoldWeakWhitney

namespace TauCeti.SmoothEmbedding

variable {E H M F G N V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace M] [TopologicalSpace N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  [ChartedSpace H M] [ChartedSpace G N] [IsManifold J ∞ N]
  [CompactSpace N] [Nonempty N]

/-- For the weak Whitney topology on families with compact embedded target, uniform closeness of
the values yields a homotopy relative to the parameters on which the families agree. -/
theorem exists_manifoldWeakWhitney_homotopyRel_of_dist_lt
    (e : SmoothEmbedding J 𝓘(ℝ, V) ∞ N V) (n : ℕ∞) [IsManifold I n M] :
    ∃ ε > 0, ∀ {P : Type*} [TopologicalSpace P] (f g : C(P, C^n⟮I, M; J, N⟯))
      (S : Set P), EqOn f g S → (∀ p x, dist (e (g p x)) (e (f p x)) < ε) →
        Nonempty (f.HomotopyRel g S) := by
  obtain ⟨W, hW, heW, _, r, hr, hre⟩ :=
    e.exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  obtain ⟨ε, hε, hεW⟩ := (isCompact_range e.contMDiff.continuous).exists_thickening_subset_open
    hW heW
  refine ⟨ε, hε, fun {P} _ f g S hS hfg ↦ ?_⟩
  let emb : C^n⟮J, N; 𝓘(ℝ, V), V⟯ := ⟨e, e.contMDiff.of_le (WithTop.coe_le_coe.2 le_top)⟩
  let E : C(C^n⟮I, M; J, N⟯, C^n⟮I, M; 𝓘(ℝ, V), V⟯) :=
    ⟨fun h ↦ emb.comp h, ContMDiffMap.continuous_postcomp_manifoldWeakWhitney emb⟩
  let A := (ContinuousMap.Homotopy.affine (E.comp f) (E.comp g)).toContinuousMap
  have hA' (t : unitInterval) (p : P) (x : M) :
      A (t, p) x = e (f p x) + (t : ℝ) • (e (g p x) - e (f p x)) := by
    simp only [A, ContinuousMap.Homotopy.coe_toContinuousMap, ContinuousMap.Homotopy.affine_apply,
      AffineMap.lineMap_apply_module']
    exact add_comm _ _
  have hAW (z : unitInterval × P) (x : M) : A z x ∈ W := by
    rcases z with ⟨t, p⟩
    apply hεW
    refine mem_thickening_iff.mpr ⟨e (f p x), mem_range_self _, ?_⟩
    rw [hA', dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t.property.1,
      ← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg t.property.2).trans_lt (hfg p x)
  let U : Opens V := ⟨W, hW⟩
  have hr' : ContMDiff 𝓘(ℝ, V) J n (fun y : U ↦ r y) :=
    contMDiffOn_univ.mp ((hr.of_le (WithTop.coe_le_coe.2 le_top)).comp
      contMDiff_subtypeVal.contMDiffOn (fun y _ ↦ y.property))
  let R : C^n⟮𝓘(ℝ, V), U; J, N⟯ := ⟨fun y ↦ r y, hr'⟩
  let B : C(unitInterval × P, C^n⟮I, M; J, N⟯) :=
    ⟨fun z ↦ R.comp ((A z).codRestrictOpens U (hAW z)),
      (ContMDiffMap.continuous_comp_codRestrictOpens_manifoldWeakWhitney I M U R).comp
        (A.continuous.subtype_mk fun z ↦ hAW z)⟩
  have hB (t : unitInterval) (p : P) (x : M) :
      B (t, p) x = r (e (f p x) + (t : ℝ) • (e (g p x) - e (f p x))) := by
    let a := (A (t, p)).codRestrictOpens U (hAW (t, p))
    have h : B (t, p) x = r (a x : V) := ContMDiffMap.comp_apply R a x
    exact h.trans (congrArg r ((ContMDiffMap.coe_codRestrictOpens_apply
      (A (t, p)) U (hAW (t, p)) x).trans (hA' t p x)))
  refine ⟨⟨⟨B, ?_, ?_⟩, ?_⟩⟩
  · intro p
    ext x
    simp [hB, hre]
  · intro p
    ext x
    simp [hB, hre]
  · intro t p hp
    ext x
    simp [hB, hS hp, hre]

end TauCeti.SmoothEmbedding

end
