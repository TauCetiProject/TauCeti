/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Degree.HairyBall
public import TauCeti.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Topology.VectorBundle.GrassmannBundle.Basic

/-!
# Check: the Grassmann bundle `G_1(S²)` of the round sphere

Let `S²` be the unit sphere of `ℝ³` with its round metric (`TauCeti.instRiemannianBundleSphere`).
Its bundle of tangent lines `G_1(S²)` is compact (`compactSpace_grassmannBundle_sphere`): the base
`S²` is compact and the projection `G_1(S²) → S²` is proper
(`TauCeti.grassmannBundle.isProperMap_proj`). This holds although the tangent bundle `TS²` is not
trivial: it has no nowhere-vanishing continuous section
(`not_exists_continuous_section_ne_zero`, by the hairy ball theorem
`TauCeti.exists_eq_zero_of_continuous_section`), so no linear trivialization of `TS²` is defined
on all of `S²` (`not_exists_trivialization_baseSet_eq_univ`). Compactness of `G_1(S²)` comes from
properness, not from a product structure.
-/

public section

noncomputable section

open Bundle Metric Module Set TauCeti
open scoped Manifold

namespace TauCeti.Examples.GrassmannBundleSphere

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

/-- The unit sphere `S²` of `ℝ³`. -/
abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- **`G_1(S²)` is compact.** The bundle of tangent lines of the round sphere is compact, since
`S²` is compact and the projection to `S²` is proper. -/
theorem compactSpace_grassmannBundle_sphere :
    CompactSpace (grassmannBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : S2 ↦ TangentSpace (𝓡 2) x) 1) :=
  inferInstance

/-- **`TS²` has no nowhere-vanishing continuous section** (the hairy ball theorem). -/
theorem not_exists_continuous_section_ne_zero :
    ¬ ∃ V : (x : S2) → TangentSpace (𝓡 2) x,
      Continuous (fun x ↦ (⟨x, V x⟩ : TangentBundle (𝓡 2) S2)) ∧ ∀ x, V x ≠ 0 := by
  rintro ⟨V, hV, hne⟩
  obtain ⟨x, hx⟩ := exists_eq_zero_of_continuous_section (n := 2) even_two hV
  exact hne x hx

/-- **`TS²` is not trivial.** No linear trivialization of the tangent bundle of `S²` has all of
`S²` as its base set: it would give a nowhere-vanishing continuous section. -/
theorem not_exists_trivialization_baseSet_eq_univ :
    ¬ ∃ (e : Trivialization (EuclideanSpace ℝ (Fin 2))
        (π (EuclideanSpace ℝ (Fin 2)) fun x : S2 ↦ TangentSpace (𝓡 2) x)) (_ : e.IsLinear ℝ),
      e.baseSet = univ := by
  rintro ⟨e, _, he⟩
  set v₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hv₀ : v₀ ≠ 0 := by simp [v₀]
  refine not_exists_continuous_section_ne_zero ⟨fun x ↦ e.symm x v₀, ?_, fun x hx ↦ hv₀ ?_⟩
  · refine e.continuousOn_symm.comp_continuous (Continuous.prodMk_left v₀) fun x ↦ ?_
    simp [he]
  · have hb : x ∈ e.baseSet := he ▸ mem_univ x
    have h : (e.linearEquivAt ℝ x hb).symm v₀ = 0 := by
      rw [← LinearEquiv.coe_coe, e.coe_linearEquivAt_symm ℝ hb, Trivialization.symmₗ_apply]
      exacts [hx, hb]
    have h' := congrArg (e.linearEquivAt ℝ x hb) h
    rwa [LinearEquiv.apply_symm_apply, map_zero] at h'

end TauCeti.Examples.GrassmannBundleSphere
