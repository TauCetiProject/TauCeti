/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Family
public import TauCeti.Geometry.Manifold.Morse.Triad.Basic

/-!
# A uniform interior for paths of relative triad functions

A relative triad function agrees with a reference function on an open set `U` whose closure
contains no critical point of the reference function. Its critical points therefore avoid
both the boundary and the closure of `U`, even when part of the boundary lies in `U`.

For a smooth path on a compact manifold a single compact subset of this unfrozen interior
contains all the critical points in its interior, uniformly in time. The same compact set
works for sufficiently small weak Whitney perturbations on the whole parameter interval.
Thus one can localize perturbations near the critical locus without touching either the
boundary or the frozen region. No nondegeneracy is needed at the exceptional times of a path.
-/

public section

open Set Filter
open scoped Manifold ContDiff Topology TauCeti.ManifoldWeakWhitney

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  {V₀ V₁ U : Set M} {f₀ : M → ℝ}

/-- A triad function frozen on an open set has its critical points in the interior outside
the closure of that set, provided the reference function is regular on the closure. -/
theorem IsTriadFunction.criticalPoints_subset_interior_diff_closure [IsManifold I 1 M]
    {f : M → ℝ} (hf : IsTriadFunction I V₀ V₁ f) (hU : IsOpen U)
    (he : EqOn f f₀ U) (hf₀ : ContMDiff I 𝓘(ℝ) 1 f₀)
    (hreg : Disjoint (closure U) (criticalPoints I f₀)) :
    criticalPoints I f ⊆ I.interior M \ closure U := by
  have hf' : ContMDiff I 𝓘(ℝ) 1 f := hf.contMDiff.of_le (by simp)
  -- The difference is locally zero on U, so its differential vanishes on the closure.
  have hsub : closure U ⊆ criticalPoints I (f - f₀) := by
    refine closure_minimal (fun x hx ↦ ?_) (TauCeti.isClosed_criticalPoints (hf'.sub hf₀))
    have hzero : (f - f₀) =ᶠ[𝓝 x] fun _ ↦ 0 :=
      (hU.eventually_mem hx).mono fun _ hy ↦ sub_eq_zero.mpr (he hy)
    rw [hzero.mem_criticalPoints_iff, criticalPoints_const]
    exact mem_univ _
  intro x hx
  refine ⟨hf.criticalPoints_subset_interior hx, fun hxU ↦ hreg.notMem_of_mem_left hxU ?_⟩
  have hd := mem_criticalPoints.mp (hsub hxU)
  rw [mvfderiv_sub (hf'.mdifferentiableAt one_ne_zero) (hf₀.mdifferentiableAt one_ne_zero),
    sub_eq_zero] at hd
  exact mem_criticalPoints.mpr (hd.symm.trans (mem_criticalPoints.mp hx))

variable [IsManifold I ∞ M] [CompactSpace M] [LocallyCompactSpace M]

/-- **Uniform interior for a compact set of parameters.** A family of relative triad functions
admits a compact region away from the boundary and the frozen closure whose interior contains
every critical point of every slice. The containment persists on a weak Whitney neighbourhood
of the family, including perturbations that need not be triad functions. -/
theorem exists_isCompact_subset_interior_diff_closure_of_isTriadFunction
    {E' H' P : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [LocallyCompactSpace E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace P] [ChartedSpace H' P]
    [IsManifold J ∞ P] {S : Set P} (hS : IsCompact S)
    {F : C^∞⟮J.prod I, P × M; 𝓘(ℝ), ℝ⟯}
    (hF : ∀ p ∈ S, IsTriadFunction I V₀ V₁ fun x ↦ F (p, x))
    (hU : IsOpen U) (he : ∀ p ∈ S, EqOn (fun x ↦ F (p, x)) f₀ U)
    (hf₀ : ContMDiff I 𝓘(ℝ) 1 f₀) (hreg : Disjoint (closure U) (criticalPoints I f₀)) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ I.interior M \ closure U ∧
      ∀ᶠ G in 𝓝 F, ∀ p ∈ S, criticalPoints I (fun x ↦ G (p, x)) ⊆ interior K := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨∅, isCompact_empty, empty_subset _, Eventually.of_forall fun _ _ _ ↦
      fun x ↦ isEmptyElim x⟩
  have := LocallyCompactSpace.of_locallyCompact_manifold M I
  have hc := (F.contMDiff.of_le (show 1 ≤ ∞ by simp)).isCompact_biUnion_criticalPoints hS
  have ho : IsOpen (I.interior M \ closure U) :=
    (I.isOpen_interior (n := ∞) (by simp)).sdiff isClosed_closure
  obtain ⟨K, hK, hcrit, hsub⟩ := exists_compact_between hc ho
    (iUnion₂_subset fun p hp ↦ (hF p hp).criticalPoints_subset_interior_diff_closure
      hU (he p hp) hf₀ hreg)
  refine ⟨K, hK, hsub,
    (isOpen_setOf_forall_criticalPoints_curry_subset (I := I) (J := J) (n := ∞)
      (by simp) hS isOpen_interior).mem_nhds ?_⟩
  exact fun p hp ↦ (subset_iUnion₂ p hp).trans hcrit

/-- **Uniform interior for a relative triad path.** Suppose the path is constant before
`a` and after `b`. There is a compact subset of the unfrozen interior containing in its
interior all slice critical points at all real times, even after sufficiently small
perturbations fixed outside `(a, b)`. The original path is included by
`Filter.Eventually.self_of_nhds`. -/
theorem exists_isCompact_subset_interior_diff_closure_of_isTriadFunction_path
    {a b : ℝ} (hab : a ≤ b) {F : C^∞⟮𝓘(ℝ).prod I, ℝ × M; 𝓘(ℝ), ℝ⟯}
    (ha : ∀ t ≤ a, ∀ x, F (t, x) = F (a, x)) (hb : ∀ t ≥ b, ∀ x, F (t, x) = F (b, x))
    (hF : ∀ t ∈ Icc a b, IsTriadFunction I V₀ V₁ fun x ↦ F (t, x))
    (hU : IsOpen U) (he : ∀ t ∈ Icc a b, EqOn (fun x ↦ F (t, x)) f₀ U)
    (hf₀ : ContMDiff I 𝓘(ℝ) 1 f₀) (hreg : Disjoint (closure U) (criticalPoints I f₀)) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ I.interior M \ closure U ∧
      ∀ᶠ G in 𝓝 F, (∀ t ∉ Ioo a b, ∀ x, G (t, x) = F (t, x)) →
        ∀ t, criticalPoints I (fun x ↦ G (t, x)) ⊆ interior K := by
  obtain ⟨K, hK, hsub, hnear⟩ := exists_isCompact_subset_interior_diff_closure_of_isTriadFunction
    (F := F) isCompact_Icc hF hU he hf₀ hreg
  refine ⟨K, hK, hsub, ?_⟩
  filter_upwards [hnear] with G hG hfix t
  by_cases ht : t ∈ Ioo a b
  · exact hG t (Ioo_subset_Icc_self ht)
  rw [funext (hfix t ht)]
  rcases le_or_gt t a with h | h
  · rw [funext (ha t h)]
    exact hnear.self_of_nhds a (left_mem_Icc.mpr hab)
  · rw [funext (hb t (le_of_not_gt fun h' ↦ ht ⟨h, h'⟩))]
    exact hnear.self_of_nhds b (right_mem_Icc.mpr hab)

end TauCeti
