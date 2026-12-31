/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.Compact
import TauCeti.Topology.MetricSpace.HausdorffDistance

/-!
# Uniform inverse bounds near compact families

A continuous family of bounded operators which is invertible on a compact parameter slice
remains invertible on a common neighborhood of that slice, with a uniform operator-norm bound
on its inverses (`IsCompact.exists_mem_nhdsSet_isInvertible_norm_inverse_le`). Only the domain of
the operators needs to be complete.

A continuous family of bounded operators is uniformly bounded on a compact parameter set
(`IsCompact.exists_forall_norm_apply_le_mul_norm`).

A continuous family of bounded operators with a continuous family of left inverses moves norms
by a uniformly bounded factor in both directions on a compact parameter set
(`IsCompact.exists_norm_apply_le_and_norm_le`).

Invertibility at the zeros of a map `d` is uniform on a compact set: if `A x` is invertible
wherever `d x = 0` on a compact `K`, with `d` and `A` continuous on `K`, then every operator close
to `A x` at a point `x ∈ K` where `d x` is small is invertible
(`IsCompact.exists_pos_forall_isInvertible_of_norm_le`). This is the case of the open set of
invertible operators from a Banach space in `IsCompact.exists_pos_forall_mem_of_norm_le`. This
drives the persistence of nondegenerate critical points and fixed points under small
perturbations.
-/

public section

open Filter Set Topology

namespace IsCompact

variable {𝕜 X Y E F : Type*} [NontriviallyNormedField 𝕜]
  [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Invertibility on a compact parameter slice `K × {y₀}` persists on a product `U × V` of
neighborhoods of `K` and of `y₀`, with uniformly bounded inverses. The compact set may be empty. -/
theorem exists_mem_nhdsSet_isInvertible_norm_inverse_le {K : Set X} (hK : IsCompact K)
    (L : X × Y → E →L[𝕜] F) (y₀ : Y)
    (hL : ∀ x ∈ K, ContinuousAt L (x, y₀))
    (hinv : ∀ x ∈ K, (L (x, y₀)).IsInvertible) :
    ∃ U ∈ 𝓝ˢ K, ∃ V ∈ 𝓝 y₀, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ U, ∀ y ∈ V, (L (x, y)).IsInvertible ∧ ‖(L (x, y)).inverse‖ ≤ C := by
  have hcont : ContinuousOn (fun x ↦ ‖(L (x, y₀)).inverse‖) K := by
    intro x hx
    have hi : ContinuousAt (fun A : E →L[𝕜] F ↦ A.inverse) (L (x, y₀)) :=
      ((hinv x hx).contDiffAt_map_inverse (n := 0)).continuousAt
    have hslice : ContinuousAt (fun x : X ↦ L (x, y₀)) x :=
      (hL x hx).comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl
    exact (hi.comp_of_eq hslice rfl).norm.continuousWithinAt
  obtain ⟨M, hM⟩ := hK.bddAbove_image hcont
  let C := max 0 M + 1
  have hnear : {z : X × Y | (L z).IsInvertible ∧ ‖(L z).inverse‖ < C} ∈
      (𝓝ˢ K) ×ˢ 𝓝 y₀ := by
    apply hK.mem_nhdsSet_prod_of_forall
    intro x hx
    rw [← nhds_prod_eq]
    have hnorm : ContinuousAt (fun z ↦ ‖(L z).inverse‖) (x, y₀) :=
      (((hinv x hx).contDiffAt_map_inverse (n := 0)).continuousAt.comp (hL x hx)).norm
    have hlt : ‖(L (x, y₀)).inverse‖ < C :=
      ((hM (mem_image_of_mem _ hx)).trans (le_max_right 0 M)).trans_lt (lt_add_one _)
    exact ((hL x hx).eventually (hinv x hx).eventually_nhds).and
      (hnorm.eventually (gt_mem_nhds hlt))
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.1 hnear
  exact ⟨U, hU, V, hV, C, by positivity, fun x hx y hy ↦ (hUV ⟨hx, hy⟩).imp_right le_of_lt⟩

/-- Invertibility on a compact parameter slice gives a common neighborhood in the other
parameter, with uniformly bounded inverses. The compact set may be empty. -/
theorem exists_mem_nhds_isInvertible_norm_inverse_le {K : Set X} (hK : IsCompact K)
    (L : X × Y → E →L[𝕜] F) (y₀ : Y)
    (hL : ∀ x ∈ K, ContinuousAt L (x, y₀))
    (hinv : ∀ x ∈ K, (L (x, y₀)).IsInvertible) :
    ∃ V ∈ 𝓝 y₀, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ K, ∀ y ∈ V, (L (x, y)).IsInvertible ∧ ‖(L (x, y)).inverse‖ ≤ C := by
  obtain ⟨U, hU, V, hV, C, hC, hUV⟩ :=
    hK.exists_mem_nhdsSet_isInvertible_norm_inverse_le L y₀ hL hinv
  exact ⟨V, hV, C, hC, fun x hx ↦ hUV x (subset_of_mem_nhdsSet hU hx)⟩

/-- On a compact parameter set `K` where `Φ (S x)` is invertible, if `Φ` is continuous and `S` and
`J` are continuous on `K`, then `Φ (S x - δ • J x)` remains invertible with uniformly bounded
inverses for all sufficiently small real weights `δ`. -/
theorem exists_pos_isInvertible_map_sub_smul_norm_inverse_le
    {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [Module ℝ M] [ContinuousSMul ℝ M]
    {K : Set X} (hK : IsCompact K) {Φ : M → E →L[𝕜] F} (hΦ : Continuous Φ)
    (S J : X → M) (hS : ContinuousOn S K) (hJ : ContinuousOn J K)
    (hinv : ∀ x ∈ K, (Φ (S x)).IsInvertible) :
    ∃ ε > 0, ∃ C ≥ 0, ∀ x ∈ K, ∀ δ : ℝ, |δ| ≤ ε →
      (Φ (S x - δ • J x)).IsInvertible ∧ ‖(Φ (S x - δ • J x)).inverse‖ ≤ C := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let L : K × ℝ → E →L[𝕜] F := fun z ↦ Φ (S z.1 - z.2 • J z.1)
  have hL : Continuous L :=
    hΦ.comp ((hS.domRestrict.comp continuous_fst).sub
      (continuous_snd.smul (hJ.domRestrict.comp continuous_fst)))
  obtain ⟨V, hV, C, hC, hbound⟩ :=
    isCompact_univ.exists_mem_nhds_isInvertible_norm_inverse_le L 0
      (fun _ _ ↦ hL.continuousAt) (by
        intro p _
        dsimp only [L]
        rw [zero_smul ℝ (J p), sub_zero]
        exact hinv p p.property)
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨r / 2, by positivity, C, hC, fun x hx δ hδ ↦ hbound ⟨x, hx⟩ (mem_univ _) δ (hrV ?_)⟩
  simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hδ.trans_lt (half_lt_self hr)

end IsCompact

/-- **Invertibility near the zeros of a map is uniform on a compact set.**

Let `d` and `A` be continuous on a compact set `K`, where `A` takes values in the operators from a
Banach space, and let `A x` be invertible at every zero `x ∈ K` of `d`. Then there is `δ > 0` such
that, at every point `x ∈ K` with `‖d x‖ ≤ δ`, every operator within `δ` of `A x` is invertible. -/
theorem IsCompact.exists_pos_forall_isInvertible_of_norm_le {𝕜 X F E G : Type*}
    [NontriviallyNormedField 𝕜] [TopologicalSpace X] [NormedAddCommGroup F] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] [NormedAddCommGroup G] [NormedSpace 𝕜 G] {K : Set X}
    (hK : IsCompact K) {d : X → F} {A : X → E →L[𝕜] G} (hd : ContinuousOn d K)
    (hA : ContinuousOn A K) (h : ∀ x ∈ K, d x = 0 → (A x).IsInvertible) :
    ∃ δ > 0, ∀ x ∈ K, ∀ T : E →L[𝕜] G, ‖d x‖ ≤ δ → ‖T - A x‖ ≤ δ → T.IsInvertible := by
  obtain ⟨δ, hδ, hO⟩ := hK.exists_pos_forall_mem_of_norm_le hd hA
    ContinuousLinearMap.isOpen_setOfPred_isInvertible h
  exact ⟨δ, hδ, fun x hx T hdx hT ↦ hO x hx T hdx (by rwa [dist_eq_norm])⟩

namespace IsCompact

variable {𝕜 X E F : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace X]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- On a compact parameter set, a continuous family of operators is uniformly bounded: some
`A ≥ 0` has `‖L x v‖ ≤ A ‖v‖` for every `x ∈ K` and every `v`. -/
theorem exists_forall_norm_apply_le_mul_norm {K : Set X} (hK : IsCompact K)
    {L : X → E →L[𝕜] F} (hL : ContinuousOn L K) :
    ∃ A, 0 ≤ A ∧ ∀ x ∈ K, ∀ v, ‖L x v‖ ≤ A * ‖v‖ := by
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hL
  exact ⟨|A|, abs_nonneg A, fun x hx v ↦ (L x).le_of_opNorm_le ((hA x hx).trans (le_abs_self A)) v⟩

/-- On a compact parameter set, a continuous family of operators `L x` with a continuous family of
left inverses `Linv x` changes norms by a uniformly bounded factor: `‖L x v‖` and `‖v‖` are
comparable uniformly in `x`, since the norms of `L` and `Linv` are bounded there. -/
theorem exists_norm_apply_le_and_norm_le {K : Set X} (hK : IsCompact K) {L : X → E →L[𝕜] F}
    {Linv : X → F →L[𝕜] E} (hL : ContinuousOn L K) (hLinv : ContinuousOn Linv K)
    (hLL : ∀ x ∈ K, (Linv x).comp (L x) = ContinuousLinearMap.id 𝕜 E) :
    ∃ c, 1 ≤ c ∧ ∀ x ∈ K, ∀ v, ‖L x v‖ ≤ c * ‖v‖ ∧ ‖v‖ ≤ c * ‖L x v‖ := by
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hL.norm
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hLinv.norm
  refine ⟨max 1 (max A B), le_max_left _ _, fun x hx v ↦ ⟨?_, ?_⟩⟩
  · have hAx : ‖L x‖ ≤ max 1 (max A B) :=
      (by simpa using hA _ hx : ‖L x‖ ≤ A).trans ((le_max_left A B).trans (le_max_right 1 _))
    exact ((L x).le_opNorm v).trans (mul_le_mul_of_nonneg_right hAx (norm_nonneg _))
  · have hBx : ‖Linv x‖ ≤ max 1 (max A B) :=
      (by simpa using hB _ hx : ‖Linv x‖ ≤ B).trans ((le_max_right A B).trans (le_max_right 1 _))
    calc ‖v‖ = ‖Linv x (L x v)‖ := by
          rw [← ContinuousLinearMap.comp_apply, hLL x hx, ContinuousLinearMap.id_apply]
      _ ≤ ‖Linv x‖ * ‖L x v‖ := (Linv x).le_opNorm _
      _ ≤ max 1 (max A B) * ‖L x v‖ := mul_le_mul_of_nonneg_right hBx (norm_nonneg _)

end IsCompact
