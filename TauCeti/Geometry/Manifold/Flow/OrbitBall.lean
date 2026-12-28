/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Data.Set.Function
import TauCeti.Dynamics.Flow.Stable
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Diffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.RadialContraction

/-!
# Embedded balls around backward orbits

Let `γ` be an integral curve, on a half-line `(-∞, T]`, of a vector field `v` on a manifold without
boundary, converging to a point `p` as `t → -∞`. Then the arc consisting of `p` and of the
points of `γ` lies in an embedded open ball, contained in any given open set around the arc
(`TauCeti.exists_isLocalDiffeomorph_insert_image_Iic_subset_image_ball`).

The field is first cut off to a complete field supported in the given open set, without changing it
along the arc. The backward flow of the new field carries the whole arc, after a sufficiently long
time, into a small coordinate ball around `p`, and its inverse carries this ball to the required
one.

## References

* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 8 (isotopies obtained from flows of vector fields).
-/

public section

open Bundle Filter Function Metric Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Small embedded balls.** Every neighbourhood `U` of a point `p` of an `n`-manifold without
boundary contains the image of an injective local diffeomorphism from any given `n`-dimensional
normed space, sending `0` to `p`. -/
theorem exists_isLocalDiffeomorph_injective_apply_zero_eq (hF : finrank ℝ F = finrank ℝ E) (p : M)
    {U : Set M} (hU : U ∈ 𝓝 p) :
    ∃ κ : F → M, IsLocalDiffeomorph 𝓘(ℝ, F) I ∞ κ ∧ Injective κ ∧ range κ ⊆ U ∧ κ 0 = p := by
  obtain ⟨W, hpW, Φ, hWU, hΦ⟩ := exists_diffeomorph_modelSpace (I := I) (n := ∞) le_rfl p hU
  let L : F ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq hF
  let Ψ : F ≃ₘ^∞⟮𝓘(ℝ, F), I⟯ W := L.toDiffeomorph.trans Φ.symm
  refine ⟨Subtype.val ∘ Ψ, ?_, Subtype.val_injective.comp Ψ.injective, ?_, ?_⟩
  · exact (Ψ.isLocalDiffeomorph_comp_diffeomorph_iff le_rfl).2 isLocalDiffeomorph_subtype_val
  · rintro _ ⟨x, rfl⟩
    exact hWU (Ψ x).property
  · have : Ψ 0 = ⟨p, hpW⟩ := by
      rw [← Φ.symm_apply_apply ⟨p, hpW⟩, hΦ]
      simp [Ψ]
    rw [comp_apply, this]

/-- A curve defined on `(-∞, T]` and converging as `t → -∞` traces, together with its limit, a
compact set. -/
private theorem isCompact_insert_image_Iic {Y : Type*} [TopologicalSpace Y] {γ : ℝ → Y} {T : ℝ}
    {p : Y} (hγ : ContinuousOn γ (Iic T)) (hγp : Tendsto γ atBot (𝓝 p)) :
    IsCompact (insert p (γ '' Iic T)) := by
  let : Inhabited (Iic T) := ⟨T, self_mem_Iic⟩
  have h : Tendsto (fun t : Iic T ↦ γ t) (cocompact (Iic T)) (𝓝 p) := by
    rw [cocompact_eq_atBot]
    exact tendsto_comp_val_Iic_atBot.2 hγp
  simpa only [image_eq_range] using h.isCompact_insert_range_of_cocompact hγ.domRestrict

variable [T2Space M]

/-- **A backward orbit and its limit lie in an embedded ball.** Let `v` be a `C¹` vector field on a
manifold without boundary and let `γ` be an integral curve of `v` on `(-∞, T]` converging to a point
`p` as `t → -∞`. Every open set `U` containing `p` and the points `γ t`, `t ≤ T`, contains the
image of an injective `C¹` local diffeomorphism from any given normed space of the dimension of the
manifold, whose unit ball covers `p` and the points `γ t`, `t ≤ T`. -/
theorem exists_isLocalDiffeomorph_insert_image_Iic_subset_image_ball
    (hF : finrank ℝ F = finrank ℝ E) {n : ℕ∞} (hn : 1 ≤ n) {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent n fun x ↦ (⟨x, v x⟩ : TangentBundle I M))
    {γ : ℝ → M} {T : ℝ} (hγ : IsMIntegralCurveOn γ v (Iic T)) {p : M}
    (hγp : Tendsto γ atBot (𝓝 p)) {U : Set M} (hU : IsOpen U) (hpU : p ∈ U)
    (hγU : ∀ t ≤ T, γ t ∈ U) :
    ∃ κ : F → M, IsLocalDiffeomorph 𝓘(ℝ, F) I n κ ∧ Injective κ ∧ range κ ⊆ U ∧
      insert p (γ '' Iic T) ⊆ κ '' ball 0 1 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have : IsManifold I n M := .of_le (n := ∞) (by exact_mod_cast le_top)
  -- The arc is compact, so `v` can be cut off outside `U` without changing it along the arc.
  have hK := isCompact_insert_image_Iic hγ.continuousOn hγp
  obtain ⟨w, hw, hwc, hwv, -, C, -, hCU, hwC⟩ := hK.exists_isCompleteVectorField_eventuallyEq hn hU
    hv.contMDiffOn (insert_subset hpU (image_subset_iff.2 hγU))
  have hγw : IsMIntegralCurveOn γ w (Iic T) := fun t ht ↦ by
    rw [hwv.self_of_nhdsSet _ (mem_insert_of_mem _ (mem_image_of_mem γ ht))]
    exact hγ t ht
  let ψ := globalFlow w (hw.of_le (by exact_mod_cast hn)) hwc
  -- The flow translates the arc in time, so it fixes the limit `p`.
  have hψγ (t : ℝ) (ht : t ≤ T) (s : ℝ) (hs : s ≤ 0) : ψ s (γ t) = γ (s + t) := by
    have h := eqOn_globalFlow_of_isMIntegralCurveOn (hw.of_le (by exact_mod_cast hn)) hwc
      ((hγw.comp_add t).mono (s' := Iic 0) fun s (hs : s ≤ 0) ↦ by
        simpa using add_le_add hs ht) isPreconnected_Iic self_mem_Iic hs
    rw [comp_apply, comp_apply, zero_add] at h
    exact h.symm
  have hψp (s : ℝ) : ψ s p = p := by
    refine Flow.fixed_of_mem_unstableSet (y := γ T) (Flow.mem_unstableSet.2 ?_) s
    exact (hγp.comp (tendsto_atBot_add_const_right atBot T tendsto_id)).congr'
      ((eventually_le_atBot 0).mono fun s hs ↦ (hψγ T le_rfl s hs).symm)
  obtain ⟨κ, hκ, hκi, hκU, hκ₀⟩ :=
    exists_isLocalDiffeomorph_injective_apply_zero_eq (I := I) hF p (hU.mem_nhds hpU)
  have hball : κ '' ball 0 1 ∈ 𝓝 p :=
    (hκ.isOpenMap _ isOpen_ball).mem_nhds ⟨0, mem_ball_self one_pos, hκ₀⟩
  obtain ⟨S, hS⟩ := eventually_atBot.1 (hγp.eventually hball)
  -- After the time `s` the arc lies in the small ball.
  set s := min (S - T) 0
  let Φ := globalFlowDiffeomorph hwc hn hw s
  have hΦ (x : M) : Φ x = ψ s x := globalFlowDiffeomorph_apply hwc hn hw s x
  refine ⟨Φ.symm ∘ κ, ?_, Φ.symm.injective.comp hκi, ?_, ?_⟩
  · exact (Φ.symm.isLocalDiffeomorph_diffeomorph_comp_iff le_rfl).2
      (hκ.of_le (by exact_mod_cast le_top))
  · rintro _ ⟨x, rfl⟩
    refine (Φ.symm.injective.apply_mem_iff_of_eq_self (K := C) (fun y hy ↦ ?_) hCU _).2
      (hκU (mem_range_self x))
    exact (Φ.toEquiv.symm_apply_eq).2
      ((hΦ y).trans ((forall_globalFlow_eq_self_iff _ hwc y).2 (hwC y hy) s)).symm
  · intro x hx
    obtain ⟨y, hy, hxy⟩ : Φ x ∈ κ '' ball 0 1 := by
      rw [hΦ]
      rcases hx with rfl | ⟨t, ht, rfl⟩
      · rw [hψp]
        exact mem_of_mem_nhds hball
      · rw [hψγ t ht s (min_le_right _ _)]
        exact hS _ (by linarith [min_le_left (S - T) 0, mem_Iic.1 ht])
    exact ⟨y, hy, by rw [comp_apply, hxy, Φ.symm_apply_apply]⟩

end TauCeti
