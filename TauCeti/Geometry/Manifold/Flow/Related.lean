/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.IntegralCurve.Interval

/-!
# Naturality of maximal flows under related maps

A differentiable map `f` relating vector fields `X` and `Y` sends each integral curve of `X`
to one of `Y`. Consequently the maximal interval through `x` is contained in the maximal
interval through `f x`. If `Y` has unique integral curves, the maximal flows intertwine
on the source flow domain. Surjectivity of `f` therefore lets completeness descend from
`X` to `Y`, without requiring an inverse or a submersion hypothesis.

Unlike the diffeomorphism case, the flow identity is only asserted on the source domain:
a related map can collapse an escaping trajectory to a stationary point, so the target
flow may exist longer. Outside the source domain its junk value need not intertwine.

A **proper** map rules this out when both fields are `C¹`. Over a compact time interval the
integral curve of `X` through `x` stays in the preimage of a compact arc of the integral curve
of `Y` through `f x`. That preimage is compact, so by the escape lemma the two maximal intervals
coincide (`MDifferentiable.maximalIntegralCurveInterval_eq_of_isProperMap`). Hence the flow
domain of `X` is the preimage of that of `Y`, the flows intertwine at every time, and
completeness lifts from `Y` to `X` (`MDifferentiable.isCompleteVectorField_of_isProperMap`).

Naturality is also local. A map that is differentiable at the points of a trajectory segment of
a `C¹` field `X` and relates `X` to a `C¹` field `Y` there carries this segment to the trajectory
segment of `Y` of the same length, which is therefore defined
(`TauCeti.mem_flowDomain_and_apply_flowOf`). This rests on the fact that an integral curve of a
`C¹` field on a closed time segment is a trajectory of its maximal flow
(`IsMIntegralCurveOn.mem_flowDomain_and_flowOf_eq`): by uniqueness the trajectory follows the
curve while it is defined, so it stays in a compact set and cannot escape before the end. This
is how a time map of one flow that preserves a second field commutes with the flow of that field.

The proofs use `IsMIntegralCurveOn.map_of_mfderiv_eq` and the witness and uniqueness
characterizations of `maximalIntegralCurve`.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 9,
  Proposition 9.6 (naturality of integral curves).
-/

public section

open Function Set
open scoped ContDiff Manifold

namespace MDifferentiable

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {f : M → M'} {X : (x : M) → TangentSpace I x} {Y : (y : M') → TangentSpace I' y}

/-- A differentiable map relating two vector fields can only enlarge the maximal interval
of existence. No uniqueness or regularity assumption on either field is needed. -/
theorem maximalIntegralCurveInterval_subset (hf : MDifferentiable I I' f)
    (hXY : ∀ x, mfderiv I I' f x (X x) = Y (f x)) (x : M) :
    maximalIntegralCurveInterval X x ⊆ maximalIntegralCurveInterval Y (f x) := by
  intro t ht
  obtain ⟨γ, a, b, hγ, hγ0, h0, hta, -⟩ :=
    exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht
  exact (hγ.map_of_mfderiv_eq (fun s _ ↦ hf (γ s)) (fun s _ ↦ hXY (γ s))
    ).subset_maximalIntegralCurveInterval h0 (by rw [comp_apply, hγ0]) hta

/-- Completeness descends through any surjective differentiable map relating the fields.
The map need not be injective, proper, or a submersion. -/
theorem isCompleteVectorField_of_surjective (hf : MDifferentiable I I' f)
    (hsurj : Surjective f) (hXY : ∀ x, mfderiv I I' f x (X x) = Y (f x))
    (hX : IsCompleteVectorField X) : IsCompleteVectorField Y := by
  rw [isCompleteVectorField_iff_maximalIntegralCurveInterval]
  intro y
  obtain ⟨x, rfl⟩ := hsurj y
  apply Set.eq_univ_of_univ_subset
  rw [← hX.maximalIntegralCurveInterval_eq_univ x]
  exact hf.maximalIntegralCurveInterval_subset hXY x

variable [T2Space M'] [IsManifold I' 1 M'] [BoundarylessManifold I' M']

/-- A differentiable map relating `X` to a `C¹` field `Y` intertwines their maximal flows
at every time in the source flow domain. No smoothness of `X` is required. -/
theorem apply_flowOf (hf : MDifferentiable I I' f)
    (hY : CMDiff 1 (fun y ↦ (⟨y, Y y⟩ : TangentBundle I' M')))
    (hXY : ∀ x, mfderiv I I' f x (X x) = Y (f x)) {t : ℝ} {x : M}
    (ht : (t, x) ∈ flowDomain X) :
    f (flowOf X t x) = flowOf Y t (f x) := by
  rw [TauCeti.flowOf_apply, TauCeti.flowOf_apply]
  obtain ⟨γ, a, b, hγ, hγ0, h0, hta, heq⟩ :=
    exists_isMIntegralCurveOn_maximalIntegralCurve_eq (mem_flowDomain.mp ht)
  have hfγ := hγ.map_of_mfderiv_eq (fun s _ ↦ hf (γ s)) (fun s _ ↦ hXY (γ s))
  rw [heq]
  exact ((hfγ.eqOn_maximalIntegralCurve hY h0 (by rw [comp_apply, hγ0])) hta).symm

variable [CompleteSpace E] [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]

/-- **Related integral curves over a proper map live equally long.** If a proper differentiable
map relates a `C¹` field `X` to a `C¹` field `Y`, the maximal integral curve of `X` through `x` is
defined exactly on the maximal interval of the integral curve of `Y` through `f x`. -/
theorem maximalIntegralCurveInterval_eq_of_isProperMap (hf : MDifferentiable I I' f)
    (hfp : IsProperMap f) (hX : CMDiff 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hY : CMDiff 1 (fun y ↦ (⟨y, Y y⟩ : TangentBundle I' M')))
    (hXY : ∀ x, mfderiv I I' f x (X x) = Y (f x)) (x : M) :
    maximalIntegralCurveInterval X x = maximalIntegralCurveInterval Y (f x) := by
  refine (hf.maximalIntegralCurveInterval_subset hXY x).antisymm fun t ht ↦ ?_
  set γ := maximalIntegralCurve Y (f x)
  have h0 := zero_mem_maximalIntegralCurveInterval_of_mem ht
  -- the integral curve of `X` lies over `γ` wherever it is defined
  have hproj (s : ℝ) (hs : s ∈ maximalIntegralCurveInterval X x) :
      f (maximalIntegralCurve X x s) = γ s := by
    simpa only [flowOf_apply] using hf.apply_flowOf hY hXY (mem_flowDomain.2 hs)
  -- so up to time `t` it stays in the compact preimage of the arc `γ [0, t]`
  have hK : IsCompact (f ⁻¹' (γ '' uIcc 0 t)) := hfp.isCompact_preimage
    (isCompact_uIcc.image_of_continuousOn
      ((isMIntegralCurveOn_maximalIntegralCurve hY).continuousOn.mono
        (ordConnected_maximalIntegralCurveInterval.uIcc_subset h0 ht)))
  have hmaps {s : ℝ} (hs : s ∈ maximalIntegralCurveInterval X x) (hst : s ∈ uIcc 0 t) :
      maximalIntegralCurve X x s ∈ f ⁻¹' (γ '' uIcc 0 t) := by
    rw [mem_preimage, hproj s hs]
    exact mem_image_of_mem γ hst
  rcases le_total 0 t with h | h
  · exact mem_maximalIntegralCurveInterval_of_isCompact_of_mapsTo_Ico hX hK h fun s hs ↦
      hmaps hs.1 (Icc_subset_uIcc ⟨hs.2.1, hs.2.2.le⟩)
  · exact mem_maximalIntegralCurveInterval_of_isCompact_of_mapsTo_Ioc hX hK h fun s hs ↦
      hmaps hs.1 (Icc_subset_uIcc' ⟨hs.2.1.le, hs.2.2⟩)

/-- If a proper differentiable map relates a `C¹` field `X` to a `C¹` field `Y`, the flow domain
of `X` is the preimage of that of `Y`. -/
theorem flowDomain_eq_preimage_of_isProperMap (hf : MDifferentiable I I' f)
    (hfp : IsProperMap f) (hX : CMDiff 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hY : CMDiff 1 (fun y ↦ (⟨y, Y y⟩ : TangentBundle I' M')))
    (hXY : ∀ x, mfderiv I I' f x (X x) = Y (f x)) :
    flowDomain X = Prod.map id f ⁻¹' flowDomain Y := by
  ext ⟨t, x⟩
  simp only [mem_flowDomain, mem_preimage, Prod.map_apply, id_eq,
    hf.maximalIntegralCurveInterval_eq_of_isProperMap hfp hX hY hXY]

/-- A proper differentiable map relating a `C¹` field `X` to a `C¹` field `Y` intertwines their
maximal flows at every time `t`, inside and outside the flow domains. -/
theorem apply_flowOf_of_isProperMap (hf : MDifferentiable I I' f) (hfp : IsProperMap f)
    (hX : CMDiff 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hY : CMDiff 1 (fun y ↦ (⟨y, Y y⟩ : TangentBundle I' M')))
    (hXY : ∀ x, mfderiv I I' f x (X x) = Y (f x)) (t : ℝ) (x : M) :
    f (flowOf X t x) = flowOf Y t (f x) := by
  by_cases ht : (t, x) ∈ flowDomain X
  · exact hf.apply_flowOf hY hXY ht
  · have ht' : (t, f x) ∉ flowDomain Y := by
      rwa [hf.flowDomain_eq_preimage_of_isProperMap hfp hX hY hXY] at ht
    rw [flowOf_of_notMem ht, flowOf_of_notMem ht']

/-- Completeness lifts through a proper differentiable map relating a `C¹` field `X` to a
complete `C¹` field `Y`. -/
theorem isCompleteVectorField_of_isProperMap (hf : MDifferentiable I I' f) (hfp : IsProperMap f)
    (hX : CMDiff 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hY : CMDiff 1 (fun y ↦ (⟨y, Y y⟩ : TangentBundle I' M')))
    (hXY : ∀ x, mfderiv I I' f x (X x) = Y (f x)) (hYc : IsCompleteVectorField Y) :
    IsCompleteVectorField X := by
  rw [isCompleteVectorField_iff_maximalIntegralCurveInterval]
  intro x
  rw [hf.maximalIntegralCurveInterval_eq_of_isProperMap hfp hX hY hXY,
    hYc.maximalIntegralCurveInterval_eq_univ]

end MDifferentiable

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [T2Space M'] [IsManifold I' 1 M'] [BoundarylessManifold I' M']
  {f : M → M'} {X : (x : M) → TangentSpace I x} {Y : (y : M') → TangentSpace I' y}

/-- **An integral curve on a closed time segment is a trajectory of the maximal flow.** Let `Y` be
a `C¹` field on a manifold modelled on a complete space, with maximal flow `ψ`. If `γ` is an
integral curve of `Y` on `[[0, t]]` with `γ 0 = y`, then `ψₜ y` is defined and equals `γ t`. -/
theorem _root_.IsMIntegralCurveOn.mem_flowDomain_and_flowOf_eq {γ : ℝ → M'} {t : ℝ} {y : M'}
    (hγ : IsMIntegralCurveOn γ Y (uIcc 0 t))
    (hY : CMDiff 1 (fun y ↦ (⟨y, Y y⟩ : TangentBundle I' M'))) (h0 : γ 0 = y) :
    (t, y) ∈ flowDomain Y ∧ flowOf Y t y = γ t := by
  -- By uniqueness, the trajectory of `Y` through `y` agrees with `γ` wherever it is defined.
  have heq : EqOn (fun τ ↦ flowOf Y τ y) γ ({τ | (τ, y) ∈ flowDomain Y} ∩ uIcc 0 t) :=
    ((isMIntegralCurveOn_flowOf hY y).mono inter_subset_left).eqOn_of_isPreconnected
      (hγ.mono inter_subset_right)
      ((ordConnected_setOf_mem_flowDomain Y y).inter ordConnected_uIcc).isPreconnected
      ⟨mem_flowDomain_zero (hY y), left_mem_uIcc⟩ (fun _ _ ↦ hY _) (by rw [flowOf_zero, h0])
  -- So it stays in the compact set `γ [[0, t]]` and cannot escape before time `t`.
  have hmaps : MapsTo (maximalIntegralCurve Y y) (maximalIntegralCurveInterval Y y ∩ uIcc 0 t)
      (γ '' uIcc 0 t) := fun τ hτ ↦
    ⟨τ, hτ.2, (heq ⟨mem_flowDomain.2 hτ.1, hτ.2⟩).symm.trans (flowOf_apply Y τ y)⟩
  have hK := isCompact_uIcc.image_of_continuousOn hγ.continuousOn
  have ht : (t, y) ∈ flowDomain Y := by
    rw [mem_flowDomain]
    rcases le_total 0 t with h | h
    · exact mem_maximalIntegralCurveInterval_of_isCompact_of_mapsTo_Ico hY hK h
        (hmaps.mono_left (inter_subset_inter_right _ fun τ hτ ↦ Icc_subset_uIcc ⟨hτ.1, hτ.2.le⟩))
    · exact mem_maximalIntegralCurveInterval_of_isCompact_of_mapsTo_Ioc hY hK h
        (hmaps.mono_left (inter_subset_inter_right _ fun τ hτ ↦ Icc_subset_uIcc' ⟨hτ.1.le, hτ.2⟩))
  exact ⟨ht, heq ⟨ht, right_mem_uIcc⟩⟩

/-- **Local naturality of maximal flows.** Let `X` and `Y` be `C¹` fields, with `Y` on a manifold
modelled on a complete space, and let `φ` and `ψ` be their maximal flows. If `φₜ x` is defined and
`f` is differentiable at every point `φ_τ x` with `τ ∈ [[0, t]]` and relates `X` to `Y` there, then
`ψₜ (f x)` is defined and `f (φₜ x) = ψₜ (f x)`. -/
theorem mem_flowDomain_and_apply_flowOf
    (hX : CMDiff 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hY : CMDiff 1 (fun y ↦ (⟨y, Y y⟩ : TangentBundle I' M'))) {t : ℝ} {x : M}
    (ht : (t, x) ∈ flowDomain X)
    (hf : ∀ τ ∈ uIcc 0 t, MDifferentiableAt I I' f (flowOf X τ x))
    (hXY : ∀ τ ∈ uIcc 0 t,
      mfderiv I I' f (flowOf X τ x) (X (flowOf X τ x)) = Y (f (flowOf X τ x))) :
    (t, f x) ∈ flowDomain Y ∧ f (flowOf X t x) = flowOf Y t (f x) := by
  -- The image under `f` of the trajectory segment is an integral curve of `Y` on `[[0, t]]`.
  have h := (((isMIntegralCurveOn_flowOf hX x).mono (uIcc_subset_setOf_mem_flowDomain ht)
      ).map_of_mfderiv_eq hf hXY).mem_flowDomain_and_flowOf_eq hY
    (by rw [comp_apply, flowOf_zero])
  exact ⟨h.1, h.2.symm⟩

end TauCeti
