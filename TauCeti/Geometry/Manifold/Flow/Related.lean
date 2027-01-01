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
interval through `f x`; for this inclusion it suffices that `f` carries the integral curves of `X`
through `x` to integral curves of `Y` (`TauCeti.maximalIntegralCurveInterval_subset_of_comp`).
If `Y` has unique integral curves, the maximal flows intertwine
on the source flow domain. Surjectivity of `f` therefore lets completeness descend from
`X` to `Y`, without requiring an inverse or a submersion hypothesis.

The target solution can exist longer than the source solution. If existence at `(t, f x)`
implies existence at `(t, x)`, then `f` intertwines the time-`t` maps at `x` even when neither
solution exists at that time. In that case both maps take their initial values. The comparison
requires `Y` to be `C¹` only at points in the image of `f` on a Hausdorff target, which may have
boundary (`MDifferentiable.apply_flowOf_of_mem_imp`).

Suppose `f` is **proper**, both fields are `C¹`, both manifolds are Hausdorff, and the source is
boundaryless with complete model space. Over a compact time interval in the target domain, the
source curve stays in the preimage of a compact target arc for as long as it exists. That
preimage is compact, so by the escape lemma the two maximal intervals
coincide (`MDifferentiable.maximalIntegralCurveInterval_eq_of_isProperMap`). Hence the flow
domain of `X` is the preimage of that of `Y`, the flows intertwine at every time, and
completeness lifts from `Y` to `X` (`MDifferentiable.isCompleteVectorField_of_isProperMap`).

For local naturality on closed segments, suppose that the target is boundaryless and modelled on
a complete normed space. A map that is differentiable at the points of a trajectory segment of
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

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {f : M → M'} {X : (x : M) → TangentSpace I x} {Y : (y : M') → TangentSpace I' y}

namespace TauCeti

/-- If `f` carries every integral curve of `X` through `x` on an open interval around `0` to an
integral curve of `Y`, the maximal interval of existence of `X` at `x` is contained in that of `Y`
at `f x`. Nothing is assumed about `f`, `X` or `Y` away from these curves. -/
theorem maximalIntegralCurveInterval_subset_of_comp {x : M}
    (h : ∀ (γ : ℝ → M) (a b : ℝ), IsMIntegralCurveOn γ X (Ioo a b) → γ 0 = x →
      0 ∈ Ioo a b → IsMIntegralCurveOn (f ∘ γ) Y (Ioo a b)) :
    maximalIntegralCurveInterval X x ⊆ maximalIntegralCurveInterval Y (f x) := by
  intro t ht
  obtain ⟨γ, a, b, hγ, hγ0, h0, hta, -⟩ :=
    exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht
  exact (h γ a b hγ hγ0 h0).subset_maximalIntegralCurveInterval h0 (by rw [comp_apply, hγ0]) hta

end TauCeti

namespace MDifferentiable

open TauCeti

/-- A differentiable map relating two vector fields can only enlarge the maximal interval
of existence. No uniqueness or regularity assumption on either field is needed. -/
theorem maximalIntegralCurveInterval_subset (hf : MDifferentiable I I' f)
    (hXY : ∀ x, mfderiv I I' f x (X x) = Y (f x)) (x : M) :
    maximalIntegralCurveInterval X x ⊆ maximalIntegralCurveInterval Y (f x) :=
  maximalIntegralCurveInterval_subset_of_comp fun γ _ _ hγ _ _ ↦
    hγ.map_of_mfderiv_eq (fun s _ ↦ hf (γ s)) (fun s _ ↦ hXY (γ s))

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

variable [T2Space M'] [IsManifold I' 1 M']

/-- A related map intertwines flows when the target field is `C¹` along the images of the
source solutions between times zero and `t`, provided existence at `(t, f x)` implies existence
at `(t, x)`. This also covers the case when neither flow is defined. -/
theorem apply_flowOf_of_contMDiffAt_along (hf : MDifferentiable I I' f) {t : ℝ} {x : M}
    (hY : ∀ γ : ℝ → M, IsMIntegralCurveOn γ X (uIcc 0 t) → γ 0 = x → ∀ u ∈ uIcc 0 t,
      CMDiffAt 1 (fun y ↦ (⟨y, Y y⟩ : TangentBundle I' M')) (f (γ u)))
    (hXY : ∀ x, mfderiv I I' f x (X x) = Y (f x))
    (h : (t, f x) ∈ flowDomain Y → (t, x) ∈ flowDomain X) :
    f (flowOf X t x) = flowOf Y t (f x) := by
  by_cases ht : (t, x) ∈ flowDomain X
  · obtain ⟨γ, a, b, hγ, hγ₀, h₀, htγ, heq⟩ :=
      exists_isMIntegralCurveOn_maximalIntegralCurve_eq (mem_flowDomain.1 ht)
    have hseg := hγ.mono (ordConnected_Ioo.uIcc_subset h₀ htγ)
    have hfγ := hγ.map_of_mfderiv_eq (fun s _ ↦ hf (γ s)) (fun s _ ↦ hXY (γ s))
    have hx : (f ∘ γ) 0 = f x := by rw [comp_apply, hγ₀]
    rw [flowOf_apply, flowOf_apply, heq]
    exact ((hfγ.mono (ordConnected_Ioo.uIcc_subset h₀ htγ)).eqOn_maximalIntegralCurve_of_contMDiffAt
      isPreconnected_uIcc (fun u hu ↦ hY γ hseg hγ₀ u hu.1) left_mem_uIcc hx
      ⟨right_mem_uIcc, hfγ.subset_maximalIntegralCurveInterval h₀ hx htγ⟩).symm
  · rw [flowOf_of_notMem ht, flowOf_of_notMem (mt h ht)]

/-- A differentiable map relating `X` to `Y` intertwines the time-`t` maps at `x` whenever
existence at `(t, f x)` implies existence at `(t, x)`. This includes times outside both domains.
Only `Y` needs regularity, and only at points in the image of `f`. -/
theorem apply_flowOf_of_mem_imp (hf : MDifferentiable I I' f)
    (hY : ∀ z, CMDiffAt 1 (fun y ↦ (⟨y, Y y⟩ : TangentBundle I' M')) (f z))
    (hXY : ∀ x, mfderiv I I' f x (X x) = Y (f x)) {t : ℝ} {x : M}
    (h : (t, f x) ∈ flowDomain Y → (t, x) ∈ flowDomain X) :
    f (flowOf X t x) = flowOf Y t (f x) :=
  hf.apply_flowOf_of_contMDiffAt_along (fun γ _ _ u _ ↦ hY (γ u)) hXY h

/-- A differentiable map relating `X` to a `C¹` field `Y` intertwines their maximal flows
at every time in the source flow domain. No smoothness of `X` is required. -/
theorem apply_flowOf (hf : MDifferentiable I I' f)
    (hY : CMDiff 1 (fun y ↦ (⟨y, Y y⟩ : TangentBundle I' M')))
    (hXY : ∀ x, mfderiv I I' f x (X x) = Y (f x)) {t : ℝ} {x : M}
    (ht : (t, x) ∈ flowDomain X) :
    f (flowOf X t x) = flowOf Y t (f x) :=
  hf.apply_flowOf_of_mem_imp (fun _ ↦ hY.contMDiffAt) hXY (fun _ ↦ ht)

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
    f (flowOf X t x) = flowOf Y t (f x) :=
  hf.apply_flowOf_of_mem_imp (fun _ ↦ hY.contMDiffAt) hXY fun ht ↦ by
    rwa [hf.flowDomain_eq_preimage_of_isProperMap hfp hX hY hXY]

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

end

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [T2Space M'] [IsManifold I' 1 M'] [BoundarylessManifold I' M']
  {f : M → M'} {X : (x : M) → TangentSpace I x} {Y : (y : M') → TangentSpace I' y}

/-- **Local naturality of maximal flows.** Let `X` and `Y` be `C¹` fields, with `Y` on a
boundaryless Banach manifold, and let `φ` and `ψ` be their maximal flows. If `φₜ x` is defined and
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
