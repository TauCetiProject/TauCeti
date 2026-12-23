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

The target solution can exist longer than the source solution. If existence at `(t, f x)`
implies existence at `(t, x)`, then `f` intertwines the time-`t` maps at `x` even when neither
solution exists at that time. In that case both maps take their initial values. The comparison
requires `Y` to be `C¹` only at points in the image of `f` on a Hausdorff target, which may have
boundary (`MDifferentiable.apply_flowOf_of_mem_imp`).

Suppose `f` is **proper**, both fields are `C¹`, both manifolds are Hausdorff and boundaryless,
and the source model space is complete. Over a compact time interval in the target domain, the
source curve stays in the preimage of a compact target arc for as long as it exists. That
preimage is compact, so by the escape lemma the two maximal intervals
coincide (`MDifferentiable.maximalIntegralCurveInterval_eq_of_isProperMap`). Hence the flow
domain of `X` is the preimage of that of `Y`, the flows intertwine at every time, and
completeness lifts from `Y` to `X` (`MDifferentiable.isCompleteVectorField_of_isProperMap`).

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

variable [T2Space M'] [IsManifold I' 1 M']

/-- A differentiable map relating `X` to `Y` intertwines the time-`t` maps at `x` whenever
existence at `(t, f x)` implies existence at `(t, x)`. This includes times outside both domains.
Only `Y` needs regularity, and only at points in the image of `f`. -/
theorem apply_flowOf_of_mem_imp (hf : MDifferentiable I I' f)
    (hY : ∀ z, CMDiffAt 1 (fun y ↦ (⟨y, Y y⟩ : TangentBundle I' M')) (f z))
    (hXY : ∀ x, mfderiv I I' f x (X x) = Y (f x)) {t : ℝ} {x : M}
    (h : (t, f x) ∈ flowDomain Y → (t, x) ∈ flowDomain X) :
    f (flowOf X t x) = flowOf Y t (f x) := by
  by_cases ht : (t, x) ∈ flowDomain X
  · rw [mem_flowDomain] at ht
    obtain ⟨γ, a, b, hγ, hγ₀, h₀, htγ, heq⟩ :=
      exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht
    obtain ⟨δ, c, d, hδ, hδ₀, h₀', htδ, heq'⟩ := exists_isMIntegralCurveOn_maximalIntegralCurve_eq
      (hf.maximalIntegralCurveInterval_subset hXY x ht)
    -- Compare the two solution witnesses on the segment, in either time direction.
    have hfγ := hγ.map_of_mfderiv_eq (fun s _ ↦ hf (γ s)) (fun s _ ↦ hXY (γ s))
    rw [flowOf_apply, flowOf_apply, heq, heq']
    exact (hfγ.mono (ordConnected_Ioo.uIcc_subset h₀ htγ)).eqOn_of_isPreconnected
      (hδ.mono (ordConnected_Ioo.uIcc_subset h₀' htδ)) isPreconnected_uIcc left_mem_uIcc
      (fun s _ ↦ hY (γ s)) (by rw [comp_apply, hγ₀, hδ₀]) right_mem_uIcc
  · rw [flowOf_of_notMem ht, flowOf_of_notMem (mt h ht)]

variable [BoundarylessManifold I' M']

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
