/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Topology.Order.Interval.Basic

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

Naturality is also local. A map differentiable on an open set `U` and relating a `C¹` field `X`
to a `C¹` field `Y` there carries each trajectory segment of `X` inside `U` to the trajectory
segment of `Y` of the same length, which is therefore defined
(`MDifferentiableOn.mem_flowDomain_and_apply_flowOf`). This is how a time map of one flow that
preserves a second field commutes with the flow of that field.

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

namespace MDifferentiableOn

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [T2Space M'] [IsManifold I' 1 M'] [BoundarylessManifold I' M']
  {f : M → M'} {X : (x : M) → TangentSpace I x} {Y : (y : M') → TangentSpace I' y}

/-- **Local naturality of maximal flows.** Let `f` be differentiable on an open set `U` and relate
a `C¹` field `X` to a `C¹` field `Y` on `U`. If the trajectory of `X` through `x` is defined at
time `t` and lies in `U` at every time between `0` and `t`, then the trajectory of `Y` through
`f x` is defined at time `t`, and `f (φₜ x) = ψₜ (f x)`, where `φ` and `ψ` are the maximal flows
of `X` and `Y`. -/
theorem mem_flowDomain_and_apply_flowOf {U : Set M} (hf : MDifferentiableOn I I' f U)
    (hU : IsOpen U) (hX : CMDiff 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hY : CMDiff 1 (fun y ↦ (⟨y, Y y⟩ : TangentBundle I' M')))
    (hXY : ∀ y ∈ U, mfderiv I I' f y (X y) = Y (f y)) {t : ℝ} {x : M}
    (ht : (t, x) ∈ flowDomain X) (htU : MapsTo (fun τ ↦ flowOf X τ x) (uIcc 0 t) U) :
    (t, f x) ∈ flowDomain Y ∧ f (flowOf X t x) = flowOf Y t (f x) := by
  -- The times at which the trajectory through `x` is defined and lies in `U` form an open set
  -- containing `[[0, t]]`, hence an open interval `Ioo c d` around `[[0, t]]`.
  have hJ : IsOpen {τ : ℝ | (τ, x) ∈ flowDomain X ∧ flowOf X τ x ∈ U} :=
    (isMIntegralCurveOn_flowOf hX x).continuousOn.isOpen_inter_preimage
      (by simpa only [mem_flowDomain, ofPred_mem_eq] using isOpen_maximalIntegralCurveInterval) hU
  obtain ⟨c, d, hcd, hcdJ⟩ := hJ.exists_Ioo_subset_of_uIcc_subset fun τ hτ ↦
    ⟨uIcc_subset_setOf_mem_flowDomain ht hτ, htU hτ⟩
  -- On `Ioo c d`, the image under `f` of the trajectory is an integral curve of `Y`.
  have hγ : IsMIntegralCurveOn (f ∘ fun τ ↦ flowOf X τ x) Y (Ioo c d) :=
    ((isMIntegralCurveOn_flowOf hX x).mono fun τ hτ ↦ (hcdJ hτ).1).map_of_mfderiv_eq
      (fun τ hτ ↦ hf.mdifferentiableAt (hU.mem_nhds (hcdJ hτ).2)) fun τ hτ ↦ hXY _ (hcdJ hτ).2
  have h0 : (0 : ℝ) ∈ Ioo c d := hcd left_mem_uIcc
  have hx : (f ∘ fun τ ↦ flowOf X τ x) 0 = f x := by rw [comp_apply, flowOf_zero]
  have htcd : t ∈ Ioo c d := hcd right_mem_uIcc
  refine ⟨mem_flowDomain.2 (hγ.subset_maximalIntegralCurveInterval h0 hx htcd), ?_⟩
  rw [flowOf_apply Y t (f x), hγ.eqOn_maximalIntegralCurve hY h0 hx htcd, comp_apply]

end MDifferentiableOn
