/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Related
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Geometry.Manifold.Submersion.EhresmannConnection.VectorField
public import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Homogeneity

/-!
# Flows of horizontal lifts and the transport of fibres

Let `D` be an Ehresmann connection on a map `f : P → B` between boundaryless manifolds, and let
`X^h` be the horizontal lift of a `C¹` vector field `X` on `B`
(`TauCeti.IsEhresmannConnection.horizontalLiftField`). As `X^h` is `f`-related to `X`, its integral
curves project to integral curves of `X`. If `f` is **proper**, the converse holds as far as
existence goes: an integral curve of `X^h` stays, over each compact time interval, in the
preimage of a compact arc of an integral curve of `X`, which is compact, so by the escape lemma it
lives as long as the integral curve of `X` below it. Hence the maximal integral curves of `X^h`
and of `X` have the same intervals of existence
(`TauCeti.IsEhresmannConnection.maximalIntegralCurveInterval_horizontalLiftField`), the flows are
intertwined at every time, `f ∘ φ^(X^h)_t = φ^X_t ∘ f`
(`TauCeti.IsEhresmannConnection.apply_flowOf_horizontalLiftField`), and the horizontal lift of a
complete vector field is complete
(`TauCeti.IsEhresmannConnection.isCompleteVectorField_horizontalLiftField`). No compactness of
`P` and no completeness of the connection is assumed: properness of `f` replaces both. Without it
the lifts can escape in finite time, as for the first projection of `ℝ² \ {0}` onto `ℝ`.

Since the time-`t` map of the lifted flow covers that of `X`, it carries the fibre `f⁻¹(b)` onto
the fibre `f⁻¹(φ^X_t b)`. On a connected base any point `x` is carried to any other point `y` by
the time-one flow of a compactly supported smooth vector field (Milnor's homogeneity lemma,
`TauCeti.exists_flowOf_one_eq`). Lifting that field gives, for a proper smooth submersion `f`
onto a connected base, a diffeomorphism `Φ` of `P` covering a diffeomorphism `ψ` of `B` with
`ψ x = y` (`Manifold.IsSubmersion.exists_diffeomorph_semiconj`), so that `Φ` carries the fibre
`f⁻¹(x)` onto the fibre `f⁻¹(y)`
(`Manifold.IsSubmersion.exists_diffeomorph_image_preimage_singleton_eq`). In particular all fibres
of a proper submersion onto a connected base are homeomorphic
(`Manifold.IsSubmersion.nonempty_homeomorph_preimage_singleton`). This is the fibre comparison
in Ehresmann's fibration theorem; its local triviality is not proved here.

## Main results

* `TauCeti.IsEhresmannConnection.maximalIntegralCurveInterval_horizontalLiftField`: over a proper
  map, a vector field and its horizontal lift have the same maximal intervals of existence.
* `TauCeti.IsEhresmannConnection.apply_flowOf_horizontalLiftField`: the flow of the lift covers
  the flow of the field.
* `TauCeti.IsEhresmannConnection.isCompleteVectorField_horizontalLiftField`: over a proper map,
  horizontal lifts of complete vector fields are complete.
* `Manifold.IsSubmersion.exists_diffeomorph_semiconj`: over a connected base, a proper smooth
  submersion has diffeomorphisms of its source covering diffeomorphisms of the base which move a
  given point to any other point.
* `Manifold.IsSubmersion.exists_diffeomorph_image_preimage_singleton_eq`,
  `Manifold.IsSubmersion.nonempty_homeomorph_preimage_singleton`: any two fibres of a proper
  smooth submersion onto a connected base are carried onto each other by a diffeomorphism of the
  source, and are homeomorphic.

## References

* C. Ehresmann, *Les connexions infinitésimales dans un espace fibré différentiable*, Colloque de
  topologie (espaces fibrés), Bruxelles (1950), 29–55.
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer
  (1993), Lemma 9.2 and §9.9 (complete connections and Ehresmann's fibration theorem).
* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia
  (1965), §4, Homogeneity Lemma.
-/

public section

open Set Function Manifold
open scoped Manifold ContDiff

namespace TauCeti.IsEhresmannConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [T2Space P] [IsManifold I 1 P]
  [BoundarylessManifold I P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {B : Type*} [TopologicalSpace B] [ChartedSpace G B] [T2Space B] [IsManifold J 1 B]
  [BoundarylessManifold J B]
  {n : ℕ∞ω} {f : P → B} {D : Π x : P, Submodule ℝ (TangentSpace I x)}
  (hD : IsEhresmannConnection I J n f D) {X : Π b : B, TangentSpace J b}

include hD

/-- **Lifted integral curves live as long as the curves below them.** Over a proper map, the
maximal integral curve of the horizontal lift `X^h` through `x` is defined exactly on the maximal
interval of the integral curve of `X` through `f x`. -/
theorem maximalIntegralCurveInterval_horizontalLiftField (hfp : IsProperMap f)
    (hX : CMDiff 1 (T% X)) (hXh : CMDiff 1 (T% (hD.horizontalLiftField X))) (x : P) :
    maximalIntegralCurveInterval (hD.horizontalLiftField X) x =
      maximalIntegralCurveInterval X (f x) := by
  refine (hD.mdifferentiable.maximalIntegralCurveInterval_subset
    (hD.mfderiv_horizontalLiftField X) x).antisymm fun t ht ↦ ?_
  set γ := maximalIntegralCurve X (f x)
  have h0 := zero_mem_maximalIntegralCurveInterval_of_mem ht
  -- the lifted curve lies over `γ` wherever it is defined
  have hproj (s : ℝ) (hs : s ∈ maximalIntegralCurveInterval (hD.horizontalLiftField X) x) :
      f (maximalIntegralCurve (hD.horizontalLiftField X) x s) = γ s := by
    simpa only [flowOf_apply] using hD.mdifferentiable.apply_flowOf hX
      (hD.mfderiv_horizontalLiftField X) (mem_flowDomain.2 hs)
  -- so up to time `t` it stays in the compact preimage of the arc `γ [0, t]`
  have hK : IsCompact (f ⁻¹' (γ '' uIcc 0 t)) := hfp.isCompact_preimage
    (isCompact_uIcc.image_of_continuousOn
      ((isMIntegralCurveOn_maximalIntegralCurve hX).continuousOn.mono
        (ordConnected_maximalIntegralCurveInterval.uIcc_subset h0 ht)))
  have hmaps {s : ℝ} (hs : s ∈ maximalIntegralCurveInterval (hD.horizontalLiftField X) x)
      (hst : s ∈ uIcc 0 t) : maximalIntegralCurve (hD.horizontalLiftField X) x s ∈
        f ⁻¹' (γ '' uIcc 0 t) := by
    rw [mem_preimage, hproj s hs]
    exact mem_image_of_mem γ hst
  rcases le_total 0 t with h | h
  · exact mem_maximalIntegralCurveInterval_of_isCompact_of_mapsTo_Ico hXh hK h fun s hs ↦
      hmaps hs.1 (Icc_subset_uIcc ⟨hs.2.1, hs.2.2.le⟩)
  · exact mem_maximalIntegralCurveInterval_of_isCompact_of_mapsTo_Ioc hXh hK h fun s hs ↦
      hmaps hs.1 (Icc_subset_uIcc' ⟨hs.2.1.le, hs.2.2⟩)

/-- Over a proper map, the flow domain of the horizontal lift `X^h` is the preimage of that of
`X`. -/
theorem flowDomain_horizontalLiftField (hfp : IsProperMap f) (hX : CMDiff 1 (T% X))
    (hXh : CMDiff 1 (T% (hD.horizontalLiftField X))) :
    flowDomain (hD.horizontalLiftField X) = Prod.map id f ⁻¹' flowDomain X := by
  ext ⟨t, x⟩
  simp only [mem_flowDomain, mem_preimage, Prod.map_apply, id_eq,
    hD.maximalIntegralCurveInterval_horizontalLiftField hfp hX hXh]

/-- **The flow of a horizontal lift covers the flow of the field.** Over a proper map,
`f (φ^(X^h)_t x) = φ^X_t (f x)` at every time `t`, inside and outside the flow domains. -/
theorem apply_flowOf_horizontalLiftField (hfp : IsProperMap f) (hX : CMDiff 1 (T% X))
    (hXh : CMDiff 1 (T% (hD.horizontalLiftField X))) (t : ℝ) (x : P) :
    f (flowOf (hD.horizontalLiftField X) t x) = flowOf X t (f x) := by
  by_cases ht : (t, x) ∈ flowDomain (hD.horizontalLiftField X)
  · exact hD.mdifferentiable.apply_flowOf hX (hD.mfderiv_horizontalLiftField X) ht
  · have ht' : (t, f x) ∉ flowDomain X := by
      rwa [hD.flowDomain_horizontalLiftField hfp hX hXh] at ht
    rw [flowOf_of_notMem ht, flowOf_of_notMem ht']

/-- **Horizontal lifts of complete vector fields are complete** over a proper map. -/
theorem isCompleteVectorField_horizontalLiftField (hfp : IsProperMap f) (hX : CMDiff 1 (T% X))
    (hXh : CMDiff 1 (T% (hD.horizontalLiftField X))) (hXc : IsCompleteVectorField X) :
    IsCompleteVectorField (hD.horizontalLiftField X) := by
  rw [isCompleteVectorField_iff_maximalIntegralCurveInterval]
  intro x
  rw [hD.maximalIntegralCurveInterval_horizontalLiftField hfp hX hXh,
    hXc.maximalIntegralCurveInterval_eq_univ]

end TauCeti.IsEhresmannConnection

namespace Manifold.IsSubmersion

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [T2Space P] [SigmaCompactSpace P]
  [IsManifold I ∞ P] [BoundarylessManifold I P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {B : Type*} [TopologicalSpace B] [ChartedSpace G B] [T2Space B] [IsManifold J ∞ B]
  [BoundarylessManifold J B] [PreconnectedSpace B]
  {f : P → B}

/-- **Transport of fibres of a proper submersion.** Let `f : P → B` be a proper smooth submersion
onto a connected base. For any two points `x` and `y` of `B`, some diffeomorphism `Φ` of `P`
covers a diffeomorphism `ψ` of `B` with `ψ x = y`, that is `f ∘ Φ = ψ ∘ f`. Both are time-one
maps of flows: `ψ` of a compactly supported vector field moving `x` to `y`, and `Φ` of its
horizontal lift along an Ehresmann connection, which is complete because `f` is proper. -/
theorem exists_diffeomorph_semiconj (hf : IsSubmersion I J ∞ f) (hfp : IsProperMap f)
    (x y : B) :
    ∃ (Φ : P ≃ₘ⟮I, I⟯ P) (ψ : B ≃ₘ⟮J, J⟯ B), Semiconj f Φ ψ ∧ ψ x = y := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  obtain ⟨D, hD⟩ := hf.exists_isEhresmannConnection (m := ⊤) (by simp)
  obtain ⟨v, hv, ⟨K, hK, hvK⟩, hxy⟩ := exists_flowOf_one_eq (I := J) x y
  have hv1 : CMDiff 1 (T% v) := hv.of_le (by simp)
  have hvh : CMDiff ∞ (T% (hD.horizontalLiftField v)) :=
    hD.contMDiff_horizontalLiftField hf.contMDiff (by simp) hv
  have hvh1 : CMDiff 1 (T% (hD.horizontalLiftField v)) := hvh.of_le (by simp)
  have hvc : IsCompleteVectorField v := isCompleteVectorField_of_isCompact_of_eq_zero_off hv1 hK hvK
  have hvhc := hD.isCompleteVectorField_horizontalLiftField hfp hv1 hvh1 hvc
  refine ⟨globalFlowDiffeomorph hvhc (n := ⊤) le_top hvh 1,
    globalFlowDiffeomorph hvc (n := ⊤) le_top hv 1, fun p ↦ ?_, ?_⟩
  · simp only [globalFlowDiffeomorph_apply, ← flowOf_eq_globalFlow hvh1 hvhc,
      ← flowOf_eq_globalFlow hv1 hvc]
    exact hD.apply_flowOf_horizontalLiftField hfp hv1 hvh1 1 p
  · rw [globalFlowDiffeomorph_apply, ← flowOf_eq_globalFlow hv1 hvc, hxy]

/-- **Fibres of a proper submersion are carried onto each other.** For a proper smooth submersion
`f : P → B` onto a connected base, any fibre `f⁻¹(x)` is carried onto any other fibre `f⁻¹(y)` by a
diffeomorphism of `P`. -/
theorem exists_diffeomorph_image_preimage_singleton_eq (hf : IsSubmersion I J ∞ f)
    (hfp : IsProperMap f) (x y : B) :
    ∃ Φ : P ≃ₘ⟮I, I⟯ P, Φ '' (f ⁻¹' {x}) = f ⁻¹' {y} := by
  obtain ⟨Φ, ψ, hΦ, hψ⟩ := hf.exists_diffeomorph_semiconj hfp x y
  refine ⟨Φ, Subset.antisymm ?_ fun q hq ↦ ⟨Φ.symm q, ?_, Φ.apply_symm_apply q⟩⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [mem_preimage, hΦ p, mem_singleton_iff.1 hp, hψ, mem_singleton_iff]
  · have h := hΦ (Φ.symm q)
    rw [Φ.apply_symm_apply, mem_singleton_iff.1 hq, ← hψ] at h
    exact mem_singleton_iff.2 (ψ.injective h.symm)

/-- **All fibres of a proper submersion onto a connected base are homeomorphic.** -/
theorem nonempty_homeomorph_preimage_singleton (hf : IsSubmersion I J ∞ f)
    (hfp : IsProperMap f) (x y : B) :
    Nonempty (f ⁻¹' {x} ≃ₜ f ⁻¹' {y}) := by
  obtain ⟨Φ, hΦ⟩ := hf.exists_diffeomorph_image_preimage_singleton_eq hfp x y
  exact ⟨(Φ.toHomeomorph.image _).trans (Homeomorph.setCongr hΦ)⟩

end Manifold.IsSubmersion
