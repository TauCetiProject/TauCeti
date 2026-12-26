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
import TauCeti.Geometry.Manifold.Flow.Parametric

/-!
# Flows of horizontal lifts and the transport of fibres

Let `f : P → B` be a map between Hausdorff manifolds. Suppose that `P` is boundaryless with a
complete model space. The base `B` may have boundary. Let `D` be an Ehresmann connection on `f` and
`X^h` be the horizontal lift of a `C¹` vector field `X` on `B`
(`TauCeti.IsEhresmannConnection.horizontalLiftField`), assumed `C¹` as well; this holds for
instance for a `C¹` connection on a `C²` map
(`TauCeti.IsEhresmannConnection.contMDiff_horizontalLiftField`). As `X^h` is `f`-related to `X`,
its integral curves project to integral curves of `X`. If `f` is **proper**, the converse holds as
far as existence goes: an integral curve of `X^h` stays, over each compact time interval, in the
preimage of a compact arc of an integral curve of `X`, which is compact, so by the escape lemma it
lives as long as the integral curve of `X` below it. This argument applies to any pair of `C¹`
fields related by a proper map (`MDifferentiable.maximalIntegralCurveInterval_eq_of_isProperMap`).
Hence the maximal integral curves of `X^h`
and of `X` have the same intervals of existence
(`TauCeti.IsEhresmannConnection.maximalIntegralCurveInterval_horizontalLiftField`), the flows are
intertwined at every time, `f ∘ φ^(X^h)_t = φ^X_t ∘ f`
(`TauCeti.IsEhresmannConnection.apply_flowOf_horizontalLiftField`), and the horizontal lift of a
complete vector field is complete
(`TauCeti.IsEhresmannConnection.isCompleteVectorField_horizontalLiftField`). No compactness of
`P` and no completeness of the connection is assumed: properness of `f` replaces both. Without it
the lifts can escape in finite time, as for the first projection of `ℝ² \ {0}` onto `ℝ`.

For transport between fibres suppose also that `B` is boundaryless. Since the time-`t` map of the
lifted flow covers that of `X`, it carries the fibre `f⁻¹(b)` onto the fibre `f⁻¹(φ^X_t b)` when
`X` is complete. On a connected finite-dimensional base any point `x` is carried to any other `y` by
the time-one flow of a compactly supported smooth vector field (Milnor's homogeneity lemma,
`TauCeti.exists_flowOf_one_eq`). Lifting that field gives, for a proper smooth submersion `f`
onto a connected base, a diffeomorphism `Φ` of `P` covering a diffeomorphism `ψ` of `B` with
`ψ x = y` (`Manifold.IsSubmersion.exists_diffeomorph_semiconj`), so that `Φ` carries the fibre
`f⁻¹(x)` onto the fibre `f⁻¹(y)`
(`Manifold.IsSubmersion.exists_diffeomorph_image_preimage_singleton_eq`). In particular all fibres
of a proper submersion onto a connected base are homeomorphic
(`Manifold.IsSubmersion.nonempty_homeomorph_preimage_singleton`). This is the fibre comparison
in Ehresmann's fibration theorem; the local triviality is proved in
`TauCeti.Geometry.Manifold.Submersion.EhresmannConnection.Fibration`, from the smooth dependence of
the flow of the lifted field on a linear parameter
(`TauCeti.IsEhresmannConnection.contMDiff_flowOf_horizontalLiftField_clm`).

## Main results

* `TauCeti.IsEhresmannConnection.maximalIntegralCurveInterval_horizontalLiftField`: over a proper
  map, a `C¹` vector field and its `C¹` horizontal lift have the same maximal intervals of
  existence.
* `TauCeti.IsEhresmannConnection.apply_flowOf_horizontalLiftField`: the flow of the lift covers
  the flow of the field.
* `TauCeti.IsEhresmannConnection.isCompleteVectorField_horizontalLiftField`: over a proper map,
  `C¹` horizontal lifts of complete `C¹` vector fields are complete.
* `TauCeti.IsEhresmannConnection.contMDiff_horizontalLiftField_clm`,
  `TauCeti.IsEhresmannConnection.contMDiff_flowOf_horizontalLiftField_clm`: the horizontal lifts of
  smooth fields depending linearly on a parameter, and their flows when the lifts are complete,
  are jointly smooth in the parameter and the point.
* `Manifold.IsSubmersion.exists_diffeomorph_semiconj`: over a connected boundaryless base,
  a proper smooth submersion has diffeomorphisms of its source covering diffeomorphisms of the
  base which move a given point to any other point.
* `Manifold.IsSubmersion.exists_diffeomorph_image_preimage_singleton_eq`,
  `Manifold.IsSubmersion.nonempty_homeomorph_preimage_singleton`: any two fibres of a proper
  smooth submersion onto a connected boundaryless base are carried onto each other by a
  diffeomorphism of the source, and are homeomorphic.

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
  {n : ℕ∞ω} {f : P → B} {D : Π x : P, Submodule ℝ (TangentSpace I x)}
  (hD : IsEhresmannConnection I J n f D) {X : Π b : B, TangentSpace J b}

include hD

/-- **Lifted integral curves live as long as the curves below them.** Over a proper map, if `X`
and its horizontal lift `X^h` are both `C¹`, the maximal integral curve of `X^h` through `x` is
defined exactly on the maximal interval of the integral curve of `X` through `f x`. -/
theorem maximalIntegralCurveInterval_horizontalLiftField (hfp : IsProperMap f)
    (hX : CMDiff 1 (T% X)) (hXh : CMDiff 1 (T% (hD.horizontalLiftField X))) (x : P) :
    maximalIntegralCurveInterval (hD.horizontalLiftField X) x =
      maximalIntegralCurveInterval X (f x) :=
  hD.mdifferentiable.maximalIntegralCurveInterval_eq_of_isProperMap hfp hXh hX
    (hD.mfderiv_horizontalLiftField X) x

/-- Over a proper map, if `X` and its horizontal lift `X^h` are both `C¹`, the flow domain of
`X^h` is the preimage of that of `X`. -/
theorem flowDomain_horizontalLiftField (hfp : IsProperMap f) (hX : CMDiff 1 (T% X))
    (hXh : CMDiff 1 (T% (hD.horizontalLiftField X))) :
    flowDomain (hD.horizontalLiftField X) = Prod.map id f ⁻¹' flowDomain X :=
  hD.mdifferentiable.flowDomain_eq_preimage_of_isProperMap hfp hXh hX
    (hD.mfderiv_horizontalLiftField X)

/-- **The flow of a horizontal lift covers the flow of the field.** Over a proper map, if `X` and
its horizontal lift `X^h` are both `C¹`, then `f (φ^(X^h)_t x) = φ^X_t (f x)` at every time `t`,
inside and outside the flow domains. -/
theorem apply_flowOf_horizontalLiftField (hfp : IsProperMap f) (hX : CMDiff 1 (T% X))
    (hXh : CMDiff 1 (T% (hD.horizontalLiftField X))) (t : ℝ) (x : P) :
    f (flowOf (hD.horizontalLiftField X) t x) = flowOf X t (f x) :=
  hD.mdifferentiable.apply_flowOf_of_isProperMap hfp hXh hX (hD.mfderiv_horizontalLiftField X) t x

/-- **Horizontal lifts of complete vector fields are complete** over a proper map, provided the
field and its lift are `C¹`. -/
theorem isCompleteVectorField_horizontalLiftField (hfp : IsProperMap f) (hX : CMDiff 1 (T% X))
    (hXh : CMDiff 1 (T% (hD.horizontalLiftField X))) (hXc : IsCompleteVectorField X) :
    IsCompleteVectorField (hD.horizontalLiftField X) :=
  hD.mdifferentiable.isCompleteVectorField_of_isProperMap hfp hXh hX
    (hD.mfderiv_horizontalLiftField X) hXc

end TauCeti.IsEhresmannConnection

namespace TauCeti.IsEhresmannConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {B : Type*} [TopologicalSpace B] [ChartedSpace G B] [IsManifold J ∞ B]
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  {f : P → B} {D : Π x : P, Submodule ℝ (TangentSpace I x)}
  (hD : IsEhresmannConnection I J ∞ f D) {X : Π b : B, Λ →L[ℝ] TangentSpace J b}

include hD

/-- **Horizontal lifts of a linear family of fields.** If the smooth vector fields `b ↦ X b l` on
the base depend linearly on `l` in a finite-dimensional space, their horizontal lifts along a smooth
connection are jointly smooth in `l` and the point. -/
theorem contMDiff_horizontalLiftField_clm (hf : ContMDiff I J ∞ f)
    (hX : ∀ l, CMDiff ∞ (T% fun b ↦ X b l)) :
    ContMDiff (𝓘(ℝ, Λ).prod I) I.tangent ∞ (fun z : Λ × P ↦
      (⟨z.2, hD.horizontalLiftField (fun b ↦ X b z.1) z.2⟩ : TangentBundle I P)) := by
  let W (p : P) : Λ →L[ℝ] TangentSpace I p := LinearMap.toContinuousLinearMap
    ((D p).subtype ∘ₗ (hD.horizontalLift p).toLinearMap ∘ₗ (X (f p)).toLinearMap)
  have hW (p : P) (l : Λ) : W p l = hD.horizontalLiftField (fun b ↦ X b l) p := by
    simp [W, horizontalLiftField_apply]
  have h := (Bundle.contMDiff_zeroSection ℝ (TangentSpace I : P → Type _)).add_clm_apply_param
    (W := W) fun l ↦ by
      simpa only [hW] using hD.contMDiff_horizontalLiftField hf (by simp) (hX l)
  simpa only [Pi.zero_apply, zero_add, hW] using h

/-- **Flows of the horizontal lifts of a linear family of fields.** If the smooth vector fields
`b ↦ X b l` on the base depend linearly on `l` in a finite-dimensional space and their horizontal
lifts along a smooth connection are complete, the time-`t` maps of the lifts are jointly smooth in
`l` and the point. -/
theorem contMDiff_flowOf_horizontalLiftField_clm [CompleteSpace E] [T2Space P]
    [BoundarylessManifold I P]
    (hf : ContMDiff I J ∞ f) (hX : ∀ l, CMDiff ∞ (T% fun b ↦ X b l))
    (hc : ∀ l, IsCompleteVectorField (hD.horizontalLiftField fun b ↦ X b l)) (t : ℝ) :
    ContMDiff (𝓘(ℝ, Λ).prod I) I ∞
      (fun z : Λ × P ↦ flowOf (hD.horizontalLiftField fun b ↦ X b z.1) t z.2) := fun z ↦ by
  have h := contMDiffAt_flowOf_param (v := fun l ↦ hD.horizontalLiftField fun b ↦ X b l) (n := ⊤)
    le_top (hD.contMDiff_horizontalLiftField_clm hf hX) ((hc z.1).mem_flowDomain t z.2)
  exact h.comp z (contMDiffAt_fst.prodMk (contMDiffAt_const.prodMk contMDiffAt_snd))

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
covers a diffeomorphism `ψ` of `B` with `ψ x = y`, that is `f ∘ Φ = ψ ∘ f`. -/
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
