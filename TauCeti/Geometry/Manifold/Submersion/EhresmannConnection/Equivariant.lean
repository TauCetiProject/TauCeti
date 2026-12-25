/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Submersion.EhresmannConnection.Flow
public import TauCeti.Geometry.Manifold.Riemannian.Invariant
import TauCeti.Geometry.Manifold.IntegralCurve.Basic

/-!
# Equivariant horizontal flows over a proper submersion

Let a compact group `G` act smoothly on the total space of a proper smooth submersion `f : P → B`,
preserving `f`. Every complete smooth vector field `X` on `B` is covered by a complete smooth vector
field on `P` whose flow commutes with `G`
(`Manifold.IsSubmersion.exists_equivariant_flow_semiconj`).

For a Riemannian metric on `P` the orthogonal complements of the vertical spaces `ker df_x` form an
Ehresmann connection. A map `φ : P → P` with `f ∘ φ = f` whose differential preserves the metric
maps vertical spaces onto vertical spaces and hence horizontal spaces into horizontal spaces, so it
preserves the horizontal lift of every vector field, by uniqueness of the lift
(`TauCeti.IsEhresmannConnection.mfderiv_horizontalLiftField_orthogonal_ker`). A compact group
acting smoothly on `P` preserves some smooth metric, and for that metric the flow of the
horizontal lift of `X` is equivariant, by uniqueness of integral curves.

## Main results

* `TauCeti.IsEhresmannConnection.mfderiv_horizontalLiftField_orthogonal_ker`: isometries over the
  base preserve horizontal lifts along the orthogonal connection.
* `Manifold.IsSubmersion.exists_equivariant_flow_semiconj`: complete vector fields on the base of an
  invariant proper submersion are covered by equivariant flows.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer
  (1993), §9.3 and §9.6 (horizontal lifts along a connection on a fibred manifold).
* G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press (1972),
  Chapter VI, Section 2 (invariant metrics).
-/

public section

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff

namespace TauCeti.IsEhresmannConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I 1 P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {B : Type*} [TopologicalSpace B] [ChartedSpace K B]
  {n : ℕ∞ω} {f : P → B}
  [RiemannianBundle (fun x : P ↦ TangentSpace I x)]

/-- **Isometries over the base preserve horizontal lifts.** Let the horizontal spaces of an
Ehresmann connection on `f : P → B` be the orthogonal complements of the vertical spaces for a
Riemannian metric on `P`. If `φ : P → P` satisfies `f ∘ φ = f` and its differential preserves the
metric, then `dφ` carries the horizontal lift of a vector field `X` on `B` to itself:
`dφ_x (X^h x) = X^h (φ x)`. -/
theorem mfderiv_horizontalLiftField_orthogonal_ker
    (hD : IsEhresmannConnection I J n f (fun x ↦ (mfderiv I J f x).kerᗮ)) {φ : P → P} {x : P}
    (hφ : MDifferentiableAt I I φ x)
    (hinner : ∀ v w : TangentSpace I x,
      inner ℝ (mfderiv I I φ x v) (mfderiv I I φ x w) = inner ℝ v w)
    (hfφ : ∀ y, f (φ y) = f y) (X : Π b : B, TangentSpace J b) :
    mfderiv I I φ x (hD.horizontalLiftField X x) = hD.horizontalLiftField X (φ x) := by
  have hx : MDifferentiableAt I J f (φ x) := hD.mdifferentiable (φ x)
  have hchain (v : TangentSpace I x) :
      (mfderiv I J f (φ x) (mfderiv I I φ x v) : F) = mfderiv I J f x v := by
    have h := mfderiv_comp_apply x hx hφ v
    rw [show f ∘ φ = f from funext hfφ] at h
    exact h.symm
  -- An inner-product preserving map between spaces of the same finite dimension is onto.
  have hsurj : Surjective (mfderiv I I φ x) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).1
      (LinearMap.isometryOfInner (mfderiv I I φ x : TangentSpace I x →ₗ[ℝ] TangentSpace I (φ x))
        hinner).injective
  have hmem : mfderiv I I φ x (hD.horizontalLiftField X x) ∈ (mfderiv I J f (φ x)).kerᗮ := by
    rw [Submodule.mem_orthogonal]
    intro k hk
    obtain ⟨k', rfl⟩ := hsurj k
    rw [hinner]
    have hk' : k' ∈ (mfderiv I J f x).ker :=
      LinearMap.mem_ker.2 ((hchain k').symm.trans (LinearMap.mem_ker.1 hk))
    exact Submodule.inner_right_of_mem_orthogonal hk' (hD.horizontalLiftField_mem X x)
  have hproj : mfderiv I J f (φ x) (mfderiv I I φ x (hD.horizontalLiftField X x)) =
      X (f (φ x)) := by
    have h := (hchain _).trans (hD.mfderiv_horizontalLiftField X x)
    have hX : (X (f x) : F) = X (f (φ x)) := by rw [hfφ]
    exact h.trans hX
  rw [horizontalLiftField_apply (x := φ x)]
  exact congrArg Subtype.val ((hD.eq_horizontalLift_iff (w := ⟨_, hmem⟩)).2 hproj)

end TauCeti.IsEhresmannConnection

namespace Manifold.IsSubmersion

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [T2Space P] [SigmaCompactSpace P]
  [IsManifold I ∞ P] [BoundarylessManifold I P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {B : Type*} [TopologicalSpace B] [ChartedSpace K B] [T2Space B] [IsManifold J ∞ B]
  [BoundarylessManifold J B]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
  (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [ChartedSpace H' G] [IsManifold I' ∞ G] [MulAction G P] [ContMDiffSMul I' I ∞ G P]
  {f : P → B}

include I'

/-- **Equivariant flows over a proper submersion.** Let a compact group `G` act smoothly on the
total space of a proper smooth submersion `f : P → B` with `f (g • x) = f x`. For every complete
smooth vector field `X` on `B` there is a smooth flow `ψ` on `P` which covers the flow of `X`,
`f (ψ_t x) = φ^X_t (f x)`, and commutes with the action, `ψ_t (g • x) = g • ψ_t x`. -/
theorem exists_equivariant_flow_semiconj (hf : IsSubmersion I J ∞ f) (hfp : IsProperMap f)
    (hfG : ∀ (g : G) x, f (g • x) = f x) {X : Π b : B, TangentSpace J b}
    (hX : CMDiff ∞ (T% X)) (hXc : IsCompleteVectorField X) :
    ∃ ψ : Flow ℝ P, ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × P ↦ ψ p.1 p.2) ∧
      (∀ t x, f (ψ t x) = flowOf X t (f x)) ∧ ∀ (g : G) t x, ψ t (g • x) = g • ψ t x := by
  -- Choose a smooth metric for which `G` acts by isometries.
  refine of_forall_riemannianBundle_inner_mfderiv (I := I) (M := P) I' G fun hinner ↦ ?_
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have : IsManifold I (∞ + 1) P := by rwa [ENat.coe_top_add_one]
  have hD := hf.isEhresmannConnection_orthogonal_ker_mfderiv (m := ∞) (by simp)
  have hX1 : CMDiff 1 (T% X) := hX.of_le (by simp)
  have hY : CMDiff ∞ (T% (hD.horizontalLiftField X)) :=
    hD.contMDiff_horizontalLiftField hf.contMDiff (by simp) hX
  have hY1 : CMDiff 1 (T% (hD.horizontalLiftField X)) := hY.of_le (by simp)
  have hYc := hD.isCompleteVectorField_horizontalLiftField hfp hX1 hY1 hXc
  refine ⟨globalFlow _ hY1 hYc, contMDiff_globalFlow_uncurry hYc (n := ⊤) le_top hY,
    fun t x ↦ ?_, fun g t x ↦ ?_⟩
  · rw [← flowOf_eq_globalFlow hY1 hYc]
    exact hD.apply_flowOf_horizontalLiftField hfp hX1 hY1 t x
  · -- The action maps integral curves of the lift to integral curves of the lift.
    have hg : MDifferentiable I I (g • · : P → P) :=
      (ContMDiffSMul.contMDiff_const_smul (I := I') (n := ∞) g).mdifferentiable (by simp)
    have hγ : IsMIntegralCurve (fun s ↦ g • globalFlow _ hY1 hYc s x)
        (hD.horizontalLiftField X) := by
      rw [isMIntegralCurve_iff_isMIntegralCurveOn]
      exact (isMIntegralCurve_iff_isMIntegralCurveOn.1 (isMIntegralCurve_globalFlow hY1 hYc x)
        ).map_of_mfderiv_eq (fun s _ ↦ hg _) fun s _ ↦
          hD.mfderiv_horizontalLiftField_orthogonal_ker (hg _) (hinner g _) (hfG g) X
    simpa using globalFlow_eq_of_isMIntegralCurve hY1 hYc hγ t

end Manifold.IsSubmersion
