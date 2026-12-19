/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Prod.Inclusion
public import TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Stabilization

/-!
# The canonical `Spinᶜ` structure of a product with a line

Let `N` be an oriented Riemannian three-manifold with a continuous unit vector field `R`, whose
orthogonal complement `ξ = R^⊥` is an oriented plane field, and let `M` be a Riemannian manifold of
dimension one with a continuous unit vector field `∂ₛ`, such as a circle `ℝ / pℤ` with a metric in
which its coordinate field has length one. Give `M × N` the product metric. An almost complex
structure `J` on `M × N`, orthogonal for the product metric, with

* `J ∂ₛ = R`, and
* `J f₁ = f₂` for every positively oriented orthonormal frame `(R, f₁, f₂)` of `TN`,

has a canonical `Spinᶜ` structure (`TauCeti.OrthonormalFrameBundle.canonicalSpinCStructure`).
This file shows that it is the `Spinᶜ` structure of the plane field of `N`
(`TauCeti.OrthonormalFrameBundle.planeFieldSpinCStructure`), pulled back along the projection
`pr₂ : M × N → N` and stabilized by the line `ℝ ∂ₛ`
(`TauCeti.OrthonormalFrameBundle.stabilizedPullbackSndPlaneFieldSpinCStructureEquiv`). Equality of
the determinant lines alone would not identify the two `Spinᶜ` structures.

The comparison of the stabilized plane-field structure with the canonical one is
`TauCeti.OrthonormalFrameBundle.stabilizedPullbackPlaneFieldSpinCStructureEquiv`, for an abstract
rank-four bundle containing the pulled-back rank-three bundle orthogonally to a unit section. Here
the rank-four bundle is the tangent bundle of `M × N`, the unit section is `(∂ₛ, 0)` and the
pulled-back bundle `pr₂^* TN` sits in it as the vectors `(0, w)`, a continuous isometric inclusion
orthogonal to `(∂ₛ, 0)` (`TauCeti.Manifold.tangentSpaceProdInr`,
`TauCeti.Manifold.continuous_totalSpaceMk_tangentSpaceProdEquiv_symm_zero_mk`).

For `M = S¹` and `N = Y` a closed oriented three-manifold this identifies the canonical `Spinᶜ`
structure of an almost complex structure on `S¹ × Y` with `J ∂ₛ = R` with the stabilized pullback
of a `Spinᶜ` structure on `Y`: the `Spinᶜ` structures of `S¹ × Y` relative to which the labels of
the Seiberg–Witten equations are pulled back from `Y`.

## Main definitions

* `TauCeti.OrthonormalFrameBundle.stabilizedPullbackSndPlaneFieldSpinCStructureEquiv`: the
  equivalence of the stabilized pullback of the plane-field `Spinᶜ` structure of `N` with the
  canonical `Spinᶜ` structure of `J` on `M × N`.

## Main results

* `TauCeti.OrthonormalFrameBundle.stabilizedPullbackSndPlaneFieldSpinCStructureEquiv_toEquiv_inl`:
  the equivalence sends the point over an adapted frame `(R, f₁, f₂)` of `TN` to the point over the
  unitary frame `((∂ₛ, 0), (0, R), (0, f₁), (0, f₂))` of `M × N`.

## References

* P. B. Kronheimer and T. S. Mrowka, *Monopoles and contact structures*, Inventiones
  Mathematicae 130 (1997), 209–255 (the canonical `Spinᶜ` structure of an oriented plane field and
  of an almost complex structure).
-/

public section

noncomputable section

open Bundle Module Manifold
open scoped InnerProductSpace TauCeti

namespace TauCeti

/-- The Euclidean space `ℝ³`. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The Euclidean space `ℝ⁴`. -/
local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)

namespace OrthonormalFrameBundle

open TauCeti.Manifold

variable
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {K : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold K 1 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace K y)]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace K y)]
  (s : VectorBundleOrientation F (fun y : N ↦ TangentSpace K y) (Fin 3))
  (o : Orientation ℝ ℝ³ (Fin 3)) {R : ∀ y : N, TangentSpace K y}
  (hR : Continuous fun y ↦ (⟨y, R y⟩ : TangentBundle K N)) (hR₁ : ∀ y, ‖R y‖ = 1)
  (hF : finrank ℝ F = 3)
  {T : ∀ x : M, TangentSpace I x}
  (hT : Continuous fun x ↦ (⟨x, T x⟩ : TangentBundle I M)) (hT₁ : ∀ x, ‖T x‖ = 1)
  (hEF : finrank ℝ (E × F) = 4)
  {J : ∀ p : M × N, TangentSpace (I.prod K) p ≃ₗᵢ[ℝ] TangentSpace (I.prod K) p}
  (hJ : Continuous fun v : TangentBundle (I.prod K) (M × N) ↦
    (⟨v.proj, J v.proj v.snd⟩ : TangentBundle (I.prod K) (M × N)))
  (hJ₂ : ∀ p v, J p (J p v) = -v) {J₀ : unitary (ℝ⁴ →L[ℝ] ℝ⁴)}
  (hJ₀ : ∀ v, (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) ((J₀ : ℝ⁴ →L[ℝ] ℝ⁴) v) = -v)
  (h₀ : (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) (EuclideanSpace.basisFun (Fin 4) ℝ 0) =
    EuclideanSpace.basisFun (Fin 4) ℝ 1)
  (h₂ : (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) (EuclideanSpace.basisFun (Fin 4) ℝ 2) =
    EuclideanSpace.basisFun (Fin 4) ℝ 3)
  (hJT : ∀ p : M × N, J p (tangentSpaceProdInl p (T p.1)) = tangentSpaceProdInr p (R p.2))
  (hJι : ∀ (p : M × N) (φ : ℝ³ ≃ₗᵢ[ℝ] TangentSpace K p.2),
    φ (EuclideanSpace.single 0 1) = R p.2 → Orientation.map (Fin 3) φ.toLinearEquiv o = s p.2 →
      J p (tangentSpaceProdInr p (φ (EuclideanSpace.single 1 1))) =
        tangentSpaceProdInr p (φ (EuclideanSpace.single 2 1)))

/-- **The canonical `Spinᶜ` structure of `M × N` is the stabilized pullback of the `Spinᶜ`
structure of a plane field of `N`.** Let `N` be a Riemannian three-manifold with an orientation `s`
of its tangent bundle and a continuous unit vector field `R`, and `M` a Riemannian manifold of
dimension one with a continuous unit vector field `T`. Let `J` be a continuous orthogonal almost
complex structure on `M × N`, for the product metric, with `J (T, 0) = (0, R)` and
`J (0, f₁) = (0, f₂)` for every orthonormal frame `(R, f₁, f₂)` of `TN` positively oriented for `s`.
Then the canonical `Spinᶜ` structure of `J`, for the model complex structure `J₀` with
`J₀ e₀ = e₁` and `J₀ e₂ = e₃`, is equivalent to the pullback along `pr₂ : M × N → N` of the
`Spinᶜ` structure of the oriented plane field `R^⊥`, stabilized by the line through `(T, 0)` with
`pr₂^* TN` included as the vectors `(0, w)`. -/
def stabilizedPullbackSndPlaneFieldSpinCStructureEquiv :
    (SpinCStructure.stabilize (E := ⇑(ContinuousMap.snd : C(M × N, N)) *ᵖ (TangentSpace K))
        (T := fun p : M × N ↦ tangentSpaceProdInl p (T p.1))
        (ι := fun p ↦ tangentSpaceProdInr (I := I) p)
        (fun p ↦ (LinearIsometry.norm_map _ _).trans (hT₁ p.1))
        (fun p _ ↦ inner_tangentSpaceProdInl_tangentSpaceProdInr p _ _)
        hEF
        ((continuous_totalSpaceMk_tangentSpaceProdEquiv_symm_mk_zero.comp
          (Pullback.continuous_section_comp hT continuous_fst)).congr fun p ↦
            congrArg (TotalSpace.mk p) (tangentSpaceProdInl_apply (J := K) p (T p.1)).symm)
        (continuous_totalSpaceMk_tangentSpaceProdEquiv_symm_zero_mk.congr fun w ↦
          congrArg (TotalSpace.mk w.proj) (tangentSpaceProdInr_apply (I := I) w.proj w.snd).symm)
        ((planeFieldSpinCStructure s o hR hR₁ hF).pullback ContinuousMap.snd)).Equiv
      (canonicalSpinCStructure hJ hJ₂ hJ₀ hEF
        (EuclideanSpace.basisFun (Fin 4) ℝ) h₀ h₂) :=
  -- The bundles and sections are given explicitly: unifying them with the expected type instead
  -- unfolds the tangent bundles of the product and of the pullback, and times out.
  stabilizedPullbackPlaneFieldSpinCStructureEquiv (F := F) (E := TangentSpace K)
    (F' := E × F) (E' := TangentSpace (I.prod K)) s o hR hR₁ hF ContinuousMap.snd
    (R' := fun p ↦ R p.2) (T := fun p : M × N ↦ tangentSpaceProdInl p (T p.1))
    (ι := fun p ↦ tangentSpaceProdInr (I := I) p)
    (Pullback.continuous_section_comp hR (ContinuousMap.snd : C(M × N, N)).continuous)
    (fun p ↦ hR₁ p.2) (fun _ ↦ rfl) hJ hJ₂ hJ₀ hEF h₀ h₂ _ _ _ _ hJT
    (fun p φ h₀ hs ↦ hJι p φ h₀ (by rwa [VectorBundleOrientation.pullback_apply] at hs))

/-- The equivalence `stabilizedPullbackSndPlaneFieldSpinCStructureEquiv` sends the point
`[[q, 1], 1]`, for an adapted frame `q = (R, f₁, f₂)` of `TN` at `p.2` read as an adapted frame of
`pr₂^* TN` at `p`, to the point `[q', 1]` of the canonical `Spinᶜ` structure over the stabilized
unitary frame `q' = ((T, 0), (0, R), (0, f₁), (0, f₂))`. -/
-- Not `@[simp]`, as for `stabilizedPullbackPlaneFieldSpinCStructureEquiv_toEquiv_inl`.
theorem stabilizedPullbackSndPlaneFieldSpinCStructureEquiv_toEquiv_inl (p : M × N)
    (q : (planeFieldFrameLift (s.pullback ContinuousMap.snd) o
      (Pullback.continuous_section_comp hR (ContinuousMap.snd : C(M × N, N)).continuous)
      (fun p ↦ hR₁ p.2) hF).P p) :
    (stabilizedPullbackSndPlaneFieldSpinCStructureEquiv s o hR hR₁ hF hT hT₁ hEF hJ hJ₂ hJ₀ h₀ h₂
        hJT hJι).toEquiv p
        (PrincipalBundle.Extend.inl
          (P := ((planeFieldSpinCStructure s o hR hR₁ hF).pullback ContinuousMap.snd).P)
          (b := p) (realCliffordSpinCFirstInclusion 3)
          (continuous_realCliffordSpinCFirstInclusion 3)
          (planeFieldSpinCStructureInl s o hR hR₁ hF
            ((planeFieldFrameLiftPullbackEquiv s o hR hR₁ hF ContinuousMap.snd
              (Pullback.continuous_section_comp hR (ContinuousMap.snd : C(M × N, N)).continuous)
              (fun p ↦ hR₁ p.2) (fun _ ↦ rfl)).toEquiv p q))) =
      canonicalSpinCStructureInl hJ hJ₂ hJ₀ hEF _ h₀ h₂
        (stabilizedPlaneFieldUnitaryFrame (E' := TangentSpace (I.prod K))
          (T := fun p : M × N ↦ tangentSpaceProdInl p (T p.1))
          (ι := fun p ↦ tangentSpaceProdInr (I := I) p) (s.pullback ContinuousMap.snd) o
          (Pullback.continuous_section_comp hR (ContinuousMap.snd : C(M × N, N)).continuous)
          (fun p ↦ hR₁ p.2) hF hJ hJ₂ hJ₀ hEF h₀ h₂
          (fun p ↦ (LinearIsometry.norm_map _ _).trans (hT₁ p.1))
          (fun p _ ↦ inner_tangentSpaceProdInl_tangentSpaceProdInr p _ _) hJT
          (fun p φ h₀ hs ↦ hJι p φ h₀ (by rwa [VectorBundleOrientation.pullback_apply] at hs)) q) :=
  stabilizedPullbackPlaneFieldSpinCStructureEquiv_toEquiv_inl (F := F) (E := TangentSpace K)
    (F' := E × F) (E' := TangentSpace (I.prod K)) s o hR hR₁ hF ContinuousMap.snd
    (R' := fun p ↦ R p.2) (T := fun p : M × N ↦ tangentSpaceProdInl p (T p.1))
    (ι := fun p ↦ tangentSpaceProdInr (I := I) p) _ _ _ hJ hJ₂ hJ₀ hEF h₀ h₂ _ _ _ _ hJT _ p q

end OrthonormalFrameBundle

end TauCeti
