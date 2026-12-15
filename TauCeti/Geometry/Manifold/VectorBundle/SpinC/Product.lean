/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Prod.Inclusion
public import TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Stabilization

/-!
# The canonical `Spinᶜ` structure of a product `M × Y` with a three-manifold

Let `M` be a Riemannian manifold of dimension one with a continuous unit vector field `τ`, for
instance the circle `(ℝ / ℤ)_s` with `τ = ∂ₛ`, and let `Y` be a Riemannian manifold of dimension
three, oriented by an orientation `s` of its tangent bundle, with a continuous unit vector field
`R`. Then `ξ = R^⊥` is an oriented plane field on `Y`, which has a `Spinᶜ` structure
(`TauCeti.OrthonormalFrameBundle.planeFieldSpinCStructure`), induced from the frames `(R, f₁, f₂)`
adapted to `R` by the lift `SO(2) → Spinᶜ(3)`.

Give `X = M × Y` the product metric (`TauCeti.Manifold.instRiemannianBundleProd`). Its tangent
bundle splits orthogonally as `T X = ℝ τ ⊕ pr₂^* T Y`, by the inclusions of the tangent spaces of
the two factors (`TauCeti.Manifold.tangentSpaceProdInl`, `TauCeti.Manifold.tangentSpaceProdInr`).
So the pullback along `pr₂ : X → Y` of the `Spinᶜ` structure of the plane field can be stabilized
by the line `ℝ τ` (`TauCeti.SpinCStructure.stabilize`), with `τ` put first. On the other hand, an
orthogonal almost complex structure `J` on `X` has a canonical `Spinᶜ` structure
(`TauCeti.OrthonormalFrameBundle.canonicalSpinCStructure`), induced from its unitary frames by the
lift `U(2) → Spinᶜ(4)`. This file proves that the two are equivalent when

* `J τ = R`, and
* `J f₁ = f₂` for every positively oriented orthonormal frame `(R, f₁, f₂)` of `T Y`,

that is, when `J` sends `τ` to `R` and turns the plane field `ξ` by a right angle in its
orientation (`TauCeti.OrthonormalFrameBundle.stabilizedPullbackSndPlaneFieldSpinCStructureEquiv`).
For `X = (ℝ / ℤ)_s × Y` with `J ∂ₛ = R` and `J` turning `ξ = R^⊥` positively, this is the statement
that the canonical `Spinᶜ` structure of `J` is pulled back from `Y`, through the stabilization: the
equality of determinant lines alone does not identify the two structures.

The comparison is the abstract one,
`TauCeti.OrthonormalFrameBundle.stabilizedPullbackPlaneFieldSpinCStructureEquiv`, for bundles with
fibre inner products, a unit section `T` of the rank-four bundle and isometries `ι` onto its
orthogonal complement. This file supplies these data for the tangent bundle of a Riemannian
product: `T = (τ, 0)` and `ι = tangentSpaceProdInr`, continuous on total spaces
(`TauCeti.Manifold.continuous_mk_tangentSpaceProdInl`,
`TauCeti.Manifold.continuous_mk_tangentSpaceProdInr`) and orthogonal
(`TauCeti.Manifold.inner_tangentSpaceProdInl_tangentSpaceProdInr`).

## Main definitions

* `TauCeti.OrthonormalFrameBundle.stabilizedPullbackSndPlaneFieldSpinCStructureEquiv`: the
  stabilization by `ℝ τ` of the pullback to `M × Y` of the `Spinᶜ` structure of the plane field
  `R^⊥` of `Y` is equivalent to the canonical `Spinᶜ` structure of `J`.

## Main results

* `TauCeti.OrthonormalFrameBundle.stabilizedPullbackSndPlaneFieldSpinCStructureEquiv_toEquiv_inl`:
  the equivalence sends the point `[[p, 1], 1]` over an adapted frame `p = (R, f₁, f₂)` of `T Y` to
  the point `[q, 1]` over the unitary frame `q = ((τ, 0), (0, R), (0, f₁), (0, f₂))` of `T X`.

## References

* P. B. Kronheimer and T. S. Mrowka, *Monopoles and contact structures*, Inventiones
  Mathematicae 130 (1997), 209–255 (the canonical `Spinᶜ` structure of an oriented plane field and
  of an almost complex structure).
-/

public section

noncomputable section

open Bundle Manifold Module
open scoped Manifold TauCeti InnerProductSpace

namespace TauCeti

/-- The Euclidean space `ℝ³`. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The Euclidean space `ℝ⁴`. -/
local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)

namespace OrthonormalFrameBundle

variable
  {E₁ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {M : Type*} [TopologicalSpace M] [ChartedSpace H₁ M]
  [IsManifold I₁ 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I₁ x)]
  [IsContinuousRiemannianBundle E₁ (fun x : M ↦ TangentSpace I₁ x)]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
  [IsManifold I 1 Y] [RiemannianBundle (fun y : Y ↦ TangentSpace I y)]
  [IsContinuousRiemannianBundle E (fun y : Y ↦ TangentSpace I y)]
  (s : VectorBundleOrientation E (fun y : Y ↦ TangentSpace I y) (Fin 3))
  (o : Orientation ℝ ℝ³ (Fin 3)) {R : ∀ y : Y, TangentSpace I y}
  (hR : Continuous fun y ↦ (⟨y, R y⟩ : TangentBundle I Y)) (hR₁ : ∀ y, ‖R y‖ = 1)
  (hF : finrank ℝ E = 3) {τ : ∀ x : M, TangentSpace I₁ x}
  (hτ : Continuous fun x ↦ (⟨x, τ x⟩ : TangentBundle I₁ M)) (hτ₁ : ∀ x, ‖τ x‖ = 1)
  (hF' : finrank ℝ (E₁ × E) = 4)
  {J : ∀ p : M × Y, TangentSpace (I₁.prod I) p ≃ₗᵢ[ℝ] TangentSpace (I₁.prod I) p}
  (hJ : Continuous fun v : TangentBundle (I₁.prod I) (M × Y) ↦
    (⟨v.proj, J v.proj v.snd⟩ : TangentBundle (I₁.prod I) (M × Y)))
  (hJ₂ : ∀ p v, J p (J p v) = -v) {J₀ : unitary (ℝ⁴ →L[ℝ] ℝ⁴)}
  (hJ₀ : ∀ v, (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) ((J₀ : ℝ⁴ →L[ℝ] ℝ⁴) v) = -v)
  (h₀ : (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) (EuclideanSpace.basisFun (Fin 4) ℝ 0) =
    EuclideanSpace.basisFun (Fin 4) ℝ 1)
  (h₂ : (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) (EuclideanSpace.basisFun (Fin 4) ℝ 2) =
    EuclideanSpace.basisFun (Fin 4) ℝ 3)
  (hJT : ∀ p : M × Y, J p (Manifold.tangentSpaceProdInl p (τ p.1)) =
    Manifold.tangentSpaceProdInr p (R p.2))
  (hJι : ∀ (p : M × Y) (φ : ℝ³ ≃ₗᵢ[ℝ] TangentSpace I p.2), φ (EuclideanSpace.single 0 1) = R p.2 →
    Orientation.map (Fin 3) φ.toLinearEquiv o = s p.2 →
      J p (Manifold.tangentSpaceProdInr p (φ (EuclideanSpace.single 1 1))) =
        Manifold.tangentSpaceProdInr p (φ (EuclideanSpace.single 2 1)))

omit [IsManifold I₁ 1 M] [IsContinuousRiemannianBundle E₁ (fun x : M ↦ TangentSpace I₁ x)]
  [IsContinuousRiemannianBundle E (fun y : Y ↦ TangentSpace I y)] in
include hJι in
/-- The hypothesis `hJι` that `J` turns the plane field `R^⊥` positively, read on the pulled-back
bundle `pr₂^* T Y` with the pulled-back orientation: `J (0, f₁) = (0, f₂)` for every orthonormal
frame `(R, f₁, f₂)` of `pr₂^* T Y` that is positively oriented for the pullback of `s`. -/
theorem apply_tangentSpaceProdInr_single_one_of_pullback (p : M × Y)
    (φ : ℝ³ ≃ₗᵢ[ℝ] (⇑(ContinuousMap.snd : C(M × Y, Y)) *ᵖ (TangentSpace I)) p)
    (h0 : φ (EuclideanSpace.single 0 1) = R (ContinuousMap.snd p))
    (hs : Orientation.map (Fin 3) φ.toLinearEquiv o = s.pullback ContinuousMap.snd p) :
    J p (Manifold.tangentSpaceProdInr p (φ (EuclideanSpace.single 1 1))) =
      Manifold.tangentSpaceProdInr p (φ (EuclideanSpace.single 2 1)) :=
  hJι p φ h0 (by rwa [VectorBundleOrientation.pullback_apply] at hs)

/-- **The canonical `Spinᶜ` structure of a product with a three-manifold is pulled back from the
three-manifold.** Let `M` be a Riemannian manifold of dimension one with a continuous unit vector
field `τ`, let `Y` be an oriented Riemannian manifold of dimension three with a continuous unit
vector field `R`, and let `J` be a continuous orthogonal almost complex structure on `M × Y`, with
the product metric, such that `J (τ, 0) = (0, R)` and `J (0, f₁) = (0, f₂)` for every positively
oriented orthonormal frame `(R, f₁, f₂)` of `T Y`. Then the stabilization by the line `ℝ (τ, 0)`
of the pullback along `pr₂ : M × Y → Y` of the `Spinᶜ` structure of the oriented plane field
`R^⊥` of `Y` is equivalent to the canonical `Spinᶜ` structure of `J`, for the model complex
structure `J₀` with `J₀ e₀ = e₁` and `J₀ e₂ = e₃`. For `M = (ℝ / ℤ)_s` and `τ = ∂ₛ`, this says that
the canonical `Spinᶜ` structure of any such `J` on `(ℝ / ℤ)_s × Y`, with `J ∂ₛ = R` and turning
`R^⊥` positively, is the stabilized pullback of the `Spinᶜ` structure of `R^⊥` from `Y`. -/
def stabilizedPullbackSndPlaneFieldSpinCStructureEquiv :
    (SpinCStructure.stabilize (E := ⇑(ContinuousMap.snd : C(M × Y, Y)) *ᵖ (TangentSpace I))
        (E' := TangentSpace (I₁.prod I))
        (Manifold.norm_tangentSpaceProdInl_eq_one hτ₁)
        (fun p v ↦ Manifold.inner_tangentSpaceProdInl_tangentSpaceProdInr p (τ p.1) v)
        hF' (Manifold.continuous_mk_tangentSpaceProdInl hτ)
        Manifold.continuous_mk_tangentSpaceProdInr
        ((planeFieldSpinCStructure s o hR hR₁ hF).pullback ContinuousMap.snd)).Equiv
      (canonicalSpinCStructure (E := TangentSpace (I₁.prod I)) hJ hJ₂ hJ₀ hF'
        (EuclideanSpace.basisFun (Fin 4) ℝ) h₀ h₂) :=
  -- Elaborated without the expected type, then compared with it: unifying the arguments against
  -- the expected type first unfolds the instances of the product metric and does not terminate in
  -- the heartbeat budget.
  (stabilizedPullbackPlaneFieldSpinCStructureEquiv s o hR hR₁ hF ContinuousMap.snd
    (Pullback.continuous_section_comp hR ContinuousMap.snd.continuous) (fun p ↦ hR₁ p.2)
    (fun _ ↦ rfl) hJ hJ₂ hJ₀ hF' h₀ h₂ (Manifold.continuous_mk_tangentSpaceProdInl hτ)
    (Manifold.norm_tangentSpaceProdInl_eq_one hτ₁)
    Manifold.continuous_mk_tangentSpaceProdInr
    (fun p v ↦ Manifold.inner_tangentSpaceProdInl_tangentSpaceProdInr p (τ p.1) v) hJT
    (apply_tangentSpaceProdInr_single_one_of_pullback s o hJι) :)

/-- The equivalence `stabilizedPullbackSndPlaneFieldSpinCStructureEquiv` sends the point
`[[p, 1], 1]`, for an adapted frame `p = (R, f₁, f₂)` of `pr₂^* T Y` read as an adapted frame of
`T Y`, to the point `[q, 1]` of the canonical `Spinᶜ` structure over the unitary frame
`q = ((τ, 0), (0, R), (0, f₁), (0, f₂))` of `T (M × Y)`. -/
-- Not `@[simp]`: `OrthonormalFrameLift.pullback_P` rewrites the left-hand side, as for
-- `stabilizedPullbackPlaneFieldSpinCStructureEquiv_toEquiv_inl`.
theorem stabilizedPullbackSndPlaneFieldSpinCStructureEquiv_toEquiv_inl (y : M × Y)
    (p : (planeFieldFrameLift (s.pullback ContinuousMap.snd) o
      (Pullback.continuous_section_comp hR ContinuousMap.snd.continuous) (fun p ↦ hR₁ p.2)
      hF).P y) :
    (stabilizedPullbackSndPlaneFieldSpinCStructureEquiv s o hR hR₁ hF hτ hτ₁ hF' hJ hJ₂ hJ₀ h₀ h₂
        hJT hJι).toEquiv y
        (PrincipalBundle.Extend.inl
          (P := ((planeFieldSpinCStructure s o hR hR₁ hF).pullback ContinuousMap.snd).P)
          (b := y) (realCliffordSpinCFirstInclusion 3)
          (continuous_realCliffordSpinCFirstInclusion 3)
          (planeFieldSpinCStructureInl s o hR hR₁ hF
            ((planeFieldFrameLiftPullbackEquiv s o hR hR₁ hF ContinuousMap.snd _ _
              (fun _ ↦ rfl)).toEquiv y p))) =
      canonicalSpinCStructureInl (E := TangentSpace (I₁.prod I)) hJ hJ₂ hJ₀ hF' _ h₀ h₂
        (stabilizedPlaneFieldUnitaryFrame (s.pullback ContinuousMap.snd) o
          (Pullback.continuous_section_comp hR ContinuousMap.snd.continuous) (fun p ↦ hR₁ p.2) hF
          hJ hJ₂ hJ₀ hF' h₀ h₂
          (Manifold.norm_tangentSpaceProdInl_eq_one hτ₁)
          (fun p v ↦ Manifold.inner_tangentSpaceProdInl_tangentSpaceProdInr p (τ p.1) v) hJT
          (apply_tangentSpaceProdInr_single_one_of_pullback s o hJι) p) :=
  stabilizedPullbackPlaneFieldSpinCStructureEquiv_toEquiv_inl ..

end OrthonormalFrameBundle

end TauCeti
