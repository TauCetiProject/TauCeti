/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.CliffordAlgebra.Spin.Orthogonal
public import TauCeti.Geometry.Lie.CliffordAlgebra.SpinC.Projection
import TauCeti.Geometry.Lie.InvariantVectorField.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic

/-!
# The Lie projection of compact `Spinᶜ` onto `O(n) × U(1)`

The compact group `Spinᶜ(n)` maps onto `SO(n) × U(1)` by `[s, z] ↦ (π(s), z²)`, a local
diffeomorphism onto the product of the Lie-group carrier of `SO(n)` in the matrix units and the
circle (`CliffordAlgebra.spinCGroup.isLocalDiffeomorph_realToSpecialOrthogonalProdDetSmoothRange`).
The smooth orthonormal frame bundle of a Riemannian vector bundle, however, has structure group the
orthogonal group `O(n) = unitary (ℝⁿ →L[ℝ] ℝⁿ)` of Euclidean space.

This file composes the rotation part with the inclusion `SO(n) → O(n)`, an open embedding of Lie
groups (`TauCeti.CliffordAlgebra.realCliffordSpecialOrthogonalToOrthogonal`), to obtain the smooth
homomorphism

  `Spinᶜ(n) → O(n) × U(1)`,  `[s, z] ↦ (π(s), z²)`

(`CliffordAlgebra.spinCGroup.realToOrthogonalProdDetSmooth`), whose first component acts on `ℝⁿ` by
the rotation `v ↦ s v s⁻¹`. It has kernel `{1, [1, -1]}` and image `SO(n) × U(1)`, and as a
composite of local diffeomorphisms it is a local diffeomorphism. So its differential at the identity
is a continuous linear isomorphism `spinᶜ(n) ≃L[ℝ] o(n) × u(1)` between the tangent Lie algebras
(`CliffordAlgebra.spinCGroup.realToOrthogonalProdDetGroupLieAlgebraEquiv`).

This is the isomorphism along which a connection form on a principal `O(n) × U(1)`-bundle, such as
the fibre product of the orthonormal frame bundle with a Levi-Civita connection and the determinant
circle bundle with a unitary connection, lifts to a connection form on a principal
`Spinᶜ(n)`-bundle mapping equivariantly to it, the `Spinᶜ` connection
(`TauCeti.PrincipalBundle.IsConnectionForm.mapCoeff_symm_mpullback`).

## Main definitions

* `CliffordAlgebra.spinCGroup.realToOrthogonalProdDetSmooth`: the smooth homomorphism
  `[s, z] ↦ (π(s), z²) : Spinᶜ(n) → O(n) × U(1)`.
* `CliffordAlgebra.spinCGroup.realToOrthogonalProdDetGroupLieAlgebraEquiv`: its differential at the
  identity, a continuous linear isomorphism `spinᶜ(n) ≃L[ℝ] o(n) × u(1)` between the tangent Lie
  algebras.

## Main results

* `coe_realCliffordSpecialOrthogonalToOrthogonal_realToSpecialOrthogonalRange_apply`: the first
  component acts on `ℝⁿ` through `CliffordAlgebra.spinCGroup.toSpecialOrthogonal`.
* `CliffordAlgebra.spinCGroup.realToOrthogonalProdDetSmooth_ofCircle`: it sends the central circle
  `[1, z]` to `(1, z²)`.
* `CliffordAlgebra.spinCGroup.realToOrthogonalProdDetSmooth_eq_one_iff` and
  `CliffordAlgebra.spinCGroup.range_realToOrthogonalProdDetSmooth`: its kernel is `{1, [1, -1]}`
  and its image is `SO(n) × U(1)`.
* `CliffordAlgebra.spinCGroup.isLocalDiffeomorph_realToOrthogonalProdDetSmooth`: it is a smooth
  local diffeomorphism.
* `CliffordAlgebra.spinCGroup.groupLieAlgebraMap_realCliffordSpecialOrthogonalToOrthogonal_comp`:
  the differential of the rotation part `Spinᶜ(n) → O(n)` is the first component of the
  isomorphism of tangent Lie algebras.
* `CliffordAlgebra.spinCGroup.groupLieAlgebraMap_det`: the differential of the
  determinant `Spinᶜ(n) → U(1)` is its second component. The pointwise forms of these two are
  `CliffordAlgebra.spinCGroup.groupLieAlgebraMap_realCliffordSpecialOrthogonalToOrthogonal_comp_apply`
  and `CliffordAlgebra.spinCGroup.groupLieAlgebraMap_det_apply`, and the real weight of the
  determinant is `Im ∘ ι_*` of the second component
  (`CliffordAlgebra.spinCGroup.groupLieAlgebraWeight_detContinuousMonoidHom_apply`).
* `CliffordAlgebra.spinCGroup.realToOrthogonalProdDetGroupLieAlgebraEquiv_def`: the isomorphism of
  tangent Lie algebras is the one induced by the local diffeomorphism
  (`MonoidHom.groupLieAlgebraEquivOfIsLocalDiffeomorphAt`), on which the generic `Spinᶜ`
  connection form is built.
* `CliffordAlgebra.spinCGroup.exists_groupLieAlgebraMap_ofCircle_eq`: an element of `spinᶜ(n)`
  with zero `o(n)`-component is tangent to the central circle.
* `CliffordAlgebra.spinCGroup.realCliffordSpecialOrthogonalToOrthogonal_comp_comp_mulCircle`,
  `CliffordAlgebra.spinCGroup.groupLieAlgebraMap_realCliffordSpecialOrthogonalToOrthogonal_comp_comp_mulCircle_apply`,
  `CliffordAlgebra.spinCGroup.groupLieAlgebraMap_det_groupLieAlgebraMap_mulCircle`: multiplication
  by the central circle `μ (a, w) = a [1, w]` does not change the rotation part, `π ∘ μ = π ∘ pr₁`
  and `dπ (dμ (ξ, v)) = dπ ξ`, and satisfies `d det (dμ (ξ, v)) = d det ξ + 2 v`. These identities
  give the connection of a twisted `Spinᶜ` structure.
* `CliffordAlgebra.spinCGroup.groupLieAlgebraMap_chargeConj_comp_self`,
  `CliffordAlgebra.spinCGroup.groupLieAlgebraMap_realCliffordSpecialOrthogonalToOrthogonal_comp_comp_chargeConj`,
  `CliffordAlgebra.spinCGroup.groupLieAlgebraMap_det_comp_chargeConj`: the differential `dχ` of
  charge conjugation `χ : [s, z] ↦ [s, z⁻¹]` is an involution of `spinᶜ(n)` that preserves the
  rotation part and negates the determinant part, `dπ ∘ dχ = dπ` and `d det ∘ dχ = -d det`. These
  are the identities that relate the `Spinᶜ` connection of a `Spinᶜ` structure to that of its
  charge conjugate.
  Their pointwise forms are the `_apply` lemmas, `dχ (dχ ξ) = ξ`, `dπ (dχ ξ) = dπ ξ` and
  `d det (dχ ξ) = -d det ξ`.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry* (1989), Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds* (1996), §3.1.
-/

public section

noncomputable section

open CliffordAlgebra Manifold TauCeti TauCeti.CliffordAlgebra
open scoped Manifold ContDiff Matrix.Norms.Operator

namespace CliffordAlgebra.spinCGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace

local notation "SpecialOrthogonalUnitsRange(" n ")" =>
  MonoidHom.range (QuadraticMap.specialOrthogonalToGeneralLinear
    (realCliffordForm n 0 : QuadraticForm ℝ (Fin n → ℝ)))

local notation "EuclideanOrthogonal(" n ")" =>
  unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

variable (n : ℕ) (hQ : realCliffordForm n 0 ≠ 0)

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel n) (𝓡 1)
local notation "IO" => ModelWithCorners.prod
  (Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) (𝓡 1)
local notation "G" => spinCGroup (realCliffordForm n 0) hQ

/-- The smooth homomorphism `Spinᶜ(n) → O(n) × U(1)`, `[s, z] ↦ (π(s), z²)`, from compact
`Spinᶜ(n)` to the orthogonal group of Euclidean space times the circle: its components are the
rotation part, followed by the inclusion `SO(n) → O(n)`, and the determinant character. -/
def realToOrthogonalProdDetSmooth : ContMDiffMonoidMorphism IC IO ∞ G
    (EuclideanOrthogonal(n) × Circle) :=
  (((realCliffordSpecialOrthogonalToOrthogonal n).comp (realToSpecialOrthogonalRange n hQ)).prod
    (detContinuousMonoidHom (realCliffordForm n 0) hQ)).toContMDiffMonoidMorphism _ _

/-- The components of `[s, z] ↦ (π(s), z²) : Spinᶜ(n) → O(n) × U(1)` are the rotation part,
included in `O(n)`, and the determinant. -/
@[simp]
theorem realToOrthogonalProdDetSmooth_apply (x : G) :
    realToOrthogonalProdDetSmooth n hQ x =
      (realCliffordSpecialOrthogonalToOrthogonal n (realToSpecialOrthogonalRange n hQ x),
        det (realCliffordForm n 0) hQ x) := by
  simp [realToOrthogonalProdDetSmooth]

/-- The central circle `[1, z]` goes to `(1, z²)` under
`[s, z] ↦ (π(s), z²) : Spinᶜ(n) → O(n) × U(1)`. -/
theorem realToOrthogonalProdDetSmooth_ofCircle (z : Circle) :
    realToOrthogonalProdDetSmooth n hQ (ofCircle (realCliffordForm n 0) hQ z) = (1, z ^ 2) := by
  simp [det_ofCircle]

/-- The map `Spinᶜ(n) → O(n) × U(1)` is the map `Spinᶜ(n) → SO(n) × U(1)` followed by the
inclusion `SO(n) → O(n)` on the first factor. -/
theorem realToOrthogonalProdDetSmooth_eq_prodMap_comp :
    ⇑(realToOrthogonalProdDetSmooth n hQ) =
      Prod.map (realCliffordSpecialOrthogonalToOrthogonalSmooth n) id ∘
        realToSpecialOrthogonalProdDetSmoothRange n hQ := by
  funext x
  simp

/-- **The rotation part of `Spinᶜ(n)` in `O(n)` on vectors**: the image of `x` in `O(n)`, the first
component of `realToOrthogonalProdDetSmooth n hQ x`, acts on `ℝⁿ` by the special orthogonal
transformation `toSpecialOrthogonal x`, which on the class of `(s, z)` is `v ↦ s v s⁻¹`. -/
@[simp]
theorem coe_realCliffordSpecialOrthogonalToOrthogonal_realToSpecialOrthogonalRange_apply (x : G)
    (v : EuclideanSpace ℝ (Fin n)) :
    (realCliffordSpecialOrthogonalToOrthogonal n (realToSpecialOrthogonalRange n hQ x) :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) v =
      WithLp.toLp 2 ((toSpecialOrthogonal (realCliffordForm n 0) hQ x :
        (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) v.ofLp) := by
  have hx : realToSpecialOrthogonalRange n hQ x =
      ⟨QuadraticMap.specialOrthogonalToGeneralLinear
        (realCliffordForm n 0 : QuadraticForm ℝ (Fin n → ℝ))
        (toSpecialOrthogonal (realCliffordForm n 0) hQ x), _, rfl⟩ :=
    Subtype.ext (coe_realToSpecialOrthogonalRange_apply n hQ x)
  rw [hx, realCliffordSpecialOrthogonalToOrthogonal_mk,
    realCliffordSpecialOrthogonalContinuousMulEquivEuclidean_apply_apply]

/-- **The kernel of `Spinᶜ(n) → O(n) × U(1)`** is `{1, [1, -1]}`, as for `Spinᶜ(n) → SO(n) × U(1)`,
since `SO(n) → O(n)` is injective. -/
theorem realToOrthogonalProdDetSmooth_eq_one_iff (x : G) :
    realToOrthogonalProdDetSmooth n hQ x = 1 ↔
      x = 1 ∨ x = ofCircle (realCliffordForm n 0) hQ (-1) := by
  rw [← realToSpecialOrthogonalProdDetSmoothRange_eq_one_iff, realToOrthogonalProdDetSmooth_apply,
    realToSpecialOrthogonalProdDetSmoothRange_apply, Prod.mk_eq_one, Prod.mk_eq_one,
    (realCliffordSpecialOrthogonalToOrthogonal_injective n).eq_iff' (map_one _)]

/-- **The image of `Spinᶜ(n) → O(n) × U(1)` is `SO(n) × U(1)`**: every special orthogonal
transformation and every point of the circle come from `Spinᶜ(n)`, and nothing else does. -/
theorem range_realToOrthogonalProdDetSmooth :
    Set.range (realToOrthogonalProdDetSmooth n hQ) =
      (specialOrthogonalGroup (EuclideanSpace ℝ (Fin n)) : Set EuclideanOrthogonal(n)) ×ˢ
        Set.univ := by
  simp [realToOrthogonalProdDetSmooth_eq_prodMap_comp, Set.range_comp,
    (realToSpecialOrthogonalProdDetSmoothRange_surjective n hQ).range_eq, ← Set.univ_prod_univ,
    Set.prodMap_image_prod, ← range_realCliffordSpecialOrthogonalToOrthogonal]

/-- **`Spinᶜ(n) → O(n) × U(1)` is a local diffeomorphism**: it is the local diffeomorphism
`Spinᶜ(n) → SO(n) × U(1)` followed by the product of the open inclusion `SO(n) → O(n)` with the
identity of the circle. -/
theorem isLocalDiffeomorph_realToOrthogonalProdDetSmooth :
    IsLocalDiffeomorph IC IO ∞ (realToOrthogonalProdDetSmooth n hQ) := by
  rw [realToOrthogonalProdDetSmooth_eq_prodMap_comp]
  have hid : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (id : Circle → Circle) :=
    (Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph
  have hprod := (isLocalDiffeomorph_realCliffordSpecialOrthogonalToOrthogonalSmooth n).prodMap hid
  exact fun x ↦ (isLocalDiffeomorph_realToSpecialOrthogonalProdDetSmoothRange n hQ x).comp
    (hg := hprod _)

/-- The differential at the identity of `[s, z] ↦ (π(s), z²) : Spinᶜ(n) → O(n) × U(1)`, a
continuous linear isomorphism `spinᶜ(n) ≃L[ℝ] o(n) × u(1)` between the tangent Lie algebras. -/
def realToOrthogonalProdDetGroupLieAlgebraEquiv :
    GroupLieAlgebra IC G ≃L[ℝ] GroupLieAlgebra IO (EuclideanOrthogonal(n) × Circle) :=
  (realToOrthogonalProdDetSmooth n hQ : G →* _)
    |>.groupLieAlgebraEquivOfIsLocalDiffeomorphAt
      (isLocalDiffeomorph_realToOrthogonalProdDetSmooth n hQ 1) (by simp)

/-- The isomorphism `spinᶜ(n) ≃ o(n) × u(1)` is the isomorphism of tangent Lie algebras induced by
the local diffeomorphism `[s, z] ↦ (π(s), z²) : Spinᶜ(n) → O(n) × U(1)`, in the form taken by the
generic `Spinᶜ` connection form API. -/
theorem realToOrthogonalProdDetGroupLieAlgebraEquiv_def :
    realToOrthogonalProdDetGroupLieAlgebraEquiv n hQ =
      MonoidHom.groupLieAlgebraEquivOfIsLocalDiffeomorphAt
        (realToOrthogonalProdDetSmooth n hQ).toMonoidHom
        (isLocalDiffeomorph_realToOrthogonalProdDetSmooth n hQ 1) (by simp) :=
  (rfl)

/-- **An element of `spinᶜ(n) ≃ o(n) × u(1)` without rotation part is tangent to the central
circle** `[1, z]`: it is the image of a tangent vector of the circle under the differential of
`z ↦ [1, z]`. -/
theorem exists_groupLieAlgebraMap_ofCircle_eq {ξ : GroupLieAlgebra IC G}
    (h : (realToOrthogonalProdDetGroupLieAlgebraEquiv n hQ ξ).1 = 0) :
    ∃ γ : GroupLieAlgebra (𝓡 1) Circle,
      ξ = (ofCircle (realCliffordForm n 0) hQ).groupLieAlgebraMap (𝓡 1) IC γ := by
  refine ⟨(2 : ℝ)⁻¹ • (realToOrthogonalProdDetGroupLieAlgebraEquiv n hQ ξ).2, ?_⟩
  refine Eq.trans ?_ (groupLieAlgebraEquivOfIsLocalDiffeomorphAt_symm_zero_prod n hQ
    (isLocalDiffeomorph_realToOrthogonalProdDetSmooth n hQ 1)
    (realToOrthogonalProdDetSmooth_ofCircle n hQ) _)
  refine (ContinuousLinearEquiv.eq_symm_apply _).2 ?_
  rw [← realToOrthogonalProdDetGroupLieAlgebraEquiv_def]
  -- The tangent Lie algebra of `O(n) × U(1)` is definitionally its model space, a product: so
  -- `Prod.ext` applies, and the zero in `h` is the first component of `(0, v)`.
  exact Prod.ext h rfl

/-- The linear isomorphism `spinᶜ(n) ≃L[ℝ] o(n) × u(1)` is the differential at the identity of
`[s, z] ↦ (π(s), z²) : Spinᶜ(n) → O(n) × U(1)`. -/
theorem coe_realToOrthogonalProdDetGroupLieAlgebraEquiv :
    (realToOrthogonalProdDetGroupLieAlgebraEquiv n hQ :
        GroupLieAlgebra IC G →L[ℝ] GroupLieAlgebra IO (EuclideanOrthogonal(n) × Circle)) =
      (realToOrthogonalProdDetSmooth n hQ : G →* _).groupLieAlgebraMap IC IO :=
  MonoidHom.coe_groupLieAlgebraEquivOfIsLocalDiffeomorphAt _ _ _

/-- **The rotation part is the first component.** The homomorphism `Spinᶜ(n) → O(n)`, the
rotation part followed by the inclusion `SO(n) → O(n)`, is the first component of
`[s, z] ↦ (π(s), z²) : Spinᶜ(n) → O(n) × U(1)`. -/
theorem fst_comp_realToOrthogonalProdDetSmooth :
    (MonoidHom.fst EuclideanOrthogonal(n) Circle).comp
        (realToOrthogonalProdDetSmooth n hQ : G →* EuclideanOrthogonal(n) × Circle) =
      ((realCliffordSpecialOrthogonalToOrthogonal n).comp
        (realToSpecialOrthogonalRange n hQ)).toMonoidHom :=
  MonoidHom.ext fun g ↦ congrArg Prod.fst (realToOrthogonalProdDetSmooth_apply n hQ g)

/-- The rotation part `Spinᶜ(n) → O(n)` is smooth. -/
theorem contMDiff_realCliffordSpecialOrthogonalToOrthogonal_comp_realToSpecialOrthogonalRange :
    ContMDiff IC (Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) ∞
      ((realCliffordSpecialOrthogonalToOrthogonal n).comp (realToSpecialOrthogonalRange n hQ)) := by
  refine (contMDiff_fst.comp (realToOrthogonalProdDetSmooth n hQ).contMDiff_toFun).congr fun g ↦ ?_
  exact (congrArg Prod.fst (realToOrthogonalProdDetSmooth_apply n hQ g)).symm

/-- **The differential of the rotation part.** The differential at the identity of the rotation
part `Spinᶜ(n) → O(n)` is the first component of the isomorphism `spinᶜ(n) ≃ o(n) × u(1)`. -/
theorem groupLieAlgebraMap_realCliffordSpecialOrthogonalToOrthogonal_comp :
    ((realCliffordSpecialOrthogonalToOrthogonal n).comp
        (realToSpecialOrthogonalRange n hQ)).toMonoidHom.groupLieAlgebraMap IC
        (Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) =
      (ContinuousLinearMap.fst ℝ _ _).comp
        (realToOrthogonalProdDetGroupLieAlgebraEquiv n hQ :
          GroupLieAlgebra IC G →L[ℝ] GroupLieAlgebra IO (EuclideanOrthogonal(n) × Circle)) := by
  have hfst : MDifferentiableAt IO
      (Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
      (MonoidHom.fst EuclideanOrthogonal(n) Circle) 1 := by
    rw [MonoidHom.coe_fst]
    exact mdifferentiableAt_fst
  have hφ : MDifferentiableAt IC IO
      (realToOrthogonalProdDetSmooth n hQ : G →* EuclideanOrthogonal(n) × Circle) 1 :=
    (realToOrthogonalProdDetSmooth n hQ).contMDiff_toFun.mdifferentiableAt (by simp)
  rw [← fst_comp_realToOrthogonalProdDetSmooth, MonoidHom.groupLieAlgebraMap_comp _ _ hfst hφ,
    MonoidHom.groupLieAlgebraMap_fst, coe_realToOrthogonalProdDetGroupLieAlgebraEquiv]
  -- The two sides differ only in how the factors of the Lie algebra of `O(n) × U(1)` are written:
  -- as Lie algebras of the factors, or as their model spaces, which they are by definition.
  rfl

/-- **The differential of the rotation part**, pointwise: `dπ ξ = (e ξ).1` for the isomorphism
`e : spinᶜ(n) ≃ o(n) × u(1)`. -/
theorem groupLieAlgebraMap_realCliffordSpecialOrthogonalToOrthogonal_comp_apply
    (ξ : GroupLieAlgebra IC G) :
    ((realCliffordSpecialOrthogonalToOrthogonal n).comp
        (realToSpecialOrthogonalRange n hQ)).toMonoidHom.groupLieAlgebraMap IC
        (Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) ξ =
      ((realToOrthogonalProdDetGroupLieAlgebraEquiv n hQ ξ).1 : GroupLieAlgebra
        (Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
        EuclideanOrthogonal(n)) :=
  -- `ContinuousLinearMap.fst` acts on the product of the model spaces, which is the Lie algebra
  -- of `O(n) × U(1)` by definition, so its value at `e ξ` is `(e ξ).1`.
  DFunLike.congr_fun (groupLieAlgebraMap_realCliffordSpecialOrthogonalToOrthogonal_comp n hQ) ξ

/-- **The determinant is the second component.** The determinant character `[s, z] ↦ z²` of
`Spinᶜ(n)` is the second component of `[s, z] ↦ (π(s), z²) : Spinᶜ(n) → O(n) × U(1)`. -/
theorem snd_comp_realToOrthogonalProdDetSmooth :
    (MonoidHom.snd EuclideanOrthogonal(n) Circle).comp
        (realToOrthogonalProdDetSmooth n hQ : G →* EuclideanOrthogonal(n) × Circle) =
      det (realCliffordForm n 0) hQ :=
  MonoidHom.ext fun g ↦ congrArg Prod.snd (realToOrthogonalProdDetSmooth_apply n hQ g)

/-- **The differential of the determinant.** The differential at the identity of the
determinant character `Spinᶜ(n) → U(1)` is the second component of the isomorphism
`spinᶜ(n) ≃ o(n) × u(1)`. -/
theorem groupLieAlgebraMap_det :
    (det (realCliffordForm n 0) hQ).groupLieAlgebraMap IC (𝓡 1) =
      (ContinuousLinearMap.snd ℝ _ _).comp
        (realToOrthogonalProdDetGroupLieAlgebraEquiv n hQ :
          GroupLieAlgebra IC G →L[ℝ] GroupLieAlgebra IO (EuclideanOrthogonal(n) × Circle)) := by
  have hsnd : MDifferentiableAt IO (𝓡 1) (MonoidHom.snd EuclideanOrthogonal(n) Circle) 1 := by
    rw [MonoidHom.coe_snd]
    exact mdifferentiableAt_snd
  have hφ : MDifferentiableAt IC IO
      (realToOrthogonalProdDetSmooth n hQ : G →* EuclideanOrthogonal(n) × Circle) 1 :=
    (realToOrthogonalProdDetSmooth n hQ).contMDiff_toFun.mdifferentiableAt (by simp)
  rw [← snd_comp_realToOrthogonalProdDetSmooth, MonoidHom.groupLieAlgebraMap_comp _ _ hsnd hφ,
    MonoidHom.groupLieAlgebraMap_snd, coe_realToOrthogonalProdDetGroupLieAlgebraEquiv]
  -- As for the rotation part, the two sides differ only in how the factors of the Lie algebra of
  -- `O(n) × U(1)` are written: as Lie algebras of the factors, or as their model spaces.
  rfl

/-- **The differential of the determinant**, pointwise: `d det ξ = (e ξ).2` for the isomorphism
`e : spinᶜ(n) ≃ o(n) × u(1)`. -/
theorem groupLieAlgebraMap_det_apply (ξ : GroupLieAlgebra IC G) :
    (det (realCliffordForm n 0) hQ).groupLieAlgebraMap IC (𝓡 1) ξ =
      ((realToOrthogonalProdDetGroupLieAlgebraEquiv n hQ ξ).2 : GroupLieAlgebra (𝓡 1) Circle) :=
  -- As for the rotation part, `ContinuousLinearMap.snd` at `e ξ` is `(e ξ).2` by definition.
  DFunLike.congr_fun (groupLieAlgebraMap_det n hQ) ξ

/-- **The real weight of the determinant**: the real weight `ξ ↦ Im (ι_* (d det ξ))` of the
determinant character is `Im ∘ ι_*` applied to `(e ξ).2`, for the isomorphism
`e : spinᶜ(n) ≃ o(n) × u(1)`. -/
theorem groupLieAlgebraWeight_detContinuousMonoidHom_apply (ξ : GroupLieAlgebra IC G) :
    (detContinuousMonoidHom (realCliffordForm n 0) hQ).groupLieAlgebraWeight IC ξ =
      imCircleLieAlgebra (realToOrthogonalProdDetGroupLieAlgebraEquiv n hQ ξ).2 := by
  have hdet : ((detContinuousMonoidHom (realCliffordForm n 0) hQ : G →ₜ* Circle) : G →* Circle) =
      det (realCliffordForm n 0) hQ :=
    MonoidHom.ext (detContinuousMonoidHom_apply _ hQ)
  rw [ContinuousMonoidHom.groupLieAlgebraWeight_apply, hdet, groupLieAlgebraMap_det_apply]

/-! ### The differential of multiplication by the central circle -/

/-- **Multiplication by the central circle does not change the rotation part**: `π ∘ μ = π ∘ pr₁`
for the rotation part `π : Spinᶜ(n) → O(n)` and `μ (a, w) = a [1, w]`. -/
theorem realCliffordSpecialOrthogonalToOrthogonal_comp_comp_mulCircle :
    ((realCliffordSpecialOrthogonalToOrthogonal n).comp
        (realToSpecialOrthogonalRange n hQ)).toMonoidHom.comp
        (mulCircle (realCliffordForm n 0) hQ) =
      ((realCliffordSpecialOrthogonalToOrthogonal n).comp
        (realToSpecialOrthogonalRange n hQ)).toMonoidHom.comp (MonoidHom.fst G Circle) :=
  MonoidHom.ext fun g ↦ congrArg (realCliffordSpecialOrthogonalToOrthogonal n) <|
    Subtype.ext ((coe_realToSpecialOrthogonalRange_apply n hQ _).trans
      ((congrArg _ (toSpecialOrthogonal_mulCircle _ hQ g)).trans
        (coe_realToSpecialOrthogonalRange_apply n hQ g.1).symm))

/-- **Multiplication by the central circle does not change the rotation part**, infinitesimally:
`dπ (dμ ζ) = dπ (d pr₁ ζ)` for the rotation part `π : Spinᶜ(n) → O(n)` and `μ (a, w) = a [1, w]`.
-/
theorem groupLieAlgebraMap_realCliffordSpecialOrthogonalToOrthogonal_comp_comp_mulCircle_apply
    (ζ : GroupLieAlgebra ((IC).prod (𝓡 1)) (G × Circle)) :
    ((realCliffordSpecialOrthogonalToOrthogonal n).comp
        (realToSpecialOrthogonalRange n hQ)).toMonoidHom.groupLieAlgebraMap IC
        (Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
        ((mulCircle (realCliffordForm n 0) hQ).groupLieAlgebraMap ((IC).prod (𝓡 1)) IC ζ) =
      ((realCliffordSpecialOrthogonalToOrthogonal n).comp
        (realToSpecialOrthogonalRange n hQ)).toMonoidHom.groupLieAlgebraMap IC
        (Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
        ((MonoidHom.fst G Circle).groupLieAlgebraMap ((IC).prod (𝓡 1)) IC ζ) := by
  have hπ := (contMDiff_realCliffordSpecialOrthogonalToOrthogonal_comp_realToSpecialOrthogonalRange
    n hQ).mdifferentiableAt (x := 1) (by simp)
  have hfst : MDifferentiableAt ((IC).prod (𝓡 1)) IC (MonoidHom.fst G Circle) 1 := by
    rw [MonoidHom.coe_fst]
    exact mdifferentiableAt_fst
  have h := congrArg (fun φ ↦ φ.groupLieAlgebraMap ((IC).prod (𝓡 1))
    (Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) ζ)
    (realCliffordSpecialOrthogonalToOrthogonal_comp_comp_mulCircle n hQ)
  simpa only [MonoidHom.groupLieAlgebraMap_comp _ _ hπ
      ((contMDiff_realMulCircle n hQ).mdifferentiableAt (by simp)),
    MonoidHom.groupLieAlgebraMap_comp _ _ hπ hfst,
    ContinuousLinearMap.comp_apply] using h

/-- **The determinant doubles the central direction**: `d det` sends the tangent vector `v` of the
central circle `[1, z]` to `2 v`, since `det [1, z] = z²`. -/
@[simp]
theorem groupLieAlgebraMap_det_groupLieAlgebraMap_ofCircle (v : GroupLieAlgebra (𝓡 1) Circle) :
    (det (realCliffordForm n 0) hQ).groupLieAlgebraMap IC (𝓡 1)
        ((ofCircle (realCliffordForm n 0) hQ).groupLieAlgebraMap (𝓡 1) IC v) = (2 : ℝ) • v := by
  rw [groupLieAlgebraMap_det_apply, realToOrthogonalProdDetGroupLieAlgebraEquiv_def]
  exact congrArg Prod.snd
    (groupLieAlgebraEquivOfIsLocalDiffeomorphAt_groupLieAlgebraMap_ofCircle n hQ _
      (realToOrthogonalProdDetSmooth_ofCircle n hQ) v)

/-- **The determinant of a product with the central circle**, infinitesimally: for the
multiplication `μ (a, w) = a [1, w]`, `d det (dμ (ξ, v)) = d det ξ + 2 v`, since
`det (a [1, w]) = det a · w²`. -/
@[simp]
theorem groupLieAlgebraMap_det_groupLieAlgebraMap_mulCircle
    (ζ : GroupLieAlgebra ((IC).prod (𝓡 1)) (G × Circle)) :
    (det (realCliffordForm n 0) hQ).groupLieAlgebraMap IC (𝓡 1)
        ((mulCircle (realCliffordForm n 0) hQ).groupLieAlgebraMap ((IC).prod (𝓡 1)) IC ζ) =
      (det (realCliffordForm n 0) hQ).groupLieAlgebraMap IC (𝓡 1)
          ((MonoidHom.fst G Circle).groupLieAlgebraMap ((IC).prod (𝓡 1)) IC ζ) +
        (2 : ℝ) • (MonoidHom.snd G Circle).groupLieAlgebraMap ((IC).prod (𝓡 1)) (𝓡 1) ζ := by
  have hμ : MDifferentiableAt ((IC).prod (𝓡 1)) IC (mulCircle (realCliffordForm n 0) hQ) 1 :=
    (contMDiff_realMulCircle n hQ).mdifferentiableAt (by simp)
  -- `μ` is the identity on the first factor and the central circle on the second.
  rw [MonoidHom.groupLieAlgebraMap_apply_eq_add_of_prod _ hμ, mulCircle_comp_inl,
    MonoidHom.groupLieAlgebraMap_id, ContinuousLinearMap.id_apply,
    mulCircle_comp_inr, map_add, groupLieAlgebraMap_det_groupLieAlgebraMap_ofCircle]

/-! ### The differential of charge conjugation -/

/-- Charge conjugation `χ : [s, z] ↦ [s, z⁻¹]` of `Spinᶜ(n)` is differentiable at the identity. -/
private theorem mdifferentiableAt_chargeConj :
    MDifferentiableAt IC IC (MonoidHom.ofClass (chargeConj (realCliffordForm n 0) hQ)) 1 :=
  (contMDiff_realChargeConj n hQ).mdifferentiableAt (by simp)

/-- **The differential of charge conjugation is an involution**: `dχ ∘ dχ = id` on `spinᶜ(n)`,
since `χ ∘ χ = id`. -/
theorem groupLieAlgebraMap_chargeConj_comp_self :
    ((MonoidHom.ofClass (chargeConj (realCliffordForm n 0) hQ)).groupLieAlgebraMap IC IC).comp
        ((MonoidHom.ofClass (chargeConj (realCliffordForm n 0) hQ)).groupLieAlgebraMap IC IC) =
      ContinuousLinearMap.id ℝ (GroupLieAlgebra IC G) := by
  rw [← MonoidHom.groupLieAlgebraMap_comp _ _ (mdifferentiableAt_chargeConj n hQ)
    (mdifferentiableAt_chargeConj n hQ), ← MonoidHom.groupLieAlgebraMap_id (I := IC)]
  exact congrArg (MonoidHom.groupLieAlgebraMap · IC IC)
    (MonoidHom.ext fun g ↦ chargeConj_chargeConj (realCliffordForm n 0) hQ g)

/-- **The differential of charge conjugation is an involution**, pointwise: `dχ (dχ ξ) = ξ`. -/
@[simp]
theorem groupLieAlgebraMap_chargeConj_comp_self_apply (ξ : GroupLieAlgebra IC G) :
    (MonoidHom.ofClass (chargeConj (realCliffordForm n 0) hQ)).groupLieAlgebraMap IC IC
        ((MonoidHom.ofClass (chargeConj (realCliffordForm n 0) hQ)).groupLieAlgebraMap IC IC ξ) =
      ξ :=
  DFunLike.congr_fun (groupLieAlgebraMap_chargeConj_comp_self n hQ) ξ

/-- **Charge conjugation preserves the differential of the rotation part**: `dπ ∘ dχ = dπ` for the
rotation part `π : Spinᶜ(n) → O(n)`, since `π ∘ χ = π`. -/
theorem groupLieAlgebraMap_realCliffordSpecialOrthogonalToOrthogonal_comp_comp_chargeConj :
    (((realCliffordSpecialOrthogonalToOrthogonal n).comp
        (realToSpecialOrthogonalRange n hQ)).toMonoidHom.groupLieAlgebraMap IC
        (Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))).comp
        ((MonoidHom.ofClass (chargeConj (realCliffordForm n 0) hQ)).groupLieAlgebraMap IC IC) =
      ((realCliffordSpecialOrthogonalToOrthogonal n).comp
        (realToSpecialOrthogonalRange n hQ)).toMonoidHom.groupLieAlgebraMap IC
        (Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) := by
  rw [← MonoidHom.groupLieAlgebraMap_comp _ _
    ((contMDiff_realCliffordSpecialOrthogonalToOrthogonal_comp_realToSpecialOrthogonalRange
      n hQ).mdifferentiableAt (by simp)) (mdifferentiableAt_chargeConj n hQ)]
  refine congrArg (MonoidHom.groupLieAlgebraMap · IC _) (MonoidHom.ext fun g ↦ ?_)
  -- The rotation part of `χ g` is that of `g`.
  have hrange : realToSpecialOrthogonalRange n hQ (chargeConj (realCliffordForm n 0) hQ g) =
      realToSpecialOrthogonalRange n hQ g :=
    Subtype.ext (by rw [coe_realToSpecialOrthogonalRange_apply,
      coe_realToSpecialOrthogonalRange_apply, toSpecialOrthogonal_chargeConj])
  exact congrArg (realCliffordSpecialOrthogonalToOrthogonal n) hrange

/-- **Charge conjugation preserves the differential of the rotation part**, pointwise:
`dπ (dχ ξ) = dπ ξ`. -/
theorem groupLieAlgebraMap_realCliffordSpecialOrthogonalToOrthogonal_comp_comp_chargeConj_apply
    (ξ : GroupLieAlgebra IC G) :
    ((realCliffordSpecialOrthogonalToOrthogonal n).comp
        (realToSpecialOrthogonalRange n hQ)).toMonoidHom.groupLieAlgebraMap IC
        (Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
        ((MonoidHom.ofClass (chargeConj (realCliffordForm n 0) hQ)).groupLieAlgebraMap IC IC ξ) =
      ((realCliffordSpecialOrthogonalToOrthogonal n).comp
        (realToSpecialOrthogonalRange n hQ)).toMonoidHom.groupLieAlgebraMap IC
        (Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) ξ :=
  DFunLike.congr_fun
    (groupLieAlgebraMap_realCliffordSpecialOrthogonalToOrthogonal_comp_comp_chargeConj n hQ) ξ

/-- **Charge conjugation negates the differential of the determinant**: `d det ∘ dχ = -d det` for
the determinant character `det : Spinᶜ(n) → U(1)`, since `det (χ g) = (det g)⁻¹` and inversion
has differential `-1` at the identity. -/
theorem groupLieAlgebraMap_det_comp_chargeConj :
    ((det (realCliffordForm n 0) hQ).groupLieAlgebraMap IC (𝓡 1)).comp
        ((MonoidHom.ofClass (chargeConj (realCliffordForm n 0) hQ)).groupLieAlgebraMap IC IC) =
      -(det (realCliffordForm n 0) hQ).groupLieAlgebraMap IC (𝓡 1) := by
  have hdet : MDifferentiableAt IC (𝓡 1) (det (realCliffordForm n 0) hQ) 1 :=
    (contMDiff_realDet n hQ).mdifferentiableAt (by simp)
  have hinv : MDifferentiableAt (𝓡 1) (𝓡 1) (invMonoidHom : Circle →* Circle) 1 :=
    (contMDiff_inv (𝓡 1) 1).mdifferentiableAt one_ne_zero
  -- `det ∘ χ = inv ∘ det`.
  have hcomp : (det (realCliffordForm n 0) hQ).comp
      (MonoidHom.ofClass (chargeConj (realCliffordForm n 0) hQ)) =
      invMonoidHom.comp (det (realCliffordForm n 0) hQ) :=
    MonoidHom.ext fun g ↦ det_chargeConj (realCliffordForm n 0) hQ g
  rw [← MonoidHom.groupLieAlgebraMap_comp _ _ hdet (mdifferentiableAt_chargeConj n hQ), hcomp,
    MonoidHom.groupLieAlgebraMap_comp _ _ hinv hdet]
  ext ξ
  rw [ContinuousLinearMap.comp_apply, MonoidHom.groupLieAlgebraMap_apply, coe_invMonoidHom,
    GroupLieAlgebra.mfderiv_inv_one_apply]
  simp

/-- **Charge conjugation negates the differential of the determinant**, pointwise:
`d det (dχ ξ) = -d det ξ`. -/
@[simp]
theorem groupLieAlgebraMap_det_comp_chargeConj_apply (ξ : GroupLieAlgebra IC G) :
    (det (realCliffordForm n 0) hQ).groupLieAlgebraMap IC (𝓡 1)
        ((MonoidHom.ofClass (chargeConj (realCliffordForm n 0) hQ)).groupLieAlgebraMap IC IC ξ) =
      -(det (realCliffordForm n 0) hQ).groupLieAlgebraMap IC (𝓡 1) ξ :=
  DFunLike.congr_fun (groupLieAlgebraMap_det_comp_chargeConj n hQ) ξ

end CliffordAlgebra.spinCGroup
