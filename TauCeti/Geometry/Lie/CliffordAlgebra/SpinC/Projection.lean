/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.CliffordAlgebra.SpinC.Basic
public import TauCeti.Geometry.Lie.CliffordAlgebra.Spin.LocalDiffeomorph
public import TauCeti.Geometry.Lie.Tangent.Differential
import TauCeti.Geometry.Manifold.Instances.AddCircle.Circle
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
import TauCeti.Geometry.Lie.InvariantVectorField.Basic

/-!
# The Lie projection of compact Spinᶜ onto `SO(n) × U(1)`

The compact group `Spinᶜ(n) = (Spin(n) × U(1)) / {1, (-1, -1)}` maps to the rotation group by
`[s, z] ↦ π(s)` and to the circle by its determinant character `[s, z] ↦ z²`. This file makes the
rotation part a smooth homomorphism onto the closed special-orthogonal range in the matrix units,
the Lie-group carrier of `SO(n)` used for the compact Spin projection, and shows that together with
the determinant it is a local diffeomorphism

  `Spinᶜ(n) → SO(n) × U(1)`,  `[s, z] ↦ (π(s), z²)`.

On the defining double cover `Spin(n) × U(1)` this map is the product of the Spin projection, a
local diffeomorphism, and the squaring map of the circle, so it is a local diffeomorphism there, and
the quotient map onto `Spinᶜ(n)` is a surjective local diffeomorphism. Consequently its
differential at the identity is a linear isomorphism `spinᶜ(n) ≃ so(n) × u(1)` of the tangent Lie
algebras at the identity. This is the isomorphism through which a connection on a principal
`SO(n) × U(1)`-bundle, such as a Levi-Civita connection together with a unitary connection on a
line, lifts along a `Spinᶜ` structure (see
`TauCeti.PrincipalBundle.IsConnectionForm.mapCoeff_symm_mpullback`).

The topological covering statement is
`CliffordAlgebra.spinCGroup.isQuotientCoveringMap_toSpecialOrthogonal_prod_det`; here the target
is the smooth matrix carrier of `SO(n)` with the operator topology selected by
`Matrix.linftyOpTopologicalSpace`.

## Main definitions

* `CliffordAlgebra.spinCGroup.realToSpecialOrthogonalSmoothRange`: the smooth projection
  `Spinᶜ(n) → SO(n)`, `[s, z] ↦ π(s)`.
* `CliffordAlgebra.spinCGroup.realToSpecialOrthogonalProdDetSmoothRange`: the smooth homomorphism
  `Spinᶜ(n) → SO(n) × U(1)`, `[s, z] ↦ (π(s), z²)`.
* `CliffordAlgebra.spinCGroup.realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv`: its
  differential at the identity, as a continuous linear equivalence of tangent Lie algebras.

## Main results

* `CliffordAlgebra.spinCGroup.ker_realToSpecialOrthogonalRange`: the kernel of the rotation part
  is the central circle.
* `CliffordAlgebra.spinCGroup.isLocalDiffeomorph_realToSpecialOrthogonalProdDetSmoothRange`:
  the map `[s, z] ↦ (π(s), z²)` is a smooth local diffeomorphism.
* `CliffordAlgebra.spinCGroup.coe_realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv`: the
  isomorphism of tangent Lie algebras is the differential of `[s, z] ↦ (π(s), z²)`.
* `spinCGroup.realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv_groupLieAlgebraMap_ofCircle`,
  `CliffordAlgebra.spinCGroup.realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv_symm_zero_prod`:
  the isomorphism sends a tangent vector `v` of the central circle `[1, z]` to `(0, 2 v)`, so its
  inverse sends `(0, v)` to the central direction `v / 2`.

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

local notation "SpecialOrthogonalLieModel(" n ")" =>
  LieSubalgebra.toSubmodule (TauCeti.Lie.lieSubalgebraOfSubgroup
    (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)) (SpecialOrthogonalUnitsRange(n)))

variable (n : ℕ) (hQ : realCliffordForm n 0 ≠ 0)

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel n) (𝓡 1)
local notation "ISO" => 𝓘(ℝ, SpecialOrthogonalLieModel(n))
local notation "IT" => ModelWithCorners.prod 𝓘(ℝ, SpecialOrthogonalLieModel(n)) (𝓡 1)
local notation "G" => spinCGroup (realCliffordForm n 0) hQ

/-- The rotation part `[s, z] ↦ π(s)` of compact `Spinᶜ(n)`, as a continuous homomorphism onto the
closed special-orthogonal range in the matrix units. -/
def realToSpecialOrthogonalRange : G →ₜ* SpecialOrthogonalUnitsRange(n) where
  -- The ascription reads `realCliffordForm n 0` on `Fin n → ℝ`, using `n + 0 ≡ n`.
  toMonoidHom :=
    (QuadraticMap.specialOrthogonalToGeneralLinear
      (realCliffordForm n 0 : QuadraticForm ℝ (Fin n → ℝ))).rangeRestrict.comp
      (toSpecialOrthogonal (realCliffordForm n 0) hQ)
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    exact (isEmbedding_realCliffordSpecialOrthogonalToGeneralLinear n).continuous.comp
      (continuous_toSpecialOrthogonal_pi _ hQ)

/-- The matrix of the rotation part of `x` is the matrix of `toSpecialOrthogonal x`. The
ascription reads `realCliffordForm n 0` on `Fin n → ℝ`, using `n + 0 ≡ n`. -/
@[simp]
theorem coe_realToSpecialOrthogonalRange_apply (x : G) :
    (realToSpecialOrthogonalRange n hQ x : Matrix.GeneralLinearGroup (Fin n) ℝ) =
      QuadraticMap.specialOrthogonalToGeneralLinear
        (realCliffordForm n 0 : QuadraticForm ℝ (Fin n → ℝ))
        (toSpecialOrthogonal (realCliffordForm n 0) hQ x) :=
  (rfl)

/-- On the class of `(s, z)`, the rotation part of `Spinᶜ(n)` is the Spin projection of `s`
between the closed range carriers. -/
@[simp]
theorem realToSpecialOrthogonalRange_mk (s : spinGroup (realCliffordForm n 0)) (z : Circle) :
    realToSpecialOrthogonalRange n hQ (mk (realCliffordForm n 0) hQ (s, z)) =
      realCliffordSpinToSpecialOrthogonalRange n
        (realCliffordSpinContinuousMulEquivUnitsRange n s) := by
  rw [realCliffordSpinContinuousMulEquivUnitsRange_apply,
    realCliffordSpinToSpecialOrthogonalRange_apply_toUnits]
  apply Subtype.ext
  rw [coe_realToSpecialOrthogonalRange_apply, toSpecialOrthogonal_mk]

/-- On `Spin(n) ⊆ Spinᶜ(n)`, the rotation part is the Spin projection between the closed range
carriers. -/
@[simp]
theorem realToSpecialOrthogonalRange_ofSpin (s : spinGroup (realCliffordForm n 0)) :
    realToSpecialOrthogonalRange n hQ (ofSpin (realCliffordForm n 0) hQ s) =
      realCliffordSpinToSpecialOrthogonalRange n
        (realCliffordSpinContinuousMulEquivUnitsRange n s) := by
  rw [ofSpin_apply, realToSpecialOrthogonalRange_mk]

/-- The central circle `[1, z]` of `Spinᶜ(n)` has trivial rotation part. -/
@[simp]
theorem realToSpecialOrthogonalRange_ofCircle (z : Circle) :
    realToSpecialOrthogonalRange n hQ (ofCircle (realCliffordForm n 0) hQ z) = 1 := by
  apply Subtype.ext
  rw [coe_realToSpecialOrthogonalRange_apply, toSpecialOrthogonal_ofCircle, map_one,
    OneMemClass.coe_one]

/-- **The kernel of the rotation part `Spinᶜ(n) → SO(n)` is the central circle** `{[1, z]}`. -/
theorem ker_realToSpecialOrthogonalRange :
    (realToSpecialOrthogonalRange n hQ).toMonoidHom.ker =
      (ofCircle (realCliffordForm n 0) hQ).range := by
  rw [← ker_toSpecialOrthogonal _ hQ (nondegenerate_realCliffordForm n 0)]
  ext x
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
  -- The matrix of the rotation part is that of `toSpecialOrthogonal`, and taking matrices of
  -- special orthogonal maps is injective.
  exact Subtype.ext_iff.trans
    ((isEmbedding_realCliffordSpecialOrthogonalToGeneralLinear n).injective.eq_iff' (map_one _))

/-- The rotation part `[s, z] ↦ π(s)` of compact `Spinᶜ(n)`, as a smooth homomorphism onto the
Lie-group carrier of `SO(n)`. -/
def realToSpecialOrthogonalSmoothRange : ContMDiffMonoidMorphism IC ISO ∞ G
    (SpecialOrthogonalUnitsRange(n)) :=
  (realToSpecialOrthogonalRange n hQ).toContMDiffMonoidMorphism _ _

/-- The smooth rotation part has the continuous rotation part as its underlying map. -/
@[simp]
theorem realToSpecialOrthogonalSmoothRange_apply (x : G) :
    realToSpecialOrthogonalSmoothRange n hQ x = realToSpecialOrthogonalRange n hQ x := by
  rw [realToSpecialOrthogonalSmoothRange, ContinuousMonoidHom.coe_toContMDiffMonoidMorphism]

/-- The smooth homomorphism `Spinᶜ(n) → SO(n) × U(1)`, `[s, z] ↦ (π(s), z²)`, whose components are
the rotation part and the determinant character. -/
def realToSpecialOrthogonalProdDetSmoothRange : ContMDiffMonoidMorphism IC IT ∞ G
    (SpecialOrthogonalUnitsRange(n) × Circle) :=
  ((realToSpecialOrthogonalRange n hQ).prod
    (detContinuousMonoidHom (realCliffordForm n 0) hQ)).toContMDiffMonoidMorphism _ _

/-- The components of `[s, z] ↦ (π(s), z²)` are the rotation part and the determinant. -/
@[simp]
theorem realToSpecialOrthogonalProdDetSmoothRange_apply (x : G) :
    realToSpecialOrthogonalProdDetSmoothRange n hQ x =
      (realToSpecialOrthogonalRange n hQ x, det (realCliffordForm n 0) hQ x) := by
  rw [realToSpecialOrthogonalProdDetSmoothRange, ContinuousMonoidHom.coe_toContMDiffMonoidMorphism]
  exact Prod.ext (rfl) (detContinuousMonoidHom_apply _ hQ x)

/-- On the defining double cover `Spin(n) × U(1)`, the map `[s, z] ↦ (π(s), z²)` is the product of
the Spin projection, read on the Clifford units range, and the squaring map of the circle. -/
private theorem realToSpecialOrthogonalProdDetSmoothRange_comp_mk :
    realToSpecialOrthogonalProdDetSmoothRange n hQ ∘ mk (realCliffordForm n 0) hQ =
      Prod.map (realCliffordSpinToSpecialOrthogonalSmoothRange n ∘ realSpinDiffeomorphUnitsRange n)
        fun z : Circle ↦ z ^ 2 := by
  funext ⟨s, z⟩
  simp

/-- **`Spinᶜ(n) → SO(n) × U(1)` is a local diffeomorphism.** The smooth homomorphism
`[s, z] ↦ (π(s), z²)` from compact `Spinᶜ(n)` to the Lie-group carrier of `SO(n)` times the circle
is a smooth local diffeomorphism. -/
theorem isLocalDiffeomorph_realToSpecialOrthogonalProdDetSmoothRange :
    IsLocalDiffeomorph IC IT ∞ (realToSpecialOrthogonalProdDetSmoothRange n hQ) := by
  -- Test on the double cover `Spin(n) × U(1)`, where the map is a product of local
  -- diffeomorphisms; the quotient map is a surjective local diffeomorphism.
  have hcover : IsLocalDiffeomorph (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)) IT ∞
      (realToSpecialOrthogonalProdDetSmoothRange n hQ ∘ mk (realCliffordForm n 0) hQ) := by
    rw [realToSpecialOrthogonalProdDetSmoothRange_comp_mk]
    exact IsLocalDiffeomorph.prodMap
      (fun s ↦ ((realSpinDiffeomorphUnitsRange n).isLocalDiffeomorph s).comp
        (hg := isLocalDiffeomorph_realCliffordSpinToSpecialOrthogonalSmoothRange n _))
      (Circle.isLocalDiffeomorph_pow two_ne_zero ∞)
  intro x
  obtain ⟨p, rfl⟩ := mk_surjective (realCliffordForm n 0) hQ x
  exact (hcover p).of_comp_right (isLocalDiffeomorph_realMk n hQ p)

/-- The differential at the identity of `[s, z] ↦ (π(s), z²)`, an isomorphism
`spinᶜ(n) ≃ so(n) × u(1)` of tangent Lie algebras. -/
def realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv :
    GroupLieAlgebra IC G ≃L[ℝ] GroupLieAlgebra IT
      (SpecialOrthogonalUnitsRange(n) × Circle) :=
  (isLocalDiffeomorph_realToSpecialOrthogonalProdDetSmoothRange n hQ 1)
    |>.mfderivToContinuousLinearEquiv (by simp)

/-- The isomorphism `spinᶜ(n) ≃ so(n) × u(1)` is the differential at the identity of
`[s, z] ↦ (π(s), z²)`. -/
theorem coe_realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv :
    (realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv n hQ :
        GroupLieAlgebra IC G →L[ℝ]
          GroupLieAlgebra IT (SpecialOrthogonalUnitsRange(n) × Circle)) =
      (realToSpecialOrthogonalProdDetSmoothRange n hQ : G →* _).groupLieAlgebraMap IC IT :=
  ContinuousLinearMap.ext fun ξ ↦
    (DFunLike.congr_fun ((isLocalDiffeomorph_realToSpecialOrthogonalProdDetSmoothRange n hQ 1)
      |>.mfderivToContinuousLinearEquiv_coe (by simp)) ξ).trans
      (MonoidHom.groupLieAlgebraMap_apply _ _ ξ).symm

/-! ### The central direction -/

/-- The squaring map of the circle doubles the tangent vectors at the identity. -/
private theorem mfderiv_sq_one (v : GroupLieAlgebra (𝓡 1) Circle) :
    mfderiv (𝓡 1) (𝓡 1) (fun z : Circle ↦ z ^ 2) 1 v = (2 : ℝ) • v := by
  have hdiag : MDifferentiableAt (𝓡 1) ((𝓡 1).prod (𝓡 1)) (fun z : Circle ↦ (z, z)) 1 :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_id
  have hmul : MDifferentiableAt ((𝓡 1).prod (𝓡 1)) (𝓡 1)
      (fun p : Circle × Circle ↦ p.1 * p.2) ((1 : Circle), (1 : Circle)) :=
    (contMDiff_mul (𝓡 1) 1).mdifferentiableAt one_ne_zero
  -- Squaring is multiplication after the diagonal; generalize to rewrite the dependent `mfderiv`.
  suffices h : ∀ f : Circle → Circle,
      f = (fun p : Circle × Circle ↦ p.1 * p.2) ∘ (fun z ↦ (z, z)) →
        mfderiv (𝓡 1) (𝓡 1) f 1 v = (2 : ℝ) • v from
    h _ (funext fun z ↦ by simp [sq])
  have hd : mfderiv (𝓡 1) ((𝓡 1).prod (𝓡 1)) (fun z : Circle ↦ (z, z)) 1 v = (v, v) := by
    rw [show (fun z : Circle ↦ (z, z)) = fun z ↦ (id z, id z) from rfl,
      mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_id, mfderiv_id]
    rfl
  rintro f rfl
  rw [mfderiv_comp_apply_of_eq 1 hmul hdiag rfl, hd]
  exact (mfderiv_mul_apply_one v v).trans (two_smul ℝ v).symm

/-- **The central circle in `spinᶜ(n) ≃ so(n) × u(1)`.** The differential of `[s, z] ↦ (π(s), z²)`
sends the tangent vector `v` of the central circle `[1, z]` to `(0, 2 v)`: the central circle has
trivial rotation part and determinant `z²`. -/
theorem realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv_groupLieAlgebraMap_ofCircle
    (v : GroupLieAlgebra (𝓡 1) Circle) :
    realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv n hQ
        ((ofCircle (realCliffordForm n 0) hQ).groupLieAlgebraMap (𝓡 1) IC v) =
      (0, (2 : ℝ) • v) := by
  have hι : MDifferentiableAt (𝓡 1) IC (ofCircle (realCliffordForm n 0) hQ) 1 :=
    funext (ofCircleContinuousMonoidHom_apply (realCliffordForm n 0) hQ) ▸
      (TauCeti.Lie.contMDiff_of_continuous_monoidHom (I := 𝓡 1) (I' := IC)
        (ofCircleContinuousMonoidHom _ hQ) (ofCircleContinuousMonoidHom _ hQ).continuous 1)
        |>.mdifferentiableAt (by simp)
  have hφ : MDifferentiableAt IC IT (realToSpecialOrthogonalProdDetSmoothRange n hQ :
      G →* SpecialOrthogonalUnitsRange(n) × Circle) 1 :=
    (isLocalDiffeomorph_realToSpecialOrthogonalProdDetSmoothRange n hQ 1).mdifferentiableAt
      (by simp)
  have hcomp : ⇑((realToSpecialOrthogonalProdDetSmoothRange n hQ : G →* _).comp
      (ofCircle (realCliffordForm n 0) hQ)) =
        fun z : Circle ↦ ((1 : SpecialOrthogonalUnitsRange(n)), z ^ 2) := by
    funext z
    simp [det_ofCircle]
  rw [← ContinuousLinearEquiv.coe_coe, coe_realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv,
    ← ContinuousLinearMap.comp_apply, ← MonoidHom.groupLieAlgebraMap_comp _ _ hφ hι,
    MonoidHom.groupLieAlgebraMap_apply, hcomp, mfderiv_prodMk mdifferentiableAt_const
      ((contMDiff_pow (I := 𝓡 1) (n := ∞) 2).mdifferentiableAt (by simp)), mfderiv_const]
  exact Prod.ext rfl (mfderiv_sq_one v)

/-- **The inverse of `spinᶜ(n) ≃ so(n) × u(1)` on `u(1)`.** An infinitesimal change `v` of the
determinant character lifts to the central circle with half its size: `(0, v)` corresponds to the
tangent vector `v / 2` of the central circle `[1, z]`. The factor `1 / 2` is the inverse of the
derivative `2` of `z ↦ z²`. -/
theorem realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv_symm_zero_prod
    (v : GroupLieAlgebra (𝓡 1) Circle) :
    (realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv n hQ).symm (0, v) =
      (ofCircle (realCliffordForm n 0) hQ).groupLieAlgebraMap (𝓡 1) IC ((2 : ℝ)⁻¹ • v) := by
  refine (ContinuousLinearEquiv.symm_apply_eq _).2 ?_
  rw [realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv_groupLieAlgebraMap_ofCircle,
    smul_inv_smul₀ two_ne_zero]
  -- The two zeros are those of the tangent Lie algebra of `SO(n)` and of its model space.
  rfl

end CliffordAlgebra.spinCGroup
