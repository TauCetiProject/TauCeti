/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.CliffordAlgebra.SpinC.Basic
public import TauCeti.Geometry.Lie.CliffordAlgebra.SpinC.Determinant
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
* `CliffordAlgebra.spinCGroup.realToSpecialOrthogonalProdDetSmoothRange_surjective` and
  `CliffordAlgebra.spinCGroup.realToSpecialOrthogonalProdDetSmoothRange_eq_one_iff`: the map
  `[s, z] ↦ (π(s), z²)` is onto, with kernel `{1, [1, -1]}`.
* `CliffordAlgebra.spinCGroup.isLocalDiffeomorph_realToSpecialOrthogonalProdDetSmoothRange`:
  the map `[s, z] ↦ (π(s), z²)` is a smooth local diffeomorphism.
* `CliffordAlgebra.spinCGroup.realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv_def` and
  `CliffordAlgebra.spinCGroup.coe_realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv`: the
  isomorphism of tangent Lie algebras is the one induced by the local diffeomorphism
  (`MonoidHom.groupLieAlgebraEquivOfIsLocalDiffeomorphAt`), the differential of
  `[s, z] ↦ (π(s), z²)`.
* `CliffordAlgebra.spinCGroup.realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv_lie`,
  `CliffordAlgebra.spinCGroup.fst_realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv_lie`,
  `CliffordAlgebra.spinCGroup.snd_realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv_lie`: it
  and its two components preserve brackets.
* `spinCGroup.groupLieAlgebraEquivOfIsLocalDiffeomorphAt_groupLieAlgebraMap_ofCircle`,
  `CliffordAlgebra.spinCGroup.groupLieAlgebraEquivOfIsLocalDiffeomorphAt_symm_zero_prod`: for any
  homomorphism `Spinᶜ(n) → H × U(1)` that is a local diffeomorphism at the identity and sends the
  central circle `[1, z]` to `(1, z²)`, such as `[s, z] ↦ (π(s), z²)` into `SO(n) × U(1)` or
  `O(n) × U(1)`, the induced isomorphism of tangent Lie algebras sends a tangent vector `v` of the
  central circle to `(0, 2 v)`, and its inverse sends `(0, v)` to `v / 2`.
* `spinCGroup.realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv_groupLieAlgebraMap_ofCircle`,
  `CliffordAlgebra.spinCGroup.realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv_symm_zero_prod`:
  the isomorphism sends a tangent vector `v` of the central circle `[1, z]` to `(0, 2 v)`, so its
  inverse sends `(0, v)` to the central direction `v / 2`.
* `fundamentalLinearMap_realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv_symm_zero_prod`: on a
  representation on which the central circle acts with weight `k`, the determinant direction
  `e⁻¹(0, γ)` acts by `k γ / 2`.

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

/-- The rotation part of `x` is trivial exactly when `toSpecialOrthogonal x` is. -/
theorem realToSpecialOrthogonalRange_eq_one_iff (x : G) :
    realToSpecialOrthogonalRange n hQ x = 1 ↔ toSpecialOrthogonal (realCliffordForm n 0) hQ x = 1 :=
  -- The matrix of the rotation part is that of `toSpecialOrthogonal`, and taking matrices of
  -- special orthogonal maps is injective.
  Subtype.ext_iff.trans
    ((isEmbedding_realCliffordSpecialOrthogonalToGeneralLinear n).injective.eq_iff' (map_one _))

/-- **The kernel of the rotation part `Spinᶜ(n) → SO(n)` is the central circle** `{[1, z]}`. -/
theorem ker_realToSpecialOrthogonalRange :
    (realToSpecialOrthogonalRange n hQ).toMonoidHom.ker =
      (ofCircle (realCliffordForm n 0) hQ).range := by
  rw [← ker_toSpecialOrthogonal _ hQ (nondegenerate_realCliffordForm n 0)]
  ext x
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
  exact realToSpecialOrthogonalRange_eq_one_iff n hQ x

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

/-- The map `[s, z] ↦ (π(s), z²)` is the pair of the rotation part and the determinant character,
as monoid homomorphisms. -/
theorem realToSpecialOrthogonalProdDetSmoothRange_eq_prod (x : G) :
    realToSpecialOrthogonalProdDetSmoothRange n hQ x =
      (realToSpecialOrthogonalRange n hQ).toMonoidHom.prod
        (detContinuousMonoidHom (realCliffordForm n 0) hQ).toMonoidHom x := by
  simp [detContinuousMonoidHom_apply]

/-- **`Spinᶜ(n) → SO(n) × U(1)` is onto.** Every rotation lifts to `Spin(n)`, and every point of
the circle has a square root. -/
theorem realToSpecialOrthogonalProdDetSmoothRange_surjective :
    Function.Surjective (realToSpecialOrthogonalProdDetSmoothRange n hQ) := by
  rintro ⟨⟨_, y, rfl⟩, z⟩
  obtain ⟨x, hx⟩ := toSpecialOrthogonal_prod_det_surjective _ hQ
    (spinToSpecialOrthogonal_surjective_of_posDef _ (posDef_realCliffordForm_zero n)) (y, z)
  rw [MonoidHom.prod_apply, Prod.mk.injEq] at hx
  refine ⟨x, ?_⟩
  rw [realToSpecialOrthogonalProdDetSmoothRange_apply, hx.2]
  exact Prod.ext (Subtype.ext (by rw [coe_realToSpecialOrthogonalRange_apply, hx.1])) (rfl)

/-- **The kernel of `Spinᶜ(n) → SO(n) × U(1)`** is `{1, [1, -1]}`: `[s, z] ↦ (π(s), z²)` is
trivial exactly on the identity and the central element `[1, -1] = [-1, 1]`. -/
theorem realToSpecialOrthogonalProdDetSmoothRange_eq_one_iff (x : G) :
    realToSpecialOrthogonalProdDetSmoothRange n hQ x = 1 ↔
      x = 1 ∨ x = ofCircle (realCliffordForm n 0) hQ (-1) := by
  rw [← mem_ker_toSpecialOrthogonal_prod_det_iff _ hQ (nondegenerate_realCliffordForm n 0)]
  simp [Prod.mk_eq_one, realToSpecialOrthogonalRange_eq_one_iff]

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

/-- The differential at the identity of `[s, z] ↦ (π(s), z²)`, a continuous linear isomorphism
`spinᶜ(n) ≃L[ℝ] so(n) × u(1)` between the tangent Lie algebras. -/
def realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv :
    GroupLieAlgebra IC G ≃L[ℝ] GroupLieAlgebra IT
      (SpecialOrthogonalUnitsRange(n) × Circle) :=
  (realToSpecialOrthogonalProdDetSmoothRange n hQ : G →* _)
    |>.groupLieAlgebraEquivOfIsLocalDiffeomorphAt
      (isLocalDiffeomorph_realToSpecialOrthogonalProdDetSmoothRange n hQ 1) (by simp)

/-- The isomorphism `spinᶜ(n) ≃ so(n) × u(1)` is the isomorphism of tangent Lie algebras induced by
the local diffeomorphism `[s, z] ↦ (π(s), z²)`, in the form taken by the generic `Spinᶜ` connection
form API. -/
theorem realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv_def :
    realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv n hQ =
      MonoidHom.groupLieAlgebraEquivOfIsLocalDiffeomorphAt
        (realToSpecialOrthogonalProdDetSmoothRange n hQ).toMonoidHom
        (isLocalDiffeomorph_realToSpecialOrthogonalProdDetSmoothRange n hQ 1) (by simp) :=
  (rfl)

/-- The isomorphism `spinᶜ(n) ≃ so(n) × u(1)` is the differential at the identity of
`[s, z] ↦ (π(s), z²)`. -/
theorem coe_realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv :
    (realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv n hQ :
        GroupLieAlgebra IC G →L[ℝ]
          GroupLieAlgebra IT (SpecialOrthogonalUnitsRange(n) × Circle)) =
      (realToSpecialOrthogonalProdDetSmoothRange n hQ : G →* _).groupLieAlgebraMap IC IT :=
  MonoidHom.coe_groupLieAlgebraEquivOfIsLocalDiffeomorphAt _ _ _

/-- **`spinᶜ(n) ≃ so(n) × u(1)` preserves brackets**, as the differential at the identity of the
smooth homomorphism `[s, z] ↦ (π(s), z²)`. -/
theorem realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv_lie (a b : GroupLieAlgebra IC G) :
    realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv n hQ ⁅a, b⁆ =
      ⁅realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv n hQ a,
        realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv n hQ b⁆ :=
  (realToSpecialOrthogonalProdDetSmoothRange n hQ).groupLieAlgebraEquivOfIsLocalDiffeomorphAt_lie
    _ _ a b

/-- The `so(n)`-component of `spinᶜ(n) ≃ so(n) × u(1)` preserves brackets. -/
theorem fst_realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv_lie (a b : GroupLieAlgebra IC G) :
    (realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv n hQ ⁅a, b⁆).1 =
      ⁅Prod.fst (α := GroupLieAlgebra ISO (SpecialOrthogonalUnitsRange(n)))
          (β := GroupLieAlgebra (𝓡 1) Circle)
          (realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv n hQ a),
        Prod.fst (α := GroupLieAlgebra ISO (SpecialOrthogonalUnitsRange(n)))
          (β := GroupLieAlgebra (𝓡 1) Circle)
          (realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv n hQ b)⁆ :=
  (congrArg Prod.fst (realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv_lie n hQ a b)).trans
    (GroupLieAlgebra.fst_lie _ _)

/-- The `u(1)`-component of `spinᶜ(n) ≃ so(n) × u(1)` preserves brackets. -/
theorem snd_realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv_lie (a b : GroupLieAlgebra IC G) :
    (realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv n hQ ⁅a, b⁆).2 =
      ⁅Prod.snd (α := GroupLieAlgebra ISO (SpecialOrthogonalUnitsRange(n)))
          (β := GroupLieAlgebra (𝓡 1) Circle)
          (realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv n hQ a),
        Prod.snd (α := GroupLieAlgebra ISO (SpecialOrthogonalUnitsRange(n)))
          (β := GroupLieAlgebra (𝓡 1) Circle)
          (realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv n hQ b)⁆ :=
  (congrArg Prod.snd (realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv_lie n hQ a b)).trans
    (GroupLieAlgebra.snd_lie _ _)

/-! ### The central direction -/

section CentralDirection

variable {EH : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  {HH : Type*} [TopologicalSpace HH] {IH : ModelWithCorners ℝ EH HH}
  {H : Type*} [Group H] [TopologicalSpace H] [ChartedSpace HH H]

/-- **The central circle under a homomorphism that squares it.** If `φ : Spinᶜ(n) → H × U(1)` is a
local diffeomorphism at the identity sending the central circle `[1, z]` to `(1, z²)`, the induced
isomorphism `spinᶜ(n) ≃ Lie(H) × u(1)` sends the tangent vector `v` of the central circle to
`(0, 2 v)`. -/
theorem groupLieAlgebraEquivOfIsLocalDiffeomorphAt_groupLieAlgebraMap_ofCircle
    {φ : G →* H × Circle} (hφ : IsLocalDiffeomorphAt IC (IH.prod (𝓡 1)) ∞ φ 1)
    (hφι : ∀ z, φ (ofCircle (realCliffordForm n 0) hQ z) = (1, z ^ 2))
    (v : GroupLieAlgebra (𝓡 1) Circle) :
    φ.groupLieAlgebraEquivOfIsLocalDiffeomorphAt hφ (by simp)
        ((ofCircle (realCliffordForm n 0) hQ).groupLieAlgebraMap (𝓡 1) IC v) =
      (0, (2 : ℝ) • v) := by
  have hι : MDifferentiableAt (𝓡 1) IC (ofCircle (realCliffordForm n 0) hQ) 1 :=
    (contMDiff_realOfCircle n hQ 1).mdifferentiableAt (by simp)
  have hcomp : ⇑(φ.comp (ofCircle (realCliffordForm n 0) hQ)) =
      fun z : Circle ↦ ((1 : H), z ^ 2) :=
    funext hφι
  rw [← ContinuousLinearEquiv.coe_coe, MonoidHom.coe_groupLieAlgebraEquivOfIsLocalDiffeomorphAt,
    ← ContinuousLinearMap.comp_apply,
    ← MonoidHom.groupLieAlgebraMap_comp _ _ (hφ.mdifferentiableAt (by simp)) hι,
    MonoidHom.groupLieAlgebraMap_apply, hcomp, mfderiv_prodMk mdifferentiableAt_const
      ((contMDiff_pow (I := 𝓡 1) (n := ∞) 2).mdifferentiableAt (by simp)), mfderiv_const]
  -- The first zero is that of the model space of `H`, the second that of its tangent Lie
  -- algebra, which is the model space by definition.
  exact Prod.ext rfl (GroupLieAlgebra.mfderiv_sq_one_apply v)

/-- **The inverse of `spinᶜ(n) ≃ Lie(H) × u(1)` on `u(1)`.** If `φ : Spinᶜ(n) → H × U(1)` is a local
diffeomorphism at the identity sending the central circle `[1, z]` to `(1, z²)`, the inverse of the
induced isomorphism of tangent Lie algebras sends `(0, v)` to the tangent vector `v / 2` of the
central circle. The factor `1 / 2` is the inverse of the derivative `2` of `z ↦ z²`. -/
theorem groupLieAlgebraEquivOfIsLocalDiffeomorphAt_symm_zero_prod
    {φ : G →* H × Circle} (hφ : IsLocalDiffeomorphAt IC (IH.prod (𝓡 1)) ∞ φ 1)
    (hφι : ∀ z, φ (ofCircle (realCliffordForm n 0) hQ z) = (1, z ^ 2))
    (v : GroupLieAlgebra (𝓡 1) Circle) :
    (φ.groupLieAlgebraEquivOfIsLocalDiffeomorphAt hφ (by simp)).symm (0, v) =
      (ofCircle (realCliffordForm n 0) hQ).groupLieAlgebraMap (𝓡 1) IC ((2 : ℝ)⁻¹ • v) := by
  refine (ContinuousLinearEquiv.symm_apply_eq _).2 ?_
  rw [groupLieAlgebraEquivOfIsLocalDiffeomorphAt_groupLieAlgebraMap_ofCircle n hQ hφ hφι,
    smul_inv_smul₀ two_ne_zero]
  -- The two zeros are those of the tangent Lie algebra of `H` and of its model space.
  rfl

end CentralDirection

/-- The central circle `[1, z]` goes to `(1, z²)` under `[s, z] ↦ (π(s), z²)`. -/
theorem realToSpecialOrthogonalProdDetSmoothRange_ofCircle (z : Circle) :
    realToSpecialOrthogonalProdDetSmoothRange n hQ (ofCircle (realCliffordForm n 0) hQ z) =
      (1, z ^ 2) := by
  simp [det_ofCircle]

/-- **The central circle in `spinᶜ(n) ≃ so(n) × u(1)`.** The differential of `[s, z] ↦ (π(s), z²)`
sends the tangent vector `v` of the central circle `[1, z]` to `(0, 2 v)`: the central circle has
trivial rotation part and determinant `z²`. -/
theorem realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv_groupLieAlgebraMap_ofCircle
    (v : GroupLieAlgebra (𝓡 1) Circle) :
    realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv n hQ
        ((ofCircle (realCliffordForm n 0) hQ).groupLieAlgebraMap (𝓡 1) IC v) =
      (0, (2 : ℝ) • v) :=
  groupLieAlgebraEquivOfIsLocalDiffeomorphAt_groupLieAlgebraMap_ofCircle n hQ _
    (realToSpecialOrthogonalProdDetSmoothRange_ofCircle n hQ) v

/-- **The inverse of `spinᶜ(n) ≃ so(n) × u(1)` on `u(1)`.** An infinitesimal change `v` of the
determinant character lifts to the central circle with half its size: `(0, v)` corresponds to the
tangent vector `v / 2` of the central circle `[1, z]`. The factor `1 / 2` is the inverse of the
derivative `2` of `z ↦ z²`. -/
theorem realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv_symm_zero_prod
    (v : GroupLieAlgebra (𝓡 1) Circle) :
    (realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv n hQ).symm (0, v) =
      (ofCircle (realCliffordForm n 0) hQ).groupLieAlgebraMap (𝓡 1) IC ((2 : ℝ)⁻¹ • v) :=
  groupLieAlgebraEquivOfIsLocalDiffeomorphAt_symm_zero_prod n hQ _
    (realToSpecialOrthogonalProdDetSmoothRange_ofCircle n hQ) v

/-- **The determinant direction acts with half the central weight.** If the central circle acts on
a complex representation `V` of `Spinᶜ(n)` with weight `k`, `[1, z] • v = z ^ k • v`, then the
preimage `e⁻¹(0, γ)` of a tangent vector `γ` of the circle under `e : spinᶜ(n) ≃ so(n) × u(1)` acts
infinitesimally by multiplication by `k γ / 2`, where `γ` is read as an imaginary number through
the differential of `Circle → ℂ` at `1`. -/
theorem fundamentalLinearMap_realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv_symm_zero_prod
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    [DistribMulAction G V] [SMulCommClass G ℝ V] [ContMDiffSMul IC 𝓘(ℝ, V) 1 G V] (k : ℤ)
    (hk : ∀ (z : Circle) (v : V), ofCircle _ hQ z • v = ((z : ℂ) ^ k) • v)
    (γ : GroupLieAlgebra (𝓡 1) Circle) (v : V) :
    fundamentalLinearMap IC G V ((realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv n hQ).symm
        (0, γ)) v =
      ((k : ℂ) * mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) 1 γ / 2) • v := by
  rw [realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv_symm_zero_prod,
    MonoidHom.groupLieAlgebraMap_apply]
  refine (fundamentalLinearMap_mfderiv_ofCircle n hQ k hk _ v).trans ?_
  rw [map_smul, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat]
  congr 1
  ring

end CliffordAlgebra.spinCGroup
