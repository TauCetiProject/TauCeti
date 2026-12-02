/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Unitary.UnitaryGroup
public import TauCeti.Geometry.Symplectic.Coadjoint.ComplexProjectiveSpace
public import TauCeti.Geometry.Symplectic.Coadjoint.Orbit

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Geometry.Lie.RightInvariantVectorField
import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Hopf
import TauCeti.Geometry.Manifold.Instances.Unitary.Sphere.Action
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Symplectic.Lagrangian.SymplecticTangent

/-!
# Complex projective space as the homogeneous coadjoint orbit of `U(n + 1)`

The Lie group `U(n + 1) = unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)` acts on complex
projective space `CPⁿ` by `A • [y] = [A y]`. Read on its Lie algebra through the identification
`e` of that Lie algebra with the skew-Hermitian matrices `𝔲(n + 1)`
(`TauCeti.unitaryLieAlgebraEquiv`), the moment map `μ(L) = ⟨Π_L, ·⟩` of the symplectic form
`σ = -2π ω_FS` (`TauCeti.ComplexProjectiveSpace.unitaryMomentMap`) gives at every line `x₀` the
covector `ν = μ(x₀) ∘ e`. Its coadjoint orbit carries two symplectic structures:

* the intrinsic one, the homogeneous manifold `U(n + 1) ⧸ U(n + 1)_ν` with the
  Kirillov–Kostant–Souriau form `ω_ν` (`Module.Dual.coadjointOrbitForm`);
* complex projective space with `σ = -2π ω_FS`, which `μ` maps bijectively onto the coadjoint orbit
  of `μ(x₀)` in `𝔲(n + 1)*` (`TauCeti.ComplexProjectiveSpace.range_unitaryMomentMap`).

This file identifies them. The action and its generators are the following.

* **The orbit maps.** For every line `x`, the map `A ↦ A • x` is smooth
  (`TauCeti.ComplexProjectiveSpace.contMDiff_unitaryGroup_smul`): over a unit vector `y` it is the
  Hopf projection of `A ↦ A y`, the restriction of a linear map of matrices.
* **The generators.** The fundamental vector field of `ξ`, the derivative at the identity of the
  orbit maps, is the vector field `[y] ↦ dmk(X y)` of `X = e ξ`, which is the Hamiltonian vector
  field of the component `⟨μ, X⟩` for `σ`
  (`TauCeti.ComplexProjectiveSpace.fundamentalVectorField_eq_unitaryAction`).
* **The stabilizers.** The coadjoint stabilizer `U(n + 1)_ν` is the stabilizer of the line `x₀`
  (`TauCeti.ComplexProjectiveSpace.stabilizer_coadjointRepresentation_unitaryMomentMap_comp`).

So `[A] ↦ A • x₀` is a well-defined bijection `U(n + 1) ⧸ U(n + 1)_ν → CPⁿ`, since `U(n + 1)`
acts transitively. Pulled back to `U(n + 1)`, both `σ` and the KKS form take the value
`μ(A • x₀) ⁅X, Y⁆` on the generators of left multiplication at `A`: the KKS form because
`A ↦ Ad*_A ν` is an equivariant moment map of the left-invariant Kirillov form, and `σ` because on
the generators of `𝔲(n + 1)` it is the KKS form of the point `μ(A • x₀)` of the orbit
(`TauCeti.ComplexProjectiveSpace.eval₂_unitaryAction_eq_kksForm`). Hence the bijection pulls `σ`
back to `ω_ν`. Its differential is injective because both forms are nondegenerate, and onto because
the generators span every tangent space of `CPⁿ`
(`TauCeti.ComplexProjectiveSpace.orbitTangent_unitaryAction`). So it is a diffeomorphism
(`TauCeti.ComplexProjectiveSpace.coadjointOrbitDiffeomorph`) and a symplectomorphism
`(U(n + 1) ⧸ U(n + 1)_ν, ω_ν) ≃ (CPⁿ, -2π ω_FS)`
(`ComplexProjectiveSpace.mpullback_coadjointOrbitDiffeomorph_neg_two_pi_smul_fubiniStudyForm`, in
the namespace `TauCeti`). It is equivariant and carries the orbit map `[A] ↦ Ad*_A ν` to the
moment map `μ`. At the base point `x₀ = [e₀]`, where `μ(x₀) = ⟨diag(1, 0, …, 0), ·⟩`
(`TauCeti.ComplexProjectiveSpace.unitaryMomentMap_basePoint`), this is the coadjoint orbit of the
rank-one projector `diag(1, 0, …, 0)`.

## Main results

* `TauCeti.ComplexProjectiveSpace.contMDiff_unitaryGroup_smul`: the orbit maps of `U(n + 1)` on
  `CPⁿ` are smooth.
* `TauCeti.ComplexProjectiveSpace.fundamentalVectorField_eq_unitaryAction`: the generators of the
  action of the Lie group `U(n + 1)` are the vector fields of the infinitesimal unitary action.
* `TauCeti.ComplexProjectiveSpace.stabilizer_coadjointRepresentation_unitaryMomentMap_comp`: the
  coadjoint stabilizer of `μ(x₀) ∘ e` is the stabilizer of `x₀`.
* `TauCeti.ComplexProjectiveSpace.coadjointOrbitDiffeomorph`: the diffeomorphism `[A] ↦ A • x₀`
  from the coadjoint orbit onto `CPⁿ`, with `coadjointOrbitDiffeomorph_mk`,
  `coadjointOrbitDiffeomorph_symm_smul` and `coadjointOrbitDiffeomorph_smul`.
* `TauCeti.ComplexProjectiveSpace.unitaryMomentMap_coadjointOrbitDiffeomorph_comp`: it carries the
  orbit map `[A] ↦ Ad*_A ν` to the moment map.
* `ComplexProjectiveSpace.mpullback_coadjointOrbitDiffeomorph_neg_two_pi_smul_fubiniStudyForm`, in
  the namespace `TauCeti`: it pulls `-2π ω_FS` back to the KKS form.

## References

* A. A. Kirillov, *Lectures on the Orbit Method*, Graduate Studies in Mathematics 64, AMS, 2004,
  Section 1.2 (coadjoint orbits and the Kirillov–Kostant–Souriau form).
* V. Guillemin and S. Sternberg, *Convexity properties of the moment mapping*, Invent. Math. 67
  (1982), 491–513 (complex projective space as the coadjoint orbit of a rank-one projector).
-/

public section

noncomputable section

open Function Metric Module Matrix WithLp TauCeti.Lie
open scoped Manifold ContDiff Matrix.Norms.L2Operator

namespace TauCeti.ComplexProjectiveSpace

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField

variable {n : ℕ}

/-- The unitary group `U(n + 1)`, as a Lie group. -/
local notation "𝕌" => unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)

/-- The model space of the Lie group `U(n + 1)`. -/
local notation "𝓘𝕌" => Unitary.model (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)

/-- The identification of the Lie algebra of `U(n + 1)` with `𝔲(n + 1)`, as a linear map. -/
local notation "𝔢" =>
  LinearEquiv.toLinearMap (LieEquiv.toLinearEquiv (unitaryLieAlgebraEquiv (Fin (n + 1))))

/-- The coadjoint stabilizers in the Lie group `U(n + 1)`. -/
local notation "Stab" => Representation.stabilizer (coadjointRepresentation ℝ 𝓘𝕌 𝕌)

/-- The model of the coadjoint orbit of `μ(x₀) ∘ e`. -/
local notation "𝓘O" x₀ =>
  𝓘(ℝ, Subgroup.QuotientModelSpace 𝓘𝕌 (Stab (unitaryMomentMap n x₀ ∘ₗ 𝔢)))

/-! ### The orbit maps and the generators of the action -/

/-- **The orbit maps of `U(n + 1)` on `CPⁿ` are smooth**: for every line `x`, the map `A ↦ A • x`
from the Lie group `U(n + 1)` to `CPⁿ` is smooth. -/
theorem contMDiff_unitaryGroup_smul (x : ComplexProjectiveSpace n) :
    ContMDiff 𝓘𝕌 𝓘(ℝ, Fin n → ℂ) ∞ fun A : 𝕌 ↦ A • x := by
  induction x using ComplexProjectiveSpace.inductionOn with
  | h y =>
    exact ((contMDiff_mk ∞).comp
      (UnitaryGroup.contMDiff_toLinearIsometryEquiv_smul_unitSphere y)).congr fun A ↦ smul_mk A y

/-- **The generators of the action of `U(n + 1)` on `CPⁿ`.** The fundamental vector field of `ξ`
in the Lie algebra of the Lie group `U(n + 1)`, the derivative at the identity of the orbit maps
`A ↦ A • x`, is the vector field `[y] ↦ dmk(X y)` of the skew-Hermitian matrix `X = e ξ`
(`TauCeti.ComplexProjectiveSpace.unitaryAction`), the Hamiltonian vector field of the component
`⟨μ, X⟩` of the moment map for `-2π ω_FS`. -/
theorem fundamentalVectorField_eq_unitaryAction (ξ : GroupLieAlgebra 𝓘𝕌 𝕌)
    (x : ComplexProjectiveSpace n) :
    fundamentalVectorField 𝓘(ℝ, Fin n → ℂ) ξ x =
      unitaryAction n (unitaryLieAlgebraEquiv (Fin (n + 1)) ξ) x := by
  induction x using ComplexProjectiveSpace.inductionOn with
  | h y =>
    have hσ := UnitaryGroup.contMDiff_toLinearIsometryEquiv_smul_unitSphere (m := 2 * n + 1) y
    have hσ1 : UnitaryGroup.toLinearIsometryEquiv (1 : 𝕌) • y = y := by
      rw [map_one, one_smul]
    have hcomp : (fun A : 𝕌 ↦ A • mk n y) =
        mk n ∘ fun A : 𝕌 ↦ UnitaryGroup.toLinearIsometryEquiv A • y :=
      funext fun A ↦ smul_mk A y
    -- Read in `ℂⁿ⁺¹`, the orbit map of `y` is linear in the matrix, and the inclusion of `U(n + 1)`
    -- differentiates to the skew-Hermitian matrix of `ξ`.
    have hcoe : ((↑) : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 →
          EuclideanSpace ℂ (Fin (n + 1))) ∘ (fun A : 𝕌 ↦ UnitaryGroup.toLinearIsometryEquiv A • y) =
        (applyEuclideanCLM (κ := Fin (n + 1))
          (ofLp (y : EuclideanSpace ℂ (Fin (n + 1))))).restrictScalars ℝ ∘ Subtype.val :=
      funext fun A ↦ by simp
    -- `NormedSpace.fromTangentSpace`, through which `mvfderiv` reads tangent vectors of the matrix
    -- space, is `tangentSpaceCastModel` by definition.
    have hξ : mvfderiv 𝓘𝕌 (Subtype.val : 𝕌 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) 1 ξ =
        (unitaryLieAlgebraEquiv (Fin (n + 1)) ξ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :=
      (coe_unitaryLieAlgebraEquiv_apply ξ).symm
    have hu : mvfderiv (𝓡 (2 * n + 1)) ((↑) : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 →
          EuclideanSpace ℂ (Fin (n + 1))) y
          (mfderiv 𝓘𝕌 (𝓡 (2 * n + 1)) (fun A : 𝕌 ↦ UnitaryGroup.toLinearIsometryEquiv A • y) 1 ξ) =
        toEuclideanCLM (𝕜 := ℂ)
          (unitaryLieAlgebraEquiv (Fin (n + 1)) ξ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) y := by
      rw [← mvfderiv_comp_apply_of_eq 1
        ((contMDiff_coe_sphere (m := 1) y).mdifferentiableAt one_ne_zero)
        ((hσ 1).mdifferentiableAt (by simp)) hσ1, hcoe, ContinuousLinearMap.mvfderiv_comp_apply _
        (Unitary.contMDiff_val.mdifferentiableAt (by simp)), hξ,
        ContinuousLinearMap.coe_restrictScalars', applyEuclideanCLM_apply, toEuclideanCLM_apply,
        toLpLin_apply]
    have hmk : MDifferentiableAt (𝓡 (2 * n + 1)) 𝓘(ℝ, Fin n → ℂ) (mk n) y :=
      (contMDiff_mk ∞ y).mdifferentiableAt (by simp)
    -- The orbit map of `[y]` is the Hopf projection of the orbit map of `y`.
    have hd := ((MDifferentiableAt.comp_of_eq 1 hmk ((hσ 1).mdifferentiableAt (by simp))
      hσ1).hasMFDerivAt).congr_of_eventuallyEq_abuse (Filter.EventuallyEq.of_eq hcomp)
    rw [fundamentalVectorField_apply]
    exact ((DFunLike.congr_fun hd.mfderiv ξ).trans (mfderiv_comp_apply_of_eq 1 hmk
      ((hσ 1).mdifferentiableAt (by simp)) hσ1 ξ)).trans (unitaryAction_apply_mk _ y hu).symm

/-- The orbit map of `x` carries the generator of left multiplication by `ξ` at `A` to the
generator of `e ξ` at `A • x`. -/
private theorem mfderiv_smul_fundamentalVectorField (x : ComplexProjectiveSpace n) (A : 𝕌)
    (ξ : GroupLieAlgebra 𝓘𝕌 𝕌) :
    mfderiv 𝓘𝕌 𝓘(ℝ, Fin n → ℂ) (fun B : 𝕌 ↦ B • x) A (fundamentalVectorField 𝓘𝕌 ξ A) =
      unitaryAction n (unitaryLieAlgebraEquiv (Fin (n + 1)) ξ) (A • x) := by
  have hmul : MDifferentiable 𝓘𝕌 𝓘𝕌 (fun B : 𝕌 ↦ B • A) :=
    (contMDiff_mul_right (I := 𝓘𝕌) (n := ∞)).mdifferentiable (by simp)
  have hcomp : (fun B : 𝕌 ↦ B • x) ∘ (fun B : 𝕌 ↦ B • A) = fun B : 𝕌 ↦ B • (A • x) :=
    funext fun B ↦ by rw [Function.comp_apply, smul_eq_mul, mul_smul]
  have hd := (((contMDiff_unitaryGroup_smul (A • x)) 1).mdifferentiableAt (by simp)
    ).hasMFDerivAt.congr_of_eventuallyEq_abuse (Filter.EventuallyEq.of_eq hcomp)
  rw [← fundamentalVectorField_eq_unitaryAction, fundamentalVectorField_apply,
    fundamentalVectorField_apply]
  exact (mfderiv_comp_apply_of_eq 1 ((contMDiff_unitaryGroup_smul x A).mdifferentiableAt
    (by simp)) (hmul 1) (one_smul 𝕌 A) ξ).symm.trans (DFunLike.congr_fun hd.mfderiv ξ)

/-! ### The coadjoint stabilizers -/

/-- **The coadjoint stabilizer of `⟨Π_x, ·⟩` is the stabilizer of the line `x`.** Reading the
moment map `μ(x) = ⟨Π_x, ·⟩` on the Lie algebra of the Lie group `U(n + 1)` through
`TauCeti.unitaryLieAlgebraEquiv`, its coadjoint stabilizer is the stabilizer of `x` for the action
of `U(n + 1)` on `CPⁿ`. -/
theorem stabilizer_coadjointRepresentation_unitaryMomentMap_comp (x : ComplexProjectiveSpace n) :
    Stab (unitaryMomentMap n x ∘ₗ 𝔢) = MulAction.stabilizer 𝕌 x := by
  ext A
  rw [Representation.mem_stabilizer, coadjointRepresentation_comp_unitaryLieAlgebraEquiv,
    LinearMap.cancel_right (LinearEquiv.surjective _),
    ← Representation.mem_stabilizer,
    stabilizer_unitaryCoadjointRepresentation_unitaryMomentMap]

/-! ### The Fubini–Study form on the group -/

/-- **The orbit map of `x₀` pulls `-2π ω_FS` back to the left-invariant Kirillov form of
`μ(x₀) ∘ e`.** On the generators `ξ_G, η_G` of left multiplication at `A`, both forms take the
value `μ(A • x₀) ⁅e ξ, e η⁆`: the left-hand side because `-2π ω_FS` is the KKS form on the
generators of `𝔲(n + 1)`, the right-hand side because `A ↦ Ad*_A ν` is an equivariant moment map
of the Kirillov form. -/
private theorem mpullback_smul_neg_two_pi_smul_fubiniStudyForm (x₀ : ComplexProjectiveSpace n) :
    SmoothForm.mpullback (fun A : 𝕌 ↦ A • x₀) (contMDiff_unitaryGroup_smul x₀)
        ((-(2 * Real.pi)) • fubiniStudyForm n) =
      Dual.leftInvariantKirillovForm (unitaryMomentMap n x₀ ∘ₗ 𝔢) := by
  refine SmoothBundleForm.ext_eval₂ fun A v w ↦ ?_
  -- Write `v` and `w` as the generators `ξ_G(A)` and `η_G(A)` of left multiplication.
  obtain ⟨ξ, rfl⟩ := (bijective_mulRightInvariantVectorField (I := 𝓘𝕌) A).2 v
  obtain ⟨η, rfl⟩ := (bijective_mulRightInvariantVectorField (I := 𝓘𝕌) A).2 w
  dsimp only
  -- The Kirillov form side: `A ↦ Ad*_A ν` is an equivariant moment map, so its cocycle vanishes.
  have hK := SmoothTwoForm.momentCocycle_eq_zero_iff.1
    ((Dual.isEquivariantMomentMap_leftInvariantKirillovForm
      (unitaryMomentMap n x₀ ∘ₗ 𝔢)).momentCocycle_eq_zero A) ξ η
  simp only [InfinitesimalAction.fundamental_apply,
    fundamentalVectorField_eq_mulRightInvariantVectorField] at hK
  -- The `CPⁿ` side: the generators go to the generators of `𝔲(n + 1)`, on which `-2π ω_FS` is the
  -- KKS form.
  rw [SmoothForm.eval₂_mpullback, hK, ← fundamentalVectorField_eq_mulRightInvariantVectorField ξ,
    ← fundamentalVectorField_eq_mulRightInvariantVectorField η,
    mfderiv_smul_fundamentalVectorField, mfderiv_smul_fundamentalVectorField,
    eval₂_unitaryAction_eq_kksForm, Dual.kksForm_mk,
    coadjointRepresentation_comp_unitaryLieAlgebraEquiv, LinearMap.comp_apply,
    unitaryMomentMap_smul, LinearEquiv.coe_coe, LieEquiv.coe_toLinearEquiv, LieEquiv.map_lie]

/-! ### The orbit map of the coadjoint orbit -/

/-- The coadjoint orbits of `U(n + 1)` are `C¹` manifolds, the regularity at which forms are
pulled back. Instance search does not find this within its budget from the smooth structure. -/
private instance instIsManifoldOneQuotientStabilizer
    (ν : Dual ℝ (GroupLieAlgebra 𝓘𝕌 𝕌)) :
    IsManifold 𝓘(ℝ, Subgroup.QuotientModelSpace 𝓘𝕌 (Stab ν)) 1 (𝕌 ⧸ Stab ν) :=
  IsManifold.of_le (n := ∞) (by simp)

variable (x₀ : ComplexProjectiveSpace n)

/-- **The coadjoint orbit of `μ(x₀) ∘ e` as complex projective space**, as a map: the coset of `A`
goes to the line `A • x₀`. It is well defined because the coadjoint stabilizer fixes `x₀`. -/
private def coadjointOrbitMap : 𝕌 ⧸ Stab (unitaryMomentMap n x₀ ∘ₗ 𝔢) → ComplexProjectiveSpace n :=
  Quotient.lift (s := QuotientGroup.leftRel _) (fun A : 𝕌 ↦ A • x₀) fun A B hAB ↦ by
    have hfix : (A⁻¹ * B) • x₀ = x₀ := by
      have h := QuotientGroup.leftRel_apply.1 hAB
      rwa [stabilizer_coadjointRepresentation_unitaryMomentMap_comp,
        MulAction.mem_stabilizer_iff] at h
    rw [← mul_inv_cancel_left A B, mul_smul, hfix]

private theorem coadjointOrbitMap_mk (A : 𝕌) : coadjointOrbitMap x₀ A = A • x₀ :=
  (rfl)

private theorem coadjointOrbitMap_comp_mk :
    coadjointOrbitMap x₀ ∘ QuotientGroup.mk = fun A : 𝕌 ↦ A • x₀ :=
  (rfl)

private theorem contMDiff_coadjointOrbitMap :
    ContMDiff (𝓘O x₀) 𝓘(ℝ, Fin n → ℂ) ∞ (coadjointOrbitMap x₀) :=
  ((Dual.isSubmersion_quotientMk_stabilizer_coadjointRepresentation _).contMDiff_comp_iff
    QuotientGroup.mk_surjective le_rfl).1 (contMDiff_unitaryGroup_smul x₀)

private theorem mpullback_coadjointOrbitMap :
    SmoothForm.mpullback (coadjointOrbitMap x₀) (contMDiff_coadjointOrbitMap x₀)
        ((-(2 * Real.pi)) • fubiniStudyForm n) =
      Dual.coadjointOrbitForm (unitaryMomentMap n x₀ ∘ₗ 𝔢) := by
  have hπ := (Dual.isSubmersion_quotientMk_stabilizer_coadjointRepresentation
    (unitaryMomentMap n x₀ ∘ₗ 𝔢)).contMDiff
  rw [Dual.eq_coadjointOrbitForm_iff _ hπ, SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_congr _ (contMDiff_unitaryGroup_smul x₀) (coadjointOrbitMap_comp_mk x₀),
    mpullback_smul_neg_two_pi_smul_fubiniStudyForm]

private theorem bijective_coadjointOrbitMap : Bijective (coadjointOrbitMap x₀) := by
  refine ⟨fun y z hyz ↦ ?_, fun x ↦ ?_⟩
  · -- If `A x₀ = B x₀`, then `A⁻¹ B` fixes `x₀`, hence `μ(x₀) ∘ e`.
    induction y using QuotientGroup.induction_on with | H A =>
    induction z using QuotientGroup.induction_on with | H B =>
    rw [coadjointOrbitMap_mk, coadjointOrbitMap_mk] at hyz
    refine QuotientGroup.eq.2 ?_
    rw [stabilizer_coadjointRepresentation_unitaryMomentMap_comp, MulAction.mem_stabilizer_iff,
      mul_smul, ← hyz, ← mul_smul, inv_mul_cancel, one_smul]
  · -- `U(n + 1)` acts transitively on `CPⁿ`.
    obtain ⟨A, rfl⟩ := MulAction.exists_smul_eq 𝕌 x₀ x
    exact ⟨A, coadjointOrbitMap_mk x₀ A⟩

private theorem isLocalDiffeomorph_coadjointOrbitMap :
    IsLocalDiffeomorph (𝓘O x₀) 𝓘(ℝ, Fin n → ℂ) ∞ (coadjointOrbitMap x₀) := fun y ↦ by
  have hπ := Dual.isSubmersion_quotientMk_stabilizer_coadjointRepresentation
    (unitaryMomentMap n x₀ ∘ₗ 𝔢)
  -- The differential is injective because the map pulls the nondegenerate form `-2π ω_FS` back to
  -- the nondegenerate KKS form.
  have hinj : Injective (mfderiv (𝓘O x₀) 𝓘(ℝ, Fin n → ℂ) (coadjointOrbitMap x₀) y) :=
    ((isSymplectic_neg_two_pi_smul_fubiniStudyForm.isNondegenerate.isNondegenerate_mpullback_iff
      (contMDiff_coadjointOrbitMap x₀)).1 (mpullback_coadjointOrbitMap x₀ ▸
        (Dual.isSymplectic_coadjointOrbitForm _).isNondegenerate)).2 y
  -- The differential is onto because the generators of `𝔲(n + 1)` span every tangent space of
  -- `CPⁿ`, and they are images of generators of left multiplication on `U(n + 1)`.
  have hsurj : Surjective (mfderiv (𝓘O x₀) 𝓘(ℝ, Fin n → ℂ) (coadjointOrbitMap x₀) y) := by
    induction y using QuotientGroup.induction_on with | H A =>
    intro v
    obtain ⟨X, hX⟩ := ((unitaryAction n).mem_orbitTangent_iff (x := A • x₀) (v := v)).1
      (by rw [orbitTangent_unitaryAction]; exact Submodule.mem_top)
    obtain ⟨ξ, rfl⟩ := (unitaryLieAlgebraEquiv (Fin (n + 1))).surjective X
    refine ⟨mfderiv 𝓘𝕌 _ QuotientGroup.mk A (fundamentalVectorField 𝓘𝕌 ξ A), ?_⟩
    rw [← mfderiv_comp_apply_of_eq A ((contMDiff_coadjointOrbitMap x₀ _).mdifferentiableAt
      (by simp)) ((hπ.contMDiff A).mdifferentiableAt (by simp)) rfl, coadjointOrbitMap_comp_mk,
      mfderiv_smul_fundamentalVectorField]
    exact hX
  refine isLocalDiffeomorphAt_of_injective_mfderiv (s := Set.univ)
    (contMDiff_coadjointOrbitMap x₀).contMDiffOn isOpen_univ (Set.mem_univ y)
    BoundarylessManifold.isInteriorPoint (by simp) hinj ?_
  exact (LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩).finrank_eq

/-! ### The diffeomorphism -/

/-- **Complex projective space is the coadjoint orbit of `U(n + 1)` through `⟨Π_x₀, ·⟩`.** For a
line `x₀`, the map `[A] ↦ A • x₀` is a diffeomorphism from the homogeneous coadjoint orbit
`U(n + 1) ⧸ U(n + 1)_ν` of `ν = μ(x₀) ∘ e` onto `CPⁿ`. It pulls `-2π ω_FS` back to the
Kirillov–Kostant–Souriau form of `ν`
(`ComplexProjectiveSpace.mpullback_coadjointOrbitDiffeomorph_neg_two_pi_smul_fubiniStudyForm`), and
the orbit map `[A] ↦ Ad*_A ν` becomes the moment map
(`TauCeti.ComplexProjectiveSpace.unitaryMomentMap_coadjointOrbitDiffeomorph_comp`). -/
def coadjointOrbitDiffeomorph :
    Diffeomorph (𝓘O x₀) 𝓘(ℝ, Fin n → ℂ) (𝕌 ⧸ Stab (unitaryMomentMap n x₀ ∘ₗ 𝔢))
      (ComplexProjectiveSpace n) ∞ :=
  (isLocalDiffeomorph_coadjointOrbitMap x₀).diffeomorphOfBijective
    (bijective_coadjointOrbitMap x₀)

private theorem coe_coadjointOrbitDiffeomorph :
    ⇑(coadjointOrbitDiffeomorph x₀) = coadjointOrbitMap x₀ :=
  IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _

/-- The diffeomorphism sends the coset of `A` to the line `A • x₀`. -/
@[simp]
theorem coadjointOrbitDiffeomorph_mk (A : 𝕌) : coadjointOrbitDiffeomorph x₀ A = A • x₀ := by
  rw [coe_coadjointOrbitDiffeomorph, coadjointOrbitMap_mk]

/-- The inverse of the diffeomorphism sends the line `A • x₀` to the coset of `A`. -/
@[simp]
theorem coadjointOrbitDiffeomorph_symm_smul (A : 𝕌) :
    (coadjointOrbitDiffeomorph x₀).symm (A • x₀) = A := by
  rw [← coadjointOrbitDiffeomorph_mk x₀ A, Diffeomorph.symm_apply_apply]

/-- The diffeomorphism is equivariant: it sends `B • y` to `B • Φ y`. -/
@[simp]
theorem coadjointOrbitDiffeomorph_smul (B : 𝕌) (y : 𝕌 ⧸ Stab (unitaryMomentMap n x₀ ∘ₗ 𝔢)) :
    coadjointOrbitDiffeomorph x₀ (B • y) = B • coadjointOrbitDiffeomorph x₀ y := by
  induction y using QuotientGroup.induction_on with | H A =>
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, coadjointOrbitDiffeomorph_mk,
    coadjointOrbitDiffeomorph_mk, mul_smul]

/-- **The diffeomorphism intertwines the orbit map with the moment map.** The point `y` of the
coadjoint orbit is the covector `μ(x) ∘ e` of its image `x` in `CPⁿ`: the orbit map
`[A] ↦ Ad*_A ν` becomes the moment map `x ↦ ⟨Π_x, ·⟩`, read on the Lie algebra of `U(n + 1)`. -/
theorem unitaryMomentMap_coadjointOrbitDiffeomorph_comp
    (y : 𝕌 ⧸ Stab (unitaryMomentMap n x₀ ∘ₗ 𝔢)) :
    unitaryMomentMap n (coadjointOrbitDiffeomorph x₀ y) ∘ₗ 𝔢 =
      (coadjointRepresentation ℝ 𝓘𝕌 𝕌).orbitMap (unitaryMomentMap n x₀ ∘ₗ 𝔢) y := by
  induction y using QuotientGroup.induction_on with | H A =>
  rw [Representation.orbitMap_mk, coadjointRepresentation_comp_unitaryLieAlgebraEquiv,
    coadjointOrbitDiffeomorph_mk, unitaryMomentMap_smul]

/-- **`CPⁿ` with `-2π ω_FS` is the coadjoint orbit of `U(n + 1)` with its KKS form.** The
diffeomorphism `[A] ↦ A • x₀` pulls `-2π ω_FS` back to the Kirillov–Kostant–Souriau form of
`μ(x₀) ∘ e`: it is a symplectomorphism `(U(n + 1) ⧸ U(n + 1)_ν, ω_ν) ≃ (CPⁿ, -2π ω_FS)`. -/
theorem mpullback_coadjointOrbitDiffeomorph_neg_two_pi_smul_fubiniStudyForm :
    SmoothForm.mpullback (coadjointOrbitDiffeomorph x₀) (coadjointOrbitDiffeomorph x₀).contMDiff
        ((-(2 * Real.pi)) • fubiniStudyForm n) =
      Dual.coadjointOrbitForm (unitaryMomentMap n x₀ ∘ₗ 𝔢) := by
  rw [SmoothForm.mpullback_congr _ (contMDiff_coadjointOrbitMap x₀)
    (coe_coadjointOrbitDiffeomorph x₀), mpullback_coadjointOrbitMap]

end TauCeti.ComplexProjectiveSpace
