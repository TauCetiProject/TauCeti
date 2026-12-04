/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.CliffordAlgebra.SpinC.Basic
public import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Character
public import Mathlib.Algebra.Exact.Basic
public import TauCeti.Geometry.Lie.Adjoint.Conjugation
public import TauCeti.Geometry.Lie.FundamentalVectorField.Circle

/-!
# The infinitesimal determinant of Spinᶜ

The determinant character has weight two on the central circle, whereas half-spinors have
weight one. Consequently a determinant infinitesimal parameter `a` lifts centrally as `a / 2`.
We construct this right inverse of the actual determinant differential and the resulting
splitting into its kernel and the determinant parameter. The exponential of the right inverse
is the central path `[1, exp(ia/2)]`; it is not a group-theoretic square-root character.

The operator-norm derivative of this path in the framed half-spin representation is proved
in `TauCeti.Geometry.Lie.CliffordAlgebra.SpinC.HalfSpin`.

In the tangent space at the identity, the model space of the group, the derivative at `0` of the
central circle `t ↦ [1, exp (t i)]` is the linear map `t ↦ ζ_t`
(`CliffordAlgebra.spinCGroup.realCentralLift`). Read in the model space, the determinant lift of `a`
is `ζ_(a / 2)`
(`spinCGroup.leftInvariantDerivationLinearIsometryEquivModelVectorSpace_realDetLieLift`).
Its values are fixed by the adjoint action
(`CliffordAlgebra.spinCGroup.adjointContinuousLinearMap_realCentralLift`), and on a representation
on which the central circle acts with weight `k` the vector `ζ_t` acts infinitesimally by `k t i`
(`CliffordAlgebra.spinCGroup.fundamentalLinearMap_realCentralLift`); on the determinant fiber this
is `2 t i` (`CliffordAlgebra.spinCGroup.fundamentalLinearMap_realCentralLift_detFiber`). These are
the vectors in which connection forms on principal `Spinᶜ` bundles are translated when the
connection on the determinant line changes. No global principal connection is
constructed here.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds* (1996), §3.1.
-/

public section

noncomputable section

open CliffordAlgebra Manifold TauCeti TauCeti.CliffordAlgebra
open scoped Manifold ContDiff

namespace CliffordAlgebra.spinCGroup

variable (n : ℕ) (hQ : realCliffordForm n 0 ≠ 0)

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel n) (𝓡 1)
local notation "G" => spinCGroup (realCliffordForm n 0) hQ
local notation "𝔤" => LeftInvariantDerivation IC G

/-- The actual determinant differential, normalized using `exp(it)` on the target circle,
is twice the central infinitesimal parameter. -/
@[simp]
theorem lieWeight_detContinuousMonoidHom_lieMap_ofCircleContinuousMonoidHom
    (X : LeftInvariantDerivation (𝓡 1) Circle) :
    ContinuousMonoidHom.lieWeight (I := IC) (detContinuousMonoidHom _ hQ)
        (ContinuousMonoidHom.lieMap (I := 𝓡 1) (I' := IC)
          (ofCircleContinuousMonoidHom _ hQ) X) =
      2 * circleLieAlgebraEquiv X := by
  have h := LinearMap.congr_fun
    (ContinuousMonoidHom.lieWeight_comp (I := 𝓡 1) (I' := IC)
      (detContinuousMonoidHom _ hQ) (ofCircleContinuousMonoidHom _ hQ)) X
  simpa using h.symm

/-- The canonical central lift of an infinitesimal determinant parameter. The factor `1/2`
is forced by the differential of the square character. -/
def realDetLieLift : ℝ →ₗ[ℝ] 𝔤 :=
  (ContinuousMonoidHom.lieMap (I := 𝓡 1) (I' := IC)
    (ofCircleContinuousMonoidHom _ hQ)).toLinearMap.comp
      (circleLieAlgebraEquiv.symm.toLinearMap.comp ((1 / 2 : ℝ) • LinearMap.id))

/-- Formula for the central lift in normalized circle Lie-algebra coordinates. -/
theorem realDetLieLift_apply (a : ℝ) :
    realDetLieLift n hQ a =
      ContinuousMonoidHom.lieMap (I := 𝓡 1) (I' := IC) (ofCircleContinuousMonoidHom _ hQ)
        (circleLieAlgebraEquiv.symm (a / 2)) := by
  simp [realDetLieLift, div_eq_mul_inv, mul_comm]

/-- The central half-parameter lift is a right inverse of the determinant differential. -/
@[simp]
theorem lieWeight_detContinuousMonoidHom_realDetLieLift (a : ℝ) :
    ContinuousMonoidHom.lieWeight (I := IC) (detContinuousMonoidHom _ hQ)
      (realDetLieLift n hQ a) = a := by
  -- Congruence avoids costly dependent rewriting through the Lie-algebra models.
  calc
    _ = ContinuousMonoidHom.lieWeight (I := IC) (detContinuousMonoidHom _ hQ)
        (ContinuousMonoidHom.lieMap (I := 𝓡 1) (I' := IC) (ofCircleContinuousMonoidHom _ hQ)
          (circleLieAlgebraEquiv.symm (a / 2))) :=
      congrArg (ContinuousMonoidHom.lieWeight (I := IC) (detContinuousMonoidHom _ hQ))
        (realDetLieLift_apply n hQ a)
    _ = 2 * circleLieAlgebraEquiv (circleLieAlgebraEquiv.symm (a / 2)) :=
      lieWeight_detContinuousMonoidHom_lieMap_ofCircleContinuousMonoidHom n hQ _
    _ = a := by rw [LinearEquiv.apply_symm_apply]; ring

/-- Exponentiating the infinitesimal determinant lift gives the half-speed central path. -/
@[simp]
theorem lieExp_realDetLieLift (a : ℝ) :
    lieExp (realDetLieLift n hQ a) = ofCircle _ hQ (Circle.exp (a / 2)) := by
  rw [realDetLieLift_apply, ← ContinuousMonoidHom.map_lieExp, lieExp_circle,
    ofCircleContinuousMonoidHom_apply]

/-- A Lie-algebra ray in the determinant lift exponentiates to the half-speed central ray. -/
@[simp]
theorem lieExp_smul_realDetLieLift (t a : ℝ) :
    lieExp (t • realDetLieLift n hQ a) = ofCircle _ hQ (Circle.exp (t * a / 2)) := by
  -- Congruence avoids dependent rewriting through the Spinᶜ Lie-algebra model.
  calc
    _ = lieExp (realDetLieLift n hQ (t * a)) :=
      congrArg (fun X : 𝔤 ↦ lieExp X) ((realDetLieLift n hQ).map_smul t a).symm
    _ = _ := lieExp_realDetLieLift n hQ (t * a)

/-- The adjoint action fixes the central determinant lift. -/
@[simp]
theorem Ad_realDetLieLift (g : G) (a : ℝ) :
    Lie.Ad (I := IC) g (realDetLieLift n hQ a) = realDetLieLift n hQ a := by
  apply Lie.Ad_apply_eq_self_of_forall_commute
  intro t
  simp only [lieExp_smul_realDetLieLift]
  exact Subgroup.mem_center_iff.mp (ofCircle_mem_center _ hQ _) g

/-- The central determinant lift brackets trivially with every infinitesimal element. -/
@[simp]
theorem lie_realDetLieLift (X : 𝔤) (a : ℝ) : ⁅X, realDetLieLift n hQ a⁆ = 0 := by
  have h := Lie.hasDerivAt_Ad_lieExp_smul_apply_zero (I := IC) X (realDetLieLift n hQ a)
  simp only [Ad_realDetLieLift] at h
  exact h.unique (hasDerivAt_const 0 _)

/-- Bracketing the central determinant lift with any infinitesimal element gives zero. -/
@[simp]
theorem realDetLieLift_lie (a : ℝ) (X : 𝔤) : ⁅realDetLieLift n hQ a, X⁆ = 0 := by
  calc
    _ = -⁅X, realDetLieLift n hQ a⁆ := (lie_skew (realDetLieLift n hQ a) X).symm
    _ = -(0 : 𝔤) := congrArg Neg.neg (lie_realDetLieLift n hQ X a)
    _ = 0 := neg_zero

/-- Adding a determinant lift multiplies the exponential by the half-speed central phase. -/
@[simp]
theorem lieExp_add_realDetLieLift (X : 𝔤) (a : ℝ) :
    lieExp (X + realDetLieLift n hQ a) =
      lieExp X * ofCircle _ hQ (Circle.exp (a / 2)) := by
  calc
    _ = lieExp X * lieExp (realDetLieLift n hQ a) :=
      lieExp_add_of_commute (I := IC) (fun t ↦ by
        simp only [lieExp_smul_realDetLieLift]
        exact Subgroup.mem_center_iff.mp (ofCircle_mem_center _ hQ _) _)
    _ = _ := congrArg (fun z : G ↦ lieExp X * z) (lieExp_realDetLieLift n hQ a)

/-- The determinant differential is onto, even though the determinant character has no
chosen global square-root section. -/
theorem lieWeight_detContinuousMonoidHom_surjective :
    Function.Surjective (ContinuousMonoidHom.lieWeight (I := IC) (detContinuousMonoidHom _ hQ)) :=
  fun a ↦ ⟨realDetLieLift n hQ a, lieWeight_detContinuousMonoidHom_realDetLieLift n hQ a⟩

local notation "d" => ContinuousMonoidHom.lieWeight (I := IC) (detContinuousMonoidHom _ hQ)

/-- The determinant differential splits the Spinᶜ Lie algebra linearly. The second factor
is a determinant parameter, so reconstruction uses its half-speed central lift. -/
def realDetLieLinearEquiv : (LinearMap.ker d × ℝ) ≃ₗ[ℝ] 𝔤 :=
  ((LinearMap.exact_subtype_ker_map d).splitSurjectiveEquiv
    (LinearMap.ker d).injective_subtype
      ⟨realDetLieLift n hQ, by
        apply LinearMap.ext
        intro a
        exact lieWeight_detContinuousMonoidHom_realDetLieLift n hQ a⟩).val.symm

/-- Reconstruction adds the kernel component to the half-speed central lift. -/
@[simp]
theorem realDetLieLinearEquiv_apply (p : LinearMap.ker d × ℝ) :
    realDetLieLinearEquiv n hQ p = (p.1 : 𝔤) + realDetLieLift n hQ p.2 :=
  -- Mathlib has no application lemma for `splitSurjectiveEquiv`. Its forward splitting is
  -- the inverse of `ofBijective` on the sum of the kernel inclusion and chosen section;
  -- our inverse splitting therefore reconstructs by that sum, definitionally.
  (rfl)

/-- Every infinitesimal Spinᶜ element decomposes uniquely into an element of the determinant
kernel and the central lift of a determinant parameter. -/
theorem existsUnique_add_realDetLieLift_eq (X : 𝔤) :
    ∃! p : LinearMap.ker d × ℝ, (p.1 : 𝔤) + realDetLieLift n hQ p.2 = X := by
  simpa only [realDetLieLinearEquiv_apply] using
    (Function.bijective_iff_existsUnique _).mp (realDetLieLinearEquiv n hQ).bijective X

/-- The inverse splitting removes the central lift of the actual determinant differential. -/
@[simp]
theorem realDetLieLinearEquiv_symm_apply (X : 𝔤) :
    (realDetLieLinearEquiv n hQ).symm X =
      (⟨X - realDetLieLift n hQ (d X), by simp⟩, d X) := by
  apply (realDetLieLinearEquiv n hQ).injective
  exact ((realDetLieLinearEquiv n hQ).apply_symm_apply X).trans
    (by simp only [realDetLieLinearEquiv_apply, sub_add_cancel])

/-! ### The central lift in the tangent space at the identity -/

section CentralLift

attribute [local instance] finrank_real_complex_fact'

/-- The **central lift** `t ↦ ζ_t` of `Spinᶜ(n)`, the derivative at `0` of the central circle
`t ↦ [1, exp (t i)]`: the derivative at `0` of `Circle.exp` followed by that at `1` of the central
inclusion `z ↦ [1, z]`. Its values lie in the Lie algebra read as the tangent space at the identity,
the model space of `Spinᶜ(n)`, on which the infinitesimal actions of representations
(`TauCeti.fundamentalLinearMap`) and the local potentials of connection forms are defined. -/
def realCentralLift : ℝ →L[ℝ] realSpinLieModel n × EuclideanSpace ℝ (Fin 1) :=
  (mfderiv (𝓡 1) IC (ofCircle _ hQ) 1).comp (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp 0)

/-- **The central lift is the determinant lift read in the model space.** The left-invariant
derivation `CliffordAlgebra.spinCGroup.realDetLieLift n hQ a`, evaluated at the identity, is the
central lift `ζ_(a / 2)`. The results about the determinant lift, such as its exponential and its
`Ad`-invariance, thus apply to the central lift. -/
@[simp high]
theorem leftInvariantDerivationLinearIsometryEquivModelVectorSpace_realDetLieLift (a : ℝ) :
    leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := IC)
      (realDetLieLift n hQ a) = realCentralLift n hQ (a / 2) := by
  -- Read in the model space, the generator of `Circle.exp` is its velocity at `0`.
  have hgen : leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := 𝓡 1)
      (circleLieAlgebraEquiv.symm (a / 2)) = mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp 0 (a / 2) := by
    have hX := hasMFDerivAt_mulInvariantExp_smul_zero (I := 𝓡 1)
      (leftInvariantDerivationEquivGroupLieAlgebra BoundarylessManifold.isInteriorPoint
        (circleLieAlgebraEquiv.symm 1))
    have hexp : (fun t : ℝ ↦ mulInvariantExp (I := 𝓡 1)
        (t • leftInvariantDerivationEquivGroupLieAlgebra BoundarylessManifold.isInteriorPoint
          (circleLieAlgebraEquiv.symm 1))) = Circle.exp := by
      funext t
      rw [← map_smul, ← lieExp_eq_mulInvariantExp, ← map_smul, smul_eq_mul, mul_one,
        lieExp_circle]
    rw [hexp] at hX
    refine Eq.trans ?_ (DFunLike.congr_fun hX.mfderiv (a / 2)).symm
    -- The tangent space at `0` is the type synonym `ℝ`, so the velocity is read off by `change`.
    change _ = (a / 2) • (leftInvariantDerivationEquivGroupLieAlgebra
      BoundarylessManifold.isInteriorPoint (circleLieAlgebraEquiv.symm 1) :
        EuclideanSpace ℝ (Fin 1))
    rw [leftInvariantDerivationLinearIsometryEquivModelVectorSpace_apply, ← map_smul, ← map_smul,
      smul_eq_mul, mul_one]
  rw [realDetLieLift_apply, ContinuousMonoidHom.lieMap_def,
    leftInvariantDerivationLinearIsometryEquivModelVectorSpace_lieMap, hgen,
    ContinuousMonoidHom.coe_toContMDiffMonoidMorphism,
    show ⇑(ofCircleContinuousMonoidHom _ hQ) = ⇑(ofCircle _ hQ) from
      funext (ofCircleContinuousMonoidHom_apply _ hQ)]
  rfl

/-- **The central lift is fixed by the adjoint action**, since the central circle commutes with
every element of `Spinᶜ(n)`. -/
@[simp]
theorem adjointContinuousLinearMap_realCentralLift (g : G) (t : ℝ) :
    Lie.adjointContinuousLinearMap (I := IC) g (realCentralLift n hQ t) =
      realCentralLift n hQ t := by
  have hconj : (Lie.conjDiffeomorph (I := IC) (n := 1) g) ∘ ofCircle _ hQ = ofCircle _ hQ :=
    funext fun z ↦ by
      rw [Function.comp_apply, Lie.conjDiffeomorph_apply,
        Subgroup.mem_center_iff.mp (ofCircle_mem_center _ hQ z) g, mul_inv_cancel_right]
  -- The chain rule for `conj g ∘ ofCircle = ofCircle` at `1`.
  have h := mfderiv_comp_apply_of_eq (1 : Circle)
    ((Lie.conjDiffeomorph (I := IC) (n := 1) g).mdifferentiable one_ne_zero 1)
    ((contMDiff_realOfCircle n hQ).mdifferentiableAt (by simp)) (map_one _)
    (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp 0 t)
  rw [hconj] at h
  exact (Lie.adjointContinuousLinearMap_apply (I := IC) g (realCentralLift n hQ t)).trans h.symm

/-- **The central lift acts with the weight of a representation.** If the central circle acts on
a complex representation `V` of `Spinᶜ(n)` with weight `k`, `[1, z] • v = z ^ k • v`, then `ζ_t`
acts infinitesimally by multiplication by `k t i`. Half-spinors have weight one and the
determinant line has weight two. -/
theorem fundamentalLinearMap_realCentralLift {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [DistribMulAction G V]
    [SMulCommClass G ℝ V] [ContMDiffSMul IC 𝓘(ℝ, V) 1 G V] (k : ℤ)
    (hk : ∀ (z : Circle) (v : V), ofCircle _ hQ z • v = ((z : ℂ) ^ k) • v) (t : ℝ) (v : V) :
    fundamentalLinearMap IC G V (realCentralLift n hQ t) v = ((k : ℂ) * t * Complex.I) • v := by
  -- The orbit map of `v` along the central circle is `z ↦ z ^ k • v`.
  let L : ℂ →L[ℝ] V := (ContinuousLinearMap.id ℝ ℂ).smulRight v
  have horbit : (fun g : G ↦ g • v) ∘ ofCircle _ hQ =
      (L ∘ fun c : ℂ ↦ c ^ k) ∘ fun z : Circle ↦ (z : ℂ) := by
    funext z
    simp [L, hk]
  have hcoe : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) 1 :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero
  have hpow : HasFDerivAt (fun c : ℂ ↦ c ^ k)
      (((k : ℂ) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) ((1 : Circle) : ℂ) := by
    have h := ((hasStrictDerivAt_zpow k ((1 : Circle) : ℂ)
      (Or.inl (Circle.coe_ne_zero 1))).hasDerivAt.hasFDerivAt).restrictScalars ℝ
    convert h using 1
    ext
    simp [mul_comm]
  -- Read in `ℂ`, the derivative of `Circle.exp` at `0` sends `t` to `t i`.
  have hexp : mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) 1 (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp 0 t) =
      (t : ℂ) * Complex.I := by
    have h := (mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) 1).map_smul t
      (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp 0 (1 : ℝ))
    rw [mvfderiv_coe_mfderiv_circleExp, Complex.real_smul] at h
    -- The tangent spaces are type synonyms, so `t = t • 1` is passed by congruence.
    refine (congrArg (mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) 1) ?_).trans h
    exact (congrArg (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp 0) (mul_one t).symm).trans
      ((mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp 0).map_smul t (1 : ℝ))
  -- The chain rule along the central circle at `1`.
  have h := mvfderiv_comp_apply_of_eq (1 : Circle)
    ((ContMDiffSMul.contMDiff_smul_const (I := IC) (I' := 𝓘(ℝ, V)) (n := 1) v).mdifferentiableAt
      one_ne_zero)
    ((contMDiff_realOfCircle n hQ).mdifferentiableAt (by simp)) (map_one _)
    (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp 0 t)
  have hLpow := L.hasFDerivAt.comp ((1 : Circle) : ℂ) hpow
  have h₂ := mvfderiv_comp_apply_of_differentiableAt hLpow.differentiableAt hcoe
    (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp 0 t)
  rw [hLpow.fderiv, hexp] at h₂
  rw [horbit] at h
  -- The Lie algebra vector `ζ_t` is the composite derivative; the steps are joined by
  -- transitivity, since its type is the model space rather than the tangent space at `1`.
  refine (fundamentalLinearMap_apply (I := IC) _ v).trans (h.symm.trans (h₂.trans ?_))
  simp [L, mul_assoc]

/-- **The central lift acts on the determinant line by `2 t i`**: the determinant character has
weight two on the central circle, `det [1, z] = z²`. -/
theorem fundamentalLinearMap_realCentralLift_detFiber (t : ℝ) (w : DetFiber n hQ) :
    fundamentalLinearMap IC G (DetFiber n hQ) (realCentralLift n hQ t) w =
      (2 * t * Complex.I) • w := by
  rw [fundamentalLinearMap_realCentralLift n hQ 2
      (fun z w ↦ by rw [DetFiber.ofCircle_smul, zpow_ofNat]) t w, Int.cast_ofNat]

end CentralLift

end CliffordAlgebra.spinCGroup
