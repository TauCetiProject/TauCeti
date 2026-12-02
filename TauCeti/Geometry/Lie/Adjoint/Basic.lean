/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.GroupLieAlgebra
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Lie.Basic
public import TauCeti.Geometry.Lie.Adjoint.Conjugation
public import TauCeti.Geometry.Lie.RightInvariantVectorField
public import TauCeti.Geometry.Lie.Tangent.Differential
import Mathlib.Analysis.Normed.Operator.Mul
import TauCeti.Geometry.Lie.InvariantVectorField.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The tangent-space adjoint action of a Lie group

The tangent-space adjoint action is the differential at the identity of conjugation. We first prove
that this differential transports left-invariant vector fields. Naturality of the manifold Lie
bracket then shows that it is a Lie algebra automorphism, and the composition law for conjugation
gives the representation law. A subsequent file transports this construction to the Lie algebra
of left-invariant derivations.

The construction works over any nontrivially normed field. Its differential only requires a
`C¹` Lie group; preservation of the bracket uses Mathlib's regularity threshold
`minSmoothness 𝕜 3`, which is `3` over the real and complex numbers.

## Main definitions

* `TauCeti.Lie.tangentAd`: the resulting tangent Lie algebra automorphism.

## Main results

* `TauCeti.Lie.mfderiv_mul_right_mulInvariantVectorField`: right translation by `g` carries the
  left-invariant vector field of `X` to that of `Ad_{g⁻¹} X`.
* `TauCeti.Lie.mulInvariantVectorField_eq_mulRightInvariantVectorField_adjoint`: the
  left-invariant vector field of `X` at `g` is the right-invariant vector field of `Ad_g X` at `g`.
* `TauCeti.Lie.mfderiv_mul_left_mfderiv_inv`: translated back to the identity, the derivative of
  inversion at `g` is `-Ad_g`.
* `TauCeti.Lie.adjointContinuousLinearMap_lie`: the differential preserves the Lie bracket.
* `TauCeti.Lie.tangentAd_mul`: the tangent adjoint automorphism respects group multiplication.
* `TauCeti.Lie.adjointContinuousLinearMap_eq_id`: the adjoint action of a commutative Lie group is
  trivial.
* `MonoidHom.groupLieAlgebraMap_adjointContinuousLinearMap`: a homomorphism intertwines the
  adjoint actions of its differential at the identity, `dφ (Ad_k ξ) = Ad_{φ k} (dφ ξ)`.
* `MonoidHom.symm_adjointContinuousLinearMap_of_groupLieAlgebraMap_eq`: when that differential is
  a linear equivalence `e`, its inverse intertwines the adjoint actions the other way.
* `MonoidHom.mvfderiv_adjointContinuousLinearMap`: for a homomorphism `φ` into a normed algebra,
  the differential of `φ` at the identity carries `Ad_g X` to `φ g * dφ X * φ g⁻¹`.
* `MonoidHom.adjointContinuousLinearMap_eq_id_of_mem_ker`: when that differential is injective,
  the kernel of the homomorphism acts trivially on the Lie algebra.
* `TauCeti.Lie.adjointContinuousLinearMap_prod`: the adjoint action of a product of Lie groups is
  the product of the adjoint actions.

## References

* Sébastien Gouëzel's `Mathlib.Geometry.Manifold.GroupLieAlgebra`, especially
  `inverse_mfderiv_mul_left`, `mpullback_mulInvariantVectorField`, and
  `mulInvariantVector_mlieBracket`; the corresponding conjugation arguments below adapt the
  derivative-inverse and pullback/bracket proof patterns developed there.
-/

public section

noncomputable section

namespace TauCeti.Lie

open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

section Differential

variable [LieGroup I 1 G]

/-- The continuous linear equivalence given by the differential of conjugation at the identity. -/
def adjointContinuousLinearEquiv (g : G) :
    GroupLieAlgebra I G ≃L[𝕜] GroupLieAlgebra I G :=
  (conjDiffeomorph (I := I) (n := 1) g).mfderivToContinuousLinearEquiv (by simp) 1

@[simp]
theorem adjointContinuousLinearEquiv_coe (g : G) :
    (adjointContinuousLinearEquiv (I := I) g :
      GroupLieAlgebra I G →L[𝕜] GroupLieAlgebra I G) =
        mfderiv I I (conjDiffeomorph (I := I) (n := 1) g) 1 := by
  exact Diffeomorph.mfderivToContinuousLinearEquiv_coe _ _

/-- The continuous linear map underlying the differential of conjugation at the identity. -/
def adjointContinuousLinearMap (g : G) :
    GroupLieAlgebra I G →L[𝕜] GroupLieAlgebra I G :=
  adjointContinuousLinearEquiv (I := I) g

@[simp]
theorem adjointContinuousLinearMap_apply (g : G) (X : GroupLieAlgebra I G) :
    adjointContinuousLinearMap (I := I) g X =
      mfderiv I I (conjDiffeomorph (I := I) (n := 1) g) 1 X := by
  congr 1
  exact adjointContinuousLinearEquiv_coe (I := I) g

@[simp]
theorem adjointContinuousLinearMap_one :
    adjointContinuousLinearMap (I := I) (1 : G) =
      ContinuousLinearMap.id 𝕜 (GroupLieAlgebra I G) := by
  rw [adjointContinuousLinearMap]
  rw [adjointContinuousLinearEquiv_coe]
  -- `GroupLieAlgebra I G` is the tangent model space `E`; expose it for `mfderiv_id`.
  change @Eq (E →L[𝕜] E) _ _
  rw [← mfderiv_id]
  apply mfderiv_congr
  have h := congrArg
    (fun f : TauCeti.Diff I G 1 ↦ (f : G → G))
    (map_one (conj (I := I) (n := 1)))
  simpa only [conj_apply, Diffeomorph.coe_one] using h

/-- **The adjoint action of a commutative Lie group is trivial.** Conjugation by `g` is the
identity map of a commutative group, so its differential `Ad_g` at the identity is the identity. -/
@[simp]
theorem adjointContinuousLinearMap_eq_id [IsMulCommutative G] (g : G) :
    adjointContinuousLinearMap (I := I) g = ContinuousLinearMap.id 𝕜 (GroupLieAlgebra I G) := by
  rw [← adjointContinuousLinearMap_one (I := I) (G := G), adjointContinuousLinearMap,
    adjointContinuousLinearMap, adjointContinuousLinearEquiv_coe,
    adjointContinuousLinearEquiv_coe]
  -- Both sides are differentials at `1` of conjugations, and conjugation by `g` is conjugation by
  -- `1` in a commutative group.
  congr 2
  ext x
  simp [mul_comm' g x]

@[simp]
theorem adjointContinuousLinearMap_mul (g h : G) :
    adjointContinuousLinearMap (I := I) (g * h) =
      (adjointContinuousLinearMap (I := I) g).comp
        (adjointContinuousLinearMap (I := I) h) := by
  simp only [adjointContinuousLinearMap, adjointContinuousLinearEquiv_coe]
  -- The tangent fibers in this model-with-corners presentation share the model space `E`.
  change @Eq (E →L[𝕜] E) _ _
  have hfun :
      conjDiffeomorph (I := I) (n := 1) (g * h) =
        (conjDiffeomorph (I := I) (n := 1) g) ∘
          (conjDiffeomorph (I := I) (n := 1) h) := by
    have hmap := congrArg
      (fun f : TauCeti.Diff I G 1 ↦ (f : G → G))
      (map_mul (conj (I := I) (n := 1)) g h)
    simpa only [conj_apply, Diffeomorph.coe_mul] using hmap
  rw [mfderiv_congr (I := I) (I' := I) hfun]
  rw [mfderiv_comp (I := I) (I' := I) (I'' := I) _
    (((conjDiffeomorph (I := I) (n := 1) g).mdifferentiable (by simp)) _)
    (((conjDiffeomorph (I := I) (n := 1) h).mdifferentiable (by simp)) _)]
  rw [mfderiv_congr_point (I := I) (I' := I)
    (f := conjDiffeomorph (I := I) (n := 1) g)
    (x := conjDiffeomorph (I := I) (n := 1) h 1) (x' := 1)
    (by simp)]
  rfl

/-- The adjoint action of `g` undoes that of `g⁻¹`: `Ad_g (Ad_{g⁻¹} X) = X`. -/
theorem adjointContinuousLinearMap_adjointContinuousLinearMap_inv (g : G)
    (X : GroupLieAlgebra I G) :
    adjointContinuousLinearMap (I := I) g (adjointContinuousLinearMap (I := I) g⁻¹ X) = X := by
  rw [← ContinuousLinearMap.comp_apply, ← adjointContinuousLinearMap_mul, mul_inv_cancel,
    adjointContinuousLinearMap_one, ContinuousLinearMap.id_apply]

/-- The adjoint action of `g⁻¹` undoes that of `g`: `Ad_{g⁻¹} (Ad_g X) = X`. -/
theorem adjointContinuousLinearMap_inv_adjointContinuousLinearMap (g : G)
    (X : GroupLieAlgebra I G) :
    adjointContinuousLinearMap (I := I) g⁻¹ (adjointContinuousLinearMap (I := I) g X) = X := by
  simpa only [inv_inv] using adjointContinuousLinearMap_adjointContinuousLinearMap_inv g⁻¹ X

/-- **Naturality of the adjoint action.** A group homomorphism `φ : K →* G` intertwines the adjoint
actions: `dφ (Ad_k ξ) = Ad_{φ k} (dφ ξ)`, where `dφ` is the differential of `φ` at the identity
(zero if `φ` is not differentiable there, in which case both sides vanish). -/
theorem _root_.MonoidHom.groupLieAlgebraMap_adjointContinuousLinearMap
    {F HK : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace HK]
    {J : ModelWithCorners 𝕜 F HK} {K : Type*} [TopologicalSpace K] [ChartedSpace HK K] [Group K]
    [LieGroup J 1 K] (φ : K →* G) (k : K)
    (ξ : GroupLieAlgebra J K) :
    φ.groupLieAlgebraMap J I (adjointContinuousLinearMap (I := J) k ξ) =
      adjointContinuousLinearMap (I := I) (φ k) (φ.groupLieAlgebraMap J I ξ) := by
  by_cases hφ : MDifferentiableAt J I φ 1
  swap
  · simp only [MonoidHom.groupLieAlgebraMap_apply, mfderiv_zero_of_not_mdifferentiableAt hφ,
      zero_apply]
    exact (map_zero _).symm
  have hfun : (φ : K → G) ∘ conjDiffeomorph (I := J) (n := 1) k =
      conjDiffeomorph (I := I) (n := 1) (φ k) ∘ φ := by
    funext y
    simp
  have hcomp := mfderiv_comp_apply_of_eq (1 : K) hφ
    ((conjDiffeomorph (I := J) (n := 1) k).mdifferentiable one_ne_zero 1) (by simp) ξ
  have hcomp' := mfderiv_comp_apply_of_eq (1 : K)
    ((conjDiffeomorph (I := I) (n := 1) (φ k)).mdifferentiable one_ne_zero 1) hφ (map_one φ) ξ
  -- Each side is a composite of two differentials at the identity; the two composites are the
  -- differentials of `φ ∘ conj_k = conj_{φ k} ∘ φ`.
  rw [MonoidHom.groupLieAlgebraMap_apply, MonoidHom.groupLieAlgebraMap_apply,
    adjointContinuousLinearMap_apply, ← hcomp]
  -- Rewriting with `mfderiv_congr hfun` or the remaining `adjointContinuousLinearMap_apply` would
  -- change the base point of a `TangentSpace` type and give an ill-typed motive, so the last two
  -- steps are chained as terms.
  exact (DFunLike.congr_fun (mfderiv_congr (I := J) (I' := I) hfun) ξ).trans <|
    hcomp'.trans (adjointContinuousLinearMap_apply (I := I) (φ k) _).symm

/-- **The inverse of an invertible differential intertwines the adjoint actions.** If the
differential at the identity of a homomorphism `φ : K →* G` is a continuous linear equivalence `e`,
then `e⁻¹ (Ad_{φ k} η) = Ad_k (e⁻¹ η)`. -/
theorem _root_.MonoidHom.symm_adjointContinuousLinearMap_of_groupLieAlgebraMap_eq
    {F HK : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace HK]
    {J : ModelWithCorners 𝕜 F HK} {K : Type*} [TopologicalSpace K] [ChartedSpace HK K] [Group K]
    [LieGroup J 1 K] (φ : K →* G)
    {e : GroupLieAlgebra J K ≃L[𝕜] GroupLieAlgebra I G}
    (he : (e : GroupLieAlgebra J K →L[𝕜] GroupLieAlgebra I G) = φ.groupLieAlgebraMap J I) (k : K)
    (η : GroupLieAlgebra I G) :
    e.symm (adjointContinuousLinearMap (I := I) (φ k) η) =
      adjointContinuousLinearMap (I := J) k (e.symm η) := by
  have hd (ξ : GroupLieAlgebra J K) : e ξ = φ.groupLieAlgebraMap J I ξ := DFunLike.congr_fun he ξ
  -- Write `η = e ζ`; then both sides are `e⁻¹` applied to `dφ (Ad_k ζ) = Ad_{φ k} (dφ ζ)`.
  obtain ⟨ζ, rfl⟩ := e.surjective η
  apply e.injective
  rw [e.apply_symm_apply, e.symm_apply_apply, hd, hd,
    φ.groupLieAlgebraMap_adjointContinuousLinearMap]

/-- **The adjoint action is conjugation in a normed algebra.** For a homomorphism `φ : G →* R`
into a normed algebra, the differential `dφ` of `φ` at the identity carries `Ad_g X` to
`φ g * dφ X * φ g⁻¹` (both sides vanish if `φ` is not differentiable at the identity). -/
theorem _root_.MonoidHom.mvfderiv_adjointContinuousLinearMap {R : Type*} [NormedRing R]
    [NormedAlgebra 𝕜 R] (φ : G →* R) (g : G) (X : GroupLieAlgebra I G) :
    mvfderiv I φ 1 (adjointContinuousLinearMap (I := I) g X) =
      φ g * mvfderiv I φ 1 X * φ g⁻¹ := by
  by_cases hφ : MDifferentiableAt I 𝓘(𝕜, R) φ 1
  swap
  · simp only [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hφ, ContinuousLinearMap.comp_zero,
      zero_apply, mul_zero, zero_mul]
  -- `φ` intertwines conjugation by `g` with the linear map `x ↦ φ g * x * φ g⁻¹`.
  have hfun : (φ : G → R) ∘ conjDiffeomorph (I := I) (n := 1) g =
      ContinuousLinearMap.mulLeftRight 𝕜 R (φ g) (φ g⁻¹) ∘ φ := by
    funext x
    simp
  rw [adjointContinuousLinearMap_apply, ← mvfderiv_comp_apply_of_eq 1 hφ
    ((conjDiffeomorph (I := I) (n := 1) g).mdifferentiable one_ne_zero 1) (by simp), hfun,
    ContinuousLinearMap.mvfderiv_comp_apply _ hφ, ContinuousLinearMap.mulLeftRight_apply]

/-- **The kernel of a homomorphism with injective differential acts trivially on the Lie
algebra.** If the differential `dφ` at the identity of `φ : K →* G` is injective, then every
`k ∈ ker φ` has trivial adjoint action, `Ad_k = id`, since `dφ (Ad_k ξ) = Ad_1 (dφ ξ) = dφ ξ`. -/
theorem _root_.MonoidHom.adjointContinuousLinearMap_eq_id_of_mem_ker
    {F HK : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace HK]
    {J : ModelWithCorners 𝕜 F HK} {K : Type*} [TopologicalSpace K] [ChartedSpace HK K] [Group K]
    [LieGroup J 1 K] (φ : K →* G) (hφ : Function.Injective (φ.groupLieAlgebraMap J I)) {k : K}
    (hk : k ∈ φ.ker) :
    adjointContinuousLinearMap (I := J) k = ContinuousLinearMap.id 𝕜 (GroupLieAlgebra J K) := by
  refine ContinuousLinearMap.ext fun ξ ↦ hφ ?_
  rw [φ.groupLieAlgebraMap_adjointContinuousLinearMap, φ.mem_ker.1 hk,
    adjointContinuousLinearMap_one, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]

/-- **The adjoint action of a product of Lie groups** is the product of the adjoint actions of the
factors, `Ad_{(g, k)} (ξ, η) = (Ad_g ξ, Ad_k η)`. The two projections of `G × K` are homomorphisms,
and their differentials at the identity, the linear projections, intertwine the adjoint actions. -/
@[simp]
theorem adjointContinuousLinearMap_prod
    {F HK : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace HK]
    {J : ModelWithCorners 𝕜 F HK} {K : Type*} [TopologicalSpace K] [ChartedSpace HK K] [Group K]
    [LieGroup J 1 K] (g : G) (k : K) :
    adjointContinuousLinearMap (I := I.prod J) (g, k) =
      (adjointContinuousLinearMap (I := I) g).prodMap (adjointContinuousLinearMap (I := J) k) := by
  -- The Lie algebra `GroupLieAlgebra (I.prod J) (G × K)` is the product of those of the factors
  -- only by unfolding `TangentSpace`, so neither `rw` nor `simp` can rewrite the projections in `h`
  -- into the components `.1`, `.2` of the goal (the rewritten terms are not type correct at
  -- reducible transparency). After the rewrite, `h` is the goal up to unfolding `prodMap` and the
  -- linear projections, which `rwa` closes by definitional unfolding.
  refine ContinuousLinearMap.ext fun ξ ↦ Prod.ext ?_ ?_
  · have h := (MonoidHom.fst G K).groupLieAlgebraMap_adjointContinuousLinearMap (I := I)
      (J := I.prod J) (g, k) ξ
    rwa [MonoidHom.groupLieAlgebraMap_fst] at h
  · have h := (MonoidHom.snd G K).groupLieAlgebraMap_adjointContinuousLinearMap (I := J)
      (J := I.prod J) (g, k) ξ
    rwa [MonoidHom.groupLieAlgebraMap_snd] at h

@[simp]
private theorem conjDiffeomorph_inv (g : G) :
    conjDiffeomorph (I := I) (n := 1) g⁻¹ =
      (conjDiffeomorph (I := I) (n := 1) g).symm := by
  have h := map_inv (conj (I := I) (n := 1)) g
  simpa only [conj_apply, Diffeomorph.inv_def] using h

/-- The inverse of the derivative of conjugation by `g` is the derivative of conjugation by
`g⁻¹` at the conjugated point. -/
theorem inverse_mfderiv_conjugation (g x : G) :
    (mfderiv I I (conjDiffeomorph (I := I) (n := 1) g) x).inverse =
      mfderiv I I (conjDiffeomorph (I := I) (n := 1) g⁻¹)
        (conjDiffeomorph (I := I) (n := 1) g x) := by
  rw [conjDiffeomorph_inv]
  let Φ := conjDiffeomorph (I := I) (n := 1) g
  let hΦ := Φ.isLocalDiffeomorph x
  -- Unfold the local names so Mathlib's differential-equivalence API sees the same diffeomorphism.
  change (mfderiv I I Φ x).inverse = mfderiv I I Φ.symm (Φ x)
  rw [← hΦ.mfderivToContinuousLinearEquiv_coe (by simp)]
  rw [ContinuousLinearMap.inverse_equiv]
  have heq : hΦ.localInverse =ᶠ[nhds (Φ x)] ⇑Φ.symm := by
    filter_upwards [hΦ.localInverse_eventuallyEq_right] with y hy
    apply Φ.injective
    simpa using hy
  -- The inverse field of Mathlib's packaged differential equivalence is the chosen local inverse.
  change mfderiv I I hΦ.localInverse (Φ x) = mfderiv I I Φ.symm (Φ x)
  exact Filter.EventuallyEq.mfderiv_eq (I := I) (I' := I) heq

/-- The derivative of conjugation by `g` transports a left-invariant vector field to the field
whose value at the identity is the adjoint image. -/
theorem mfderiv_conjugation_mulInvariantVectorField (g x : G)
    (X : GroupLieAlgebra I G) :
    mfderiv I I (conjDiffeomorph (I := I) (n := 1) g) x
        (mulInvariantVectorField X x) =
      mulInvariantVectorField (adjointContinuousLinearMap (I := I) g X)
        (conjDiffeomorph (I := I) (n := 1) g x) := by
  simp only [mulInvariantVectorField]
  have hreg : (1 : ℕ∞ω) ≠ 0 := by simp
  have hfun :
      (conjDiffeomorph (I := I) (n := 1) g) ∘ (fun y : G ↦ x * y) =
        (fun y : G ↦ conjDiffeomorph (I := I) (n := 1) g x * y) ∘
          (conjDiffeomorph (I := I) (n := 1) g) := by
    funext y
    simp [Function.comp_apply, mul_assoc]
  have h := congrArg (fun f : G → G ↦ mfderiv I I f 1 X) hfun
  rw [mfderiv_comp_apply (I := I) (I' := I) (I'' := I),
    mfderiv_comp_apply (I := I) (I' := I) (I'' := I)] at h
  · rw [mfderiv_congr_point (I := I) (I' := I) (f := conjDiffeomorph (I := I) (n := 1) g)
      (x := x * 1) (x' := x) (by simp)] at h
    rw [mfderiv_congr_point (I := I) (I' := I)
      (f := fun y : G ↦ conjDiffeomorph (I := I) (n := 1) g x * y)
      (x := conjDiffeomorph (I := I) (n := 1) g 1) (x' := 1)
      (by simp)] at h
    -- For this model-with-corners presentation, each tangent fiber is implemented by `E`.
    change @Eq E _ _
    rw [adjointContinuousLinearMap_apply]
    exact h
  · exact contMDiffAt_mul_left.mdifferentiableAt hreg
  · exact ((conjDiffeomorph (I := I) (n := 1) g).mdifferentiable (by simp)) _
  · exact ((conjDiffeomorph (I := I) (n := 1) g).mdifferentiable (by simp)) _
  · exact contMDiffAt_mul_left.mdifferentiableAt hreg

/-- The derivative of right translation by `g` transports the left-invariant vector field
generated by `X` to the one generated by its adjoint image `Ad_{g⁻¹} X`. -/
theorem mfderiv_mul_right_mulInvariantVectorField (g x : G) (X : GroupLieAlgebra I G) :
    mfderiv I I (· * g) x (mulInvariantVectorField X x) =
      mulInvariantVectorField (adjointContinuousLinearMap (I := I) g⁻¹ X) (x * g) := by
  have hreg : (1 : ℕ∞ω) ≠ 0 := by simp
  let C := conjDiffeomorph (I := I) (n := 1) g⁻¹
  -- Right translation by `g` is left translation by `g` after conjugation by `g⁻¹`.
  have hfun : (fun y : G ↦ g * y) ∘ C = (· * g) := by
    funext y
    simp [C, mul_assoc]
  have hpt : g * C x = x * g := by
    simp [C, mul_assoc]
  have hD : HasMFDerivAt I I (· * g) x
      ((mfderiv I I (g * ·) (C x)).comp (mfderiv I I C x)) := by
    rw [← hfun]
    exact (contMDiffAt_mul_left.mdifferentiableAt hreg).hasMFDerivAt.comp x
      ((C.mdifferentiable (by simp)) x).hasMFDerivAt
  rw [hD.mfderiv]
  -- Evaluate the composite derivative one factor at a time. The composite has codomain
  -- `TangentSpace I (g * C x)` while the goal expects `TangentSpace I (x * g)`; these agree only
  -- definitionally (both are `E`), so rewriting with `ContinuousLinearMap.comp_apply` fails its
  -- type-correctness check and `change` is needed.
  change mfderiv I I (g * ·) (C x) (mfderiv I I C x (mulInvariantVectorField X x)) = _
  rw [mfderiv_conjugation_mulInvariantVectorField, mfderiv_mul_left_mulInvariantVectorField, hpt]

/-- **Left-invariant fields through the adjoint action**: the left-invariant vector field of `X`
at `g` is the right-invariant vector field of `Ad_g X` at `g`, `X^L(g) = (Ad_g X)^R(g)`, since
`(g x g⁻¹) g = g x`. -/
theorem mulInvariantVectorField_eq_mulRightInvariantVectorField_adjoint
    (X : GroupLieAlgebra I G) (g : G) :
    mulInvariantVectorField X g =
      mulRightInvariantVectorField (adjointContinuousLinearMap (I := I) g X) g := by
  have hreg : (1 : ℕ∞ω) ≠ 0 := by simp
  have hfun : (fun x : G ↦ x * g) ∘ (conjDiffeomorph (I := I) (n := 1) g) = (g * ·) := by
    funext x
    simp [mul_assoc]
  have h := congrArg (fun f : G → G ↦ mfderiv I I f 1 X) hfun
  rw [mfderiv_comp_apply (I := I) (I' := I) (I'' := I)] at h
  · rw [mfderiv_congr_point (I := I) (I' := I) (f := fun x : G ↦ x * g)
      (x := conjDiffeomorph (I := I) (n := 1) g 1) (x' := 1) (by simp)] at h
    rw [GroupLieAlgebra.mulInvariantVectorField_apply, mulRightInvariantVectorField_apply,
      adjointContinuousLinearMap_apply]
    exact h.symm
  · exact (contMDiff_mul_right (I := I) (n := 1) (a := g)).contMDiffAt.mdifferentiableAt hreg
  · exact ((conjDiffeomorph (I := I) (n := 1) g).mdifferentiable hreg) _

/-- Pullback through inverse conjugation is the derivative of forward conjugation. -/
theorem mpullback_conjugation (g x : G) (V : ∀ y : G, TangentSpace I y) :
    VectorField.mpullback I I (conjDiffeomorph (I := I) (n := 1) g⁻¹) V x =
      mfderiv I I (conjDiffeomorph (I := I) (n := 1) g)
        (conjDiffeomorph (I := I) (n := 1) g⁻¹ x)
        (V (conjDiffeomorph (I := I) (n := 1) g⁻¹ x)) := by
  simp only [VectorField.mpullback]
  rw [inverse_mfderiv_conjugation]
  rw [mfderiv_congr (I := I) (I' := I)
    (f := conjDiffeomorph (I := I) (n := 1) g⁻¹⁻¹)
    (f' := conjDiffeomorph (I := I) (n := 1) g) (by simp)]
  rfl

/-- Pullback by conjugation by `g⁻¹` sends the left-invariant field of `X` to the
left-invariant field of the adjoint image of `X`. -/
theorem mpullback_conjugation_mulInvariantVectorField (g : G)
    (X : GroupLieAlgebra I G) :
    VectorField.mpullback I I (conjDiffeomorph (I := I) (n := 1) g⁻¹)
        (mulInvariantVectorField X) =
      mulInvariantVectorField (adjointContinuousLinearMap (I := I) g X) := by
  funext x
  rw [mpullback_conjugation]
  have hpush := mfderiv_conjugation_mulInvariantVectorField (I := I) g
    (conjDiffeomorph (I := I) (n := 1) g⁻¹ x) X
  have hpoint : conjDiffeomorph (I := I) (n := 1) g
      (conjDiffeomorph (I := I) (n := 1) g⁻¹ x) = x := by
    rw [conjDiffeomorph_inv]
    exact (conjDiffeomorph (I := I) (n := 1) g).apply_symm_apply x
  rw [hpoint] at hpush
  exact hpush

/-- At the identity, pullback by conjugation by `g⁻¹` is the adjoint differential of `g`. -/
theorem mpullback_conjugation_one (g : G) (V : ∀ x : G, TangentSpace I x) :
    VectorField.mpullback I I (conjDiffeomorph (I := I) (n := 1) g⁻¹) V 1 =
      adjointContinuousLinearMap (I := I) g (V 1) := by
  rw [mpullback_conjugation]
  rw [mfderiv_congr_point (I := I) (I' := I)
    (f := conjDiffeomorph (I := I) (n := 1) g)
    (x := conjDiffeomorph (I := I) (n := 1) g⁻¹ 1) (x' := 1)
    (by simp)]
  rw [adjointContinuousLinearMap_apply]
  have hpoint : conjDiffeomorph (I := I) (n := 1) g⁻¹ 1 = 1 := by
    simp only [conjDiffeomorph_apply, mul_one, inv_inv, inv_mul_cancel]
  exact congrArg (fun y : G ↦ mfderiv I I
    (conjDiffeomorph (I := I) (n := 1) g) 1 (V y)) hpoint

/-- **The derivative of inversion through the adjoint action.** Translated back to the identity,
the derivative of inversion at `g` is minus `Ad_g` of the translate: `θ_{g⁻¹}(d(inv)_g v) =
-Ad_g (θ_g v)`, where `θ_x = d(L_{x⁻¹})_x` is the left Maurer–Cartan form, so that
`θ_{g⁻¹} = d(L_g)_{g⁻¹}`. -/
theorem mfderiv_mul_left_mfderiv_inv (g : G) (v : TangentSpace I g) :
    mfderiv I I (g * ·) g⁻¹ (mfderiv I I (fun h : G ↦ h⁻¹) g v) =
      -adjointContinuousLinearMap (I := I) g (mfderiv I I (g⁻¹ * ·) g v) := by
  obtain ⟨ξ, rfl⟩ := exists_mulInvariantVectorField_eq (I := I) (G := G) (g := g) v
  have h := mulInvariantVectorField_eq_mulRightInvariantVectorField_adjoint
    (adjointContinuousLinearMap (I := I) g ξ) g⁻¹
  rw [adjointContinuousLinearMap_inv_adjointContinuousLinearMap] at h
  -- Computed with the left translation `(g⁻¹)⁻¹ * ·` back from `g⁻¹`, then `(g⁻¹)⁻¹ = g`.
  have key : mfderiv I I (g⁻¹⁻¹ * ·) g⁻¹ (mfderiv I I (fun h : G ↦ h⁻¹) g
      (mulInvariantVectorField ξ g)) =
        -adjointContinuousLinearMap (I := I) g
          (mfderiv I I (g⁻¹ * ·) g (mulInvariantVectorField ξ g)) := by
    rw [GroupLieAlgebra.mfderiv_inv_mulInvariantVectorField, ← h, map_neg,
      mfderiv_inv_mul_mulInvariantVectorField, mfderiv_inv_mul_mulInvariantVectorField]
    -- The two negations live in the tangent space at `g⁻¹⁻¹ * g⁻¹` and in the Lie algebra, both
    -- the model space `E` with its negation.
    rfl
  rwa [inv_inv] at key

end Differential

section Bracket

variable [LieGroup I (minSmoothness 𝕜 3) G]

local instance lieGroupOne : LieGroup I 1 G :=
  LieGroup.of_le (I := I) (G := G) (m := 1) (n := minSmoothness 𝕜 3)
    ((by norm_num : (1 : ℕ∞ω) ≤ 3).trans le_minSmoothness)

/-- The differential of conjugation preserves the manifold Lie bracket. -/
theorem adjointContinuousLinearMap_lie [CompleteSpace E] (g : G)
    (X Y : GroupLieAlgebra I G) :
    adjointContinuousLinearMap (I := I) g ⁅X, Y⁆ =
      ⁅adjointContinuousLinearMap (I := I) g X,
        adjointContinuousLinearMap (I := I) g Y⁆ := by
  have h := VectorField.mpullback_mlieBracket
    (I := I) (I' := I) (n := minSmoothness 𝕜 3)
    (f := conjDiffeomorph (I := I) (n := minSmoothness 𝕜 3) g⁻¹)
    (V := mulInvariantVectorField X) (W := mulInvariantVectorField Y) (x₀ := (1 : G))
    (mdifferentiableAt_mulInvariantVectorField X)
    (mdifferentiableAt_mulInvariantVectorField Y)
    (conjDiffeomorph (I := I) (n := minSmoothness 𝕜 3) g⁻¹).contMDiffAt
      (minSmoothness_monotone (by norm_num))
  have hconj :
      (conjDiffeomorph (I := I) (n := minSmoothness 𝕜 3) g⁻¹ : G → G) =
        (conjDiffeomorph (I := I) (n := 1) g⁻¹ : G → G) := by
    funext x
    simp only [conjDiffeomorph_apply]
  rw [hconj] at h
  rw [mpullback_conjugation_mulInvariantVectorField,
    mpullback_conjugation_mulInvariantVectorField] at h
  rw [mpullback_conjugation_one] at h
  exact h

/-- The group adjoint automorphism: the differential at the identity of conjugation by `g`. -/
def tangentAd [CompleteSpace E] (g : G) :
    GroupLieAlgebra I G ≃ₗ⁅𝕜⁆ GroupLieAlgebra I G where
  toFun := (adjointContinuousLinearEquiv (I := I) g).toLinearEquiv
  invFun := (adjointContinuousLinearEquiv (I := I) g).toLinearEquiv.symm
  left_inv := (adjointContinuousLinearEquiv (I := I) g).toLinearEquiv.left_inv
  right_inv := (adjointContinuousLinearEquiv (I := I) g).toLinearEquiv.right_inv
  map_add' := (adjointContinuousLinearEquiv (I := I) g).toLinearEquiv.map_add
  map_smul' := (adjointContinuousLinearEquiv (I := I) g).toLinearEquiv.map_smul
  map_lie' := by
    intro X Y
    exact adjointContinuousLinearMap_lie (I := I) g X Y

@[simp]
theorem tangentAd_apply [CompleteSpace E] (g : G) (X : GroupLieAlgebra I G) :
    tangentAd (I := I) g X = adjointContinuousLinearMap (I := I) g X :=
  (rfl)

/-- The tangent adjoint automorphism at the identity is the identity Lie equivalence. -/
@[simp]
theorem tangentAd_one [CompleteSpace E] :
    tangentAd (I := I) (1 : G) = LieEquiv.refl := by
  ext X
  simp [tangentAd_apply]

/-- The tangent adjoint action sends a product to the composite of the two adjoint maps. -/
@[simp]
theorem tangentAd_mul [CompleteSpace E] (g h : G) :
    tangentAd (I := I) (g * h) =
      (tangentAd (I := I) h).trans (tangentAd (I := I) g) := by
  ext X
  rw [tangentAd_apply, LieEquiv.trans_apply, tangentAd_apply, tangentAd_apply]
  exact congrArg
    (fun f : GroupLieAlgebra I G →L[𝕜] GroupLieAlgebra I G ↦ f X)
    (adjointContinuousLinearMap_mul (I := I) g h)

/-- The tangent adjoint automorphism of `g⁻¹` is the inverse of that of `g`. -/
@[simp]
theorem tangentAd_inv [CompleteSpace E] (g : G) :
    tangentAd (I := I) g⁻¹ = (tangentAd (I := I) g).symm := by
  ext X
  apply (tangentAd (I := I) g).injective
  -- Expose the coercions and symmetry of `LieEquiv` so injectivity can use the product law.
  change tangentAd (I := I) g (tangentAd (I := I) g⁻¹ X) =
    tangentAd (I := I) g ((tangentAd (I := I) g).symm X)
  rw [LieEquiv.apply_symm_apply]
  have h := congrArg
    (fun e : GroupLieAlgebra I G ≃ₗ⁅𝕜⁆ GroupLieAlgebra I G ↦ e X)
    (tangentAd_mul (I := I) g g⁻¹)
  simpa using h.symm

end Bracket

end TauCeti.Lie
