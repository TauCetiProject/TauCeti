/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Geometry.Manifold.GroupLieAlgebra
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Algebra.Lie.Hom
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

* `TauCeti.Lie.tangentAd`: the resulting tangent adjoint action, as a monoid homomorphism into
  the Lie automorphisms.

## Main results

* `TauCeti.Lie.mfderiv_mul_right_mulInvariantVectorField`: right translation by `g` carries the
  left-invariant vector field of `X` to that of `Ad_{g⁻¹} X`.
* `TauCeti.Lie.mulInvariantVectorField_eq_mulRightInvariantVectorField_adjoint`: the
  left-invariant vector field of `X` at `g` is the right-invariant vector field of `Ad_g X` at `g`;
  `GroupLieAlgebra.mulRightInvariantVectorFieldEquiv_symm_mulInvariantVectorField` states this after
  translation back to the identity.
* `TauCeti.Lie.continuous_uncurry_adjointContinuousLinearMap`: the tangent adjoint action is
  jointly continuous for a `C¹` Lie group.
* `GroupLieAlgebra.continuous_adjointContinuousLinearMap_apply`: the adjoint action on a fixed Lie
  algebra element is continuous in the group element.
* `Module.Basis.continuous_repr_adjoint`: for a finite-dimensional Lie algebra over a complete
  field, the coordinates of `Ad_g X` in a basis are continuous in `g`.
* `TauCeti.Lie.mfderiv_mul_left_mulRightInvariantVectorField`: left translation by `g` carries the
  right-invariant vector field of `X` to that of `Ad_g X`.
* `TauCeti.Lie.mfderiv_mul_left_mfderiv_inv`: translated back to the identity, the derivative of
  inversion at `g` is `-Ad_g`.
* `TauCeti.Lie.mulRightInvariantVectorFieldEquiv_symm_mfderiv_mul`: the product rule for
  right-translated derivatives.
* `TauCeti.Lie.mulRightInvariantVectorFieldEquiv_symm_mfderiv_inv`: the right-translated derivative
  of an inverse.
* `TauCeti.Lie.mfderiv_mul_mul_inv`: the derivative of `(g, t) ↦ g t g⁻¹` on `G × G`.
* `HasMFDerivAt.inv_mul_of_hasMFDerivAt_mulRightInvariantVectorField`: the quotient of
  two solutions of right-invariant group equations has right-translated velocity
  `Ad_(γ₁ t)⁻¹ (a₂ - a₁)`, where `a₁` and `a₂` are their right-translated velocities at `t`.
* `TauCeti.Lie.adjointContinuousLinearMap_lie`: the differential preserves the Lie bracket.
* `TauCeti.Lie.skew_of_eq_lie`, `TauCeti.Lie.leibniz_of_eq_lie`,
  `TauCeti.Lie.adjointContinuousLinearMap_apply_of_eq_lie`: the bracket, read as a continuous
  bilinear map `β`, is skew-symmetric, satisfies the Jacobi identity and is preserved by `Ad(g)`.
* `TauCeti.Lie.mem_center_iff_of_eq_lie`: the centre of the Lie algebra in terms of `β`.
* `TauCeti.Lie.adjointContinuousLinearMap_eq_id_of_mem_center`: the adjoint action of a central
  element is trivial; `TauCeti.Lie.adjointContinuousLinearMap_eq_id` is the case of a commutative
  Lie group, and `TauCeti.Lie.adjointContinuousLinearMap_apply_of_isMulCommutative` its pointwise
  form.
* `MonoidHom.groupLieAlgebraMap_adjointContinuousLinearMap`: a homomorphism intertwines the
  adjoint actions of its differential at the identity, `dφ (Ad_k ξ) = Ad_{φ k} (dφ ξ)`.
* `MonoidHom.adjointContinuousLinearMap_groupLieAlgebraMap_of_commute`: `Ad_g` fixes the image of
  that differential when `g` commutes with the values of the homomorphism.
* `MonoidHom.symm_adjointContinuousLinearMap_of_groupLieAlgebraMap_eq`: when that differential is
  a linear equivalence `e`, its inverse intertwines the adjoint actions the other way.
* `MonoidHom.mvfderiv_adjointContinuousLinearMap`: for a homomorphism `φ` into a normed algebra,
  the differential of `φ` at the identity carries `Ad_g X` to `φ g * dφ X * φ g⁻¹`.
* `MonoidHom.adjointContinuousLinearMap_eq_id_of_mem_ker`: when that differential is injective,
  the kernel of the homomorphism acts trivially on the Lie algebra.
* `MonoidHom.adjointContinuousLinearMap_apply_eq_self_of_groupLieAlgebraMap`: when that
  differential is injective, `Ad_k` fixes `ξ` as soon as `Ad_{φ k}` fixes `dφ ξ`.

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

/-- `adjointContinuousLinearMap g` is the coercion of `adjointContinuousLinearEquiv g`. -/
theorem adjointContinuousLinearMap_eq_coe (g : G) :
    adjointContinuousLinearMap (I := I) g =
      (adjointContinuousLinearEquiv (I := I) g :
        GroupLieAlgebra I G →L[𝕜] GroupLieAlgebra I G) :=
  (rfl)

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

/-- **The adjoint action of a central element is trivial.** Conjugation by an element `g` of the
centre is the identity map, so its differential `Ad_g` at the identity is the identity. -/
theorem adjointContinuousLinearMap_eq_id_of_mem_center {g : G} (hg : g ∈ Subgroup.center G) :
    adjointContinuousLinearMap (I := I) g = ContinuousLinearMap.id 𝕜 (GroupLieAlgebra I G) := by
  rw [← adjointContinuousLinearMap_one (I := I) (G := G), adjointContinuousLinearMap,
    adjointContinuousLinearMap, adjointContinuousLinearEquiv_coe,
    adjointContinuousLinearEquiv_coe]
  -- Both sides are differentials at `1` of conjugations, and conjugation by a central `g` is
  -- conjugation by `1`.
  congr 2
  ext x
  simp [(Subgroup.mem_center_iff.mp hg x).symm]

/-- **The adjoint action of a commutative Lie group is trivial.** Conjugation by `g` is the
identity map of a commutative group, so its differential `Ad_g` at the identity is the identity. -/
@[simp]
theorem adjointContinuousLinearMap_eq_id [IsMulCommutative G] (g : G) :
    adjointContinuousLinearMap (I := I) g = ContinuousLinearMap.id 𝕜 (GroupLieAlgebra I G) :=
  adjointContinuousLinearMap_eq_id_of_mem_center
    (Subgroup.mem_center_iff.mpr fun x ↦ mul_comm' x g)

/-- The adjoint action of a commutative Lie group fixes every vector of its Lie algebra. -/
theorem adjointContinuousLinearMap_apply_of_isMulCommutative [IsMulCommutative G] (g : G)
    (X : GroupLieAlgebra I G) : adjointContinuousLinearMap (I := I) g X = X := by
  simp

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

/-- **The adjoint action of an element commuting with a homomorphism.** If `g` commutes with every
value of a homomorphism `φ : K →* G`, then `Ad_g (dφ ξ) = dφ ξ`, where `dφ` is the differential of
`φ` at the identity (zero if `φ` is not differentiable there). -/
theorem _root_.MonoidHom.adjointContinuousLinearMap_groupLieAlgebraMap_of_commute
    {F HK : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace HK]
    {J : ModelWithCorners 𝕜 F HK} {K : Type*} [TopologicalSpace K] [ChartedSpace HK K] [Group K]
    (φ : K →* G) {g : G} (hg : ∀ k, Commute g (φ k)) (ξ : GroupLieAlgebra J K) :
    adjointContinuousLinearMap (I := I) g (φ.groupLieAlgebraMap J I ξ) =
      φ.groupLieAlgebraMap J I ξ := by
  by_cases hφ : MDifferentiableAt J I φ 1
  swap
  · simp only [MonoidHom.groupLieAlgebraMap_apply, mfderiv_zero_of_not_mdifferentiableAt hφ,
      zero_apply]
    exact map_zero _
  -- Differentiate `conj_g ∘ φ = φ` at the identity.
  have hfun : conjDiffeomorph (I := I) (n := 1) g ∘ φ = φ := by
    funext k
    simp [(hg k).eq]
  have hcomp := mfderiv_comp_apply_of_eq (1 : K)
    ((conjDiffeomorph (I := I) (n := 1) g).mdifferentiable one_ne_zero 1) hφ (map_one φ) ξ
  rw [MonoidHom.groupLieAlgebraMap_apply]
  -- As above, a rewrite would change the base point of a `TangentSpace` type.
  exact (adjointContinuousLinearMap_apply (I := I) g _).trans <|
    hcomp.symm.trans (DFunLike.congr_fun (mfderiv_congr (I := J) (I' := I) hfun) ξ)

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

/-- **Fixed vectors of the adjoint action, through an injective differential.** Let `φ : K →* G`
have injective differential `dφ` at the identity. If `Ad_{φ k}` fixes `p = dφ ξ`, then `Ad_k` fixes
`ξ`. -/
theorem _root_.MonoidHom.adjointContinuousLinearMap_apply_eq_self_of_groupLieAlgebraMap
    {F HK : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace HK]
    {J : ModelWithCorners 𝕜 F HK} {K : Type*} [TopologicalSpace K] [ChartedSpace HK K] [Group K]
    [LieGroup J 1 K] (φ : K →* G) (hφ : Function.Injective (φ.groupLieAlgebraMap J I)) {k : K}
    {ξ : GroupLieAlgebra J K} {p : GroupLieAlgebra I G} (hξ : φ.groupLieAlgebraMap J I ξ = p)
    (hp : adjointContinuousLinearMap (I := I) (φ k) p = p) :
    adjointContinuousLinearMap (I := J) k ξ = ξ :=
  hφ (by rw [φ.groupLieAlgebraMap_adjointContinuousLinearMap, hξ, hp])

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

/-- The derivative of left translation by `g` transports the right-invariant vector field
generated by `X` to the one generated by its adjoint image `Ad_g X`. -/
theorem mfderiv_mul_left_mulRightInvariantVectorField (g x : G) (X : GroupLieAlgebra I G) :
    mfderiv I I (g * ·) x (mulRightInvariantVectorField X x) =
      mulRightInvariantVectorField (adjointContinuousLinearMap (I := I) g X) (g * x) := by
  -- At `x` the right-invariant field of `X` is the left-invariant field of `Y = Ad_{x⁻¹} X`, which
  -- left translation preserves.
  obtain ⟨Y, rfl⟩ : ∃ Y, adjointContinuousLinearMap (I := I) x Y = X :=
    ⟨_, adjointContinuousLinearMap_adjointContinuousLinearMap_inv x X⟩
  rw [← mulInvariantVectorField_eq_mulRightInvariantVectorField_adjoint,
    mfderiv_mul_left_mulInvariantVectorField,
    mulInvariantVectorField_eq_mulRightInvariantVectorField_adjoint,
    adjointContinuousLinearMap_mul, ContinuousLinearMap.comp_apply]

/-- Translated back to the identity from the right, the left-invariant vector field of `X` takes
the value `Ad_g X` at `g`. -/
theorem _root_.GroupLieAlgebra.mulRightInvariantVectorFieldEquiv_symm_mulInvariantVectorField
    (X : GroupLieAlgebra I G) (g : G) :
    (mulRightInvariantVectorFieldEquiv I g).symm (mulInvariantVectorField X g) =
      adjointContinuousLinearMap (I := I) g X := by
  rw [ContinuousLinearEquiv.symm_apply_eq, mulRightInvariantVectorFieldEquiv_apply,
    mulInvariantVectorField_eq_mulRightInvariantVectorField_adjoint]

/-- The adjoint action `(g, X) ↦ Ad_g X` of a `C¹` Lie group is jointly continuous. -/
theorem continuous_uncurry_adjointContinuousLinearMap :
    Continuous fun p : G × GroupLieAlgebra I G ↦ adjointContinuousLinearMap (I := I) p.1 p.2 := by
  -- Translate the left-invariant field of `X` at `g` back to the identity on the right.
  -- Both field maps use `E` for the Lie algebra, which is definitionally the same space.
  have h := (TauCeti.contMDiff_mulRightInvariantVectorFieldEquiv_symm (I := I) (G := G)
    (m := 0) (n := 1) (by simp)).continuous.comp
      (contMDiff_mulInvariantVectorField_modelSpace (m := 0) (n := 1) (by simp)).continuous
  exact (h.comp continuous_swap).congr fun p ↦
    GroupLieAlgebra.mulRightInvariantVectorFieldEquiv_symm_mulInvariantVectorField p.2 p.1

/-- The adjoint action on a fixed Lie algebra element is continuous in the group element. -/
theorem _root_.GroupLieAlgebra.continuous_adjointContinuousLinearMap_apply
    (X : GroupLieAlgebra I G) :
    Continuous fun g : G ↦ adjointContinuousLinearMap (I := I) g X :=
  (continuous_uncurry_adjointContinuousLinearMap (I := I) (G := G)).comp
    (continuous_id.prodMk continuous_const)

/-- For a finite-dimensional Lie algebra over a complete field, the coordinates of `Ad_g X` in
a basis are continuous in `g`. -/
theorem _root_.Module.Basis.continuous_repr_adjoint [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E]
    {ι : Type*}
    (b : Module.Basis ι 𝕜 (GroupLieAlgebra I G)) (X : GroupLieAlgebra I G) (i : ι) :
    Continuous fun g : G ↦ b.repr (adjointContinuousLinearMap (I := I) g X) i :=
  (LinearMap.continuous_of_finiteDimensional (b.coord i)).comp
    X.continuous_adjointContinuousLinearMap_apply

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

section RightTranslated

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners 𝕜 F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] {f h : M → G} {x : M}

/-- **The product rule for right-translated derivatives.** Write `δf = df · f⁻¹` for the derivative
of a map `f : M → G` translated back to the Lie algebra from the right. Then
`δ(f h) = δf + Ad(f) δh`. -/
theorem mulRightInvariantVectorFieldEquiv_symm_mfderiv_mul (hf : MDifferentiableAt J I f x)
    (hh : MDifferentiableAt J I h x) (v : TangentSpace J x) :
    (mulRightInvariantVectorFieldEquiv I (f x * h x)).symm
        (mfderiv J I (fun y ↦ f y * h y) x v) =
      (mulRightInvariantVectorFieldEquiv I (f x)).symm (mfderiv J I f x v) +
        adjointContinuousLinearMap (I := I) (f x)
          ((mulRightInvariantVectorFieldEquiv I (h x)).symm (mfderiv J I h x v)) := by
  obtain ⟨X, hX⟩ := (mulRightInvariantVectorFieldEquiv I (f x)).surjective (mfderiv J I f x v)
  obtain ⟨Y, hY⟩ := (mulRightInvariantVectorFieldEquiv I (h x)).surjective (mfderiv J I h x v)
  have hmul : MDifferentiableAt (I.prod I) I (fun q : G × G ↦ q.1 * q.2) (f x, h x) :=
    (contMDiff_mul I 1).mdifferentiableAt one_ne_zero
  have key : mfderiv J I (fun y ↦ f y * h y) x v =
      mulRightInvariantVectorFieldEquiv I (f x * h x)
        (X + adjointContinuousLinearMap (I := I) (f x) Y) := by
    have hcomp := mfderiv_comp_apply x (g := fun q : G × G ↦ q.1 * q.2)
      (f := fun y ↦ (f y, h y)) hmul (hf.prodMk hh) v
    refine hcomp.trans ?_
    rw [mfderiv_prodMk hf hh, mfderiv_prod_eq_add_apply hmul, map_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine (congrArg (mfderiv I I (· * h x) (f x)) hX.symm).trans ?_
      rw [mulRightInvariantVectorFieldEquiv_apply, mulRightInvariantVectorFieldEquiv_apply,
        mfderiv_mul_right_mulRightInvariantVectorField]
    · refine (congrArg (mfderiv I I (f x * ·) (h x)) hY.symm).trans ?_
      rw [mulRightInvariantVectorFieldEquiv_apply, mulRightInvariantVectorFieldEquiv_apply,
        mfderiv_mul_left_mulRightInvariantVectorField]
  rw [key, ← hX, ← hY]
  simp only [ContinuousLinearEquiv.symm_apply_apply]

/-- **The right-translated derivative of an inverse**: with `δf = df · f⁻¹`,
`δ(f⁻¹) = -Ad(f⁻¹) δf`. -/
theorem mulRightInvariantVectorFieldEquiv_symm_mfderiv_inv (hf : MDifferentiableAt J I f x)
    (v : TangentSpace J x) :
    (mulRightInvariantVectorFieldEquiv I (f x)⁻¹).symm (mfderiv J I (fun y ↦ (f y)⁻¹) x v) =
      -adjointContinuousLinearMap (I := I) (f x)⁻¹
        ((mulRightInvariantVectorFieldEquiv I (f x)).symm (mfderiv J I f x v)) := by
  have hinv : MDifferentiableAt J I (fun y ↦ (f y)⁻¹) x :=
    ((contMDiff_inv I 1).mdifferentiableAt one_ne_zero).comp x hf
  -- Differentiate `f⁻¹ f = 1` with the product rule.
  have h := mulRightInvariantVectorFieldEquiv_symm_mfderiv_mul hinv hf v
  have hconst : (fun y ↦ (f y)⁻¹ * f y) = fun _ ↦ (1 : G) := funext fun y ↦ inv_mul_cancel _
  rw [hconst, mfderiv_const] at h
  -- The left-hand side of `h` is a linear map at the value of a zero derivative. That derivative
  -- has values in the tangent space at `1`, not at `(f x)⁻¹ * f x`; both are by definition the
  -- model space `E`, but `zero_apply` does not rewrite across the change of base point.
  exact eq_neg_of_add_eq_zero_left (h.symm.trans (map_zero _))

/-- **The derivative of conjugation in both variables.** At `(g, t)`, the map `(g, t) ↦ g t g⁻¹`
carries the pair of the left-invariant vectors of `X` and `Y` to the left-invariant vector of
`Ad g (Ad t⁻¹ X - X + Y)`. -/
theorem mfderiv_mul_mul_inv (g t : G) (X Y : GroupLieAlgebra I G) :
    mfderiv (I.prod I) I (fun p : G × G ↦ p.1 * p.2 * p.1⁻¹) (g, t)
        (mulInvariantVectorField X g, mulInvariantVectorField Y t) =
      mulInvariantVectorField (adjointContinuousLinearMap (I := I) g
        (adjointContinuousLinearMap (I := I) t⁻¹ X - X + Y)) (g * t * g⁻¹) := by
  have hfst : MDifferentiableAt (I.prod I) I (Prod.fst : G × G → G) (g, t) := mdifferentiableAt_fst
  have hsnd : MDifferentiableAt (I.prod I) I (Prod.snd : G × G → G) (g, t) := mdifferentiableAt_snd
  have hmul : MDifferentiableAt (I.prod I) I (fun p : G × G ↦ p.1 * p.2) (g, t) :=
    (contMDiff_mul I 1).mdifferentiableAt one_ne_zero
  have hinv : MDifferentiableAt (I.prod I) I (fun p : G × G ↦ p.1⁻¹) (g, t) :=
    ((contMDiff_inv I 1).mdifferentiableAt one_ne_zero).comp (g, t) hfst
  apply (mulRightInvariantVectorFieldEquiv I (g * t * g⁻¹)).symm.injective
  rw [GroupLieAlgebra.mulRightInvariantVectorFieldEquiv_symm_mulInvariantVectorField]
  -- The right-translated derivatives of the two coordinates.
  have hg : (mulRightInvariantVectorFieldEquiv I g).symm (mfderiv (I.prod I) I Prod.fst (g, t)
      (mulInvariantVectorField X g, mulInvariantVectorField Y t)) =
        adjointContinuousLinearMap (I := I) g X := by
    rw [mfderiv_fst]
    exact GroupLieAlgebra.mulRightInvariantVectorFieldEquiv_symm_mulInvariantVectorField X g
  have ht : (mulRightInvariantVectorFieldEquiv I t).symm (mfderiv (I.prod I) I Prod.snd (g, t)
      (mulInvariantVectorField X g, mulInvariantVectorField Y t)) =
        adjointContinuousLinearMap (I := I) t Y := by
    rw [mfderiv_snd]
    exact GroupLieAlgebra.mulRightInvariantVectorFieldEquiv_symm_mulInvariantVectorField Y t
  -- The product rule for the right-translated derivatives of the three factors.
  refine (mulRightInvariantVectorFieldEquiv_symm_mfderiv_mul hmul hinv _).trans ?_
  refine (congrArg₂ (· + ·)
    ((mulRightInvariantVectorFieldEquiv_symm_mfderiv_mul hfst hsnd _).trans
      (congrArg₂ (· + ·) hg (congrArg _ ht)))
    (congrArg _ ((mulRightInvariantVectorFieldEquiv_symm_mfderiv_inv hfst _).trans
      (congrArg (fun Z ↦ -adjointContinuousLinearMap (I := I) g⁻¹ Z) hg)))).trans ?_
  simp only [adjointContinuousLinearMap_mul, ContinuousLinearMap.comp_apply, map_add, map_sub,
    map_neg, adjointContinuousLinearMap_inv_adjointContinuousLinearMap,
    adjointContinuousLinearMap_adjointContinuousLinearMap_inv]
  abel

/-- **The velocity of a quotient of two solutions.** If at time `t` the curves `γ₁` and `γ₂` have
velocities `dR_(γ₁ t) a₁` and `dR_(γ₂ t) a₂`, then `γ₁⁻¹ γ₂` has velocity `dR_g b` at its value `g`,
with `b = Ad_(γ₁ t)⁻¹ (a₂ - a₁)`. -/
theorem _root_.HasMFDerivAt.inv_mul_of_hasMFDerivAt_mulRightInvariantVectorField
    {γ₁ γ₂ : 𝕜 → G} {t : 𝕜} {a₁ a₂ : GroupLieAlgebra I G}
    (h₁ : HasMFDerivAt 𝓘(𝕜, 𝕜) I γ₁ t
      ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (mulRightInvariantVectorField a₁ (γ₁ t))))
    (h₂ : HasMFDerivAt 𝓘(𝕜, 𝕜) I γ₂ t
      ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (mulRightInvariantVectorField a₂ (γ₂ t)))) :
    HasMFDerivAt 𝓘(𝕜, 𝕜) I (fun u ↦ (γ₁ u)⁻¹ * γ₂ u) t
      ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (mulRightInvariantVectorField
        (adjointContinuousLinearMap (I := I) (γ₁ t)⁻¹ (a₂ - a₁)) ((γ₁ t)⁻¹ * γ₂ t))) := by
  have hi : MDifferentiableAt 𝓘(𝕜, 𝕜) I (fun u ↦ (γ₁ u)⁻¹) t :=
    ((contMDiff_inv I 1).mdifferentiableAt one_ne_zero).comp t h₁.mdifferentiableAt
  have hq : MDifferentiableAt 𝓘(𝕜, 𝕜) I (fun u ↦ (γ₁ u)⁻¹ * γ₂ u) t :=
    ((contMDiff_mul I 1).mdifferentiableAt one_ne_zero).comp t (hi.prodMk h₂.mdifferentiableAt)
  refine hq.hasMFDerivAt.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
  -- Compute both velocities in the Lie algebra by right translation.
  have hv {γ : 𝕜 → G} {a : GroupLieAlgebra I G}
      (h : HasMFDerivAt 𝓘(𝕜, 𝕜) I γ t
        ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (mulRightInvariantVectorField a (γ t)))) :
      (mulRightInvariantVectorFieldEquiv I (γ t)).symm (mfderiv 𝓘(𝕜, 𝕜) I γ t (1 : 𝕜)) = a := by
    rw [ContinuousLinearEquiv.symm_apply_eq, mulRightInvariantVectorFieldEquiv_apply, h.mfderiv]
    erw [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton,
      ContinuousLinearMap.toSpanSingleton_apply_one]
  erw [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton,
    ContinuousLinearMap.toSpanSingleton_apply_one]
  rw [← mulRightInvariantVectorFieldEquiv_apply, ← ContinuousLinearEquiv.symm_apply_eq]
  -- Match the tangent space at t with the scalar field in the two derivative rules.
  erw [mulRightInvariantVectorFieldEquiv_symm_mfderiv_mul hi h₂.mdifferentiableAt (1 : 𝕜),
    mulRightInvariantVectorFieldEquiv_symm_mfderiv_inv h₁.mdifferentiableAt (1 : 𝕜)]
  rw [hv h₁, hv h₂, map_sub, sub_eq_neg_add]

end RightTranslated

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

/-- A bilinear map which is the bracket of the Lie algebra is skew-symmetric. -/
theorem skew_of_eq_lie [CompleteSpace E] {β : E →L[𝕜] E →L[𝕜] E}
    (hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆) (a b : GroupLieAlgebra I G) :
    β a b = -β b a :=
  (hβ a b).trans ((lie_skew a b).symm.trans (congrArg Neg.neg (hβ b a).symm))

/-- A bilinear map which is the bracket of the Lie algebra satisfies the Jacobi identity, in its
Leibniz form `β a (β b c) = β (β a b) c + β b (β a c)`. -/
theorem leibniz_of_eq_lie [CompleteSpace E] {β : E →L[𝕜] E →L[𝕜] E}
    (hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆) (a b c : GroupLieAlgebra I G) :
    β a (β b c) = β (β a b) c + β b (β a c) := by
  rw [hβ b c, hβ a b, hβ a c, hβ, hβ, hβ]
  exact leibniz_lie a b c

/-- Let `β` be the Lie bracket as a continuous bilinear map on the model space. A vector `y` is
central in the Lie algebra exactly when `β y z = 0` for every `z`. -/
theorem mem_center_iff_of_eq_lie [CompleteSpace E] {β : E →L[𝕜] E →L[𝕜] E}
    (hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆) {y : E} :
    (y : GroupLieAlgebra I G) ∈ LieAlgebra.center 𝕜 (GroupLieAlgebra I G) ↔ ∀ z, β y z = 0 := by
  refine (LieModule.mem_maxTrivSubmodule 𝕜 (GroupLieAlgebra I G) (GroupLieAlgebra I G) y).trans
    (forall_congr' fun z ↦ ?_)
  rw [← hβ z y, skew_of_eq_lie hβ z y]
  exact neg_eq_zero

/-- `Ad(g)` preserves the bracket of the Lie algebra, read as the bilinear map `β`. -/
theorem adjointContinuousLinearMap_apply_of_eq_lie [CompleteSpace E] {β : E →L[𝕜] E →L[𝕜] E}
    (hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆) (g : G) (a b : E) :
    adjointContinuousLinearMap (I := I) g (β a b) =
      β (adjointContinuousLinearMap (I := I) g a) (adjointContinuousLinearMap (I := I) g b) :=
  (congrArg _ (hβ a b)).trans ((adjointContinuousLinearMap_lie (I := I) g a b).trans
    (hβ _ _).symm)

/-- The group adjoint action: `g` goes to the Lie automorphism given by the differential at the
identity of conjugation by `g`. -/
def tangentAd [CompleteSpace E] : G →* (GroupLieAlgebra I G ≃ₗ⁅𝕜⁆ GroupLieAlgebra I G) where
  toFun g :=
    { (adjointContinuousLinearEquiv (I := I) g).toLinearEquiv with
      map_lie' := fun {X Y} ↦ adjointContinuousLinearMap_lie (I := I) g X Y }
  map_one' := by
    ext X
    exact congrArg
      (fun f : GroupLieAlgebra I G →L[𝕜] GroupLieAlgebra I G ↦ f X)
      (adjointContinuousLinearMap_one (I := I))
  map_mul' g h := by
    ext X
    exact congrArg
      (fun f : GroupLieAlgebra I G →L[𝕜] GroupLieAlgebra I G ↦ f X)
      (adjointContinuousLinearMap_mul (I := I) g h)

@[simp]
theorem tangentAd_apply [CompleteSpace E] (g : G) (X : GroupLieAlgebra I G) :
    tangentAd (I := I) g X = adjointContinuousLinearMap (I := I) g X :=
  (rfl)

end Bracket

end TauCeti.Lie
