/-
Copyright (c) 2026 The Tau Ceti contributors and Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jon Crall, Claude Opus 5
-/
module

public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Rank
public import TauCeti.Analysis.InnerProductSpace.Compression
public import Mathlib.Algebra.Lie.SkewAdjoint
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.Normed.Operator.Basic
public import TauCeti.Algebra.Lie.SkewAdjoint.Star
import Mathlib.Analysis.Normed.Affine.MazurUlam
import TauCeti.Analysis.Normed.Operator.ClosedRange
import TauCeti.LinearAlgebra.LinearMap.Range

/-!
# Adjoints of linear maps

An endomorphism and its adjoint have the same real quadratic form
(`ContinuousLinearMap.re_inner_star_apply_self`).
For bounded operators between complete inner product spaces, the adjoint takes values in the
orthogonal complement of the kernel (`ContinuousLinearMap.adjoint_apply_mem_orthogonal_ker`)
while the operator takes values in the orthogonal complement of the kernel of its adjoint
(`ContinuousLinearMap.apply_mem_orthogonal_ker_adjoint`),
and the adjoint is injective exactly when the operator has dense range
(`ContinuousLinearMap.adjoint_injective_iff_denseRange`).
The Gram operator of an operator with finite-dimensional source is invertible exactly when the
operator is injective (`ContinuousLinearMap.isUnit_adjoint_comp_self_iff`).
An operator on a Hilbert space is invertible exactly when its adjoint is
(`ContinuousLinearMap.isUnit_adjoint_iff`), and inversion commutes with the adjoint
(`ContinuousLinearMap.ringInverse_adjoint`). Likewise an operator between two Hilbert spaces is
invertible (`ContinuousLinearMap.isInvertible_adjoint_iff`) or of finite rank
(`ContinuousLinearMap.hasFiniteRange_adjoint_iff`) exactly when its adjoint is.
An operator on a Hilbert space that is bounded below by `M⁻¹` and has injective adjoint is
invertible with `‖T⁻¹‖ ≤ M`
(`ContinuousLinearMap.isUnit_and_norm_ringInverse_le_of_forall_norm_le`); in particular a scalar
at which a normal operator is bounded below is not in its spectrum
(`IsStarNormal.notMem_spectrum_of_forall_mul_norm_le`). Consequently a normal operator with
closed range, such as a self-adjoint Fredholm operator, has a gap in its spectrum around `0`: it is
bounded below on the orthogonal complement of its kernel, so some ball around `0` meets its
spectrum at most in `0`
(`IsStarNormal.exists_pos_spectrum_inter_ball_subset_of_isClosed_range`). If an operator between
Hilbert spaces satisfies `‖x‖ ≤ M ‖T x‖`, every vector `y` is `T† z` with `‖z‖ ≤ M ‖y‖`
(`ContinuousLinearMap.exists_adjoint_apply_eq_and_norm_le`).
On real Hilbert spaces the Riesz isomorphisms carry the adjoint to the transpose
`ContinuousLinearMap.precomp` on continuous duals (`ContinuousLinearMap.precomp_comp_toDual`).
For a continuous linear equivalence between complete inner product spaces, the adjoint is
bijective (`ContinuousLinearEquiv.adjoint_bijective`).
Its adjoint gives an equivalence in the reverse direction (`ContinuousLinearEquiv.adjointEquiv`),
with the adjoint of the inverse as inverse; the adjoint of a dilation by `c` is the dilation
by the conjugate of `c` (`ContinuousLinearEquiv.adjointEquiv_apply_of_eq_smul`). For a family of
equivalences continuous in the operator norm, the adjoints are again continuous
(`ContinuousLinearEquiv.continuous_adjointEquiv`).
For a finite-dimensional linear isometry, the adjoint returns its image vectors to their
preimages (`LinearIsometry.adjoint_apply_apply`); for an isometry of a space to itself it is also
a right inverse (`LinearIsometry.apply_adjoint_apply`). The adjoint of any linear isometry is a
contraction (`LinearIsometry.norm_adjoint_toContinuousLinearMap_le`). The inverse of a unitary
operator undoes it on vectors (`Unitary.inv_apply_apply`, `Unitary.apply_inv_apply`), so it
carries the images `g eᵢ` of a family back to `eᵢ` (`Unitary.inv_apply_eq_of_forall_apply_eq`),
and conjugation by a unitary operator transports inner products
(`Unitary.inner_inv_mul_mul_apply`).
If unitary operators `S₀`, `S₁` carry `A` to `A'`, `A' ∘ S₀ = S₁ ∘ A`, they carry the adjoints
in the reverse direction, `A'† ∘ S₁ = S₀ ∘ A†`
(`ContinuousLinearMap.adjoint_comp_eq_comp_adjoint_of_mem_unitary`). The adjoint of an operator
`S` intertwining two star-preserving maps `π`, `π'` into bounded operators, `S π(b) = π'(b) S`,
intertwines them in the other direction (`ContinuousLinearMap.adjoint_comp_eq_comp_adjoint`).

An isometric inclusion also identifies the operator algebra of its source isometrically with
an orthogonal corner in the target's operator algebra: extend by zero using `e T e†`.
Compression is its inverse on this corner, and extension preserves composition and adjoints.

## Main definitions

* `ContinuousLinearMap.compression A X`: the compression `X† A X` of `A` along `X`.
* `LinearIsometry.cornerEmbedding`: extension by zero `T ↦ e T e†`, an isometric embedding
  of operator spaces along an isometric inclusion; `LinearIsometry.cornerNonUnitalStarAlgHom` is
  the same map bundled as a non-unital star homomorphism.
* `ContinuousLinearEquiv.adjointEquiv`: the adjoint as a continuous linear equivalence, with the
  same operator norm (`ContinuousLinearEquiv.norm_adjointEquiv`), bounded below by `‖A⁻¹‖⁻¹`
  (`ContinuousLinearEquiv.norm_le_norm_symm_mul_norm_adjointEquiv`).
* `ContinuousLinearMap.adjointRealLinearIsometryEquiv`: the adjoint `T ↦ T†` of operators between
  real or complex Hilbert spaces as a real-linear isometric equivalence, inverse to the one in the
  reverse direction (`ContinuousLinearMap.adjointRealLinearIsometryEquiv_symm`), and
  `ContinuousLinearMap.adjointRealCLM`, its underlying real-linear continuous map.
* `ContDiff.clm_adjoint`: the pointwise adjoint of a `C^n` family of operators is `C^n`, and
  likewise at a point, within a set and on a set (`ContDiffAt.clm_adjoint`,
  `ContDiffWithinAt.clm_adjoint`, `ContDiffOn.clm_adjoint`); for a continuous family it is
  continuous (`Continuous.clm_adjoint`). Its derivative is the adjoint of the derivative
  (`HasFDerivAt.clm_adjoint`, `fderiv_clm_adjoint`).
* `ContinuousLinearMap.adjointCompL`, `ContinuousLinearMap.compAdjointL`: the real-bilinear
  continuous maps `(S, T) ↦ S† ∘ T` and `(T, S) ↦ S ∘ T†`.
* `ContinuousLinearMap.finiteRankOperators`: the nonunital star subalgebra of finite-rank
  bounded operators on a Hilbert space.

The adjoint commutes with real scalars whenever these act on operators through `𝕜`
(`ContinuousLinearMap.starModule_real`).
A continuous endomorphism of a real Hilbert space lies in the Lie algebra
`so(V) = skewAdjointLieSubalgebra (innerₗ V)` exactly when it is skew-adjoint, `A† = -A`
(`ContinuousLinearMap.coe_mem_skewAdjointLieSubalgebra_innerₗ_iff`); in finite dimension this
coercion is a Lie algebra isomorphism from the skew-adjoint elements of `V →L[ℝ] V` onto `so(V)`
(`ContinuousLinearMap.skewAdjointLieSubalgebraInnerₗEquiv`).

## Further results

Two families of adjoints of linear maps between finite-dimensional inner product spaces:

* the adjoint of an isometric isomorphism `e : E ≃ₗᵢ[𝕜] F`, viewed as a linear map, is its
  inverse (`LinearIsometryEquiv.adjoint_coe_eq_symm`). This is Mathlib's
  `LinearIsometryEquiv.adjoint_toLinearMap_eq_symm`, stated for the coercion
  `(e : E →ₗ[𝕜] F)` in which compositions with isometric isomorphisms are usually written;
* on the `L²` product `WithLp 2 (E × F)`, the coordinate projections `WithLp.fstₗ` and
  `WithLp.sndₗ` are adjoint to the inclusions `x ↦ (x, 0)` and `y ↦ (0, y)` of the two factors.

Finally, a pointwise bound `‖C x‖ ≤ c * ‖x‖` passes to the adjoint
(`LinearMap.norm_adjoint_apply_le`). This is the operator-norm bound `‖C†‖ ≤ ‖C‖` in pointwise
form for algebraic linear maps, deduced from Mathlib's isometry `ContinuousLinearMap.adjoint`;
for bounded operators, an extended operator-norm bound `‖T‖ₑ ≤ M` gives `‖T† v‖ ≤ M * ‖v‖`
(`ContinuousLinearMap.norm_adjoint_apply_le_of_enorm_le`).
Similarly, if `‖e⁻¹ x‖ ≤ ‖x‖ / √λ`, then `‖M‖ ≤ λ⁻¹ ‖e† ∘ M ∘ e‖`
(`ContinuousLinearEquiv.norm_le_inv_mul_norm_adjoint_comp_comp`).
If a linear map vanishes on `Tᗮ`, its adjoint takes values in `T`
(`LinearMap.adjoint_apply_mem_of_forall_mem_orthogonal`). The determinant of the adjoint of an
endomorphism is the conjugate of its determinant (`LinearMap.det_adjoint`), and likewise for
continuous endomorphisms (`ContinuousLinearMap.det_adjoint`) and for the adjoint equivalence
(`ContinuousLinearEquiv.det_adjointEquiv`), so the determinants of an invertible real operator
and of the adjoint of its inverse multiply to `1`
(`ContinuousLinearMap.det_mul_det_adjoint_ringInverse`). For a surjective
linear map, the orthogonal complement of its kernel has the dimension of the codomain
(`LinearMap.finrank_orthogonal_ker_of_surjective`).

The range of the adjoint consists of coefficients of functionals represented by an inner
product against the image (`LinearMap.mem_range_adjoint_iff_exists_inner_apply_eq`).
For a specified representing vector, its adjoint image is the coefficient of the functional
(`LinearMap.forall_inner_apply_eq_iff_eq_adjoint_apply`).
The adjoint is surjective exactly when the original map is injective
(`LinearMap.surjective_adjoint_iff_injective`).

Passing a finite-dimensional operator to continuous linear maps and back preserves its adjoint
(`LinearMap.toContinuousLinearMap_star`, `ContinuousLinearMap.toLinearMap_star`) and the first
passage preserves its normality
(the instance `LinearMap.isStarNormal_toContinuousLinearMap`).

For a family of bounded operators,
`ContinuousLinearMap.orthogonal_iInf_ker_eq_closure_iSup_range_adjoint` identifies
the orthogonal complement of the joint kernel with the closure of the sum of the adjoint ranges,
by Mathlib's adjoint and orthogonal complement identities.
`LinearMap.orthogonal_iInf_ker_eq_iSup_range_of_isStarNormal` gives the sum of the original ranges
for finite-dimensional normal operators. The linear-map commuting-square range lemmas then give
transport into the target complement (`LinearMap.orthogonal_iInf_ker_le_comap_of_isStarNormal`)
and onto it for surjective intertwiners (`LinearMap.map_orthogonal_iInf_ker_eq_of_isStarNormal`).

For an endomorphism `T` of a finite-dimensional space, `T - T†` is skew-symmetric
(`LinearMap.inner_sub_adjoint_apply`).
The symmetric part `(A + A†) / 2` of an operator `A` on a Hilbert space is symmetric
(`ContinuousLinearMap.isSymmetric_two_inv_smul_add_adjoint`) and has the real quadratic form of
`A` (`ContinuousLinearMap.re_inner_two_inv_smul_add_adjoint_apply`).

Unitary operators on a Hilbert space act by isometries (`Unitary.instIsIsometricSMul`), and
conjugation by an isometric isomorphism of Hilbert spaces commutes with adjoints
(`LinearIsometryEquiv.adjoint_conjContinuousAlgEquiv`). The adjoint of the inverse of such an
isomorphism is the isomorphism itself (`LinearIsometryEquiv.adjoint_toContinuousLinearEquiv_symm`).

-/

public section

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

namespace ContinuousLinearMap

open scoped InnerProduct InnerProductSpace

/-- The orthogonal complement of the joint kernel of bounded maps between Hilbert spaces is the
closure of the sum of their adjoint ranges. -/
theorem orthogonal_iInf_ker_eq_closure_iSup_range_adjoint {ι : Type*} {G : ι → Type*}
    [CompleteSpace E] [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace 𝕜 (G i)]
    [∀ i, CompleteSpace (G i)] (A : ∀ i, E →L[𝕜] G i) :
    (⨅ i, (A i).ker)ᗮ = (⨆ i, (A i).adjoint.range).topologicalClosure := by
  have hker (i : ι) : (A i).adjoint.rangeᗮ = (A i).ker := by
    rw [orthogonal_range, adjoint_adjoint]
  simp only [← hker, Submodule.iInf_orthogonal, Submodule.orthogonal_orthogonal_eq_closure]

/-- An operator and its adjoint have the same real quadratic form. -/
@[simp] theorem re_inner_star_apply_self [CompleteSpace E] (T : E →L[𝕜] E) (x : E) :
    RCLike.re (inner 𝕜 (star T x) x) = RCLike.re (inner 𝕜 (T x) x) := by
  rw [star_eq_adjoint, adjoint_inner_left]
  exact inner_re_symm x (T x)

/-- The adjoint of a bounded operator takes values in the orthogonal complement of its kernel. -/
theorem adjoint_apply_mem_orthogonal_ker [CompleteSpace E] [CompleteSpace F]
    (u : E →L[𝕜] F) (y : F) : (u†) y ∈ u.kerᗮ := by
  rw [orthogonal_ker]
  exact Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ y)

/-- A bounded operator takes values in the orthogonal complement of the kernel of its adjoint. -/
theorem apply_mem_orthogonal_ker_adjoint [CompleteSpace E] [CompleteSpace F]
    (u : E →L[𝕜] F) (x : E) : u x ∈ (u†).kerᗮ := by
  simpa only [adjoint_adjoint] using (u†).adjoint_apply_mem_orthogonal_ker x

/-- The adjoint of a bounded operator between Hilbert spaces is injective exactly when the
operator has dense range: its kernel is the orthogonal complement of the range. -/
theorem adjoint_injective_iff_denseRange [CompleteSpace E] [CompleteSpace F] {u : E →L[𝕜] F} :
    Function.Injective (u†) ↔ DenseRange u := by
  rw [← coe_coe, ← LinearMap.ker_eq_bot, ← orthogonal_range,
    ← Submodule.topologicalClosure_eq_top_iff, ← Submodule.dense_iff_topologicalClosure_eq_top,
    LinearMap.coe_range, coe_coe]
  rfl

/-- The domain of an injective bounded operator into a separable Hilbert space is separable,
because the adjoint has dense range. -/
theorem separableSpace_of_injective [CompleteSpace E] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace F] (u : E →L[𝕜] F) (hu : Function.Injective u) :
    TopologicalSpace.SeparableSpace E := by
  have hu' : DenseRange u.adjoint := adjoint_injective_iff_denseRange.mp (by simpa using hu)
  exact hu'.separableSpace u.adjoint.continuous

/-- The pointwise adjoint `x ↦ (f x)†` of a continuous family of operators between Hilbert spaces
is continuous. -/
theorem _root_.Continuous.clm_adjoint [CompleteSpace E] [CompleteSpace F] {X : Type*}
    [TopologicalSpace X] {f : X → E →L[𝕜] F} (hf : Continuous f) :
    Continuous fun x ↦ adjoint (f x) :=
  (adjoint : (E →L[𝕜] F) ≃ₗᵢ⋆[𝕜] (F →L[𝕜] E)).continuous.comp hf

/-- Real scalars act on operators through `𝕜`, so they commute with adjoints. Mathlib records
only `StarModule 𝕜` here. -/
instance starModule_real [CompleteSpace E] [SMul ℝ (E →L[𝕜] E)]
    [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] : StarModule ℝ (E →L[𝕜] E) :=
  ⟨fun r a ↦ by rw [← smul_one_smul 𝕜 r a, star_smul, star_smul, star_one, smul_one_smul]⟩

/-- The Gram operator `B† B` of an operator out of a finite-dimensional space is invertible
exactly when `B` is injective. -/
theorem isUnit_adjoint_comp_self_iff [CompleteSpace E] [CompleteSpace F] [FiniteDimensional 𝕜 E]
    (B : E →L[𝕜] F) :
    IsUnit (adjoint B ∘L B) ↔ Function.Injective B := by
  simp only [isUnit_iff_isUnit_toLinearMap, LinearMap.isUnit_iff_ker_eq_bot,
    ker_adjoint_comp_self, LinearMap.ker_eq_bot, coe_coe]

section Inverse

variable [CompleteSpace E]

/-- An operator on a Hilbert space that is bounded below by `M⁻¹` and whose adjoint is injective
is invertible, and its inverse has norm at most `M`. -/
theorem isUnit_and_norm_ringInverse_le_of_forall_norm_le {T : E →L[𝕜] E} {M : ℝ} (hM : 0 ≤ M)
    (hT : ∀ x, ‖x‖ ≤ M * ‖T x‖) (hT' : Function.Injective (adjoint T)) :
    IsUnit T ∧ ‖Ring.inverse T‖ ≤ M := by
  have hanti : AntilipschitzWith (Real.toNNReal M) T :=
    AddMonoidHomClass.antilipschitz_of_bound T fun x ↦ by
      simpa [Real.coe_toNNReal _ hM] using hT x
  have hdense : T.range.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, orthogonal_range, LinearMap.ker_eq_bot]
    exact hT'
  have hunit : IsUnit T := isUnit_iff_bijective.mpr
    ((bijective_iff_dense_range_and_antilipschitz T).mpr ⟨hdense, _, hanti⟩)
  exact ⟨hunit, norm_ringInverse_le_of_forall_norm_le hM hT⟩

/-- A scalar at which a normal operator on a Hilbert space is bounded below is not in its
spectrum: the shifted operator is normal, so its adjoint is injective as well. -/
theorem _root_.IsStarNormal.notMem_spectrum_of_forall_mul_norm_le {T : E →L[𝕜] E}
    (hT : IsStarNormal T) {r : 𝕜} {c : ℝ} (hc : 0 < c) (h : ∀ x, c * ‖x‖ ≤ ‖T x - r • x‖) :
    r ∉ spectrum 𝕜 T := by
  set S := algebraMap 𝕜 (E →L[𝕜] E) r - T
  have hS : IsStarNormal S := by
    simp only [S, Algebra.algebraMap_eq_smul_one]
    exact Commute.isStarNormal_sub ((Commute.one_left _).smul_left r)
  have hb : ∀ x, ‖x‖ ≤ c⁻¹ * ‖S x‖ := fun x ↦ by
    rw [le_inv_mul_iff₀ hc]
    simpa [S, norm_sub_rev] using h x
  have hinj : Function.Injective (adjoint S) := (injective_iff_map_eq_zero _).2 fun x hx ↦ by
    simpa [(IsStarNormal.adjoint_apply_eq_zero_iff hS x).1 hx] using hb x
  exact spectrum.notMem_iff.2 (isUnit_and_norm_ringInverse_le_of_forall_norm_le
    (inv_nonneg.2 hc.le) hb hinj).1

/-- The adjoint of an operator on a Hilbert space is invertible exactly when the operator is. -/
@[simp]
theorem isUnit_adjoint_iff {A : E →L[𝕜] E} : IsUnit (adjoint A) ↔ IsUnit A := by
  simpa only [star_eq_adjoint] using isUnit_star (a := A)

/-- Inversion commutes with the adjoint. -/
theorem ringInverse_adjoint (A : E →L[𝕜] E) :
    Ring.inverse (adjoint A) = adjoint (Ring.inverse A) := by
  simpa only [star_eq_adjoint] using Ring.inverse_star A

end Inverse

/-- If an operator `T` between Hilbert spaces is bounded below, `‖x‖ ≤ M * ‖T x‖`, then its adjoint
is surjective with controlled preimages: every vector `y` is `T† z` for some `z` with
`‖z‖ ≤ M * ‖y‖`. Here `T` is an isomorphism `e` onto its closed range, and `z = (e⁻¹)† y`. -/
theorem exists_adjoint_apply_eq_and_norm_le [CompleteSpace E] [CompleteSpace F] {T : E →L[𝕜] F}
    {M : ℝ} (h : ∀ x, ‖x‖ ≤ M * ‖T x‖) (y : E) :
    ∃ z, adjoint T z = y ∧ ‖z‖ ≤ M * ‖y‖ := by
  obtain hM | hM := lt_or_ge M 0
  · -- A negative bound forces every vector, in particular `y`, to vanish.
    have hy : y = 0 := norm_le_zero_iff.1 <|
      (h y).trans (mul_nonpos_of_nonpos_of_nonneg hM.le (norm_nonneg _))
    exact ⟨0, by simp [hy], by simp [hy]⟩
  have hanti : AntilipschitzWith (Real.toNNReal M) T :=
    AddMonoidHomClass.antilipschitz_of_bound T fun x ↦ by
      simpa [Real.coe_toNNReal _ hM] using h x
  have hclo := hanti.isClosed_range T.uniformContinuous
  have : CompleteSpace T.range := hclo.completeSpace_coe
  set e := T.equivRange hanti.injective hclo
  -- `T x` is `e x`, viewed in `F`.
  have he (x : E) : T x = (e x : F) := by simp [e]
  refine ⟨(adjoint (e.symm : T.range →L[𝕜] E) y : F), ext_inner_right 𝕜 fun x ↦ ?_, ?_⟩
  · rw [adjoint_inner_left, he, ← Submodule.coe_inner, adjoint_inner_left,
      ContinuousLinearEquiv.coe_coe, e.symm_apply_apply]
  · rw [Submodule.norm_coe]
    refine le_of_opNorm_le _ ?_ y
    rw [LinearIsometryEquiv.norm_map]
    refine opNorm_le_bound _ hM fun w ↦ ?_
    simpa only [he, ContinuousLinearEquiv.coe_coe, e.apply_symm_apply, Submodule.norm_coe] using
      h (e.symm w)

section RealDual

open InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The Riesz isomorphisms carry the Hilbert adjoint of `T` to its transpose:
`T' ∘ toDual F = toDual E ∘ T†`. -/
theorem precomp_comp_toDual (T : E →L[ℝ] F) :
    ((precomp ℝ T : StrongDual ℝ F →L[ℝ] StrongDual ℝ E) : StrongDual ℝ F →ₗ[ℝ] StrongDual ℝ E) ∘ₗ
        (toDual ℝ F).toLinearEquiv.toLinearMap =
      (toDual ℝ E).toLinearEquiv.toLinearMap ∘ₗ (T† : F →ₗ[ℝ] E) := by
  ext y x
  simp [adjoint_inner_left]

end RealDual

section RealAdjoint

variable {𝕜 V W : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V] [CompleteSpace V] [NormedAddCommGroup W]
  [InnerProductSpace 𝕜 W] [NormedSpace ℝ W] [IsScalarTower ℝ 𝕜 W] [CompleteSpace W]

/-- The Hilbert space adjoint `T ↦ T†`, as a real-linear isometric equivalence: the
conjugate-linear isometry `ContinuousLinearMap.adjoint` is real-linear by the Mazur-Ulam
theorem. -/
noncomputable def adjointRealLinearIsometryEquiv : (V →L[𝕜] W) ≃ₗᵢ[ℝ] (W →L[𝕜] V) :=
  IsometryEquiv.toRealLinearIsometryEquivOfMapZero
    (adjoint (𝕜 := 𝕜) (E := V) (F := W)).toIsometryEquiv (by simp)

@[simp]
theorem adjointRealLinearIsometryEquiv_apply (T : V →L[𝕜] W) :
    adjointRealLinearIsometryEquiv T = adjoint T := by
  rw [adjointRealLinearIsometryEquiv, IsometryEquiv.coe_toRealLinearIsometryEquivOfMapZero,
    LinearIsometryEquiv.coe_toIsometryEquiv]

/-- The adjoint is an involution, so its real-linear isometric equivalence is inverse to the one
in the reverse direction. -/
@[simp]
theorem adjointRealLinearIsometryEquiv_symm :
    (adjointRealLinearIsometryEquiv (𝕜 := 𝕜) (V := V) (W := W)).symm =
      adjointRealLinearIsometryEquiv := by
  ext T : 1
  rw [LinearIsometryEquiv.symm_apply_eq, adjointRealLinearIsometryEquiv_apply,
    adjointRealLinearIsometryEquiv_apply, adjoint_adjoint]

/-- The Hilbert space adjoint `T ↦ T†`, as a real-linear continuous map: the underlying map of
`ContinuousLinearMap.adjointRealLinearIsometryEquiv`. -/
noncomputable def adjointRealCLM : (V →L[𝕜] W) →L[ℝ] (W →L[𝕜] V) :=
  (adjointRealLinearIsometryEquiv (𝕜 := 𝕜) (V := V) (W := W)).toContinuousLinearEquiv

@[simp]
theorem adjointRealCLM_apply (T : V →L[𝕜] W) : adjointRealCLM T = adjoint T := by
  rw [adjointRealCLM, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, adjointRealLinearIsometryEquiv_apply]

/-- The pointwise adjoint `x ↦ (f x)†` of a `C^n` family of operators between Hilbert spaces is
`C^n`. -/
theorem _root_.ContDiff.clm_adjoint {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : G → V →L[𝕜] W} {n : WithTop ℕ∞} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n fun x ↦ adjoint (f x) := by
  simpa only [Function.comp_def, adjointRealCLM_apply] using
    hf.continuousLinearMap_comp adjointRealCLM

/-- The adjoints of a family of operators that is `C^n` within a set at a point form a family that
is `C^n` within that set at that point. -/
theorem _root_.ContDiffWithinAt.clm_adjoint {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n : WithTop ℕ∞} {f : G → V →L[𝕜] W} {s : Set G} {x : G} (hf : ContDiffWithinAt ℝ n f s x) :
    ContDiffWithinAt ℝ n (fun y ↦ adjoint (f y)) s x := by
  simpa only [Function.comp_def, adjointRealCLM_apply] using
    hf.continuousLinearMap_comp adjointRealCLM

/-- The adjoints of a family of operators that is `C^n` at a point form a family that is `C^n` at
that point. -/
theorem _root_.ContDiffAt.clm_adjoint {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n : WithTop ℕ∞} {f : G → V →L[𝕜] W} {x : G} (hf : ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n (fun y ↦ adjoint (f y)) x :=
  ContDiffWithinAt.clm_adjoint hf

/-- The adjoints of a family of operators that is `C^n` on a set form a family that is `C^n` on
that set. -/
theorem _root_.ContDiffOn.clm_adjoint {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n : WithTop ℕ∞} {f : G → V →L[𝕜] W} {s : Set G} (hf : ContDiffOn ℝ n f s) :
    ContDiffOn ℝ n (fun y ↦ adjoint (f y)) s :=
  fun x hx ↦ (hf x hx).clm_adjoint

/-- The pointwise adjoint `x ↦ (f x)†` of a family of operators with derivative `f'` at `x₀` has
derivative `v ↦ (f' v)†` at `x₀`. -/
theorem _root_.HasFDerivAt.clm_adjoint {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : G → V →L[𝕜] W} {f' : G →L[ℝ] V →L[𝕜] W} {x₀ : G} (hf : HasFDerivAt f f' x₀) :
    HasFDerivAt (fun x ↦ adjoint (f x)) (adjointRealCLM.comp f') x₀ := by
  simpa only [Function.comp_def, adjointRealCLM_apply] using
    adjointRealCLM.hasFDerivAt.comp x₀ hf

/-- The pointwise adjoint of a family of operators differentiable at `x₀` is differentiable
at `x₀`. -/
theorem _root_.DifferentiableAt.clm_adjoint {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : G → V →L[𝕜] W} {x₀ : G} (hf : DifferentiableAt ℝ f x₀) :
    DifferentiableAt ℝ (fun x ↦ adjoint (f x)) x₀ :=
  hf.hasFDerivAt.clm_adjoint.differentiableAt

/-- The derivative of the pointwise adjoint of a family of operators is the adjoint of the
derivative: `(f†)' v = (f' v)†`. -/
theorem _root_.fderiv_clm_adjoint {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : G → V →L[𝕜] W} {x₀ : G} (hf : DifferentiableAt ℝ f x₀) :
    fderiv ℝ (fun x ↦ adjoint (f x)) x₀ = adjointRealCLM.comp (fderiv ℝ f x₀) :=
  hf.hasFDerivAt.clm_adjoint.fderiv

/-- The real-bilinear map `(S, T) ↦ S† ∘ T` on operators between Hilbert spaces. -/
noncomputable def adjointCompL : (V →L[𝕜] W) →L[ℝ] (V →L[𝕜] W) →L[ℝ] (V →L[𝕜] V) :=
  (bilinearRestrictScalars ℝ ℝ (compL 𝕜 V W V)).comp adjointRealCLM

@[simp]
theorem adjointCompL_apply (S T : V →L[𝕜] W) : adjointCompL S T = adjoint S ∘L T := by
  simp [adjointCompL]

theorem norm_adjointCompL_apply_le (S T : V →L[𝕜] W) : ‖adjointCompL S T‖ ≤ ‖S‖ * ‖T‖ := by
  rw [adjointCompL_apply, ← LinearIsometryEquiv.norm_map adjoint S]
  exact opNorm_comp_le _ _

/-- The real-bilinear map `(T, S) ↦ S ∘ T†` on operators between Hilbert spaces. -/
noncomputable def compAdjointL : (V →L[𝕜] W) →L[ℝ] (V →L[𝕜] W) →L[ℝ] (W →L[𝕜] W) :=
  (bilinearRestrictScalars ℝ ℝ (compL 𝕜 W V W)).flip.comp adjointRealCLM

@[simp]
theorem compAdjointL_apply (T S : V →L[𝕜] W) : compAdjointL T S = S ∘L adjoint T := by
  simp [compAdjointL]

theorem norm_compAdjointL_apply_le (T S : V →L[𝕜] W) : ‖compAdjointL T S‖ ≤ ‖T‖ * ‖S‖ := by
  rw [compAdjointL_apply, mul_comm, ← LinearIsometryEquiv.norm_map adjoint T]
  exact opNorm_comp_le _ _

end RealAdjoint

/-- An extended operator-norm bound `‖T‖ₑ ≤ M` bounds the adjoint pointwise:
`‖T† v‖ ≤ M * ‖v‖`. -/
theorem norm_adjoint_apply_le_of_enorm_le [CompleteSpace E] [CompleteSpace F] {T : E →L[𝕜] F}
    {M : NNReal} (hT : ‖T‖ₑ ≤ M) (v : F) : ‖(T†) v‖ ≤ M * ‖v‖ := by
  rw [← adjoint.eNorm_map, eNorm_le_coe] at hT
  exact (T†).le_of_opNorm_le (by exact_mod_cast hT) v

section SkewAdjointLieSubalgebra

/-- A continuous endomorphism of a real Hilbert space lies in `so(V)`, the Lie algebra of
endomorphisms that are skew-adjoint for the inner product, exactly when it is a skew-adjoint
element of the star algebra `V →L[ℝ] V`, that is `A† = -A`. -/
theorem coe_mem_skewAdjointLieSubalgebra_innerₗ_iff {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] {A : V →L[ℝ] V} :
    (A : Module.End ℝ V) ∈ skewAdjointLieSubalgebra (innerₗ V) ↔ A ∈ skewAdjoint (V →L[ℝ] V) := by
  -- Membership in `skewAdjointLieSubalgebra B` is membership in `B.skewAdjointSubmodule`, and
  -- Mathlib states its characterization only for the submodule.
  change _ ∈ LinearMap.skewAdjointSubmodule _ ↔ _
  rw [LinearMap.mem_skewAdjointSubmodule, skewAdjoint.mem_iff,
    ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  simp only [neg_apply, inner_neg_left]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · have h' : inner ℝ (A x) y = -inner ℝ x (A y) := by simpa using h x y
    linarith
  · simp [← h x y]

attribute [local instance 100] LieRing.ofAssociativeRing

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The skew-adjoint operators are `so(V)`.** For a finite-dimensional real inner product space
`V`, the coercion of the skew-adjoint elements `A† = -A` of the star algebra `V →L[ℝ] V` to
`Module.End ℝ V` is a Lie algebra isomorphism onto `so(V) = skewAdjointLieSubalgebra (innerₗ V)`,
both with the commutator bracket. -/
noncomputable def skewAdjointLieSubalgebraInnerₗEquiv :
    TauCeti.skewAdjoint.lieSubalgebra ℝ (V →L[ℝ] V) ≃ₗ⁅ℝ⁆ skewAdjointLieSubalgebra (innerₗ V) where
  toFun A := ⟨((A : V →L[ℝ] V) : Module.End ℝ V),
    coe_mem_skewAdjointLieSubalgebra_innerₗ_iff.2
      (TauCeti.skewAdjoint.mem_lieSubalgebra.1 A.property)⟩
  map_add' A B := Subtype.ext (by simp)
  map_smul' c A := Subtype.ext (by simp)
  map_lie' {A B} := Subtype.ext (by simp [Ring.lie_def])
  -- In finite dimension every endomorphism is continuous.
  invFun A := ⟨LinearMap.toContinuousLinearMap (A : Module.End ℝ V),
    TauCeti.skewAdjoint.mem_lieSubalgebra.2 <|
      coe_mem_skewAdjointLieSubalgebra_innerₗ_iff.1 (by simp)⟩
  left_inv A := Subtype.ext (by ext; simp)
  right_inv A := Subtype.ext (by simp)

variable {V}

/-- The element of `so(V)` attached to a skew-adjoint operator `A` is `A` itself, as an
endomorphism. -/
@[simp]
theorem coe_skewAdjointLieSubalgebraInnerₗEquiv_apply
    (A : TauCeti.skewAdjoint.lieSubalgebra ℝ (V →L[ℝ] V)) :
    (skewAdjointLieSubalgebraInnerₗEquiv V A : Module.End ℝ V) =
      ((A : V →L[ℝ] V) : Module.End ℝ V) :=
  (rfl)

end SkewAdjointLieSubalgebra

end ContinuousLinearMap

/-! ### The spectral gap at `0` -/

section SpectralGap

open Set

variable [CompleteSpace E] {T : E →L[𝕜] E}

namespace IsStarNormal

/-- A normal operator bounded below by `c` on the orthogonal complement of its kernel is bounded
below at every scalar `r`, with constant `min (c - ‖r‖) ‖r‖`: write a vector as the sum of its
components in the kernel and in its orthogonal complement. The constant is positive exactly when
`0 < ‖r‖ < c`. -/
private theorem min_mul_norm_le_norm_sub (hT : IsStarNormal T) {c : ℝ}
    (hc : ∀ x ∈ T.kerᗮ, c * ‖x‖ ≤ ‖T x‖) (r : 𝕜) (x : E) :
    min (c - ‖r‖) ‖r‖ * ‖x‖ ≤ ‖T x - r • x‖ := by
  set m := min (c - ‖r‖) ‖r‖
  obtain hm | hm := lt_or_ge m 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hm.le (norm_nonneg x)).trans (norm_nonneg _)
  set K := T.ker
  set x₀ := K.starProjection x
  set x₁ := Kᗮ.starProjection x
  have hx₁ : x₁ ∈ Kᗮ := Kᗮ.starProjection_apply_mem x
  have hTx₀ : T x₀ = 0 := LinearMap.mem_ker.1 (K.starProjection_apply_mem x)
  set u := T x₁ - r • x₁
  set w := -(r • x₀)
  have hdecomp : T x - r • x = u + w := by
    rw [← K.starProjection_add_starProjection_orthogonal x, map_add, hTx₀, smul_add]
    simp only [u, w]
    abel
  -- The range of a normal operator is orthogonal to its kernel.
  have hTx₁ : T x₁ ∈ Kᗮ := by
    simp only [K, ← ContinuousLinearMap.IsStarNormal.orthogonal_range hT]
    exact Submodule.le_orthogonal_orthogonal _ (LinearMap.mem_range_self _ x₁)
  have hu : u ∈ Kᗮ := Kᗮ.sub_mem hTx₁ (Kᗮ.smul_mem _ hx₁)
  have hw : w ∈ K := K.neg_mem (K.smul_mem _ (K.starProjection_apply_mem x))
  -- Each component is bounded below.
  have hu' : m * ‖x₁‖ ≤ ‖u‖ := by
    have h₁ := hc x₁ hx₁
    have h₂ : ‖T x₁‖ ≤ ‖u‖ + ‖r‖ * ‖x₁‖ := by
      calc ‖T x₁‖ = ‖u + r • x₁‖ := by rw [sub_add_cancel]
        _ ≤ ‖u‖ + ‖r • x₁‖ := norm_add_le _ _
        _ = ‖u‖ + ‖r‖ * ‖x₁‖ := by rw [norm_smul]
    nlinarith [min_le_left (c - ‖r‖) ‖r‖, norm_nonneg x₁]
  have hw' : m * ‖x₀‖ ≤ ‖w‖ := by
    rw [norm_neg, norm_smul]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
  -- Conclude by Pythagoras for the two components of `T x - r x` and of `x`.
  have hpyth : ‖T x - r • x‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
    simp only [sq, hdecomp]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u w
      (Submodule.inner_left_of_mem_orthogonal hw hu)
  refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
  rw [mul_pow, K.norm_sq_eq_add_norm_sq_starProjection x, hpyth]
  nlinarith [pow_le_pow_left₀ (by positivity) hu' 2, pow_le_pow_left₀ (by positivity) hw' 2]

/-- **The spectral gap at `0`.** Some ball around `0` meets the spectrum of a normal operator with
closed range, such as a self-adjoint Fredholm operator, at most in `0`. For a self-adjoint
operator, the real points of the spectrum form `spectrum ℝ T`, the preimage of `spectrum 𝕜 T`
under `algebraMap ℝ 𝕜` (`spectrum.preimage_algebraMap`). -/
theorem exists_pos_spectrum_inter_ball_subset_of_isClosed_range (hT : IsStarNormal T)
    (hR : IsClosed (T.range : Set E)) :
    ∃ c > 0, spectrum 𝕜 T ∩ Metric.ball 0 c ⊆ {0} := by
  -- The operator is bounded below on the orthogonal complement of its kernel.
  obtain ⟨C, hC, hb⟩ := T.exists_norm_le_mul_norm_of_mem hR T.ker.isTopCompl_orthogonal
  set c := C⁻¹
  have hc : 0 < c := inv_pos.2 hC
  have hbound : ∀ x ∈ T.kerᗮ, c * ‖x‖ ≤ ‖T x‖ := fun x hx ↦
    (inv_mul_le_iff₀ hC).2 (hb x hx)
  refine ⟨c, hc, fun r ⟨hr, hrc⟩ ↦ ?_⟩
  rw [mem_singleton_iff]
  by_contra hr0
  rw [mem_ball_zero_iff] at hrc
  exact hT.notMem_spectrum_of_forall_mul_norm_le (lt_min (sub_pos.2 hrc) (norm_pos_iff.2 hr0))
    (min_mul_norm_le_norm_sub hT hbound r) hr

end IsStarNormal

end SpectralGap

namespace ContinuousLinearEquiv

open scoped InnerProduct

/-- The adjoint of a continuous linear equivalence between Hilbert spaces is bijective. -/
@[simp]
theorem adjoint_bijective [CompleteSpace E] [CompleteSpace F] (e : E ≃L[𝕜] F) :
    Function.Bijective ((e : E →L[𝕜] F)†) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨((e.symm : F →L[𝕜] E)†), ?_, ?_⟩
  · intro x
    simp only [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp,
      e.coe_comp_coe_symm, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
  · intro x
    simp only [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp,
      e.coe_symm_comp_coe, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]

/-- The adjoint of `A⁻¹` is a left inverse of the adjoint of `A`. -/
@[simp]
theorem adjoint_symm_adjoint_apply [CompleteSpace E] [CompleteSpace F]
    (A : E ≃L[𝕜] F) (x : F) :
    ContinuousLinearMap.adjoint (A.symm : F →L[𝕜] E)
      (ContinuousLinearMap.adjoint (A : E →L[𝕜] F) x) = x := by
  simp [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_id]

/-- The adjoint of a continuous linear equivalence `A`, as an equivalence whose inverse is the
adjoint of `A⁻¹`. -/
noncomputable def adjointEquiv [CompleteSpace E] [CompleteSpace F]
    (A : E ≃L[𝕜] F) : F ≃L[𝕜] E :=
  ofContinuousLinearMap (ContinuousLinearMap.adjoint (A : E →L[𝕜] F))
    (ContinuousLinearMap.adjoint (A.symm : F →L[𝕜] E))
    (ContinuousLinearMap.ext (adjoint_symm_adjoint_apply A.symm))
    (ContinuousLinearMap.ext (adjoint_symm_adjoint_apply A))

/-- Applying the adjoint equivalence is applying the adjoint map. -/
@[simp]
theorem adjointEquiv_apply [CompleteSpace E] [CompleteSpace F]
    (A : E ≃L[𝕜] F) (x : F) :
    A.adjointEquiv x = ContinuousLinearMap.adjoint (A : E →L[𝕜] F) x := by
  rfl

/-- The inverse of the adjoint equivalence is the adjoint equivalence of the inverse. -/
@[simp]
theorem adjointEquiv_symm [CompleteSpace E] [CompleteSpace F] (A : E ≃L[𝕜] F) :
    A.adjointEquiv.symm = A.symm.adjointEquiv := by
  ext x
  apply (A.adjointEquiv.symm_apply_eq).2
  simpa only [adjointEquiv_apply, A.symm_symm] using
    (adjoint_symm_adjoint_apply A.symm x).symm

/-- The inverse adjoint equivalence applies the adjoint of the inverse. -/
theorem adjointEquiv_symm_apply [CompleteSpace E] [CompleteSpace F]
    (A : E ≃L[𝕜] F) (x : E) :
    A.adjointEquiv.symm x = ContinuousLinearMap.adjoint (A.symm : F →L[𝕜] E) x := by
  rw [adjointEquiv_symm, adjointEquiv_apply]

/-- As a continuous linear map, the adjoint equivalence is the adjoint of the equivalence. -/
theorem coe_adjointEquiv [CompleteSpace E] [CompleteSpace F] (A : E ≃L[𝕜] F) :
    (A.adjointEquiv : F →L[𝕜] E) = ContinuousLinearMap.adjoint (A : E →L[𝕜] F) :=
  ContinuousLinearMap.ext A.adjointEquiv_apply

/-- The adjoint of the dilation `x ↦ c x` is the dilation by the conjugate of `c`. -/
theorem adjointEquiv_apply_of_eq_smul [CompleteSpace E] {A : E ≃L[𝕜] E} {c : 𝕜}
    (hA : ∀ x, A x = c • x) (x : E) : A.adjointEquiv x = starRingEnd 𝕜 c • x := by
  refine ext_inner_right 𝕜 fun y ↦ ?_
  rw [adjointEquiv_apply, ContinuousLinearMap.adjoint_inner_left, coe_coe, hA, inner_smul_right,
    inner_smul_left, RCLike.conj_conj]

/-- The adjoint equivalence depends continuously on the operator: if `A x` depends continuously on
`x` as a continuous linear map, then so does its adjoint. -/
theorem continuous_adjointEquiv [CompleteSpace E] [CompleteSpace F] {X : Type*}
    [TopologicalSpace X] {A : X → E ≃L[𝕜] F} (hA : Continuous fun x ↦ (A x : E →L[𝕜] F)) :
    Continuous fun x ↦ ((A x).adjointEquiv : F →L[𝕜] E) := by
  simp_rw [coe_adjointEquiv]
  exact hA.clm_adjoint

/-- The adjoint equivalence has the same operator norm as the equivalence. -/
@[simp]
theorem norm_adjointEquiv [CompleteSpace E] [CompleteSpace F] (A : E ≃L[𝕜] F) :
    ‖(A.adjointEquiv : F →L[𝕜] E)‖ = ‖(A : E →L[𝕜] F)‖ := by
  rw [coe_adjointEquiv, LinearIsometryEquiv.norm_map]

/-- The adjoint equivalence of `A` is bounded below by the reciprocal of the norm of `A⁻¹`:
`‖ξ‖ ≤ ‖A⁻¹‖ ‖Aᵀ ξ‖`, since `(Aᵀ)⁻¹ = (A⁻¹)ᵀ` has the norm of `A⁻¹`. -/
theorem norm_le_norm_symm_mul_norm_adjointEquiv [CompleteSpace E] [CompleteSpace F]
    (A : E ≃L[𝕜] F) (ξ : F) : ‖ξ‖ ≤ ‖(A.symm : F →L[𝕜] E)‖ * ‖A.adjointEquiv ξ‖ := by
  simpa only [coe_nnNorm, adjointEquiv_symm, norm_adjointEquiv] using
    A.adjointEquiv.antilipschitzWith.le_mul_norm (map_zero _) ξ

/-- If `‖e⁻¹ x‖ ≤ ‖x‖ / √λ` for all `x`, then conjugating by `e` loses at most a factor `λ` in
operator norm: `‖M‖ ≤ λ⁻¹ ‖e† ∘ M ∘ e‖`. -/
theorem norm_le_inv_mul_norm_adjoint_comp_comp [CompleteSpace E] [CompleteSpace F]
    (e : E ≃L[𝕜] F) {lam : ℝ} (he : ∀ x, ‖e.symm x‖ ≤ (√lam)⁻¹ * ‖x‖)
    (M : F →L[𝕜] F) :
    ‖M‖ ≤ lam⁻¹ * ‖(e : E →L[𝕜] F)† ∘L M ∘L (e : E →L[𝕜] F)‖ := by
  have hK : ‖(e.symm : F →L[𝕜] E)‖ ≤ (√lam)⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) he
  -- `M = (e⁻¹)† ∘ (e† ∘ M ∘ e) ∘ e⁻¹`
  have hM : M = (e.symm : F →L[𝕜] E)† ∘L
      ((e : E →L[𝕜] F)† ∘L M ∘L (e : E →L[𝕜] F)) ∘L (e.symm : F →L[𝕜] E) := by
    ext x
    refine ext_inner_right 𝕜 fun z => ?_
    simp
  set N := (e : E →L[𝕜] F)† ∘L M ∘L (e : E →L[𝕜] F)
  have hMN : ‖M‖ ≤ (√lam)⁻¹ * (‖N‖ * (√lam)⁻¹) :=
    calc ‖M‖ = ‖(e.symm : F →L[𝕜] E)† ∘L N ∘L (e.symm : F →L[𝕜] E)‖ := by rw [← hM]
      _ ≤ ‖(e.symm : F →L[𝕜] E)†‖ * (‖N‖ * ‖(e.symm : F →L[𝕜] E)‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ (√lam)⁻¹ * (‖N‖ * (√lam)⁻¹) := by
          rw [LinearIsometryEquiv.norm_map]
          gcongr
  rcases lt_or_ge 0 lam with hlam | hlam
  · rwa [mul_comm ‖N‖, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hlam.le] at hMN
  · -- If `lam ≤ 0` then `√lam = 0`, so `M = 0` and hence `N = 0`.
    rw [Real.sqrt_eq_zero_of_nonpos hlam, inv_zero, zero_mul] at hMN
    have hM0 : M = 0 := norm_le_zero_iff.mp hMN
    simp [N, hM0]

end ContinuousLinearEquiv

namespace ContinuousLinearMap

variable [CompleteSpace E] [CompleteSpace F]

/-- The adjoint of an invertible operator between Hilbert spaces is invertible. -/
theorem IsInvertible.adjoint {A : E →L[𝕜] F} (hA : A.IsInvertible) : (adjoint A).IsInvertible := by
  obtain ⟨e, rfl⟩ := hA
  exact ⟨e.adjointEquiv, by ext; simp⟩

/-- An operator between Hilbert spaces is invertible exactly when its adjoint is. -/
@[simp]
theorem isInvertible_adjoint_iff {A : E →L[𝕜] F} : (adjoint A).IsInvertible ↔ A.IsInvertible :=
  ⟨fun h ↦ adjoint_adjoint A ▸ h.adjoint, IsInvertible.adjoint⟩

/-- **Adjoints of intertwined operators.** If unitary operators `S₀` and `S₁` carry `A` to `A'`,
`A' ∘ S₀ = S₁ ∘ A`, then they carry the adjoints in the reverse direction:
`A'† ∘ S₁ = S₀ ∘ A†`. -/
theorem adjoint_comp_eq_comp_adjoint_of_mem_unitary {A A' : E →L[𝕜] F} {S₀ : E →L[𝕜] E}
    {S₁ : F →L[𝕜] F} (hS₀ : S₀ ∈ unitary (E →L[𝕜] E)) (hS₁ : S₁ ∈ unitary (F →L[𝕜] F))
    (h : A' ∘L S₀ = S₁ ∘L A) : adjoint A' ∘L S₁ = S₀ ∘L adjoint A := by
  have hS₀' : S₀ ∘L adjoint S₀ = 1 := by
    simpa only [star_eq_adjoint, mul_def] using Unitary.mul_star_self_of_mem hS₀
  have hS₁' : adjoint S₁ ∘L S₁ = 1 := by
    simpa only [star_eq_adjoint, mul_def] using Unitary.star_mul_self_of_mem hS₁
  have hA' : A' = S₁ ∘L A ∘L adjoint S₀ := by
    rw [← comp_assoc, ← h, comp_assoc, hS₀', one_def, comp_id]
  rw [hA', adjoint_comp, adjoint_comp, adjoint_adjoint, comp_assoc, comp_assoc, hS₁', one_def,
    comp_id]

/-- **Adjoints of intertwiners.** If `S` intertwines two star-preserving maps into bounded
operators, `S π(b) = π'(b) S`, then its adjoint intertwines them in the other direction:
`S† π'(b) = π(b) S†`. -/
theorem adjoint_comp_eq_comp_adjoint {B G G' : Type*} [Star B]
    [FunLike G B (E →L[𝕜] E)] [StarHomClass G B (E →L[𝕜] E)]
    [FunLike G' B (F →L[𝕜] F)] [StarHomClass G' B (F →L[𝕜] F)]
    {π : G} {π' : G'} {S : E →L[𝕜] F} (hS : ∀ b, S.comp (π b) = (π' b).comp S) (b : B) :
    (adjoint S).comp (π' b) = (π b).comp (adjoint S) := by
  have h := congr(adjoint $(hS (star b)))
  simpa only [adjoint_comp, map_star, star_eq_adjoint, adjoint_adjoint] using h.symm

/-- The Hilbert-space adjoint of a finite-rank bounded operator has finite rank. -/
theorem _root_.LinearMap.HasFiniteRange.adjoint {A : E →L[𝕜] F}
    (hA : (A : E →ₗ[𝕜] F).HasFiniteRange) :
    ((ContinuousLinearMap.adjoint A : F →L[𝕜] E) : F →ₗ[𝕜] E).HasFiniteRange := by
  let W : Submodule 𝕜 F := LinearMap.range (A : E →ₗ[𝕜] F)
  have : FiniteDimensional 𝕜 W := .of_fg hA
  have hfac : A = W.subtypeL ∘L A.rangeRestrict :=
    (ContinuousLinearMap.subtypeL_comp_codRestrict A W (LinearMap.mem_range_self _)).symm
  rw [hfac, ContinuousLinearMap.adjoint_comp]
  exact LinearMap.HasFiniteRange.of_finite_dom.comp_right _

/-- A bounded operator between Hilbert spaces has finite rank if and only if its adjoint does. -/
@[simp]
theorem hasFiniteRange_adjoint_iff {A : E →L[𝕜] F} :
    ((adjoint A : F →L[𝕜] E) : F →ₗ[𝕜] E).HasFiniteRange ↔ (A : E →ₗ[𝕜] F).HasFiniteRange :=
  ⟨fun h ↦ adjoint_adjoint A ▸ h.adjoint, LinearMap.HasFiniteRange.adjoint⟩

omit [CompleteSpace F] in
/-- On a Hilbert space, the star (adjoint) of a finite-rank bounded operator has finite rank. -/
theorem _root_.LinearMap.HasFiniteRange.star {A : E →L[𝕜] E}
    (hA : (A : E →ₗ[𝕜] E).HasFiniteRange) :
    ((star A : E →L[𝕜] E) : E →ₗ[𝕜] E).HasFiniteRange := by
  rw [star_eq_adjoint]
  exact hA.adjoint

omit [CompleteSpace F] in
/-- On a Hilbert space, a bounded operator has finite rank if and only if its star does. -/
@[simp]
theorem hasFiniteRange_star_iff {A : E →L[𝕜] E} :
    ((star A : E →L[𝕜] E) : E →ₗ[𝕜] E).HasFiniteRange ↔ (A : E →ₗ[𝕜] E).HasFiniteRange := by
  rw [star_eq_adjoint, hasFiniteRange_adjoint_iff]

omit [CompleteSpace F] in
variable (𝕜 E) in
/-- The nonunital star subalgebra of finite-rank bounded operators on a Hilbert space `E`. -/
def finiteRankOperators : NonUnitalStarSubalgebra 𝕜 (E →L[𝕜] E) where
  __ := finiteRange 𝕜 E E
  mul_mem' hA _ := (mem_finiteRange_iff_hasFiniteRange ..).mpr
    (((mem_finiteRange_iff_hasFiniteRange ..).mp hA).comp_right _)
  star_mem' hA := (mem_finiteRange_iff_hasFiniteRange ..).mpr
    (((mem_finiteRange_iff_hasFiniteRange ..).mp hA).star)

omit [CompleteSpace F] in
/-- The underlying submodule of the finite-rank star algebra is the finite-range submodule. -/
@[simp]
theorem toSubmodule_finiteRankOperators :
    (finiteRankOperators 𝕜 E).toNonUnitalSubalgebra.toSubmodule = finiteRange 𝕜 E E := (rfl)

omit [CompleteSpace F] in
/-- A bounded operator belongs to `ContinuousLinearMap.finiteRankOperators 𝕜 E` if and only if
its underlying linear map has finite rank. -/
@[simp]
theorem mem_finiteRankOperators {T : E →L[𝕜] E} :
    T ∈ finiteRankOperators 𝕜 E ↔ (T : E →ₗ[𝕜] E).HasFiniteRange :=
  mem_finiteRange_iff_hasFiniteRange ..

end ContinuousLinearMap

/-! ### Operator corners -/

noncomputable section OperatorCorners

namespace LinearIsometry

open ContinuousLinearMap

variable [CompleteSpace E] [CompleteSpace F]

/-- The adjoint of a linear isometry is a contraction. -/
theorem norm_adjoint_toContinuousLinearMap_le (e : E →ₗᵢ[𝕜] F) :
    ‖e.toContinuousLinearMap.adjoint‖ ≤ 1 :=
  (adjoint.norm_map _).trans_le e.norm_toContinuousLinearMap_le

/-- Extend an operator along an isometric inclusion by zero on the orthogonal complement.
This is an isometric embedding of operator spaces, preserving composition and adjoints.
Its image is the corner supported on the range of the inclusion. -/
def cornerEmbedding (e : E →ₗᵢ[𝕜] F) : (E →L[𝕜] E) →ₗᵢ[𝕜] (F →L[𝕜] F) where
  toLinearMap :=
    { toFun := fun T ↦ T.compression e.toContinuousLinearMap.adjoint
      map_add' := fun T S ↦ compression_add T _ S
      map_smul' := fun c T ↦ compression_smul T _ c }
  norm_map' T := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, compression_def, adjoint_adjoint]
    rw [e.norm_toContinuousLinearMap_comp,
      ← adjoint.norm_map (T ∘L e.toContinuousLinearMap.adjoint), adjoint_comp,
      adjoint_adjoint, e.norm_toContinuousLinearMap_comp, adjoint.norm_map]

/-- Extension by zero is compression along the adjoint of the inclusion. -/
theorem cornerEmbedding_apply (e : E →ₗᵢ[𝕜] F) (T : E →L[𝕜] E) :
    e.cornerEmbedding T = T.compression e.toContinuousLinearMap.adjoint :=
  (rfl)

/-- Evaluation of the extension by zero. -/
@[simp]
theorem cornerEmbedding_apply_apply (e : E →ₗᵢ[𝕜] F) (T : E →L[𝕜] E) (x : F) :
    e.cornerEmbedding T x = e (T (e.toContinuousLinearMap.adjoint x)) := by
  simp only [cornerEmbedding_apply, compression_apply, adjoint_adjoint,
    coe_toContinuousLinearMap]

/-- Compression to the included space is a left inverse of extension by zero. -/
@[simp]
theorem compression_cornerEmbedding (e : E →ₗᵢ[𝕜] F) (T : E →L[𝕜] E) :
    (e.cornerEmbedding T).compression e.toContinuousLinearMap = T := by
  rw [cornerEmbedding_apply, ← compression_comp, e.adjoint_comp_self,
    ContinuousLinearMap.one_def, compression_id]

/-- Extension by zero commutes with adjoints. -/
@[simp]
theorem adjoint_cornerEmbedding (e : E →ₗᵢ[𝕜] F) (T : E →L[𝕜] E) :
    (e.cornerEmbedding T).adjoint = e.cornerEmbedding T.adjoint := by
  simp only [cornerEmbedding_apply, adjoint_compression]

/-- Extension by zero preserves the star operation on the operator algebra. -/
@[simp]
theorem cornerEmbedding_star (e : E →ₗᵢ[𝕜] F) (T : E →L[𝕜] E) :
    e.cornerEmbedding (star T) = star (e.cornerEmbedding T) := by
  simp only [ContinuousLinearMap.star_eq_adjoint, adjoint_cornerEmbedding]

/-- Extension by zero preserves composition. -/
@[simp]
theorem cornerEmbedding_comp (e : E →ₗᵢ[𝕜] F) (T S : E →L[𝕜] E) :
    e.cornerEmbedding (T ∘L S) = e.cornerEmbedding T ∘L e.cornerEmbedding S := by
  ext x
  have he (y : E) : e.toContinuousLinearMap.adjoint (e y) = y :=
    DFunLike.congr_fun e.adjoint_comp_self y
  simp [cornerEmbedding_apply_apply, he]

/-- Extension by zero preserves multiplication in the operator algebra. -/
@[simp]
theorem cornerEmbedding_mul (e : E →ₗᵢ[𝕜] F) (T S : E →L[𝕜] E) :
    e.cornerEmbedding (T * S) = e.cornerEmbedding T * e.cornerEmbedding S := by
  simp only [ContinuousLinearMap.mul_def, cornerEmbedding_comp]

/-- Extension by zero as a non-unital star homomorphism of operator algebras. -/
def cornerNonUnitalStarAlgHom (e : E →ₗᵢ[𝕜] F) : (E →L[𝕜] E) →⋆ₙₐ[𝕜] (F →L[𝕜] F) where
  toFun := e.cornerEmbedding
  map_zero' := map_zero _
  map_add' := map_add _
  map_smul' := map_smul _
  map_mul' := e.cornerEmbedding_mul
  map_star' := e.cornerEmbedding_star

/-- The bundled star homomorphism evaluates as extension by zero. -/
@[simp]
theorem cornerNonUnitalStarAlgHom_apply (e : E →ₗᵢ[𝕜] F) (T : E →L[𝕜] E) :
    e.cornerNonUnitalStarAlgHom T = e.cornerEmbedding T :=
  (rfl)

/-- The identity extends to the orthogonal projection onto the included space, not in general
 to the ambient identity. -/
@[simp]
theorem cornerEmbedding_id (e : E →ₗᵢ[𝕜] F) :
    e.cornerEmbedding (ContinuousLinearMap.id 𝕜 E) =
      e.toContinuousLinearMap ∘L e.toContinuousLinearMap.adjoint := by
  simp [cornerEmbedding_apply, compression_def]

/-- The unit extends to the orthogonal projection onto the included space. -/
@[simp]
theorem cornerEmbedding_one (e : E →ₗᵢ[𝕜] F) :
    e.cornerEmbedding 1 = e.toContinuousLinearMap ∘L e.toContinuousLinearMap.adjoint := by
  simp only [ContinuousLinearMap.one_def, cornerEmbedding_id]

/-- Compressing and extending an ambient operator gives its two-sided corner compression. -/
theorem cornerEmbedding_compression (e : E →ₗᵢ[𝕜] F) (T : F →L[𝕜] F) :
    e.cornerEmbedding (T.compression e.toContinuousLinearMap) =
      T.compression (e.toContinuousLinearMap ∘L e.toContinuousLinearMap.adjoint) := by
  rw [cornerEmbedding_apply, ← compression_comp]

/-- An operator is an extension by zero exactly when it is supported on the inclusion's
orthogonal corner. This characterizes the image without choosing a preimage. -/
theorem mem_range_cornerEmbedding_iff (e : E →ₗᵢ[𝕜] F) (T : F →L[𝕜] F) :
    T ∈ Set.range e.cornerEmbedding ↔
      T.compression (e.toContinuousLinearMap ∘L e.toContinuousLinearMap.adjoint) = T := by
  constructor
  · rintro ⟨S, rfl⟩
    rw [← cornerEmbedding_compression, compression_cornerEmbedding]
  · intro h
    exact ⟨T.compression e.toContinuousLinearMap, (e.cornerEmbedding_compression T).trans h⟩

end LinearIsometry

end OperatorCorners

namespace Unitary

/-- Unitary operators on a Hilbert space act by isometries. -/
instance instIsIsometricSMul [CompleteSpace E] : IsIsometricSMul (unitary (E →L[𝕜] E)) E where
  isometry_smul u := (Unitary.linearIsometryEquiv u).isometry

/-- The inverse of a unitary operator on a Hilbert space undoes it on vectors. -/
@[simp]
theorem inv_apply_apply [CompleteSpace E] (u : unitary (E →L[𝕜] E)) (v : E) :
    ((u⁻¹ : unitary (E →L[𝕜] E)) : E →L[𝕜] E) ((u : E →L[𝕜] E) v) = v :=
  congrArg (fun w : unitary (E →L[𝕜] E) ↦ (w : E →L[𝕜] E) v) (inv_mul_cancel u)

/-- A unitary operator on a Hilbert space undoes its inverse on vectors. -/
@[simp]
theorem apply_inv_apply [CompleteSpace E] (u : unitary (E →L[𝕜] E)) (v : E) :
    (u : E →L[𝕜] E) (((u⁻¹ : unitary (E →L[𝕜] E)) : E →L[𝕜] E) v) = v :=
  congrArg (fun w : unitary (E →L[𝕜] E) ↦ (w : E →L[𝕜] E) v) (mul_inv_cancel u)

/-- A unitary operator carrying a family `e` to a family `e'` has inverse carrying `e'` back to
`e`. -/
theorem inv_apply_eq_of_forall_apply_eq [CompleteSpace E] {ι : Type*} {e e' : ι → E}
    {g : unitary (E →L[𝕜] E)} (hg : ∀ i, (g : E →L[𝕜] E) (e i) = e' i) (i : ι) :
    ((g⁻¹ : unitary (E →L[𝕜] E)) : E →L[𝕜] E) (e' i) = e i := by
  rw [← hg, inv_apply_apply]

open scoped InnerProductSpace in
/-- Conjugating a unitary operator `h` by a unitary operator `g` transports inner products:
`⟪x, g⁻¹ h g y⟫ = ⟪g x, h (g y)⟫`. -/
theorem inner_inv_mul_mul_apply [CompleteSpace E] (g h : unitary (E →L[𝕜] E)) (x y : E) :
    ⟪x, ((g⁻¹ * h * g : unitary (E →L[𝕜] E)) : E →L[𝕜] E) y⟫_𝕜 =
      ⟪(g : E →L[𝕜] E) x, (h : E →L[𝕜] E) ((g : E →L[𝕜] E) y)⟫_𝕜 := by
  rw [← Unitary.inner_map_map g]
  simp

end Unitary

namespace LinearIsometryEquiv

/-- Conjugation `T ↦ e ∘ T ∘ e⁻¹` by an isometric isomorphism of Hilbert spaces commutes with
adjoints. -/
@[simp]
theorem adjoint_conjContinuousAlgEquiv [CompleteSpace E] [CompleteSpace F] (e : E ≃ₗᵢ[𝕜] F)
    (T : E →L[𝕜] E) :
    ContinuousLinearMap.adjoint (e.toContinuousLinearEquiv.conjContinuousAlgEquiv T) =
      e.toContinuousLinearEquiv.conjContinuousAlgEquiv (ContinuousLinearMap.adjoint T) :=
  -- Mathlib's star algebra equivalence `e.conjStarAlgEquiv` is defined as this conjugation
  -- together with its compatibility with `star = adjoint`, so `map_star` is the statement.
  (map_star e.conjStarAlgEquiv T).symm

/-- The adjoint of the inverse of an isometric isomorphism of Hilbert spaces, viewed as a
continuous linear equivalence, is the isomorphism itself: its transpose inverse `(e⁻¹)ᵀ` is `e`.

Mathlib's `LinearIsometryEquiv.adjoint_eq_symm` states this for `e.symm`, whose coercion is
rewritten by `simp` to that of `e.toContinuousLinearEquiv.symm`, so `simp` cannot apply it here. -/
@[simp]
theorem adjoint_toContinuousLinearEquiv_symm [CompleteSpace E] [CompleteSpace F]
    (e : E ≃ₗᵢ[𝕜] F) :
    ContinuousLinearMap.adjoint (e.toContinuousLinearEquiv.symm : F →L[𝕜] E) = e := by
  rw [← toContinuousLinearEquiv_symm]
  exact e.symm.adjoint_eq_symm

end LinearIsometryEquiv

variable [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]

namespace LinearIsometry

/-- The adjoint of a linear isometry sends each image vector back to its preimage. -/
@[simp]
theorem adjoint_apply_apply (f : E →ₗᵢ[𝕜] F) (x : E) :
    LinearMap.adjoint f.toLinearMap (f x) = x :=
  LinearMap.congr_fun (adjoint_comp_self' f) x

/-- A linear isometry of a finite-dimensional space to itself is surjective, so its adjoint is
also a right inverse. -/
@[simp]
theorem apply_adjoint_apply (f : E →ₗᵢ[𝕜] E) (x : E) :
    f (LinearMap.adjoint f.toLinearMap x) = x := by
  obtain ⟨y, rfl⟩ := LinearMap.surjective_of_injective (f := f.toLinearMap) f.injective x
  rw [coe_toLinearMap, adjoint_apply_apply]

end LinearIsometry

namespace LinearIsometryEquiv

/-- The adjoint of an isometric isomorphism, viewed as a linear map, is its inverse.

Mathlib's `LinearIsometryEquiv.adjoint_toLinearMap_eq_symm` states this for `e.toLinearMap`. The
coercion `(e : E →ₗ[𝕜] F)` instead factors through `e.toContinuousLinearEquiv`, so neither `rw`
nor `simp` can apply that lemma to it. -/
@[simp]
theorem adjoint_coe_eq_symm (e : E ≃ₗᵢ[𝕜] F) :
    LinearMap.adjoint (e : E →ₗ[𝕜] F) = (e.symm : F →ₗ[𝕜] E) :=
  ((LinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ by simpa using e.symm.inner_map_map x (e y)).symm

end LinearIsometryEquiv

namespace WithLp

/-- The adjoint of the first coordinate projection of an `L²` product is the inclusion
`x ↦ (x, 0)` of the first factor. -/
theorem adjoint_fstₗ :
    LinearMap.adjoint (WithLp.fstₗ 2 𝕜 E F) =
      (WithLp.linearEquiv 2 𝕜 (E × F)).symm.toLinearMap ∘ₗ LinearMap.inl 𝕜 E F := by
  refine ((LinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ ?_).symm
  simp [WithLp.prod_inner_apply]

/-- The adjoint of the second coordinate projection of an `L²` product is the inclusion
`y ↦ (0, y)` of the second factor. -/
theorem adjoint_sndₗ :
    LinearMap.adjoint (WithLp.sndₗ 2 𝕜 E F) =
      (WithLp.linearEquiv 2 𝕜 (E × F)).symm.toLinearMap ∘ₗ LinearMap.inr 𝕜 E F := by
  refine ((LinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ ?_).symm
  simp [WithLp.prod_inner_apply]

end WithLp

namespace LinearMap

open scoped InnerProductSpace in
/-- Pairing a fixed vector `a` with `X β` agrees with pairing `c` with `β` for every `β`
precisely when `c` is the adjoint image of `a`. -/
theorem forall_inner_apply_eq_iff_eq_adjoint_apply (X : E →ₗ[𝕜] F) (a : F) (c : E) :
    (∀ β : E, ⟪a, X β⟫_𝕜 = ⟪c, β⟫_𝕜) ↔ c = X.adjoint a := by
  simp only [← X.adjoint_inner_left, ← ext_iff_inner_right 𝕜]
  exact eq_comm

open scoped InnerProductSpace in
/-- A coefficient lies in the adjoint range precisely when its functional can be represented
by an inner product against the image of the original map. -/
theorem mem_range_adjoint_iff_exists_inner_apply_eq (X : E →ₗ[𝕜] F) (c : E) :
    c ∈ X.adjoint.range ↔ ∃ a : F, ∀ β : E, ⟪a, X β⟫_𝕜 = ⟪c, β⟫_𝕜 := by
  simp only [LinearMap.mem_range, X.forall_inner_apply_eq_iff_eq_adjoint_apply]
  exact exists_congr fun _ ↦ eq_comm

/-- The adjoint of a linear map is surjective precisely when the map is injective. -/
theorem surjective_adjoint_iff_injective (X : E →ₗ[𝕜] F) :
    Function.Surjective X.adjoint ↔ Function.Injective X := by
  rw [← LinearMap.range_eq_top, ← X.orthogonal_ker, Submodule.orthogonal_eq_top_iff,
    LinearMap.ker_eq_bot]

omit [FiniteDimensional 𝕜 F] in
/-- The orthogonal complement of the kernel of a surjective linear map has the dimension of the
codomain. -/
theorem finrank_orthogonal_ker_of_surjective (f : E →ₗ[𝕜] F) (hf : Function.Surjective f) :
    Module.finrank 𝕜 (ker f)ᗮ = Module.finrank 𝕜 F := by
  have := Module.Finite.of_surjective f hf
  rw [orthogonal_ker, finrank_range_adjoint, range_eq_top.mpr hf, finrank_top]

/-- The determinant of the adjoint of an endomorphism is the conjugate of its determinant. -/
@[simp]
theorem det_adjoint (f : E →ₗ[𝕜] E) : (adjoint f).det = star f.det := by
  let b := stdOrthonormalBasis 𝕜 E
  rw [← det_toMatrix b.toBasis, ← det_toMatrix b.toBasis, toMatrix_adjoint b b,
    Matrix.det_conjTranspose]

omit [FiniteDimensional 𝕜 E] in
/-- The determinant of the adjoint of a continuous endomorphism is the conjugate of its
determinant. If `E` is infinite-dimensional, both determinants are `1` by convention. -/
@[simp]
theorem _root_.ContinuousLinearMap.det_adjoint [CompleteSpace E] (A : E →L[𝕜] E) :
    (ContinuousLinearMap.adjoint A).det = star A.det := by
  -- In infinite dimensions both determinants are `1`.
  by_cases hE : FiniteDimensional 𝕜 E
  · rw [ContinuousLinearMap.det, ContinuousLinearMap.det,
      ← ContinuousLinearMap.adjoint_toLinearMap, LinearMap.det_adjoint]
  · simp [ContinuousLinearMap.det, det_eq_one_of_not_module_finite hE]

/-- If `‖C x‖ ≤ c * ‖x‖` for every `x` and `0 ≤ c`, then also `‖C† y‖ ≤ c * ‖y‖` for every `y`. -/
theorem norm_adjoint_apply_le {C : E →ₗ[𝕜] F} {c : ℝ} (hc : 0 ≤ c)
    (hC : ∀ x, ‖C x‖ ≤ c * ‖x‖) (y : F) : ‖adjoint C y‖ ≤ c * ‖y‖ := by
  have := FiniteDimensional.completeSpace 𝕜 E
  have := FiniteDimensional.completeSpace 𝕜 F
  -- The continuous adjoint is an isometry for the operator norm.
  calc ‖adjoint C y‖ = ‖ContinuousLinearMap.adjoint C.toContinuousLinearMap y‖ := by
        rw [← adjoint_toContinuousLinearMap, coe_toContinuousLinearMap']
    _ ≤ c * ‖y‖ := ContinuousLinearMap.le_of_opNorm_le _ (by
        rw [LinearIsometryEquiv.norm_map]
        exact C.toContinuousLinearMap.opNorm_le_bound hc hC) y

/-- If a linear map `A` vanishes on `Tᗮ`, then the adjoint of `A` takes values in `T`. -/
theorem adjoint_apply_mem_of_forall_mem_orthogonal {A : E →ₗ[𝕜] F} {T : Submodule 𝕜 E}
    (hA : ∀ x ∈ Tᗮ, A x = 0) (y : F) : adjoint A y ∈ T :=
  T.orthogonal_orthogonal ▸ Submodule.orthogonal_le (fun x hx ↦ hA x hx)
    (A.orthogonal_ker ▸ mem_range_self _ y)

/-- If `X† Y = 0` and the ranges of `S` and `T` sit inside those of `X` and `Y`, then
`S† T = 0`. -/
theorem adjoint_comp_eq_zero_of_range_le {E₁ E₂ E₃ E₄ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [FiniteDimensional 𝕜 E₁]
    [AddCommMonoid E₂] [Module 𝕜 E₂]
    [NormedAddCommGroup E₃] [InnerProductSpace 𝕜 E₃] [FiniteDimensional 𝕜 E₃]
    [AddCommMonoid E₄] [Module 𝕜 E₄]
    {X : E₁ →ₗ[𝕜] F} {Y : E₂ →ₗ[𝕜] F} {S : E₃ →ₗ[𝕜] F} {T : E₄ →ₗ[𝕜] F}
    (h : adjoint X ∘ₗ Y = 0) (hS : range S ≤ range X) (hT : range T ≤ range Y) :
    adjoint S ∘ₗ T = 0 := by
  rw [← range_le_ker_iff, ← orthogonal_range] at h ⊢
  exact hT.trans (h.trans (Submodule.orthogonal_le hS))

/-- If `X Y† = 0` and the ranges of `S†` and `T†` sit inside those of `X†` and `Y†`, then
`S T† = 0`. -/
theorem comp_adjoint_eq_zero_of_range_adjoint_le {F₁ F₂ F₃ F₄ : Type*}
    [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂] [FiniteDimensional 𝕜 F₂]
    [NormedAddCommGroup F₃] [InnerProductSpace 𝕜 F₃] [FiniteDimensional 𝕜 F₃]
    [NormedAddCommGroup F₄] [InnerProductSpace 𝕜 F₄] [FiniteDimensional 𝕜 F₄]
    {X : E →ₗ[𝕜] F₁} {Y : E →ₗ[𝕜] F₂} {S : E →ₗ[𝕜] F₃} {T : E →ₗ[𝕜] F₄}
    (h : X ∘ₗ adjoint Y = 0) (hS : range (adjoint S) ≤ range (adjoint X))
    (hT : range (adjoint T) ≤ range (adjoint Y)) :
    S ∘ₗ adjoint T = 0 := by
  have h' : adjoint (adjoint X) ∘ₗ adjoint Y = 0 := by rwa [adjoint_adjoint]
  have hres : adjoint (adjoint S) ∘ₗ adjoint T = 0 :=
    adjoint_comp_eq_zero_of_range_le h' hS hT
  rwa [adjoint_adjoint] at hres

/-- `X† Y = 0` if and only if `Y† X = 0`. -/
theorem adjoint_comp_eq_zero_comm {E' : Type*}
    [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [FiniteDimensional 𝕜 E']
    {X : E →ₗ[𝕜] F} {Y : E' →ₗ[𝕜] F} :
    adjoint X ∘ₗ Y = 0 ↔ adjoint Y ∘ₗ X = 0 := by
  rw [← (adjoint (𝕜 := 𝕜) (E := E') (F := E)).map_eq_zero_iff, adjoint_comp, adjoint_adjoint]

/-- `X Y† = 0` if and only if `Y X† = 0`. -/
theorem comp_adjoint_eq_zero_comm {F' : Type*}
    [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [FiniteDimensional 𝕜 F']
    {X : E →ₗ[𝕜] F} {Y : E →ₗ[𝕜] F'} :
    X ∘ₗ adjoint Y = 0 ↔ Y ∘ₗ adjoint X = 0 := by
  have h := adjoint_comp_eq_zero_comm (X := adjoint X) (Y := adjoint Y)
  rwa [adjoint_adjoint, adjoint_adjoint] at h

/-- Passing a finite-dimensional operator to continuous linear maps preserves its adjoint. -/
theorem toContinuousLinearMap_star {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [CompleteSpace E]
    (T : E →ₗ[𝕜] E) :
    (star T).toContinuousLinearMap = star T.toContinuousLinearMap := by
  rw [LinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
    LinearMap.adjoint_toContinuousLinearMap]

/-- Forgetting the continuity of an operator on a finite-dimensional space preserves its adjoint. -/
@[simp, norm_cast]
theorem _root_.ContinuousLinearMap.toLinearMap_star {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [CompleteSpace E]
    (T : E →L[𝕜] E) : ((star T : E →L[𝕜] E) : E →ₗ[𝕜] E) = star (T : E →ₗ[𝕜] E) := by
  rw [LinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_toLinearMap,
    ContinuousLinearMap.star_eq_adjoint]

open scoped InnerProductSpace in
/-- The difference `T - T†` of an endomorphism and its adjoint is skew-symmetric. -/
theorem inner_sub_adjoint_apply (T : E →ₗ[𝕜] E) (x y : E) :
    ⟪(T - adjoint T) x, y⟫_𝕜 = -⟪x, (T - adjoint T) y⟫_𝕜 := by
  simp only [LinearMap.sub_apply, inner_sub_left, inner_sub_right, adjoint_inner_left,
    adjoint_inner_right]
  ring

/-- The symmetric part `(A + A†) / 2` of an operator `A` is symmetric. -/
theorem _root_.ContinuousLinearMap.isSymmetric_two_inv_smul_add_adjoint {𝕜 V : Type*}
    [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
    (A : V →L[𝕜] V) : (((2⁻¹ : 𝕜) • (A + A.adjoint) : V →L[𝕜] V) : V →ₗ[𝕜] V).IsSymmetric :=
  fun x y => by
    simp only [ContinuousLinearMap.coe_coe, _root_.smul_apply, _root_.add_apply,
      inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right, map_inv₀,
      map_ofNat]
    ring

open scoped InnerProductSpace in
/-- The symmetric part `(A + A†) / 2` of an operator `A` has the same real quadratic form
`re ⟪A ξ, ξ⟫` as `A`. -/
theorem _root_.ContinuousLinearMap.re_inner_two_inv_smul_add_adjoint_apply {𝕜 V : Type*}
    [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
    (A : V →L[𝕜] V) (ξ : V) :
    RCLike.re ⟪((2⁻¹ : 𝕜) • (A + A.adjoint)) ξ, ξ⟫_𝕜 = RCLike.re ⟪A ξ, ξ⟫_𝕜 := by
  simp [inner_add_left, inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
    inner_re_symm ξ (A ξ), RCLike.normSq_apply]
  ring

/-- A finite-dimensional linear operator remains normal when regarded as continuous. -/
instance isStarNormal_toContinuousLinearMap {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [CompleteSpace E]
    (T : E →ₗ[𝕜] E) [IsStarNormal T] :
    IsStarNormal T.toContinuousLinearMap where
  star_comm_self := by
    rw [← toContinuousLinearMap_star]
    -- The endomorphism algebra equivalence is the multiplicative version of this conversion.
    exact (star_comm_self (x := T)).map (Module.End.toContinuousLinearMap (𝕜 := 𝕜) E)

end LinearMap

section NormalKernels

open scoped InnerProductSpace

namespace LinearMap

/-- For a family of normal operators on a finite-dimensional inner product space, the
orthogonal complement of the joint kernel is the sum of their ranges. -/
theorem orthogonal_iInf_ker_eq_iSup_range_of_isStarNormal {𝕜 E ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {A : ι → E →ₗ[𝕜] E} (hA : ∀ i, IsStarNormal (A i)) :
    (⨅ i, (A i).ker)ᗮ = ⨆ i, (A i).range := by
  have := FiniteDimensional.completeSpace 𝕜 E
  have hker (i : ι) : (A i).toContinuousLinearMap.adjoint.ker = (A i).ker := by
    have : IsStarNormal (A i) := hA i
    simpa only [coe_toContinuousLinearMap] using
      (ContinuousLinearMap.IsStarNormal.ker_adjoint_eq_ker
        (T := (A i).toContinuousLinearMap) inferInstance)
  have hjoint := ContinuousLinearMap.orthogonal_iInf_ker_eq_closure_iSup_range_adjoint
    (fun i ↦ (A i).toContinuousLinearMap.adjoint)
  have hclosed : (⨆ i, (A i).range : Submodule 𝕜 E).topologicalClosure = ⨆ i, (A i).range :=
    (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq
  simpa only [hker, ContinuousLinearMap.adjoint_adjoint, coe_toContinuousLinearMap, hclosed]
    using hjoint

variable {𝕜 𝕝 E F ι : Type*} [RCLike 𝕜] [RCLike 𝕝]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕝 F] [FiniteDimensional 𝕝 F]
  {σ : 𝕜 →+* 𝕝}
  (f : E →ₛₗ[σ] F) {A : ι → E →ₗ[𝕜] E} {B : ι → F →ₗ[𝕝] F}

/-- A semilinear map intertwining two families of normal operators sends the orthogonal
complement of the source joint kernel into the orthogonal complement of the target joint kernel. -/
theorem orthogonal_iInf_ker_le_comap_of_isStarNormal
    (hA : ∀ i, IsStarNormal (A i)) (hB : ∀ i, IsStarNormal (B i))
    (hintertwine : ∀ i x, f (A i x) = B i (f x)) :
    (⨅ i, (A i).ker)ᗮ ≤ ((⨅ i, (B i).ker)ᗮ).comap f := by
  rw [orthogonal_iInf_ker_eq_iSup_range_of_isStarNormal hA,
    orthogonal_iInf_ker_eq_iSup_range_of_isStarNormal hB]
  refine iSup_le fun i ↦ ?_
  have hcomp : f.comp (A i) = (B i).comp f := LinearMap.ext (hintertwine i)
  exact (range_le_comap_range_of_comp_eq hcomp).trans
    (Submodule.comap_mono (le_iSup (fun j ↦ (B j).range) i))

/-- A surjective semilinear map intertwining two families of normal operators maps the orthogonal
complement of the source joint kernel onto the orthogonal complement of the target joint kernel. -/
theorem map_orthogonal_iInf_ker_eq_of_isStarNormal [RingHomSurjective σ]
    (hf : Function.Surjective f)
    (hA : ∀ i, IsStarNormal (A i)) (hB : ∀ i, IsStarNormal (B i))
    (hintertwine : ∀ i x, f (A i x) = B i (f x)) :
    ((⨅ i, (A i).ker)ᗮ).map f = (⨅ i, (B i).ker)ᗮ := by
  rw [orthogonal_iInf_ker_eq_iSup_range_of_isStarNormal hA,
    orthogonal_iInf_ker_eq_iSup_range_of_isStarNormal hB, Submodule.map_iSup]
  refine congrArg iSup (funext fun i ↦ ?_)
  have hcomp : f.comp (A i) = (B i).comp f := LinearMap.ext (hintertwine i)
  exact (A i).map_range_eq_range_of_comp_eq hf hcomp.symm

end LinearMap

end NormalKernels

namespace ContinuousLinearEquiv

omit [FiniteDimensional 𝕜 E] in
/-- The determinant of the adjoint equivalence is the conjugate of the determinant. -/
@[simp]
theorem det_adjointEquiv [CompleteSpace E] (A : E ≃L[𝕜] E) :
    LinearMap.det (A.adjointEquiv : E →ₗ[𝕜] E) = star (LinearMap.det (A : E →ₗ[𝕜] E)) := by
  have h := (A : E →L[𝕜] E).det_adjoint
  rwa [← coe_adjointEquiv, ContinuousLinearMap.det, ContinuousLinearMap.det] at h

end ContinuousLinearEquiv

namespace ContinuousLinearMap

/-- The determinants of an invertible operator on a finite-dimensional real inner product space and
of the adjoint of its inverse multiply to `1`. -/
theorem det_mul_det_adjoint_ringInverse {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {A : E →L[ℝ] E} (hA : IsUnit A) :
    A.det * (adjoint (Ring.inverse A)).det = 1 := by
  rw [det_adjoint, star_trivial, det, det, ← LinearMap.det_comp, ← toLinearMap_comp, ← mul_def,
    Ring.mul_inverse_cancel A hA, toLinearMap_one, map_one]

end ContinuousLinearMap
