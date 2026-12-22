/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Analysis.CStarAlgebra.ConditionalExpectation.Basic
public import TauCeti.Analysis.Matrix.Frobenius
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# The trace-orthogonal conditional expectation onto a subalgebra of `M_n(ℂ)`

For a unital injective star homomorphism `π : A →⋆ₐ[ℂ] M_n(ℂ)` we construct a C⋆-conditional
expectation `M_n(ℂ) → A` onto `π`: the orthogonal projection onto the range of `π` for the
Frobenius (Hilbert–Schmidt) inner product `⟪x, y⟫ = tr(x⋆ y)` of
`Matrix.frobeniusInnerProductSpace`, read back in `A`
(`StarAlgHom.cstarMatrixConditionalExpectation`). The expectation of `x` is the unique `a` with
`⟪π c, π a⟫ = ⟪π c, x⟫` for all `c`
(`StarAlgHom.cstarMatrixConditionalExpectation_eq_iff`).

Multiplying by `m` on the left or on the right is adjoint to multiplying by `mᴴ` on the same side
(`Matrix.frobenius_inner_conjTranspose_mul_left`,
`Matrix.frobenius_inner_mul_conjTranspose_left`), so the projection onto a star subalgebra is a
bimodule map over it. It commutes with the star operation. It is positive: if `x ≥ 0` and `a` is
its expectation, the negative part `a⁻` satisfies `⟪a⁻, x⟫ = ⟪a⁻, a⟫ = -‖a⁻‖²`, while the left side
is a squared Frobenius norm, so `a⁻ = 0`.

The expectation is a completely positive contraction retracting `π`, which makes a
finite-dimensional unital C⋆-algebra embedded in a matrix algebra nuclear.
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace StarAlgHom

open CStarMatrix

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Type*} [CStarAlgebra A]

/-- `π` read as a star algebra homomorphism into ordinary matrices. -/
private def toMatrix (π : A →⋆ₐ[ℂ] CStarMatrix n n ℂ) : A →⋆ₐ[ℂ] Matrix n n ℂ :=
  (ofMatrixStarAlgEquiv (n := n) (A := ℂ)).symm.toStarAlgHom.comp π

private theorem toMatrix_apply (π : A →⋆ₐ[ℂ] CStarMatrix n n ℂ) (a : A) :
    toMatrix π a = ofMatrix.symm (π a) :=
  (rfl)

private theorem injective_toMatrix {π : A →⋆ₐ[ℂ] CStarMatrix n n ℂ}
    (hπ : Function.Injective π) : Function.Injective (toMatrix π) := fun _ _ h ↦
  hπ <| ofMatrix.symm.injective h

/-- Multiplying the right argument by `π b` on the left is adjoint to multiplying the left
argument by `π (star b)` on the left. -/
private theorem inner_toMatrix_mul_left (π : A →⋆ₐ[ℂ] CStarMatrix n n ℂ) (b c : A)
    (X : Matrix n n ℂ) : ⟪toMatrix π c, toMatrix π b * X⟫_ℂ = ⟪toMatrix π (star b * c), X⟫_ℂ := by
  rw [map_mul, map_star, Matrix.star_eq_conjTranspose,
    Matrix.frobenius_inner_conjTranspose_mul_left]

/-- The Frobenius inner product of two images of `π` only depends on their product:
`⟪π c, π b⟫ = ⟪π (star b * c), 1⟫`. -/
private theorem inner_toMatrix (π : A →⋆ₐ[ℂ] CStarMatrix n n ℂ) (b c : A) :
    ⟪toMatrix π c, toMatrix π b⟫_ℂ = ⟪toMatrix π (star b * c), 1⟫_ℂ := by
  rw [← inner_toMatrix_mul_left, mul_one]

/-- Multiplying the right argument by `π b` on the right is adjoint to multiplying the left
argument by `π (star b)` on the right. -/
private theorem inner_toMatrix_mul_right (π : A →⋆ₐ[ℂ] CStarMatrix n n ℂ) (b c : A)
    (X : Matrix n n ℂ) : ⟪toMatrix π c, X * toMatrix π b⟫_ℂ = ⟪toMatrix π (c * star b), X⟫_ℂ := by
  rw [map_mul, map_star, Matrix.star_eq_conjTranspose,
    Matrix.frobenius_inner_mul_conjTranspose_left]

/-- The underlying linear map of the trace-orthogonal expectation: project onto the range of `π`
in ordinary matrices and read the result back in `A`. -/
private def expectationₗ (π : A →⋆ₐ[ℂ] CStarMatrix n n ℂ) (hπ : Function.Injective π) :
    CStarMatrix n n ℂ →ₗ[ℂ] A :=
  (LinearEquiv.ofInjective (toMatrix π).toLinearMap (injective_toMatrix hπ)).symm.toLinearMap ∘ₗ
    (LinearMap.range (toMatrix π).toLinearMap).orthogonalProjectionOnto.toLinearMap ∘ₗ
      (ofMatrixₗ (R := ℂ)).symm.toLinearMap

private theorem toMatrix_expectationₗ (π : A →⋆ₐ[ℂ] CStarMatrix n n ℂ)
    (hπ : Function.Injective π) (x : CStarMatrix n n ℂ) :
    toMatrix π (expectationₗ π hπ x) =
      (LinearMap.range (toMatrix π).toLinearMap).starProjection (ofMatrix.symm x) := by
  simp only [expectationₗ, Submodule.starProjection_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, ContinuousLinearMap.coe_coe, ofMatrixₗ_symm_apply]
  -- `ofInjective_symm_apply` is stated for the linear map `(toMatrix π).toLinearMap`, whose
  -- application is `toMatrix π` itself.
  exact LinearEquiv.ofInjective_symm_apply (f := (toMatrix π).toLinearMap)
    (h := injective_toMatrix hπ) _

/-- The expectation of `x` is orthogonal to `x` against the range of `π`. -/
private theorem inner_expectationₗ (π : A →⋆ₐ[ℂ] CStarMatrix n n ℂ)
    (hπ : Function.Injective π) (x : CStarMatrix n n ℂ) (c : A) :
    ⟪toMatrix π c, toMatrix π (expectationₗ π hπ x)⟫_ℂ = ⟪toMatrix π c, ofMatrix.symm x⟫_ℂ := by
  have h := Submodule.starProjection_inner_eq_zero
    (K := LinearMap.range (toMatrix π).toLinearMap) (ofMatrix.symm x) (toMatrix π c)
    (LinearMap.mem_range_self _ c)
  rw [inner_sub_left, sub_eq_zero, ← toMatrix_expectationₗ π hπ] at h
  rw [← inner_conj_symm, ← h, inner_conj_symm]

/-- The expectation of `x` is the unique `a` whose image is orthogonal to `x` against the
range of `π`. -/
private theorem expectationₗ_eq (π : A →⋆ₐ[ℂ] CStarMatrix n n ℂ)
    (hπ : Function.Injective π) {x : CStarMatrix n n ℂ} {a : A}
    (h : ∀ c : A, ⟪toMatrix π c, toMatrix π a⟫_ℂ = ⟪toMatrix π c, ofMatrix.symm x⟫_ℂ) :
    expectationₗ π hπ x = a := by
  refine injective_toMatrix hπ ?_
  rw [toMatrix_expectationₗ]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (LinearMap.mem_range_self _ a) ?_
  rintro _ ⟨c, rfl⟩
  rw [AlgHom.toLinearMap_apply, StarAlgHom.coe_toAlgHom, inner_sub_left, sub_eq_zero,
    ← inner_conj_symm, ← h c, inner_conj_symm]

private theorem expectationₗ_apply_map (π : A →⋆ₐ[ℂ] CStarMatrix n n ℂ)
    (hπ : Function.Injective π) (a : A) : expectationₗ π hπ (π a) = a :=
  expectationₗ_eq π hπ fun _ ↦ by rw [toMatrix_apply π a]

private theorem expectationₗ_mul_left (π : A →⋆ₐ[ℂ] CStarMatrix n n ℂ)
    (hπ : Function.Injective π) (b : A) (x : CStarMatrix n n ℂ) :
    expectationₗ π hπ (π b * x) = b * expectationₗ π hπ x := by
  refine expectationₗ_eq π hπ fun c ↦ ?_
  rw [ofMatrix_symm_mul, ← toMatrix_apply, map_mul, inner_toMatrix_mul_left,
    inner_toMatrix_mul_left, inner_expectationₗ]

private theorem expectationₗ_mul_right (π : A →⋆ₐ[ℂ] CStarMatrix n n ℂ)
    (hπ : Function.Injective π) (x : CStarMatrix n n ℂ) (b : A) :
    expectationₗ π hπ (x * π b) = expectationₗ π hπ x * b := by
  refine expectationₗ_eq π hπ fun c ↦ ?_
  rw [ofMatrix_symm_mul, ← toMatrix_apply, map_mul, inner_toMatrix_mul_right,
    inner_toMatrix_mul_right, inner_expectationₗ]

private theorem expectationₗ_star (π : A →⋆ₐ[ℂ] CStarMatrix n n ℂ)
    (hπ : Function.Injective π) (x : CStarMatrix n n ℂ) :
    expectationₗ π hπ (star x) = star (expectationₗ π hπ x) := by
  refine expectationₗ_eq π hπ fun c ↦ ?_
  rw [ofMatrix_symm_star, map_star, Matrix.star_eq_conjTranspose,
    Matrix.frobenius_inner_conjTranspose_right, Matrix.frobenius_inner_conjTranspose_right,
    ← Matrix.star_eq_conjTranspose, ← map_star, inner_expectationₗ]

variable [PartialOrder A] [StarOrderedRing A]

/-- The image of the negative part `a⁻` of a self-adjoint `a` pairs with the image of `a` to minus
its squared Frobenius norm, since `a⁻` is orthogonal to the positive part `a⁺`. -/
private theorem inner_toMatrix_negPart (π : A →⋆ₐ[ℂ] CStarMatrix n n ℂ) {a : A}
    (ha : IsSelfAdjoint a) :
    ⟪toMatrix π a⁻, toMatrix π a⟫_ℂ = -(‖toMatrix π a⁻‖ : ℂ) ^ 2 := by
  have hdecomp : toMatrix π a = toMatrix π a⁺ - toMatrix π a⁻ := by
    rw [← map_sub, CFC.posPart_sub_negPart a ha]
  -- `⟪π a⁻, π a⁺⟫ = ⟪π (a⁺ * a⁻), 1⟫` vanishes because `a⁺ * a⁻ = 0`.
  rw [hdecomp, inner_sub_right, inner_toMatrix π a⁺, (CFC.posPart_nonneg a).isSelfAdjoint.star_eq,
    CFC.posPart_mul_negPart, map_zero, inner_zero_left, zero_sub]
  -- `inner_self_eq_norm_sq_to_K` is stated over a general `RCLike` field; unification matches its
  -- norm and coercion to `ℂ` with the `Complex` instances of the statement.
  exact congrArg Neg.neg (inner_self_eq_norm_sq_to_K _)

private theorem expectationₗ_nonneg (π : A →⋆ₐ[ℂ] CStarMatrix n n ℂ)
    (hπ : Function.Injective π) {x : CStarMatrix n n ℂ} (hx : 0 ≤ x) :
    0 ≤ expectationₗ π hπ x := by
  set a := expectationₗ π hπ x
  have ha : IsSelfAdjoint a := by
    rw [IsSelfAdjoint, ← expectationₗ_star, (IsSelfAdjoint.of_nonneg hx).star_eq]
  -- `⟪π a⁻, x⟫ = ⟪π a⁻, π a⟫ = -‖π a⁻‖²`, while for `a⁻ = s⋆ s` and `x = y⋆ y` the left side is
  -- the squared Frobenius norm of `π s * yᴴ`, so `π a⁻ = 0`.
  obtain ⟨s, hs⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (CFC.negPart_nonneg a)
  obtain ⟨y, hy⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
  have hz : ⟪toMatrix π a⁻, ofMatrix.symm x⟫_ℂ = (‖toMatrix π s * (ofMatrix.symm y)ᴴ‖ : ℂ) ^ 2 := by
    simp only [hs, hy, map_mul, map_star, ofMatrix_symm_mul, ofMatrix_symm_star,
      Matrix.star_eq_conjTranspose]
    -- As above, unification matches the `RCLike` norm and coercion of the lemma with the
    -- `Complex` instances of the goal.
    exact Matrix.frobenius_inner_conjTranspose_mul_self _ _
  have key := inner_expectationₗ π hπ x a⁻
  rw [inner_toMatrix_negPart π ha, hz] at key
  have hsq : ‖toMatrix π a⁻‖ ^ 2 = 0 := by
    have key' : -‖toMatrix π a⁻‖ ^ 2 = ‖toMatrix π s * (ofMatrix.symm y)ᴴ‖ ^ 2 := by
      exact_mod_cast key
    nlinarith [sq_nonneg ‖toMatrix π s * (ofMatrix.symm y)ᴴ‖, sq_nonneg ‖toMatrix π a⁻‖]
  have hneg : a⁻ = 0 := injective_toMatrix hπ <| by
    rw [norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hsq), map_zero]
  rw [← CFC.posPart_sub_negPart a ha, hneg, sub_zero]
  exact CFC.posPart_nonneg a

/-- The underlying positive linear map of the trace-orthogonal expectation. -/
private def expectationₚ (π : A →⋆ₐ[ℂ] CStarMatrix n n ℂ) (hπ : Function.Injective π) :
    CStarMatrix n n ℂ →ₚ[ℂ] A :=
  PositiveLinearMap.mk₀ (expectationₗ π hπ) fun _ hx ↦ expectationₗ_nonneg π hπ hx

private theorem expectationₚ_apply (π : A →⋆ₐ[ℂ] CStarMatrix n n ℂ)
    (hπ : Function.Injective π) (x : CStarMatrix n n ℂ) :
    expectationₚ π hπ x = expectationₗ π hπ x :=
  (rfl)

/-- **The trace-orthogonal conditional expectation onto a unital subalgebra of `M_n(ℂ)`.** For
an injective unital star homomorphism `π : A →⋆ₐ[ℂ] M_n(ℂ)`, the orthogonal projection onto the
range of `π` for the Frobenius inner product `⟪x, y⟫ = tr(x⋆ y)`, read back in `A`, is a
C⋆-conditional expectation onto `π`. -/
def cstarMatrixConditionalExpectation (π : A →⋆ₐ[ℂ] CStarMatrix n n ℂ)
    (hπ : Function.Injective π) : TauCeti.CStarConditionalExpectation π where
  toPositiveLinearMap := expectationₚ π hπ
  map_one' := by
    rw [expectationₚ_apply, ← map_one π, expectationₗ_apply_map]
  map_mul_left' b x := by
    rw [expectationₚ_apply, expectationₚ_apply, expectationₗ_mul_left]
  map_mul_right' x b := by
    rw [expectationₚ_apply, expectationₚ_apply, expectationₗ_mul_right]

private theorem cstarMatrixConditionalExpectation_apply (π : A →⋆ₐ[ℂ] CStarMatrix n n ℂ)
    (hπ : Function.Injective π) (x : CStarMatrix n n ℂ) :
    π.cstarMatrixConditionalExpectation hπ x = expectationₗ π hπ x :=
  (rfl)

/-- The trace-orthogonal expectation of `x` satisfies `⟪π c, π (E x)⟫ = ⟪π c, x⟫` for all `c`,
in the Frobenius inner product. -/
theorem inner_cstarMatrixConditionalExpectation (π : A →⋆ₐ[ℂ] CStarMatrix n n ℂ)
    (hπ : Function.Injective π) (x : CStarMatrix n n ℂ) (c : A) :
    ⟪ofMatrix.symm (π c), ofMatrix.symm (π (π.cstarMatrixConditionalExpectation hπ x))⟫_ℂ =
      ⟪ofMatrix.symm (π c), ofMatrix.symm x⟫_ℂ := by
  rw [cstarMatrixConditionalExpectation_apply, ← toMatrix_apply, ← toMatrix_apply,
    inner_expectationₗ]

/-- The trace-orthogonal expectation of `x` is the unique `a` with `⟪π c, π a⟫ = ⟪π c, x⟫` for
all `c`, in the Frobenius inner product. -/
theorem cstarMatrixConditionalExpectation_eq_iff (π : A →⋆ₐ[ℂ] CStarMatrix n n ℂ)
    (hπ : Function.Injective π) {x : CStarMatrix n n ℂ} {a : A} :
    π.cstarMatrixConditionalExpectation hπ x = a ↔
      ∀ c : A, ⟪ofMatrix.symm (π c), ofMatrix.symm (π a)⟫_ℂ =
        ⟪ofMatrix.symm (π c), ofMatrix.symm x⟫_ℂ := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro rfl
    exact inner_cstarMatrixConditionalExpectation π hπ x
  · rw [cstarMatrixConditionalExpectation_apply]
    exact expectationₗ_eq π hπ fun c ↦ by rw [toMatrix_apply, toMatrix_apply, h]

/-- Read in ordinary matrices, the trace-orthogonal expectation of `x` is the orthogonal
projection of `x` onto the range of `π` for the Frobenius inner product. -/
theorem ofMatrix_symm_apply_cstarMatrixConditionalExpectation (π : A →⋆ₐ[ℂ] CStarMatrix n n ℂ)
    (hπ : Function.Injective π) (x : CStarMatrix n n ℂ) :
    ofMatrix.symm (π (π.cstarMatrixConditionalExpectation hπ x)) =
      (LinearMap.range ((ofMatrixₗ (R := ℂ)).symm.toLinearMap ∘ₗ
        π.toAlgHom.toLinearMap)).starProjection (ofMatrix.symm x) := by
  have : (toMatrix π).toLinearMap = (ofMatrixₗ (R := ℂ)).symm.toLinearMap ∘ₗ
      π.toAlgHom.toLinearMap := LinearMap.ext fun a ↦ toMatrix_apply π a
  rw [cstarMatrixConditionalExpectation_apply, ← toMatrix_apply, toMatrix_expectationₗ, this]

end StarAlgHom
