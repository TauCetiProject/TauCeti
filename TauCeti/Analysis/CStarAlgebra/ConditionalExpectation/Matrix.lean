/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Analysis.CStarAlgebra.ConditionalExpectation.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# The trace-orthogonal conditional expectation onto a subalgebra of `M_n(ℂ)`

For a unital injective star homomorphism `π : A →⋆ₐ[ℂ] M_n(ℂ)` we construct a C⋆-conditional
expectation `M_n(ℂ) → A` onto `π`: the orthogonal projection onto the range of `π` for the
Hilbert–Schmidt inner product `⟪x, y⟫ = tr(x⋆ y)`, read back in `A`
(`TauCeti.cstarMatrixConditionalExpectation`).

The inner product is that of `EuclideanSpace ℂ (n × n)` through the entrywise coordinates
`TauCeti.cstarMatrixFrobenius`. Multiplying by `m` on the left or on the right is adjoint to
multiplying by `m⋆` on the same side, so the projection onto a star subalgebra is a bimodule map
over it. It commutes with the star operation. It is positive: if `x ≥ 0` and `a` is its
expectation, the negative part `a⁻` satisfies `⟪a⁻, x⟫ = ⟪a⁻, a⟫ = -‖a⁻‖²`, while the left
side is a squared Hilbert–Schmidt norm, so `a⁻ = 0`.

This is the conditional expectation of the C6.1 check that a finite-dimensional C⋆-algebra is
nuclear: it embeds unitally in a matrix algebra and the expectation back is a completely positive
contraction.
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace

namespace TauCeti

variable {n : Type*}

/-- The entrywise coordinates of a complex matrix, as a linear equivalence with the Euclidean
space on `n × n`. Its inner product is the Hilbert–Schmidt inner product `tr(x⋆ y)`. -/
@[expose] def cstarMatrixFrobenius : CStarMatrix n n ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (n × n) where
  toFun x := WithLp.toLp 2 fun p ↦ x p.1 p.2
  invFun v := CStarMatrix.ofMatrix fun i j ↦ v (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem cstarMatrixFrobenius_apply (x : CStarMatrix n n ℂ) (p : n × n) :
    cstarMatrixFrobenius x p = x p.1 p.2 :=
  rfl

variable [Fintype n]

/-- The Hilbert–Schmidt inner product in entrywise coordinates. -/
theorem inner_cstarMatrixFrobenius (x y : CStarMatrix n n ℂ) :
    ⟪cstarMatrixFrobenius x, cstarMatrixFrobenius y⟫_ℂ = ∑ i, ∑ j, star (x i j) * y i j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  simp only [cstarMatrixFrobenius_apply, Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Left multiplication by `m` is adjoint to left multiplication by `m⋆` for the Hilbert–Schmidt
inner product. -/
theorem inner_cstarMatrixFrobenius_mul_left (c m y : CStarMatrix n n ℂ) :
    ⟪cstarMatrixFrobenius c, cstarMatrixFrobenius (m * y)⟫_ℂ =
      ⟪cstarMatrixFrobenius (star m * c), cstarMatrixFrobenius y⟫_ℂ := by
  simp only [inner_cstarMatrixFrobenius, CStarMatrix.mul_apply, CStarMatrix.star_apply,
    star_sum, star_mul, star_star, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, k]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Right multiplication by `m` is adjoint to right multiplication by `m⋆` for the
Hilbert–Schmidt inner product. -/
theorem inner_cstarMatrixFrobenius_mul_right (c y m : CStarMatrix n n ℂ) :
    ⟪cstarMatrixFrobenius c, cstarMatrixFrobenius (y * m)⟫_ℂ =
      ⟪cstarMatrixFrobenius (c * star m), cstarMatrixFrobenius y⟫_ℂ := by
  simp only [inner_cstarMatrixFrobenius, CStarMatrix.mul_apply, CStarMatrix.star_apply,
    star_sum, star_mul, star_star, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The Hilbert–Schmidt inner product against a star is the conjugate of the inner product of
the stars in the other order. -/
theorem inner_cstarMatrixFrobenius_star (c y : CStarMatrix n n ℂ) :
    ⟪cstarMatrixFrobenius c, cstarMatrixFrobenius (star y)⟫_ℂ =
      star ⟪cstarMatrixFrobenius (star c), cstarMatrixFrobenius y⟫_ℂ := by
  simp only [inner_cstarMatrixFrobenius, CStarMatrix.star_apply, star_sum, star_mul, star_star]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

variable [DecidableEq n] {A : Type*} [CStarAlgebra A]

/-- The range of `π` in Hilbert–Schmidt coordinates. -/
private abbrev frobeniusRange (π : A →⋆ₐ[ℂ] CStarMatrix n n ℂ) :
    Submodule ℂ (EuclideanSpace ℂ (n × n)) :=
  LinearMap.range ((cstarMatrixFrobenius (n := n)).toLinearMap ∘ₗ
    π.toAlgHom.toLinearMap)

private theorem injective_frobenius_comp {π : A →⋆ₐ[ℂ] CStarMatrix n n ℂ}
    (hπ : Function.Injective π) :
    Function.Injective ((cstarMatrixFrobenius (n := n)).toLinearMap ∘ₗ
      π.toAlgHom.toLinearMap) :=
  cstarMatrixFrobenius.injective.comp hπ

/-- The underlying linear map of the trace-orthogonal expectation: project onto the range of `π`
in Hilbert–Schmidt coordinates and read the result back in `A`. -/
private def frobeniusExpectationLinear (π : A →⋆ₐ[ℂ] CStarMatrix n n ℂ)
    (hπ : Function.Injective π) : CStarMatrix n n ℂ →ₗ[ℂ] A :=
  (LinearEquiv.ofInjective _ (injective_frobenius_comp hπ)).symm.toLinearMap ∘ₗ
    (frobeniusRange π).orthogonalProjectionOnto.toLinearMap ∘ₗ
      (cstarMatrixFrobenius (n := n)).toLinearMap

private theorem frobenius_frobeniusExpectationLinear (π : A →⋆ₐ[ℂ] CStarMatrix n n ℂ)
    (hπ : Function.Injective π) (x : CStarMatrix n n ℂ) :
    cstarMatrixFrobenius (π (frobeniusExpectationLinear π hπ x)) =
      (frobeniusRange π).starProjection (cstarMatrixFrobenius x) := by
  have h := LinearEquiv.ofInjective_symm_apply
    (f := (cstarMatrixFrobenius (n := n)).toLinearMap ∘ₗ π.toAlgHom.toLinearMap)
    (h := injective_frobenius_comp hπ)
    ((frobeniusRange π).orthogonalProjectionOnto (cstarMatrixFrobenius x))
  rw [Submodule.starProjection_apply]
  exact h

/-- The expectation of `x` is orthogonal to `x` against the range of `π`. -/
private theorem inner_frobeniusExpectationLinear (π : A →⋆ₐ[ℂ] CStarMatrix n n ℂ)
    (hπ : Function.Injective π) (x : CStarMatrix n n ℂ) (c : A) :
    ⟪cstarMatrixFrobenius (π c), cstarMatrixFrobenius (π (frobeniusExpectationLinear π hπ x))⟫_ℂ =
      ⟪cstarMatrixFrobenius (π c), cstarMatrixFrobenius x⟫_ℂ := by
  have h := Submodule.starProjection_inner_eq_zero (K := frobeniusRange π)
    (cstarMatrixFrobenius x) (cstarMatrixFrobenius (π c)) (LinearMap.mem_range.2 ⟨c, rfl⟩)
  rw [inner_sub_left, sub_eq_zero, ← frobenius_frobeniusExpectationLinear π hπ] at h
  rw [← inner_conj_symm, ← h, inner_conj_symm]

/-- The expectation of `x` is the unique `a` whose image is orthogonal to `x` against the
range of `π`. -/
private theorem frobeniusExpectationLinear_eq (π : A →⋆ₐ[ℂ] CStarMatrix n n ℂ)
    (hπ : Function.Injective π) {x : CStarMatrix n n ℂ} {a : A}
    (h : ∀ c : A, ⟪cstarMatrixFrobenius (π c), cstarMatrixFrobenius (π a)⟫_ℂ =
      ⟪cstarMatrixFrobenius (π c), cstarMatrixFrobenius x⟫_ℂ) :
    frobeniusExpectationLinear π hπ x = a := by
  refine injective_frobenius_comp hπ ?_
  change cstarMatrixFrobenius (π _) = cstarMatrixFrobenius (π a)
  rw [frobenius_frobeniusExpectationLinear]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (LinearMap.mem_range.2 ⟨a, rfl⟩) ?_
  rintro _ ⟨c, rfl⟩
  rw [inner_sub_left, sub_eq_zero, ← inner_conj_symm]
  conv_rhs => rw [← inner_conj_symm]
  exact congrArg _ (h c).symm

private theorem frobeniusExpectationLinear_apply_map (π : A →⋆ₐ[ℂ] CStarMatrix n n ℂ)
    (hπ : Function.Injective π) (a : A) : frobeniusExpectationLinear π hπ (π a) = a :=
  frobeniusExpectationLinear_eq π hπ fun _ ↦ rfl

private theorem frobeniusExpectationLinear_mul_left (π : A →⋆ₐ[ℂ] CStarMatrix n n ℂ)
    (hπ : Function.Injective π) (b : A) (x : CStarMatrix n n ℂ) :
    frobeniusExpectationLinear π hπ (π b * x) = b * frobeniusExpectationLinear π hπ x := by
  refine frobeniusExpectationLinear_eq π hπ fun c ↦ ?_
  rw [map_mul, inner_cstarMatrixFrobenius_mul_left, inner_cstarMatrixFrobenius_mul_left,
    ← map_star, ← map_mul, inner_frobeniusExpectationLinear]

private theorem frobeniusExpectationLinear_mul_right (π : A →⋆ₐ[ℂ] CStarMatrix n n ℂ)
    (hπ : Function.Injective π) (x : CStarMatrix n n ℂ) (b : A) :
    frobeniusExpectationLinear π hπ (x * π b) = frobeniusExpectationLinear π hπ x * b := by
  refine frobeniusExpectationLinear_eq π hπ fun c ↦ ?_
  rw [map_mul, inner_cstarMatrixFrobenius_mul_right, inner_cstarMatrixFrobenius_mul_right,
    ← map_star, ← map_mul, inner_frobeniusExpectationLinear]

private theorem frobeniusExpectationLinear_star (π : A →⋆ₐ[ℂ] CStarMatrix n n ℂ)
    (hπ : Function.Injective π) (x : CStarMatrix n n ℂ) :
    frobeniusExpectationLinear π hπ (star x) = star (frobeniusExpectationLinear π hπ x) := by
  refine frobeniusExpectationLinear_eq π hπ fun c ↦ ?_
  rw [map_star, inner_cstarMatrixFrobenius_star, inner_cstarMatrixFrobenius_star, ← map_star,
    inner_frobeniusExpectationLinear]

omit [DecidableEq n] in
/-- The Hilbert–Schmidt inner product of two positive matrices is a squared norm. -/
private theorem inner_cstarMatrixFrobenius_of_nonneg {p x : CStarMatrix n n ℂ} (hp : 0 ≤ p)
    (hx : 0 ≤ x) : ∃ z : CStarMatrix n n ℂ,
      ⟪cstarMatrixFrobenius p, cstarMatrixFrobenius x⟫_ℂ =
        ⟪cstarMatrixFrobenius z, cstarMatrixFrobenius z⟫_ℂ := by
  classical
  obtain ⟨s, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp
  obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
  refine ⟨y * star s, ?_⟩
  rw [inner_cstarMatrixFrobenius_mul_left, inner_cstarMatrixFrobenius_mul_right, star_star,
    star_star, mul_assoc]

variable [PartialOrder A] [StarOrderedRing A]

private theorem frobeniusExpectationLinear_nonneg (π : A →⋆ₐ[ℂ] CStarMatrix n n ℂ)
    (hπ : Function.Injective π) {x : CStarMatrix n n ℂ} (hx : 0 ≤ x) :
    0 ≤ frobeniusExpectationLinear π hπ x := by
  set a := frobeniusExpectationLinear π hπ x
  have ha : IsSelfAdjoint a := by
    rw [IsSelfAdjoint, ← frobeniusExpectationLinear_star, (IsSelfAdjoint.of_nonneg hx).star_eq]
  obtain ⟨z, hz⟩ := inner_cstarMatrixFrobenius_of_nonneg (map_nonneg π (CFC.negPart_nonneg a)) hx
  have hpos : ⟪cstarMatrixFrobenius (π a⁻), cstarMatrixFrobenius (π a⁺)⟫_ℂ = 0 := by
    rw [← mul_one (π a⁺), inner_cstarMatrixFrobenius_mul_left, ← map_star,
      (CFC.posPart_nonneg a).isSelfAdjoint.star_eq, ← map_mul, CFC.posPart_mul_negPart,
      map_zero, map_zero, inner_zero_left]
  have hdecomp : π a = π a⁺ - π a⁻ := by rw [← map_sub, CFC.posPart_sub_negPart a ha]
  have hself : ⟪cstarMatrixFrobenius (π a⁻), cstarMatrixFrobenius (π a)⟫_ℂ =
      -⟪cstarMatrixFrobenius (π a⁻), cstarMatrixFrobenius (π a⁻)⟫_ℂ := by
    rw [hdecomp, map_sub, inner_sub_right, hpos, zero_sub]
  have key := inner_frobeniusExpectationLinear π hπ x a⁻
  rw [hz, hself, neg_eq_iff_add_eq_zero] at key
  have hre := congrArg RCLike.re key
  rw [map_add, inner_self_eq_norm_sq, inner_self_eq_norm_sq, map_zero] at hre
  have h0 : cstarMatrixFrobenius (π a⁻) = 0 :=
    norm_eq_zero.1 <| pow_eq_zero_iff two_ne_zero |>.1
      ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 hre).1
  have hneg : a⁻ = 0 := hπ <| cstarMatrixFrobenius.injective <| by rw [h0, map_zero, map_zero]
  rw [← CFC.posPart_sub_negPart a ha, hneg, sub_zero]
  exact CFC.posPart_nonneg a

/-- **The trace-orthogonal conditional expectation onto a unital subalgebra of `M_n(ℂ)`.** For
an injective unital star homomorphism `π : A →⋆ₐ[ℂ] M_n(ℂ)`, the orthogonal projection onto the
range of `π` for the Hilbert–Schmidt inner product `⟪x, y⟫ = tr(x⋆ y)`, read back in `A`, is a
C⋆-conditional expectation onto `π`. -/
def cstarMatrixConditionalExpectation (π : A →⋆ₐ[ℂ] CStarMatrix n n ℂ)
    (hπ : Function.Injective π) : CStarConditionalExpectation π where
  toPositiveLinearMap := PositiveLinearMap.mk₀ (frobeniusExpectationLinear π hπ)
    fun _ hx ↦ frobeniusExpectationLinear_nonneg π hπ hx
  map_one' := by
    change frobeniusExpectationLinear π hπ 1 = 1
    simpa using frobeniusExpectationLinear_apply_map π hπ 1
  map_mul_left' := frobeniusExpectationLinear_mul_left π hπ
  map_mul_right' := frobeniusExpectationLinear_mul_right π hπ

/-- The trace-orthogonal expectation of `x` is characterized by
`⟪π c, π (E x)⟫ = ⟪π c, x⟫` for all `c` in the Hilbert–Schmidt inner product. -/
theorem inner_cstarMatrixConditionalExpectation (π : A →⋆ₐ[ℂ] CStarMatrix n n ℂ)
    (hπ : Function.Injective π) (x : CStarMatrix n n ℂ) (c : A) :
    ⟪cstarMatrixFrobenius (π c),
        cstarMatrixFrobenius (π (cstarMatrixConditionalExpectation π hπ x))⟫_ℂ =
      ⟪cstarMatrixFrobenius (π c), cstarMatrixFrobenius x⟫_ℂ :=
  inner_frobeniusExpectationLinear π hπ x c

end TauCeti
