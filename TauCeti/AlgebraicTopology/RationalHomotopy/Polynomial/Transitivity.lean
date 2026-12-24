/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.FiberProduct
public import TauCeti.AlgebraicTopology.RationalHomotopy.Polynomial.Homotopy
public import TauCeti.AlgebraicTopology.RationalHomotopy.SullivanAlgebra

import TauCeti.AlgebraicTopology.RationalHomotopy.Lifting
import TauCeti.AlgebraicTopology.RationalHomotopy.PathObject
import TauCeti.RingTheory.GradedAlgebra.Supercommutativity.TensorProduct

/-!
# Polynomial homotopy is an equivalence relation on maps out of a Sullivan algebra

Let `M` be a Sullivan algebra and `A` a graded-commutative differential graded algebra over a field
of characteristic zero. Polynomial homotopy `TauCeti.DGAlgHom.Homotopic` is then an equivalence
relation on the morphisms `M → A`. Reflexivity and symmetry hold for every `M`; transitivity is
where the generators of `M` enter, through the lifting lemma.

Write `I = Λ(t, dt)`. Forms on the square with coefficients in `A` are the elements of
`(A ⊗ I) ⊗ I`. Restriction to the edge on which the second coordinate is `b` and to the edge on
which the first coordinate is `a` is a morphism

`(A ⊗ I) ⊗ I → (A ⊗ I) ×_A (A ⊗ I)`

into the pairs which agree at the corner `(a, b)`, and it is a surjective quasi-isomorphism. A
homotopy from `f` to `g` and one from `g` to `h` are together a morphism from `M` into the target
for the corner `(1, 0)`. Its lift to `(A ⊗ I) ⊗ I`, restricted to the diagonal of the square, is a
homotopy from `f` to `h`.

## Main definitions

* `TauCeti.PolynomialInterval.tensorDiagonal`: restriction to the diagonal,
  `(A ⊗ I) ⊗ I → A ⊗ I`.
* `TauCeti.PolynomialInterval.tensorEdgeRestriction`: restriction to two adjacent edges.

## Main results

* `TauCeti.PolynomialInterval.tensorEdgeRestriction_surjective` and
  `TauCeti.PolynomialInterval.tensorEdgeRestriction_cohomologyMap_bijective`: the restriction to
  two adjacent edges is a surjective quasi-isomorphism.
* `TauCeti.IsFreeGradedCommutative.homotopic_trans`: homotopy is transitive for morphisms out of a
  free graded-commutative algebra with triangular differential.
* `TauCeti.IsSullivanAlgebra.equivalence_homotopic`: homotopy is an equivalence relation on the
  morphisms out of a Sullivan algebra.

## References

* K. Hess, *Rational homotopy theory: a brief introduction*, in *Interactions between homotopy
  theory and algebra*, Contemp. Math. 436, 2007, Proposition 1.14.
* J. W. Morgan, *The algebraic topology of smooth algebraic varieties*, Publ. Math. IHÉS 48
  (1978), Proposition 5.5.
* D. Sullivan, *Infinitesimal computations in topology*, Publ. Math. IHÉS 47 (1977),
  Corollary (3.4).
-/

public section

open Polynomial TrivSqZeroExt
open scoped TensorProduct

namespace TauCeti

variable {K A : Type*} [Field K] [Ring A] [Algebra K A] {𝒜 : ℤ → Submodule K A}
  [GradedAlgebra 𝒜] {dA : A →ₗ[K] A}

namespace PolynomialInterval

/-- Restriction to the diagonal of forms on the square with coefficients in `A`: the morphism
`(A ⊗ Λ(t, dt)) ⊗ Λ(t, dt) → A ⊗ Λ(t, dt)` multiplying the two interval factors. -/
noncomputable def tensorDiagonal (hA : IsDGAlgebra 𝒜 dA) :
    DGAlgHom (isDGAlgebra_gradedTensorGrading
        (isDGAlgebra_gradedTensorGrading hA (isDGAlgebra K)) (isDGAlgebra K))
      (isDGAlgebra_gradedTensorGrading hA (isDGAlgebra K)) :=
  dgTensorLift (DGAlgHom.id _) (dgTensorIncludeRight hA (isDGAlgebra K)) fun i j z y ↦ by
    rw [DGAlgHom.id_apply, dgTensorIncludeRight_apply, mul_comm j i, ← Int.negOnePow_def]
    exact mul_one_tmul_eq_negOnePow_smul_of_mem_gradedTensorGrading
      mul_eq_negOnePow_smul_mul_of_mem_trivSqZeroExtGrading z.property y.property

/-- Restriction to the diagonal multiplies by the second interval factor. -/
@[simp]
theorem tensorDiagonal_tmul (hA : IsDGAlgebra 𝒜 dA)
    (z : 𝒜 ᵍ⊗[K] trivSqZeroExtGrading K K[X] K[X]) (y : PolynomialInterval K) :
    tensorDiagonal hA (z ᵍ⊗ₜ[K] y) = z * (1 : A) ᵍ⊗ₜ[K] y := by
  simp [tensorDiagonal]

/-- Restriction to the diagonal is the identity on forms constant in the second coordinate. -/
@[simp]
theorem tensorDiagonal_comp_dgTensorIncludeLeft (hA : IsDGAlgebra 𝒜 dA) :
    (tensorDiagonal hA).comp (dgTensorIncludeLeft
      (isDGAlgebra_gradedTensorGrading hA (isDGAlgebra K)) (isDGAlgebra K)) = DGAlgHom.id _ :=
  DGAlgHom.ext fun z ↦ by
    rw [DGAlgHom.comp_apply, dgTensorIncludeLeft_apply, tensorDiagonal_tmul,
      ← dgTensorIncludeRight_apply hA (isDGAlgebra K), map_one, mul_one, DGAlgHom.id_apply]

/-- Restriction to the diagonal sends a form in the second coordinate to the same form on the
interval. -/
@[simp]
theorem tensorDiagonal_comp_dgTensorIncludeRight (hA : IsDGAlgebra 𝒜 dA) :
    (tensorDiagonal hA).comp (dgTensorIncludeRight
      (isDGAlgebra_gradedTensorGrading hA (isDGAlgebra K)) (isDGAlgebra K)) =
      dgTensorIncludeRight hA (isDGAlgebra K) :=
  DGAlgHom.ext fun _ ↦ by simp

/-- Evaluation at `a` on the diagonal is evaluation of both coordinates at `a`. -/
theorem tensorEval_comp_tensorDiagonal (hA : IsDGAlgebra 𝒜 dA) (a : K) :
    (tensorEval hA a).comp (tensorDiagonal hA) = (tensorEval hA a).comp
      (tensorEval (isDGAlgebra_gradedTensorGrading hA (isDGAlgebra K)) a) := by
  refine dgTensorAlgHom_ext (hA := isDGAlgebra_gradedTensorGrading hA (isDGAlgebra K))
    (hB := isDGAlgebra K) ?_ ?_
  · simp only [DGAlgHom.comp_assoc, tensorDiagonal_comp_dgTensorIncludeLeft,
      tensorEval_comp_dgTensorIncludeLeft]
  · ext y
    simp [Algebra.algebraMap_eq_smul_one]

/-- Restriction of forms on the square with coefficients in `A` to the edge on which the second
coordinate is `b` and the edge on which the first coordinate is `a`, with values in the pairs of
elements of `A ⊗ Λ(t, dt)` which agree at the common corner `(a, b)`. -/
noncomputable def tensorEdgeRestriction (hA : IsDGAlgebra 𝒜 dA) (a b : K) :
    DGAlgHom (isDGAlgebra_gradedTensorGrading
        (isDGAlgebra_gradedTensorGrading hA (isDGAlgebra K)) (isDGAlgebra K))
      ((tensorEval hA a).isDGAlgebra_fiberProduct (tensorEval hA b)) :=
  DGAlgHom.fiberProductLift (tensorEval (isDGAlgebra_gradedTensorGrading hA (isDGAlgebra K)) b)
    (dgTensorMap (tensorEval hA a) (DGAlgHom.id (isDGAlgebra K)))
    (tensorEval_comp_dgTensorMap_id (tensorEval hA a) b).symm

/-- The first component of the edge restriction evaluates the second coordinate. -/
@[simp]
theorem fiberProductFst_comp_tensorEdgeRestriction (hA : IsDGAlgebra 𝒜 dA) (a b : K) :
    ((tensorEval hA a).fiberProductFst (tensorEval hA b)).comp (tensorEdgeRestriction hA a b) =
      tensorEval (isDGAlgebra_gradedTensorGrading hA (isDGAlgebra K)) b := by
  simp [tensorEdgeRestriction]

/-- The second component of the edge restriction evaluates the first coordinate. -/
@[simp]
theorem fiberProductSnd_comp_tensorEdgeRestriction (hA : IsDGAlgebra 𝒜 dA) (a b : K) :
    ((tensorEval hA a).fiberProductSnd (tensorEval hA b)).comp (tensorEdgeRestriction hA a b) =
      dgTensorMap (tensorEval hA a) (DGAlgHom.id (isDGAlgebra K)) := by
  simp [tensorEdgeRestriction]

/-- The restriction to two adjacent edges is surjective, in arbitrary characteristic. A pair
`(p, q)` is the restriction of the sum of the constant extensions of `p` and `q`, minus the
constant extension of their common value at the corner. -/
theorem tensorEdgeRestriction_surjective (hA : IsDGAlgebra 𝒜 dA) (a b : K) :
    Function.Surjective (tensorEdgeRestriction hA a b) := by
  rintro ⟨⟨p, q⟩, hpq⟩
  rw [DGAlgHom.mem_fiberProduct] at hpq
  let ι := dgTensorIncludeLeft hA (isDGAlgebra K)
  let ι₁ := dgTensorIncludeLeft (isDGAlgebra_gradedTensorGrading hA (isDGAlgebra K))
    (isDGAlgebra K)
  let ι₂ := dgTensorMap ι (DGAlgHom.id (isDGAlgebra K))
  -- The two edge restrictions of the constant extension `ι₂ q` of `q`.
  have h₁ : tensorEval (isDGAlgebra_gradedTensorGrading hA (isDGAlgebra K)) b (ι₂ q) =
      ι (tensorEval hA b q) := by
    simpa only [DGAlgHom.comp_apply] using DFunLike.congr_fun (tensorEval_comp_dgTensorMap_id ι b) q
  have h₂ : dgTensorMap (tensorEval hA a) (DGAlgHom.id (isDGAlgebra K)) (ι₂ q) = q := by
    rw [← DGAlgHom.comp_apply, ← dgTensorMap_comp, tensorEval_comp_dgTensorIncludeLeft,
      DGAlgHom.comp_id, dgTensorMap_id, DGAlgHom.id_apply]
  refine ⟨ι₁ p + ι₂ q - ι₁ (ι (tensorEval hA a p)), Subtype.ext (Prod.ext ?_ ?_)⟩
  · rw [← DGAlgHom.fiberProductFst_apply, ← DGAlgHom.comp_apply,
      fiberProductFst_comp_tensorEdgeRestriction, map_sub, map_add, h₁, ← hpq]
    simp [ι₁]
  · rw [← DGAlgHom.fiberProductSnd_apply, ← DGAlgHom.comp_apply,
      fiberProductSnd_comp_tensorEdgeRestriction, map_sub, map_add, h₂]
    simp [ι₁, ι]

/-- In characteristic zero the restriction to two adjacent edges is a quasi-isomorphism. -/
theorem tensorEdgeRestriction_cohomologyMap_bijective [CharZero K] (hA : IsDGAlgebra 𝒜 dA)
    (a b : K) : Function.Bijective (tensorEdgeRestriction hA a b).cohomologyMap :=
  DGAlgHom.fiberProductLift_cohomologyMap_bijective (tensorEval_surjective hA b)
    (tensorEval_cohomologyMap_bijective hA b) (tensorEval_cohomologyMap_bijective _ b) _ _

end PolynomialInterval

open PolynomialInterval

variable {M : Type*} [Ring M] [Algebra K M] {ℳ : ℤ → Submodule K M} [GradedAlgebra ℳ]
  {dM : M →ₗ[K] M} {hM : IsDGAlgebra ℳ dM} {hA : IsDGAlgebra 𝒜 dA}
  {ι : Type*} [LinearOrder ι] [WellFoundedLT ι] {x : ι → M} {deg : ι → ℕ}

/-- **Transitivity of polynomial homotopy.** Over a field of characteristic zero, let `M` be free
graded-commutative on generators indexed by a well-ordered type, the differential of each lying in
the subalgebra generated by the earlier ones, and let `A` be graded-commutative. If `f₀` is
homotopic to `f₁` and `f₁` to `f₂`, as morphisms `M → A`, then `f₀` is homotopic to `f₂`. -/
theorem IsFreeGradedCommutative.homotopic_trans [CharZero K]
    (hx : IsFreeGradedCommutative ℳ x deg)
    (hd : ∀ i, dM (x i) ∈ Algebra.adjoin K (x '' Set.Iio i))
    (hAc : ∀ {p q : ℤ} {a b : A}, a ∈ 𝒜 p → b ∈ 𝒜 q → a * b = (p * q).negOnePow • (b * a))
    {f₀ f₁ f₂ : DGAlgHom hM hA} (h₀₁ : f₀.Homotopic f₁) (h₁₂ : f₁.Homotopic f₂) :
    f₀.Homotopic f₂ := by
  let := invertibleOfNonzero (two_ne_zero (α := K))
  obtain ⟨H₁, h₀, h₁⟩ := DGAlgHom.homotopic_iff.1 h₀₁
  obtain ⟨H₂, h₁', h₂⟩ := DGAlgHom.homotopic_iff.1 h₁₂
  -- Lift the pair of homotopies, on the edges `t = 0` and `s = 1`, to the square.
  obtain ⟨Φ, hΦ⟩ := hx.exists_dgAlgHom_comp_eq hd
    (mul_eq_negOnePow_smul_mul_of_mem_gradedTensorGrading
      (mul_eq_negOnePow_smul_mul_of_mem_gradedTensorGrading hAc
        mul_eq_negOnePow_smul_mul_of_mem_trivSqZeroExtGrading)
      mul_eq_negOnePow_smul_mul_of_mem_trivSqZeroExtGrading)
    (tensorEdgeRestriction hA 1 0) (tensorEdgeRestriction_surjective hA 1 0)
    (tensorEdgeRestriction_cohomologyMap_bijective hA 1 0)
    (DGAlgHom.fiberProductLift H₁ H₂ (h₁.trans h₁'.symm))
  have hΦ₁ : (tensorEval (isDGAlgebra_gradedTensorGrading hA (isDGAlgebra K)) 0).comp Φ = H₁ := by
    rw [← fiberProductFst_comp_tensorEdgeRestriction hA 1 0, DGAlgHom.comp_assoc, hΦ,
      DGAlgHom.fiberProductFst_comp_fiberProductLift]
  have hΦ₂ : (dgTensorMap (tensorEval hA 1) (DGAlgHom.id (isDGAlgebra K))).comp Φ = H₂ := by
    rw [← fiberProductSnd_comp_tensorEdgeRestriction hA 1 0, DGAlgHom.comp_assoc, hΦ,
      DGAlgHom.fiberProductSnd_comp_fiberProductLift]
  -- The ends of its diagonal are the corners `(0, 0)` and `(1, 1)`.
  refine DGAlgHom.homotopic_iff.2 ⟨(tensorDiagonal hA).comp Φ, ?_, ?_⟩
  · rw [← DGAlgHom.comp_assoc, tensorEval_comp_tensorDiagonal, DGAlgHom.comp_assoc, hΦ₁, h₀]
  · rw [← DGAlgHom.comp_assoc, tensorEval_comp_tensorDiagonal, ← tensorEval_comp_dgTensorMap_id,
      DGAlgHom.comp_assoc, hΦ₂, h₂]

/-- **Polynomial homotopy is an equivalence relation** on the morphisms from a Sullivan algebra to
a graded-commutative differential graded algebra, over a field of characteristic zero. -/
theorem IsSullivanAlgebra.equivalence_homotopic [CharZero K] (hM : IsDGAlgebra ℳ dM)
    (hA : IsDGAlgebra 𝒜 dA) (hx : IsSullivanAlgebra ℳ dM x deg)
    (hAc : ∀ {p q : ℤ} {a b : A}, a ∈ 𝒜 p → b ∈ 𝒜 q → a * b = (p * q).negOnePow • (b * a)) :
    Equivalence (DGAlgHom.Homotopic (hM := hM) (hA := hA)) where
  refl := .refl
  symm := .symm
  trans := hx.toIsFreeGradedCommutative.homotopic_trans hx.d_mem_adjoin hAc

end TauCeti
