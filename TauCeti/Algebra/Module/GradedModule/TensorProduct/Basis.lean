/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Basis
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Homogeneous bases of tensor products of graded modules

If `bᵢ` is a homogeneous basis of a graded module `M`, with `bᵢ` of degree `dᵢ`, and `cⱼ` a
homogeneous basis of `N`, with `cⱼ` of degree `eⱼ`, then the basis `bᵢ ⊗ cⱼ` of `M ⊗ N` is
homogeneous for the total-degree grading, with `bᵢ ⊗ cⱼ` of degree `dᵢ + eⱼ`. Counting basis
vectors degree by degree, the graded dimension of a tensor product of finite-dimensional graded
vector spaces is the product of their graded dimensions.
-/

public section

noncomputable section

namespace TauCeti.InternalGrading

open scoped TensorProduct

section Basis

variable {R M N ι α β : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [DecidableEq ι] [Add ι] (G : InternalGrading R M ι) (H : InternalGrading R N ι)
  {b : Module.Basis α R M} {c : Module.Basis β R N} {d : α → ι} {e : β → ι}

/-- The tensor product of homogeneous bases is homogeneous for the total-degree grading. -/
theorem basis_tensorProduct_mem_tensorProduct (hb : ∀ a, b a ∈ G.piece (d a))
    (hc : ∀ a, c a ∈ H.piece (e a)) (ab : α × β) :
    b.tensorProduct c ab ∈ (G.tensorProduct H).piece (d ab.1 + e ab.2) := by
  rw [Module.Basis.tensorProduct_apply']
  exact G.tmul_mem_tensorProduct H (hb ab.1) (hc ab.2)

end Basis

section GradedDimension

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  [Module.Finite K M] [Module.Finite K N] (G : InternalGrading K M ℤ) (H : InternalGrading K N ℤ)

/-- **The graded dimension of a tensor product is the product of the graded dimensions**, for
finite-dimensional graded vector spaces. -/
theorem gradedDimension_tensorProduct :
    gradedDimension K (fun p ↦ (G.tensorProduct H).piece p)
        (G.tensorProduct H).hasFiniteLaurentSupport =
      gradedDimension K (fun p ↦ G.piece p) G.hasFiniteLaurentSupport *
        gradedDimension K (fun p ↦ H.piece p) H.hasFiniteLaurentSupport := by
  -- Homogeneous bases collected from bases of the pieces.
  let b := G.isInternal.collectedBasis fun p ↦ Module.Free.chooseBasis K (G.piece p)
  let c := H.isInternal.collectedBasis fun p ↦ Module.Free.chooseBasis K (H.piece p)
  have hb := G.isInternal.collectedBasis_mem fun p ↦ Module.Free.chooseBasis K (G.piece p)
  have hc := H.isInternal.collectedBasis_mem fun p ↦ Module.Free.chooseBasis K (H.piece p)
  have : Finite _ := Module.Finite.finite_basis b
  have := Fintype.ofFinite (Σ p, Module.Free.ChooseBasisIndex K (G.piece p))
  have : Finite _ := Module.Finite.finite_basis c
  have := Fintype.ofFinite (Σ p, Module.Free.ChooseBasisIndex K (H.piece p))
  rw [(G.tensorProduct H).gradedDimension_eq_sum_basis (b.tensorProduct c)
      (fun ab ↦ ab.1.1 + ab.2.1) (basis_tensorProduct_mem_tensorProduct G H hb hc),
    G.gradedDimension_eq_sum_basis b Sigma.fst hb, H.gradedDimension_eq_sum_basis c Sigma.fst hc,
    Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
  simp_rw [LaurentPolynomial.T_add]

end GradedDimension

end TauCeti.InternalGrading
