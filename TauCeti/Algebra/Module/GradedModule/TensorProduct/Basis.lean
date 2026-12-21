/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Basis
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic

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

variable {R M N α β : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (G : InternalGrading R M ℤ) (H : InternalGrading R N ℤ)
  {b : Module.Basis α R M} {c : Module.Basis β R N} {d : α → ℤ} {e : β → ℤ}

/-- The tensor product of homogeneous bases is homogeneous for the total-degree grading. -/
theorem basis_tensorProduct_mem_tensorProduct (hb : ∀ a, b a ∈ G.piece (d a))
    (hc : ∀ a, c a ∈ H.piece (e a)) (ab : α × β) :
    b.tensorProduct c ab ∈ (G.tensorProduct H).piece (d ab.1 + e ab.2) := by
  rw [Module.Basis.tensorProduct_apply']
  exact G.tmul_mem_tensorProduct H (hb ab.1) (hc ab.2)

end Basis

section GradedDimension

variable {K M N α β : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N]
  [Module K N] [Finite α] [Finite β] (G : InternalGrading K M ℤ) (H : InternalGrading K N ℤ)
  {b : Module.Basis α K M} {c : Module.Basis β K N} {d : α → ℤ} {e : β → ℤ}

/-- **The graded dimension of a tensor product is the product of the graded dimensions**, for
graded vector spaces with finite homogeneous bases. -/
theorem gradedDimension_tensorProduct (hb : ∀ a, b a ∈ G.piece (d a))
    (hc : ∀ a, c a ∈ H.piece (e a)) (hG : HasFiniteLaurentSupport K fun p ↦ G.piece p)
    (hH : HasFiniteLaurentSupport K fun p ↦ H.piece p)
    (hGH : HasFiniteLaurentSupport K fun p ↦ (G.tensorProduct H).piece p) :
    gradedDimension K (fun p ↦ (G.tensorProduct H).piece p) hGH =
      gradedDimension K (fun p ↦ G.piece p) hG * gradedDimension K (fun p ↦ H.piece p) hH := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [(G.tensorProduct H).gradedDimension_eq_sum_basis (b.tensorProduct c)
      (fun ab ↦ d ab.1 + e ab.2) (basis_tensorProduct_mem_tensorProduct G H hb hc) hGH,
    G.gradedDimension_eq_sum_basis b d hb hG, H.gradedDimension_eq_sum_basis c e hc hH,
    Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
  simp_rw [LaurentPolynomial.T_add]

end GradedDimension

end TauCeti.InternalGrading
