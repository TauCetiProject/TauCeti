/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.GramSchmidt.LLL.Basic
import TauCeti.Analysis.InnerProductSpace.CompleteSquare
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Swap

/-!
# The exchange step of the LLL algorithm

Let `c` be an ordered family in a real inner product space with Gram–Schmidt residuals `c*ᵢ` and
coefficients `μᵢⱼ = lllCoefficient c i j`, and let `j ⋖ k`. After the exchange of `cⱼ` and `cₖ` the
residual at `j` is `c*ₖ + μₖⱼ c*ⱼ`. This expresses
`InnerProductSpace.gramSchmidt_comp_swap_left_eq_add_starProjection` in the coefficients used by the
reduction algorithm of Lenstra, Lenstra and Lovász.

## Main results

* `InnerProductSpace.gramSchmidt_comp_swap_left`: the residual at `j` after the exchange.
* `InnerProductSpace.norm_gramSchmidt_comp_swap_left_sq`: its squared length.

## References

* J. von zur Gathen, J. Gerhard, *Modern Computer Algebra*, Lemma 16.13, pp. 481–482.
* A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534: (1.22), p. 520.
-/

public section

namespace InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]

/-- After the exchange of the adjacent vectors `c j` and `c k`, the Gram–Schmidt residual at `j` is
`c*ₖ + μₖⱼ c*ⱼ`. -/
theorem gramSchmidt_comp_swap_left (c : ι → E) {j k : ι} (hjk : j ⋖ k) :
    gramSchmidt ℝ (c ∘ Equiv.swap j k) j =
      gramSchmidt ℝ c k + lllCoefficient c k j • gramSchmidt ℝ c j := by
  rw [gramSchmidt_comp_swap_left_eq_add_starProjection c hjk, Submodule.starProjection_singleton,
    lllCoefficient_def, real_inner_comm, RCLike.ofReal_real_eq_id, id]

/-- After the exchange of the adjacent vectors `c j` and `c k`, the squared length of the
Gram–Schmidt residual at `j` is `‖c*ₖ‖² + μₖⱼ² ‖c*ⱼ‖²`. -/
theorem norm_gramSchmidt_comp_swap_left_sq (c : ι → E) {j k : ι} (hjk : j ⋖ k) :
    ‖gramSchmidt ℝ (c ∘ Equiv.swap j k) j‖ ^ 2 =
      ‖gramSchmidt ℝ c k‖ ^ 2 + lllCoefficient c k j ^ 2 * ‖gramSchmidt ℝ c j‖ ^ 2 := by
  rw [gramSchmidt_comp_swap_left c hjk, TauCeti.norm_add_smul_sq_real_inner,
    gramSchmidt_orthogonal ℝ c hjk.lt.ne', mul_zero, add_zero]

end InnerProductSpace
