/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Algebra.Lie.Solvable

/-!
# Brackets in the extension of scalars of a perfect Lie algebra

Let `L` be a perfect Lie algebra over `R`, that is `⁅L, L⁆ = L`, and let `A` be a commutative
`R`-algebra. In the extension of scalars `A ⊗[R] L`, every tensor `(a * b) ⊗ x` is an `R`-linear
combination of brackets `⁅a ⊗ y, b ⊗ z⁆`, because `x` is a combination of brackets `⁅y, z⁆` and
`⁅a ⊗ y, b ⊗ z⁆ = (a * b) ⊗ ⁅y, z⁆`. The coefficient factorization `a * b` is arbitrary, which is
what lets loop and current algebras split a mode or a current of high order into brackets of
modes or currents of lower order.

## Main results

* `TauCeti.LieAlgebra.mem_span_lie_of_derivedSeries_one_eq_top`: a perfect Lie algebra is the
  `R`-span of its brackets; `TauCeti.LieAlgebra.derivedSeries_one_eq_top_of_le_span_lie` is the
  converse.
* `TauCeti.LieAlgebra.ExtendScalars.mul_tmul_mem_span_lie`: for perfect `L`, `(a * b) ⊗ x` lies in
  the `R`-span of the brackets `⁅a ⊗ y, b ⊗ z⁆`.
-/

public section

open scoped TensorProduct

namespace TauCeti.LieAlgebra

open _root_.LieAlgebra

variable {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A] [LieRing L] [LieAlgebra R L]

/-- **A perfect Lie algebra is spanned by its brackets**: if `⁅L, L⁆ = L`, then every element of `L`
is an `R`-linear combination of brackets `⁅y, z⁆`. -/
theorem mem_span_lie_of_derivedSeries_one_eq_top (hL : derivedSeries R L 1 = ⊤) (x : L) :
    x ∈ Submodule.span R {⁅y, z⁆ | (y : L) (z : L)} := by
  rw [← coe_derivedSeries_one_eq, LieIdeal.toLieSubalgebra_toSubmodule, hL]
  exact Submodule.mem_top

/-- **A Lie algebra spanned by its brackets is perfect**: the converse of
`mem_span_lie_of_derivedSeries_one_eq_top`. -/
theorem derivedSeries_one_eq_top_of_le_span_lie
    (h : ⊤ ≤ Submodule.span R {⁅y, z⁆ | (y : L) (z : L)}) : derivedSeries R L 1 = ⊤ := by
  rw [← LieSubmodule.toSubmodule_eq_top, ← LieIdeal.toLieSubalgebra_toSubmodule,
    coe_derivedSeries_one_eq]
  exact top_le_iff.mp h

/-- A linear map out of a perfect Lie algebra vanishes if it kills all brackets. -/
theorem _root_.LinearMap.apply_eq_zero_of_lie_eq_zero {M : Type*} [AddCommMonoid M] [Module R M]
    (f : L →ₗ[R] M) (hL : derivedSeries R L 1 = ⊤) (hf : ∀ a b : L, f ⁅a, b⁆ = 0) (x : L) :
    f x = 0 := by
  have h : Submodule.span R {⁅a, b⁆ | (a : L) (b : L)} ≤ f.ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, b, rfl⟩
    exact LinearMap.mem_ker.mpr (hf a b)
  exact LinearMap.mem_ker.mp (h (mem_span_lie_of_derivedSeries_one_eq_top hL x))

namespace ExtendScalars

/-- **Tensors over a perfect Lie algebra are sums of brackets with prescribed coefficients.** If
`L` is perfect, then for all coefficients `a` and `b` every tensor `(a * b) ⊗ x` is an `R`-linear
combination of brackets `⁅a ⊗ y, b ⊗ z⁆`. -/
theorem mul_tmul_mem_span_lie (hL : derivedSeries R L 1 = ⊤) (a b : A) (x : L) :
    ((a * b) ⊗ₜ x : A ⊗[R] L) ∈
      Submodule.span R {u | ∃ y z : L, ⁅(a ⊗ₜ y : A ⊗[R] L), b ⊗ₜ z⁆ = u} := by
  induction mem_span_lie_of_derivedSeries_one_eq_top hL x using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨y, z, rfl⟩ := hu
    exact Submodule.subset_span ⟨y, z, ExtendScalars.bracket_tmul ..⟩
  | zero => simp
  | add u v _ _ hu hv => simpa only [TensorProduct.tmul_add] using Submodule.add_mem _ hu hv
  | smul r u _ hu => simpa only [TensorProduct.tmul_smul] using Submodule.smul_mem _ r hu

end ExtendScalars

end TauCeti.LieAlgebra
