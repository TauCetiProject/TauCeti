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
* `TauCeti.LieAlgebra.ExtendScalars.derivedSeries_one_eq_top_of_span_eq_top`: `A ⊗[R] L` is
  perfect if `L` is spanned by vectors with a multiple in the derived algebra, by a scalar that is
  a unit in `A`.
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

/-- **Perfectness of an extension of scalars, up to denominators.** Let `S` span the Lie algebra `L`
over `R`. If every `x ∈ S` has a multiple `r • x` in the derived algebra of `L` with `r` a unit in
`A`, then `A ⊗[R] L` is perfect. -/
theorem derivedSeries_one_eq_top_of_span_eq_top {S : Set L} (hS : Submodule.span R S = ⊤)
    (h : ∀ x ∈ S, ∃ r : R, IsUnit (algebraMap R A r) ∧ r • x ∈ derivedSeries R L 1) :
    derivedSeries A (A ⊗[R] L) 1 = ⊤ := by
  rw [derivedSeries_baseChange]
  set N := derivedSeries R L 1
  -- The vectors `x` for which `1 ⊗ x` lies in the extension of the derived algebra contain `S`.
  have hle : ⊤ ≤ ((N.baseChange A).toSubmodule.restrictScalars R).comap
      (TensorProduct.mk R A L 1) := by
    rw [← hS, Submodule.span_le]
    intro x hx
    obtain ⟨r, hr, hrx⟩ := h x hx
    have hmem := LieSubmodule.tmul_mem_baseChange_of_mem (↑hr.unit⁻¹ : A) hrx
    rwa [← TensorProduct.smul_tmul, Algebra.smul_def, hr.mul_val_inv] at hmem
  refine top_unique fun z _ ↦ ?_
  induction z using TensorProduct.inductionOn with
  | add y z hy hz => exact add_mem (hy trivial) (hz trivial)
  | tmul a x =>
    have h := (N.baseChange A).smul_mem a (hle (Submodule.mem_top (x := x)))
    rwa [TensorProduct.mk_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one] at h

end ExtendScalars

end TauCeti.LieAlgebra
