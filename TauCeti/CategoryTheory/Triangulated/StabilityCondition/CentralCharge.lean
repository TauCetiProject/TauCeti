/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Topology.Algebra.Module.NegDefKernel
public import TauCeti.Topology.Algebra.PointwiseTopology.Module
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Central charges with negative definite kernel

A central charge on a lattice `Λ` is an additive map `W : Λ →+ ℂ`; its real-linear extension is
`W_ℝ = W.toIntLinearMap.liftBaseChange ℝ : ℝ ⊗[ℤ] Λ →ₗ[ℝ] ℂ`. In the support property of a
Bridgeland stability condition (Bayer–Macrì–Stellari, Definition A.3; Bayer, Definition 1.1), a
quadratic form `Q` on `ℝ ⊗[ℤ] Λ` is required to be negative definite on the kernel of the central
charge. For a fixed `Q`, the central charges satisfying this condition form the set
`TauCeti.negDefKernelCharges Q`. The effective deformation theorem (Bayer–Macrì–Stellari,
Proposition A.5; Bayer, Theorem 1.2) lifts paths of central charges that stay inside it.

For `Λ` finitely generated, `TauCeti.negDefKernelCharges Q` is open in `Λ →+ ℂ` for the topology
of pointwise convergence (`TauCeti.isOpen_negDefKernelCharges`). It contains every central charge
whose real-linear extension is injective, whatever `Q` is
(`TauCeti.mem_negDefKernelCharges_of_injective`).

## Main definitions

* `TauCeti.negDefKernelCharges`: the central charges whose kernel is `Q`-negative definite.

## Main results

* `TauCeti.isOpen_negDefKernelCharges`: this set is open.

## References

* A. Bayer, E. Macrì, P. Stellari, *The space of stability conditions on abelian threefolds, and
  on some Calabi–Yau threefolds*, Invent. Math. 206 (2016), Appendix A.
* A. Bayer, *A short proof of the deformation property of Bridgeland stability conditions*,
  Math. Ann. 375 (2019), §§1–2.
-/

public section

open scoped TauCeti.PointwiseTopology TensorProduct

namespace TauCeti

variable {Λ : Type*} [AddCommGroup Λ]

/-- The central charges `W : Λ →+ ℂ` whose kernel is negative definite for the quadratic form `Q`
on `ℝ ⊗[ℤ] Λ`: `Q x < 0` for every nonzero `x` in the kernel of the real-linear extension
`W_ℝ = W.toIntLinearMap.liftBaseChange ℝ` of `W`. -/
def negDefKernelCharges (Q : QuadraticForm ℝ (ℝ ⊗[ℤ] Λ)) : Set (Λ →+ ℂ) :=
  {W | ∀ x : ℝ ⊗[ℤ] Λ, W.toIntLinearMap.liftBaseChange ℝ x = 0 → x ≠ 0 → Q x < 0}

@[simp]
theorem mem_negDefKernelCharges {Q : QuadraticForm ℝ (ℝ ⊗[ℤ] Λ)} {W : Λ →+ ℂ} :
    W ∈ negDefKernelCharges Q ↔
      ∀ x : ℝ ⊗[ℤ] Λ, W.toIntLinearMap.liftBaseChange ℝ x = 0 → x ≠ 0 → Q x < 0 :=
  Iff.rfl

/-- A central charge whose real-linear extension is injective has negative definite kernel for
every quadratic form, since its kernel is zero. -/
theorem mem_negDefKernelCharges_of_injective (Q : QuadraticForm ℝ (ℝ ⊗[ℤ] Λ)) {W : Λ →+ ℂ}
    (hW : Function.Injective (W.toIntLinearMap.liftBaseChange ℝ)) :
    W ∈ negDefKernelCharges Q := fun x hx hx₀ ↦
  absurd ((injective_iff_map_eq_zero _).1 hW x hx) hx₀

/-- **The central charges with negative definite kernel form an open set.** For a finitely
generated abelian group `Λ` and a quadratic form `Q` on `ℝ ⊗[ℤ] Λ`, the central charges
`W : Λ →+ ℂ` whose kernel is `Q`-negative definite form an open subset of `Λ →+ ℂ` for the
topology of pointwise convergence. -/
theorem isOpen_negDefKernelCharges [Module.Finite ℤ Λ] (Q : QuadraticForm ℝ (ℝ ⊗[ℤ] Λ)) :
    IsOpen (negDefKernelCharges Q) :=
  QuadraticMap.isOpen_setOf_negDef_on_ker Q
    (AddMonoidHom.continuous_toIntLinearMap_liftBaseChange_apply ℝ)

end TauCeti
