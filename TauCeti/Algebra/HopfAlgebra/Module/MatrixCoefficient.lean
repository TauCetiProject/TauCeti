/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.Module.MatrixCoefficient
public import TauCeti.Algebra.HopfAlgebra.Module.Dual.Basic

/-!
# Matrix coefficients composed with the antipode

Let `H` be a Hopf algebra over a commutative semiring `R` with antipode `S`, and `M` an
`H`-module. Precomposing a matrix coefficient `c_{φ,m}(a) = φ (a • m)` of `M` with `S` gives a
matrix coefficient of the contragredient module `TauCeti.BialgebraModule.Dual R H M`, on which
`a` acts by `(a • φ)(m) = φ (S(a) • m)`: with `ev_m` the evaluation at `m`,

`c_{φ,m} ∘ S = c_{ev_m, φ}`.

So the span of the matrix coefficients of a family of modules closed under contragredients is
stable under precomposition with the antipode. Together with the multiplicativity of matrix
coefficients in `TauCeti.Algebra.Bialgebra.Module.MatrixCoefficient`, this is the closure of the
representative functions of a Hopf algebra under its transposed antipode.

## Main results

* `TauCeti.ConvolutionDual.matrixCoefficient_dual`: `c_{ev_m, φ} = c_{φ,m} ∘ S`.
* `TauCeti.ConvolutionDual.comp_antipode_mem_matrixCoefficientSubmodule_dual`: precomposition with
  the antipode maps the matrix coefficients of `M` into those of its contragredient.
* `TauCeti.ConvolutionDual.comp_antipode_mem_iSup_matrixCoefficientSubmodule` and
  `TauCeti.ConvolutionDual.comp_antipode_mem_matrixCoefficientSubalgebra`: over a field, the span
  of the matrix coefficients of a family of modules closed under contragredients is stable under
  precomposition with the antipode.

## References

* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1996,
  §7.11.
* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer, 1995, Section III.5,
  for the contragredient action.
-/

public section

namespace TauCeti.ConvolutionDual

open BialgebraModule

section CommSemiring

variable {R : Type*} (H : Type*) {M : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
  [AddCommMonoid M] [Module R M] [Module H M] [IsScalarTower R H M]

/-- The matrix coefficient of the contragredient module at a functional `φ`, for evaluation at
`m`, is the matrix coefficient `c_{φ,m}` precomposed with the antipode. -/
theorem matrixCoefficient_dual (φ : Module.Dual R M) (m : M) :
    matrixCoefficient H (Module.Dual.eval R M m ∘ₗ (dualEquiv R H M).toLinearMap)
        ((dualEquiv R H M).symm φ) =
      WithConv.toConv ((matrixCoefficient H φ m).ofConv ∘ₗ HopfAlgebra.antipode R) :=
  WithConv.ofConv_injective <| LinearMap.ext fun a => by simp

/-- Precomposition with the antipode sends the span of the matrix coefficients of `M` into the
span of the matrix coefficients of its contragredient module. -/
theorem comp_antipode_mem_matrixCoefficientSubmodule_dual {c : ConvolutionDual R H}
    (hc : c ∈ matrixCoefficientSubmodule R H M) :
    WithConv.toConv (c.ofConv ∘ₗ HopfAlgebra.antipode R) ∈
      matrixCoefficientSubmodule R H (Dual R H M) := by
  induction hc using matrixCoefficientSubmodule_induction with
  | coeff φ m =>
    rw [← matrixCoefficient_dual]
    exact matrixCoefficient_mem_submodule H _ _
  | zero => simp
  | add c d _ _ hc hd =>
    simpa [LinearMap.add_comp] using Submodule.add_mem _ hc hd
  | smul r c _ hc =>
    simpa [WithConv.ofConv_smul, LinearMap.smul_comp] using Submodule.smul_mem _ r hc

end CommSemiring

section Family

variable {K H ι : Type*} [Field K] [Semiring H] [HopfAlgebra K H] {M : ι → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] [∀ i, Module H (M i)]
  [∀ i, IsScalarTower K H (M i)]

/-- If the contragredient of every member of the family `M` embeds into a member, the span of
the matrix coefficients of the family is stable under precomposition with the antipode. -/
theorem comp_antipode_mem_iSup_matrixCoefficientSubmodule
    (hdual : ∀ i, ∃ j, ∃ f : Dual K H (M i) →ₗ[H] M j, Function.Injective f)
    {c : ConvolutionDual K H} (hc : c ∈ ⨆ i, matrixCoefficientSubmodule K H (M i)) :
    WithConv.toConv (c.ofConv ∘ₗ HopfAlgebra.antipode K) ∈
      ⨆ i, matrixCoefficientSubmodule K H (M i) := by
  induction hc using Submodule.iSup_induction' with
  | mem i c hc =>
    obtain ⟨j, f, hf⟩ := hdual i
    exact (le_iSup (fun i => matrixCoefficientSubmodule K H (M i)) j)
      (matrixCoefficientSubmodule_le_of_injective H f hf
        (comp_antipode_mem_matrixCoefficientSubmodule_dual H hc))
  | zero => simp
  | add c d _ _ hc hd => simpa [LinearMap.add_comp] using Submodule.add_mem _ hc hd

/-- If the contragredient of every member of the family `M` embeds into a member, the subalgebra
spanned by the matrix coefficients of the family is stable under precomposition with the
antipode. With `TauCeti.ConvolutionDual.isSubcoalgebra_matrixCoefficientSubalgebra`, this makes it
a Hopf algebra by `TauCeti.ConvolutionDual.IsSubcoalgebra.hopfAlgebra`: the Hopf algebra of
representative functions of the family. -/
theorem comp_antipode_mem_matrixCoefficientSubalgebra
    (hunit : ∃ i, ∃ f : Trivial K H →ₗ[H] M i, Function.Injective f)
    (htensor : ∀ i j, ∃ k, ∃ f : Tensor K H (M i) (M j) →ₗ[H] M k, Function.Injective f)
    (hdual : ∀ i, ∃ j, ∃ f : Dual K H (M i) →ₗ[H] M j, Function.Injective f)
    (c : ConvolutionDual K H) (hc : c ∈ matrixCoefficientSubalgebra hunit htensor) :
    WithConv.toConv (c.ofConv ∘ₗ HopfAlgebra.antipode K) ∈
      matrixCoefficientSubalgebra hunit htensor := by
  rw [mem_matrixCoefficientSubalgebra] at hc ⊢
  exact comp_antipode_mem_iSup_matrixCoefficientSubmodule hdual hc

end Family

end TauCeti.ConvolutionDual
