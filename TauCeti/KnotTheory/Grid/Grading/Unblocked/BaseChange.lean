/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.Chain.BaseChange
public import TauCeti.KnotTheory.Grid.Grading.Unblocked.MonomialDegree

/-!
# Base change for monomial-degree supported submodules of `GC⁻`

Extending scalars from a commutative semiring `F` to an `F`-algebra `R` identifies `R ⊗[F] GC⁻(F)`
with `GC⁻(R)` (`GridChainMinus.baseChangeChainEquiv` in `TauCeti.KnotTheory.Grid.Chain.BaseChange`).
This file records the corresponding scalar extension on each monomial-degree supported submodule
(`GridChainMinus.baseChangeSupportedEquiv`), sending each monomial basis element to the
corresponding basis element over `R`, together with its compatibility with the inclusion into `GC⁻`
(`GridChainMinus.coe_baseChangeSupportedEquiv_comp_eq`). Because it matches the base change of the
unblocked differential, the cycle-finiteness results in
`TauCeti.KnotTheory.Grid.Grading.Unblocked.Finite` transfer from `ZMod 2` to every commutative
ring of characteristic two.

## Main definitions

* `TauCeti.GridChainMinus.baseChangeSupportedEquiv`: scalar extension of `monomialDegreeSupported`
  along `F →+* R`.

## Main results

* `TauCeti.GridChainMinus.baseChangeSupportedEquiv_tmul_basis`,
  `TauCeti.GridChainMinus.baseChangeSupportedEquiv_symm_basis`,
  `TauCeti.GridChainMinus.coe_baseChangeSupportedEquiv_apply`: evaluation of
  `baseChangeSupportedEquiv` and its inverse on basis elements, and compatibility with
  `baseChangeChainEquiv` under coercion to `GC⁻`.
-/

public section

namespace TauCeti

open MvPolynomial
open scoped TensorProduct

namespace GridChainMinus

section Semiring

variable {n : ℕ} (F R : Type*) [CommSemiring F] [CommSemiring R] [Algebra F R]

/-- Scalar extension of the supported submodule `monomialDegreeSupported F deg S` along an
algebra map `F →+* R`, sending each monomial basis element to the corresponding basis element over
`R`. -/
noncomputable def baseChangeSupportedEquiv {ι : Type*}
    (deg : GridState n → (Fin n →₀ ℕ) → ι) (S : Set ι) :
    R ⊗[F] monomialDegreeSupported F deg S ≃ₗ[R] monomialDegreeSupported R deg S :=
  ((monomialDegreeSupportedBasis F deg S).baseChange R).equiv
    (monomialDegreeSupportedBasis R deg S) (Equiv.refl _)

/-- Scalar extension of a supported submodule sends `r ⊗ₜ[F]` of a supported basis element to
`r` times the corresponding supported basis element over `R`. -/
@[simp]
theorem baseChangeSupportedEquiv_tmul_basis {F R : Type*} [CommSemiring F] [CommSemiring R]
    [Algebra F R] {ι : Type*} (deg : GridState n → (Fin n →₀ ℕ) → ι) (S : Set ι) (r : R)
    (i : {ix : Σ _ : GridState n, Fin n →₀ ℕ // deg ix.fst ix.snd ∈ S}) :
    baseChangeSupportedEquiv F R deg S (r ⊗ₜ[F] monomialDegreeSupportedBasis F deg S i) =
      r • monomialDegreeSupportedBasis R deg S i := by
  calc
    baseChangeSupportedEquiv F R deg S (r ⊗ₜ[F] monomialDegreeSupportedBasis F deg S i)
      = baseChangeSupportedEquiv F R deg S
          (r • ((1 : R) ⊗ₜ[F] monomialDegreeSupportedBasis F deg S i)) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    _ = r • baseChangeSupportedEquiv F R deg S
          (((monomialDegreeSupportedBasis F deg S).baseChange R) i) := by
        rw [map_smul, Module.Basis.baseChange_apply]
    _ = r • monomialDegreeSupportedBasis R deg S i := by
        rw [baseChangeSupportedEquiv, Module.Basis.equiv_apply, Equiv.refl_apply]

/-- The inverse scalar extension of a supported submodule sends a supported basis element over `R`
to `1 ⊗ₜ[F]` of the corresponding supported basis element over `F`. -/
@[simp]
theorem baseChangeSupportedEquiv_symm_basis {F R : Type*} [CommSemiring F] [CommSemiring R]
    [Algebra F R] {ι : Type*} (deg : GridState n → (Fin n →₀ ℕ) → ι) (S : Set ι)
    (i : {ix : Σ _ : GridState n, Fin n →₀ ℕ // deg ix.fst ix.snd ∈ S}) :
    (baseChangeSupportedEquiv F R deg S).symm (monomialDegreeSupportedBasis R deg S i) =
      1 ⊗ₜ[F] monomialDegreeSupportedBasis F deg S i := by
  simp [LinearEquiv.symm_apply_eq]

/-- Extending scalars on a supported submodule agrees with extending scalars on `GC⁻` under the
submodule inclusion. -/
theorem coe_baseChangeSupportedEquiv_comp_eq {ι : Type*}
    (deg : GridState n → (Fin n →₀ ℕ) → ι) (S : Set ι) :
    (monomialDegreeSupported R deg S).subtype.comp
        (baseChangeSupportedEquiv F R deg S).toLinearMap =
      (baseChangeChainEquiv n F R).toLinearMap.comp
        ((monomialDegreeSupported F deg S).subtype.baseChange R) := by
  refine ((monomialDegreeSupportedBasis F deg S).baseChange R).ext fun i ↦ ?_
  simp

/-- Coercing `baseChangeSupportedEquiv F R deg S x` into `GC⁻` agrees with applying
`baseChangeChainEquiv` to the inclusion of `x`. -/
@[simp]
theorem coe_baseChangeSupportedEquiv_apply {F R : Type*} [CommSemiring F] [CommSemiring R]
    [Algebra F R] {ι : Type*} (deg : GridState n → (Fin n →₀ ℕ) → ι) (S : Set ι)
    (x : R ⊗[F] monomialDegreeSupported F deg S) :
    ((baseChangeSupportedEquiv F R deg S x : monomialDegreeSupported R deg S) :
        GridChainMinus R n) =
      baseChangeChainEquiv n F R (((monomialDegreeSupported F deg S).subtype.baseChange R) x) :=
  LinearMap.congr_fun (coe_baseChangeSupportedEquiv_comp_eq F R deg S) x

end Semiring

end GridChainMinus

end TauCeti
