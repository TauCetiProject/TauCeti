/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.MatrixReciprocity.Basic
import TauCeti.Algebra.QuadraticAlgebra.PeriodMatrix
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.MatrixReciprocity.Frobenius
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RootsOfUnity
import TauCeti.NumberTheory.NumberField.TotallyPositive
import TauCeti.NumberTheory.QuadraticOrder.Reduction
import TauCeti.RingTheory.Ideal.Quotient.Representative

/-!
# Multiplication matrices act on roots of unity through their determinant

Let `K` be a totally complex number field, for instance an imaginary quadratic field, with a ring
isomorphism `e : 𝓞 K ≃+* QuadraticAlgebra ℤ a b`, and let `N ≥ 1`. The ray class field `K_(N)`
contains the `N`-th roots of unity
(`TauCeti.ClassFieldTheory.mem_rayClassField_spanNat_of_pow_eq_one`), and a level-`N`
multiplication matrix `M` acts on them through its determinant:

`σ_M ζ = ζ ^ det M`,

where `σ_M = TauCeti.ClassFieldTheory.periodMatrixArtinHom e N M` is the automorphism of `K_(N)`
over the Hilbert class field induced by `M`
(`TauCeti.ClassFieldTheory.periodMatrixArtinHom_apply_of_pow_eq_one`). Indeed `M` is the matrix of
a residue unit `x mod N`, `σ_M` is the Artin symbol of the ideal `(x)`, which raises roots of unity
to the power `𝔑(x) = N(x)`, and `det M ≡ N(x) mod N`.

This is the reciprocity law at a CM point on the constant functions of the field of level-`N`
modular functions: there the matrix `M` acts on the Fourier coefficients in `ℚ(ζ_N)` through
`diag(1, det M)`, which sends `ζ_N` to `ζ_N ^ det M`.

## References

* D. H. Shin, *Generation of class fields by Siegel–Ramachandra invariants*, §2.
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, §6.
-/

public section

open NumberField QuadraticAlgebra TauCeti.GlobalNumberFields
open scoped NumberField

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K]

/-- **Multiplication matrices act on roots of unity through their determinant.** For a totally
complex field `K` with `e : 𝓞 K ≃+* QuadraticAlgebra ℤ a b`, the automorphism of `K_(N)` over
`H_K` induced by a level-`N` multiplication matrix `M` raises every `N`-th root of unity of
`K_(N)` to the power `det M`. -/
theorem periodMatrixArtinHom_apply_of_pow_eq_one [IsTotallyComplex K] {a b : ℤ}
    (e : 𝓞 K ≃+* QuadraticAlgebra ℤ a b) (N : ℕ) [NeZero N]
    [Algebra (hilbertClassField K) (rayClassField (Modulus.spanNat K N))]
    [IsScalarTower K (hilbertClassField K) (rayClassField (Modulus.spanNat K N))]
    (M : periodMatrixGroup (a : ZMod N) (b : ZMod N))
    {ζ : rayClassField (Modulus.spanNat K N)} (hζ : ζ ^ N = 1) :
    periodMatrixArtinHom e N M ζ =
      ζ ^ ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)).det.val := by
  -- A nonzero integral lift `x` of the residue unit with multiplication matrix `M`.
  obtain ⟨x, hx0, hx⟩ := Ideal.Quotient.exists_ne_zero_mk_eq
    (mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr (NeZero.ne N)))
    ((unitsQuotientSpanNatCastPeriodEquivOfRingEquiv e N).symm M : 𝓞 K ⧸ Ideal.span {(N : 𝓞 K)})
  -- `M` is the reduction modulo `N` of the multiplication matrix of `e x`.
  have hM := (mk_eq_coe_unitsQuotientSpanNatCastPeriodEquivOfRingEquiv_symm_iff e N x M).mp hx
  have hJ := span_singleton_mem_integralIdealsPrimeTo_spanNat_of_periodMulMatrix_eq e N hx0 hM
  -- `σ_M` is the Artin symbol of `(x)`, which raises roots of unity to the power `𝔑(x)`.
  rw [← AlgEquiv.restrictScalars_apply K,
    restrictScalars_periodMatrixArtinHom_eq_rayClassArtinEquiv_idealClass e N hM hJ,
    rayClassArtinEquiv_idealClass_apply_of_pow_eq_one (Modulus.spanNat_finitePart N).le _ hζ]
  -- So `det M` is the reduction of `N(e x) = N(x) = 𝔑(x)`.
  have hnorm : (e x).periodMulMatrix.det = Algebra.norm ℤ x := by
    rw [det_periodMulMatrix, ← Algebra.norm_quadraticAlgebra_apply, ← e.coe_toIntAlgEquiv,
      Algebra.norm_eq_of_algEquiv]
  have hdet : ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)).det =
      (Ideal.absNorm (Ideal.span {x}) : ZMod N) := by
    rw [← hM, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hnorm,
      ← RingOfIntegers.natCast_absNorm_span_singleton_of_isTotallyComplex]
    simp
  rw [hdet, ZMod.val_natCast, ← pow_eq_pow_mod _ hζ]

end TauCeti.ClassFieldTheory
