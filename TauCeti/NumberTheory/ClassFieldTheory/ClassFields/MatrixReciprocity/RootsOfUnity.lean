/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.MatrixReciprocity.Basic
import TauCeti.Algebra.QuadraticAlgebra.PeriodMatrix
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RootsOfUnity
import TauCeti.NumberTheory.NumberField.Global.RayClass.PurelyFinite
import TauCeti.NumberTheory.NumberField.TotallyPositive
import TauCeti.NumberTheory.QuadraticOrder.Reduction
import TauCeti.RingTheory.Ideal.Quotient.Coprime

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
  set u := (unitsQuotientSpanNatCastPeriodEquivOfRingEquiv e N).symm M
  -- A nonzero integral lift `x` of the residue unit with multiplication matrix `M`.
  obtain ⟨x, hx0, hx⟩ : ∃ x : 𝓞 K, x ≠ 0 ∧
      Ideal.Quotient.mk (Ideal.span {(N : 𝓞 K)}) x = u := by
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (u : 𝓞 K ⧸ Ideal.span {(N : 𝓞 K)})
    by_cases h0 : x = 0
    · refine ⟨N, Nat.cast_ne_zero.mpr (NeZero.ne N), ?_⟩
      rw [← hx, h0, Ideal.Quotient.eq, sub_zero]
      exact Ideal.mem_span_singleton_self _
    · exact ⟨x, h0, hx⟩
  have hJ : Ideal.span {x} ∈ integralIdealsPrimeTo (Modulus.spanNat K N) :=
    Modulus.mem_integralIdealsPrimeTo.mpr (Modulus.isCoprimeTo_iff_sup_eq_top.mpr
      ⟨mt Ideal.span_singleton_eq_bot.mp hx0, Ideal.Quotient.isUnit_mk_iff.mp (hx ▸ u.isUnit)⟩)
  -- `σ_M` is the Artin symbol of `(x)`, which raises roots of unity to the power `𝔑(x)`.
  have hσ : periodMatrixArtinHom e N M ζ =
      rayClassArtinEquiv (Modulus.spanNat K N) (idealClass _ ⟨_, hJ⟩) ζ := by
    rw [periodMatrixArtinHom_apply, periodMatrixQuotientArtinEquiv_mk_apply,
      idealClass_eq_residueRayClass_of_infinitePart_eq_empty (Modulus.spanNat_infinitePart N)
        rfl hx]
  rw [hσ, rayClassArtinEquiv_idealClass_apply_of_pow_eq_one (Modulus.spanNat_finitePart N).le _ hζ]
  -- `M` is the reduction modulo `N` of the multiplication matrix of `e x`.
  have hM : ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) =
      (e x).periodMulMatrix.map (Int.castRingHom (ZMod N)) := by
    have hu : M = unitsQuotientSpanNatCastPeriodEquivOfRingEquiv e N u :=
      ((unitsQuotientSpanNatCastPeriodEquivOfRingEquiv e N).apply_symm_apply M).symm
    simpa [hu, coe_unitsQuotientSpanNatCastPeriodEquivOfRingEquiv, coe_periodUnitMatrix, ← hx,
      Ideal.quotientEquiv_apply, quotientSpanNatCastEquiv_mk] using
      periodMulMatrix_mapRingHom (Int.castRingHom (ZMod N)) (e x)
  -- So `det M` is the reduction of `N(e x) = N(x) = 𝔑(x)`.
  have hnorm : (e x).periodMulMatrix.det = Algebra.norm ℤ x := by
    rw [det_periodMulMatrix, ← Algebra.norm_quadraticAlgebra_apply, ← e.coe_toIntAlgEquiv,
      Algebra.norm_eq_of_algEquiv]
  have hdet : ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)).det =
      (Ideal.absNorm (Ideal.span {x}) : ZMod N) := by
    rw [hM, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hnorm,
      ← RingOfIntegers.natCast_absNorm_span_singleton_of_isTotallyComplex]
    simp
  rw [hdet, ZMod.val_natCast, ← pow_eq_pow_mod _ hζ]

end TauCeti.ClassFieldTheory
