/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Subalgebra.SMulTop
public import TauCeti.Algebra.Lie.UniversalEnveloping.Abelian
public import TauCeti.Algebra.Lie.UniversalEnveloping.Adic.Completion
public import TauCeti.Algebra.Lie.UniversalEnveloping.BaseChange
import TauCeti.Algebra.Lie.BaseChange.Basic
import TauCeti.RingTheory.AdicCompletion.Filtered

/-!
# Reduction of completed enveloping algebras

Let `I` be a finitely generated ideal of a commutative ring `R`, let `L` be an `R`-Lie algebra and
write `Û(L) = I.envelopingAdicCompletion L` for its `I`-adically completed enveloping algebra.
Its reduction modulo `I` is the enveloping algebra of the reduced Lie algebra:

  `Û(L) ⧸ I Û(L) ≃ U_{R ⧸ I}((R ⧸ I) ⊗[R] L)`

(`Ideal.envelopingAdicCompletionQuotientEquiv`). It is the composite of
`Û(L) ⧸ I Û(L) ≃ U(L) ⧸ I U(L)` (`Ideal.extendedIdealCompletionReductionEquiv`) with the reduction
of the enveloping algebra itself (`UniversalEnvelopingAlgebra.quotIdealMapEquivBaseChange`). Neither
freeness of `L` nor completeness of `R` is needed.

For a complete discrete valuation ring `R` with uniformiser `π`, residue field `k` and fraction
field `K`, and a Lie lattice `h`, the ring `Û(h)` is the unit ball of the `K`-Banach algebra
`Û(h)_K = K ⊗[R] Û(h)`, and `Û(h) ⧸ π Û(h)` is the degree-zero piece of the graded ring of `Û(h)_K`
for its filtration by the lattices `πⁿ Û(h)`, which Ardakov and Wadsley write as
`U(h ⊗ k)[s, s⁻¹]`. This file identifies that piece with `U(h ⊗ k)`.

When every bracket of `L` lies in `I L`, the reduced Lie algebra is abelian, and the reduction of
`Û(L)` is commutative: it is the symmetric algebra `Sym_{R ⧸ I}((R ⧸ I) ⊗[R] L)`
(`Ideal.envelopingAdicCompletionQuotientSymmetricAlgebraEquiv`), and for a basis `b` of `L` it is
the polynomial ring over `R ⧸ I` in the variables `b i`
(`Ideal.envelopingAdicCompletionQuotientMvPolynomialEquiv`). This applies to the rescaled lattices
`a • L` (`LieSubalgebra.smulTop`) modulo every finitely generated ideal `I` containing `a`. For a
basis `b` of `L` and a regular `a`, `Û(a • L) ⧸ I Û(a • L)` is the polynomial ring over `R ⧸ I` in
the variables `a • b i` (`LieSubalgebra.envelopingAdicCompletionSMulTopQuotientEquiv`). With
`a = πⁿ`, `n ≥ 1` and `I = (π)`, the deformations `Û(πⁿ h)_K` of Ardakov and Wadsley have
commutative degree-zero piece `Sym(h ⊗ k)`, a polynomial ring over `k` in `rank h` variables, while
for `n = 0` the degree-zero piece `U(h ⊗ k)` is in general not commutative.

## Main definitions

* `Ideal.envelopingAdicCompletionQuotientEquiv`: `Û(L) ⧸ I Û(L) ≃+* U_{R ⧸ I}((R ⧸ I) ⊗[R] L)`.
* `Ideal.envelopingAdicCompletionQuotientSymmetricAlgebraEquiv`: for `⁅L, L⁆ ⊆ I L`,
  `Û(L) ⧸ I Û(L) ≃ₐ[R] Sym_{R ⧸ I}((R ⧸ I) ⊗[R] L)`.
* `Ideal.envelopingAdicCompletionQuotientMvPolynomialEquiv`: for `⁅L, L⁆ ⊆ I L` and a basis `b` of
  `L`, `Û(L) ⧸ I Û(L) ≃ₐ[R] (R ⧸ I)[X_i]`, sending `b i` to `X i`.
* `LieSubalgebra.envelopingAdicCompletionSMulTopQuotientEquiv`: for a basis `b` of `L`, a regular
  scalar `a` and `a ∈ I`, `Û(a • L) ⧸ I Û(a • L) ≃ₐ[R] (R ⧸ I)[X_i]`, sending `a • b i` to `X i`.

## Main results

* `Ideal.envelopingAdicCompletionQuotientEquiv_mk_toCompletion`: on the image of `U(L)`, the
  reduction is `UniversalEnvelopingAlgebra.baseChangeRingHom`.
* `Ideal.isMulCommutative_envelopingAdicCompletion_quotient`: for `⁅L, L⁆ ⊆ I L`, the reduction
  `Û(L) ⧸ I Û(L)` is commutative.
* `LieSubalgebra.isMulCommutative_envelopingAdicCompletion_smulTop_quotient`: `Û(a • L)` is
  commutative modulo every finitely generated ideal containing `a`.

## References

* K. Ardakov and S. J. Wadsley, *On irreducible representations of compact p-adic analytic
  groups*, Annals of Mathematics 178 (2013), §3.7 (the deformations `Û(πⁿ h)_K` and their graded
  rings) and §10.4 (`gr Û(h)_K ≅ U(h ⊗ k)[s, s⁻¹]`).
* W. Fu, *Sharp bounds for multiplicities of Bianchi modular forms*, Annals of Mathematics
  200 (2024), §4.
-/

public section

open TensorProduct

namespace Ideal

variable {R : Type*} [CommRing R] (I : Ideal R) (L : Type*) [LieRing L] [LieAlgebra R L]

/-- **The reduction of the completed enveloping algebra.** For a finitely generated ideal `I`, the
quotient of `Û(L) = I.envelopingAdicCompletion L` by `I Û(L)` is the enveloping algebra of the
reduced Lie algebra `(R ⧸ I) ⊗[R] L` over `R ⧸ I`. On the image of `U(L)` it is the reduction
`baseChangeRingHom`, sending the class of `ι x` to `ι (1 ⊗ x)`. -/
noncomputable def envelopingAdicCompletionQuotientEquiv (hI : I.FG) :
    I.envelopingAdicCompletion L ⧸ I.map (algebraMap R (I.envelopingAdicCompletion L)) ≃+*
      UniversalEnvelopingAlgebra (R ⧸ I) ((R ⧸ I) ⊗[R] L) :=
  (I.extendedIdealCompletionReductionEquiv
    (A := UniversalEnvelopingAlgebra R L) hI).toRingEquiv.trans
      (UniversalEnvelopingAlgebra.quotIdealMapEquivBaseChange L I)

variable {I L}

/-- If `⁅L, L⁆ ⊆ I L`, the reduced Lie algebra `(R ⧸ I) ⊗[R] L` is abelian. -/
private theorem isLieAbelian_quotient_tensorProduct
    (h : ∀ x y : L, ⁅x, y⁆ ∈ I • (⊤ : Submodule R L)) : IsLieAbelian ((R ⧸ I) ⊗[R] L) :=
  LieAlgebra.ExtendScalars.isLieAbelian_of_lie_mem_smul_top
    (fun _ hr ↦ Ideal.Quotient.eq_zero_iff_mem.2 hr) h

/-- `Ideal.envelopingAdicCompletionQuotientEquiv` sends the class of the image of `u ∈ U(L)` to
its reduction `baseChangeRingHom u`. -/
@[simp]
theorem envelopingAdicCompletionQuotientEquiv_mk_toCompletion (hI : I.FG)
    (u : UniversalEnvelopingAlgebra R L) :
    I.envelopingAdicCompletionQuotientEquiv L hI
        (Ideal.Quotient.mk _
          ((I.map (algebraMap R (UniversalEnvelopingAlgebra R L))).algFiltration.toCompletion u)) =
      UniversalEnvelopingAlgebra.baseChangeRingHom R (R ⧸ I) L u := by
  rw [envelopingAdicCompletionQuotientEquiv, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv,
    extendedIdealCompletionReductionEquiv_mk_toCompletion,
    UniversalEnvelopingAlgebra.quotIdealMapEquivBaseChange_mk]

/-- The inverse of `Ideal.envelopingAdicCompletionQuotientEquiv` sends the reduction
`baseChangeRingHom u` of `u ∈ U(L)` to the class of the image of `u`. -/
@[simp]
theorem envelopingAdicCompletionQuotientEquiv_symm_baseChangeRingHom (hI : I.FG)
    (u : UniversalEnvelopingAlgebra R L) :
    (I.envelopingAdicCompletionQuotientEquiv L hI).symm
        (UniversalEnvelopingAlgebra.baseChangeRingHom R (R ⧸ I) L u) =
      Ideal.Quotient.mk _
        ((I.map (algebraMap R (UniversalEnvelopingAlgebra R L))).algFiltration.toCompletion u) := by
  rw [RingEquiv.symm_apply_eq, envelopingAdicCompletionQuotientEquiv_mk_toCompletion]

/-- **The reduction of `Û(L)` is commutative when `⁅L, L⁆ ⊆ I L`.** The reduced Lie algebra
`(R ⧸ I) ⊗[R] L` is then abelian, and so is its enveloping algebra. -/
theorem isMulCommutative_envelopingAdicCompletion_quotient (hI : I.FG)
    (h : ∀ x y : L, ⁅x, y⁆ ∈ I • (⊤ : Submodule R L)) :
    IsMulCommutative
      (I.envelopingAdicCompletion L ⧸ I.map (algebraMap R (I.envelopingAdicCompletion L))) := by
  have := isLieAbelian_quotient_tensorProduct h
  refine IsMulCommutative.of_comm fun a b ↦ ?_
  apply (I.envelopingAdicCompletionQuotientEquiv L hI).injective
  rw [map_mul, map_mul, mul_comm]

/-- `Ideal.envelopingAdicCompletionQuotientEquiv` sends the class of a scalar `r` to the scalar
`r mod I`. -/
@[simp]
theorem envelopingAdicCompletionQuotientEquiv_algebraMap (hI : I.FG) (r : R) :
    I.envelopingAdicCompletionQuotientEquiv L hI (algebraMap R _ r) =
      algebraMap (R ⧸ I) _ (Ideal.Quotient.mk I r) := by
  rw [envelopingAdicCompletionQuotientEquiv, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv,
    AlgEquiv.commutes, ← Ideal.Quotient.mk_algebraMap,
    UniversalEnvelopingAlgebra.quotIdealMapEquivBaseChange_mk,
    UniversalEnvelopingAlgebra.baseChangeRingHom_algebraMap, Ideal.Quotient.algebraMap_eq]

variable (I L)

/-- **The reduction of `Û(L)` as a symmetric algebra.** If every bracket of `L` lies in `I L`, the
reduced Lie algebra `(R ⧸ I) ⊗[R] L` is abelian, so `Û(L) ⧸ I Û(L)` is its symmetric algebra
`Sym_{R ⧸ I}((R ⧸ I) ⊗[R] L)`, the class of `ι x` going to the generator `1 ⊗ x`. -/
noncomputable def envelopingAdicCompletionQuotientSymmetricAlgebraEquiv (hI : I.FG)
    (h : ∀ x y : L, ⁅x, y⁆ ∈ I • (⊤ : Submodule R L)) :
    (I.envelopingAdicCompletion L ⧸ I.map (algebraMap R (I.envelopingAdicCompletion L))) ≃ₐ[R]
      SymmetricAlgebra (R ⧸ I) ((R ⧸ I) ⊗[R] L) :=
  have := isLieAbelian_quotient_tensorProduct h
  AlgEquiv.ofCommutes
    ((I.envelopingAdicCompletionQuotientEquiv L hI).trans
      (TauCeti.UniversalEnvelopingAlgebra.symmetricAlgebraEquiv
        (R ⧸ I) ((R ⧸ I) ⊗[R] L)).symm.toRingEquiv)
    fun r ↦ by
      rw [RingEquiv.trans_apply, envelopingAdicCompletionQuotientEquiv_algebraMap,
        AlgEquiv.coe_toRingEquiv, AlgEquiv.commutes, ← Ideal.Quotient.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply]

variable {I L}

/-- `Ideal.envelopingAdicCompletionQuotientSymmetricAlgebraEquiv` sends the class of the image of
`u ∈ U(L)` to the element of the symmetric algebra corresponding to its reduction
`baseChangeRingHom u`. The instance argument follows from `h`; it is only needed to state the
right-hand side. -/
@[simp]
theorem envelopingAdicCompletionQuotientSymmetricAlgebraEquiv_mk_toCompletion
    [IsLieAbelian ((R ⧸ I) ⊗[R] L)] (hI : I.FG)
    (h : ∀ x y : L, ⁅x, y⁆ ∈ I • (⊤ : Submodule R L)) (u : UniversalEnvelopingAlgebra R L) :
    I.envelopingAdicCompletionQuotientSymmetricAlgebraEquiv L hI h
        (Ideal.Quotient.mk _
          ((I.map (algebraMap R (UniversalEnvelopingAlgebra R L))).algFiltration.toCompletion u)) =
      (TauCeti.UniversalEnvelopingAlgebra.symmetricAlgebraEquiv (R ⧸ I) ((R ⧸ I) ⊗[R] L)).symm
        (UniversalEnvelopingAlgebra.baseChangeRingHom R (R ⧸ I) L u) := by
  rw [envelopingAdicCompletionQuotientSymmetricAlgebraEquiv, AlgEquiv.ofCommutes_apply,
    RingEquiv.trans_apply, envelopingAdicCompletionQuotientEquiv_mk_toCompletion,
    AlgEquiv.coe_toRingEquiv]

/-- `Ideal.envelopingAdicCompletionQuotientSymmetricAlgebraEquiv` sends the class of `ι x` to the
generator `1 ⊗ x` of the symmetric algebra. -/
-- The `simp`-normal form is the primed version, since `simp` unfolds `ι` through `ι_apply`.
theorem envelopingAdicCompletionQuotientSymmetricAlgebraEquiv_mk_toCompletion_ι (hI : I.FG)
    (h : ∀ x y : L, ⁅x, y⁆ ∈ I • (⊤ : Submodule R L)) (x : L) :
    I.envelopingAdicCompletionQuotientSymmetricAlgebraEquiv L hI h
        (Ideal.Quotient.mk _
          ((I.map (algebraMap R (UniversalEnvelopingAlgebra R L))).algFiltration.toCompletion
            (UniversalEnvelopingAlgebra.ι R x))) =
      SymmetricAlgebra.ι (R ⧸ I) ((R ⧸ I) ⊗[R] L) (1 ⊗ₜ[R] x) := by
  have := isLieAbelian_quotient_tensorProduct h
  rw [envelopingAdicCompletionQuotientSymmetricAlgebraEquiv_mk_toCompletion,
    UniversalEnvelopingAlgebra.baseChangeRingHom_ι,
    TauCeti.UniversalEnvelopingAlgebra.symmetricAlgebraEquiv_symm_ι]

/-- The `simp`-normal form of
`Ideal.envelopingAdicCompletionQuotientSymmetricAlgebraEquiv_mk_toCompletion_ι`, with `ι R x`
written as `mkAlgHom R L (TensorAlgebra.ι R x)`. -/
@[simp]
theorem envelopingAdicCompletionQuotientSymmetricAlgebraEquiv_mk_toCompletion_ι' (hI : I.FG)
    (h : ∀ x y : L, ⁅x, y⁆ ∈ I • (⊤ : Submodule R L)) (x : L) :
    I.envelopingAdicCompletionQuotientSymmetricAlgebraEquiv L hI h
        (Ideal.Quotient.mk _
          ((I.map (algebraMap R (UniversalEnvelopingAlgebra R L))).algFiltration.toCompletion
            (UniversalEnvelopingAlgebra.mkAlgHom R L (TensorAlgebra.ι R x)))) =
      SymmetricAlgebra.ι (R ⧸ I) ((R ⧸ I) ⊗[R] L) (1 ⊗ₜ[R] x) := by
  rw [← UniversalEnvelopingAlgebra.ι_apply,
    envelopingAdicCompletionQuotientSymmetricAlgebraEquiv_mk_toCompletion_ι]

/-- The inverse of `Ideal.envelopingAdicCompletionQuotientSymmetricAlgebraEquiv` sends the
generator `1 ⊗ x` to the class of `ι x`. -/
@[simp]
theorem envelopingAdicCompletionQuotientSymmetricAlgebraEquiv_symm_ι (hI : I.FG)
    (h : ∀ x y : L, ⁅x, y⁆ ∈ I • (⊤ : Submodule R L)) (x : L) :
    (I.envelopingAdicCompletionQuotientSymmetricAlgebraEquiv L hI h).symm
        (SymmetricAlgebra.ι (R ⧸ I) ((R ⧸ I) ⊗[R] L) (1 ⊗ₜ[R] x)) =
      Ideal.Quotient.mk _
        ((I.map (algebraMap R (UniversalEnvelopingAlgebra R L))).algFiltration.toCompletion
          (UniversalEnvelopingAlgebra.ι R x)) := by
  rw [AlgEquiv.symm_apply_eq,
    envelopingAdicCompletionQuotientSymmetricAlgebraEquiv_mk_toCompletion_ι]

variable {ι : Type*}

/-- **The reduction of `Û(L)` as a polynomial ring.** If every bracket of `L` lies in `I L` and `b`
is a basis of `L`, then `Û(L) ⧸ I Û(L)` is the polynomial ring over `R ⧸ I` in the variables `X i`,
the class of `ι (b i)` going to `X i`. -/
noncomputable def envelopingAdicCompletionQuotientMvPolynomialEquiv (b : Module.Basis ι R L)
    (hI : I.FG) (h : ∀ x y : L, ⁅x, y⁆ ∈ I • (⊤ : Submodule R L)) :
    (I.envelopingAdicCompletion L ⧸ I.map (algebraMap R (I.envelopingAdicCompletion L))) ≃ₐ[R]
      MvPolynomial ι (R ⧸ I) :=
  (I.envelopingAdicCompletionQuotientSymmetricAlgebraEquiv L hI h).trans
    ((SymmetricAlgebra.equivMvPolynomial (b.baseChange (R ⧸ I))).restrictScalars R)

/-- `Ideal.envelopingAdicCompletionQuotientMvPolynomialEquiv` sends the class of `ι (b i)` to the
variable `X i`. -/
-- The `simp`-normal form is the primed version, since `simp` unfolds `ι` through `ι_apply`.
theorem envelopingAdicCompletionQuotientMvPolynomialEquiv_mk_toCompletion_ι
    (b : Module.Basis ι R L) (hI : I.FG) (h : ∀ x y : L, ⁅x, y⁆ ∈ I • (⊤ : Submodule R L))
    (i : ι) :
    envelopingAdicCompletionQuotientMvPolynomialEquiv b hI h
        (Ideal.Quotient.mk _
          ((I.map (algebraMap R (UniversalEnvelopingAlgebra R L))).algFiltration.toCompletion
            (UniversalEnvelopingAlgebra.ι R (b i)))) =
      MvPolynomial.X i := by
  rw [envelopingAdicCompletionQuotientMvPolynomialEquiv, AlgEquiv.trans_apply,
    envelopingAdicCompletionQuotientSymmetricAlgebraEquiv_mk_toCompletion_ι,
    AlgEquiv.restrictScalars_apply, ← Module.Basis.baseChange_apply,
    SymmetricAlgebra.equivMvPolynomial_ι_apply]

/-- The `simp`-normal form of
`Ideal.envelopingAdicCompletionQuotientMvPolynomialEquiv_mk_toCompletion_ι`, with `ι R (b i)`
written as `mkAlgHom R L (TensorAlgebra.ι R (b i))`. -/
@[simp]
theorem envelopingAdicCompletionQuotientMvPolynomialEquiv_mk_toCompletion_ι'
    (b : Module.Basis ι R L) (hI : I.FG) (h : ∀ x y : L, ⁅x, y⁆ ∈ I • (⊤ : Submodule R L))
    (i : ι) :
    envelopingAdicCompletionQuotientMvPolynomialEquiv b hI h
        (Ideal.Quotient.mk _
          ((I.map (algebraMap R (UniversalEnvelopingAlgebra R L))).algFiltration.toCompletion
            (UniversalEnvelopingAlgebra.mkAlgHom R L (TensorAlgebra.ι R (b i))))) =
      MvPolynomial.X i := by
  rw [← UniversalEnvelopingAlgebra.ι_apply,
    envelopingAdicCompletionQuotientMvPolynomialEquiv_mk_toCompletion_ι]

/-- The inverse of `Ideal.envelopingAdicCompletionQuotientMvPolynomialEquiv` sends the variable
`X i` to the class of `ι (b i)`. -/
@[simp]
theorem envelopingAdicCompletionQuotientMvPolynomialEquiv_symm_X (b : Module.Basis ι R L)
    (hI : I.FG) (h : ∀ x y : L, ⁅x, y⁆ ∈ I • (⊤ : Submodule R L)) (i : ι) :
    (envelopingAdicCompletionQuotientMvPolynomialEquiv b hI h).symm (MvPolynomial.X i) =
      Ideal.Quotient.mk _
        ((I.map (algebraMap R (UniversalEnvelopingAlgebra R L))).algFiltration.toCompletion
          (UniversalEnvelopingAlgebra.ι R (b i))) := by
  rw [AlgEquiv.symm_apply_eq, envelopingAdicCompletionQuotientMvPolynomialEquiv_mk_toCompletion_ι]

end Ideal

namespace LieSubalgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {I : Ideal R} {a : R}

/-- **The deformation `Û(a • L)` is commutative modulo every finitely generated ideal containing
`a`.** For `a ∈ I`, the reduction modulo `I` of the `I`-adically completed enveloping algebra of
`a • L` is commutative, because the brackets of `a • L` lie in `I • (a • L)`. -/
theorem isMulCommutative_envelopingAdicCompletion_smulTop_quotient (hI : I.FG) (haI : a ∈ I) :
    IsMulCommutative
      (I.envelopingAdicCompletion (smulTop R L a) ⧸
        I.map (algebraMap R (I.envelopingAdicCompletion (smulTop R L a)))) :=
  Ideal.isMulCommutative_envelopingAdicCompletion_quotient hI (lie_mem_smul_top_of_mem haI)

variable {ι : Type*}

/-- **The reduction of a deformation is a polynomial ring.** Let `b` be a basis of `L`, let `a` be
regular on `L` and let `I` be a finitely generated ideal containing `a`. The reduction modulo `I` of
the `I`-adically completed enveloping algebra of `a • L` is the polynomial ring over `R ⧸ I` in the
variables `X i`, the class of `ι (a • b i)` going to `X i`. For a uniformiser `π`, `a = πⁿ` with
`n ≥ 1` and `I = (π)`, this is the degree-zero piece `Sym(h ⊗ k)` of the graded ring of the
deformation `Û(πⁿ h)_K`. -/
noncomputable def envelopingAdicCompletionSMulTopQuotientEquiv (b : Module.Basis ι R L)
    (ha : IsSMulRegular L a) (hI : I.FG) (haI : a ∈ I) :
    (I.envelopingAdicCompletion (smulTop R L a) ⧸
        I.map (algebraMap R (I.envelopingAdicCompletion (smulTop R L a)))) ≃ₐ[R]
      MvPolynomial ι (R ⧸ I) :=
  Ideal.envelopingAdicCompletionQuotientMvPolynomialEquiv (smulTopBasis b ha) hI
    (lie_mem_smul_top_of_mem haI)

/-- `LieSubalgebra.envelopingAdicCompletionSMulTopQuotientEquiv` sends the class of `ι (a • b i)`
to the variable `X i`. -/
-- The `simp`-normal form is the primed version, since `simp` unfolds `ι` through `ι_apply`.
theorem envelopingAdicCompletionSMulTopQuotientEquiv_mk_toCompletion_ι (b : Module.Basis ι R L)
    (ha : IsSMulRegular L a) (hI : I.FG) (haI : a ∈ I) (i : ι) :
    envelopingAdicCompletionSMulTopQuotientEquiv b ha hI haI
        (Ideal.Quotient.mk _
          ((I.map (algebraMap R (UniversalEnvelopingAlgebra R (smulTop R L a)))
            ).algFiltration.toCompletion (UniversalEnvelopingAlgebra.ι R (smulTopBasis b ha i)))) =
      MvPolynomial.X i :=
  Ideal.envelopingAdicCompletionQuotientMvPolynomialEquiv_mk_toCompletion_ι _ _ _ i

/-- The `simp`-normal form of
`LieSubalgebra.envelopingAdicCompletionSMulTopQuotientEquiv_mk_toCompletion_ι`, with `ι R x`
written as `mkAlgHom R _ (TensorAlgebra.ι R x)`. -/
@[simp]
theorem envelopingAdicCompletionSMulTopQuotientEquiv_mk_toCompletion_ι' (b : Module.Basis ι R L)
    (ha : IsSMulRegular L a) (hI : I.FG) (haI : a ∈ I) (i : ι) :
    envelopingAdicCompletionSMulTopQuotientEquiv b ha hI haI
        (Ideal.Quotient.mk _
          ((I.map (algebraMap R (UniversalEnvelopingAlgebra R (smulTop R L a)))
            ).algFiltration.toCompletion (UniversalEnvelopingAlgebra.mkAlgHom R (smulTop R L a)
              (TensorAlgebra.ι R (smulTopBasis b ha i))))) =
      MvPolynomial.X i :=
  Ideal.envelopingAdicCompletionQuotientMvPolynomialEquiv_mk_toCompletion_ι' _ _ _ i

/-- The inverse of `LieSubalgebra.envelopingAdicCompletionSMulTopQuotientEquiv` sends the variable
`X i` to the class of `ι (a • b i)`. -/
-- Not a `simp` lemma: on this left-hand side `simp` searches for a semiring structure on the
-- quotient of the completion for `smulTop R L a`, which exceeds the instance-search limit.
theorem envelopingAdicCompletionSMulTopQuotientEquiv_symm_X (b : Module.Basis ι R L)
    (ha : IsSMulRegular L a) (hI : I.FG) (haI : a ∈ I) (i : ι) :
    (envelopingAdicCompletionSMulTopQuotientEquiv b ha hI haI).symm (MvPolynomial.X i) =
      Ideal.Quotient.mk _
        ((I.map (algebraMap R (UniversalEnvelopingAlgebra R (smulTop R L a)))
          ).algFiltration.toCompletion (UniversalEnvelopingAlgebra.ι R (smulTopBasis b ha i))) :=
  Ideal.envelopingAdicCompletionQuotientMvPolynomialEquiv_symm_X _ _ _ i

end LieSubalgebra
