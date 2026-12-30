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
`Û(L) ⧸ I Û(L) ≃ U(L) ⧸ I U(L)` (`Ideal.extendedIdealCompletionQuotientEquiv`) with the reduction
of the enveloping algebra itself (`UniversalEnvelopingAlgebra.quotIdealMapEquivBaseChange`). Neither
freeness of `L` nor completeness of `R` is needed.

For a complete discrete valuation ring `R` with uniformiser `π`, residue field `k` and fraction
field `K`, and a Lie lattice `h`, the ring `Û(h)` is the unit ball of the `K`-Banach algebra
`Û(h)_K = K ⊗[R] Û(h)`, and `Û(h) ⧸ π Û(h)` is the degree-zero piece of the graded ring of `Û(h)_K`
for its filtration by the lattices `πⁿ Û(h)`, which Ardakov and Wadsley write as
`U(h ⊗ k)[s, s⁻¹]`. This file identifies that piece with `U(h ⊗ k)`.

When every bracket of `L` lies in `I L`, the reduced Lie algebra is abelian, and the reduction of
`Û(L)` is commutative: it is the symmetric algebra `Sym_{R ⧸ I}((R ⧸ I) ⊗[R] L)`
(`Ideal.envelopingAdicCompletionQuotientSymmetricAlgebraEquiv`). This applies to the rescaled
lattices `a • L` (`LieSubalgebra.smulTop`) modulo every divisor `c` of `a`. For a basis `b` of `L`
and a regular `a`, `Û(a • L) ⧸ c Û(a • L)` is the polynomial ring over `R ⧸ c` in the variables
`a • b i` (`LieSubalgebra.envelopingAdicCompletionSMulTopQuotientEquiv`). With `a = πⁿ`, `n ≥ 1`
and `c = π`, the deformations `Û(πⁿ h)_K` of Ardakov and Wadsley have commutative degree-zero
piece `Sym(h ⊗ k)`, a polynomial ring over `k` in `rank h` variables, while for `n = 0` the
degree-zero piece `U(h ⊗ k)` is in general not commutative.

## Main definitions

* `Ideal.envelopingAdicCompletionQuotientEquiv`: `Û(L) ⧸ I Û(L) ≃+* U_{R ⧸ I}((R ⧸ I) ⊗[R] L)`.
* `Ideal.envelopingAdicCompletionQuotientSymmetricAlgebraEquiv`: for `⁅L, L⁆ ⊆ I L`,
  `Û(L) ⧸ I Û(L) ≃+* Sym_{R ⧸ I}((R ⧸ I) ⊗[R] L)`.
* `LieSubalgebra.envelopingAdicCompletionSMulTopQuotientEquiv`: for a basis `b` of `L`, a regular
  scalar `a` and `c ∣ a`, `Û(a • L) ⧸ c Û(a • L) ≃+* (R ⧸ c)[X_i]`, sending `a • b i` to `X i`.

## Main results

* `Ideal.envelopingAdicCompletionQuotientEquiv_mk_toCompletion`: on the image of `U(L)`, the
  reduction is `UniversalEnvelopingAlgebra.baseChangeRingHom`.
* `Ideal.isMulCommutative_envelopingAdicCompletion_quotient`: for `⁅L, L⁆ ⊆ I L`, the reduction
  `Û(L) ⧸ I Û(L)` is commutative.
* `LieSubalgebra.isMulCommutative_envelopingAdicCompletion_smulTop_quotient`: `Û(a • L)` is
  commutative modulo every divisor of `a`.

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
  -- `extendedIdealCompletionQuotientEquiv` reduces modulo `(I Û(L)) ^ (0 + 1)`; the first power
  -- of an extended ideal is rewritten through `map_algebraMap_pow`, so that no instance search runs
  -- on the ideals of the completion.
  (Ideal.quotEquivOfEq ((congrArg (Ideal.map _) (pow_one I)).symm.trans
    (I.map_algebraMap_pow (A := I.envelopingAdicCompletion L) 1))).trans <|
    (I.extendedIdealCompletionQuotientEquiv (A := UniversalEnvelopingAlgebra R L) hI 0 :
      _ ≃+* _).trans <|
      (Ideal.quotEquivOfEq
        ((I.map_algebraMap_pow (A := UniversalEnvelopingAlgebra R L) 1).symm.trans
          (congrArg (Ideal.map _) (pow_one I)))).trans <|
        UniversalEnvelopingAlgebra.quotIdealMapEquivBaseChange L I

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
  simp only [envelopingAdicCompletionQuotientEquiv, RingEquiv.trans_apply, quotEquivOfEq_mk,
    AlgEquiv.coe_toRingEquiv, extendedIdealCompletionQuotientEquiv_mk,
    extendedIdealCompletionProjection_toCompletion,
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

variable (I L)

/-- **The reduction of `Û(L)` as a symmetric algebra.** If every bracket of `L` lies in `I L`, the
reduced Lie algebra `(R ⧸ I) ⊗[R] L` is abelian, so `Û(L) ⧸ I Û(L)` is its symmetric algebra
`Sym_{R ⧸ I}((R ⧸ I) ⊗[R] L)`, the class of `ι x` going to the generator `1 ⊗ x`. -/
noncomputable def envelopingAdicCompletionQuotientSymmetricAlgebraEquiv (hI : I.FG)
    (h : ∀ x y : L, ⁅x, y⁆ ∈ I • (⊤ : Submodule R L)) :
    I.envelopingAdicCompletion L ⧸ I.map (algebraMap R (I.envelopingAdicCompletion L)) ≃+*
      SymmetricAlgebra (R ⧸ I) ((R ⧸ I) ⊗[R] L) :=
  have := isLieAbelian_quotient_tensorProduct h
  (I.envelopingAdicCompletionQuotientEquiv L hI).trans
    (TauCeti.UniversalEnvelopingAlgebra.symmetricAlgebraEquiv (R ⧸ I) ((R ⧸ I) ⊗[R] L)).symm

variable {I L}

/-- `Ideal.envelopingAdicCompletionQuotientSymmetricAlgebraEquiv` sends the class of `ι x` to the
generator `1 ⊗ x` of the symmetric algebra. -/
theorem envelopingAdicCompletionQuotientSymmetricAlgebraEquiv_mk_toCompletion_ι (hI : I.FG)
    (h : ∀ x y : L, ⁅x, y⁆ ∈ I • (⊤ : Submodule R L)) (x : L) :
    I.envelopingAdicCompletionQuotientSymmetricAlgebraEquiv L hI h
        (Ideal.Quotient.mk _
          ((I.map (algebraMap R (UniversalEnvelopingAlgebra R L))).algFiltration.toCompletion
            (UniversalEnvelopingAlgebra.ι R x))) =
      SymmetricAlgebra.ι (R ⧸ I) ((R ⧸ I) ⊗[R] L) (1 ⊗ₜ[R] x) := by
  have := isLieAbelian_quotient_tensorProduct h
  rw [envelopingAdicCompletionQuotientSymmetricAlgebraEquiv, RingEquiv.trans_apply,
    envelopingAdicCompletionQuotientEquiv_mk_toCompletion,
    UniversalEnvelopingAlgebra.baseChangeRingHom_ι, AlgEquiv.coe_toRingEquiv,
    TauCeti.UniversalEnvelopingAlgebra.symmetricAlgebraEquiv_symm_ι]

end Ideal

namespace LieSubalgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- **The deformation `Û(a • L)` is commutative modulo every divisor of `a`.** For `c ∣ a`, the
reduction of the `c`-adically completed enveloping algebra of `a • L` modulo `c` is commutative,
because the brackets of `a • L` are divisible by `c` inside `a • L`. -/
theorem isMulCommutative_envelopingAdicCompletion_smulTop_quotient {a c : R} (hca : c ∣ a) :
    IsMulCommutative
      ((Ideal.span {c}).envelopingAdicCompletion (smulTop R L a) ⧸
        (Ideal.span {c}).map
          (algebraMap R ((Ideal.span {c}).envelopingAdicCompletion (smulTop R L a)))) :=
  Ideal.isMulCommutative_envelopingAdicCompletion_quotient ⟨{c}, by rw [Finset.coe_singleton]⟩
    (lie_mem_span_singleton_smul_top_of_dvd hca)

variable {ι : Type*}

/-- **The reduction of a deformation is a polynomial ring.** Let `b` be a basis of `L`, let `a` be
regular on `L` and let `c ∣ a`. The reduction modulo `c` of the `c`-adically completed enveloping
algebra of `a • L` is the polynomial ring over `R ⧸ c` in the variables `X i`, the class of
`ι (a • b i)` going to `X i`. For a uniformiser `π`, `a = πⁿ` with `n ≥ 1` and `c = π`, this is the
degree-zero piece `Sym(h ⊗ k)` of the graded ring of the deformation `Û(πⁿ h)_K`. -/
noncomputable def envelopingAdicCompletionSMulTopQuotientEquiv (b : Module.Basis ι R L) {a c : R}
    (ha : IsSMulRegular L a) (hca : c ∣ a) :
    (Ideal.span {c}).envelopingAdicCompletion (smulTop R L a) ⧸
        (Ideal.span {c}).map
          (algebraMap R ((Ideal.span {c}).envelopingAdicCompletion (smulTop R L a))) ≃+*
      MvPolynomial ι (R ⧸ Ideal.span {c}) :=
  ((Ideal.span {c}).envelopingAdicCompletionQuotientSymmetricAlgebraEquiv (smulTop R L a)
      ⟨{c}, by rw [Finset.coe_singleton]⟩ (lie_mem_span_singleton_smul_top_of_dvd hca)).trans
    (SymmetricAlgebra.equivMvPolynomial
      ((smulTopBasis b ha).baseChange (R ⧸ Ideal.span {c})) : _ ≃+* _)

/-- `LieSubalgebra.envelopingAdicCompletionSMulTopQuotientEquiv` sends the class of `ι (a • b i)`
to the variable `X i`. -/
theorem envelopingAdicCompletionSMulTopQuotientEquiv_mk_toCompletion_ι (b : Module.Basis ι R L)
    {a c : R} (ha : IsSMulRegular L a) (hca : c ∣ a) (i : ι) :
    envelopingAdicCompletionSMulTopQuotientEquiv b ha hca
        (Ideal.Quotient.mk _
          (((Ideal.span {c}).map (algebraMap R (UniversalEnvelopingAlgebra R (smulTop R L a)))
            ).algFiltration.toCompletion (UniversalEnvelopingAlgebra.ι R (smulTopBasis b ha i)))) =
      MvPolynomial.X i := by
  -- The divisibility witnesses inside the definition block `rw` from matching the
  -- symmetric-algebra lemma at reducible transparency, so it is applied through `congrArg`.
  rw [envelopingAdicCompletionSMulTopQuotientEquiv, RingEquiv.trans_apply]
  refine (congrArg _
    (Ideal.envelopingAdicCompletionQuotientSymmetricAlgebraEquiv_mk_toCompletion_ι _ _ _)).trans ?_
  rw [AlgEquiv.coe_toRingEquiv, ← Module.Basis.baseChange_apply,
    SymmetricAlgebra.equivMvPolynomial_ι_apply]

end LieSubalgebra
