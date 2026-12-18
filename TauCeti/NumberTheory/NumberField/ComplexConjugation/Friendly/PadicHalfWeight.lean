/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.NumberTheory.NumberField.ComplexConjugation.Friendly.HalfWeight
import Mathlib.Algebra.AlgebraicCard
import TauCeti.NumberTheory.NumberField.Embeddings
import TauCeti.NumberTheory.Padics.Cardinality

/-!
# Half the weight for embeddings into the p-adic algebraic closure

Complex conjugations on a countable field extend along a p-adic embedding to the p-adic
algebraic closure: extend the complex embedding realizing the conjugation to a field
isomorphism and conjugate the complex involution through it.

Consequently, a function on embeddings into the p-adic algebraic closure that is constant
at a self-conjugate finite place and satisfies the conjugation relation has twice its value
at this place equal to the weight. The theorem `TauCeti.NumberField.two_nsmul_eq_of_isSelfConjugate`
applies after restriction to embeddings into an algebraic closure of the rationals. This
formulation allows the weights to be assigned directly using p-adic embeddings in the global
purity argument.

## Main results

* `TauCeti.NumberField.exists_mem_complexConjugations_forall_apply_eq`
* `TauCeti.NumberField.two_nsmul_eq_of_isSelfConjugate_padicAlgCl`

## References

* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*, §2.4,
  proof of Lemma 2.8.
-/

public section

open NumberField IsDedekindDomain HeightOneSpectrum NumberField.ComplexEmbedding

namespace TauCeti.NumberField

variable {p : ℕ} [Fact p.Prime]

/-- Every complex conjugation on a countable field of characteristic zero extends along
a p-adic embedding to a complex conjugation of the p-adic algebraic closure. -/
theorem exists_mem_complexConjugations_forall_apply_eq
    {L : Type*} [Field L] [CharZero L] [Countable L] (ιp : L →+* PadicAlgCl p)
    {c : Gal(L/ℚ)} (hc : c ∈ complexConjugations L) :
    ∃ c' ∈ complexConjugations (PadicAlgCl p), ∀ x, c' (ιp x) = ιp (c x) := by
  obtain ⟨j, hj⟩ := mem_complexConjugations_iff.mp hc
  let : Algebra L (PadicAlgCl p) := ιp.toAlgebra
  obtain ⟨e, he⟩ := TauCeti.Padic.exists_ringEquiv_complex_apply_algebraMap p (PadicAlgCl p) j
  have he' (x : L) : e (ιp x) = j x := by
    simpa [RingHom.algebraMap_toAlgebra] using he x
  let c' : Gal(PadicAlgCl p/ℚ) :=
    ((e.trans Complex.conjAe.toRingEquiv).trans e.symm).toRatAlgEquiv
  have hc' : IsConj e.toRingHom c' := by
    ext x
    simp [c', conjugate_coe_eq]
  refine ⟨c', mem_complexConjugations_iff.mpr ⟨e.toRingHom, hc'⟩, fun x ↦ e.injective ?_⟩
  rw [← RingEquiv.coe_toRingHom, hc'.eq]
  simp only [RingEquiv.coe_toRingHom, he', hj.eq]

variable {K : Type*} [Field K] [NumberField K] {A : Type*} [AddRightCancelMonoid A]

/-- If `m (c ∘ σ) + m σ = w` for every complex conjugation `c` of the p-adic algebraic closure,
and `m` is constant on embeddings inducing the same prime as `σ`, then `2 • m σ = w` whenever
that prime is self-conjugate, in particular when it is friendly. -/
theorem two_nsmul_eq_of_isSelfConjugate_padicAlgCl
    {m : (K →+* PadicAlgCl p) → A} {w : A}
    (hm : ∀ c ∈ complexConjugations (PadicAlgCl p), ∀ σ, m ((c : _ →+* _).comp σ) + m σ = w)
    {σ : K →+* PadicAlgCl p}
    (hplace : ∀ σ', σ'.padicPrime p = σ.padicPrime p → m σ' = m σ)
    (hv : (σ.padicPrime p).IsSelfConjugate) :
    2 • m σ = w := by
  have : Countable (AlgebraicClosure ℚ) := Set.countable_univ_iff.mp
    ((Algebraic.countable ℚ (AlgebraicClosure ℚ)).mono fun x _ ↦ Algebra.IsAlgebraic.isAlgebraic x)
  let ιp : AlgebraicClosure ℚ →+* PadicAlgCl p :=
    (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] PadicAlgCl p).toRingHom
  let m' (τ : K →+* AlgebraicClosure ℚ) : A := m (ιp.comp τ)
  have hm' (c : Gal(AlgebraicClosure ℚ/ℚ)) (hc : c ∈ complexConjugations _) (τ) :
      m' ((c : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ).comp τ) + m' τ = w := by
    obtain ⟨c', hc', hcomm⟩ := exists_mem_complexConjugations_forall_apply_eq ιp hc
    have hcomp : (c' : PadicAlgCl p →+* PadicAlgCl p).comp (ιp.comp τ) =
        ιp.comp ((c : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ).comp τ) :=
      RingHom.ext fun x ↦ hcomm (τ x)
    simpa only [m', hcomp] using hm c' hc' (ιp.comp τ)
  obtain ⟨τ, hτ⟩ := (RingHom.comp_left_bijective (K := K) ιp).2 σ
  have hτ' : ιp.comp τ = σ := hτ
  have hplace' (τ' : K →+* AlgebraicClosure ℚ)
      (hτ'' : (ιp.comp τ').padicPrime p = (ιp.comp τ).padicPrime p) : m' τ' = m' τ := by
    rw [hτ'] at hτ''
    simpa only [m', hτ'] using hplace (ιp.comp τ') hτ''
  have hv' : ((ιp.comp τ).padicPrime p).IsSelfConjugate := hτ'.symm ▸ hv
  simpa only [m', hτ'] using two_nsmul_eq_of_isSelfConjugate p ιp hm' hplace' hv'

end TauCeti.NumberField
