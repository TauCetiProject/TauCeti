/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.CoefficientField.Conjugation
public import TauCeti.NumberTheory.ModularForms.Newforms.NumberField
public import TauCeti.NumberTheory.NumberField.ComplexConjugation.CMField
import Mathlib.Algebra.Algebra.Hom.Rat
import TauCeti.FieldTheory.IsAlgClosed.AlgebraicEmbedding
import TauCeti.NumberTheory.ModularForms.Newforms.Embedding.Realization
import TauCeti.NumberTheory.ModularForms.Newforms.Satake
import TauCeti.NumberTheory.ModularForms.Newforms.StrongMultiplicityOne.Basic

/-!
# Totally real and CM coefficient fields of newforms

If `g` is the conjugate of `f` by a ring homomorphism `σ : ℂ →+* ℂ`, then `g.conj` is the
conjugate of `f.conj` by `σ`. At the good primes this follows from the Petersson adjoint
formula and transport of the nebentypus. Strong multiplicity one gives the identity of
newforms and hence the identity on all Fourier coefficients, including at the bad primes.

It follows that complex conjugation on the coefficient field of `f` acts as complex
conjugation under every embedding into `ℂ`. The coefficient field is totally real exactly
when `f` is self-dual and is CM exactly when `f` is not self-dual.

## Provenance

David Kurniadi Angdinata proved commutation for automorphisms of ℂ and both signature
criteria in [LeanBridge](https://github.com/CBirkbeck/LeanBridge/blob/ac7c63720660d7eb627d0436dbf087afd2a1bf5a/LeanBridge/ForMathlib/NumberTheory/ModularForms/Newform/CoefficientFieldCM.lean#L144-L230)
(Apache-2.0). Xiangmiao Yin adapted the criteria to Tau Ceti and proved commutation for
arbitrary ring endomorphisms of ℂ using conjugate newforms and strong multiplicity one.

## References

* K. A. Ribet, *Galois representations attached to eigenforms with Nebentypus*, Proposition 3.2.
-/

public section

open UpperHalfPlane TauCeti NumberField NumberField.ComplexEmbedding
open scoped ComplexConjugate

namespace HeckeRing.GL2.Newform

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- Taking the dual of a newform commutes with taking its coefficientwise conjugate by `σ`. -/
theorem eq_conj_of_qExpansion_coeff_eq_map (σ : ℂ →+* ℂ) {f g g' : Newform N k}
    (hg : ∀ n : ℕ+, (qExpansion 1 g.toCuspForm).coeff n =
      σ ((qExpansion 1 f.toCuspForm).coeff n))
    (hg' : ∀ n : ℕ+, (qExpansion 1 g'.toCuspForm).coeff n =
      σ ((qExpansion 1 f.conj.toCuspForm).coeff n)) : g' = g.conj := by
  have hχ (u : (ZMod N)ˣ) : (g.χ u : ℂ) = σ (f.χ u : ℂ) :=
    χ_apply_eq_map_of_qExpansion_coeff_eq_map (σ.comp (CoefficientField f).val.toRingHom)
      (S := ∅) (fun n _ _ ↦ hg n) u
  have hχ' (u : (ZMod N)ˣ) : (g'.χ u : ℂ) = σ (f.conj.χ u : ℂ) :=
    χ_apply_eq_map_of_qExpansion_coeff_eq_map (σ.comp (CoefficientField f.conj).val.toRingHom)
      (S := ∅) (fun n _ _ ↦ hg' n) u
  apply eq_of_forall_prime_eigenvalue_eq
  · refine MonoidHom.ext fun u ↦ Units.ext ?_
    simpa [χ_conj, hχ u] using hχ' u
  intro p hp hpN
  rw [← g'.qExpansion_coeff_eq_eigenvalue ⟨p, hp.pos⟩ hpN,
    ← g.conj.qExpansion_coeff_eq_eigenvalue ⟨p, hp.pos⟩ hpN, PNat.mk_coe, qExpansion_coeff_conj]
  have hp' := hg' ⟨p, hp.pos⟩
  simp only [PNat.mk_coe, qExpansion_coeff_conj] at hp'
  have hpG := hg ⟨p, hp.pos⟩
  simp only [PNat.mk_coe] at hpG
  rw [hp']
  let u := ZMod.unitOfCoprime p hpN
  apply mul_left_cancel₀ (g.χ u).ne_zero
  calc
    _ = σ (f.dirichletLift p * conj ((qExpansion 1 f.toCuspForm).coeff p)) := by
      rw [map_mul, f.dirichletLift_apply_of_coprime hpN, hχ u]
    _ = σ ((qExpansion 1 f.toCuspForm).coeff p) :=
      congrArg σ (f.qExpansion_coeff_eq_dirichletLift_mul_conj hp hpN).symm
    _ = (qExpansion 1 g.toCuspForm).coeff p := hpG.symm
    _ = _ := by
      simpa only [g.dirichletLift_apply_of_coprime hpN] using
        g.qExpansion_coeff_eq_dirichletLift_mul_conj hp hpN

variable (f : Newform N k)

/-- Every ring endomorphism of `ℂ` commutes with complex conjugation on all Fourier coefficients
of a newform. -/
theorem map_conj_qExpansion_coeff (σ : ℂ →+* ℂ) (n : ℕ) :
    σ (conj ((qExpansion 1 f.toCuspForm).coeff n)) =
      conj (σ ((qExpansion 1 f.toCuspForm).coeff n)) := by
  obtain rfl | hn := n.eq_zero_or_pos
  · simp [CuspFormClass.qExpansion_coeff_zero f.toCuspForm one_pos
      (one_mem_strictPeriods_Gamma1_map N)]
  obtain ⟨g, hg, _⟩ := (f.existsUnique_qExpansion_coeff_eq_map
    (σ.comp (CoefficientField f).val.toRingHom)).exists
  obtain ⟨g', hg', _⟩ := (f.conj.existsUnique_qExpansion_coeff_eq_map
    (σ.comp (CoefficientField f.conj).val.toRingHom)).exists
  calc
    _ = σ ((qExpansion 1 f.conj.toCuspForm).coeff n) := by rw [qExpansion_coeff_conj]
    _ = (qExpansion 1 g'.toCuspForm).coeff n := (hg' ⟨n, hn⟩).symm
    _ = conj ((qExpansion 1 g.toCuspForm).coeff n) := by
      rw [eq_conj_of_qExpansion_coeff_eq_map σ hg hg', qExpansion_coeff_conj]
    _ = _ := congrArg conj (hg ⟨n, hn⟩)

/-- Every ring endomorphism of `ℂ` commutes with complex conjugation on the coefficient field
of a newform. -/
theorem map_conj_of_mem_coefficientField (σ : ℂ →+* ℂ) {x : ℂ}
    (hx : x ∈ CoefficientField f) : σ (conj x) = conj (σ x) := by
  let s := σ.toRatAlgHom
  let c := (starRingEnd ℂ).toRatAlgHom
  have h : (s.comp c).comp (CoefficientField f).val =
      (c.comp s).comp (CoefficientField f).val := by
    apply IntermediateField.algHom_ext_of_eq_adjoin ℚ (CoefficientField_def f)
    rintro _ ⟨n, rfl⟩
    exact f.map_conj_qExpansion_coeff σ n
  exact DFunLike.congr_fun h ⟨x, hx⟩

/-- Under every embedding of the coefficient field into `ℂ`, its canonical involution acts as
complex conjugation. -/
theorem isConj_coefficientFieldConj (φ : CoefficientField f →+* ℂ) :
    IsConj φ f.coefficientFieldConj := by
  obtain ⟨σ, hσ⟩ :=
    IntermediateField.exists_ringEquiv_apply_eq_of_isAlgebraic (CoefficientField f) φ
  apply RingHom.ext
  intro x
  change conj (φ x) = φ (f.coefficientFieldConj x)
  rw [← hσ, ← hσ, coe_coefficientFieldConj_apply]
  exact (f.map_conj_of_mem_coefficientField σ.toRingHom x.property).symm

/-- The coefficient field is totally real exactly when the newform is self-dual. -/
theorem isTotallyReal_coefficientField_iff :
    NumberField.IsTotallyReal (CoefficientField f) ↔ f.IsSelfDual := by
  rw [← f.coefficientFieldConj_eq_one_iff]
  constructor
  · intro h
    exact (f.isConj_coefficientFieldConj (CoefficientField f).val.toRingHom).ext
      (NumberField.IsTotallyReal.complexEmbedding_isReal _).isConjGal_one
  · intro h
    refine ⟨fun w ↦ ?_⟩
    rw [← w.mk_embedding, NumberField.InfinitePlace.isReal_mk_iff]
    exact isConj_one_iff.mp (h ▸ f.isConj_coefficientFieldConj _)

/-- The coefficient field is CM exactly when the newform is not self-dual. -/
theorem isCMField_coefficientField_iff :
    NumberField.IsCMField (CoefficientField f) ↔ ¬ f.IsSelfDual := by
  rw [← f.coefficientFieldConj_eq_one_iff]
  constructor
  · intro h hc
    exact NumberField.IsTotallyComplex.complexEmbedding_not_isReal
      (CoefficientField f).val.toRingHom
      (isConj_one_iff.mp (hc ▸ f.isConj_coefficientFieldConj _))
  · exact fun hc ↦ TauCeti.NumberField.isCMField_of_forall_isConj hc f.isConj_coefficientFieldConj

end HeckeRing.GL2.Newform
