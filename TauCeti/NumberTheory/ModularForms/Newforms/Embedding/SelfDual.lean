/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.Embedding.Nebentypus
public import TauCeti.NumberTheory.ModularForms.Newforms.SelfDual
import TauCeti.Algebra.Group.Hom.Instances
import TauCeti.NumberTheory.ModularForms.Newforms.PeterssonAdjoint
import TauCeti.NumberTheory.ModularForms.Newforms.StrongMultiplicityOne.Basic

/-!
# Self-duality under embeddings of newform coefficients

A newform is self-dual if and only if its nebentypus equals its inverse and its Fourier
coefficient `a_p` vanishes at each good prime outside any chosen finite set for which `χ(p) ≠ 1`.
Consequently, a coefficient-field embedding carrying the Fourier coefficients of one newform to
those of another at all but finitely many indices coprime to the level preserves and reflects
self-duality. In particular, the unique newform realizing an embedding of the coefficient field of
a self-dual newform is itself self-dual. Taking the dual also commutes with transporting
coefficients by a ring endomorphism of `ℂ`.

## Provenance

The earlier statement `exists_selfDual_galoisConjugate_newform_of_isSelfDual` appears in
[AINTLIB #5216](https://github.com/CBirkbeck/AINTLIB/pull/5216).
Xiangmiao Yin used the good-prime criterion to transport self-duality.

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005], §6.5.
* [T. Miyake, *Modular forms*][miyake1989], Theorem 4.6.13.
* K. A. Ribet, *Galois representations attached to eigenforms with Nebentypus*, Proposition 3.3.
-/

public section

open UpperHalfPlane TauCeti
open scoped ComplexConjugate

namespace HeckeRing.GL2.Newform

/-- A coefficient-field embedding relating the Fourier coefficients away from the level outside
a finite set preserves and reflects self-duality. -/
theorem isSelfDual_iff_of_qExpansion_coeff_eq_map {N : ℕ} [NeZero N] {k : ℤ} {f g : Newform N k}
    (σ : CoefficientField f →+* ℂ) {S : Finset ℕ}
    (h : ∀ n : ℕ+, Nat.Coprime (n : ℕ) N → (n : ℕ) ∉ S →
      (qExpansion 1 g.toCuspForm).coeff n =
        σ ⟨(qExpansion 1 f.toCuspForm).coeff n, coeff_mem_CoefficientField f n⟩) :
    f.IsSelfDual ↔ g.IsSelfDual := by
  have heq (u v : (ZMod N)ˣ) : (g.χ u : ℂ) = g.χ v ↔ (f.χ u : ℂ) = f.χ v := by
    rw [χ_apply_eq_map_of_qExpansion_coeff_eq_map σ h u,
      χ_apply_eq_map_of_qExpansion_coeff_eq_map σ h v, σ.injective.eq_iff, Subtype.ext_iff]
  have hone (u : (ZMod N)ˣ) : (g.χ u : ℂ) = 1 ↔ (f.χ u : ℂ) = 1 := by
    simpa using heq u 1
  rw [isSelfDual_iff_inv_χ_eq_and_forall_notMem_prime_coeff_eq_zero_of_χ_apply_ne_one f S,
    isSelfDual_iff_inv_χ_eq_and_forall_notMem_prime_coeff_eq_zero_of_χ_apply_ne_one g S]
  simp only [MonoidHom.inv_eq_self_iff_forall_apply_inv_eq, Units.ext_iff]
  refine and_congr (forall_congr' fun u ↦ (heq _ _).symm) ?_
  refine forall_congr' fun p ↦ forall_congr' fun hp ↦ forall_congr' fun hpN ↦
    forall_congr' fun hpS ↦ imp_congr (not_congr (hone _).symm) ?_
  have hcoeff := h ⟨p, hp.pos⟩ hpN hpS
  simp only [PNat.mk_coe] at hcoeff
  rw [hcoeff, map_eq_zero σ, Subtype.ext_iff, IntermediateField.coe_zero]

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- Taking the dual of a newform commutes with transporting its coefficients by a ring
endomorphism `σ` of `ℂ`. -/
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
    _ = σ ((f.χ u : ℂ) * conj ((qExpansion 1 f.toCuspForm).coeff p)) := by rw [map_mul, hχ u]
    _ = σ ((qExpansion 1 f.toCuspForm).coeff p) :=
      congrArg σ (f.qExpansion_coeff_eq_χ_mul_conj hp hpN).symm
    _ = (qExpansion 1 g.toCuspForm).coeff p := hpG.symm
    _ = _ := g.qExpansion_coeff_eq_χ_mul_conj hp hpN

end HeckeRing.GL2.Newform
