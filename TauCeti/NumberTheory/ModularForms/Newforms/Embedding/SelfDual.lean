/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.Embedding.Nebentypus
public import TauCeti.NumberTheory.ModularForms.Newforms.SelfDual
import TauCeti.Algebra.Group.Hom.Instances

/-!
# Self-duality under embeddings of newform coefficients

A newform is self-dual if and only if its nebentypus equals its inverse and its Fourier
coefficient `a_p` vanishes at each good prime outside any chosen finite set for which `χ(p) ≠ 1`.
Consequently, a coefficient-field embedding carrying the Fourier coefficients of one newform to
those of another at all but finitely many indices coprime to the level preserves and reflects
self-duality. In particular, the unique newform realizing an embedding of the coefficient field of
a self-dual newform is itself self-dual.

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

end HeckeRing.GL2.Newform
