/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.Fields
public import TauCeti.NumberTheory.ModularForms.Newforms.SelfDual
import Mathlib.NumberTheory.LSeries.PrimesInAP
import TauCeti.NumberTheory.ModularForms.Newforms.PeterssonAdjoint
import TauCeti.NumberTheory.ModularForms.Newforms.StrongMultiplicityOne.Nebentypus

/-!
# Self-duality under embeddings of newform coefficients

An embedding of a newform's coefficient field into ℂ that carries its positive-index
Fourier coefficients to those of another newform transports the nebentypus and preserves
self-duality. The Petersson adjoint formula detects self-duality from the good-prime
coefficients and the nebentypus by strong multiplicity one.

## Provenance

The character transport formula follows David Kurniadi Angdinata's implementation in
[LeanBridge](https://github.com/CBirkbeck/LeanBridge), Apache-2.0, commit `ac7c63720660`,
`Newform/GaloisConjugate.lean`, `IsGaloisConjugateBy.χ_eq`. Its coefficient-field version
appears in `Newform/Embedding.lean`, `IsEmbedding.χ_apply`.
Xiangmiao Yin used this formula and the good-prime criterion to transport self-duality.

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005], §6.5.
* [T. Miyake, *Modular forms*][miyake1989], Theorem 4.6.13.
* K. A. Ribet, *Galois representations attached to eigenforms with Nebentypus*, Proposition 3.3.
-/

public section

open UpperHalfPlane TauCeti
open scoped ComplexConjugate

namespace HeckeRing.GL2.Newform

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- Self-duality is detected by the nebentypus and the good primes outside any finite set. -/
theorem isSelfDual_iff_inv_χ_eq_and_forall_notMem_prime_coeff_eq_zero
    (f : Newform N k) (S : Finset ℕ) :
    f.IsSelfDual ↔ f.χ⁻¹ = f.χ ∧
      ∀ (p : ℕ) (_ : p.Prime) (hpN : p.Coprime N), p ∉ S →
        (f.χ (ZMod.unitOfCoprime p hpN) : ℂ) ≠ 1 →
          (qExpansion 1 f.toCuspForm).coeff p = 0 := by
  constructor
  · intro hf
    refine ⟨hf.inv_χ, fun p hp hpN _ hχ ↦ ?_⟩
    apply hf.qExpansion_coeff_eq_zero_of_dirichletLift_ne_one hp hpN
    rwa [dirichletLift_def, ← ZMod.coe_unitOfCoprime p hpN, MulChar.ofUnitHom_coe]
  · rintro ⟨hχ, hvan⟩
    rw [isSelfDual_iff_conj_eq]
    apply eq_of_forall_notMem_prime_eigenvalue_eq (S := S) (by rwa [χ_conj])
    intro p hp hpN hpS
    refine (f.eigenvalue_conj ⟨p, hp.pos⟩ hpN).trans ?_
    by_cases hpχ : (f.χ (ZMod.unitOfCoprime p hpN) : ℂ) = 1
    · have h := f.toEigenformAwayFromLevel.eigenvalue_eq_mul_conj hp hpN
      simpa only [hpχ, one_mul] using h.symm
    · rw [← f.qExpansion_coeff_eq_eigenvalue ⟨p, hp.pos⟩ hpN, PNat.mk_coe,
        hvan p hp hpN hpS hpχ, map_zero]

variable {f g : Newform N k} (σ : CoefficientField f →+* ℂ)
  (h : ∀ n : ℕ+, (qExpansion 1 g.toCuspForm).coeff n =
    σ ⟨(qExpansion 1 f.toCuspForm).coeff n, coeff_mem_CoefficientField f n⟩)

include h in
private theorem char_prime_eq_of_qExpansion_coeff_eq_map {p : ℕ} (hp : p.Prime)
    (hpN : p.Coprime N) :
    (g.χ (ZMod.unitOfCoprime p hpN) : ℂ) =
      σ ⟨(f.χ (ZMod.unitOfCoprime p hpN) : ℂ), char_mem_CoefficientField f _⟩ := by
  let t (n : ℕ+) : CoefficientField f := ⟨_, coeff_mem_CoefficientField f n⟩
  let r : ℕ+ := ⟨p, hp.pos⟩
  let r₂ : ℕ+ := ⟨p ^ 2, pow_pos hp.pos 2⟩
  have he : (⟨_, char_mem_CoefficientField f (ZMod.unitOfCoprime p hpN)⟩ : CoefficientField f) =
      (t r * t r - t r₂) / (p : CoefficientField f) ^ (k - 1) := by
    apply (CoefficientField f).val.injective
    rw [map_div₀, map_sub, map_mul, map_zpow₀, map_natCast]
    simpa [t, r, r₂] using char_prime_eq_coeff f hp hpN
  rw [he, char_prime_eq_coeff g hp hpN]
  simpa only [map_div₀, map_sub, map_mul, map_zpow₀, map_natCast, t, r, r₂, PNat.mk_coe] using
    congrArg₂ (fun a b : ℂ ↦ (a * a - b) / (p : ℂ) ^ (k - 1)) (h r) (h r₂)

include h in
/-- A coefficient-field embedding carrying the coefficients of `f` to those of `g`
also carries every value of the nebentypus of `f` to the corresponding value for `g`. -/
theorem χ_apply_eq_of_qExpansion_coeff_eq_map (u : (ZMod N)ˣ) :
    (g.χ u : ℂ) = σ ⟨(f.χ u : ℂ), char_mem_CoefficientField f u⟩ := by
  obtain ⟨p, hp, hpu⟩ := (Nat.infinite_setOfPred_prime_and_eq_mod u.isUnit).nonempty
  have hp' : p.Coprime N := (ZMod.isUnit_iff_coprime p N).mp (hpu.symm ▸ u.isUnit)
  have hu : ZMod.unitOfCoprime p hp' = u :=
    Units.ext <| by rw [ZMod.coe_unitOfCoprime, hpu]
  simpa [hu] using char_prime_eq_of_qExpansion_coeff_eq_map σ h hp hp'

omit [NeZero N] in
private theorem inv_character_iff (χ : (ZMod N)ˣ →* ℂˣ) :
    χ⁻¹ = χ ↔ ∀ u, (χ (u⁻¹) : ℂ) = χ u := by
  constructor
  · intro h u
    simpa using congrArg (fun ψ : (ZMod N)ˣ →* ℂˣ ↦ (ψ u : ℂ)) h
  · intro h
    exact MonoidHom.ext fun u ↦ Units.ext (by simpa using h u)

include h in
/-- Newforms with Fourier coefficients related by an embedding of the coefficient field
are self-dual simultaneously, in every weight. -/
theorem isSelfDual_iff_of_qExpansion_coeff_eq_map : f.IsSelfDual ↔ g.IsSelfDual := by
  have heq (u v : (ZMod N)ˣ) : (g.χ u : ℂ) = g.χ v ↔ (f.χ u : ℂ) = f.χ v := by
    rw [χ_apply_eq_of_qExpansion_coeff_eq_map σ h u,
      χ_apply_eq_of_qExpansion_coeff_eq_map σ h v, σ.injective.eq_iff, Subtype.ext_iff]
  have hone (u : (ZMod N)ˣ) : (g.χ u : ℂ) = 1 ↔ (f.χ u : ℂ) = 1 := by
    simpa using heq u 1
  have hzero (n : ℕ+) : (qExpansion 1 g.toCuspForm).coeff n = 0 ↔
      (qExpansion 1 f.toCuspForm).coeff n = 0 := by
    rw [h n, map_eq_zero, Subtype.ext_iff]
    rfl
  rw [isSelfDual_iff_inv_χ_eq_and_forall_notMem_prime_coeff_eq_zero f ∅,
    isSelfDual_iff_inv_χ_eq_and_forall_notMem_prime_coeff_eq_zero g ∅, inv_character_iff,
    inv_character_iff]
  refine and_congr (forall_congr' fun u ↦ (heq _ _).symm) ?_
  refine forall_congr' fun p ↦ forall_congr' fun hp ↦ forall_congr' fun hpN ↦
    forall_congr' fun _ ↦ ?_
  exact imp_congr (not_congr (hone _).symm) (hzero ⟨p, hp.pos⟩).symm

end HeckeRing.GL2.Newform
