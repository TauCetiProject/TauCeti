/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.Fields
import TauCeti.NumberTheory.DirichletCharacter.PrimeValues
import TauCeti.NumberTheory.MulChar.Galois.Orbit

/-!
# Nebentypus under embeddings of newform coefficients

An embedding carrying the Fourier coefficients of one newform to those of another at the good
indices outside a finite set carries every value of the nebentypus to the corresponding value.
At a good prime `p`, the two coefficients at `p` and `p²` determine the character value. Agreement
at almost all primes then determines the Dirichlet character.

## Provenance

The character transport formula follows David Kurniadi Angdinata's implementation in
[LeanBridge](https://github.com/CBirkbeck/LeanBridge), Apache-2.0, commit `ac7c63720660`,
`Newform/GaloisConjugate.lean`, `IsGaloisConjugateBy.χ_eq`. Its coefficient-field version
appears in `Newform/Embedding.lean`, `IsEmbedding.χ_apply`.
-/

public section

open Filter UpperHalfPlane TauCeti

namespace HeckeRing.GL2.Newform

variable {N : ℕ} [NeZero N] {k : ℤ} {f g : Newform N k} (σ : CoefficientField f →+* ℂ)

private theorem char_prime_eq_map_of_qExpansion_coeff_eq_map {p : ℕ} (hp : p.Prime)
    (hpN : p.Coprime N)
    (h₁ : (qExpansion 1 g.toCuspForm).coeff p =
      σ ⟨_, coeff_mem_CoefficientField f ⟨p, hp.pos⟩⟩)
    (h₂ : (qExpansion 1 g.toCuspForm).coeff (p ^ 2) =
      σ ⟨_, coeff_mem_CoefficientField f ⟨p ^ 2, pow_pos hp.pos 2⟩⟩) :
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
  rw [he, char_prime_eq_coeff g hp hpN, map_div₀, map_sub, map_mul, map_zpow₀, map_natCast,
    h₁, h₂]

/-- An embedding carrying the Fourier coefficients at good indices outside a finite set from
`f` to `g` carries the nebentypus of `f` to the nebentypus of `g`. -/
theorem χ_apply_eq_map_of_qExpansion_coeff_eq_map {S : Finset ℕ}
    (h : ∀ n : ℕ+, Nat.Coprime (n : ℕ) N → (n : ℕ) ∉ S → (qExpansion 1 g.toCuspForm).coeff n =
      σ ⟨_, coeff_mem_CoefficientField f n⟩) (u : (ZMod N)ˣ) :
    (g.χ u : ℂ) = σ ⟨(f.χ u : ℂ), char_mem_CoefficientField f u⟩ := by
  have hK : IntermediateField.adjoin ℚ (Set.range f.dirichletLift) ≤ CoefficientField f := by
    refine IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr fun a ↦ ?_)
    simpa only [SetLike.mem_coe, ZMod.natCast_zmod_val] using
      dirichletLift_mem_CoefficientField f a.val
  let φ := σ.comp (IntermediateField.inclusion hK).toRingHom
  have hval (a : ZMod N) : ((IntermediateField.inclusion hK).toRingHom
      (f.dirichletLift.restrictValues a) : ℂ) = f.dirichletLift a :=
    (IntermediateField.coe_inclusion hK _).trans (MulChar.coe_restrictValues_apply _ _)
  have hχ : g.dirichletLift = f.dirichletLift.restrictValues.ringHomComp φ := by
    rw [DirichletCharacter.eq_iff_eventually_apply_prime_eq, Nat.cofinite_eq_atTop]
    filter_upwards [eventually_gt_atTop (max N (S.sup id))] with p hpB hp
    have hpN := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (NeZero.pos N)
      ((le_max_left _ _).trans_lt hpB))
    have hout {n : ℕ} (hn : p ≤ n) : n ∉ S := fun hnS ↦
      (Finset.le_sup (f := id) hnS).not_gt (((le_max_right _ _).trans_lt hpB).trans_le hn)
    rw [g.dirichletLift_apply_of_coprime hpN, MulChar.ringHomComp_apply]
    have hprime := char_prime_eq_map_of_qExpansion_coeff_eq_map σ hp hpN
      (h ⟨p, hp.pos⟩ hpN (hout le_rfl))
      (h ⟨p ^ 2, pow_pos hp.pos 2⟩ (hpN.pow_left 2) (hout (Nat.le_self_pow two_ne_zero p)))
    refine hprime.trans ?_
    exact congrArg σ (Subtype.ext ((f.dirichletLift_apply_of_coprime hpN).symm.trans (hval p).symm))
  have hu := DFunLike.congr_fun hχ (u : ZMod N)
  rw [g.dirichletLift_def, MulChar.ofUnitHom_coe, MulChar.ringHomComp_apply] at hu
  refine hu.trans (congrArg σ (Subtype.ext ?_))
  simp only [hval, f.dirichletLift_def, MulChar.ofUnitHom_coe]

end HeckeRing.GL2.Newform
