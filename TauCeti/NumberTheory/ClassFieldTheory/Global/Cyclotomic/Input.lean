/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.Algebra.Module.CharacterModule
public import TauCeti.Data.ZMod.Units
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius.Basic
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Characters for the cyclotomic input to global class field theory

Let `q > 1` and `N > 0`, and put `m = q ^ N - 1`. The class of `q` in `(ZMod m)ˣ` has exact
order `N` (`ZMod.orderOf_unitOfCoprime_pow_sub_one`). Consequently there is an additive
character of `(ZMod m)ˣ` taking `q` to `1 / N` in `ℚ / ℤ`. Composing this character with the
action on a primitive `m`-th root of unity gives a character of a cyclotomic Galois group with the
same prescribed value.

These are the finite-group ingredients in the cyclotomic construction used to produce an idele
class of invariant `1 / N`: at a finite place with residue cardinality `q`, arithmetic Frobenius
acts on the `m`-th roots of unity as the `q`-th power. The global carry class attached to the
resulting character therefore has local invariant `1 / N` at a uniformizer of that place.

## Main results

* `CharacterModule.exists_apply_unitOfCoprime_pow_sub_one`: a character of
  `(ZMod (q ^ N - 1))ˣ` takes `q` to `1 / N`; it is obtained from the general
  `TauCeti.CharacterModule.exists_apply_eq_inv_addOrderOf`.
* `IsPrimitiveRoot.exists_character_autToPow_apply`: the corresponding character on a
  cyclotomic Galois group.
* `TauCeti.ClassFieldTheory.exists_character_cyclotomicField_apply_eq_one_div`: for an extension
  `L/K` with `L` a number field and each `n`, some `Gal(L(μ_m)/K)` has a character that takes the
  value `1 / n`.

## References

* J. S. Milne, *Class Field Theory*, Chapter VII, Lemma 7.3.
-/

public section

noncomputable section

open IsDedekindDomain NumberField

namespace TauCeti

namespace CharacterModule

/-- If `q > 1` and `N > 0`, there is a character of `(ZMod (q ^ N - 1))ˣ` taking the class of
`q` to `1 / N`. -/
theorem exists_apply_unitOfCoprime_pow_sub_one (q N : ℕ) (hq : 1 < q) (hN : N ≠ 0) :
    ∃ χ : CharacterModule (Additive (ZMod (q ^ N - 1))ˣ),
      χ (.ofMul (ZMod.unitOfCoprime q (Nat.coprime_pow_sub_one (Nat.ne_zero_of_lt hq) hN))) =
        ((1 / N : ℚ) : AddCircle (1 : ℚ)) := by
  let u := ZMod.unitOfCoprime q (Nat.coprime_pow_sub_one (Nat.ne_zero_of_lt hq) hN)
  have horder : addOrderOf (Additive.ofMul u) = N := by
    rw [addOrderOf_ofMul_eq_orderOf, ZMod.orderOf_unitOfCoprime_pow_sub_one q N hq hN]
  obtain ⟨χ, hχ⟩ :=
    exists_apply_eq_inv_addOrderOf (Additive.ofMul u)
  exact ⟨χ, by simpa only [horder] using hχ⟩

end CharacterModule

end TauCeti

namespace IsPrimitiveRoot

/-- **The prescribed cyclotomic character.** Let `ζ` be a primitive `(q ^ N - 1)`-th root of
unity in an extension `E/K`. There is a character of `Aut(E/K)` taking every automorphism acting
on `ζ` by the `q`-th power to `1 / N`. For `N = 0` this value is `0` by convention, and the zero
character has it.

For `N > 0`, at a finite place of residue cardinality `q`, the condition `ζ ^ q = σ ζ` is
precisely the arithmetic Frobenius action on roots of unity. -/
theorem exists_character_autToPow_apply {K E : Type*} [CommRing K] [CommRing E] [IsDomain E]
    [Algebra K E]
    {q N : ℕ} (hq : 1 < q) {ζ : E}
    (hζ : IsPrimitiveRoot ζ (q ^ N - 1)) :
    ∃ χ : Additive (E ≃ₐ[K] E) →+ AddCircle (1 : ℚ),
      ∀ σ : E ≃ₐ[K] E,
        ζ ^ q = σ ζ →
          χ (.ofMul σ) = ((1 / N : ℚ) : AddCircle (1 : ℚ)) := by
  rcases eq_or_ne N 0 with rfl | hN
  · exact ⟨0, by simp⟩
  let _ : NeZero (q ^ N - 1) := ⟨by
    have : 1 < q ^ N := one_lt_pow₀ hq hN
    omega⟩
  obtain ⟨χ, hχ⟩ := TauCeti.CharacterModule.exists_apply_unitOfCoprime_pow_sub_one q N hq hN
  refine ⟨χ.comp (hζ.autToPow K).toAdditive, fun σ hσ ↦ ?_⟩
  -- `χ : CharacterModule _` is a semireducible definition for an `→+`, so
  -- `AddMonoidHom.comp_apply` cannot rewrite the composite (the term is ill-typed at instance
  -- transparency); evaluate it definitionally instead.
  change χ (.ofMul (hζ.autToPow K σ)) = _
  have haut : hζ.autToPow K σ =
      ZMod.unitOfCoprime q (Nat.coprime_pow_sub_one (Nat.ne_zero_of_lt hq) hN) :=
    Units.ext ((hζ.coe_autToPow_eq_natCast_iff.2 hσ.symm).trans (ZMod.coe_unitOfCoprime _ _).symm)
  rw [haut, hχ]

end IsPrimitiveRoot

namespace TauCeti.ClassFieldTheory

variable (K L : Type*) [Field K] [Field L] [NumberField L] [Algebra K L]

/-- **Characters with a prescribed value.** For each `n` there is a cyclotomic extension `L(μ_m)` of
`L` such that some character of `Gal(L(μ_m)/K)` takes the value `1/n`. -/
theorem exists_character_cyclotomicField_apply_eq_one_div (n : ℕ) :
    ∃ (m : ℕ) (_ : NeZero m) (χ : Additive Gal(CyclotomicField m L/K) →+ AddCircle (1 : ℚ))
      (σ : Gal(CyclotomicField m L/K)), χ (.ofMul σ) = ((1 / n : ℚ) : AddCircle (1 : ℚ)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨1, inferInstance, 0, 1, by simp⟩
  -- Take `m = q ^ n - 1` for the norm `q` of a prime `v` of `L`.
  let v : HeightOneSpectrum (𝓞 L) := Classical.arbitrary _
  obtain ⟨q, hqv⟩ : ∃ q, q = Ideal.absNorm v.asIdeal := ⟨_, rfl⟩
  have hq : 1 < q := hqv ▸ Ideal.one_lt_absNorm v.ne_bot v.isPrime.ne_top
  have : NeZero (q ^ n - 1) := ⟨(Nat.sub_pos_of_lt (Nat.one_lt_pow hn hq)).ne'⟩
  let M := CyclotomicField (q ^ n - 1) L
  have : IsGalois L M := IsCyclotomicExtension.isGalois {q ^ n - 1} L M
  have hζ := IsCyclotomicExtension.zeta_spec (q ^ n - 1) L M
  obtain ⟨χ, hχ⟩ := hζ.exists_character_autToPow_apply (K := K) hq
  obtain ⟨w, hw⟩ := HeightOneSpectrum.under_surjective (𝓞 L) (𝓞 M) v
  have : w.asIdeal.LiesOver v.asIdeal := hw ▸ inferInstance
  have : Finite (𝓞 M ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  -- An arithmetic Frobenius at `w` raises the root of unity to its `q`-th power.
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 L) Gal(M/L) w.asIdeal
  refine ⟨q ^ n - 1, ‹_›, χ, σ.restrictScalars K, hχ _ ?_⟩
  refine ((hσ.apply_eq_pow_absNorm_of_pow_eq_one hζ.pow_eq_one v (fun h ↦ v.isPrime.ne_top ?_)
    w.asIdeal).trans (congrArg _ hqv.symm)).symm
  -- `q` lies in `v`, so `q ^ n - 1` does not.
  have hqv' : (q : 𝓞 L) ∈ v.asIdeal := hqv ▸ Ideal.absNorm_mem _
  rw [Ideal.eq_top_iff_one]
  rw [Nat.cast_pred (Nat.pow_pos (by lia)), Nat.cast_pow] at h
  simpa using sub_mem (Ideal.pow_mem_of_mem _ hqv' n (by lia)) h

end TauCeti.ClassFieldTheory
