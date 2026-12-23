/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.DirichletDensity
public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.PrimeDensity

/-!
# Split places outside a finite set

A finite place `w` of a CM field `E` with `conj w ≠ w` is a split place. There are infinitely many
(`TauCeti.NumberField.IsCMField.infinite_setOf_conjPlace_ne`), so some lie outside any given finite
set. In fact the split places of prime norm outside a finite set have Dirichlet density one
(`TauCeti.NumberField.IsCMField.hasDirichletDensity_prime_absNorm_conjPlace_ne_notMem`).

When `K ⊆ E` is an extension of CM fields with `K` imaginary quadratic (`[K : ℚ] = 2`), every prime
of `𝓞 K` above `u ∩ ℤ` is `u` or `conj u`
(`IsDedekindDomain.HeightOneSpectrum.eq_or_eq_conjPlace_of_finrank_eq_two`). Consequently, if a
finite set `S` of finite places of `E` satisfies `2 · |S| < |primesOver (u ∩ ℤ) (𝓞 E)|`, there is
a finite place `v` of `E` lying over `u` with `v ∉ S` and `conj v ∉ S`
(`IsDedekindDomain.HeightOneSpectrum.exists_liesOver_notMem_and_conjPlace_notMem`).

## Provenance

Adapted and generalized from `New.GaloisRep.IsSplitPrimeToDisc.exists_place_above_ne` in
`src/Lib/GaloisRep/Main/QuadraticStep.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`,
Apache 2.0, Copyright 2026 Anthropic, PBC).

## References

* J. Neukirch, *Algebraic Number Theory*, Springer, 1999, Chapter I, §9 (decomposition of primes
  in Galois extensions).
-/

public section

open NumberField NumberField.IsCMField Ideal

namespace TauCeti.NumberField.IsCMField

open IsDedekindDomain HeightOneSpectrum

variable (E : Type*) [Field E] [NumberField E] [IsCMField E]

/-- **A CM field has infinitely many split places**, that is, finite places that are not their own
conjugate. -/
theorem infinite_setOf_conjPlace_ne :
    {w : HeightOneSpectrum (𝓞 E) | w.conjPlace ≠ w}.Infinite := fun h ↦
  infinite_setOf_prime_absNorm (K := E) <|
    ((finite_prime_absNorm_and_conjPlace_eq E).union h).subset fun w hw ↦
      (em (w.conjPlace = w)).imp (⟨hw, ·⟩) id

variable {E} in
/-- **The split places of prime norm outside a finite set have Dirichlet density one** in a CM
field. -/
theorem hasDirichletDensity_prime_absNorm_conjPlace_ne_notMem
    {F : Set (HeightOneSpectrum (𝓞 E))} (hF : F.Finite) :
    NumberField.Set.HasDirichletDensity {w : HeightOneSpectrum (𝓞 E) |
      (Ideal.absNorm w.asIdeal).Prime ∧ w.conjPlace ≠ w ∧ w ∉ F} 1 := by
  have hdeg := hasDirichletDensity_compl_higherDegreePrimes (K := E)
  rw [compl_higherDegreePrimes] at hdeg
  refine hdeg.of_finite_symmDiff
    (((finite_prime_absNorm_and_conjPlace_eq E).union hF).subset fun w hw ↦ ?_)
  simp only [Set.mem_symmDiff, Set.mem_ofPred_eq, Set.mem_union] at hw ⊢
  tauto

end TauCeti.NumberField.IsCMField

namespace IsDedekindDomain.HeightOneSpectrum

variable {K E : Type*} [Field K] [NumberField K] [IsCMField K]
  [Field E] [NumberField E] [IsCMField E] [Algebra K E]

/-- **Avoiding finitely many places and their conjugates above a place of an imaginary quadratic
subfield.** Let `K ⊆ E` be CM fields with `[K : ℚ] = 2` and `u` a finite place of `K`. If
`2 · |S| < |primesOver (u ∩ ℤ) (𝓞 E)|`, some `v` over `u` satisfies `v ∉ S` and `conj v ∉ S`. -/
theorem exists_liesOver_notMem_and_conjPlace_notMem
    (hK : Module.finrank ℚ K = 2) (u : HeightOneSpectrum (𝓞 K))
    (S : Finset (HeightOneSpectrum (𝓞 E)))
    (hS : 2 * S.card < ((u.asIdeal.under ℤ).primesOver (𝓞 E)).ncard) :
    ∃ v : HeightOneSpectrum (𝓞 E),
      v.asIdeal.LiesOver u.asIdeal ∧ v ∉ S ∧ v.conjPlace ∉ S := by
  classical
  let T : Finset (HeightOneSpectrum (𝓞 E)) := S ∪ S.image conjPlace
  have h_not_sub :
      ¬ ((u.asIdeal.under ℤ).primesOver (𝓞 E) ⊆ (T.image asIdeal : Set (Ideal (𝓞 E)))) := by
    intro h_sub
    have h_le := Set.ncard_le_ncard h_sub (T.image asIdeal).finite_toSet
    rw [Set.ncard_coe_finset] at h_le
    have hT : T.card ≤ S.card + (S.image conjPlace).card := Finset.card_union_le S _
    have := Finset.card_image_le (f := conjPlace) (s := S)
    have := Finset.card_image_le (f := asIdeal) (s := T)
    omega
  obtain ⟨P, ⟨hP_prime, hP_over⟩, hP_notMem⟩ := Set.not_subset.mp h_not_sub
  let v₀ : HeightOneSpectrum (𝓞 E) :=
    ⟨P, hP_prime, Ideal.ne_bot_of_mem_primesOver
      (fun h ↦ u.ne_bot (Ideal.eq_bot_of_under_eq_bot h)) ⟨hP_prime, hP_over⟩⟩
  have hv₀_T : v₀ ∉ T := fun hv ↦ hP_notMem (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hv))
  have hv₀_S : v₀ ∉ S := fun h ↦ hv₀_T (Finset.mem_union_left _ h)
  have hv₀_cS : v₀.conjPlace ∉ S := fun h ↦
    hv₀_T (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, h, conjPlace_conjPlace _⟩))
  have : (P.under (𝓞 K)).LiesOver (u.asIdeal.under ℤ) :=
    ⟨by rw [Ideal.under_under, ← Ideal.over_def P (u.asIdeal.under ℤ)]⟩
  rcases eq_or_eq_conjPlace_of_finrank_eq_two hK u (Q := P.under (𝓞 K)) with hQ | hQ
  · exact ⟨v₀, ⟨hQ.symm⟩, hv₀_S, hv₀_cS⟩
  · have : v₀.asIdeal.LiesOver u.conjPlace.asIdeal := ⟨hQ.symm⟩
    exact ⟨v₀.conjPlace, by rw [← conjPlace_conjPlace u]; infer_instance,
      hv₀_cS, by simpa using hv₀_S⟩

end IsDedekindDomain.HeightOneSpectrum
