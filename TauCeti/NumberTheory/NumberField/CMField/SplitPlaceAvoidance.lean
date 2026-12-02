/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Over
public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.CMField.Inertia

/-!
# Conjugation of finite places over CM subfields and split-place avoidance

For an extension `K ⊆ E` of CM fields, complex conjugation of finite places commutes with
contraction of prime ideals (`IsDedekindDomain.HeightOneSpectrum.liesOver_conjPlace_of_liesOver`),
so any finite place of `E` lying over a split place of `K` (`conj u ≠ u`) is itself split
(`IsDedekindDomain.HeightOneSpectrum.conjPlace_ne_of_liesOver`).

When `K` is an imaginary quadratic field (`[K : ℚ] = 2`), its maximal real subfield is `ℚ`, so
every prime of `𝓞 K` above `u ∩ ℤ` is `u` or `conj u`
(`IsDedekindDomain.HeightOneSpectrum.eq_or_eq_conjPlace_of_finrank_eq_two`). Consequently, if a
finite set `S` of finite places of `E` satisfies `2 · |S| < |primesOver (u ∩ ℤ) (𝓞 E)|`, there is
a finite place `v` of `E` lying over `u` with `v ∉ S` and `conj v ∉ S`
(`IsDedekindDomain.HeightOneSpectrum.exists_liesOver_notMem_and_conjPlace_notMem`).

## Provenance

Adapted and generalized from `New.GaloisRep.IsSplitPrimeToDisc.isSplit_of_below` and
`New.GaloisRep.IsSplitPrimeToDisc.exists_place_above_ne` in
`src/Lib/GaloisRep/Main/QuadraticStep.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`,
Apache 2.0, Copyright 2026 Anthropic, PBC).

## References

* J. Neukirch, *Algebraic Number Theory*, Springer, 1999, Chapter I, §9 (decomposition of primes
  in Galois extensions).
-/

public section

open NumberField NumberField.IsCMField Ideal
open scoped Pointwise

namespace IsDedekindDomain.HeightOneSpectrum

variable {K E : Type*} [Field K] [NumberField K] [IsCMField K]
  [Field E] [NumberField E] [IsCMField E]

/-- The prime ideal of `conj w` is `complexConj E • w.asIdeal`. -/
theorem asIdeal_conjPlace (w : HeightOneSpectrum (𝓞 E)) :
    w.conjPlace.asIdeal = complexConj E • w.asIdeal := by
  have hw : w.conjPlace =
      equivOfRingEquiv (RingOfIntegers.mapRingEquiv (complexConj E).toRingEquiv) w :=
    (eq_conjPlace_iff.mpr (RingEquiv.valuation_equivOfRingEquiv _ w)).symm
  rw [hw, asIdeal_equivOfRingEquiv]
  rfl

/-- **Primes above `u ∩ ℤ` in an imaginary quadratic field.** If `K` is a CM field with
`[K : ℚ] = 2`, every prime ideal `Q` of `𝓞 K` lying over `u ∩ ℤ` is `u.asIdeal` or
`u.conjPlace.asIdeal`. -/
theorem eq_or_eq_conjPlace_of_finrank_eq_two (hK : Module.finrank ℚ K = 2)
    (u : HeightOneSpectrum (𝓞 K)) {Q : Ideal (𝓞 K)} [Q.IsPrime]
    [Q.LiesOver (u.asIdeal.under ℤ)] :
    Q = u.asIdeal ∨ Q = u.conjPlace.asIdeal := by
  have hKplus : Module.finrank ℚ (maximalRealSubfield K) = 1 := by
    have hmul := Module.finrank_mul_finrank ℚ (maximalRealSubfield K) K
    rw [Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield K) K, hK] at hmul
    omega
  have h_under : Q.under (𝓞 (maximalRealSubfield K)) =
      u.asIdeal.under (𝓞 (maximalRealSubfield K)) := by
    ext x
    obtain ⟨q, hq⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := Algebra.linearMap ℚ (maximalRealSubfield K))
      (by rw [Module.finrank_self, hKplus])).mp (algebraMap ℚ (maximalRealSubfield K)).injective
      x.val
    have hx_int : IsIntegral ℤ (algebraMap ℚ (maximalRealSubfield K) q) := hq.symm ▸ x.property
    obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_algebraMap_iff.mp hx_int)
    have hx_eq : x = algebraMap ℤ (𝓞 (maximalRealSubfield K)) n :=
      RingOfIntegers.ext (by simpa using hq.symm)
    rw [hx_eq, Ideal.under, Ideal.under, Ideal.mem_comap, Ideal.mem_comap, ← RingHom.comp_apply,
      ← IsScalarTower.algebraMap_eq ℤ (𝓞 (maximalRealSubfield K)) (𝓞 K)]
    exact SetLike.ext_iff.mp (Ideal.over_def Q (u.asIdeal.under ℤ)).symm n
  have : Q.LiesOver (u.asIdeal.under (𝓞 (maximalRealSubfield K))) := ⟨h_under.symm⟩
  have : u.asIdeal.LiesOver (u.asIdeal.under (𝓞 (maximalRealSubfield K))) := ⟨rfl⟩
  obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup
    (u.asIdeal.under (𝓞 (maximalRealSubfield K))) u.asIdeal Q (K ≃ₐ[maximalRealSubfield K] K)
  rcases eq_one_or_eq_complexConj σ with rfl | rfl
  · exact Or.inl (by simpa using hσ.symm)
  · exact Or.inr (by rw [asIdeal_conjPlace, hσ])

variable [Algebra K E]

/-- **Complex conjugation of finite places respects `LiesOver`.** For CM fields `K ⊆ E`, if `v`
lies over `u`, then `conj v` lies over `conj u`. -/
theorem liesOver_conjPlace_of_liesOver {v : HeightOneSpectrum (𝓞 E)}
    {u : HeightOneSpectrum (𝓞 K)} [v.asIdeal.LiesOver u.asIdeal] :
    v.conjPlace.asIdeal.LiesOver u.conjPlace.asIdeal := by
  rw [Ideal.liesOver_iff, asIdeal_conjPlace v, asIdeal_conjPlace u, under_complexConj_smul,
    ← Ideal.over_def v.asIdeal u.asIdeal]

/-- **Splitting lifts from a CM subfield.** For CM fields `K ⊆ E`, any finite place `v` of `E`
lying over a split finite place `u` of `K` (`conj u ≠ u`) is itself split (`conj v ≠ v`). -/
theorem conjPlace_ne_of_liesOver {v : HeightOneSpectrum (𝓞 E)}
    {u : HeightOneSpectrum (𝓞 K)} [v.asIdeal.LiesOver u.asIdeal]
    (hu : u.conjPlace ≠ u) : v.conjPlace ≠ v := by
  intro h
  have : v.conjPlace.asIdeal.LiesOver u.conjPlace.asIdeal := liesOver_conjPlace_of_liesOver
  exact hu (HeightOneSpectrum.ext <| by
    rw [Ideal.over_def v.conjPlace.asIdeal u.conjPlace.asIdeal, h,
      ← Ideal.over_def v.asIdeal u.asIdeal])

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
    exact ⟨v₀.conjPlace, by simpa using liesOver_conjPlace_of_liesOver (v := v₀) (u := u.conjPlace),
      hv₀_cS, by simpa using hv₀_S⟩

end IsDedekindDomain.HeightOneSpectrum
