/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import TauCeti.AlgebraicGeometry.FormalScheme.Spf.CompletedAtPrime.Stalk
public import TauCeti.AlgebraicGeometry.FormalScheme.Spf.Stalk

import TauCeti.AlgebraicGeometry.FormalScheme.Spf.Morphism.Stalk
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.Ideal.Quotient.QuotientMap

/-!
# The localisation, the stalk and the completed localisation share their completion

Let `A` be an adic ring with ideal of definition `I`, and `p` a point of `Spf A`, an open
prime `𝔭 ⊇ I`. The canonical local homomorphisms
`A_𝔭 → 𝒪_{Spf A, p} → Â_𝔭 = lim_n (A ⧸ Iⁿ)_𝔭`
(`TauCeti.FormalScheme.Spf.localizationToStalk`, `TauCeti.FormalScheme.Spf.stalkToCompletedAtPrime`)
compose to the canonical map of `A_𝔭` into its `I`-adic completion. This file shows that both
induce isomorphisms modulo every ideal containing a power of `I` (EGA I, Ch. 0, 7.6.15–7.6.18 and
Ch. I, 10.1.5–10.1.6). In particular, for every `n`,
`A_𝔭 ⧸ Iⁿ A_𝔭 ≃ 𝒪_{Spf A, p} ⧸ Iⁿ 𝒪_{Spf A, p} ≃ Â_𝔭 ⧸ Iⁿ Â_𝔭`. Mathematically the first ring is
the localisation `(A ⧸ Iⁿ)_𝔭`; that identification is not formalised here.

* For the composite `A_𝔭 → Â_𝔭` this is a property of adic completions along a finitely generated
  ideal (`AdicCompletion.quotientMap_algebraMap_bijective_of_pow_le`).
* The map `A_𝔭 → 𝒪_{Spf A, p}` is surjective modulo `Iⁿ`: an element of the stalk is the germ of an
  element of some `A_{f}`, which is congruent modulo `Iⁿ` to an element of `A_f`. So both factors
  are bijective (`Ideal.quotientMap_bijective_of_comp_of_surjective`). Every ideal of the stalk
  containing a power of `I` is extended from `A_𝔭`, because the stalk is `A_𝔭` modulo `Iⁿ`.

Since `I ⊆ 𝔭` and the maximal ideal of each ring generates the maximal ideal of the next, the
`k`-th powers of the maximal ideals contain `Iᵏ` and correspond to each other. So the three rings
agree modulo the powers of their maximal ideals, and their maximal-ideal-adic completions are
isomorphic.

The `I`-adic completion `Â_𝔭` is not in general complete for its maximal ideal, and the
`I`-adic and maximal-ideal-adic completions must not be confused: for `A = k[t]` with the discrete
topology (`I = 0`) and `𝔭 = (t)`, all three rings are `k[t]_(t)`, whose maximal-ideal-adic
completion is `k⟦t⟧`.

## Main results

* `TauCeti.FormalScheme.Spf.stalkToCompletedAtPrime_comp_localizationToStalk`: the composite
  `A_𝔭 → 𝒪_{Spf A, p} → Â_𝔭` is the canonical map into the completion; its pointwise form is
  `TauCeti.FormalScheme.Spf.stalkToCompletedAtPrime_localizationToStalk`.
* `TauCeti.FormalScheme.Spf.quotientMap_localizationToStalk_bijective`: `A_𝔭 → 𝒪_{Spf A, p}` is
  bijective modulo every ideal of `A_𝔭` containing a power of `I`.
* `TauCeti.FormalScheme.Spf.quotientMap_stalkToCompletedAtPrime_bijective`: `𝒪_{Spf A, p} → Â_𝔭`
  is bijective modulo every ideal of the stalk containing a power of `I`.
* `TauCeti.FormalScheme.Spf.adicCompletionLocalizationToStalkEquiv`,
  `TauCeti.FormalScheme.Spf.adicCompletionStalkToCompletedAtPrimeEquiv`: the isomorphisms of the
  maximal-ideal-adic completions of `A_𝔭`, `𝒪_{Spf A, p}` and `Â_𝔭`.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. 0, 7.6.15–7.6.18,
  and Ch. I, 10.1.5–10.1.6.
-/

public section

universe u

open CategoryTheory IsLocalRing Opposite

namespace TauCeti.FormalScheme.Spf

open AdicRing

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]
  (p : carrier A)

/-- The composite `A_𝔭 → 𝒪_{Spf A, p} → Â_𝔭` is the canonical map of `A_𝔭` into its `I`-adic
completion `Â_𝔭`. -/
theorem stalkToCompletedAtPrime_comp_localizationToStalk :
    (stalkToCompletedAtPrime p).comp (localizationToStalk p) =
      algebraMap (Localization.AtPrime (p : PrimeSpectrum A).asIdeal) (CompletedAtPrime p) := by
  -- both are ring homomorphisms out of `A_𝔭`, so they agree once they agree on `A`
  refine IsLocalization.ringHom_ext (p : PrimeSpectrum A).asIdeal.primeCompl
    (RingHom.ext fun a ↦ ?_)
  let f : BasicNeighbourhood p := ⟨1, (p : PrimeSpectrum A).asIdeal.primeCompl.one_mem⟩
  -- even `simp only [stalkToCompletedAtPrime_germ]` does not fire on this goal, while `rw` does,
  -- so the steps up to the germ lemma stay a `rw`
  rw [RingHom.comp_apply, RingHom.comp_apply, localizationToStalk_algebraMap p f a,
    stalkToCompletedAtPrime_germ]
  simp [← IsScalarTower.algebraMap_apply]

/-- The map `𝒪_{Spf A, p} → Â_𝔭` sends the image of `x ∈ A_𝔭` in the stalk to the image of `x` in
the completion `Â_𝔭`. -/
@[simp]
theorem stalkToCompletedAtPrime_localizationToStalk
    (x : Localization.AtPrime (p : PrimeSpectrum A).asIdeal) :
    stalkToCompletedAtPrime p (localizationToStalk p x) = algebraMap _ (CompletedAtPrime p) x :=
  RingHom.congr_fun (stalkToCompletedAtPrime_comp_localizationToStalk p) x

/-- Every element of the stalk `𝒪_{Spf A, p}` is congruent modulo `Iⁿ` to the image of an element
of `A_𝔭`: it is the germ of an element of some `A_{f}`, and `A_f` is dense in `A_{f}`. -/
private theorem exists_sub_localizationToStalk_mem (n : ℕ) (s : (Spf A).presheaf.stalk p) :
    ∃ z, s - localizationToStalk p z ∈ ((IsAdicRing.ideal A).map
      (algebraMap A (Localization.AtPrime (p : PrimeSpectrum A).asIdeal)) ^ n).map
        (localizationToStalk p) := by
  obtain ⟨f, hf, x, rfl⟩ := exists_germ_eq p s
  let γ : CompletedAway A f →+* (Spf A).presheaf.stalk p := germAway p ⟨f, hf⟩
  have hγ := germAway_comp_algebraMap p ⟨f, hf⟩
  have hγ' (a : A) : γ (algebraMap A _ a) = localizationToStalk p (algebraMap A _ a) :=
    RingHom.congr_fun hγ a
  -- approximate `x` by `y = a / f ^ k` in `A_f`
  obtain ⟨y, hy⟩ := Ideal.exists_sub_mem_of_surjective_quotient_mk_comp
    ((CompletedAway.quotientMap_algebraMap_bijective_of_pow_le
      (le_refl ((IsAdicRing.ideal A).map (algebraMap A (Localization.Away f)) ^ n))).2.comp
        Ideal.Quotient.mk_surjective) x
  obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, ha⟩ := IsLocalization.surj (Submonoid.powers f) y
  obtain ⟨u, hu⟩ := (IsLocalization.map_units (Localization.AtPrime (p : PrimeSpectrum A).asIdeal)
    (⟨f ^ k, (p : PrimeSpectrum A).asIdeal.primeCompl.pow_mem hf k⟩ :
      (p : PrimeSpectrum A).asIdeal.primeCompl)).exists_right_inv
  have hy' : γ (algebraMap _ _ y) = localizationToStalk p (algebraMap A _ a * u) := by
    have h1 := congrArg (γ.comp (algebraMap (Localization.Away f) (CompletedAway A f))) ha
    have h2 := congrArg (localizationToStalk p) hu
    simp only [RingHom.comp_apply, map_mul, map_one, ← IsScalarTower.algebraMap_apply, hγ']
      at h1 h2 ⊢
    linear_combination (localizationToStalk p u) * h1 - γ (algebraMap _ _ y) * h2
  refine ⟨algebraMap A _ a * u, ?_⟩
  have h := Ideal.mem_map_of_mem γ hy
  rw [map_sub, hy', ← Ideal.map_pow, Ideal.map_map, Ideal.map_map, RingHom.comp_assoc,
    ← IsScalarTower.algebraMap_eq, hγ, ← Ideal.map_map, Ideal.map_pow] at h
  exact h

/-- Both `A_𝔭 → 𝒪_{Spf A, p}` and `𝒪_{Spf A, p} → Â_𝔭` are bijective modulo an ideal `𝔞` of `A_𝔭`
containing a power of `I`, and its extensions. -/
private theorem bijective_quotientMap_localizationToStalk_and_stalkToCompletedAtPrime
    {𝔞 : Ideal (Localization.AtPrime (p : PrimeSpectrum A).asIdeal)} {n : ℕ}
    (h : (IsAdicRing.ideal A).map
      (algebraMap A (Localization.AtPrime (p : PrimeSpectrum A).asIdeal)) ^ n ≤ 𝔞) :
    Function.Bijective (Ideal.quotientMap (𝔞.map (localizationToStalk p)) (localizationToStalk p)
        Ideal.le_comap_map) ∧
      Function.Bijective (Ideal.quotientMap ((𝔞.map (localizationToStalk p)).map
        (stalkToCompletedAtPrime p)) (stalkToCompletedAtPrime p) Ideal.le_comap_map) := by
  refine Ideal.quotientMap_bijective_of_comp_of_surjective ?_ fun x ↦ ?_
  · -- the composite is the canonical map of `A_𝔭` into its completion along `I A_𝔭`
    exact Ideal.quotientMap_bijective_congr
      (stalkToCompletedAtPrime_comp_localizationToStalk p).symm
      (AdicCompletion.quotientMap_algebraMap_bijective_of_pow_le
        ((IsAdicRing.ideal_spec A).1.map _) h)
  · obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨z, hz⟩ := exists_sub_localizationToStalk_mem p n s
    exact ⟨Ideal.Quotient.mk _ z, (Ideal.Quotient.eq.mpr (Ideal.map_mono h hz)).symm⟩

/-- **The localisation and the stalk agree modulo `Iⁿ`.** For an adic ring `A` and an ideal
`𝔞` of `A_𝔭` containing a power of `I A_𝔭`, for instance `Iⁿ A_𝔭` or a power of the maximal
ideal, the map `A_𝔭 ⧸ 𝔞 → 𝒪_{Spf A, p} ⧸ 𝔞 𝒪_{Spf A, p}` induced by `A_𝔭 → 𝒪_{Spf A, p}` is
bijective. -/
theorem quotientMap_localizationToStalk_bijective
    {𝔞 : Ideal (Localization.AtPrime (p : PrimeSpectrum A).asIdeal)} {n : ℕ}
    (h : (IsAdicRing.ideal A).map
      (algebraMap A (Localization.AtPrime (p : PrimeSpectrum A).asIdeal)) ^ n ≤ 𝔞) :
    Function.Bijective (Ideal.quotientMap (𝔞.map (localizationToStalk p)) (localizationToStalk p)
      Ideal.le_comap_map) :=
  (bijective_quotientMap_localizationToStalk_and_stalkToCompletedAtPrime p h).1

/-- **The stalk and the completed localisation agree modulo `Iⁿ`.** For an adic ring `A` and
an ideal `𝔟` of the stalk `𝒪_{Spf A, p}` containing a power of `I 𝒪_{Spf A, p}`, for instance
`Iⁿ 𝒪_{Spf A, p}` or a power of the maximal ideal, the map `𝒪_{Spf A, p} ⧸ 𝔟 → Â_𝔭 ⧸ 𝔟 Â_𝔭`
induced by `𝒪_{Spf A, p} → Â_𝔭` is bijective. -/
theorem quotientMap_stalkToCompletedAtPrime_bijective {𝔟 : Ideal ((Spf A).presheaf.stalk p)}
    {n : ℕ} (h : ((IsAdicRing.ideal A).map
      (algebraMap A (Localization.AtPrime (p : PrimeSpectrum A).asIdeal))).map
        (localizationToStalk p) ^ n ≤ 𝔟) :
    Function.Bijective (Ideal.quotientMap (𝔟.map (stalkToCompletedAtPrime p))
      (stalkToCompletedAtPrime p) Ideal.le_comap_map) := by
  set φ := localizationToStalk p
  set J := (IsAdicRing.ideal A).map
    (algebraMap A (Localization.AtPrime (p : PrimeSpectrum A).asIdeal))
  -- `𝔟` is extended from its contraction `𝔞`, which contains `Jⁿ`
  have h𝔞 : J ^ n ≤ 𝔟.comap φ := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact h
  have h𝔟 : (𝔟.comap φ).map φ = 𝔟 := Ideal.map_comap_of_quotientMap_surjective
    (quotientMap_localizationToStalk_bijective p (le_refl (J ^ n))).2 (by rwa [Ideal.map_pow])
  rw [← h𝔟]
  exact (bijective_quotientMap_localizationToStalk_and_stalkToCompletedAtPrime p h𝔞).2

/-! ### Maximal-ideal-adic completions -/

/-- The localisation `A_𝔭` and the stalk `𝒪_{Spf A, p}` agree modulo the powers of their maximal
ideals. -/
theorem quotientMap_localizationToStalk_maximalIdeal_pow_bijective (k : ℕ) :
    Function.Bijective (Ideal.quotientMap (maximalIdeal ((Spf A).presheaf.stalk p) ^ k)
      (localizationToStalk p)
      ((Ideal.pow_right_mono (maximalIdeal_comap (localizationToStalk p)).ge k).trans
        (Ideal.le_comap_pow _ k))) := by
  refine Ideal.quotientMap_bijective_of_eq ?_
    (quotientMap_localizationToStalk_bijective p (𝔞 := maximalIdeal _ ^ k)
      (Ideal.pow_right_mono (map_ideal_le_maximalIdeal p) k))
  rw [Ideal.map_pow, map_maximalIdeal_localizationToStalk]

/-- The stalk `𝒪_{Spf A, p}` and the completed localisation `Â_𝔭` agree modulo the powers of their
maximal ideals. -/
theorem quotientMap_stalkToCompletedAtPrime_maximalIdeal_pow_bijective (k : ℕ) :
    Function.Bijective (Ideal.quotientMap (maximalIdeal (CompletedAtPrime p) ^ k)
      (stalkToCompletedAtPrime p)
      ((Ideal.pow_right_mono (maximalIdeal_comap (stalkToCompletedAtPrime p)).ge k).trans
        (Ideal.le_comap_pow _ k))) := by
  refine Ideal.quotientMap_bijective_of_eq ?_
    (quotientMap_stalkToCompletedAtPrime_bijective p (𝔟 := maximalIdeal _ ^ k)
      (Ideal.pow_right_mono ((Ideal.map_mono (map_ideal_le_maximalIdeal p)).trans
        (map_maximalIdeal_localizationToStalk p).le) k))
  rw [Ideal.map_pow, map_maximalIdeal_stalkToCompletedAtPrime]

/-- **The localisation and the stalk share their completion.** The map `A_𝔭 → 𝒪_{Spf A, p}`
induces an isomorphism of the maximal-ideal-adic completions of `A_𝔭` and of the stalk. -/
noncomputable def adicCompletionLocalizationToStalkEquiv :
    AdicCompletion (maximalIdeal (Localization.AtPrime (p : PrimeSpectrum A).asIdeal))
        (Localization.AtPrime (p : PrimeSpectrum A).asIdeal) ≃+*
      AdicCompletion (maximalIdeal ((Spf A).presheaf.stalk p)) ((Spf A).presheaf.stalk p) :=
  letI := (localizationToStalk p).toAlgebra
  (AdicCompletion.mapEquivOfBijective (Algebra.ofId _ ((Spf A).presheaf.stalk p))
    (maximalIdeal_comap (localizationToStalk p)).ge
    (quotientMap_localizationToStalk_maximalIdeal_pow_bijective p)).toRingEquiv

/-- The isomorphism of the completions of `A_𝔭` and of the stalk extends `A_𝔭 → 𝒪_{Spf A, p}`. -/
@[simp]
theorem adicCompletionLocalizationToStalkEquiv_of
    (x : Localization.AtPrime (p : PrimeSpectrum A).asIdeal) :
    adicCompletionLocalizationToStalkEquiv p (AdicCompletion.of _ _ x) =
      AdicCompletion.of _ _ (localizationToStalk p x) :=
  letI := (localizationToStalk p).toAlgebra
  (AdicCompletion.mapEquivOfBijective_apply _ _ _ _).trans
    (AdicCompletion.mapₐ_of (Algebra.ofId _ ((Spf A).presheaf.stalk p))
      (maximalIdeal_comap (localizationToStalk p)).ge x)

/-- **The stalk and the completed localisation share their completion.** The map
`𝒪_{Spf A, p} → Â_𝔭` induces an isomorphism of the maximal-ideal-adic completions of the stalk and
of `Â_𝔭`. -/
noncomputable def adicCompletionStalkToCompletedAtPrimeEquiv :
    AdicCompletion (maximalIdeal ((Spf A).presheaf.stalk p)) ((Spf A).presheaf.stalk p) ≃+*
      AdicCompletion (maximalIdeal (CompletedAtPrime p)) (CompletedAtPrime p) :=
  letI := (stalkToCompletedAtPrime p).toAlgebra
  (AdicCompletion.mapEquivOfBijective (Algebra.ofId _ (CompletedAtPrime p))
    (maximalIdeal_comap (stalkToCompletedAtPrime p)).ge
    (quotientMap_stalkToCompletedAtPrime_maximalIdeal_pow_bijective p)).toRingEquiv

/-- The isomorphism of the completions of the stalk and of `Â_𝔭` extends
`𝒪_{Spf A, p} → Â_𝔭`. -/
@[simp]
theorem adicCompletionStalkToCompletedAtPrimeEquiv_of (x : (Spf A).presheaf.stalk p) :
    adicCompletionStalkToCompletedAtPrimeEquiv p (AdicCompletion.of _ _ x) =
      AdicCompletion.of _ _ (stalkToCompletedAtPrime p x) :=
  letI := (stalkToCompletedAtPrime p).toAlgebra
  (AdicCompletion.mapEquivOfBijective_apply _ _ _ _).trans
    (AdicCompletion.mapₐ_of (Algebra.ofId _ (CompletedAtPrime p))
      (maximalIdeal_comap (stalkToCompletedAtPrime p)).ge x)

end TauCeti.FormalScheme.Spf
