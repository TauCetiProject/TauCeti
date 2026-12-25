/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.NumberTheory.Padics.PadicNumbers

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.NumberTheory.Padics.PadicIntegers
import TauCeti.RingTheory.Polynomial.Cyclotomic.PrimePow

/-!
# Irreducibility of the cyclotomic polynomial from the degree of a cyclotomic extension

Mathlib proves `[L : K] = φ n` for an `n`-th cyclotomic extension `L / K` once `Φ_n` is known to be
irreducible over `K` (`IsCyclotomicExtension.finrank`). This file records the converse: the degree
of `L / K` is always at most `φ n`, and as soon as it is at least `φ n` the polynomial `Φ_n` is
irreducible over `K`. That converse and Mathlib's forward direction give the equivalence
`IsCyclotomicExtension.irreducible_cyclotomic_iff_finrank_eq_totient`.

## Main results

* `IsPrimitiveRoot.finrank_eq_natDegree_minpoly`: `[L : K]` is the degree of the minimal
  polynomial of any primitive `n`-th root of unity of `L`.
* `IsPrimitiveRoot.adjoinRootCyclotomicEquiv`: if `Φ_n` is irreducible over `K`, then
  `K[X] ⧸ (Φ_n)` is isomorphic to `L`, the adjoined root going to a chosen primitive root.
* `IsCyclotomicExtension.finrank_le_totient`: `[L : K] ≤ φ n`.
* `IsCyclotomicExtension.irreducible_cyclotomic_of_totient_le_finrank`: if `φ n ≤ [L : K]` then
  `Φ_n` is irreducible over `K`.
* `IsCyclotomicExtension.irreducible_cyclotomic_iff_finrank_eq_totient`: `Φ_n` is irreducible over
  `K` if and only if `[L : K] = φ n`.
* `irreducible_cyclotomic_of_coprime_finrank`: irreducibility is preserved by a base change
  whose `finrank` is coprime to `φ n`.
* `irreducible_cyclotomic_of_fieldRange_inf_adjoin_eq_bot`: irreducibility over `F` is preserved
  by an extension `K / F` with `K ∩ F(ζ_n) = F`.
* `Polynomial.irreducible_cyclotomic_prime_pow_of_prime`: every `p`-power cyclotomic polynomial
  is irreducible over the fraction field of an integrally closed domain in which `p` is prime.
* `irreducible_cyclotomic_prime_pow_ratPadic`: every `p`-power cyclotomic polynomial is
  irreducible over `ℚ_p`.

## References

This is the degree bookkeeping of Milne, *Algebraic Number Theory*, proof of Proposition 6.2, and
of Sharifi, *Algebraic Number Theory*, proof of Lemma 3.1.13, where the base field is `ℚ`.
For local cyclotomic irreducibility, see Serre, *Local Fields*, Chapter IV, §4; the proof uses
the Eisenstein irreducibility of `Φ_{p^n}(X + 1)` over `ℤ_p`,
`Polynomial.irreducible_cyclotomic_prime_pow_comp_X_add_one`.
-/

public section

open Polynomial

/-- **The degree of a cyclotomic extension is that of a primitive root.** For an `n`-th cyclotomic
extension `L / K` and any primitive `n`-th root of unity `ζ ∈ L`, `[L : K]` is the degree of the
minimal polynomial of `ζ` over `K`: `L = K(ζ)` has the power basis `1, ζ, …`.

Source: Mathlib, proof of `IsCyclotomicExtension.finrank`. -/
theorem IsPrimitiveRoot.finrank_eq_natDegree_minpoly {n : ℕ} [NeZero n] {K L : Type*} [Field K]
    [CommRing L] [IsDomain L] [Algebra K L] [IsCyclotomicExtension {n} K L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ n) : Module.finrank K L = (minpoly K ζ).natDegree := by
  rw [(hζ.powerBasis K).finrank, IsPrimitiveRoot.powerBasis_dim]

/-- **`K[X] ⧸ (Φ_n)` is the `n`-th cyclotomic extension when `Φ_n` is irreducible.** For an
`n`-th cyclotomic extension `L / K` with `Φ_n` irreducible over `K` and a primitive `n`-th root of
unity `ζ ∈ L`, the `K`-algebra map `K[X] ⧸ (Φ_n) → L` sending the adjoined root to `ζ` is an
isomorphism: `Φ_n` is the minimal polynomial of the generator `ζ` of `L`. -/
noncomputable def IsPrimitiveRoot.adjoinRootCyclotomicEquiv {n : ℕ} [NeZero n] {K L : Type*}
    [Field K] [CommRing L] [IsDomain L] [Algebra K L] [IsCyclotomicExtension {n} K L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ n) (hirr : Irreducible (cyclotomic n K)) :
    AdjoinRoot (cyclotomic n K) ≃ₐ[K] L :=
  have := IsCyclotomicExtension.neZero' n K L
  AdjoinRoot.equiv' _ (hζ.powerBasis K)
    (by
      rw [IsPrimitiveRoot.powerBasis_gen, ← hζ.minpoly_eq_cyclotomic_of_irreducible hirr,
        AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
    (by
      rw [IsPrimitiveRoot.powerBasis_gen, aeval_def, eval₂_eq_eval_map, map_cyclotomic]
      exact hζ.isRoot_cyclotomic (NeZero.pos n))

/-- The isomorphism `K[X] ⧸ (Φ_n) ≃ₐ[K] L` sends the adjoined root to `ζ`. -/
@[simp]
theorem IsPrimitiveRoot.adjoinRootCyclotomicEquiv_root {n : ℕ} [NeZero n] {K L : Type*}
    [Field K] [CommRing L] [IsDomain L] [Algebra K L] [IsCyclotomicExtension {n} K L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ n) (hirr : Irreducible (cyclotomic n K)) :
    hζ.adjoinRootCyclotomicEquiv hirr (AdjoinRoot.root (cyclotomic n K)) = ζ := by
  simp [adjoinRootCyclotomicEquiv, AdjoinRoot.equiv'_apply]

/-- The inverse isomorphism `L ≃ₐ[K] K[X] ⧸ (Φ_n)` sends `ζ` to the adjoined root. -/
@[simp]
theorem IsPrimitiveRoot.adjoinRootCyclotomicEquiv_symm_self {n : ℕ} [NeZero n] {K L : Type*}
    [Field K] [CommRing L] [IsDomain L] [Algebra K L] [IsCyclotomicExtension {n} K L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ n) (hirr : Irreducible (cyclotomic n K)) :
    (hζ.adjoinRootCyclotomicEquiv hirr).symm ζ = AdjoinRoot.root (cyclotomic n K) := by
  rw [AlgEquiv.symm_apply_eq, adjoinRootCyclotomicEquiv_root]

namespace IsCyclotomicExtension

variable {n : ℕ} [NeZero n] (K : Type*) [Field K] (L : Type*) [CommRing L] [IsDomain L]
  [Algebra K L] [IsCyclotomicExtension {n} K L]

private theorem minpoly_zeta_dvd_cyclotomic : minpoly K (zeta n K L) ∣ cyclotomic n K :=
  -- A primitive `n`-th root of unity is a root of `Φ_n`.
  -- Mathlib's `IsPrimitiveRoot.minpoly_dvd_cyclotomic` does not apply here: it is stated over
  -- `ℤ`, needs the root to lie in `K` itself, and assumes `[CharZero K]`.
  have : NeZero (n : L) := IsCyclotomicExtension.neZero n K L
  minpoly.dvd K _ (aeval_zeta n K L)

/-- **The degree of a cyclotomic extension is at most `φ n`.**

The bound is unconditional: nothing is assumed about `cyclotomic n K`. That is what separates it
from Mathlib's `IsCyclotomicExtension.finrank`, which gives the sharper `[L : K] = φ n` but only
under `Irreducible (cyclotomic n K)`. Reach for this one when that irreducibility is unknown, or
is itself what is being proved.

Source: Milne, *Algebraic Number Theory*, proof of Prop. 6.2 ("we know `[ℚ[ζ] : ℚ] ≤ φ(p^r)`");
Sharifi, *Algebraic Number Theory*, proof of Lemma 3.1.13 ("`[ℚ(µ_{p^r}) : ℚ] ≤ deg Φ_{p^r}`"). -/
theorem finrank_le_totient : Module.finrank K L ≤ n.totient :=
  calc
    Module.finrank K L = (minpoly K (zeta n K L)).natDegree :=
      (zeta_spec n K L).finrank_eq_natDegree_minpoly
    _ ≤ (cyclotomic n K).natDegree :=
      natDegree_le_of_dvd (minpoly_zeta_dvd_cyclotomic K L) (cyclotomic_ne_zero n K)
    _ = n.totient := natDegree_cyclotomic n K

/-- **A cyclotomic extension of full degree has irreducible cyclotomic polynomial.** This is the
converse of Mathlib's `IsCyclotomicExtension.finrank`, and with it gives the equivalence
`irreducible_cyclotomic_iff_finrank_eq_totient`.

Source: Milne, *Algebraic Number Theory*, proof of Prop. 6.2 ("(3.34) implies
`[ℚ[ζ] : ℚ] ≥ φ(p^r)`. This proves (a)"); Sharifi, proof of Lemma 3.1.13 ("which forces
`[ℚ(µ_{p^r}) : ℚ] = p^{r−1}(p − 1)`"). -/
theorem irreducible_cyclotomic_of_totient_le_finrank (h : n.totient ≤ Module.finrank K L) :
    Irreducible (cyclotomic n K) := by
  have hint : IsIntegral K (zeta n K L) := (integral {n} K L).isIntegral _
  have hdeg : (cyclotomic n K).natDegree ≤ (minpoly K (zeta n K L)).natDegree := by
    rwa [natDegree_cyclotomic, ← (zeta_spec n K L).finrank_eq_natDegree_minpoly]
  rw [eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (cyclotomic.monic n K)
    (minpoly_zeta_dvd_cyclotomic K L) hdeg]
  exact minpoly.irreducible hint

/-- **`Φ_n` is irreducible over `K` exactly when the cyclotomic extension has degree `φ n`.** The
forward direction is Mathlib's `IsCyclotomicExtension.finrank`; the converse is
`irreducible_cyclotomic_of_totient_le_finrank`.

Source: as for the two lemmas it combines. -/
theorem irreducible_cyclotomic_iff_finrank_eq_totient :
    Irreducible (cyclotomic n K) ↔ Module.finrank K L = n.totient :=
  ⟨IsCyclotomicExtension.finrank L, fun h ↦ irreducible_cyclotomic_of_totient_le_finrank K L h.ge⟩

end IsCyclotomicExtension

/-- **Prime-power cyclotomic polynomials are irreducible over the fraction field of a ring in
which `p` is prime.** Let `R` be an integrally closed domain with fraction field `K`, in which the
rational prime `p` is a prime element (for instance `ℤ`, `ℤ_p`, or the integers of a finite
unramified extension of `ℚ_p`). Then `Φ_{p ^ n}` is irreducible over `K`.

Source: Serre, *Local Fields*, Chapter IV, §4; `Φ_{p ^ n}(X + 1)` is Eisenstein at `(p)` over `R`
(`Polynomial.irreducible_cyclotomic_prime_pow_comp_X_add_one`), and Gauss's lemma
(`Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map`) passes to `K`. -/
theorem Polynomial.irreducible_cyclotomic_prime_pow_of_prime {p : ℕ} [Fact p.Prime] {R : Type*}
    (K : Type*) [CommRing R] [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K]
    (hpR : Prime (p : R)) (n : ℕ) : Irreducible (cyclotomic (p ^ n) K) := by
  have := (IsFractionRing.isDomain_iff_isField (R := R) (K := K)).2 (Field.toIsField K)
  -- `Φ_{p^n}(X + 1)` is irreducible over `R`, hence over its fraction field `K`; shift back.
  have h := (monic_cyclotomic_comp_X_add_one (R := R) _)
    |>.irreducible_iff_irreducible_map_fraction_map (K := K) |>.mp
      (irreducible_cyclotomic_prime_pow_comp_X_add_one p hpR n)
  rw [map_comp, map_cyclotomic] at h
  simpa [Polynomial.algEquivAevalXAddC, ← comp_eq_aeval, comp_assoc] using
    h.map (Polynomial.algEquivAevalXAddC (-(1 : K)))

namespace TauCeti

/-- The `p^n`-th cyclotomic polynomial is irreducible over `ℚ_p`. In particular, the local
cyclotomic extension generated by a primitive `p^n`-th root has degree `φ(p^n)`. -/
theorem irreducible_cyclotomic_prime_pow_ratPadic (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Irreducible (cyclotomic (p ^ n) ℚ_[p]) :=
  irreducible_cyclotomic_prime_pow_of_prime ℚ_[p] PadicInt.prime_p n

section BaseChange

variable {n : ℕ} {F : Type*} [Field F]
  {K : Type*} [Field K] [Algebra F K]

/-- Irreducibility of `Φ_n` is preserved by a base change whose `finrank` is coprime to `φ(n)`.
This is useful for transporting cyclotomic irreducibility through extensions whose degrees have no
common factor with the cyclotomic degree. No assumption on the characteristic is needed: the proof
only uses that `Φ_n` is monic of degree `φ(n)`. No finite-dimensionality assumption on
`K / F` is needed. If the extension is infinite-dimensional, its `finrank` is zero, so the
coprimality assumption forces `φ(n) = 1`.

Source: the linear-disjointness theory in Lang, *Algebra*, revised third edition, Chapter VIII,
§3. -/
theorem irreducible_cyclotomic_of_coprime_finrank
    (hirr : Irreducible (cyclotomic n F))
    (hcop : n.totient.Coprime (Module.finrank F K)) :
    Irreducible (cyclotomic n K) := by
  -- Adjoin a root `α` of `Φ_n` to `F` and to `K` inside an algebraic closure of `K`.
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure K) (cyclotomic n F)
    (degree_pos_of_irreducible hirr).ne'
  have hαK : aeval α (cyclotomic n K) = 0 := by
    rwa [← map_cyclotomic n (algebraMap F K), aeval_map_algebraMap]
  have hintF : IsIntegral F α := ⟨_, cyclotomic.monic n F, hα⟩
  have hintK : IsIntegral K α := ⟨_, cyclotomic.monic n K, hαK⟩
  let M := IntermediateField.adjoin F ({α} : Set (AlgebraicClosure K))
  let L := IntermediateField.adjoin K ({α} : Set (AlgebraicClosure K))
  have hMfin : Module.finrank F M = n.totient := by
    rw [IntermediateField.adjoin.finrank hintF,
      ← minpoly.eq_of_irreducible_of_monic hirr hα (cyclotomic.monic n F), natDegree_cyclotomic]
  -- `F(α)` has degree `φ(n)`, coprime to `[K : F]`, so it is linearly disjoint from `K` and
  -- `K(α)` still has degree `φ(n)` over `K`.
  have hdis : M.LinearDisjoint K :=
    IntermediateField.LinearDisjoint.of_finrank_coprime (hMfin ▸ hcop)
  have hMle : M ≤ L.restrictScalars F := by
    dsimp only [M, L]
    rw [IntermediateField.adjoin_le_iff]
    exact fun _ hx ↦ IntermediateField.subset_adjoin K _ hx
  have hadj : IntermediateField.adjoin K (M : Set (AlgebraicClosure K)) = L := by
    dsimp only [L]
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      exact fun x hx ↦ hMle hx
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      apply IntermediateField.subset_adjoin K (M : Set (AlgebraicClosure K))
      dsimp only [M]
      exact IntermediateField.subset_adjoin F _ (Set.mem_singleton x)
  have : FiniteDimensional F M := IntermediateField.adjoin.finiteDimensional hintF
  have hrank := hdis.adjoin_rank_eq_rank_left_of_isAlgebraic_left
  have : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional hintK
  rw [hadj, ← Module.finrank_eq_rank' K L, ← Module.finrank_eq_rank' F M] at hrank
  have hLfin : Module.finrank K L = n.totient := by
    rw [← hMfin]
    exact_mod_cast hrank
  -- Hence the minimal polynomial of `α` over `K` is a monic factor of `Φ_n` of full degree.
  have hdeg : (cyclotomic n K).natDegree ≤ (minpoly K α).natDegree := by
    rw [natDegree_cyclotomic, ← hLfin, IntermediateField.adjoin.finrank hintK]
  rw [eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hintK) (cyclotomic.monic n K)
    (minpoly.dvd K α hαK) hdeg]
  exact minpoly.irreducible hintK

/-- **Irreducibility of `Φ_n` over a field that meets `F(ζ_n)` in `F`.** Let `K / F` be a field
extension, both inside a field `Ω` that contains a primitive `n`-th root of unity `ζ`. If `Φ_n` is
irreducible over `F` and `K ∩ F(ζ) = F`, then `Φ_n` is irreducible over `K`. The extension `K / F`
may be infinite. -/
theorem irreducible_cyclotomic_of_fieldRange_inf_adjoin_eq_bot {Ω : Type*} [Field Ω] [Algebra F Ω]
    [Algebra K Ω] [IsScalarTower F K Ω] (hirr : Irreducible (cyclotomic n F)) {ζ : Ω}
    (hζ : IsPrimitiveRoot ζ n)
    (h : (IsScalarTower.toAlgHom F K Ω).fieldRange ⊓ IntermediateField.adjoin F {ζ} = ⊥) :
    Irreducible (cyclotomic n K) := by
  have : NeZero n := ⟨ne_zero_of_irreducible_cyclotomic hirr⟩
  have hΩ : (cyclotomic n Ω).IsRoot ζ := hζ.isRoot_cyclotomic (NeZero.pos n)
  have hF : aeval ζ (cyclotomic n F) = 0 := by
    rwa [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
  have hK : aeval ζ (cyclotomic n K) = 0 := by
    rwa [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
  have hint : IsIntegral K ζ := ⟨_, cyclotomic.monic n K, hK⟩
  have hdvd : (minpoly K ζ).map (algebraMap K Ω) ∣ X ^ n - C 1 := by
    refine dvd_trans ?_ (by simpa using cyclotomic.dvd_X_pow_sub_one n Ω)
    simpa using Polynomial.map_dvd (algebraMap K Ω) (minpoly.dvd K ζ hK)
  -- The roots of `minpoly K ζ` are powers of `ζ`, so its coefficients lie in `F(ζ)`.
  have hlift : (minpoly K ζ).map (algebraMap K Ω) ∈
      lifts (algebraMap (IntermediateField.adjoin F {ζ}) Ω) := by
    refine Splits.mem_lift_of_roots_mem_range
      ((X_pow_sub_one_splits hζ).of_dvd (X_pow_sub_C_ne_zero (NeZero.pos n) 1) hdvd)
      ((minpoly.monic hint).map _) _ fun a ha ↦ ?_
    have han : a ^ n = 1 := by
      simpa [sub_eq_zero] using (isRoot_of_mem_roots ha).dvd hdvd
    obtain ⟨i, _, rfl⟩ := hζ.eq_pow_of_pow_eq_one han
    exact ⟨⟨ζ ^ i, pow_mem (IntermediateField.mem_adjoin_simple_self F ζ) i⟩, rfl⟩
  -- They also lie in `K`, hence in `F`.
  have hF' : minpoly K ζ ∈ lifts (algebraMap F K) := by
    rw [lifts_iff_coeff_lifts] at hlift ⊢
    intro i
    obtain ⟨y, hy⟩ := hlift i
    rw [coeff_map] at hy
    have hmem : algebraMap K Ω ((minpoly K ζ).coeff i) ∈
        (IsScalarTower.toAlgHom F K Ω).fieldRange ⊓ IntermediateField.adjoin F {ζ} :=
      ⟨⟨_, rfl⟩, hy ▸ y.prop⟩
    rw [h, IntermediateField.mem_bot] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact ⟨c, (algebraMap K Ω).injective (by rw [← hc, ← IsScalarTower.algebraMap_apply])⟩
  obtain ⟨q, hq⟩ := (mem_lifts _).mp hF'
  have hqζ : aeval ζ q = 0 := by
    rw [← aeval_map_algebraMap K, hq, minpoly.aeval]
  have hle : cyclotomic n K ∣ minpoly K ζ := by -- `Φ_n` is the minimal polynomial over `F`.
    rw [← hq, ← map_cyclotomic n (algebraMap F K),
      minpoly.eq_of_irreducible_of_monic hirr hF (cyclotomic.monic n F)]
    exact Polynomial.map_dvd _ (minpoly.dvd F ζ hqζ)
  rw [← eq_of_monic_of_associated (minpoly.monic hint) (cyclotomic.monic n K)
    (associated_of_dvd_dvd (minpoly.dvd K ζ hK) hle)]
  exact minpoly.irreducible hint

end BaseChange

end TauCeti
