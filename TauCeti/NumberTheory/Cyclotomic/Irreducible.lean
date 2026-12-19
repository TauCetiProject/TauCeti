/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.NumberTheory.Padics.PadicNumbers

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.FieldTheory.IntermediateField.ScalarTower
import TauCeti.FieldTheory.Minpoly
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.NumberTheory.Padics.PadicIntegers
import TauCeti.RingTheory.Polynomial.Cyclotomic.PrimePow
public import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

/-!
# Irreducibility of the cyclotomic polynomial from the degree of a cyclotomic extension

Mathlib proves `[L : K] = φ n` for an `n`-th cyclotomic extension `L / K` once `Φ_n` is known to be
irreducible over `K` (`IsCyclotomicExtension.finrank`). This file records the converse: the degree
of `L / K` is always at most `φ n`, and as soon as it is at least `φ n` the polynomial `Φ_n` is
irreducible over `K`. That converse and Mathlib's forward direction give the equivalence
`IsCyclotomicExtension.irreducible_cyclotomic_iff_finrank_eq_totient`.

## Main results

* `TauCeti.irreducible_cyclotomic_prime_pow_of_isUniformizer`: p-power cyclotomic polynomials
  are irreducible when p is a uniformizer.
* `TauCeti.finrank_adjoin_primitiveRoot_of_irreducible` and
  `TauCeti.minpoly_primitiveRoot_succ_of_irreducible`: full degrees and relative
  minimal polynomials.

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

section Valuation

variable (p : ℕ) [Fact p.Prime] {K Γ : Type*} [Field K]
  [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) [v.IsRankOneDiscrete]

/-- Every p-power cyclotomic polynomial is irreducible when p is a uniformizer of a
rank-one discrete valuation of the base field. -/
theorem irreducible_cyclotomic_prime_pow_of_isUniformizer
    (hp : v.IsUniformizer (p : K)) (n : ℕ) : Irreducible (cyclotomic (p ^ n) K) := by
  have hpi : Irreducible (p : v.valuationSubring) :=
    (v.irreducible_iff_isUniformizer _).mpr (by simpa using hp)
  exact Polynomial.irreducible_cyclotomic_prime_pow_of_prime K hpi.prime n

end Valuation

/-- The `p^n`-th cyclotomic polynomial is irreducible over `ℚ_p`. In particular, the local
cyclotomic extension generated by a primitive `p^n`-th root has degree `φ(p^n)`. -/
theorem irreducible_cyclotomic_prime_pow_ratPadic (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Irreducible (cyclotomic (p ^ n) ℚ_[p]) :=
  irreducible_cyclotomic_prime_pow_of_prime ℚ_[p] PadicInt.prime_p n

section PrimePowDegree

open IntermediateField

variable (p : ℕ) [Fact p.Prime] (K L : Type*) [Field K] [CharZero K] [Field L] [Algebra K L]

/-- The p-th power of a primitive p^(n+2)-th root is primitive of order p^(n+1). -/
theorem _root_.IsPrimitiveRoot.pow_prime_of_succ {q n : ℕ} [Fact q.Prime]
    {M : Type*} [CommMonoid M] {ζ : M}
    (hζ : IsPrimitiveRoot ζ (q ^ (n + 2))) : IsPrimitiveRoot (ζ ^ q) (q ^ (n + 1)) :=
  hζ.pow (pow_pos (Fact.out : q.Prime).pos _)
    (by rw [show n + 2 = n + 1 + 1 by omega, pow_succ'])

variable (hirr : ∀ n : ℕ, Irreducible (cyclotomic (p ^ n) K))
include hirr

/-- A primitive p-power root has the full cyclotomic degree when the cyclotomic polynomial
is irreducible. -/
theorem finrank_adjoin_primitiveRoot_of_irreducible {n : ℕ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ (p ^ (n + 1))) :
    Module.finrank K K⟮ζ⟯ = (p ^ (n + 1)).totient := by
  have hint : IsIntegral K ζ := ⟨X ^ (p ^ (n + 1)) - 1,
    monic_X_pow_sub_C 1 (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), by simp [hζ.pow_eq_one]⟩
  rw [IntermediateField.adjoin.finrank hint,
    ← hζ.minpoly_eq_cyclotomic_of_irreducible (hirr _), natDegree_cyclotomic]

/-- At each step with full cyclotomic degree, the minimal polynomial of a primitive
p-power root over the preceding level is X^p minus its p-th power. -/
theorem minpoly_primitiveRoot_succ_of_irreducible {n : ℕ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ (p ^ (n + 2))) :
    minpoly K⟮ζ ^ p⟯ ζ =
      X ^ p - C (⟨ζ ^ p, mem_adjoin_simple_self K (ζ ^ p)⟩ : K⟮ζ ^ p⟯) := by
  let E := K⟮ζ ^ p⟯
  let F := K⟮ζ⟯
  have hEF : E ≤ F := adjoin_simple_le_iff.mpr (pow_mem (mem_adjoin_simple_self K ζ) p)
  let M := extendScalars hEF
  have hM : M = E⟮ζ⟯ := by
    apply restrictScalars_injective K
    rw [extendScalars_restrictScalars, restrictScalars_adjoin_eq_sup]
    exact (sup_eq_right.mpr hEF).symm
  have hμ := hζ.pow_prime_of_succ
  have he : Module.finrank K E = (p ^ (n + 1)).totient :=
    finrank_adjoin_primitiveRoot_of_irreducible p K L hirr hμ
  have hf : Module.finrank K F = (p ^ (n + 2)).totient :=
    finrank_adjoin_primitiveRoot_of_irreducible p K L hirr hζ
  have hint : IsIntegral K ζ := ⟨X ^ (p ^ (n + 2)) - 1,
    monic_X_pow_sub_C 1 (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), by simp [hζ.pow_eq_one]⟩
  have : FiniteDimensional K F := IntermediateField.adjoin.finiteDimensional hint
  have hmul := Module.finrank_mul_finrank K E M
  have hKM : Module.finrank K M = Module.finrank K F := by
    have h := (restrictScalarsAlgEquiv K M).toLinearEquiv.finrank_eq
    rwa [extendScalars_restrictScalars] at h
  rw [he, hKM, hf, Nat.totient_prime_pow_succ (Fact.out : p.Prime),
    Nat.totient_prime_pow_succ (Fact.out : p.Prime)] at hmul
  have hpos : 0 < p ^ n * (p - 1) :=
    Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
  have hdeg : Module.finrank E M = p :=
    Nat.eq_of_mul_eq_mul_left hpos (by rw [hmul]; ring)
  rw [hM, IntermediateField.adjoin.finrank (hint.tower_top (A := E))] at hdeg
  exact Algebra.minpoly_eq_X_pow_sub_C_of_pow_eq_of_natDegree_eq
    (Fact.out : p.Prime).ne_zero rfl hdeg

end PrimePowDegree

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

end BaseChange

end TauCeti
