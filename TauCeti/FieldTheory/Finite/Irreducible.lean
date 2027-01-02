/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Norm.Basic
import TauCeti.FieldTheory.Finite.Galois.Group
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.AdjoinRoot.Card
import TauCeti.RingTheory.AdjoinRoot.Minpoly

import TauCeti.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-!
# Irreducible polynomials over finite fields

For every positive degree, a finite field has a monic irreducible polynomial of that degree. We
obtain one as the minimal polynomial of a primitive element of a finite extension of that degree.

Such a polynomial `f` of degree `d` over `k` presents the degree-`d` extension of `k` as the
quotient `k[X] ⧸ (f)`. Over a prime field `ZMod p` these polynomials are the irreducible factors
from which one assembles polynomials with a prescribed factorization pattern modulo `p`, as used
when reading off cycle types of Galois groups by reduction modulo primes.

## Main results

* `TauCeti.exists_monic_irreducible_natDegree_eq`: a monic irreducible polynomial of any
  prescribed positive degree over a finite field.
* `TauCeti.exists_monic_irreducible_natDegree_eq_ne_X`: such a polynomial can be chosen distinct
  from `X`.
* `Polynomial.gcd_X_pow_card_pow_sub_X_eq_prod`: for `f ≠ 0`, `gcd (X ^ q ^ i - X) f` is the
  product of the monic irreducible factors of `f` whose degree divides `i`, when these have no
  duplicates.
* `Polynomial.mem_normalizedFactors_X_pow_card_pow_sub_X_iff`: for `n ≠ 0`, the normalized factors
  of `X ^ q ^ n - X` over a field with `q` elements are the monic irreducible polynomials whose
  degree divides `n`.
* `Irreducible.exists_aeval_eq_zero_of_natDegree_dvd_finrank`: an irreducible polynomial over a
  finite field has a root in every finite extension whose degree its degree divides.
* `Irreducible.exists_unit_aeval_eq_zero_of_natDegree_dvd_finrank`: when moreover `p.coeff 0 ≠ 0`,
  the root lies in `Lˣ`.
* `Polynomial.exists_aeval_eq_zero_of_degree_le_two_of_two_dvd_finrank`: a non-unit polynomial of
  degree at most `2` over a finite field has a root in every finite extension of even degree.
* `AdjoinRoot.finite_of_ne_zero`: for a nonzero polynomial `p` over a finite field, the quotient
  `AdjoinRoot p` is finite.
* `Irreducible.dvd_X_pow_sub_C`: over a field with `q` elements, a monic irreducible `f` of
  degree `m` divides `X ^ ((q ^ m - 1) / (q - 1)) - C ((-1) ^ m * f(0))`, since the class of `X`
  in `K[X]/(f)` has norm `(-1) ^ m * f(0)`.

## References

The construction follows Mathlib's finite-field extensions `FiniteField.Extension` and
`FiniteField.finrank_extension` (`Mathlib/FieldTheory/Finite/Extension.lean`) and its
primitive element theorem `Field.exists_primitive_element_of_finite_top`
(`Mathlib/FieldTheory/PrimitiveElement.lean`).
-/

public section

noncomputable section

open Polynomial

namespace Polynomial

/-- For `n ≠ 0`, the normalized factors of `X ^ q ^ n - X` over a field with `q` elements are the
monic irreducible polynomials whose degree divides `n`. -/
@[simp]
theorem mem_normalizedFactors_X_pow_card_pow_sub_X_iff {K : Type*} [Field K] [Finite K]
    [DecidableEq K] {n : ℕ} (hn : n ≠ 0) {g : K[X]} :
    g ∈ UniqueFactorizationMonoid.normalizedFactors (X ^ Nat.card K ^ n - X : K[X]) ↔
      g.Monic ∧ Irreducible g ∧ g.natDegree ∣ n := by
  rw [Polynomial.mem_normalizedFactors_iff
    (X_pow_sub_X_ne_zero (Nat.one_lt_pow hn Finite.one_lt_card))]
  exact ⟨fun ⟨hi, hm, hd⟩ ↦ ⟨hm, hi, hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr hd⟩,
    fun ⟨hm, hi, hd⟩ ↦ ⟨hi, hm, hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hd⟩⟩

/-- Let `f ≠ 0` over a field with `q` elements. If the monic irreducible factors of `f` whose
degree divides `i` have no duplicates, then `gcd (X ^ q ^ i - X) f` is their product. -/
theorem gcd_X_pow_card_pow_sub_X_eq_prod {K : Type*} [Field K] [Finite K] [DecidableEq K]
    {f : K[X]} (hf : f ≠ 0) (i : ℕ)
    (hnodup : ((UniqueFactorizationMonoid.normalizedFactors f).filter (·.natDegree ∣ i)).Nodup) :
    gcd (X ^ Nat.card K ^ i - X) f =
      ((UniqueFactorizationMonoid.normalizedFactors f).filter (·.natDegree ∣ i)).prod := by
  classical
  have hfilter : (UniqueFactorizationMonoid.normalizedFactors f).filter (·.natDegree ∣ i) =
      (UniqueFactorizationMonoid.normalizedFactors f).filter (· ∣ X ^ Nat.card K ^ i - X) :=
    Multiset.filter_congr fun g hg ↦ (UniqueFactorizationMonoid.irreducible_of_normalized_factor g
      hg).natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X
  rw [hfilter] at hnodup ⊢
  exact UniqueFactorizationMonoid.gcd_eq_prod_filter_normalizedFactors hf _ hnodup

end Polynomial

/-- An irreducible polynomial `p` over a finite field `K` whose degree divides the degree `[L : K]`
of a finite extension `L` has a root in `L`: `AdjoinRoot p` embeds into `L`. Finiteness of `K`
follows from that of `L`. -/
theorem Irreducible.exists_aeval_eq_zero_of_natDegree_dvd_finrank {K : Type*} [Field K]
    {p : K[X]} (hp : Irreducible p) {L : Type*} [Field L] [Algebra K L] [Finite L]
    (h : p.natDegree ∣ Module.finrank K L) : ∃ x : L, aeval x p = 0 := by
  have := Fact.mk hp
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := K) (K := AdjoinRoot p) (L := L)
    (dvd_trans (dvd_of_eq finrank_quotient_span_eq_natDegree) h)
  exact ⟨f (AdjoinRoot.root p), AdjoinRoot.aeval_algHom_eq_zero p f⟩

/-- An irreducible polynomial over a finite field `K` with nonzero constant term whose degree
divides the degree `[L : K]` of a finite extension `L` has a root in `Lˣ`. Finiteness of `K` follows
from that of `L`. -/
theorem Irreducible.exists_unit_aeval_eq_zero_of_natDegree_dvd_finrank {K : Type*} [Field K]
    {p : K[X]} (hp : Irreducible p) (h0 : p.coeff 0 ≠ 0) {L : Type*} [Field L] [Algebra K L]
    [Finite L] (h : p.natDegree ∣ Module.finrank K L) : ∃ u : Lˣ, aeval (u : L) p = 0 := by
  obtain ⟨x, hx⟩ := hp.exists_aeval_eq_zero_of_natDegree_dvd_finrank h
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero] at hx
    exact h0 ((algebraMap K L).injective (by simpa using hx))
  exact ⟨Units.mk0 x hx0, hx⟩

/-- A non-unit polynomial of degree at most `2` over a finite field `K` has a root in every finite
extension `L` of even degree, since it splits there
(`Polynomial.splits_map_of_natDegree_le_two_of_two_dvd_finrank`). Finiteness of `K` follows from
that of `L`. -/
theorem Polynomial.exists_aeval_eq_zero_of_degree_le_two_of_two_dvd_finrank {K : Type*} [Field K]
    {p : K[X]} (hp0 : p.degree ≠ 0) (hp2 : p.degree ≤ 2) {L : Type*} [Field L] [Algebra K L]
    [Finite L] (hL : 2 ∣ Module.finrank K L) : ∃ x : L, aeval x p = 0 := by
  obtain ⟨x, hx⟩ := (splits_map_of_natDegree_le_two_of_two_dvd_finrank
    (natDegree_le_of_degree_le hp2) L hL).exists_eval_eq_zero (by rwa [degree_map])
  exact ⟨x, by rwa [← eval_map_algebraMap]⟩

/-- For a nonzero polynomial `p` over a finite field `K`, the quotient `K[X] ⧸ (p)` is finite,
being a finite-dimensional `K`-vector space. -/
theorem AdjoinRoot.finite_of_ne_zero {K : Type*} [Field K] [Finite K] {p : K[X]} (hp : p ≠ 0) :
    Finite (AdjoinRoot p) :=
  have := (AdjoinRoot.powerBasis hp).finite
  Module.finite_of_finite K

/-- Over a finite field with `q` elements, a monic irreducible polynomial `f` of degree `m`
divides `X ^ ((q ^ m - 1) / (q - 1)) - C ((-1) ^ m * f(0))`: the class of `X` in `K[X]/(f)` has
norm `(-1) ^ m * f(0)`, and the norm of an extension of finite fields is this power. -/
theorem Irreducible.dvd_X_pow_sub_C {K : Type*} [Field K] [Finite K] {f : K[X]}
    (hirr : Irreducible f) (hf : f.Monic) :
    f ∣ X ^ ((Nat.card K ^ f.natDegree - 1) / (Nat.card K - 1)) -
      C ((-1) ^ f.natDegree * f.coeff 0) := by
  have := Fact.mk hirr
  have := AdjoinRoot.finite_of_ne_zero hirr.ne_zero
  have hnorm : Algebra.norm K (AdjoinRoot.root f) = (-1) ^ f.natDegree * f.coeff 0 := by
    have := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (AdjoinRoot.powerBasis hirr.ne_zero)
    rwa [AdjoinRoot.powerBasis_gen, AdjoinRoot.powerBasis_dim,
      AdjoinRoot.minpoly_root_of_monic hf] at this
  rw [dvd_X_pow_sub_C_iff_root_pow_eq, ← hnorm, ← AdjoinRoot.algebraMap_eq,
    FiniteField.algebraMap_norm_eq_pow, AdjoinRoot.natCard_eq_pow_natDegree_of_monic hf]

namespace TauCeti.FiniteField

variable {k : Type*} [Field k] [Finite k] {G : k[X]}

/-- Some polynomial in a root `a` of an irreducible polynomial of degree `n` over a finite field
with `q` elements has multiplicative order `q ^ n - 1`. -/
theorem exists_units_eq_aeval_and_orderOf_eq {B : Type*} [CommRing B] [Nontrivial B]
    [Algebra k B] (hirr : Irreducible G) {a : B} (ha : aeval a G = 0) :
    ∃ (T : k[X]) (v : Bˣ), v = aeval a T ∧ orderOf v = Nat.card k ^ G.natDegree - 1 := by
  have : Fact (Irreducible G) := ⟨hirr⟩
  have hcard := AdjoinRoot.natCard_eq_pow_natDegree (leadingCoeff_ne_zero.2 hirr.ne_zero).isUnit
  have := AdjoinRoot.finite_of_ne_zero hirr.ne_zero
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (AdjoinRoot G)ˣ)
  obtain ⟨T, hT⟩ := AdjoinRoot.mk_surjective (u : AdjoinRoot G)
  let ψ : AdjoinRoot G →ₐ[k] B := AdjoinRoot.liftAlgHom G (Algebra.ofId k B) a ha
  refine ⟨T, Units.map ψ u, ?_, ?_⟩
  · rw [Units.coe_map, ← hT]
    exact AdjoinRoot.liftAlgHom_mk _ _ _ ha _
  · rw [orderOf_injective (Units.map (ψ : AdjoinRoot G →* B))
      (Units.map_injective ψ.toRingHom.injective), hu, Nat.card_units, hcard]

end TauCeti.FiniteField

namespace TauCeti

/-- For every positive `d`, there is a monic irreducible polynomial of degree `d` over any
finite field. -/
theorem exists_monic_irreducible_natDegree_eq
    (k : Type*) [Field k] [Finite k] (d : ℕ) (hd : 0 < d) :
    ∃ f : k[X], f.Monic ∧ Irreducible f ∧ f.natDegree = d := by
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨α, hα⟩ := Field.exists_primitive_element_of_finite_top k
    (FiniteField.Extension k (ringChar k) d)
  have hαint : IsIntegral k α := .of_finite k α
  exact ⟨minpoly k α, minpoly.monic hαint, minpoly.irreducible hαint,
    ((Field.primitive_element_iff_minpoly_natDegree_eq k α).mp hα).trans
      (FiniteField.finrank_extension k _ d)⟩

/-- For every positive `d`, a finite field has a monic irreducible polynomial of degree `d` other
than `X`. -/
theorem exists_monic_irreducible_natDegree_eq_ne_X
    (k : Type*) [Field k] [Finite k] (d : ℕ) (hd : 0 < d) :
    ∃ h : k[X], h.Monic ∧ Irreducible h ∧ h.natDegree = d ∧ h ≠ X := by
  rcases eq_or_ne d 1 with rfl | hd1
  · exact ⟨X + C 1, monic_X_add_C 1, irreducible_of_degree_eq_one (degree_X_add_C 1),
      natDegree_X_add_C 1, fun h ↦ by simpa using congrArg (fun p : k[X] ↦ p.coeff 0) h⟩
  · obtain ⟨h, hmonic, hirr, rfl⟩ := exists_monic_irreducible_natDegree_eq k d hd
    exact ⟨h, hmonic, hirr, rfl, by rintro rfl; simp at hd1⟩

end TauCeti
