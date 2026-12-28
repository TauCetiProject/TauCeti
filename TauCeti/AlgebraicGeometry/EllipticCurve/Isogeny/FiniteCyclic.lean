/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Cyclic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.DivisionField
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Torsion
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Cyclic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre.Finiteness
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Isogeny

/-!
# Finitely many degrees of rational cyclic isogenies without complex multiplication

Let `E` be an elliptic curve over a number field `K` without complex multiplication over the
algebraic closure: every endomorphism of `E` over `K^alg` is multiplication by an integer. Then
`E` has rational cyclic isogenies of only finitely many odd degrees, and in particular of only
finitely many prime degrees. Equivalently, for all but finitely many primes `p`, no subgroup of
order `p` of `E(K^alg)[p]` is stable under `Gal(K^alg/K)`
(`WeierstrassCurve.hasCyclicIsogeny_iff_exists_addSubgroup`); this is the Borel case of Serre's
theorem that the mod `p` Galois representation of `E` is surjective for `p` large.

The proof follows Serre's reduction to Shafarevich's theorem, with the finiteness of isogeny classes
replaced by a direct argument.

* Pass to the number field `L = K(E[2])`, over which `E` has full rational two-torsion.
* An isogeny of odd degree `n` from `E` onto `E'` carries the full rational two-torsion of `E` over
  `L` to that of `E'` (`TauCeti.Isogeny.fullRationalTwo_iff_of_odd`), and the `j`-invariant of `E'`
  is integral at every finite place of `L` at which that of `E` is
  (`TauCeti.Isogeny.isInteger_j_iff`). By the two-variable unit equation, only finitely many
  `j`-invariants occur (`TauCeti.finite_setOf_j_of_fullRationalTwo`).
* Two rational cyclic isogenies from `E` onto curves with the same `j`-invariant have the same
  degree. Over `K^alg` the two targets are isomorphic, and the morphisms from `E` with cyclic kernel
  onto one curve all have the same degree, because they are `±` a generator of an infinite cyclic
  group when `E` has only integer endomorphisms
  (`TauCeti.Isogeny.Hom.degree_eq_of_isAddCyclic_ker`).

## Main results

* `WeierstrassCurve.degree_eq_of_isAddCyclic_of_j_eq`: rational cyclic isogenies of invertible
  degree onto curves with the same `j`-invariant have the same degree, for a curve with only integer
  geometric endomorphisms.
* `WeierstrassCurve.finite_setOf_odd_hasCyclicIsogeny`: such a curve over a number field has
  rational cyclic isogenies of only finitely many odd degrees.
* `WeierstrassCurve.finite_setOf_prime_hasCyclicIsogeny`: and of only finitely many prime degrees.
* `WeierstrassCurve.finite_setOf_prime_exists_addSubgroup`: for all but finitely many primes `p`,
  no subgroup of `E(K^alg)[p]` other than `0` and itself is stable under `Gal(K^alg/K)`.

## References

* J.-P. Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*,
  Invent. Math. 15 (1972), §4.1 and §4.2.
* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], IX.6 for Shafarevich's
  theorem.
-/

public section

open scoped WeierstrassCurve NumberField
open TauCeti IsDedekindDomain

namespace WeierstrassCurve

variable {K : Type*} [Field K] (E : WeierstrassCurve K) [E.IsElliptic]

/-- **Rational cyclic isogenies onto curves with the same `j`-invariant have the same degree**, when
every endomorphism of `E` over the algebraic closure is an integer and the two degrees are
invertible in `K`: over the algebraic closure the two targets are isomorphic, and the morphisms with
cyclic kernel from `E` onto one curve all have the same degree. -/
theorem degree_eq_of_isAddCyclic_of_j_eq [DecidableEq (AlgebraicClosure K)]
    (hE : Function.Surjective (Int.cast : ℤ → Isogeny.Hom (E⁄(AlgebraicClosure K)).toAffine
      (E⁄(AlgebraicClosure K)).toAffine))
    {E₁ E₂ : WeierstrassCurve K} [E₁.IsElliptic] [E₂.IsElliptic]
    {φ₁ : Isogeny E.toAffine E₁.toAffine} {φ₂ : Isogeny E.toAffine E₂.toAffine}
    (h₁ : IsAddCyclic (φ₁.map (algebraMap K (AlgebraicClosure K))).ker)
    (h₂ : IsAddCyclic (φ₂.map (algebraMap K (AlgebraicClosure K))).ker)
    (hd₁ : (φ₁.degree : K) ≠ 0) (hd₂ : (φ₂.degree : K) ≠ 0) (hj : E₁.j = E₂.j) :
    φ₁.degree = φ₂.degree := by
  set f := algebraMap K (AlgebraicClosure K)
  -- over the algebraic closure the targets are isomorphic
  obtain ⟨χ, hχ⟩ := (Isogeny.exists_degree_eq_one_iff_j_eq (W₁ := E₁.map f)
    (W₂ := E₂.map f)).mpr <| by rw [map_j, map_j, hj]
  have hd {V : WeierstrassCurve K} {φ : Isogeny E.toAffine V.toAffine} (hφ : (φ.degree : K) ≠ 0) :
      ((φ.map f).degree : AlgebraicClosure K) ≠ 0 := by
    rwa [Isogeny.degree_map, ← map_natCast f, map_ne_zero]
  -- the base change `E⁄K^alg` is by definition `E.map f`, the source of `φ₁.map f` and `φ₂.map f`;
  -- Mathlib has no lemma for this unfolding, and `hE` depends on the curve through its type
  have hE' : Function.Surjective (Int.cast : ℤ → Isogeny.Hom (E.map f) (E.map f)) := hE
  -- `χ ∘ φ₁` and `φ₂` are morphisms with cyclic kernel from `E` onto the same curve
  have h₁' : IsAddCyclic (χ.comp (φ₁.map f)).ker := by
    rwa [Isogeny.ker_comp_of_degree_eq_one hχ]
  have h := Isogeny.Hom.degree_eq_of_isAddCyclic_ker hE'
    (f := Isogeny.Hom.ofIsogeny (χ.comp (φ₁.map f))) (g := Isogeny.Hom.ofIsogeny (φ₂.map f))
    ((Isogeny.isAddCyclic_ker_iff _).mp h₁')
    (by rw [Isogeny.Hom.degree_ofIsogeny, Isogeny.degree_comp, hχ, one_mul]; exact hd hd₁)
    ((Isogeny.isAddCyclic_ker_iff _).mp h₂) (by rw [Isogeny.Hom.degree_ofIsogeny]; exact hd hd₂)
  simpa [Isogeny.degree_comp, hχ] using h

/-- **A curve without geometric complex multiplication over a number field has rational cyclic
isogenies of only finitely many odd degrees.** Here every endomorphism of `E` over the algebraic
closure is assumed to be multiplication by an integer. -/
theorem finite_setOf_odd_hasCyclicIsogeny [NumberField K]
    (hE : Function.Surjective (Int.cast : ℤ → Isogeny.Hom (E⁄(AlgebraicClosure K)).toAffine
      (E⁄(AlgebraicClosure K)).toAffine)) :
    {n : ℕ | Odd n ∧ E.HasCyclicIsogeny n}.Finite := by
  classical
  -- a number field over which `E` has full rational two-torsion
  let L := E.divisionField 2
  have : NumberField L := NumberField.of_module_finite K L
  have hfull : (E⁄L).FullRationalTwo := by
    have h := E.natCard_torsionBy_of_divisionField_le (m := 2) two_ne_zero le_rfl
    rw [Nat.cast_ofNat] at h
    rw [fullRationalTwo_def, h]
    norm_num
  have hjL (V : WeierstrassCurve K) [V.IsElliptic] : (V⁄L).j = algebraMap K L V.j := by
    simp only [baseChange, map_j]
  -- the finitely many `j`-invariants over `L`
  have hS := HeightOneSpectrum.Support.finite (𝓞 L) (algebraMap K L E.j)
  have hJ := (finite_setOf_j_of_fullRationalTwo hS).preimage
    (algebraMap K L).injective.injOn
  refine (hJ.biUnion fun j _ ↦ Set.Subsingleton.finite (s := {n : ℕ | ∃ (E' : WeierstrassCurve K)
    (_ : E'.IsElliptic) (φ : Isogeny E.toAffine E'.toAffine), φ.degree = n ∧
      IsAddCyclic (φ.map (algebraMap K (AlgebraicClosure K))).ker ∧ E'.j = j}) ?_).subset ?_
  · rintro - ⟨E₁, _, φ₁, rfl, h₁, rfl⟩ - ⟨E₂, _, φ₂, rfl, h₂, hj⟩
    exact E.degree_eq_of_isAddCyclic_of_j_eq hE h₁ h₂ (Nat.cast_ne_zero.mpr φ₁.degree_ne_zero)
      (Nat.cast_ne_zero.mpr φ₂.degree_ne_zero) hj.symm
  rintro n ⟨hn, h⟩
  obtain ⟨E', _, φ, rfl, hφ⟩ := (E.hasCyclicIsogeny_def n).mp h
  refine Set.mem_biUnion (x := E'.j) ⟨E'⁄L, inferInstance, ?_, hjL E', fun v hv ↦ ?_⟩
    ⟨E', inferInstance, φ, rfl, hφ, rfl⟩
  · exact (Isogeny.fullRationalTwo_iff_of_odd (φ.baseChange L)
      (by rwa [Isogeny.degree_baseChange])).mp hfull
  -- `j(E)` is integral at `v`, hence so is `j(E')`
  have hv' : v.valuation L (algebraMap K L E.j) ≤ 1 := by
    simpa [HeightOneSpectrum.Support] using hv
  obtain ⟨r, hr⟩ := (v.integers_valuation_of_isLocalizationAtPrime
    (Localization.AtPrime v.asIdeal) (K := L)).exists_of_le_one hv'
  have h := (Isogeny.isInteger_j_iff (φ.baseChange L) v).mp ⟨r, by rw [hr, hjL]⟩
  rwa [hjL] at h

/-- **A curve without geometric complex multiplication over a number field has rational cyclic
isogenies of only finitely many prime degrees**. The degree `2` is the only even prime. -/
theorem finite_setOf_prime_hasCyclicIsogeny [NumberField K]
    (hE : Function.Surjective (Int.cast : ℤ → Isogeny.Hom (E⁄(AlgebraicClosure K)).toAffine
      (E⁄(AlgebraicClosure K)).toAffine)) :
    {p : ℕ | p.Prime ∧ E.HasCyclicIsogeny p}.Finite :=
  ((E.finite_setOf_odd_hasCyclicIsogeny hE).union (Set.finite_singleton 2)).subset
    fun _ ⟨hp, h⟩ ↦ hp.eq_two_or_odd'.elim Or.inr fun ho ↦ Or.inl ⟨ho, h⟩

/-- **The mod `p` Galois module of a curve without geometric complex multiplication is irreducible
for all but finitely many primes `p`**: for only finitely many primes `p` does `E(K^alg)[p]` have a
subgroup other than `0` and itself that is stable under `Gal(K^alg/K)`. Such a subgroup has order
`p`, so it is the kernel of a rational cyclic `p`-isogeny
(`WeierstrassCurve.hasCyclicIsogeny_iff_exists_addSubgroup`). -/
theorem finite_setOf_prime_exists_addSubgroup [NumberField K] [DecidableEq (AlgebraicClosure K)]
    (hE : Function.Surjective (Int.cast : ℤ → Isogeny.Hom (E⁄(AlgebraicClosure K)).toAffine
      (E⁄(AlgebraicClosure K)).toAffine)) :
    {p : ℕ | p.Prime ∧ ∃ C : AddSubgroup (E⁄(AlgebraicClosure K)).toAffine.Point,
      (∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, ∀ P ∈ C,
        Multiplicative.toAdd (E.pointGaloisAction σ) P ∈ C) ∧
      C ≠ ⊥ ∧ C < AddSubgroup.torsionBy (E⁄(AlgebraicClosure K)).toAffine.Point p}.Finite := by
  refine (E.finite_setOf_prime_hasCyclicIsogeny hE).subset fun p ⟨hp, C, hC, hbot, hlt⟩ ↦ ⟨hp, ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have : CharZero (AlgebraicClosure K) :=
    charZero_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective
  -- `E(K^alg)[p]` has `p²` points, so the proper nonzero subgroup `C` has `p` points
  have hcard : Nat.card (AddSubgroup.torsionBy (E⁄(AlgebraicClosure K)).toAffine.Point p) =
      p ^ 2 := by
    -- the count is stated with the classical decidable equality, which equals the given one
    obtain rfl : ‹DecidableEq (AlgebraicClosure K)› = fun _ _ ↦ Classical.propDecidable _ :=
      Subsingleton.elim _ _
    rw [(E⁄(AlgebraicClosure K)).natCard_torsionBy (n := p) (by exact_mod_cast hp.ne_zero),
      Int.natAbs_natCast]
  have : Finite (AddSubgroup.torsionBy (E⁄(AlgebraicClosure K)).toAffine.Point p) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 2 hp.ne_zero)
  obtain ⟨k, hk, hCk⟩ := (Nat.dvd_prime_pow hp).mp (hcard ▸ AddSubgroup.card_dvd_of_le hlt.le)
  have hCp : Nat.card C = p := by
    interval_cases k
    · exact absurd (AddSubgroup.card_eq_one.mp (by rw [hCk, pow_zero])) hbot
    · rw [hCk, pow_one]
    · exact absurd (AddSubgroup.eq_of_le_of_card_ge hlt.le (by rw [hCk, hcard])) hlt.ne
  exact (E.hasCyclicIsogeny_iff_exists_addSubgroup).mpr ⟨C,
    hC, Nat.finite_of_card_ne_zero (by rw [hCp]; exact hp.ne_zero), isAddCyclic_of_prime_card hCp,
    hCp⟩

end WeierstrassCurve
