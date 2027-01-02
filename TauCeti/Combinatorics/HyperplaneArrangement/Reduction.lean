/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.HyperplaneArrangement.LinearIndependence
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.Combinatorics.HyperplaneArrangement.FiniteField
import TauCeti.Combinatorics.HyperplaneArrangement.Geometric
import TauCeti.LinearAlgebra.LinearIndependent.Evaluation

/-!
# Base change, good reduction and the finite field method

Let `A` be an arrangement with equations over a commutative ring `R`. A ring homomorphism `f` from
`R` to a field that does not kill any normal gives the base change `A.map f`, whose intersection
poset depends only on the kernel of `f`. If `R` is an integral domain and there are finitely many
hyperplanes, then there is a nonzero `D : R` such that all the arrangements `A.map f` with
`f D ≠ 0` have isomorphic intersection posets.

For an arrangement with integer equations, the intersection poset over every field of characteristic
zero is that of the rational arrangement `A.toRat`. If there are finitely many equations, then the
same holds over every field of sufficiently large characteristic: this is *good reduction*. Over a
finite field the characteristic polynomial counts the points on no hyperplane, so `χ` of a rational
arrangement given by finitely many integer equations is determined by counting points over `ℤ/p` for
infinitely many primes `p`. This is the *finite field method*.

## Main definitions

* `TauCeti.Arrangement.toRat`: the rational arrangement of an arrangement over `ℤ`.

## Main results

* `TauCeti.Arrangement.nonempty_orderIso_map_of_ker_eq`: base changes along ring homomorphisms to
  fields with the same kernel have isomorphic intersection posets.
* `TauCeti.Arrangement.exists_ne_zero_forall_linearIndepOn_map_iff`: for finitely many equations
  over an integral domain `R` there is a nonzero `D : R` such that base change along every `f` to
  an integral domain with `f D ≠ 0` keeps the same independent sets of normals and of augmented
  normals.
* `TauCeti.Arrangement.exists_ne_zero_forall_nonempty_orderIso_map`: good reduction over an
  integral domain, for finitely many equations.
* `TauCeti.Arrangement.eventually_hasGoodReduction`: an arrangement with finitely many integer
  equations has good reduction over the fields of all sufficiently large characteristics.
* `TauCeti.Arrangement.nonempty_orderIso_toRat`: over a field of characteristic zero the
  intersection poset is that over `ℚ`.
* `TauCeti.Arrangement.card_complement_map_eq_eval_charPoly_toRat`: over a finite field with `q`
  elements where an arrangement with finitely many integer equations has good reduction, `χ(q)` is
  the number of points on no hyperplane.
* `TauCeti.Arrangement.eventually_card_complement` and
  `TauCeti.Arrangement.eventually_card_complement_zmod`: in particular, for finitely many integer
  equations this holds over every finite field of sufficiently large characteristic, and over `ℤ/p`
  for all large primes `p`.
* `TauCeti.Arrangement.charPoly_map_eq_of_infinite`: for finitely many integer equations, a
  polynomial that counts the points on no hyperplane over `ℤ/p` for infinitely many primes `p` is
  the characteristic polynomial.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, Cambridge University Press,
  2012, Proposition 3.11.9 and Theorem 3.11.10.
* F. Ardila, *Algebraic and geometric methods in enumerative combinatorics*, in *Handbook of
  enumerative combinatorics*, CRC Press, 2015, §6.4.
* Colin Defant and AxiomProver, *Enumerative Combinatorics* in Lean,
  <https://github.com/AxiomMath/EnumerativeCombinatorics>, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`,
  `EnumerativeCombinatorics/HyperplaneArrangement/FiniteField.lean`:
  `IntArrangement.eventually_hasGoodReduction`, for the plan of bounding the finitely many minors of
  the coefficient and augmented matrices, and `IntArrangement.charPoly_eval_card_eq`, for the
  finite field method.
-/

public section

namespace TauCeti.Arrangement

/-! ### Base changes with the same kernel -/

/-- Base changes of an arrangement along ring homomorphisms to fields with the same kernel have
isomorphic intersection posets. In particular, extending the base field does not change the
intersection poset. -/
theorem nonempty_orderIso_map_of_ker_eq {R K L ι d : Type*} [CommRing R] [Field K] [Field L]
    [Fintype d] (A : Arrangement R ι d) {f : R →+* K} {g : R →+* L}
    (h : RingHom.ker f = RingHom.ker g) (hf : ∀ i, (fun k ↦ f (A.normal i k)) ≠ 0)
    (hg : ∀ i, (fun k ↦ g (A.normal i k)) ≠ 0) :
    Nonempty ((A.map f hf).IntersectionPoset ≃o (A.map g hg).IntersectionPoset) := by
  refine ⟨IntersectionPoset.orderIsoOfLinearIndepOn (fun s ↦ ?_) fun s ↦ ?_⟩
  · rw [funext (map_normal f A hf), funext (map_normal g A hg)]
    exact ⟨.map_of_ker_le h.ge, .map_of_ker_le h.le⟩
  · rw [funext (augmentedNormal_map f A hf), funext (augmentedNormal_map g A hg)]
    exact ⟨.map_of_ker_le h.ge, .map_of_ker_le h.le⟩

/-! ### Good reduction -/

universe u v

/-- **Good reduction of linear independence.** For an arrangement of finitely many hyperplanes with
equations over an integral domain `R` there is a nonzero `D : R` such that, for every ring
homomorphism `f` from `R` to an integral domain with `f D ≠ 0`, the images of the normals are
nonzero, and the base change along `f` has the same linearly independent sets of normals, and the
same linearly independent sets of augmented normals, as the arrangement over `R`. -/
theorem exists_ne_zero_forall_linearIndepOn_map_iff {R ι d : Type*} [CommRing R]
    [IsDomain R] [Finite ι] (A : Arrangement R ι d) :
    ∃ D : R, D ≠ 0 ∧ ∀ (K : Type u) [CommRing K] [IsDomain K] (f : R →+* K), f D ≠ 0 →
      ∃ hf : ∀ i, (fun k ↦ f (A.normal i k)) ≠ 0,
        (∀ s, LinearIndepOn K (A.map f hf).normal s ↔ LinearIndepOn R A.normal s) ∧
          ∀ s, LinearIndepOn K (A.map f hf).augmentedNormal s ↔
            LinearIndepOn R A.augmentedNormal s := by
  obtain ⟨D, hD, h⟩ := exists_ne_zero_forall_linearIndepOn_comp_iff.{u} A.normal
  obtain ⟨E, hE, h'⟩ := exists_ne_zero_forall_linearIndepOn_comp_iff.{u} A.augmentedNormal
  refine ⟨D * E, mul_ne_zero hD hE, fun K _ _ f hf ↦ ?_⟩
  rw [map_mul] at hf
  have hn := h K f (left_ne_zero_of_mul hf)
  have hne (i : ι) : (fun k ↦ f (A.normal i k)) ≠ 0 :=
    (linearIndepOn_singleton_iff K).1 <| (hn {i}).2 <|
      (linearIndepOn_singleton_iff R).2 (A.normal_ne_zero i)
  refine ⟨hne, fun s ↦ by rw [← hn s, funext (map_normal f A hne)], fun s ↦ ?_⟩
  rw [← h' K f (right_ne_zero_of_mul hf) s, funext (augmentedNormal_map f A hne)]

/-- **Good reduction over an integral domain.** For an arrangement of finitely many hyperplanes with
equations over an integral domain `R` there is a nonzero `D : R` such that, for all ring
homomorphisms `f` and `g` from `R` to fields with `f D ≠ 0` and `g D ≠ 0`, the images of the normals
are nonzero and the intersection posets of the two base changes are isomorphic. -/
theorem exists_ne_zero_forall_nonempty_orderIso_map {R ι d : Type*} [CommRing R] [IsDomain R]
    [Finite ι] [Fintype d] (A : Arrangement R ι d) :
    ∃ D : R, D ≠ 0 ∧ ∀ (K : Type u) (L : Type v) [Field K] [Field L] (f : R →+* K) (g : R →+* L),
      f D ≠ 0 → g D ≠ 0 →
        ∃ (hf : ∀ i, (fun k ↦ f (A.normal i k)) ≠ 0) (hg : ∀ i, (fun k ↦ g (A.normal i k)) ≠ 0),
          Nonempty ((A.map f hf).IntersectionPoset ≃o (A.map g hg).IntersectionPoset) := by
  obtain ⟨D, hD, h⟩ := exists_ne_zero_forall_linearIndepOn_map_iff.{u} A
  obtain ⟨E, hE, h'⟩ := exists_ne_zero_forall_linearIndepOn_map_iff.{v} A
  refine ⟨D * E, mul_ne_zero hD hE, fun K L _ _ f g hf hg ↦ ?_⟩
  rw [map_mul] at hf hg
  obtain ⟨hf', hn, ha⟩ := h K f (left_ne_zero_of_mul hf)
  obtain ⟨hg', hn', ha'⟩ := h' L g (right_ne_zero_of_mul hg)
  exact ⟨hf', hg', ⟨IntersectionPoset.orderIsoOfLinearIndepOn
    (fun s ↦ (hn s).trans (hn' s).symm) fun s ↦ (ha s).trans (ha' s).symm⟩⟩

/-! ### Arrangements over the integers -/

/-- Over a ring of characteristic zero the normals of an arrangement over `ℤ` stay nonzero. -/
theorem map_intCast_ne_zero {ι d : Type*} (K : Type*) [Ring K] [CharZero K]
    (A : Arrangement ℤ ι d) (i : ι) : (fun k ↦ Int.castRingHom K (A.normal i k)) ≠ 0 :=
  map_ne_zero_of_injective (RingHom.injective_int _) A i

/-- The rational arrangement of an arrangement over `ℤ`. -/
abbrev toRat {ι d : Type*} (A : Arrangement ℤ ι d) : Arrangement ℚ ι d :=
  A.map (Int.castRingHom ℚ) (map_intCast_ne_zero ℚ A)

/-- Over a field of characteristic zero, the intersection poset of an arrangement with integer
equations is that over `ℚ`. -/
theorem nonempty_orderIso_toRat {ι d : Type*} [Fintype d] (K : Type*) [Field K] [CharZero K]
    (A : Arrangement ℤ ι d) :
    Nonempty ((A.map (Int.castRingHom K) (map_intCast_ne_zero K A)).IntersectionPoset ≃o
      A.toRat.IntersectionPoset) :=
  A.nonempty_orderIso_map_of_ker_eq
    (((RingHom.injective_iff_ker_eq_bot _).1 (RingHom.injective_int _)).trans
      ((RingHom.injective_iff_ker_eq_bot _).1 (RingHom.injective_int _)).symm) _ _

variable {ι d : Type*} [Finite ι] [Fintype d]

/-- **Good reduction.** For an arrangement with finitely many integer equations there is an `N` such
that, over every field of characteristic `p > N`, the normals stay nonzero and the intersection
poset is that over `ℚ`. -/
theorem eventually_hasGoodReduction (A : Arrangement ℤ ι d) :
    ∃ N : ℕ, ∀ p : ℕ, N < p → ∀ (F : Type u) [Field F] [CharP F p],
      ∃ h : ∀ i, (fun k ↦ Int.castRingHom F (A.normal i k)) ≠ 0,
        Nonempty ((A.map (Int.castRingHom F) h).IntersectionPoset ≃o
          A.toRat.IntersectionPoset) := by
  obtain ⟨D, hD, h⟩ := exists_ne_zero_forall_nonempty_orderIso_map.{u, 0} A
  refine ⟨D.natAbs, fun p hp F _ _ ↦ ?_⟩
  have hDF : Int.castRingHom F D ≠ 0 := by
    rw [eq_intCast, Ne, CharP.intCast_eq_zero_iff F p]
    exact fun hdvd ↦ hD (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by simpa))
  obtain ⟨hF, _, e⟩ := h F ℚ (Int.castRingHom F) (Int.castRingHom ℚ) hDF (by simpa)
  exact ⟨hF, e⟩

/-! ### The finite field method -/

/-- **The finite field method.** Let `F` be a finite field with `q` elements over which the normals
of an arrangement with finitely many integer equations stay nonzero and the intersection poset is
that over `ℚ`. Then the number of points over `F` on no hyperplane is the value at `q` of the
characteristic polynomial of the rational arrangement. -/
theorem card_complement_map_eq_eval_charPoly_toRat {F : Type*} [Field F] [Finite F]
    (A : Arrangement ℤ ι d) (h : ∀ i, (fun k ↦ Int.castRingHom F (A.normal i k)) ≠ 0)
    (e : (A.map (Int.castRingHom F) h).IntersectionPoset ≃o A.toRat.IntersectionPoset) :
    (Nat.card (A.map (Int.castRingHom F) h).complement : ℤ) =
      A.toRat.charPoly.eval (Nat.card F : ℤ) := by
  rw [card_complement_eq_eval_charPoly, charPoly_eq_of_orderIso _ rfl e]

/-- Over every finite field `F` of sufficiently large characteristic, the normals of an arrangement
with finitely many integer equations stay nonzero, and the number of points over `F` on no
hyperplane is the value at the number of elements of `F` of the characteristic polynomial of the
rational arrangement. -/
theorem eventually_card_complement (A : Arrangement ℤ ι d) :
    ∃ N : ℕ, ∀ p : ℕ, N < p → ∀ (F : Type u) [Field F] [Finite F] [CharP F p],
      ∃ h : ∀ i, (fun k ↦ Int.castRingHom F (A.normal i k)) ≠ 0,
        (Nat.card (A.map (Int.castRingHom F) h).complement : ℤ) =
          A.toRat.charPoly.eval (Nat.card F : ℤ) := by
  obtain ⟨N, hN⟩ := A.eventually_hasGoodReduction
  refine ⟨N, fun p hp F _ _ _ ↦ ?_⟩
  obtain ⟨h, ⟨e⟩⟩ := hN p hp F
  exact ⟨h, card_complement_map_eq_eval_charPoly_toRat A h e⟩

/-- For all large primes `p`, the normals of an arrangement with finitely many integer equations
stay nonzero modulo `p`, and the number of points over `ℤ/p` on no hyperplane is the value at `p` of
the characteristic polynomial of the rational arrangement. -/
theorem eventually_card_complement_zmod (A : Arrangement ℤ ι d) :
    ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N < p →
      ∃ h : ∀ i, (fun k ↦ Int.castRingHom (ZMod p) (A.normal i k)) ≠ 0,
        (Nat.card (A.map (Int.castRingHom (ZMod p)) h).complement : ℤ) =
          A.toRat.charPoly.eval (p : ℤ) := by
  obtain ⟨N, hN⟩ := A.eventually_card_complement
  exact ⟨N, fun p _ hp ↦ by simpa only [Nat.card_zmod] using hN p hp (ZMod p)⟩

/-- **The characteristic polynomial from point counts.** Let `g` be an integer polynomial such that,
for infinitely many primes `p`, the normals of an arrangement with finitely many integer equations
stay nonzero modulo `p` and `g(p)` is the number of points over `ℤ/p` on no hyperplane. Then `g` is
the characteristic polynomial of the arrangement over every field of characteristic zero. -/
theorem charPoly_map_eq_of_infinite (K : Type*) [Field K] [CharZero K] (A : Arrangement ℤ ι d)
    {g : Polynomial ℤ}
    (hg : {p : ℕ | p.Prime ∧ ∃ h : ∀ i, (fun k ↦ Int.castRingHom (ZMod p) (A.normal i k)) ≠ 0,
      (Nat.card (A.map (Int.castRingHom (ZMod p)) h).complement : ℤ) =
        g.eval (p : ℤ)}.Infinite) :
    (A.map (Int.castRingHom K) (map_intCast_ne_zero K A)).charPoly = g := by
  obtain ⟨e⟩ := A.nonempty_orderIso_toRat K
  rw [charPoly_eq_of_orderIso _ rfl e]
  obtain ⟨N, hN⟩ := A.eventually_card_complement_zmod
  refine Polynomial.eq_of_infinite_eval_eq _ _ <|
    ((hg.sdiff (Set.finite_Iic N)).image Nat.cast_injective.injOn).mono ?_
  rintro _ ⟨p, ⟨⟨hp, _, hcard⟩, hpN⟩, rfl⟩
  have := Fact.mk hp
  obtain ⟨_, hcard'⟩ := hN p (not_le.1 hpN)
  exact hcard'.symm.trans hcard

end TauCeti.Arrangement
