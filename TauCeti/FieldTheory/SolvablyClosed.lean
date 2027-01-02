/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Semireal.Defs
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.FieldTheory.AbelRuffini
import Mathlib.FieldTheory.Isaacs
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.Algebra.Ring.Semireal
import TauCeti.FieldTheory.Galois.Abelian.Basic
import TauCeti.FieldTheory.Galois.PrimeDegree
import TauCeti.FieldTheory.GaloisGroups.BaseChange

/-!
# Solvably closed fields

A field `F` is *solvably closed* if every separable polynomial over `F` whose Galois group is
solvable splits over `F`. Separably closed fields, in particular algebraically closed ones, are
solvably closed. The typical example that is not algebraically closed is the maximal solvable
extension `ℚ^sol` of `ℚ` in an algebraic closure. Solvably closed Galois extensions of number
fields are the setting of Neukirch's characterisation of decomposition groups inside a Galois
group.

This file shows that being solvably closed is a condition on the Galois extensions of `F` alone:
the following are equivalent, with no assumption on the characteristic:

* `F` is solvably closed;
* `F` has no Galois extension of prime degree;
* `F` has no nontrivial finite abelian extension.

More generally, a solvably closed field `F` has no nontrivial Galois extension with solvable Galois
group, and a solvably closed field `Ω` receives, over `F`, every Galois extension with solvable
group of any subfield `F ⊆ Ω`. A solvably closed field contains a primitive `n`-th root of unity,
and every element of it has an `n`-th root, for every `n` that is invertible in it; in particular it
has no ring homomorphism to `ℝ`, nor to any other semireal ring, such as an ordered one.

## Main definitions

* `IsSolvablyClosed F`: every separable polynomial over `F` with solvable Galois group splits.

## Main results

* `IsSolvablyClosed.nonempty_algHom`: a Galois extension `E / F` with solvable group embeds over
  `F` in any solvably closed field containing `F`.
* `IsSolvablyClosed.bot_eq_top_of_isSolvable`: a solvably closed field has no nontrivial Galois
  extension with solvable group.
* `isSolvablyClosed_iff_forall_not_prime_finrank`: a field is solvably closed if and only if it
  has no Galois extension of prime degree.
* `isSolvablyClosed_iff_forall_finrank_eq_one`: a field is solvably closed if and only if it has
  no nontrivial finite abelian extension.
* `IsSolvablyClosed.of_ringEquiv`, `Subfield.isSolvablyClosed_toIntermediateField`: being solvably
  closed passes to isomorphic fields, and from a subfield to the same field viewed as an
  intermediate field.
* `IsSolvablyClosed.exists_pow_nat_eq`, `IsSolvablyClosed.hasEnoughRootsOfUnity`: `n`-th roots and
  primitive `n`-th roots of unity, for `n` invertible.
* `IsSolvablyClosed.isEmpty_ringHom`: a solvably closed field has no ring homomorphism to a
  semireal ring, such as an ordered ring, in particular no real embedding.

The definition and its basic API (`IsSolvablyClosed.of_isSepClosed`,
`IsSolvablyClosed.splits_codomain`, `IsSolvablyClosed.exists_root`,
`IsSolvablyClosed.exists_pow_nat_eq` and `IsSolvablyClosed.hasEnoughRootsOfUnity`) follow Mathlib's
`IsSepClosed` development in `Mathlib/FieldTheory/IsSepClosed.lean`, including
`IsSepClosed.exists_pow_nat_eq` and `IsSepClosed.hasEnoughRootsOfUnity`. The embedding theorem
`IsSolvablyClosed.nonempty_algHom` rests on Isaacs' theorem as formalised in Mathlib,
`Field.nonempty_algHom_of_exists_root`.

## References

* J. Neukirch, *Kennzeichnung der endlich-algebraischen Zahlkörper durch die Galoisgruppe der
  maximal auflösbaren Erweiterungen*, J. reine angew. Math. 238 (1969), 135–147.
-/

public section

open Polynomial Module IntermediateField

universe u

namespace TauCeti

/-- A field `k` is **solvably closed** if every separable polynomial over `k` whose Galois group
is solvable splits over `k`. -/
class IsSolvablyClosed (k : Type*) [Field k] : Prop where
  splits_of_separable_of_isSolvable :
    ∀ p : k[X], p.Separable → Group.IsSolvable p.Gal → p.Splits

/-- A separably closed field, in particular an algebraically closed field, is solvably closed. -/
instance (priority := 100) IsSolvablyClosed.of_isSepClosed (k : Type*) [Field k] [IsSepClosed k] :
    IsSolvablyClosed k :=
  ⟨fun p hp _ ↦ IsSepClosed.splits_of_separable p hp⟩

namespace IsSolvablyClosed

variable {k : Type*} [Field k]

/-- A separable polynomial over `k` with solvable Galois group splits in every solvably closed
field `K` that `k` maps to. -/
theorem splits_codomain {K : Type*} [Field K] [IsSolvablyClosed K] {f : k →+* K} (p : k[X])
    (hp : p.Separable) [Group.IsSolvable p.Gal] : (p.map f).Splits :=
  letI := f.toAlgebra
  splits_of_separable_of_isSolvable _ hp.map (Polynomial.Gal.isSolvable_map p K)

/-- A separable polynomial of positive degree with solvable Galois group has a root in a solvably
closed field. -/
theorem exists_root [IsSolvablyClosed k] (p : k[X]) (hp : p.degree ≠ 0) (hsep : p.Separable)
    [Group.IsSolvable p.Gal] : ∃ x, p.IsRoot x :=
  (splits_of_separable_of_isSolvable p hsep inferInstance).exists_eval_eq_zero hp

variable (F E Ω : Type*) [Field F] [Field E] [Field Ω] [Algebra F E] [Algebra F Ω]

/-- A Galois extension `E / F` with solvable Galois group, finite or not, embeds over `F` in every
solvably closed field `Ω` containing `F`. -/
theorem nonempty_algHom [IsGalois F E] [Group.IsSolvable Gal(E/F)] [IsSolvablyClosed Ω] :
    Nonempty (E →ₐ[F] Ω) := by
  refine Field.nonempty_algHom_of_exists_root fun x ↦ ?_
  -- The minimal polynomial of `x` splits in `E`, so its Galois group is a quotient of `Gal(E/F)`.
  have hx := Algebra.IsSeparable.isSeparable F x
  have : Fact (((minpoly F x).map (algebraMap F E)).Splits) := ⟨Normal.splits' x⟩
  have : Group.IsSolvable (minpoly F x).Gal :=
    Group.isSolvable_of_surjective (Polynomial.Gal.restrict_surjective (minpoly F x) E)
  obtain ⟨y, hy⟩ := (splits_codomain (f := algebraMap F Ω) _ hx).exists_eval_eq_zero
    (by rw [degree_map]; exact (minpoly.degree_pos hx.isIntegral).ne')
  exact ⟨y, by rwa [eval_map_algebraMap] at hy⟩

/-- A solvably closed field has no nontrivial Galois extension with solvable Galois group. -/
theorem bot_eq_top_of_isSolvable [IsSolvablyClosed F] [IsGalois F E] [Group.IsSolvable Gal(E/F)] :
    (⊥ : IntermediateField F E) = ⊤ := by
  obtain ⟨φ⟩ := nonempty_algHom F E F
  refine top_unique fun x _ ↦ ?_
  -- The composite `E → F → E` is an `F`-endomorphism of an algebraic extension, hence surjective.
  obtain ⟨y, rfl⟩ := Algebra.IsAlgebraic.algHom_bijective ((Algebra.ofId F E).comp φ) |>.2 x
  exact IntermediateField.algebraMap_mem _ _

/-- A solvably closed field has no Galois extension of prime degree. -/
theorem not_prime_finrank [IsSolvablyClosed F] [IsGalois F E] : ¬ (finrank F E).Prime := by
  intro hp
  have := IsAbelianGalois.of_prime_finrank hp
  exact Nat.not_prime_one (bot_eq_top_iff_finrank_eq_one.mp (bot_eq_top_of_isSolvable F E) ▸ hp)

end IsSolvablyClosed

/-- A field with no Galois extension of prime degree is solvably closed. The extensions range over
the universe of `F`, which contains the splitting fields of the polynomials over `F`. -/
theorem IsSolvablyClosed.of_forall_not_prime_finrank (F : Type u) [Field F]
    (h : ∀ (E : Type u) [Field E] [Algebra F E] [IsGalois F E], ¬ (finrank F E).Prime) :
    IsSolvablyClosed F := by
  refine ⟨fun p hp hsol ↦ ?_⟩
  set L := p.SplittingField
  have : IsGalois F L := IsGalois.of_separable_splitting_field hp
  by_contra hns
  have hL : finrank F L ≠ 1 := by
    rwa [Ne, ← Subalgebra.bot_eq_top_iff_finrank_eq_one, eq_comm,
      ← IsSplittingField.splits_iff L p]
  -- `p.Gal` is by definition `Gal(p.SplittingField/F)`, that is `Gal(L/F)`.
  have : Group.IsSolvable Gal(L/F) := hsol
  obtain ⟨M, hM, hprime⟩ := exists_isGalois_finrank_prime_of_isSolvable F L hL
  exact h M hprime

/-- A field is solvably closed if and only if it has no Galois extension of prime degree. -/
theorem isSolvablyClosed_iff_forall_not_prime_finrank (F : Type u) [Field F] :
    IsSolvablyClosed F ↔
      ∀ (E : Type u) [Field E] [Algebra F E] [IsGalois F E], ¬ (finrank F E).Prime :=
  ⟨fun _ E _ _ _ ↦ IsSolvablyClosed.not_prime_finrank F E,
    IsSolvablyClosed.of_forall_not_prime_finrank F⟩

/-- A field is solvably closed if and only if it has no nontrivial finite abelian extension. -/
theorem isSolvablyClosed_iff_forall_finrank_eq_one (F : Type u) [Field F] :
    IsSolvablyClosed F ↔ ∀ (E : Type u) [Field E] [Algebra F E] [FiniteDimensional F E]
      [IsAbelianGalois F E], finrank F E = 1 := by
  refine ⟨fun _ E _ _ _ _ ↦
    bot_eq_top_iff_finrank_eq_one.mp (IsSolvablyClosed.bot_eq_top_of_isSolvable F E),
    fun h ↦ IsSolvablyClosed.of_forall_not_prime_finrank F fun E _ _ _ hp ↦ ?_⟩
  have : FiniteDimensional F E := Module.finite_of_finrank_pos hp.pos
  have := IsAbelianGalois.of_prime_finrank hp
  exact Nat.not_prime_one (h E ▸ hp)

namespace IsSolvablyClosed

variable {k : Type*} [Field k] [IsSolvablyClosed k]

/-- A field isomorphic to a solvably closed field is solvably closed. -/
theorem of_ringEquiv {K : Type*} [Field K] (e : k ≃+* K) : IsSolvablyClosed K :=
  ⟨fun p hp _ ↦ by
    simpa [Polynomial.map_map] using (splits_codomain (f := (e.symm : K →+* k)) p hp).map
      (e : k →+* K)⟩

/-- A solvably closed subfield `S` of `L` containing the image of `K` is solvably closed as an
intermediate field of `L / K`. -/
theorem _root_.Subfield.isSolvablyClosed_toIntermediateField {K L : Type*} [Field K] [Field L]
    [Algebra K L] (S : Subfield L) [IsSolvablyClosed S] (h : ∀ x, algebraMap K L x ∈ S) :
    IsSolvablyClosed (S.toIntermediateField h) :=
  .of_ringEquiv (RingEquiv.subfieldCongr (S.toIntermediateField_toSubfield h).symm)

/-- In a solvably closed field, every element has an `n`-th root for every `n` invertible in the
field. -/
theorem exists_pow_nat_eq (x : k) (n : ℕ) [hn : NeZero (n : k)] : ∃ z, z ^ n = x := by
  have hn' : n ≠ 0 := fun h ↦ hn.out (by rw [h, Nat.cast_zero])
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, zero_pow hn'⟩
  have : Group.IsSolvable (X ^ n - C x).Gal := gal_X_pow_sub_C_isSolvable n x
  obtain ⟨z, hz⟩ := exists_root (X ^ n - C x)
    (by rw [degree_X_pow_sub_C (Nat.pos_of_ne_zero hn') x]; exact_mod_cast hn')
    (separable_X_pow_sub_C x hn.out hx)
  exact ⟨z, sub_eq_zero.mp (by simpa using hz)⟩

/-- A solvably closed field `k` satisfies `HasEnoughRootsOfUnity k n`, in particular contains a
primitive `n`-th root of unity (`HasEnoughRootsOfUnity.exists_primitiveRoot`), for every `n`
invertible in `k`. -/
instance hasEnoughRootsOfUnity (n : ℕ) [NeZero (n : k)] : HasEnoughRootsOfUnity k n where
  prim := by
    have : NeZero n := .of_neZero_natCast k
    -- The cyclotomic polynomial divides `X ^ n - 1`, whose Galois group is abelian.
    have : Group.IsSolvable (cyclotomic n k).Gal :=
      have := gal_X_pow_sub_one_isSolvable (F := k) n
      Group.isSolvable_of_surjective <| Polynomial.Gal.restrictDvd_surjective
        (cyclotomic.dvd_X_pow_sub_one n k) (X_pow_sub_C_ne_zero (NeZero.pos n) 1)
    obtain ⟨ζ, hζ⟩ := exists_root _ (degree_cyclotomic_pos n k (NeZero.pos n)).ne'
      (separable_cyclotomic n k)
    exact ⟨ζ, isRoot_cyclotomic_iff.mp hζ⟩
  cyc :=
    have : NeZero n := .of_neZero_natCast k
    rootsOfUnity.isCyclic k n

/-- A solvably closed field has no ring homomorphism to a semireal semiring `R` (one in which
`1 + s ≠ 0` for every sum of squares `s`), such as `ℝ` or any linearly ordered ring: it contains a
square root `i` of `-1`, which would give `1 + φ i * φ i = 0`. In particular it has no real
embedding; for a field algebraic over `ℚ` this says that it is totally imaginary. -/
instance isEmpty_ringHom {R : Type*} [NonAssocSemiring R] [IsSemireal R] : IsEmpty (k →+* R) where
  false φ := by
    -- `k` is then semireal, so it has characteristic zero and `2` is invertible in it.
    have := IsSemireal.of_ringHom φ
    obtain ⟨i, hi⟩ := exists_pow_nat_eq (-1 : k) 2
    exact IsSumSq.one_add_ne_zero (IsSumSq.mul_self (φ i)) <| by
      rw [← map_one φ, ← map_mul, ← sq, hi, ← map_add, add_neg_cancel, map_zero]

end IsSolvablyClosed

end TauCeti
