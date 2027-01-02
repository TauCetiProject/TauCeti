/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.RingTheory.AdicCompletion.Basic
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Map
public import TauCeti.LinearAlgebra.Submodule.CompleteFiltration
public import TauCeti.RingTheory.FilteredAlgebra.Basic
import TauCeti.Algebra.MonoidAlgebra.AdicComplete
import TauCeti.LinearAlgebra.Matrix.Idempotent.Jacobson
import TauCeti.RingTheory.AdicCompletion.CompleteFiltration
import TauCeti.RingTheory.FilteredAlgebra.CompleteFiltration

/-!
# `K₀` is insensitive to complete ideals

Let `I` be a two-sided ideal of a ring `R`, not necessarily commutative, such that `R` is complete
and separated for the `I`-adic filtration. Then reduction modulo `I` is an isomorphism
`K₀(R) ≃+ K₀(R ⧸ I)` of the Grothendieck groups of finitely generated projective right modules
(`TauCeti.KZero.quotientEquiv`). Every nilpotent ideal satisfies the hypothesis.

The proof uses the description of `K₀` by idempotent matrices. Completeness puts `I` into the
Jacobson radical, so equivalence of idempotent matrices is detected modulo `I`, and it lifts
idempotent matrices from `R ⧸ I` to `R`. The first half needs no completeness: `K₀(R) → K₀(S)` is
injective for every surjective homomorphism `R →+* S` whose kernel lies in the Jacobson radical. It
need not be surjective then: for the semilocal domain `R = {a / b ∈ ℚ : 2 ∤ b, 3 ∤ b}` and its
quotient by the radical, it is the diagonal `ℤ → ℤ × ℤ`.

The results are stated for right modules. They hold for left modules, and for Quillen's `K₀`, by
`RingHom.finiteProjectiveModulesK0Extend_bijective_iff` and
`TauCeti.AlgebraicKGroup.map_zero_bijective_iff`.

## Main definitions

* `TauCeti.KZero.quotientEquiv`: the isomorphism `K₀(R) ≃+ K₀(R ⧸ I)` for `R` complete for the
  powers of `I`.

## Main results

* `TauCeti.KZero.map_injective_of_ker_le_jacobson`: `K₀(R) → K₀(S)` is injective for a surjective
  `R →+* S` with kernel in the Jacobson radical.
* `TauCeti.KZero.map_bijective_of_isCompleteFiltration`: `K₀(R) → K₀(S)` is bijective for a
  surjective `R →+* S` with kernel a step `Fᵐ`, `m ≠ 0`, of a complete filtration of `R`.
* `TauCeti.KZero.map_bijective_of_isNilpotent_ker`: `K₀(R) → K₀(S)` is bijective for a surjective
  `R →+* S` with nilpotent kernel.
* `TauCeti.KZero.map_bijective_of_isAdicComplete`: `K₀(R) → K₀(S)` is bijective for an algebra `R`
  over a commutative ring, adically complete for an ideal `I`, and a surjective `R →+* S` with
  kernel `I R`.
* `TauCeti.KZero.map_mapRingHom_bijective_of_isAdicComplete`: `K₀(A[G]) → K₀(B[G])` is bijective for
  a finite monoid `G` and a surjective `A →+* B` for whose kernel the commutative ring `A` is
  adically complete.

## References

* J. Coates, T. Fukaya, K. Kato, R. Sujatha, O. Venjakob, *The GL₂ main conjecture for elliptic
  curves without complex multiplication*, Publ. Math. IHÉS 101 (2005), §4, Lemma 4.1.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Chapter II, Lemma 2.2.
* H. Bass, *Algebraic K-Theory*, Chapter IX, Proposition 1.3.
-/

public section

universe u v w

namespace TauCeti

variable {R S : Type u} [Ring R] [Ring S] {f : R →+* S}

namespace KZero

/-- **`K₀(R) → K₀(S)` is injective modulo the Jacobson radical**: this holds for a surjective ring
homomorphism `f : R →+* S` whose kernel lies in the Jacobson radical of `R`. Idempotents need not
lift along `f`. -/
theorem map_injective_of_ker_le_jacobson (hf : Function.Surjective f)
    (hJ : RingHom.ker f ≤ Ring.jacobson R) : Function.Injective (map f) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, b, rfl⟩ := IdempotentMonoid.exists_eq_toKZero_sub_toKZero x
  induction a using IdempotentMonoid.ind with | mk n e he =>
  induction b using IdempotentMonoid.ind with | mk m g hg =>
  rw [map_sub, map_toKZero, map_toKZero, IdempotentMonoid.map_toNonUnitalRingHom_mk,
    IdempotentMonoid.map_toNonUnitalRingHom_mk, sub_eq_zero,
    IdempotentMonoid.toKZero_mk_eq_toKZero_mk_iff] at hx
  obtain ⟨k, hk⟩ := hx
  -- Over `S` the matrices become equivalent after adding an identity matrix, which lifts to `R`.
  rw [sub_eq_zero, IdempotentMonoid.toKZero_mk_eq_toKZero_mk_iff]
  refine ⟨k, (Matrix.idempotentEquivalent_map_iff_of_ker_le_jacobson hf hJ
    (he.fromBlocks_zero₁₂_zero₂₁ .one) (hg.fromBlocks_zero₁₂_zero₂₁ .one)).1 ?_⟩
  simpa only [Matrix.fromBlocks_map, Matrix.map_zero f (map_zero f),
    Matrix.map_one f (map_zero f) (map_one f)] using hk

/-- **`K₀` is insensitive to the steps of a complete filtration.** If `R` is complete and separated
for a filtration `F` by two-sided ideals, and `f : R →+* S` is surjective with kernel a step `Fᵐ`,
`m ≠ 0`, of the filtration, then `K₀(R) → K₀(S)` is bijective. -/
theorem map_bijective_of_isCompleteFiltration {F : AlgFiltration R}
    (hF : IsCompleteFiltration F.ideal) {m : ℕ} (hm : m ≠ 0) (hf : Function.Surjective f)
    (hker : RingHom.ker f = F.ideal m) : Function.Bijective (map f) :=
  ⟨map_injective_of_ker_le_jacobson hf (hker.trans_le (AlgFiltration.ideal_le_jacobson hF hm)),
    (map_surjective_iff f).2 (Algebra.GrothendieckAddGroup.map_surjective
      (IdempotentMonoid.map_bijective_of_isCompleteFiltration hF hm hf hker).surjective)⟩

/-- **Nilpotent invariance of `K₀`.** If `f : R →+* S` is surjective with nilpotent kernel, then
`K₀(R) → K₀(S)` is bijective. -/
theorem map_bijective_of_isNilpotent_ker (hf : Function.Surjective f)
    (hker : IsNilpotent (RingHom.ker f)) : Function.Bijective (map f) :=
  map_bijective_of_isCompleteFiltration
    (Ideal.isCompleteFiltration_algFiltration_of_isNilpotent hker) one_ne_zero hf
    (by rw [Ideal.algFiltration_ideal, Submodule.pow_one])

/-- **`K₀` of an adically complete algebra.** Let `A` be a commutative ring, `I` an ideal of `A`,
and `R` an `A`-algebra, not necessarily commutative, which is `I`-adically complete as an
`A`-module. If `f : R →+* S` is surjective with kernel the extended ideal `I R`, then
`K₀(R) → K₀(S)` is bijective. -/
theorem map_bijective_of_isAdicComplete {A : Type*} [CommRing A] [Algebra A R] (I : Ideal A)
    [IsAdicComplete I R] (hf : Function.Surjective f)
    (hker : RingHom.ker f = I.map (algebraMap A R)) : Function.Bijective (map f) :=
  map_bijective_of_isCompleteFiltration (Ideal.isCompleteFiltration_algFiltration_map (A := R) I)
    one_ne_zero hf (by rw [Ideal.algFiltration_ideal, Submodule.pow_one, hker])

/-- **`K₀` of the monoid ring of a finite monoid.** Let `f : A →+* B` be a surjective ring
homomorphism and `G` a finite monoid, for instance a finite group. If `A` is commutative and
adically complete for the kernel of `f`, then `K₀(A[G]) → K₀(B[G])` is bijective. -/
theorem map_mapRingHom_bijective_of_isAdicComplete {A B : Type v} [CommRing A] [Ring B]
    {f : A →+* B} [IsAdicComplete (RingHom.ker f) A] (hf : Function.Surjective f) (G : Type w)
    [Monoid G] [Finite G] : Function.Bijective (map (MonoidAlgebra.mapRingHom G f)) :=
  map_bijective_of_isAdicComplete (RingHom.ker f)
    (by rw [MonoidAlgebra.coe_mapRingHom]; exact MonoidAlgebra.map_surjective _ hf)
    (MonoidAlgebra.ker_mapRingHom f)

section Quotient

variable {I : Ideal R} [I.IsTwoSided] (hI : IsCompleteFiltration I.algFiltration.ideal)

/-- **`K₀` is insensitive to complete ideals.** If `R` is complete and separated for the filtration
by the powers of a two-sided ideal `I`, then reduction modulo `I` is an isomorphism
`K₀(R) ≃+ K₀(R ⧸ I)`. For nilpotent `I` the hypothesis is
`Ideal.isCompleteFiltration_algFiltration_of_isNilpotent`. -/
noncomputable def quotientEquiv : KZero R ≃+ KZero (R ⧸ I) :=
  .ofBijective (map (Ideal.Quotient.mk I))
    (map_bijective_of_isCompleteFiltration hI one_ne_zero Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker, Ideal.algFiltration_ideal, Submodule.pow_one]))

/-- The isomorphism `K₀(R) ≃+ K₀(R ⧸ I)` is induced by the quotient homomorphism. -/
@[simp]
theorem quotientEquiv_apply (x : KZero R) :
    quotientEquiv hI x = map (Ideal.Quotient.mk I) x :=
  (rfl)

/-- The inverse of `K₀(R) ≃+ K₀(R ⧸ I)` undoes reduction modulo `I`. -/
@[simp]
theorem quotientEquiv_symm_map (x : KZero R) :
    (quotientEquiv hI).symm (map (Ideal.Quotient.mk I) x) = x := by
  rw [← quotientEquiv_apply hI, AddEquiv.symm_apply_apply]

/-- Reduction modulo `I` undoes the inverse of `K₀(R) ≃+ K₀(R ⧸ I)`. -/
@[simp]
theorem map_quotientEquiv_symm (y : KZero (R ⧸ I)) :
    map (Ideal.Quotient.mk I) ((quotientEquiv hI).symm y) = y := by
  rw [← quotientEquiv_apply hI, AddEquiv.apply_symm_apply]

/-- **Naturality.** Let `R` and `S` be complete for two-sided ideals `I` and `J`, and let
`g : R →+* S` carry `I` into `J`. The isomorphisms `K₀(R) ≃+ K₀(R ⧸ I)` and `K₀(S) ≃+ K₀(S ⧸ J)`
commute with the homomorphisms induced by `g`. -/
theorem quotientEquiv_map {J : Ideal S} [J.IsTwoSided]
    (hJ : IsCompleteFiltration J.algFiltration.ideal) (g : R →+* S) (hg : I ≤ J.comap g)
    (x : KZero R) :
    quotientEquiv hJ (map g x) = map (Ideal.quotientMap J g hg) (quotientEquiv hI x) := by
  rw [quotientEquiv_apply, quotientEquiv_apply, map_map, map_map, Ideal.quotientMap_comp_mk]

end Quotient

end KZero

end TauCeti
