/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.TateTwist
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.ComplexConjugation
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.AbsolutelyIrreducible
import Mathlib.RingTheory.TensorProduct.Free
import TauCeti.Algebra.CharP.Two
import TauCeti.LinearAlgebra.Charpoly.Finrank.Two
import TauCeti.LinearAlgebra.Matrix.Determinant.Involution
import TauCeti.RepresentationTheory.Irreducible.Absolute.RankOne

/-!
# Odd Galois representations

Let `F` be a field and `ρ` a continuous representation of `G_F` on a finite projective module `M`
over a commutative ring `A`. For an infinite place `v` of `F`, the representation is *odd at `v`*
if `det ρ(c) = -1` for every complex conjugation `c` at `v`
(`TauCeti.GaloisRep.IsComplexConjugation`), and *odd* if it is odd at every real place; it is
*nontrivial at `v`* if `ρ(c) ≠ 1` for every complex conjugation `c` at `v`. These are the parity
conditions of Serre's modularity conjecture for two-dimensional representations. Since the
complex conjugations at a real place form one conjugacy class, each condition can be tested on a
single complex conjugation; at a complex place there is no complex conjugation, so every
representation is odd there, and every representation of `G_F` is odd when `F` is totally
complex. Oddness in rank two is unchanged by twisting by a character, since `χ(c)² = χ(c²) = 1`,
and it passes to every extension of the coefficients. Over a field of characteristic other than
`2` it is not automatic: `ℤ_ℓ ⊕ ℤ_ℓ(1)` is odd because `χ_ℓ(c) = -1`, while a trivial
representation is odd at no real place. In rank two, `ρ` is odd at `v` exactly when `ρ(c)` is
traceless, and exactly when `ρ(c)` has characteristic polynomial `X ^ 2 - 1`.

Oddness of a lift is read off from its reduction in odd residue characteristic. Over coefficients
`A` without zero divisors, such as the ring of integers of a `p`-adic field, `det ρ(c)` is `1` or
`-1`, since `c² = 1`. If `2 ≠ 0` in `B`, these stay distinct in `B`, so `ρ` is odd exactly when its
extension of scalars to `B`, for instance its reduction modulo the maximal ideal, is odd. In
residue characteristic two the residual determinant `-1 = 1` carries no information. In rank two,
`ρ` is still odd at `v` when its reduction is nontrivial there: the involutions of determinant one
are `± 1`, which both reduce to `1`. The converse fails, as `diag(1, -1)` is odd and reduces to
`1`, so oddness of a `2`-adic lift is a condition on the lift. The hypothesis on zero divisors
is needed: over `ℤ × ℤ` the involution `diag((1, 1), (-1, 1))` has determinant `(-1, 1) ≠ -1`,
while its image under the first projection followed by reduction modulo `3` has determinant `-1`.

The main theorem is that oddness forces absolute irreducibility. Let `ρ` be an irreducible
two-dimensional representation of `G_F` over a field `k` and `c` a complex conjugation at a real
place. If `char k ≠ 2` and `ρ` is odd at the place, then `ρ(c)` is an involution other than `± 1`,
because both of those have determinant `1 ≠ -1`. If `char k = 2` and `ρ` is nontrivial at the
place, then `ρ(c)` is again an involution other than `± 1 = 1`. In both cases `ρ(c)` fixes a line
without being a scalar, and
`Representation.isAbsolutelyIrreducible_of_mul_self_eq_one_of_finrank_eq_two` shows that `ρ` is
absolutely irreducible. Over `F₂` the hypothesis `ρ(c) ≠ 1` cannot be dropped: a
representation of `G_ℚ` through the cyclic cubic field of conductor `7`, with image of order `3`
in `GL₂(F₂)`, is irreducible over `F₂`, trivial on complex conjugation, and splits over `F₄`.

## Main definitions

* `TauCeti.ContinuousRep.IsOddAt ρ v`: `det ρ(c) = -1` for every complex conjugation `c` at `v`.
* `TauCeti.ContinuousRep.IsOdd ρ`: `ρ` is odd at every real place.
* `TauCeti.ContinuousRep.IsNontrivialAt ρ v`: `ρ(c) ≠ 1` for every complex conjugation `c`
  at `v`.

## Main results

* `TauCeti.ContinuousRep.isOddAt_iff_det_eq_neg_one`,
  `TauCeti.ContinuousRep.isNontrivialAt_iff_ne_one`: each condition at a real place can be
  checked on one complex conjugation.
* `TauCeti.ContinuousRep.isOdd_of_isTotallyComplex`: over a totally complex field every
  representation is odd.
* `TauCeti.ContinuousRep.isOddAt_twist_iff`, `TauCeti.ContinuousRep.IsOddAt.baseChange`: oddness
  in even constant rank is unchanged by twisting, and is preserved by extension of coefficients;
  `TauCeti.ContinuousRep.isOdd_twist_iff` and `TauCeti.ContinuousRep.IsOdd.baseChange` are the
  same statements at all real places at once.
* `TauCeti.ContinuousRep.isOddAt_baseChange_iff`, `TauCeti.ContinuousRep.isOdd_baseChange_iff`:
  over coefficients without zero divisors, `ρ` is odd exactly when its extension of scalars to a
  ring with `2 ≠ 0`, such as a residue field of odd characteristic, is.
* `TauCeti.ContinuousRep.isOddAt_of_isNontrivialAt_baseChange`: in rank two over coefficients
  without zero divisors, `ρ` is odd at `v` when its extension of scalars to a ring with `2 = 0`
  is nontrivial at `v`.
* `TauCeti.ContinuousRep.isOddAt_iff_trace_eq_zero`,
  `TauCeti.ContinuousRep.isOddAt_iff_charpoly_eq_X_sq_sub_one`: in rank two, oddness is
  tracelessness of complex conjugation, and is complex conjugation having characteristic
  polynomial `X ^ 2 - 1`.
* `TauCeti.ContinuousRep.isOdd_trivial_prod_cyclotomicLine` and
  `TauCeti.ContinuousRep.not_isOddAt_trivial`: `ℤ_ℓ ⊕ ℤ_ℓ(1)` is odd, a trivial representation is
  odd at no real place when `2 ≠ 0`.
* `TauCeti.ContinuousRep.isAbsolutelyIrreducible_of_isOddAt`: in characteristic other than `2`, an
  irreducible two-dimensional representation odd at a real place is absolutely irreducible.
* `TauCeti.ContinuousRep.isAbsolutelyIrreducible_of_isNontrivialAt`: in characteristic `2`, an
  irreducible two-dimensional representation nontrivial at a real place is absolutely irreducible.

## References

* J.-P. Serre, *Sur les représentations modulaires de degré 2 de Gal(ℚ-bar/ℚ)*,
  Duke Math. J. 54 (1987), 179–230, (1.3.8) and §3.3.
* C. Khare, J.-P. Wintenberger, *Serre's modularity conjecture (II)*, Invent. Math. 178 (2009),
  §3.1, Proposition 3.3 and the remark after its proof (oddness of `2`-adic lifts).
* S.-N. Tung, *On the automorphy of 2-dimensional potentially semi-stable deformation rings of
  `G_{ℚ_p}`*, arXiv:1803.07451v4, Theorem 4.7 (1) (oddness of a lift at odd `p`).
-/

public section

open NumberField NumberField.InfinitePlace Module
open scoped TensorProduct

namespace TauCeti.ContinuousRep

open GaloisRep (IsComplexConjugation exists_isComplexConjugation)

variable {F : Type*} [Field F] {v : InfinitePlace F} {c : Field.absoluteGaloisGroup F}

section Nontrivial

variable {A M : Type*} [Semiring A] [AddCommMonoid M] [Module A M] [TopologicalSpace M]

/-- A continuous representation of `G_F` is **nontrivial at the infinite place `v`** if
`ρ(c) ≠ 1` for every complex conjugation `c` at `v`. -/
def IsNontrivialAt (ρ : ContinuousRep (Field.absoluteGaloisGroup F) A M) (v : InfinitePlace F) :
    Prop :=
  ∀ c, IsComplexConjugation v c → ρ c ≠ 1

/-- Unfolding lemma for `IsNontrivialAt`. -/
theorem isNontrivialAt_iff {ρ : ContinuousRep (Field.absoluteGaloisGroup F) A M} :
    ρ.IsNontrivialAt v ↔ ∀ c, IsComplexConjugation v c → ρ c ≠ 1 :=
  Iff.rfl

/-- Nontriviality at a place can be checked on one complex conjugation there: all of them are
conjugate. -/
theorem isNontrivialAt_iff_ne_one {ρ : ContinuousRep (Field.absoluteGaloisGroup F) A M}
    (hc : IsComplexConjugation v c) : ρ.IsNontrivialAt v ↔ ρ c ≠ 1 := by
  refine ⟨fun h ↦ h c hc, fun h c' hc' hc'1 ↦ h (isConj_one_left.mp ?_)⟩
  simpa only [coe_toRepresentation, hc'1] using ρ.toRepresentation.map_isConj (hc.isConj hc')

/-- Every representation is nontrivial at a complex place, which has no complex conjugation. -/
theorem isNontrivialAt_of_isComplex {ρ : ContinuousRep (Field.absoluteGaloisGroup F) A M}
    (hv : v.IsComplex) : ρ.IsNontrivialAt v :=
  fun _ hc ↦ absurd hc (GaloisRep.not_isComplexConjugation_of_isComplex hv)

/-- Nontriviality at a place is invariant under isomorphism: isomorphic representations have
the same kernel. -/
theorem Iso.isNontrivialAt_iff {N : Type*} [AddCommMonoid N] [Module A N] [TopologicalSpace N]
    {ρ : ContinuousRep (Field.absoluteGaloisGroup F) A M}
    {σ : ContinuousRep (Field.absoluteGaloisGroup F) A N} (e : Iso ρ σ) :
    ρ.IsNontrivialAt v ↔ σ.IsNontrivialAt v := by
  refine forall₂_congr fun c _ ↦ not_congr ?_
  rw [← coe_toRepresentation, ← coe_toRepresentation, ← MonoidHom.mem_ker, ← MonoidHom.mem_ker,
    e.toRepresentationEquiv.ker_eq]

end Nontrivial

section Odd

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] [TopologicalSpace M]
  [Module.Finite A M] [Module.Projective A M]

/-- A continuous representation of `G_F` is **odd at the infinite place `v`** if
`det ρ(c) = -1` for every complex conjugation `c` at `v`. At a complex place there is no complex
conjugation, so the condition holds vacuously. -/
def IsOddAt (ρ : ContinuousRep (Field.absoluteGaloisGroup F) A M) (v : InfinitePlace F) : Prop :=
  ∀ c, IsComplexConjugation v c → ρ.det c = -1

/-- A continuous representation of `G_F` is **odd** if it is odd at every real place of `F`. -/
def IsOdd (ρ : ContinuousRep (Field.absoluteGaloisGroup F) A M) : Prop :=
  ∀ v : InfinitePlace F, v.IsReal → ρ.IsOddAt v

variable {ρ : ContinuousRep (Field.absoluteGaloisGroup F) A M}

/-- Unfolding lemma for `IsOddAt`. -/
theorem isOddAt_iff : ρ.IsOddAt v ↔ ∀ c, IsComplexConjugation v c → ρ.det c = -1 :=
  Iff.rfl

/-- Unfolding lemma for `IsOdd`. -/
theorem isOdd_iff : ρ.IsOdd ↔ ∀ v : InfinitePlace F, v.IsReal → ρ.IsOddAt v :=
  Iff.rfl

/-- Oddness at a place can be checked on one complex conjugation there: all of them are
conjugate, and the determinant is constant on conjugacy classes. -/
theorem isOddAt_iff_det_eq_neg_one (hc : IsComplexConjugation v c) :
    ρ.IsOddAt v ↔ ρ.det c = -1 :=
  ⟨fun h ↦ h c hc, fun h _ hc' ↦ isConj_iff_eq.mp (ρ.det.map_isConj (hc.isConj hc')) ▸ h⟩

/-- On a free carrier, oddness at a place is `det ρ(c) = -1` for the linear determinant of one
complex conjugation `c` there. -/
theorem isOddAt_iff_linearMap_det_eq_neg_one [Module.Free A M] (hc : IsComplexConjugation v c) :
    ρ.IsOddAt v ↔ LinearMap.det (ρ c) = -1 := by
  rw [isOddAt_iff_det_eq_neg_one hc, ← Units.val_inj, coe_det_apply_eq_linearMap_det,
    Units.val_neg, Units.val_one]

/-- Every representation is odd at a complex place, which has no complex conjugation. -/
theorem isOddAt_of_isComplex (hv : v.IsComplex) : ρ.IsOddAt v :=
  fun _ hc ↦ absurd hc (GaloisRep.not_isComplexConjugation_of_isComplex hv)

/-- A representation is odd exactly when it is odd at every infinite place. -/
theorem isOdd_iff_forall_isOddAt : ρ.IsOdd ↔ ∀ v, ρ.IsOddAt v :=
  ⟨fun h v ↦ v.isReal_or_isComplex.elim (h v) isOddAt_of_isComplex, fun h v _ ↦ h v⟩

/-- **Over a totally complex field every representation is odd.** -/
theorem isOdd_of_isTotallyComplex [IsTotallyComplex F] : ρ.IsOdd :=
  isOdd_iff_forall_isOddAt.mpr fun v ↦ isOddAt_of_isComplex (IsTotallyComplex.isComplex v)

/-- Oddness at a place is invariant under isomorphism. -/
theorem Iso.isOddAt_iff {N : Type*} [AddCommGroup N] [Module A N] [TopologicalSpace N]
    [Module.Finite A N] [Module.Projective A N]
    {σ : ContinuousRep (Field.absoluteGaloisGroup F) A N} (e : Iso ρ σ) :
    ρ.IsOddAt v ↔ σ.IsOddAt v := by
  simp only [IsOddAt, e.det_eq]

/-- Oddness is invariant under isomorphism. -/
theorem Iso.isOdd_iff {N : Type*} [AddCommGroup N] [Module A N] [TopologicalSpace N]
    [Module.Finite A N] [Module.Projective A N]
    {σ : ContinuousRep (Field.absoluteGaloisGroup F) A N} (e : Iso ρ σ) : ρ.IsOdd ↔ σ.IsOdd :=
  forall₂_congr fun _ _ ↦ e.isOddAt_iff

/-- An odd representation is nontrivial at the place when `2 ≠ 0` in the coefficients: a trivial
operator has determinant `1 ≠ -1`. -/
theorem IsOddAt.isNontrivialAt (h : ρ.IsOddAt v) (h2 : (2 : A) ≠ 0) : ρ.IsNontrivialAt v := by
  intro c hc hc1
  refine one_ne_neg_one_of_two_ne_zero h2 ?_
  simpa [coe_det_apply, hc1] using congrArg Units.val (h c hc)

/-- **Oddness is unchanged by twisting** in even constant rank `d`: twisting multiplies
`det ρ(c)` by `χ(c) ^ d`, and `χ(c) ^ 2 = χ(c ^ 2) = 1`. -/
theorem isOddAt_twist_iff [TopologicalSpace A] [ContinuousSMul A M] {d : ℕ}
    (hd : ∀ p, rankAtStalk (R := A) M p = d) (hd2 : Even d)
    (χ : Field.absoluteGaloisGroup F →ₜ* Aˣ) : (ρ.twist χ).IsOddAt v ↔ ρ.IsOddAt v := by
  refine forall₂_congr fun c hc ↦ ?_
  obtain ⟨e, rfl⟩ := hd2
  have hχ : (χ c) ^ (e + e) = 1 := by
    rw [← two_mul, pow_mul, sq, ← map_mul, hc.mul_self, map_one, one_pow]
  simp only [det_twist hd, MonoidHom.mul_apply, MonoidHom.pow_apply, MonoidHom.coe_ofClass, hχ,
    mul_one]

/-- **Oddness is unchanged by twisting** in even constant rank `d`, at every real place. -/
theorem isOdd_twist_iff [TopologicalSpace A] [ContinuousSMul A M] {d : ℕ}
    (hd : ∀ p, rankAtStalk (R := A) M p = d) (hd2 : Even d)
    (χ : Field.absoluteGaloisGroup F →ₜ* Aˣ) : (ρ.twist χ).IsOdd ↔ ρ.IsOdd :=
  forall₂_congr fun _ _ ↦ isOddAt_twist_iff hd hd2 χ

/-- **Oddness passes to every extension of the coefficients** `A → B`. -/
theorem IsOddAt.baseChange [TopologicalSpace A] [IsModuleTopology A M] (B : Type*) [CommRing B]
    [TopologicalSpace B] [IsTopologicalSemiring B] [Algebra A B] [ContinuousSMul A B]
    [TopologicalSpace (B ⊗[A] M)] [IsModuleTopology B (B ⊗[A] M)] (h : ρ.IsOddAt v) :
    (ρ.baseChange B).IsOddAt v := fun c hc ↦
  Units.ext <| by rw [coe_det_baseChange_apply, h c hc]; simp

/-- **Odd representations stay odd under every extension of the coefficients** `A → B`. -/
theorem IsOdd.baseChange [TopologicalSpace A] [IsModuleTopology A M] (B : Type*) [CommRing B]
    [TopologicalSpace B] [IsTopologicalSemiring B] [Algebra A B] [ContinuousSMul A B]
    [TopologicalSpace (B ⊗[A] M)] [IsModuleTopology B (B ⊗[A] M)] (h : ρ.IsOdd) :
    (ρ.baseChange B).IsOdd :=
  fun v hv ↦ (h v hv).baseChange B

/-- **Oddness of a lift in odd residue characteristic.** Over coefficients without zero divisors,
a representation is odd at `v` exactly when its extension of scalars to a ring `B` with `2 ≠ 0`
is, for instance its reduction to a residue field of characteristic other than `2`. -/
theorem isOddAt_baseChange_iff [NoZeroDivisors A] [TopologicalSpace A] [IsModuleTopology A M]
    (B : Type*) [CommRing B] [TopologicalSpace B] [IsTopologicalSemiring B] [Algebra A B]
    [ContinuousSMul A B] [TopologicalSpace (B ⊗[A] M)] [IsModuleTopology B (B ⊗[A] M)]
    (h2 : (2 : B) ≠ 0) : (ρ.baseChange B).IsOddAt v ↔ ρ.IsOddAt v := by
  refine ⟨fun h c hc ↦ ?_, IsOddAt.baseChange B⟩
  have hB := congrArg Units.val (h c hc)
  rw [coe_det_baseChange_apply, Units.val_neg, Units.val_one] at hB
  have hsq : (ρ.det c : A) * ρ.det c = 1 := by
    rw [← Units.val_mul, ← map_mul, hc.mul_self, map_one, Units.val_one]
  rcases mul_self_eq_one_iff.mp hsq with h1 | h1
  · rw [h1, map_one] at hB
    exact absurd hB (one_ne_neg_one_of_two_ne_zero h2)
  · exact Units.ext (by rw [h1, Units.val_neg, Units.val_one])

/-- **Odd lifts in odd residue characteristic.** Over coefficients without zero divisors, a
representation is odd exactly when its extension of scalars to a ring `B` with `2 ≠ 0` is, for
instance its reduction to a residue field of characteristic other than `2`. -/
theorem isOdd_baseChange_iff [NoZeroDivisors A] [TopologicalSpace A] [IsModuleTopology A M]
    (B : Type*) [CommRing B] [TopologicalSpace B] [IsTopologicalSemiring B] [Algebra A B]
    [ContinuousSMul A B] [TopologicalSpace (B ⊗[A] M)] [IsModuleTopology B (B ⊗[A] M)]
    (h2 : (2 : B) ≠ 0) : (ρ.baseChange B).IsOdd ↔ ρ.IsOdd :=
  forall₂_congr fun _ _ ↦ isOddAt_baseChange_iff B h2

/-- **Oddness of a lift in residue characteristic two.** Let `ρ` act on a free module of rank two
over coefficients without zero divisors, and let `B` be a ring with `2 = 0`, such as the residue
field of a `2`-adic coefficient ring. If the extension of scalars of `ρ` to `B` is nontrivial
at `v`, then `ρ` is odd at `v`. The converse fails: `diag(1, -1)` is odd and reduces to `1`
modulo `2`, so in residue characteristic two oddness is a condition on the lift and not on its
reduction. -/
theorem isOddAt_of_isNontrivialAt_baseChange [NoZeroDivisors A] [Module.Free A M]
    (hdim : finrank A M = 2) [TopologicalSpace A] [IsModuleTopology A M] (B : Type*) [CommRing B]
    [TopologicalSpace B] [IsTopologicalSemiring B] [Algebra A B] [ContinuousSMul A B]
    [TopologicalSpace (B ⊗[A] M)] [IsModuleTopology B (B ⊗[A] M)] (h2 : (2 : B) = 0)
    (h : (ρ.baseChange B).IsNontrivialAt v) : ρ.IsOddAt v := fun c hc ↦ by
  refine (isOddAt_iff_linearMap_det_eq_neg_one hc).mpr ?_ c hc
  nontriviality A
  let b := Module.finBasisOfFinrankEq A M hdim
  let bB := Algebra.TensorProduct.basis B b
  rw [← LinearMap.det_toMatrix b]
  refine Matrix.det_eq_neg_one_of_mul_self_eq_one_of_map_ne_one_fin_two ?_ (algebraMap A B) h2
    fun h1 ↦ h c hc ?_
  · rw [← LinearMap.toMatrix_mul, ← coe_toRepresentation, hc.map_mul_self, LinearMap.toMatrix_one]
  · rw [baseChange_apply, ← (LinearMap.toMatrix bB bB).injective.eq_iff,
      LinearMap.toMatrix_baseChange, h1, LinearMap.toMatrix_one]

/-- **A trivial representation is odd at no real place** when `2 ≠ 0` in the coefficients. -/
theorem not_isOddAt_trivial (hv : v.IsReal) (h2 : (2 : A) ≠ 0) :
    ¬(trivial (Field.absoluteGaloisGroup F) A M).IsOddAt v := fun h ↦ by
  obtain ⟨c, hc⟩ := exists_isComplexConjugation hv
  exact h.isNontrivialAt h2 c hc (LinearMap.ext (trivial_apply c))

/-- **In rank two, oddness is tracelessness of complex conjugation**: an involution of a free
module of rank two has determinant `-1` exactly when it is traceless. -/
theorem isOddAt_iff_trace_eq_zero [Nontrivial A] [Module.Free A M] (hdim : finrank A M = 2) :
    ρ.IsOddAt v ↔ ∀ c, IsComplexConjugation v c → LinearMap.trace A M (ρ c) = 0 := by
  refine forall₂_congr fun c hc ↦ ?_
  rw [← isOddAt_iff_det_eq_neg_one hc, isOddAt_iff_linearMap_det_eq_neg_one hc]
  exact LinearMap.det_eq_neg_one_iff_trace_eq_zero_of_mul_self_eq_one hdim
    (hc.map_mul_self ρ.toRepresentation)

open Polynomial in
/-- **In rank two, oddness is complex conjugation having characteristic polynomial `X ^ 2 - 1`**,
the form in which Khare and Wintenberger define oddness of a lift. -/
theorem isOddAt_iff_charpoly_eq_X_sq_sub_one [Module.Free A M] (hdim : finrank A M = 2) :
    ρ.IsOddAt v ↔ ∀ c, IsComplexConjugation v c → (ρ c).charpoly = X ^ 2 - 1 := by
  refine forall₂_congr fun c hc ↦ ?_
  rw [← isOddAt_iff_det_eq_neg_one hc, isOddAt_iff_linearMap_det_eq_neg_one hc]
  nontriviality A
  exact (LinearMap.charpoly_eq_X_sq_sub_one_iff_of_mul_self_eq_one hdim
    (hc.map_mul_self ρ.toRepresentation)).symm

/-- **`ℤ_ℓ ⊕ ℤ_ℓ(1)` is odd**: complex conjugation acts on it with determinant `χ_ℓ(c) = -1`. -/
theorem isOdd_trivial_prod_cyclotomicLine (ℓ : ℕ) [Fact ℓ.Prime] :
    ((trivial (Field.absoluteGaloisGroup F) ℤ_[ℓ] ℤ_[ℓ]).prod (cyclotomicLine ℓ F)).IsOdd :=
  fun _ _ c hc ↦ by
    simp [det_prod, det_trivial, hc.localCyclotomicCharacter_eq_neg_one ℓ]

end Odd

section Field

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [TopologicalSpace V]
  [FiniteDimensional k V] {ρ : ContinuousRep (Field.absoluteGaloisGroup F) k V}

/-- **Odd irreducible planes are absolutely irreducible** (Serre). Over a field of characteristic
other than `2`, an irreducible two-dimensional representation of `G_F` that is odd at a real place
is absolutely irreducible: complex conjugation acts by an involution of determinant `-1`, which
is not `± 1`. -/
theorem isAbsolutelyIrreducible_of_isOddAt (hdim : finrank k V = 2) (h2 : (2 : k) ≠ 0)
    (hirr : ρ.toRepresentation.IsIrreducible) (hv : v.IsReal) (hodd : ρ.IsOddAt v) :
    ρ.IsAbsolutelyIrreducible := by
  obtain ⟨c, hc⟩ := exists_isComplexConjugation hv
  have hdet : LinearMap.det (ρ c) = -1 := (isOddAt_iff_linearMap_det_eq_neg_one hc).mp hodd
  -- `ρ(c) ≠ 1` is nontriviality; the operator `-1` has determinant `(-1) ^ 2 = 1 ≠ -1`.
  refine isAbsolutelyIrreducible_toRepresentation_iff.mp
    (Representation.isAbsolutelyIrreducible_of_mul_self_eq_one_of_finrank_eq_two hirr hdim
      (hc.map_mul_self _) (by simpa only [coe_toRepresentation] using hodd.isNontrivialAt h2 c hc)
      fun h ↦ one_ne_neg_one_of_two_ne_zero h2 ?_)
  rw [coe_toRepresentation] at h
  rw [← hdet, h, ← neg_one_smul k (1 : Module.End k V), LinearMap.det_smul, hdim]
  simp

/-- **Nontrivial irreducible planes in characteristic two are absolutely irreducible.** Over a
field of characteristic `2`, an irreducible two-dimensional representation of `G_F` that is
nontrivial at a real place is absolutely irreducible: complex conjugation acts by an involution
other than `1 = -1`. -/
theorem isAbsolutelyIrreducible_of_isNontrivialAt (hdim : finrank k V = 2) (h2 : (2 : k) = 0)
    (hirr : ρ.toRepresentation.IsIrreducible) (hv : v.IsReal) (hnt : ρ.IsNontrivialAt v) :
    ρ.IsAbsolutelyIrreducible := by
  obtain ⟨c, hc⟩ := exists_isComplexConjugation hv
  have hc1 : ρ.toRepresentation c ≠ 1 := by
    rw [coe_toRepresentation]
    exact hnt c hc
  -- In characteristic two, `-1 = 1` in `End_k(V)`.
  have hneg : (-1 : Module.End k V) = 1 :=
    neg_eq_iff_add_eq_zero.mpr (one_add_one_eq_two.trans (two_eq_zero_of_algebra h2))
  exact isAbsolutelyIrreducible_toRepresentation_iff.mp
    (Representation.isAbsolutelyIrreducible_of_mul_self_eq_one_of_finrank_eq_two hirr hdim
      (hc.map_mul_self _) hc1 (by rwa [hneg]))

end Field

end TauCeti.ContinuousRep
