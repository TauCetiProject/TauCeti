/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Spin.MatchingVector
public import TauCeti.Algebra.TemperleyLieb.Spin.WeightZero
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import TauCeti.Algebra.Polynomial.Laurent.Regular
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# The Rumer–Teller–Weyl basis of the invariants of `SL₂` in tensor powers

Let `R` be a commutative ring. The invariants of the group scheme `SL₂` in the `k`-th tensor power
of `R²` are the vectors fixed by `SL₂(A)` for every commutative `R`-algebra `A`
(`TauCeti.TemperleyLieb.slInvariants`). The vectors of the planar matchings of `k` points are a
basis of this module (`TauCeti.TemperleyLieb.rumerTellerWeylBasis`). For `k` odd there is no
planar matching and no nonzero invariant.

Two matrices suffice. Let `A` be a commutative `R`-algebra that contains `R`, and let `α` be a unit
of `A` such that `α ^ j - 1` is not a zero divisor for the numbers `1 ≤ j ≤ k` of the parity of `k`.
If a vector over `R` is fixed by `!![1, 1; 0, 1]` and by `diag(α, α⁻¹)`, then it is a linear
combination over `R` of the vectors of the planar matchings
(`TauCeti.TemperleyLieb.mem_span_matchingVector_of_mulVec_eq`). For every `R` one can take
`A = R[T;T⁻¹]` and `α = T`. The coefficients solve a triangular system over `R` with units on the
diagonal, so they lie in `R` and not only in `A`.

## Main definitions

* `TauCeti.TemperleyLieb.slInvariants`: the invariants of the group scheme `SL₂`.
* `TauCeti.TemperleyLieb.rumerTellerWeylBasis`: their basis indexed by the planar matchings.

## Main results

* `TauCeti.TemperleyLieb.mem_span_matchingVector_of_mulVec_eq`: the criterion with two matrices.
* `TauCeti.TemperleyLieb.span_matchingVector_eq_slInvariants`: the vectors of the planar matchings
  span the invariants.
* `TauCeti.TemperleyLieb.finrank_slInvariants`: over a nonzero ring, the rank of the invariants in
  the tensor power of degree `2 * n` is the Catalan number `catalan n`.

## References

* G. Rumer, E. Teller and H. Weyl, *Eine für die Valenztheorie geeignete Basis der binären
  Vektorinvarianten*, Nachr. Ges. Wiss. Göttingen, Math.-Phys. Kl. (1932), 499–504.
* G. Kuperberg, *Spiders for rank 2 Lie algebras*, Comm. Math. Phys. 180 (1996), 109–151,
  Theorem 2.2.
-/

public section

open _root_.Module _root_.Matrix
open scoped LaurentPolynomial

namespace TauCeti.TemperleyLieb

universe u

private theorem det_diagonal_units {A : Type*} [CommRing A] (α : Aˣ) :
    (Matrix.diagonal fun b : Bool ↦ if b then ((α⁻¹ : Aˣ) : A) else α).det = 1 := by
  simp

/-- **A criterion for the span of the planar matchings.** Let `A` be a commutative algebra over a
commutative ring `R` with `R → A` injective, and let `α` be a unit of `A` such that `α ^ j - 1` is
not a zero divisor for the numbers `1 ≤ j ≤ k` of the parity of `k`. If a vector in the `k`-th
tensor power of `R²` is fixed over `A` by the matrices `!![1, 1; 0, 1]` and `diag(α, α⁻¹)`, then it
is a linear combination over `R` of the vectors of the planar matchings of `k` points. -/
theorem mem_span_matchingVector_of_mulVec_eq {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [FaithfulSMul R A] {k : ℕ} {w : (Fin k → Bool) → R} (α : Aˣ)
    (hα : ∀ j, 1 ≤ j → j ≤ k → Even (j + k) → (α : A) ^ j - 1 ∈ nonZeroDivisors A)
    (hu : (unipotent.kroneckerPower (Fin k)).mulVec (algebraMap R A ∘ w) = algebraMap R A ∘ w)
    (ht : ((Matrix.diagonal fun b ↦ if b then ((α⁻¹ : Aˣ) : A) else α).kroneckerPower
      (Fin k)).mulVec (algebraMap R A ∘ w) = algebraMap R A ∘ w) :
    w ∈ Submodule.span R (Set.range fun x : PlanarMatching k ↦ matchingVector 1 x.val) := by
  -- Subtract the combination of the vectors that agrees with `w` at the opening words.
  obtain ⟨c, hc⟩ :=
    (PlanarMatching.bijective_sum_mul_matchingVector_openingWord (R := R) (k := k) 1).surjective
    fun y ↦ w y.val.openingWord
  obtain ⟨v, hv⟩ : ∃ v, v = w - ∑ x : PlanarMatching k, c x • matchingVector 1 x.val := ⟨_, rfl⟩
  have hmap : algebraMap R A ∘ v = algebraMap R A ∘ w -
      ∑ x : PlanarMatching k, algebraMap R A (c x) • matchingVector 1 x.val := by
    funext s
    simp [hv, map_matchingVector, -algebraMap_smul]
  have hfix {g : Matrix Bool Bool A} (hg : g.det = 1)
      (hw : (g.kroneckerPower (Fin k)).mulVec (algebraMap R A ∘ w) = algebraMap R A ∘ w) :
      (g.kroneckerPower (Fin k)).mulVec (algebraMap R A ∘ v) = algebraMap R A ∘ v := by
    simp only [hmap, Matrix.mulVec_sub, Matrix.mulVec_sum, Matrix.mulVec_smul, hw,
      Matrix.kroneckerPower_mulVec_matchingVector_of_det_eq_one hg]
  have hzero : algebraMap R A ∘ v = 0 := by
    refine eq_zero_of_mulVec_eq_of_forall_dyckWord α hα (hfix det_unipotent hu)
      (hfix (det_diagonal_units α) ht) fun y s hs ↦ ?_
    obtain ⟨x, rfl⟩ := PlanarMatching.exists_openingWord_eq_iff.2 ⟨y, hs.symm⟩
    have hx : ∑ z, c z * matchingVector 1 z.val x.val.openingWord = w x.val.openingWord :=
      congrFun hc x
    simp [hv, hx]
  have hv0 : v = 0 := funext fun s ↦
    FaithfulSMul.algebraMap_injective R A ((congrFun hzero s).trans (map_zero _).symm)
  rw [sub_eq_zero.1 (hv.symm.trans hv0)]
  exact Submodule.sum_mem _ fun x _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self x))

variable (R : Type u) [CommRing R] (k : ℕ)

/-- The vectors over `R` that are fixed by a matrix over an `R`-algebra `A`. -/
private def fixedVectors {A : Type*} [CommRing A] [Algebra R A] (g : Matrix Bool Bool A) :
    Submodule R ((Fin k → Bool) → R) :=
  LinearMap.eqLocus
    ((g.kroneckerPower (Fin k)).mulVecLin.restrictScalars R ∘ₗ
      (Algebra.linearMap R A).compLeft (Fin k → Bool))
    ((Algebra.linearMap R A).compLeft (Fin k → Bool))

variable {R k} in
private theorem mem_fixedVectors_iff {A : Type*} [CommRing A] [Algebra R A]
    {g : Matrix Bool Bool A} {w : (Fin k → Bool) → R} : w ∈ fixedVectors R k g ↔
      (g.kroneckerPower (Fin k)).mulVec (algebraMap R A ∘ w) = algebraMap R A ∘ w := by
  have h : (Algebra.linearMap R A).compLeft (Fin k → Bool) w = algebraMap R A ∘ w :=
    funext fun s ↦ by simp
  rw [fixedVectors, LinearMap.mem_eqLocus, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    Matrix.mulVecLin_apply, h]

/-- **The invariants of the group scheme `SL₂`** in the `k`-th tensor power of `R²`: the vectors
that are fixed by `SL₂(A)` after extension of scalars to `A`, for every commutative
`R`-algebra `A`. The algebras `A` are in the universe of `R`; by
`TauCeti.TemperleyLieb.kroneckerPower_mulVec_of_mem_slInvariants` the invariants are then fixed by
`SL₂(A)` for the algebras in every universe. -/
def slInvariants : Submodule R ((Fin k → Bool) → R) :=
  ⨅ (A : Type u) (_ : CommRing A) (_ : Algebra R A) (g : Matrix.SpecialLinearGroup Bool A),
    fixedVectors R k (g : Matrix Bool Bool A)

variable {R k}

/-- A vector is an invariant of the group scheme `SL₂` if and only if it is fixed by `SL₂(A)` for
every commutative `R`-algebra `A` in the universe of `R`. -/
theorem mem_slInvariants_iff {w : (Fin k → Bool) → R} : w ∈ slInvariants R k ↔
    ∀ (A : Type u) [CommRing A] [Algebra R A] (g : Matrix.SpecialLinearGroup Bool A),
      ((g : Matrix Bool Bool A).kroneckerPower (Fin k)).mulVec (algebraMap R A ∘ w) =
        algebraMap R A ∘ w := by
  simp only [slInvariants, Submodule.mem_iInf, mem_fixedVectors_iff]

private theorem matchingVector_mem_fixedVectors {A : Type*} [CommRing A] [Algebra R A]
    (g : Matrix.SpecialLinearGroup Bool A) (D : PerfectMatching (Fin k)) :
    matchingVector (1 : Rˣ) D ∈ fixedVectors R k (g : Matrix Bool Bool A) := by
  have h : algebraMap R A ∘ matchingVector (1 : Rˣ) D = matchingVector (1 : Aˣ) D := by
    funext s
    rw [Function.comp_apply, map_matchingVector, map_one]
  rw [mem_fixedVectors_iff, h, Matrix.kroneckerPower_mulVec_matchingVector_of_det_eq_one g.det_coe]

/-- The vector at `q = 1` of a perfect matching, planar or not, is an invariant of the group scheme
`SL₂`. -/
theorem matchingVector_mem_slInvariants (D : PerfectMatching (Fin k)) :
    matchingVector (1 : Rˣ) D ∈ slInvariants R k := by
  simp only [slInvariants, Submodule.mem_iInf]
  exact fun A _ _ g ↦ matchingVector_mem_fixedVectors g D

/-- The vectors at `q = 1` of the planar matchings span the invariants of the group scheme
`SL₂`. -/
theorem span_matchingVector_eq_slInvariants :
    Submodule.span R (Set.range fun x : PlanarMatching k ↦ matchingVector (1 : Rˣ) x.val) =
      slInvariants R k := by
  refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun x ↦
    matchingVector_mem_slInvariants x.val)) fun w hw ↦ ?_
  have hw := mem_slInvariants_iff.1 hw R[T;T⁻¹]
  exact mem_span_matchingVector_of_mulVec_eq (LaurentPolynomial.genericUnit R)
    (fun j hj _ _ ↦ isRegular_iff_mem_nonZeroDivisors.1 <|
      LaurentPolynomial.isRegular_genericUnit_pow_sub_one (Nat.one_le_iff_ne_zero.1 hj))
    (hw ⟨unipotent, det_unipotent⟩)
    (hw ⟨_, det_diagonal_units (LaurentPolynomial.genericUnit R)⟩)

/-- The invariants of the group scheme `SL₂` are fixed by `SL₂(A)` for every commutative
`R`-algebra `A`, in any universe. -/
theorem kroneckerPower_mulVec_of_mem_slInvariants {w : (Fin k → Bool) → R}
    (hw : w ∈ slInvariants R k) {A : Type*} [CommRing A] [Algebra R A]
    (g : Matrix.SpecialLinearGroup Bool A) :
    ((g : Matrix Bool Bool A).kroneckerPower (Fin k)).mulVec (algebraMap R A ∘ w) =
      algebraMap R A ∘ w := by
  have h : slInvariants R k ≤ fixedVectors R k (g : Matrix Bool Bool A) := by
    rw [← span_matchingVector_eq_slInvariants, Submodule.span_le, Set.range_subset_iff]
    exact fun x ↦ matchingVector_mem_fixedVectors g x.val
  exact mem_fixedVectors_iff.1 (h hw)

variable (R k)

/-- **The Rumer–Teller–Weyl basis.** Over every commutative ring, the vectors at `q = 1` of the
planar matchings of `k` points are a basis of the invariants of the group scheme `SL₂` in the `k`-th
tensor power of the plane. -/
noncomputable def rumerTellerWeylBasis : Basis (PlanarMatching k) R (slInvariants R k) :=
  (Basis.span (PlanarMatching.linearIndependent_matchingVector (R := R) (k := k) 1)).map
    (LinearEquiv.ofEq _ _ span_matchingVector_eq_slInvariants)

/-- The members of the Rumer–Teller–Weyl basis are the vectors of the planar matchings. -/
@[simp]
theorem coe_rumerTellerWeylBasis (x : PlanarMatching k) :
    (rumerTellerWeylBasis R k x : (Fin k → Bool) → R) = matchingVector 1 x.val := by
  rw [rumerTellerWeylBasis, Basis.map_apply, LinearEquiv.coe_ofEq_apply, Basis.span_apply]

/-- The invariants of the group scheme `SL₂` in a tensor power of odd degree are zero. -/
theorem slInvariants_eq_bot_of_not_even {k : ℕ} (hk : ¬ Even k) : slInvariants R k = ⊥ := by
  have := PlanarMatching.isEmpty_of_not_even hk
  rw [← span_matchingVector_eq_slInvariants, Set.range_eq_empty, Submodule.span_empty]

/-- Over a nonzero commutative ring, the invariants of the group scheme `SL₂` in the tensor power of
degree `2 * n` have rank `catalan n`. -/
theorem finrank_slInvariants [Nontrivial R] (n : ℕ) :
    finrank R (slInvariants R (2 * n)) = catalan n := by
  rw [finrank_eq_nat_card_basis (rumerTellerWeylBasis R (2 * n)),
    PlanarMatching.card_planarMatching]

end TauCeti.TemperleyLieb
