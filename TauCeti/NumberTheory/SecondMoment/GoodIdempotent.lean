/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.SecondMoment.GoodTuple
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Hyperplane

/-!
# The good idempotent

Let `k_w`, for `w` in a finite set `ι`, be finite fields grouped by a map `π : ι → J` (typically `ι`
indexes places of a number field and `π` sends each place to the prime below it), let `n` be a
finite type with `r` elements and let `M : ℕ`. A tuple `c = (c_w)` of polynomials of degree `r` is
*good* if for every place `w` the `c_v` with `π v = π w` form a good tuple
(`TauCeti.SecondMoment.IsGoodTuple M`: all are labels allowed for `M` and one is primitive). The
*good idempotent* `e₀` is the sum of the tuple elements `⊗_w e_{c_w}`
(`TauCeti.HallAlgebra.tupleIdempotent`) in `ℂ[∏_w GL n (k_w)]` over the finitely many good tuples.

The element `e₀` is central for every choice of characters `T w : MulChar (K w) ℂ`. When each
`K w` is algebraically closed and each `T w` is injective on the relevant roots of unity, the tuple
elements are orthogonal idempotents, so `e₀` is idempotent; under the same hypotheses at one place
`w`, a pure tensor whose factor at `w` is a hyperplane character sum `∑_h χ⁻¹(det h) h` with
`χ ^ M = 1` kills `e₀`, since the label `c_w` of a good tuple is allowed for `M`.

## Main definitions

* `TauCeti.SecondMoment.goodIdempotent`: the good idempotent `e₀ ∈ ℂ[∏_w GL n (k_w)]`.

## Main results

* `TauCeti.SecondMoment.finite_setOf_natDegree_eq_and_forall_isGoodTuple_fiber`: there are only
  finitely many good tuples of degree `r`.
* `TauCeti.SecondMoment.goodIdempotent_mem_center`: `e₀` is central.
* `TauCeti.SecondMoment.isIdempotentElem_goodIdempotent`: `e₀` is idempotent.
* `TauCeti.SecondMoment.tupleIdempotent_mul_goodIdempotent`,
  `TauCeti.SecondMoment.goodIdempotent_mul_tupleIdempotent`: `e₀` absorbs the tuple element of a
  good tuple; so the range of that element in a representation lies in the range of `e₀`
  (`TauCeti.SecondMoment.range_tupleIdempotent_le_range_goodIdempotent`).
* `TauCeti.SecondMoment.piTensor_mul_goodIdempotent_eq_zero`: a pure tensor with a hyperplane
  character sum, `χ ^ M = 1`, as one factor multiplies `e₀` to zero.

## References

* Adapted from `src/New/UpperBound/Objects/LabelsAndIndexTypes.lean` (`New.IsPrimitivePolynomial`,
  `New.goodTuples`, `New.Data.goodTupleFamilies`, `New.Data.e₀`, `New.Data.isCentralProj_e₀`,
  `New.Data.hyperplaneSum_mul_e₀`) in grh-lean
  (https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic PBC).
* `TauCeti.SecondMoment.tupleIdempotent_mul_goodIdempotent`,
  `TauCeti.SecondMoment.goodIdempotent_mul_tupleIdempotent` and
  `TauCeti.SecondMoment.range_tupleIdempotent_le_range_goodIdempotent` are adapted from
  `New.Data.range_tupleIdem_le` in `src/New/Determinant/Chain/NormOfChain.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
  which descends from grh-lean.
-/

public section

open Polynomial TauCeti.HallAlgebra TauCeti.Matrix.GeneralLinearGroup

namespace TauCeti.SecondMoment

variable {ι J : Type*} {k K : ι → Type*} [∀ w, Field (k w)] [∀ w, Finite (k w)]

variable [Finite ι] in
/-- There are only finitely many tuples `c` of degree `r` such that, for every `w`, the `c v` with
`π v = π w` form a good tuple for `M`. -/
theorem finite_setOf_natDegree_eq_and_forall_isGoodTuple_fiber (π : ι → J) (M r : ℕ) :
    {c : ∀ w, (k w)[X] | (∀ w, (c w).natDegree = r) ∧
      ∀ w, IsGoodTuple M fun v : {v // π v = π w} ↦ c v}.Finite :=
  (Set.Finite.pi' fun w ↦ finite_setOf_monic_natDegree_eq (k w) r).subset fun _ hc w ↦
    ⟨((isGoodTuple_iff.mp (hc.2 w)).1 ⟨w, rfl⟩).monic, hc.1 w⟩

variable [Fintype ι] [∀ w, Field (K w)] [∀ w, Algebra (k w) (K w)]

/-- The *good idempotent* `e₀ = ∑_c ⊗_w e_{c_w}` in `ℂ[∏_w GL n (k w)]`: the sum of
`tupleIdempotent T n c` over the tuples `c` of degree `|n|` such that, for every `w`, the `c v`
with `π v = π w` form a good tuple for `M` (all allowed for `M`, one primitive). It is idempotent
under the hypotheses of `TauCeti.HallAlgebra.orthogonalIdempotents_tupleIdempotent`. -/
noncomputable def goodIdempotent (T : ∀ w, MulChar (K w) ℂ) (n : Type*) [Fintype n]
    [DecidableEq n] (π : ι → J) (M : ℕ) : MonoidAlgebra ℂ (∀ w, GL n (k w)) :=
  ∑ c ∈ (finite_setOf_natDegree_eq_and_forall_isGoodTuple_fiber π M (Fintype.card n)).toFinset,
    tupleIdempotent T n c

/-- Unfolding lemma for `goodIdempotent`. -/
theorem goodIdempotent_def (T : ∀ w, MulChar (K w) ℂ) (n : Type*) [Fintype n] [DecidableEq n]
    (π : ι → J) (M : ℕ) :
    goodIdempotent (k := k) T n π M =
      ∑ c ∈ (finite_setOf_natDegree_eq_and_forall_isGoodTuple_fiber π M (Fintype.card n)).toFinset,
        tupleIdempotent T n c :=
  (rfl)

/-- The good idempotent lies in the center of `ℂ[∏_w GL n (k w)]`. -/
theorem goodIdempotent_mem_center (T : ∀ w, MulChar (K w) ℂ) (n : Type*) [Fintype n]
    [DecidableEq n] (π : ι → J) (M : ℕ) :
    goodIdempotent T n π M ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (∀ w, GL n (k w))) :=
  Subalgebra.sum_mem _ fun c _ ↦ tupleIdempotent_mem_center T n c

/-- When every `K w` is algebraically closed, scaling any coefficient of the good idempotent by
the order of `∏_w GL n (k w)` yields an algebraic integer, with no idempotence hypothesis:
`goodIdempotent` is a finite sum of tensor products of `labelIdempotent`s, whose scaled
coefficients are products of label virtual-character values
(`MulChar.isIntegral_card_mul_labelIdempotent_coeff`). -/
theorem isIntegral_card_mul_goodIdempotent_coeff [∀ w, IsAlgClosed (K w)] (T : ∀ w, MulChar (K w) ℂ)
    (n : Type*) [Fintype n] [DecidableEq n] (π : ι → J) (M : ℕ) (g : ∀ w, GL n (k w)) :
    IsIntegral ℤ
      ((Nat.card (∀ w, GL n (k w)) : ℂ) * (goodIdempotent (k := k) T n π M).coeff g) := by
  rw [goodIdempotent_def, MonoidAlgebra.coeff_sum, _root_.sum_apply, Finset.mul_sum]
  refine IsIntegral.sum _ fun c _ ↦ ?_
  rw [coeff_tupleIdempotent, Nat.card_pi, Nat.cast_prod, ← Finset.prod_mul_distrib]
  exact IsIntegral.prod _ fun w _ ↦ (T w).isIntegral_card_mul_labelIdempotent_coeff n (c w) (g w)

/-- When each `K w` is algebraically closed and each `T w` is injective on the
`(|k w| ^ deg P - 1)`-th roots of unity for irreducible `P` of degree at most `|n|`, the good
idempotent is idempotent. -/
theorem isIdempotentElem_goodIdempotent [∀ w, IsAlgClosed (K w)] (T : ∀ w, MulChar (K w) ℂ)
    {n : Type*} [Fintype n] [DecidableEq n]
    (hT : ∀ w (P : (k w)[X]), Irreducible P → P.natDegree ≤ Fintype.card n →
      Set.InjOn (T w) {x | x ^ (Nat.card (k w) ^ P.natDegree - 1) = 1}) (π : ι → J) (M : ℕ) :
    IsIdempotentElem (goodIdempotent (k := k) T n π M) :=
  (orthogonalIdempotents_tupleIdempotent T hT).isIdempotentElem_sum

/-- **Hyperplane sums kill the good idempotent.** Let `K w` be algebraically closed and let `T w`
be injective on the `(|k w| ^ deg P - 1)`-th roots of unity for irreducible `P ∈ (k w)[X]` of
degree at most `|n|`, at one place `w`. If the factor `x w` of a pure tensor `⊗_v x v` is the sum
of `χ⁻¹ (det h) h` over `h ∈ hyperplaneFixingSubgroup l` (the invertible `1 + u lᵀ`), with `l ≠ 0`
and `χ ^ M = 1`, then `(⊗_v x v) * e₀ = 0`. -/
theorem piTensor_mul_goodIdempotent_eq_zero (T : ∀ w, MulChar (K w) ℂ) {n : Type*} [Fintype n]
    [DecidableEq n] {w : ι} [IsAlgClosed (K w)]
    (hT : ∀ P : (k w)[X], Irreducible P → P.natDegree ≤ Fintype.card n →
      Set.InjOn (T w) {x | x ^ (Nat.card (k w) ^ P.natDegree - 1) = 1})
    (π : ι → J) {M : ℕ} {χ : MulChar (k w) ℂ} (hχ : χ ^ M = 1) {l : n → k w} (hl : l ≠ 0)
    [Fintype (hyperplaneFixingSubgroup l)] {x : ∀ v, MonoidAlgebra ℂ (GL n (k v))}
    (hx : x w = subgroupCharSum ((χ⁻¹ : MulChar (k w) ℂ).toMonoidHom.comp
        ((Units.coeHom (k w)).comp _root_.Matrix.GeneralLinearGroup.det))
        (hyperplaneFixingSubgroup l)) :
    MonoidAlgebra.piTensor x * goodIdempotent T n π M = 0 := by
  rw [goodIdempotent_def, Finset.mul_sum]
  refine Finset.sum_eq_zero fun c hc ↦ piTensor_mul_tupleIdempotent_eq_zero T hT ?_ hχ hl hx
  exact (isAllowedLabel_iff.mp
    ((isGoodTuple_iff.mp (((Set.Finite.mem_toFinset _).mp hc).2 w)).1 ⟨w, rfl⟩)).2

/-- **The good idempotent absorbs good tuple idempotents.** Let each `K w` be algebraically closed
and each `T w` injective on the `(|k w| ^ deg P - 1)`-th roots of unity for irreducible `P` of
degree at most `|n|`. If, for every `w`, the `c v` with `π v = π w` form a good tuple for `M`,
then `e_c * e₀ = e_c`, where `e_c = ⊗_w e_{c_w}` is the tuple idempotent of `c`. -/
theorem tupleIdempotent_mul_goodIdempotent [∀ w, IsAlgClosed (K w)] (T : ∀ w, MulChar (K w) ℂ)
    {n : Type*} [Fintype n] [DecidableEq n]
    (hT : ∀ w (P : (k w)[X]), Irreducible P → P.natDegree ≤ Fintype.card n →
      Set.InjOn (T w) {x | x ^ (Nat.card (k w) ^ P.natDegree - 1) = 1})
    {π : ι → J} {M : ℕ} {c : ∀ w, (k w)[X]}
    (hc : ∀ w, IsGoodTuple M fun v : {v // π v = π w} ↦ c v) :
    tupleIdempotent T n c * goodIdempotent T n π M = tupleIdempotent T n c := by
  by_cases hdeg : ∀ w, (c w).natDegree = Fintype.card n
  · rw [goodIdempotent_def]
    exact (orthogonalIdempotents_tupleIdempotent T hT).mul_sum_of_mem
      ((Set.Finite.mem_toFinset _).mpr ⟨hdeg, hc⟩)
  -- A factor of wrong degree vanishes, and with it the tuple idempotent.
  obtain ⟨w, hw⟩ := not_forall.mp hdeg
  have h0 : tupleIdempotent T n c = 0 := by
    simpa [tupleIdempotent_def] using MonoidAlgebra.piTensor_mul_eq_zero
      (x := fun v ↦ labelIdempotent (T v) n (c v)) (y := 1) w
      (by simp [labelIdempotent_eq_zero_of_natDegree_ne (T w) hw])
  rw [h0, zero_mul]

/-- The good idempotent absorbs good tuple idempotents from the left as well, being central:
`e₀ * e_c = e_c` under the hypotheses of `tupleIdempotent_mul_goodIdempotent`. -/
theorem goodIdempotent_mul_tupleIdempotent [∀ w, IsAlgClosed (K w)] (T : ∀ w, MulChar (K w) ℂ)
    {n : Type*} [Fintype n] [DecidableEq n]
    (hT : ∀ w (P : (k w)[X]), Irreducible P → P.natDegree ≤ Fintype.card n →
      Set.InjOn (T w) {x | x ^ (Nat.card (k w) ^ P.natDegree - 1) = 1})
    {π : ι → J} {M : ℕ} {c : ∀ w, (k w)[X]}
    (hc : ∀ w, IsGoodTuple M fun v : {v // π v = π w} ↦ c v) :
    goodIdempotent T n π M * tupleIdempotent T n c = tupleIdempotent T n c := by
  rw [← Subalgebra.mem_center_iff.mp (goodIdempotent_mem_center T n π M),
    tupleIdempotent_mul_goodIdempotent T hT hc]

/-- Under the hypotheses of `goodIdempotent_mul_tupleIdempotent`, any multiplicative map `f` from
`ℂ[∏_w GL n (k w)]` to the endomorphisms of a module sends the tuple idempotent `e_c` of a good
tuple `c` to an endomorphism whose range lies in the range of `f e₀`. -/
theorem range_tupleIdempotent_le_range_goodIdempotent [∀ w, IsAlgClosed (K w)]
    (T : ∀ w, MulChar (K w) ℂ) {n : Type*} [Fintype n] [DecidableEq n]
    (hT : ∀ w (P : (k w)[X]), Irreducible P → P.natDegree ≤ Fintype.card n →
      Set.InjOn (T w) {x | x ^ (Nat.card (k w) ^ P.natDegree - 1) = 1})
    {π : ι → J} {M : ℕ} {c : ∀ w, (k w)[X]}
    (hc : ∀ w, IsGoodTuple M fun v : {v // π v = π w} ↦ c v)
    {R U F : Type*} [Semiring R] [AddCommMonoid U] [Module R U]
    [FunLike F (MonoidAlgebra ℂ (∀ w, GL n (k w))) (Module.End R U)]
    [MulHomClass F (MonoidAlgebra ℂ (∀ w, GL n (k w))) (Module.End R U)] (f : F) :
    LinearMap.range (f (tupleIdempotent T n c)) ≤
      LinearMap.range (f (goodIdempotent T n π M)) := by
  rw [← goodIdempotent_mul_tupleIdempotent T hT hc, map_mul, Module.End.mul_eq_comp]
  exact LinearMap.range_comp_le_range _ _

end TauCeti.SecondMoment
