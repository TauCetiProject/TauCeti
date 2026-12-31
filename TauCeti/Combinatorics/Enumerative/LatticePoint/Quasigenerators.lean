/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.StdBasis
public import TauCeti.Combinatorics.Enumerative.LatticePoint.Parallelepiped

/-!
# Quasigenerators of a simplicial monoid

A family `α` of vectors of natural numbers is a family of *quasigenerators* of a set
`F ⊆ (ι → ℕ)` when the `αₖ` are linearly independent
over `ℚ` and `F` is the simplicial monoid `M(α)` of the family.
Linear independence makes `M(α)` the set of lattice points of the simplicial
cone spanned by the `αₖ`, so a family of quasigenerators is a choice of one nonzero lattice point
on each ray of that cone, up to the positive rational rescaling that replaces a lattice point by
another lattice point of the same ray.

The main result is that this choice is unique up to reindexing and positive rational rescaling:
any two families of quasigenerators of the same set have the same cardinality, and after a
bijection of the index types each member of one family is a positive rational multiple of the
corresponding member of the other. Consequently the interior `M⁺(α)` depends only on `F`, and not
on the chosen family of quasigenerators.

## Main definitions

* `TauCeti.IsQuasigenerators F α`: `α` is a family of quasigenerators of `F`.

## Main results

* `TauCeti.IsQuasigenerators.exists_unique_pos_smul`: each quasigenerator is a positive rational
  multiple of a unique quasigenerator of any other family of quasigenerators of the same set.
* `TauCeti.IsQuasigenerators.exists_equiv_pos_smul`: quasigenerators are unique up to reindexing
  and positive rational rescaling.
* `TauCeti.IsQuasigenerators.simplicialInterior_eq`: the interior of a simplicial monoid depends
  only on the monoid.
* `TauCeti.isQuasigenerators_univ_single`: the unit vectors are quasigenerators of `ℕ^ι`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, 2nd ed., Cambridge University Press, 2012,
  §4.5.
-/

public section

open Finset

namespace TauCeti

variable {ι κ κ' : Type*} {F : Set (ι → ℕ)}
variable {α : κ → ι → ℕ} {β : κ' → ι → ℕ}

/-- The family `α : κ → ι → ℕ`, indexed by `κ`, is a family of *quasigenerators* of the set
`F ⊆ (ι → ℕ)` of vectors of natural numbers if the members of `α` are linearly independent over
`ℚ` and `F` is the simplicial monoid of `α`. The definition itself does not require `κ` to be
finite; the uniqueness results below assume finite index types. -/
structure IsQuasigenerators (F : Set (ι → ℕ)) (α : κ → ι → ℕ) : Prop where
  /-- The quasigenerators `α k`, viewed as vectors with rational coordinates, are linearly
  independent over `ℚ`. -/
  linearIndependent : LinearIndependent ℚ fun k i => (α k i : ℚ)
  /-- The set `F` of which `α` is a family of quasigenerators is the simplicial monoid of `α`. -/
  eq_coe : F = simplicialMonoid α

/-- A family is a family of quasigenerators of `F` if and only if it is linearly independent over
`ℚ` and `F` is its simplicial monoid. -/
theorem isQuasigenerators_iff :
    IsQuasigenerators F α ↔
      LinearIndependent ℚ (fun k i => (α k i : ℚ)) ∧ F = simplicialMonoid α :=
  ⟨fun h => ⟨h.linearIndependent, h.eq_coe⟩, fun h => ⟨h.1, h.2⟩⟩

/-- Unfolding of `IsQuasigenerators`: `α` is a family of quasigenerators of `F` if and only if
`α` is linearly independent over `ℚ` and `F` is the simplicial monoid of `α`. -/
theorem IsQuasigenerators_def :
    IsQuasigenerators F α ↔
      LinearIndependent ℚ (fun k i => (α k i : ℚ)) ∧ F = simplicialMonoid α :=
  isQuasigenerators_iff

/-- A linearly independent family is a family of quasigenerators of its simplicial monoid. -/
theorem isQuasigenerators_simplicialMonoid
    (hα : LinearIndependent ℚ fun k i => (α k i : ℚ)) :
    IsQuasigenerators (simplicialMonoid α : Set (ι → ℕ)) α :=
  ⟨hα, rfl⟩

namespace IsQuasigenerators

/-- If `α` is a family of quasigenerators of `F`, then its member `α k` is nonzero for every
index `k`. -/
theorem ne_zero (hα : IsQuasigenerators F α) (k : κ) : α k ≠ 0 := by
  intro h
  exact hα.linearIndependent.ne_zero k (funext fun i => by simp [h])

/-- If `α` is a family of quasigenerators of `F`, then its member `α k` belongs to `F` for every
index `k`. -/
theorem apply_mem (hα : IsQuasigenerators F α) (k : κ) : α k ∈ F := by
  rw [hα.eq_coe]
  exact apply_mem_simplicialMonoid α k

end IsQuasigenerators

/-! ### Rational combinations and spans -/

variable [Finite κ] [Finite κ']

/-- The rational span of one family of quasigenerators is contained in the span of any other
family of quasigenerators of the same set. -/
private theorem span_le_span_of_isQuasigenerators
    (hα : IsQuasigenerators F α) (hβ : IsQuasigenerators F β) :
    Submodule.span ℚ (Set.range fun k i => (α k i : ℚ)) ≤
      Submodule.span ℚ (Set.range fun j i => (β j i : ℚ)) := by
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite κ'
  refine Submodule.span_le.2 ?_
  rintro _ ⟨k, rfl⟩
  have hmem : α k ∈ simplicialMonoid β := by
    rw [← SetLike.mem_coe, ← hβ.eq_coe]
    exact hα.apply_mem k
  have hrat : α k ∈ ratCombinations (Set.Ici (0 : ℚ)) β := by
    rwa [← coe_simplicialMonoid]
  obtain ⟨b, -, hb⟩ := mem_ratCombinations.1 hrat
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨b, funext fun i => ?_⟩
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using (hb i).symm

/-- The rational span of a family of quasigenerators depends only on the set. -/
theorem IsQuasigenerators.span_eq (hα : IsQuasigenerators F α) (hβ : IsQuasigenerators F β) :
    Submodule.span ℚ (Set.range fun k i => (α k i : ℚ)) =
      Submodule.span ℚ (Set.range fun j i => (β j i : ℚ)) :=
  le_antisymm (span_le_span_of_isQuasigenerators hα hβ) (span_le_span_of_isQuasigenerators hβ hα)

/-- Two families of quasigenerators of the same set have the same cardinality. -/
theorem IsQuasigenerators.card_eq (hα : IsQuasigenerators F α) (hβ : IsQuasigenerators F β) :
    Nat.card κ = Nat.card κ' := by
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite κ'
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← finrank_span_eq_card hα.linearIndependent,
    ← finrank_span_eq_card hβ.linearIndependent, hα.span_eq hβ]

/-! ### Each quasigenerator lies on a unique ray of the other family -/

omit [Finite κ] [Finite κ'] in
/-- If a combination of a linearly independent family equals one member of the family, then the
coefficient of that member is `1` and every other coefficient vanishes. -/
private theorem coeff_eq_ite_of_linearIndependent [Fintype κ]
    (hα : LinearIndependent ℚ fun k i => (α k i : ℚ)) {k : κ} {c : κ → ℚ}
    (h : ∀ i, (α k i : ℚ) = ∑ m, c m * α m i) : c k = 1 ∧ ∀ m, m ≠ k → c m = 0 := by
  classical
  have hc : c = Pi.single k 1 := by
    refine hα.fintypeLinearCombination_injective ?_
    ext i
    simp only [Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← h i]
    simp [Pi.single_apply]
  simp [hc]

omit [Finite κ] [Finite κ'] in
/-- Substituting nonnegative combinations of two families of quasigenerators recovers each
quasigenerator as a combination of itself with coefficient `1`. -/
private theorem exists_coeff_subst [Fintype κ] [Fintype κ']
    (hα : IsQuasigenerators F α) (hβ : IsQuasigenerators F β) (k : κ) :
    ∃ A : κ' → ℚ, ∃ B : κ' → κ → ℚ,
      (∀ j, 0 ≤ A j) ∧ (∀ j m, 0 ≤ B j m) ∧
        (∀ i, (α k i : ℚ) = ∑ j, A j * β j i) ∧
          (∀ j i, (β j i : ℚ) = ∑ m, B j m * α m i) ∧
            (∑ j, A j * B j k = 1) ∧ ∀ m, m ≠ k → ∑ j, A j * B j m = 0 := by
  have hαmem : α k ∈ simplicialMonoid β := by
    rw [← SetLike.mem_coe, ← hβ.eq_coe]
    exact hα.apply_mem k
  have hrat : α k ∈ ratCombinations (Set.Ici (0 : ℚ)) β := by
    rwa [← coe_simplicialMonoid]
  obtain ⟨A, hA, hAeq⟩ := mem_ratCombinations.1 hrat
  have hB (j : κ') :
      ∃ B : κ → ℚ, (∀ m, 0 ≤ B m) ∧ ∀ i, (β j i : ℚ) = ∑ m, B m * α m i := by
    have hmem : β j ∈ simplicialMonoid α := by
      rw [← SetLike.mem_coe, ← hα.eq_coe]
      exact hβ.apply_mem j
    have hrat : β j ∈ ratCombinations (Set.Ici (0 : ℚ)) α := by
      rwa [← coe_simplicialMonoid]
    exact mem_ratCombinations.1 hrat
  choose B hBnn hBeq using hB
  have hsubst (i : ι) : (α k i : ℚ) = ∑ m, (∑ j, A j * B j m) * α m i := by
    calc
      (α k i : ℚ) = ∑ j, A j * β j i := hAeq i
      _ = ∑ j, A j * ∑ m, B j m * α m i := by simp_rw [hBeq]
      _ = ∑ j, ∑ m, A j * (B j m * α m i) := by simp_rw [mul_sum]
      _ = ∑ m, ∑ j, A j * B j m * α m i := by
        rw [sum_comm]
        simp_rw [mul_assoc]
      _ = ∑ m, (∑ j, A j * B j m) * α m i := by simp_rw [sum_mul]
  obtain ⟨hdiag, hoff⟩ := coeff_eq_ite_of_linearIndependent hα.linearIndependent hsubst
  exact ⟨A, B, hA, hBnn, hAeq, hBeq, hdiag, hoff⟩

/-- Each quasigenerator is a positive rational multiple of some member of any other family of
quasigenerators of the same set. -/
private theorem exists_pos_smul
    (hα : IsQuasigenerators F α) (hβ : IsQuasigenerators F β) (k : κ) :
    ∃ j, ∃ q : ℚ, 0 < q ∧ (∀ i, (α k i : ℚ) = q * β j i) ∧
      ∀ i, (β j i : ℚ) = q⁻¹ * α k i := by
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite κ'
  obtain ⟨A, B, hA, hBnn, -, hBeq, hdiag, hoff⟩ := exists_coeff_subst hα hβ k
  obtain ⟨j, hj⟩ : ∃ j, 0 < A j := by
    by_contra hnone
    push Not at hnone
    have hsum0 : ∑ j, A j * B j k = 0 :=
      sum_eq_zero fun j _ => by
        have : A j = 0 := le_antisymm (hnone j) (hA j)
        simp [this]
    simp [hsum0] at hdiag
  have hBj (j : κ') (hAj : 0 < A j) (m : κ) (hm : m ≠ k) : B j m = 0 := by
    have hzero := hoff m hm
    have hterm : A j * B j m = 0 := by
      refine le_antisymm ?_ (mul_nonneg (hA j) (hBnn j m))
      have := single_le_sum (fun t _ => mul_nonneg (hA t) (hBnn t m)) (mem_univ j)
      rwa [hzero] at this
    exact (mul_eq_zero.1 hterm).resolve_left hAj.ne'
  have hBjk : 0 < B j k := by
    refine (hBnn j k).lt_of_ne ?_
    intro h0
    have hβ0 : (fun i => (β j i : ℚ)) = 0 := by
      ext i
      rw [hBeq j i]
      refine sum_eq_zero fun m _ => ?_
      by_cases hm : m = k
      · simp [hm, ← h0]
      · simp [hBj j hj m hm]
    exact hβ.linearIndependent.ne_zero j hβ0
  have hβj (i : ι) : (β j i : ℚ) = B j k * α k i := by
    rw [hBeq j i]
    refine (sum_eq_single k (fun m _ hm => by simp [hBj j hj m hm]) (by simp)).trans ?_
    simp
  refine ⟨j, (B j k)⁻¹, inv_pos.2 hBjk, fun i => ?_, fun i => ?_⟩
  · rw [hβj i, ← mul_assoc, inv_mul_cancel₀ hBjk.ne', one_mul]
  · rw [hβj i]
    exact congrArg (· * (α k i : ℚ)) (inv_inv _).symm

/-- Let `α` and `β` be finite families of quasigenerators of the same set `F`. For each index `k`,
the member `α k` is a positive rational multiple of `β j` for exactly one index `j`. -/
theorem IsQuasigenerators.exists_unique_pos_smul
    (hα : IsQuasigenerators F α) (hβ : IsQuasigenerators F β) (k : κ) :
    ∃! j, ∃ q : ℚ, 0 < q ∧ ∀ i, (α k i : ℚ) = q * β j i := by
  obtain ⟨j, q, hq, hmul, hβj⟩ := exists_pos_smul hα hβ k
  refine ⟨j, ⟨q, hq, hmul⟩, ?_⟩
  rintro j' ⟨q', _, hqeq⟩
  refine (hβ.linearIndependent.eq_of_smul_apply_eq_smul_apply (1 : ℚ) (q⁻¹ * q')
      j j' one_ne_zero ?_).symm
  ext i
  simp [hβj i, hqeq i, mul_assoc]

/-- **Uniqueness of quasigenerators.** If `α` and `β` are two finite families of quasigenerators of
the same set `F`, there is a bijection `e` between their index sets and positive rational numbers
`q k` such that `α k = q k • β (e k)` for every `k`, coordinatewise in `ℚ`. -/
theorem IsQuasigenerators.exists_equiv_pos_smul
    (hα : IsQuasigenerators F α) (hβ : IsQuasigenerators F β) :
    ∃ e : κ ≃ κ', ∃ q : κ → ℚ, (∀ k, 0 < q k) ∧
      ∀ k i, (α k i : ℚ) = q k * β (e k) i := by
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite κ'
  classical
  choose f hf using fun k => (hα.exists_unique_pos_smul hβ k).exists
  choose q hq using hf
  have hinj : Function.Injective f := by
    intro k k' hkk'
    -- Both `α k` and `α k'` are positive multiples of the same `β (f k)`, hence of each other.
    have hk := (hq k).2
    have hk' := (hq k').2
    rw [hkk'] at hk
    refine hα.linearIndependent.eq_of_smul_apply_eq_smul_apply (1 : ℚ) (q k / q k') k k'
      one_ne_zero ?_
    ext i
    have hqk' : q k' ≠ 0 := (hq k').1.ne'
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hk i, hk' i]
    calc
      1 * (q k * ↑(β (f k') i)) = q k / q k' * q k' * ↑(β (f k') i) := by
        rw [one_mul, div_mul_cancel₀ _ hqk']
      _ = q k / q k' * (q k' * ↑(β (f k') i)) := by rw [mul_assoc]
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2
      ⟨hinj, by simpa [Nat.card_eq_fintype_card] using hα.card_eq hβ⟩
  exact ⟨Equiv.ofBijective f hbij, q, fun k => (hq k).1, fun k => (hq k).2⟩

omit [Finite κ] [Finite κ'] in
/-- If each member of `α` is a positive rational multiple of the corresponding member of `β` after
reindexing, then the interior of `α` is contained in the interior of `β`. -/
private theorem simplicialInterior_subset_of_equiv_pos_smul [Fintype κ] [Fintype κ']
    {e : κ ≃ κ'} {q : κ → ℚ} (hq : ∀ k, 0 < q k)
    (hsmul : ∀ k i, (α k i : ℚ) = q k * β (e k) i) :
    simplicialInterior α ⊆ simplicialInterior β := by
  intro γ hγ
  rw [simplicialInterior_eq_ratCombinations] at hγ ⊢
  obtain ⟨b, hb, hγ⟩ := mem_ratCombinations.1 hγ
  refine mem_ratCombinations.2 ⟨fun j => b (e.symm j) * q (e.symm j),
    fun j => mul_pos (hb _) (hq _), fun i => ?_⟩
  rw [hγ i]
  refine Fintype.sum_equiv e (fun k => b k * (α k i : ℚ))
    (fun j => b (e.symm j) * q (e.symm j) * (β j i : ℚ)) ?_
  intro k
  simp [hsmul k i, mul_assoc]

/-- If `α` and `β` are finite families of quasigenerators of the same set `F`, then their interiors
`M⁺(α)` and `M⁺(β)` are equal: the interior depends only on `F`. -/
theorem IsQuasigenerators.simplicialInterior_eq [Fintype κ] [Fintype κ']
    (hα : IsQuasigenerators F α) (hβ : IsQuasigenerators F β) :
    simplicialInterior α = simplicialInterior β := by
  obtain ⟨e, q, hq, hsmul⟩ := hα.exists_equiv_pos_smul hβ
  refine Set.Subset.antisymm (simplicialInterior_subset_of_equiv_pos_smul hq hsmul) ?_
  refine simplicialInterior_subset_of_equiv_pos_smul (e := e.symm)
    (q := fun j => (q (e.symm j))⁻¹) (fun j => inv_pos.2 (hq _)) fun j i => ?_
  have hqj : q (e.symm j) ≠ 0 := (hq _).ne'
  rw [hsmul (e.symm j) i, Equiv.apply_symm_apply, ← mul_assoc, inv_mul_cancel₀ hqj, one_mul]

end TauCeti

/-! ### The unit vectors -/

namespace TauCeti

variable {ι : Type*}

/-- For a finite coordinate type `ι`, the unit vectors `Pi.single k 1`, each having `1` in
coordinate `k` and `0` elsewhere, are quasigenerators of all of `ℕ^ι`. -/
theorem isQuasigenerators_univ_single [Finite ι] [DecidableEq ι] :
    IsQuasigenerators (Set.univ : Set (ι → ℕ))
      fun k : ι => (Pi.single k (1 : ℕ) : ι → ℕ) := by
  refine ⟨?_, by simp [simplicialMonoid_single]⟩
  have h :
      (fun k : ι => fun i => ((Pi.single k (1 : ℕ) : ι → ℕ) i : ℚ)) =
        fun k => (Pi.single k (1 : ℚ) : ι → ℚ) := by
    ext k i
    simp [Pi.single_apply]
  rw [h]
  exact Pi.linearIndependent_single_one ι ℚ

end TauCeti
