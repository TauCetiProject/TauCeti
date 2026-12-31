/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Control.Reachable
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.LinearAlgebra.Charpoly.Nilpotent
import TauCeti.LinearAlgebra.Matrix.Control.Feedback
import TauCeti.LinearAlgebra.Matrix.Control.Pole.Placement
import TauCeti.LinearAlgebra.Matrix.RowCol

/-!
# Pole placement with several inputs

A pair `(A, B)` over a field is controllable if and only if feedback can assign every
monic polynomial of the state dimension as the characteristic polynomial of `A + B * F`.

For the forward implication, start at any nonzero `B v` and build a longest linearly
independent trajectory by choosing successive inputs. No choice at the final state can
leave the span. This forces the span to contain the input range and be invariant under
`A`. Extending the chosen inputs linearly gives feedback under which the single input
`B v` generates exactly the reachable subspace, even when the original pair is not
controllable. For a controllable pair, single-input pole placement now applies.

The converse works over any commutative ring. In positive dimension `N` it uses just `X ^ N` and
`X ^ N + 1`. By Cayley–Hamilton, the corresponding closed-loop matrices have `N`th powers
`0` and `-1`. Their difference has image in the reachable subspace, which is therefore full.

## Main results

* `Matrix.exists_feedback_reachableSubspace_replicateCol`: Heymann's single-input reduction.
* `Matrix.isControllable_of_forall_exists_charpoly`: pole assignment implies controllability
  over any commutative ring.
* `Matrix.isControllable_iff_forall_exists_charpoly`: the pole-shifting theorem over any field.
* `Matrix.IsControllable.exists_add_mul_pow_card_eq_zero`: deadbeat feedback over any field.

## References

* E. D. Sontag, *Mathematical Control Theory*, second edition, Theorem 13, pp. 186–187.
-/

public section

open Module Polynomial

namespace Matrix

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Choose a longest independent trajectory starting at `b`. Every possible next
state then lies in the span of the states already visited. -/
private theorem exists_maximal_independent_trajectory {K : Type*} [DivisionRing K]
    (A : Matrix n n K) (B : Matrix n m K)
    {b : n → K} (hb : b ≠ 0) :
    ∃ (k : ℕ) (x : Fin (k + 1) → n → K), x 0 = b ∧ LinearIndependent K x ∧
      (∀ i : Fin k, ∃ u, A *ᵥ x i.castSucc + B *ᵥ u = x i.succ) ∧
      ∀ u, A *ᵥ x (Fin.last k) + B *ᵥ u ∈ Submodule.span K (Set.range x) := by
  let S : Set ℕ := {k | ∃ x : Fin (k + 1) → n → K, x 0 = b ∧ LinearIndependent K x ∧
    ∀ i : Fin k, ∃ u, A *ᵥ x i.castSucc + B *ᵥ u = x i.succ}
  have h₀ : LinearIndependent K (fun _ : Fin 1 ↦ b) := linearIndependent_unique_iff.mpr hb
  have hne : S.Nonempty := ⟨0, fun _ ↦ b, rfl, h₀, fun i ↦ Fin.elim0 i⟩
  have hbd : BddAbove S := by
    refine ⟨finrank K (n → K), ?_⟩
    rintro k ⟨x, _, hli, _⟩
    have h := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at h
    exact (Nat.le_succ k).trans h
  obtain ⟨x, hx, hli, hstep⟩ := Nat.sSup_mem hne hbd
  refine ⟨_, x, hx, hli, hstep, fun u ↦ ?_⟩
  by_contra h
  apply (Nat.not_succ_le_self (sSup S))
  refine le_csSup hbd ⟨_, ?_, hli.finSnoc h, ?_⟩
  · rwa [Fin.snoc_apply_zero]
  · intro i
    induction i using Fin.lastCases with
    | last => exact ⟨u, by rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]⟩
    | cast i =>
      rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hstep i

variable [DecidableEq n]

/-- The span of such a trajectory contains the input range and is invariant under `A`. -/
private theorem reachableSubspace_le_span_trajectory {K : Type*} [CommRing K]
    {A : Matrix n n K} {B : Matrix n m K} {k : ℕ} {x : Fin (k + 1) → n → K}
    (hstep : ∀ i : Fin k, ∃ u, A *ᵥ x i.castSucc + B *ᵥ u = x i.succ)
    (hlast : ∀ u, A *ᵥ x (Fin.last k) + B *ᵥ u ∈ Submodule.span K (Set.range x)) :
    reachableSubspace A B ≤ Submodule.span K (Set.range x) := by
  let W := Submodule.span K (Set.range x)
  have hA : A *ᵥ x (Fin.last k) ∈ W := by simpa using hlast 0
  have hB (u) : B *ᵥ u ∈ W := by simpa using W.sub_mem (hlast u) hA
  refine reachableSubspace_le hB ?_
  suffices h : W ≤ W.comap A.mulVecLin from fun _ hx ↦ by
    simpa only [Submodule.mem_comap, mulVecLin_apply] using h hx
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, mulVecLin_apply]
  induction i using Fin.lastCases with
  | last => exact hA
  | cast i =>
    obtain ⟨u, hu⟩ := hstep i
    have hx : x i.succ ∈ W := Submodule.subset_span (Set.mem_range_self _)
    rw [← hu] at hx
    exact (W.add_mem_iff_left (hB u)).mp hx

/-- **Heymann's lemma** on the reachable subspace. From any nonzero input direction `B v`,
state feedback makes that direction alone generate the original reachable subspace. -/
theorem exists_feedback_reachableSubspace_replicateCol {K : Type*} [Field K]
    (A : Matrix n n K) {B : Matrix n m K} {v : m → K} (hv : B *ᵥ v ≠ 0) :
    ∃ F : Matrix m n K, reachableSubspace (A + B * F) (replicateCol Unit (B *ᵥ v)) =
      reachableSubspace A B := by
  obtain ⟨k, x, hx, hli, hstep, hlast⟩ := exists_maximal_independent_trajectory A B hv
  have hle := reachableSubspace_le_span_trajectory hstep hlast
  choose u hu using hstep
  -- Prescribe the controls on the independent states, then extend to the whole space.
  let w : Fin (k + 1) → m → K := Fin.snoc u 0
  obtain ⟨g, hg⟩ := LinearMap.exists_extend ((Finsupp.linearCombination K w).comp hli.repr)
  let F := LinearMap.toMatrix' g
  have hF (i : Fin k) : F *ᵥ x i.castSucc = u i := by
    let z : Submodule.span K (Set.range x) :=
      ⟨x i.castSucc, Submodule.subset_span (Set.mem_range_self _)⟩
    have hz := LinearMap.congr_fun hg z
    simp only [LinearMap.comp_apply, hli.repr_eq_single i.castSucc z rfl,
      Finsupp.linearCombination_single, one_smul, w, Fin.snoc_castSucc] at hz
    simp only [F, LinearMap.toMatrix'_mulVec]
    exact hz
  refine ⟨F, le_antisymm ?_ (hle.trans (Submodule.span_le.mpr ?_))⟩
  · rw [replicateCol_mulVec]
    exact (reachableSubspace_mul_right_le _ _ _).trans (reachableSubspace_add_mul_le _ _ _)
  rintro _ ⟨i, rfl⟩
  induction i using Fin.induction with
  | zero =>
    rw [hx]
    have h := mulVec_mem_reachableSubspace (A := A + B * F)
      (B := replicateCol Unit (B *ᵥ v)) (Pi.single () 1)
    simpa only [SetLike.mem_coe, mulVec_single_one, col_replicateCol] using h
  | succ i ih =>
    have h := mulVec_mem_reachableSubspace_of_mem ih
    rw [add_mulVec, ← mulVec_mulVec, hF, hu] at h
    exact h

/-- If feedback can assign every monic characteristic polynomial of the state dimension,
the pair is controllable. This implication holds over any commutative ring. -/
theorem isControllable_of_forall_exists_charpoly {R : Type*} [CommRing R]
    (A : Matrix n n R) (B : Matrix n m R)
    (h : ∀ χ : R[X], χ.Monic → χ.natDegree = Fintype.card n →
      ∃ F : Matrix m n R, (A + B * F).charpoly = χ) :
    IsControllable A B := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact (isControllable_iff _ _).mpr (Subsingleton.elim _ _)
  rcases isEmpty_or_nonempty n with hn | hn
  · exact isControllable_of_isEmpty
  -- Cayley–Hamilton makes the two powers differ by the identity.
  let N := Fintype.card n
  have hN : N ≠ 0 := Fintype.card_ne_zero
  obtain ⟨F, hF⟩ := h (X ^ N) (monic_X_pow N) (natDegree_X_pow N)
  obtain ⟨G, hG⟩ := h _ (monic_X_pow_add_C 1 hN) natDegree_X_pow_add_C
  have hp : (A + B * F) ^ N = 0 := by
    simpa only [hF, map_pow, aeval_X] using aeval_self_charpoly (A + B * F)
  have hq : (A + B * G) ^ N = -1 := by
    simpa only [eq_neg_iff_add_eq_zero, hG, map_add, map_pow, aeval_X, map_one] using
      aeval_self_charpoly (A + B * G)
  refine (isControllable_iff _ _).mpr (Submodule.eq_top_iff'.mpr fun x ↦ ?_)
  simpa only [hp, hq, zero_mulVec, neg_mulVec, one_mulVec, sub_neg_eq_add, zero_add] using
    feedback_pow_sub_mem_reachableSubspace A B F G N x

/-- **The pole-shifting theorem.** A pair is controllable if and only if state feedback
can assign any monic characteristic polynomial of the state dimension. -/
theorem isControllable_iff_forall_exists_charpoly {K : Type*} [Field K]
    (A : Matrix n n K) (B : Matrix n m K) :
    IsControllable A B ↔ ∀ χ : K[X], χ.Monic → χ.natDegree = Fintype.card n →
      ∃ F : Matrix m n K, (A + B * F).charpoly = χ := by
  refine ⟨?_, isControllable_of_forall_exists_charpoly A B⟩
  intro hc χ hχ hd
  -- Reduce to one input, unless there is no input direction at all.
  obtain ⟨F, v, hF⟩ : ∃ (F : Matrix m n K) (v : m → K),
      IsControllable (A + B * F) (replicateCol Unit (B *ᵥ v)) := by
    by_cases hB : ∀ v, B *ᵥ v = 0
    · have hbot : reachableSubspace A B ≤ ⊥ :=
        reachableSubspace_le (fun u ↦ by simp [hB]) (by simp)
      rw [(isControllable_iff A B).mp hc] at hbot
      exact ⟨0, 0, (isControllable_iff _ _).mpr (top_unique (hbot.trans bot_le))⟩
    push Not at hB
    obtain ⟨v, hv⟩ := hB
    obtain ⟨F, hF⟩ := exists_feedback_reachableSubspace_replicateCol A hv
    exact ⟨F, v, (isControllable_iff _ _).mpr (hF.trans ((isControllable_iff _ _).mp hc))⟩
  obtain ⟨f, hf, _⟩ := existsUnique_charpoly_add_vecMulVec _ _ hF χ hχ hd
  exact ⟨F + vecMulVec v f, by rw [Matrix.mul_add, mul_vecMulVec, ← add_assoc, hf]⟩

/-- **Deadbeat feedback.** For a controllable pair over a field with state dimension `N`,
some constant feedback drives every initial state to zero after `N` steps. -/
theorem IsControllable.exists_add_mul_pow_card_eq_zero {K : Type*} [Field K]
    {A : Matrix n n K} {B : Matrix n m K} (h : IsControllable A B) :
    ∃ F : Matrix m n K, (A + B * F) ^ Fintype.card n = 0 := by
  obtain ⟨F, hF⟩ := (isControllable_iff_forall_exists_charpoly A B).mp h
    (X ^ Fintype.card n) (monic_X_pow _) (natDegree_X_pow _)
  exact ⟨F, pow_eq_zero_of_charpoly_eq_X_pow hF⟩

end Matrix
