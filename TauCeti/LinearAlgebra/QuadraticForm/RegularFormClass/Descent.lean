/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.WittChain

/-!
# Descending diagonal invariants to isometry classes

This file constructs functions on isometry classes of diagonal presentations from functions on
their coefficient tuples. Invariance under permutation and binary replacement handles ranks at
least two through Witt's chain theorem. In rank one, the coefficients of isometric forms can
differ by a square, so descent also requires invariance under that relation.

The chain theorem follows Lam, *Introduction to Quadratic Forms over Fields*, Chapter I,
Theorem 5.2.

For an additive invariant `∑ᵢ f(aᵢ)` of `⟨a₁, …, aₙ⟩` the two conditions become conditions on `f`
alone: `f` is constant on square classes, and `f a + f b = f c + f d` whenever
`⟨a, b⟩ ≅ ⟨c, d⟩`. Then isometric diagonal forms, indexed by any two finite types, have the same
sum (`TauCeti.sum_eq_sum_of_equivalent_weightedSumSquares`).
-/

public section

namespace TauCeti

universe u v

variable {K : Type u} [Field K] [Invertible (2 : K)]

omit [Invertible (2 : K)] in
private theorem diagonalChain_invariant {α : Type v}
    (f : (p : RegularFormPresentation K) → α)
    (hperm : ∀ {n} {w w' : Fin n → Kˣ}, PermutationStep w w' →
      f ⟨n, w⟩ = f ⟨n, w'⟩)
    (hbin : ∀ {n} {w w' : Fin n → Kˣ}, BinaryStep w w' →
      f ⟨n, w⟩ = f ⟨n, w'⟩)
    {n : ℕ} {w w' : Fin n → Kˣ} (h : DiagonalChain w w') :
    f ⟨n, w⟩ = f ⟨n, w'⟩ := by
  apply h.induction_on (P := fun v => f ⟨n, w⟩ = f ⟨n, v⟩) rfl
  intro v v' hstep hv
  exact hstep.elim (fun hp => hv.trans (hperm hp)) (fun hb => hv.trans (hbin hb))

omit [Invertible (2 : K)] in
/-- In rank zero there is a single presentation, so any function on presentations agrees. -/
private theorem lift_eq_of_rank_zero {α : Type v}
    (f : (p : RegularFormPresentation K) → α) (w v : Fin 0 → Kˣ) :
    f ⟨0, w⟩ = f ⟨0, v⟩ := by
  have hpq : (⟨0, w⟩ : RegularFormPresentation K) = ⟨0, v⟩ := by
    apply RegularFormPresentation.ext (p := ⟨0, w⟩) (q := ⟨0, v⟩) rfl
    intro i
    exact Fin.elim0 i
  exact congrArg f hpq

/-- In rank one, isometric presentations have coefficients differing by a square, so the rank-one
invariance hypothesis applies. -/
private theorem lift_eq_of_rank_one {α : Type v}
    (f : (p : RegularFormPresentation K) → α)
    (hone : ∀ a b : Kˣ, IsSquare (a * b) →
      f ⟨1, fun _ => a⟩ = f ⟨1, fun _ => b⟩)
    {w v : Fin 1 → Kˣ} (h : (presentedForm ⟨1, w⟩).Equivalent (presentedForm ⟨1, v⟩)) :
    f ⟨1, w⟩ = f ⟨1, v⟩ := by
  have hsq : IsSquare ((w 0) * (v 0)) := by
    have hprUnit : (QuadraticMap.weightedSumSquares K w).Equivalent
        (QuadraticMap.weightedSumSquares K v) := by
      simpa only [presentedForm_eq_weightedSumSquares] using h
    have := isSquare_prod_mul_prod_of_equivalent (R := K) (w := w) (v := v) hprUnit
    simpa using this
  have hp : (⟨1, w⟩ : RegularFormPresentation K) = ⟨1, fun _ => w 0⟩ :=
    congrArg (fun t => (⟨1, t⟩ : RegularFormPresentation K)) (eq_const_of_unique w)
  have hv : (⟨1, v⟩ : RegularFormPresentation K) = ⟨1, fun _ => v 0⟩ :=
    congrArg (fun t => (⟨1, t⟩ : RegularFormPresentation K)) (eq_const_of_unique v)
  rw [hp, hv]
  exact hone _ _ hsq

private theorem lift_eq_of_equivalent {α : Type v}
    (f : (p : RegularFormPresentation K) → α)
    (hperm : ∀ {n} {w w' : Fin n → Kˣ}, PermutationStep w w' →
      f ⟨n, w⟩ = f ⟨n, w'⟩)
    (hbin : ∀ {n} {w w' : Fin n → Kˣ}, BinaryStep w w' →
      f ⟨n, w⟩ = f ⟨n, w'⟩)
    (hone : ∀ a b : Kˣ, IsSquare (a * b) →
      f ⟨1, fun _ => a⟩ = f ⟨1, fun _ => b⟩)
    {p q : RegularFormPresentation K} (h : (presentedForm p).Equivalent (presentedForm q)) :
    f p = f q := by
  cases p with
  | mk n w =>
    cases q with
    | mk m v =>
      have hn : n = m := fst_eq_of_presentedForm_equivalent h
      by_cases h0 : n = 0
      · subst n
        have hm : m = 0 := by omega
        subst m
        exact lift_eq_of_rank_zero f w v
      by_cases h1 : n = 1
      · subst n
        have hm : m = 1 := by omega
        subst m
        exact lift_eq_of_rank_one f hone h
      · have hn2 : 2 ≤ n := by omega
        -- Reindex the second coefficient family along the rank equality so both presentations
        -- have the same index type.
        let r : RegularFormPresentation K := ⟨n, v ∘ Fin.cast hn⟩
        have hrq : (presentedForm r).Equivalent (presentedForm ⟨m, v⟩) := by
          rw [presentedForm_eq_weightedSumSquares, presentedForm_eq_weightedSumSquares]
          refine QuadraticForm.equivalent_weightedSumSquares_of_comp_eq (finCongr hn) fun i ↦ ?_
          simp [r, finCongr_apply]
        have hpr : (presentedForm ⟨n, w⟩).Equivalent (presentedForm r) := h.trans hrq.symm
        have hr : r = ⟨m, v⟩ := by
          apply RegularFormPresentation.ext hn
          intro i
          rfl
        have hprCoe : (QuadraticMap.weightedSumSquares K (fun i => (w i : K))).Equivalent
            (QuadraticMap.weightedSumSquares K (fun i => (r.2 i : K))) := by
          rw [← presentedForm_eq_weightedSumSquares_coe,
            ← presentedForm_eq_weightedSumSquares_coe]
          exact hpr
        have hchain : DiagonalChain w r.2 :=
          (diagonalChain_iff_equivalent_of_two_le hn2).mpr hprCoe
        calc
          f ⟨n, w⟩ = f r := diagonalChain_invariant f hperm hbin hchain
          _ = f ⟨m, v⟩ := congrArg f hr
/-- Lift a function on diagonal coefficient presentations to isometry classes when it is
invariant under coefficient permutations and binary replacements. The rank-one condition records
the necessary invariance under changing a coefficient by a square, since no binary replacement
is available in that rank. -/
def RegularFormClass.liftDiagonal {α : Type v} (f : (p : RegularFormPresentation K) → α)
    (hperm : ∀ {n} {w w' : Fin n → Kˣ}, PermutationStep w w' →
      f ⟨n, w⟩ = f ⟨n, w'⟩)
    (hbin : ∀ {n} {w w' : Fin n → Kˣ}, BinaryStep w w' →
      f ⟨n, w⟩ = f ⟨n, w'⟩)
    (hone : ∀ a b : Kˣ, IsSquare (a * b) →
      f ⟨1, fun _ => a⟩ = f ⟨1, fun _ => b⟩) :
    RegularFormClass K → α :=
  Quotient.lift f (fun _ _ h => lift_eq_of_equivalent f hperm hbin hone h)

/-- The lifted invariant agrees with its defining function on every diagonal presentation. -/
@[simp]
theorem RegularFormClass.liftDiagonal_mk {α : Type v}
    (f : (p : RegularFormPresentation K) → α)
    (hperm : ∀ {n} {w w' : Fin n → Kˣ}, PermutationStep w w' →
      f ⟨n, w⟩ = f ⟨n, w'⟩)
    (hbin : ∀ {n} {w w' : Fin n → Kˣ}, BinaryStep w w' →
      f ⟨n, w⟩ = f ⟨n, w'⟩)
    (hone : ∀ a b : Kˣ, IsSquare (a * b) →
      f ⟨1, fun _ => a⟩ = f ⟨1, fun _ => b⟩) (p : RegularFormPresentation K) :
    RegularFormClass.liftDiagonal f hperm hbin hone (Quotient.mk _ p) = f p := by
  rfl

/-- The lifted invariant is the unique function on isometry classes with the stated values on
diagonal presentations. -/
theorem RegularFormClass.liftDiagonal_unique {α : Type v}
    (f : (p : RegularFormPresentation K) → α)
    (hperm : ∀ {n} {w w' : Fin n → Kˣ}, PermutationStep w w' →
      f ⟨n, w⟩ = f ⟨n, w'⟩)
    (hbin : ∀ {n} {w w' : Fin n → Kˣ}, BinaryStep w w' →
      f ⟨n, w⟩ = f ⟨n, w'⟩)
    (hone : ∀ a b : Kˣ, IsSquare (a * b) →
      f ⟨1, fun _ => a⟩ = f ⟨1, fun _ => b⟩)
    (g : RegularFormClass K → α)
    (hg : ∀ p, g (Quotient.mk _ p) = f p) :
    g = RegularFormClass.liftDiagonal f hperm hbin hone := by
  funext x
  induction x using Quotient.inductionOn with
  | h p => rw [hg, RegularFormClass.liftDiagonal_mk]

/-- **Additive diagonal invariants.** Let `f : Kˣ → M` be constant on square classes and satisfy
`f a + f b = f c + f d` whenever the binary forms `⟨a, b⟩` and `⟨c, d⟩` are isometric. Then
isometric diagonal forms `⟨w i⟩` and `⟨w' k⟩` have `∑ᵢ f (w i) = ∑ₖ f (w' k)`. -/
theorem sum_eq_sum_of_equivalent_weightedSumSquares {M : Type v} [AddCommMonoid M]
    (f : Kˣ → M) (hone : ∀ a b : Kˣ, IsSquare (a * b) → f a = f b)
    (hbin : ∀ a b c d : Kˣ, (QuadraticMap.weightedSumSquares K ![(a : K), b]).Equivalent
      (QuadraticMap.weightedSumSquares K ![(c : K), d]) → f a + f b = f c + f d)
    {ι κ : Type*} [Fintype ι] [Fintype κ] {w : ι → Kˣ} {w' : κ → Kˣ}
    (h : (QuadraticMap.weightedSumSquares K fun i ↦ (w i : K)).Equivalent
      (QuadraticMap.weightedSumSquares K fun i ↦ (w' i : K))) :
    ∑ i, f (w i) = ∑ i, f (w' i) := by
  classical
  let F : RegularFormPresentation K → M := fun q ↦ ∑ i, f (q.2 i)
  have hperm {n : ℕ} {v v' : Fin n → Kˣ} (hv : PermutationStep v v') :
      F ⟨n, v⟩ = F ⟨n, v'⟩ := by
    obtain ⟨σ, hσ⟩ := hv.exists_perm
    simp only [F, hσ]
    exact (Equiv.sum_comp σ fun i ↦ f (v i)).symm
  have hstep {n : ℕ} {v v' : Fin n → Kˣ} (hv : BinaryStep v v') : F ⟨n, v⟩ = F ⟨n, v'⟩ := by
    obtain ⟨i, j, hij, hrest, hpair⟩ := hv.exists_pair
    -- Split off the changed pair; the remaining terms agree.
    have hs (u : Fin n → Kˣ) : ∑ k, f (u k) =
        f (u i) + f (u j) + ∑ k ∈ (Finset.univ.erase i).erase j, f (u k) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩), add_assoc]
    simp only [F]
    rw [hs v, hs v', hbin _ _ _ _ hpair]
    refine congrArg _ (Finset.sum_congr rfl fun k hk ↦ ?_)
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
    rw [hrest k hk.2 hk.1]
  have hrank {a b : Kˣ} (hab : IsSquare (a * b)) : F ⟨1, fun _ ↦ a⟩ = F ⟨1, fun _ ↦ b⟩ := by
    simpa [F] using hone a b hab
  -- Reindex both families by `Fin` and compare their isometry classes.
  let e := Fintype.equivFin ι
  let e' := Fintype.equivFin κ
  have hmk : Quotient.mk (regularFormSetoid K) ⟨_, w ∘ e.symm⟩ =
      Quotient.mk (regularFormSetoid K) ⟨_, w' ∘ e'.symm⟩ := by
    rw [RegularFormClass.mk_eq_mk_iff, presentedForm_eq_weightedSumSquares_coe,
      presentedForm_eq_weightedSumSquares_coe]
    exact (QuadraticForm.equivalent_weightedSumSquares_of_comp_eq e.symm fun _ ↦ rfl).trans
      (h.trans (QuadraticForm.equivalent_weightedSumSquares_of_comp_eq e'.symm fun _ ↦ rfl).symm)
  have := congrArg (RegularFormClass.liftDiagonal F hperm hstep fun a b ↦ hrank) hmk
  simp only [RegularFormClass.liftDiagonal_mk, F, Function.comp_apply] at this
  rwa [Equiv.sum_comp e.symm fun i ↦ f (w i), Equiv.sum_comp e'.symm fun i ↦ f (w' i)] at this

end TauCeti
