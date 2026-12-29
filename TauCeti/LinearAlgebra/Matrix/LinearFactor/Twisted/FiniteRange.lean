/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.List.MonomialWord
public import TauCeti.LinearAlgebra.Matrix.LinearFactor.Twisted.Commute
import TauCeti.LinearAlgebra.Matrix.Charpoly.Smul

/-!
# Commuting discrete Schlesinger transformations on finite time ranges

For `q : Kˣ`, `L : (Matrix n n K)ˣ`, and `X : Fin d → Matrix n n K` with separated `q^ℤ`-orbits,
the elementary discrete Schlesinger steps `T_i` and `T_i⁻¹` commute (`Units.schlesingerStep_comm`).
This file builds signed step words (`Fin d ⊕ Fin d`) and, for every `N : ℕ`, a basic Zariski-open
domain `Units.schlesingerRangeDomain` on which:

* iterates `Units.schlesingerIter` exist for `∀ j, |k j| ≤ (N : ℤ)`, equal `X` at `0`, shift
  characteristic polynomials by `q ^ (-k j)`, and satisfy the discrete Schlesinger step equations;
* every word staying in the range is admissible and path-independent;
* the iterates are unique (`Units.schlesingerIter_unique`) and given by rational presentations
  (`Units.schlesingerIterPresentation`).

## References

* A. Borodin, *Isomonodromy transformations of linear systems of difference equations*, Ann. of
  Math. **160** (2004), Introduction (3q)–(7q), §4(a)–(c), Proposition 4.8 and Theorem 4.9.
-/

public section

open Polynomial Matrix TauCeti

namespace Units

/-! ### Signed Schlesinger steps and words -/

/-- Lattice displacement of a signed elementary step (`+e_i` for `T_i`, `-e_i` for `T_i⁻¹`). -/
def signedStepDisp {d : ℕ} : Fin d ⊕ Fin d → (Fin d → ℤ) :=
  Sum.elim (fun i ↦ Pi.single i 1) (fun i ↦ Pi.single i (-1))
/-- Total lattice displacement of a word of signed steps. -/
def schlesingerWordDisp {d : ℕ} : List (Fin d ⊕ Fin d) → (Fin d → ℤ)
  | [] => 0
  | s :: w => signedStepDisp s + schlesingerWordDisp w
@[simp] theorem schlesingerWordDisp_nil {d : ℕ} :
    schlesingerWordDisp ([] : List (Fin d ⊕ Fin d)) = 0 := (rfl)
@[simp] theorem schlesingerWordDisp_cons {d : ℕ} (s : Fin d ⊕ Fin d) (w : List (Fin d ⊕ Fin d)) :
    schlesingerWordDisp (s :: w) = signedStepDisp s + schlesingerWordDisp w := (rfl)
@[simp] theorem schlesingerWordDisp_append {d : ℕ} (w₁ w₂ : List (Fin d ⊕ Fin d)) :
    schlesingerWordDisp (w₁ ++ w₂) = schlesingerWordDisp w₁ + schlesingerWordDisp w₂ := by
  induction w₁ with | nil => simp | cons _ _ ih => simp [ih, add_assoc]

private theorem schlesingerWordDisp_map_apply {d : ℕ} (l : List (Fin d))
    (g : Fin d → Fin d ⊕ Fin d) (v : Fin d → ℤ)
    (hv : ∀ i j, signedStepDisp (g i) j = if j = i then v i else 0) (j : Fin d) :
    schlesingerWordDisp (l.map g) j = (l.count j : ℤ) * v j := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, schlesingerWordDisp_cons, Pi.add_apply, hv i j, ih, List.count_cons]
    by_cases hji : j = i
    · subst hji; simp [add_mul, add_comm]
    · simp [hji, Ne.symm hji]

/-- Canonical word applying `m i` forward steps in slot `i`, for `i = 0, …, d - 1`. -/
def canonicalFwdWord {d : ℕ} (m : Fin d → ℕ) : List (Fin d ⊕ Fin d) :=
  (monomialWord m).map Sum.inl
/-- The word taking `X` to the negative corner `(-N, …, -N)` of the box. -/
def negCornerWord (d N : ℕ) : List (Fin d ⊕ Fin d) :=
  (monomialWord (fun _ : Fin d ↦ N)).map Sum.inr
/-- Shift a time vector `k` in `[-N, N]^d` into `[0, 2N]^d`. -/
def boxOffset {d : ℕ} (N : ℕ) (k : Fin d → ℤ) : Fin d → ℕ := fun j ↦ (k j + N).toNat
/-- A word of signed steps starting at `k` stays inside `max_j |· j| ≤ N`. -/
def WordStaysInRange {d : ℕ} (N : ℕ) : (Fin d → ℤ) → List (Fin d ⊕ Fin d) → Prop
  | k, [] => ∀ j, |k j| ≤ (N : ℤ)
  | k, s :: w => (∀ j, |k j| ≤ (N : ℤ)) ∧ WordStaysInRange N (k + signedStepDisp s) w

private theorem boxOffset_le {d N : ℕ} {k : Fin d → ℤ} (hk : ∀ j, |k j| ≤ (N : ℤ)) :
    boxOffset N k ≤ fun _ ↦ 2 * N := fun j ↦ by
  have := abs_le.mp (hk j); dsimp [boxOffset]; omega

private theorem canonicalFwdWord_add_single_of_forall_zero {d : ℕ} {m : Fin d → ℕ} {i : Fin d}
    (h : ∀ j : Fin d, i < j → m j = 0) :
    canonicalFwdWord (m + Pi.single i (1 : ℕ)) = canonicalFwdWord m ++ [Sum.inl i] := by
  let rep (f : Fin d → ℕ) (j : Fin d) : List (Fin d ⊕ Fin d) := List.replicate (f j) (Sum.inl j)
  suffices ∀ l : List (Fin d), l.Pairwise (· < ·) →
      l.flatMap (rep (m + Pi.single i (1 : ℕ))) =
        l.flatMap (rep m) ++ if i ∈ l then [Sum.inl i] else [] by
    simpa [canonicalFwdWord, monomialWord_def, List.map_flatMap, List.map_replicate, rep,
      List.mem_finRange] using this (List.finRange d) (List.pairwise_lt_finRange d)
  intro l hp; induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hlp⟩ := List.pairwise_cons.mp hp
    rw [List.flatMap_cons, List.flatMap_cons]
    by_cases hai : a = i
    · subst hai
      have hzl : l.flatMap (rep m) = [] :=
        List.flatMap_eq_nil_iff.mpr fun j hj ↦ by simp [rep, h j (ha j hj)]
      have hzr : l.flatMap (rep (m + Pi.single a (1 : ℕ))) = [] :=
        List.flatMap_eq_nil_iff.mpr fun j hj ↦ by
          simp [rep, Pi.add_apply, h j (ha j hj), (ha j hj).ne']
      rw [hzl, hzr]; simp [rep, List.replicate_succ']
    · have hm : (if i ∈ a :: l then [(Sum.inl i : Fin d ⊕ Fin d)] else []) =
          if i ∈ l then [Sum.inl i] else [] := by by_cases hl : i ∈ l <;> simp [Ne.symm hai, hl]
      rw [hm, ih hlp, show rep (m + Pi.single i (1 : ℕ)) a = rep m a by simp [rep, hai],
        List.append_assoc]

private theorem exists_update_pred {d : ℕ} {m M : Fin d → ℕ} {p : Fin d → Prop}
    (hm : m ≤ M) (hne : ∃ j, p j ∧ m j ≠ 0) :
    ∃ j m', p j ∧ (∀ l, j < l → p l → m' l = 0) ∧ m' + Pi.single j (1 : ℕ) = m ∧
      m' ≤ M ∧ m' j < M j ∧ (∑ l, m' l) + 1 = ∑ l, m l := by
  classical
  let S := Finset.univ.filter fun j : Fin d ↦ p j ∧ m j ≠ 0
  have hS : S.Nonempty := by obtain ⟨j, hp, hmj⟩ := hne; exact ⟨j, by simp [S, hp, hmj]⟩
  let j := S.max' hS
  have ⟨hpj, hmj⟩ := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  let m' := Function.update m j (m j - 1)
  have hadd : m' + Pi.single j (1 : ℕ) = m := funext fun l ↦ by
    by_cases hlj : l = j
    · subst hlj; simp only [m', Pi.add_apply, Function.update_self, Pi.single_eq_same]
      exact Nat.sub_add_cancel (Nat.pos_of_ne_zero hmj)
    · simp [m', hlj]
  have hsum : (∑ l, m' l) + 1 = ∑ l, m l := by
    have := congrArg (fun f : Fin d → ℕ ↦ ∑ l, f l) hadd
    simpa [Finset.sum_add_distrib] using this
  refine ⟨j, m', hpj, fun l hjl hpl ↦ ?_, hadd, fun l ↦ ?_,
    by simpa [m'] using Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero hmj) zero_lt_one) (hm j),
    hsum⟩
  · by_cases hml : m l = 0
    · simp [m', hjl.ne', hml]
    · exact absurd hjl (Finset.le_max' S l (by simp [S, hpl, hml])).not_gt
  · by_cases hlj : l = j
    · subst hlj; simpa [m'] using (Nat.sub_le _ _).trans (hm j)
    · simpa [m', hlj] using hm l

variable {n : Type*} [Fintype n] [DecidableEq n] {d : ℕ} [NeZero d]

/-- A signed elementary step: `Sum.inl i` is `T_i` and `Sum.inr i` is `T_i⁻¹`. -/
noncomputable def schlesingerSignedStep {K : Type*} [Field K] (q : Kˣ) (L : (Matrix n n K)ˣ) :
    Fin d ⊕ Fin d → (Fin d → Matrix n n K) → (Fin d → Matrix n n K) :=
  Sum.elim (schlesingerStep q L) (schlesingerStepInv q L)
/-- Admissibility of a signed elementary step. -/
def CanSchlesingerSignedStep {K : Type*} [Field K] (q : Kˣ) (L : (Matrix n n K)ˣ) :
    Fin d ⊕ Fin d → (Fin d → Matrix n n K) → Prop :=
  Sum.elim (CanSchlesingerStep q L) (CanSchlesingerStepInv q L)
/-- Polynomial presentation of a signed elementary step. -/
noncomputable def schlesingerSignedStepPresentation {R : Type*} [CommRing R]
    (q : Rˣ) (L : (Matrix n n R)ˣ) :
    Fin d ⊕ Fin d → RationalMapPresentation (Fin d × n × n) (Fin d × n × n) R :=
  Sum.elim (schlesingerStepPresentation q L) (schlesingerStepInvPresentation q L)
/-- Apply a list of signed elementary Schlesinger steps from left to right. -/
noncomputable def schlesingerWord {K : Type*} [Field K] (q : Kˣ) (L : (Matrix n n K)ˣ) :
    List (Fin d ⊕ Fin d) → (Fin d → Matrix n n K) → (Fin d → Matrix n n K)
  | [], X => X
  | s :: w, X => schlesingerWord q L w (schlesingerSignedStep q L s X)
/-- Admissibility of every step along a left-to-right word of signed Schlesinger steps. -/
def CanSchlesingerWord {K : Type*} [Field K] (q : Kˣ) (L : (Matrix n n K)ˣ) :
    List (Fin d ⊕ Fin d) → (Fin d → Matrix n n K) → Prop
  | [], _ => True
  | s :: w, X => CanSchlesingerSignedStep q L s X ∧
      CanSchlesingerWord q L w (schlesingerSignedStep q L s X)
/-- Polynomial presentation of a left-to-right word of signed Schlesinger steps. -/
noncomputable def schlesingerWordPresentation {R : Type*} [CommRing R]
    (q : Rˣ) (L : (Matrix n n R)ˣ) :
    List (Fin d ⊕ Fin d) → RationalMapPresentation (Fin d × n × n) (Fin d × n × n) R
  | [] => RationalMapPresentation.id _ _
  | s :: w => (schlesingerWordPresentation q L w).comp (schlesingerSignedStepPresentation q L s)
/-- Polynomial presentation of `schlesingerIter q L N k`. -/
noncomputable def schlesingerIterPresentation {R : Type*} [CommRing R]
    (q : Rˣ) (L : (Matrix n n R)ˣ) (N : ℕ) (k : Fin d → ℤ) :
    RationalMapPresentation (Fin d × n × n) (Fin d × n × n) R :=
  schlesingerWordPresentation q L (negCornerWord d N ++ canonicalFwdWord (boxOffset N k))
/-- Common denominator polynomial defining the Zariski-open domain for time range `N`. -/
noncomputable def schlesingerRangeDenom {R : Type*} [CommRing R]
    (q : Rˣ) (L : (Matrix n n R)ˣ) (N : ℕ) : MvPolynomial (Fin d × n × n) R :=
  (schlesingerWordPresentation q L (negCornerWord d N)).denom *
    ∏ p ∈ (Finset.univ : Finset ((Fin d → Fin (2 * N + 1)) × Fin d)).filter
        (fun p ↦ (p.1 p.2 : ℕ) < 2 * N),
      (schlesingerWordPresentation q L
        (negCornerWord d N ++ (canonicalFwdWord (fun j ↦ (p.1 j : ℕ)) ++ [Sum.inl p.2]))).denom

section Field
variable {K : Type*} [Field K]

@[simp] theorem schlesingerWord_nil (q : Kˣ) (L : (Matrix n n K)ˣ) (X : Fin d → Matrix n n K) :
    schlesingerWord q L [] X = X := (rfl)
@[simp] theorem schlesingerWord_cons (q : Kˣ) (L : (Matrix n n K)ˣ) (s : Fin d ⊕ Fin d)
    (w : List (Fin d ⊕ Fin d)) (X : Fin d → Matrix n n K) :
    schlesingerWord q L (s :: w) X = schlesingerWord q L w (schlesingerSignedStep q L s X) := (rfl)
@[simp] theorem canSchlesingerWord_nil (q : Kˣ) (L : (Matrix n n K)ˣ)
    (X : Fin d → Matrix n n K) : CanSchlesingerWord q L [] X ↔ True := Iff.rfl
@[simp] theorem canSchlesingerWord_cons (q : Kˣ) (L : (Matrix n n K)ˣ) (s : Fin d ⊕ Fin d)
    (w : List (Fin d ⊕ Fin d)) (X : Fin d → Matrix n n K) :
    CanSchlesingerWord q L (s :: w) X ↔
      CanSchlesingerSignedStep q L s X ∧
        CanSchlesingerWord q L w (schlesingerSignedStep q L s X) := Iff.rfl
@[simp] theorem schlesingerWord_append (q : Kˣ) (L : (Matrix n n K)ˣ)
    (w₁ w₂ : List (Fin d ⊕ Fin d)) (X : Fin d → Matrix n n K) :
    schlesingerWord q L (w₁ ++ w₂) X = schlesingerWord q L w₂ (schlesingerWord q L w₁ X) := by
  induction w₁ generalizing X with | nil => rfl | cons _ _ ih => exact ih _
@[simp] theorem canSchlesingerWord_append (q : Kˣ) (L : (Matrix n n K)ˣ)
    (w₁ w₂ : List (Fin d ⊕ Fin d)) (X : Fin d → Matrix n n K) :
    CanSchlesingerWord q L (w₁ ++ w₂) X ↔
      CanSchlesingerWord q L w₁ X ∧ CanSchlesingerWord q L w₂ (schlesingerWord q L w₁ X) := by
  induction w₁ generalizing X with | nil => simp | cons _ _ ih => simp [ih, and_assoc]

/-- A tuple lies in the domain of `schlesingerWordPresentation w` iff `w` is admissible. -/
@[simp] theorem mem_dom_schlesingerWordPresentation_iff (q : Kˣ) (L : (Matrix n n K)ˣ)
    (w : List (Fin d ⊕ Fin d)) (X : Fin d → Matrix n n K) :
    matrixTupleCoords (Fin d) n n K X ∈ (schlesingerWordPresentation q L w).dom ↔
      CanSchlesingerWord q L w X := by
  induction w generalizing X with
  | nil => simp [schlesingerWordPresentation]
  | cons s _ ih =>
    have hs : matrixTupleCoords (Fin d) n n K X ∈ (schlesingerSignedStepPresentation q L s).dom ↔
        CanSchlesingerSignedStep q L s X := by
      cases s <;> simp [schlesingerSignedStepPresentation, CanSchlesingerSignedStep]
    simp only [schlesingerWordPresentation, RationalMapPresentation.mem_dom_comp_iff, hs,
      canSchlesingerWord_cons]
    refine and_congr_right fun h ↦ ?_
    have he : (schlesingerSignedStepPresentation q L s).eval (matrixTupleCoords (Fin d) n n K X) =
        matrixTupleCoords (Fin d) n n K (schlesingerSignedStep q L s X) := by
      cases s <;> [exact eval_schlesingerStepPresentation q L _ h;
                   exact eval_schlesingerStepInvPresentation q L _ h]
    rw [he, ih]

/-- On admissible inputs, `schlesingerWordPresentation w` evaluates to `schlesingerWord w`. -/
theorem eval_schlesingerWordPresentation (q : Kˣ) (L : (Matrix n n K)ˣ)
    (w : List (Fin d ⊕ Fin d)) {X : Fin d → Matrix n n K} (h : CanSchlesingerWord q L w X) :
    (schlesingerWordPresentation q L w).eval (matrixTupleCoords (Fin d) n n K X) =
      matrixTupleCoords (Fin d) n n K (schlesingerWord q L w X) := by
  induction w generalizing X with
  | nil => simp [schlesingerWordPresentation]
  | cons s _ ih =>
    have hs : matrixTupleCoords (Fin d) n n K X ∈ (schlesingerSignedStepPresentation q L s).dom :=
      by cases s <;> simpa [schlesingerSignedStepPresentation, CanSchlesingerSignedStep] using h.1
    have he : (schlesingerSignedStepPresentation q L s).eval (matrixTupleCoords (Fin d) n n K X) =
        matrixTupleCoords (Fin d) n n K (schlesingerSignedStep q L s X) := by
      cases s <;> [exact eval_schlesingerStepPresentation q L _ h.1;
                   exact eval_schlesingerStepInvPresentation q L _ h.1]
    rw [schlesingerWordPresentation, RationalMapPresentation.eval_comp _ _ hs, he, ih h.2,
      schlesingerWord_cons]

/-- An admissible word of signed steps preserves separated orbits. -/
theorem HasSeparatedOrbits.schlesingerWord {q : Kˣ} {L : (Matrix n n K)ˣ}
    {w : List (Fin d ⊕ Fin d)} {X : Fin d → Matrix n n K}
    (hsep : HasSeparatedOrbits q X) (h : CanSchlesingerWord q L w X) :
    HasSeparatedOrbits q (Units.schlesingerWord q L w X) := by
  induction w generalizing X with
  | nil => exact hsep
  | cons s _ ih =>
    cases s with
    | inl _ => exact ih (hsep.schlesingerStep h.1) h.2
    | inr _ => exact ih (hsep.schlesingerStepInv h.1) h.2

/-- An admissible word shifts slot `j`'s characteristic polynomial by
`q ^ (-schlesingerWordDisp w j)`. -/
theorem charpoly_schlesingerWord {q : Kˣ} {L : (Matrix n n K)ˣ} {w : List (Fin d ⊕ Fin d)}
    {X : Fin d → Matrix n n K} (h : CanSchlesingerWord q L w X) (j : Fin d) :
    (schlesingerWord q L w X j).charpoly =
      (((q ^ (-schlesingerWordDisp w j) : Kˣ) : K) • X j).charpoly := by
  induction w generalizing X with
  | nil => simp
  | cons s _ ih =>
    have hs : (schlesingerSignedStep q L s X j).charpoly =
        (((q ^ (-signedStepDisp s j) : Kˣ) : K) • X j).charpoly := by
      cases s with
      | inl i =>
        rw [schlesingerSignedStep, Sum.elim_inl, charpoly_schlesingerStep q L i h.1 j,
          signedStepDisp, Sum.elim_inl]; by_cases hji : j = i <;> simp [hji]
      | inr i =>
        rw [schlesingerSignedStep, Sum.elim_inr, charpoly_schlesingerStepInv q L i h.1 j,
          signedStepDisp, Sum.elim_inr]; by_cases hji : j = i <;> simp [hji]
    rw [schlesingerWord_cons, ih h.2, charpoly_smul_congr hs, smul_smul, ← Units.val_mul,
      ← _root_.zpow_add, schlesingerWordDisp_cons, Pi.add_apply, neg_add, add_comm]

/-- Reversing a word and swapping step signs yields an admissible inverse path. -/
theorem canSchlesingerWord_and_eq_reverse_map_swap {q : Kˣ} {L : (Matrix n n K)ˣ}
    {w : List (Fin d ⊕ Fin d)} {X : Fin d → Matrix n n K} (h : CanSchlesingerWord q L w X) :
    CanSchlesingerWord q L (w.reverse.map Sum.swap) (schlesingerWord q L w X) ∧
      schlesingerWord q L (w.reverse.map Sum.swap) (schlesingerWord q L w X) = X := by
  induction w generalizing X with
  | nil => simp
  | cons s _ ih =>
    obtain ⟨hc, heq⟩ := ih h.2
    have hsw : CanSchlesingerSignedStep q L s.swap (schlesingerSignedStep q L s X) ∧
        schlesingerSignedStep q L s.swap (schlesingerSignedStep q L s X) = X := by
      cases s with
      | inl i => exact ⟨canSchlesingerStepInv_schlesingerStep q L i h.1,
                        schlesingerStepInv_schlesingerStep q L i h.1⟩
      | inr i => exact ⟨canSchlesingerStep_schlesingerStepInv q L i h.1,
                        schlesingerStep_schlesingerStepInv q L i h.1⟩
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      schlesingerWord_cons, canSchlesingerWord_append, canSchlesingerWord_cons,
      canSchlesingerWord_nil, and_true, schlesingerWord_append, schlesingerWord_nil]
    rw [heq]; exact ⟨⟨hc, hsw.1⟩, hsw.2⟩

/-! ### Forward box and commutation -/

/-- The canonical forward iterate indexed by `m : Fin d → ℕ`. -/
noncomputable def fwdBoxIter (q : Kˣ) (L : (Matrix n n K)ˣ) (m : Fin d → ℕ)
    (Y : Fin d → Matrix n n K) : Fin d → Matrix n n K :=
  schlesingerWord q L (canonicalFwdWord m) Y

/-- Admissibility of every single forward step inside the box `0 ≤ m ≤ M`. -/
def CanForwardBox (q : Kˣ) (L : (Matrix n n K)ˣ) (M : Fin d → ℕ)
    (Y : Fin d → Matrix n n K) : Prop :=
  ∀ m : Fin d → ℕ, m ≤ M → ∀ i : Fin d, m i < M i →
    CanSchlesingerWord q L (canonicalFwdWord m ++ [Sum.inl i]) Y

private theorem canStep_of_canForwardBox {q : Kˣ} {L : (Matrix n n K)ˣ} {M : Fin d → ℕ}
    {Y : Fin d → Matrix n n K} (h : CanForwardBox q L M Y) {m : Fin d → ℕ} (hm : m ≤ M)
    {i : Fin d} (hi : m i < M i) : CanSchlesingerStep q L i (fwdBoxIter q L m Y) :=
  ((canSchlesingerWord_append q L _ _ Y).mp (h m hm i hi)).2.1

@[simp] theorem canonicalFwdWord_zero {d : ℕ} :
    canonicalFwdWord (0 : Fin d → ℕ) = [] := by
  simp [canonicalFwdWord]

/-- A tuple in `CanForwardBox q L M Y` makes every canonical word with `m ≤ M` admissible. -/
theorem canSchlesingerWord_canonicalFwdWord {q : Kˣ} {L : (Matrix n n K)ˣ} {M : Fin d → ℕ}
    {Y : Fin d → Matrix n n K} (h : CanForwardBox q L M Y) {m : Fin d → ℕ} (hm : m ≤ M) :
    CanSchlesingerWord q L (canonicalFwdWord m) Y := by
  by_cases h0 : m = 0
  · subst h0; simp
  · have hne : ∃ j : Fin d, True ∧ m j ≠ 0 := by
      by_contra hall; push Not at hall; exact h0 (funext fun j ↦ hall j trivial)
    obtain ⟨i, m', _, hgt, hadd, hm', hi, _⟩ := exists_update_pred hm hne
    rw [← hadd, canonicalFwdWord_add_single_of_forall_zero fun l hl ↦ hgt l hl trivial]
    exact h m' hm' i hi

/-- **Forward box commutation.** On a forward box with separated orbits, applying `T_i` to
`fwdBoxIter m Y` equals `fwdBoxIter (m + e_i) Y`. -/
theorem schlesingerStep_fwdBoxIter {q : Kˣ} {L : (Matrix n n K)ˣ} {M : Fin d → ℕ}
    {Y : Fin d → Matrix n n K} (hsep : HasSeparatedOrbits q Y) (hcan : CanForwardBox q L M Y)
    {m : Fin d → ℕ} (hm : m ≤ M) {i : Fin d} (hi : m i < M i) :
    schlesingerStep q L i (fwdBoxIter q L m Y) =
      fwdBoxIter q L (m + Pi.single i (1 : ℕ)) Y := by
  induction hs : (∑ j : Fin d, m j) generalizing m with
  | zero =>
    have h0 : m = 0 := funext fun j ↦ Finset.sum_eq_zero_iff.mp hs j (Finset.mem_univ j)
    subst h0
    rw [fwdBoxIter, fwdBoxIter, canonicalFwdWord_add_single_of_forall_zero (m := 0) fun _ _ ↦ rfl,
      schlesingerWord_append]; rfl
  | succ k ih =>
    by_cases hgt : ∀ j : Fin d, i < j → m j = 0
    · rw [fwdBoxIter, fwdBoxIter, canonicalFwdWord_add_single_of_forall_zero hgt,
        schlesingerWord_append]; rfl
    · push Not at hgt
      obtain ⟨j, m', hij, hgtj, haddj, hm', hj, hsum⟩ := exists_update_pred (p := (i < ·)) hm hgt
      have hgtj' : ∀ l, j < l → m' l = 0 := fun l hl ↦ hgtj l hl (hij.trans hl)
      have hgtj_i : ∀ l, j < l → (m' + Pi.single i (1 : ℕ) : Fin d → ℕ) l = 0 := fun l hl ↦ by
        simp [Pi.add_apply, hgtj' l hl, (hij.trans hl).ne']
      have hi' : m' i < M i := by rw [← haddj] at hi; simpa [Pi.add_apply, hij.ne] using hi
      have hmi : m' + Pi.single i (1 : ℕ) ≤ M := fun l ↦ by
        by_cases hli : l = i
        · subst hli; simpa [Pi.add_apply] using Nat.succ_le_of_lt hi'
        · simpa [Pi.add_apply, hli] using hm' l
      have hm_eq : fwdBoxIter q L m Y = schlesingerStep q L j (fwdBoxIter q L m' Y) := by
        rw [← haddj, fwdBoxIter, canonicalFwdWord_add_single_of_forall_zero hgtj',
          schlesingerWord_append]; rfl
      have hmi_eq := (ih hm' hi' (by omega)).symm
      have hf_eq : fwdBoxIter q L (m + Pi.single i (1 : ℕ)) Y =
          schlesingerStep q L j (fwdBoxIter q L (m' + Pi.single i (1 : ℕ)) Y) := by
        rw [show m + Pi.single i (1 : ℕ) = m' + Pi.single i (1 : ℕ) + Pi.single j (1 : ℕ) by
              rw [← haddj]; ac_rfl,
          fwdBoxIter, canonicalFwdWord_add_single_of_forall_zero hgtj_i,
          schlesingerWord_append]; rfl
      have hcij := canStep_of_canForwardBox hcan hmi (by
        have h1 : (m' + Pi.single i (1 : ℕ) : Fin d → ℕ) j = m' j := by
          simp [Pi.add_apply, hij.ne']
        exact h1.symm ▸ hj)
      have hcji := canStep_of_canForwardBox hcan hm hi
      rw [hmi_eq] at hcij; rw [hm_eq] at hcji
      rw [hm_eq, hf_eq, hmi_eq]
      exact (schlesingerStep_comm (hsep.schlesingerWord
        (canSchlesingerWord_canonicalFwdWord hcan hm'))
        (canStep_of_canForwardBox hcan hm' hi') (canStep_of_canForwardBox hcan hm' hj)
        hcij hcji).symm

private theorem schlesingerWord_map_inl_fwdBoxIter {q : Kˣ} {L : (Matrix n n K)ˣ}
    {M : Fin d → ℕ} {Y : Fin d → Matrix n n K} (hsep : HasSeparatedOrbits q Y)
    (hcan : CanForwardBox q L M Y) (u : List (Fin d)) (m₀ : Fin d → ℕ) (hm₀ : m₀ ≤ M)
    (hstay : ∀ k ≤ u.length, m₀ + (fun j ↦ (u.take k).count j) ≤ M) :
    schlesingerWord q L (u.map Sum.inl) (fwdBoxIter q L m₀ Y) =
      fwdBoxIter q L (m₀ + fun j ↦ u.count j) Y := by
  induction u generalizing m₀ with
  | nil => rw [List.map_nil, schlesingerWord_nil]; rfl
  | cons i u ih =>
    have h1 := hstay 1 (by simp)
    have hi : m₀ i < M i := by
      have := h1 i
      simp only [List.take_succ_cons, List.take_zero, List.count_cons_self,
        List.count_nil, Pi.add_apply] at this; omega
    have hm1 : m₀ + Pi.single i (1 : ℕ) ≤ M := fun j ↦ by
      have := h1 j; by_cases hji : j = i
      · subst hji; simp only [Pi.add_apply, Pi.single_eq_same]; omega
      · simp only [Pi.add_apply, Pi.single_eq_of_ne hji, add_zero]
        exact (Nat.le_add_right _ _).trans this
    have hstay' : ∀ k ≤ u.length,
        (m₀ + Pi.single i (1 : ℕ)) + (fun j ↦ (u.take k).count j) ≤ M := fun k hk j ↦ by
      have := hstay (k + 1) (by simp; omega) j
      simp only [List.take_succ_cons, List.count_cons, Pi.add_apply, Pi.single_apply,
        beq_iff_eq] at this ⊢
      by_cases hij : i = j
      · subst hij; simp only [ite_true] at this ⊢; omega
      · simp only [hij, Ne.symm hij, ite_false] at this ⊢; omega
    rw [List.map_cons, schlesingerWord_cons, schlesingerSignedStep, Sum.elim_inl,
      schlesingerStep_fwdBoxIter hsep hcan hm₀ hi, ih _ hm1 hstay']
    congr 1; funext j
    by_cases hij : i = j <;> simp [Pi.add_apply, List.count_cons, hij, add_right_comm, add_assoc]

/-! ### Finite time range `max_j |k_j| ≤ N` -/

/-- The discrete Schlesinger iterate `C(k)` for `k` in the finite range `max_j |k_j| ≤ N`. -/
noncomputable def schlesingerIter (q : Kˣ) (L : (Matrix n n K)ˣ) (N : ℕ) (k : Fin d → ℤ)
    (X : Fin d → Matrix n n K) : Fin d → Matrix n n K :=
  schlesingerWord q L (negCornerWord d N ++ canonicalFwdWord (boxOffset N k)) X

/-- Admissibility of `X` on the finite time range `max_j |k_j| ≤ N`. -/
def CanSchlesingerRange (q : Kˣ) (L : (Matrix n n K)ˣ) (N : ℕ)
    (X : Fin d → Matrix n n K) : Prop :=
  CanSchlesingerWord q L (negCornerWord d N) X ∧
    CanForwardBox q L (fun _ ↦ 2 * N) (schlesingerWord q L (negCornerWord d N) X)

/-- At `k = 0`, `schlesingerIter` recovers the initial tuple `X`. -/
theorem schlesingerIter_zero {q : Kˣ} {L : (Matrix n n K)ˣ} {N : ℕ}
    {X : Fin d → Matrix n n K} (hsep : HasSeparatedOrbits q X)
    (hcan : CanSchlesingerRange q L N X) : schlesingerIter q L N 0 X = X := by
  let u : List (Fin d) := (monomialWord (fun _ : Fin d ↦ N)).reverse
  have hrev : (negCornerWord d N).reverse.map Sum.swap = u.map Sum.inl := by
    simp [negCornerWord, u, List.map_reverse, Function.comp_def]
  have hcount : ∀ j : Fin d, u.count j = N := fun j ↦ by simp [u]
  have hstay : ∀ k ≤ u.length, (0 : Fin d → ℕ) + (fun j ↦ (u.take k).count j) ≤ fun _ ↦ 2 * N :=
    fun k _ j ↦ by
      simpa only [zero_add] using ((List.take_sublist k u).count_le j).trans
        (by rw [hcount j]; omega)
  have heq := schlesingerWord_map_inl_fwdBoxIter (hsep.schlesingerWord hcan.1) hcan.2
    u 0 (fun _ ↦ Nat.zero_le _) hstay
  have h0 : fwdBoxIter q L (0 : Fin d → ℕ) (schlesingerWord q L (negCornerWord d N) X) =
      schlesingerWord q L (negCornerWord d N) X := by simp [fwdBoxIter]
  rw [h0, zero_add, show (fun j ↦ u.count j) = boxOffset N 0 from funext fun j ↦ by
    simp [hcount j, boxOffset]] at heq
  rw [schlesingerIter, schlesingerWord_append, ← fwdBoxIter, ← heq, ← hrev]
  exact (canSchlesingerWord_and_eq_reverse_map_swap hcan.1).2

/-- Forward step admissibility and evaluation on `schlesingerIter`. -/
theorem canSchlesingerStep_and_eq_schlesingerIter {q : Kˣ} {L : (Matrix n n K)ˣ} {N : ℕ}
    {X : Fin d → Matrix n n K} (hsep : HasSeparatedOrbits q X)
    (hcan : CanSchlesingerRange q L N X) {k : Fin d → ℤ} {i : Fin d}
    (hk : ∀ j, |k j| ≤ (N : ℤ))
    (hki : ∀ j, |(k + Pi.single i (1 : ℤ) : Fin d → ℤ) j| ≤ (N : ℤ)) :
    CanSchlesingerStep q L i (schlesingerIter q L N k X) ∧
      schlesingerStep q L i (schlesingerIter q L N k X) =
        schlesingerIter q L N (k + Pi.single i (1 : ℤ)) X := by
  have hi : boxOffset N k i < 2 * N := by
    have h1 := abs_le.mp (hk i)
    have h2 := abs_le.mp (by simpa [Pi.add_apply] using hki i)
    dsimp [boxOffset]; omega
  have hadd : boxOffset N k + Pi.single i (1 : ℕ) = boxOffset N (k + Pi.single i (1 : ℤ)) :=
    funext fun j ↦ by
      have := abs_le.mp (hk j); by_cases hji : j = i
      · subst hji; dsimp [boxOffset]
        simp only [Pi.single_eq_same]; omega
      · dsimp [boxOffset]; simp [hji]
  have hiter : schlesingerIter q L N k X =
      fwdBoxIter q L (boxOffset N k) (schlesingerWord q L (negCornerWord d N) X) := by
    rw [schlesingerIter, schlesingerWord_append, fwdBoxIter]
  refine ⟨by rw [hiter]; exact canStep_of_canForwardBox hcan.2 (boxOffset_le hk) hi, ?_⟩
  rw [hiter, schlesingerIter, schlesingerWord_append, ← fwdBoxIter,
    schlesingerStep_fwdBoxIter (hsep.schlesingerWord hcan.1) hcan.2 (boxOffset_le hk) hi, hadd]

/-- Backward step admissibility and evaluation on `schlesingerIter`. -/
theorem canSchlesingerStepInv_and_eq_schlesingerIter {q : Kˣ} {L : (Matrix n n K)ˣ} {N : ℕ}
    {X : Fin d → Matrix n n K} (hsep : HasSeparatedOrbits q X)
    (hcan : CanSchlesingerRange q L N X) {k : Fin d → ℤ} {i : Fin d}
    (hk : ∀ j, |k j| ≤ (N : ℤ))
    (hki : ∀ j, |(k - Pi.single i (1 : ℤ) : Fin d → ℤ) j| ≤ (N : ℤ)) :
    CanSchlesingerStepInv q L i (schlesingerIter q L N k X) ∧
      schlesingerStepInv q L i (schlesingerIter q L N k X) =
        schlesingerIter q L N (k - Pi.single i (1 : ℤ)) X := by
  obtain ⟨hc, heq⟩ := canSchlesingerStep_and_eq_schlesingerIter hsep hcan hki
    (by rw [sub_add_cancel]; exact hk)
  rw [sub_add_cancel] at heq; rw [← heq]
  exact ⟨canSchlesingerStepInv_schlesingerStep q L i hc,
    schlesingerStepInv_schlesingerStep q L i hc⟩

/-- **Path independence on the finite time range.** Any word staying in `max_j |k_j| ≤ N` is
admissible on `schlesingerIter q L N k X` and lands at `k + schlesingerWordDisp w`. -/
theorem canSchlesingerWord_and_eq_schlesingerIter {q : Kˣ} {L : (Matrix n n K)ˣ} {N : ℕ}
    {X : Fin d → Matrix n n K} (hsep : HasSeparatedOrbits q X)
    (hcan : CanSchlesingerRange q L N X) {k : Fin d → ℤ} {w : List (Fin d ⊕ Fin d)}
    (hw : WordStaysInRange N k w) :
    CanSchlesingerWord q L w (schlesingerIter q L N k X) ∧
      schlesingerWord q L w (schlesingerIter q L N k X) =
        schlesingerIter q L N (k + schlesingerWordDisp w) X := by
  induction w generalizing k with
  | nil => simp
  | cons s w ih =>
    obtain ⟨hk, hw'⟩ := hw
    have hk' : ∀ j, |(k + signedStepDisp s) j| ≤ (N : ℤ) := by
      cases w with | nil => exact hw' | cons _ _ => exact hw'.1
    have hs : CanSchlesingerSignedStep q L s (schlesingerIter q L N k X) ∧
        schlesingerSignedStep q L s (schlesingerIter q L N k X) =
          schlesingerIter q L N (k + signedStepDisp s) X := by
      cases s with
      | inl _ => exact canSchlesingerStep_and_eq_schlesingerIter hsep hcan hk hk'
      | inr i =>
        have hneg : Pi.single i (-1 : ℤ) = -(Pi.single i (1 : ℤ) : Fin d → ℤ) := by
          ext j; by_cases hji : j = i <;> simp [hji]
        have hk'' : ∀ j, |(k - Pi.single i (1 : ℤ) : Fin d → ℤ) j| ≤ (N : ℤ) := by
          simpa [signedStepDisp, hneg, sub_eq_add_neg] using hk'
        simpa [CanSchlesingerSignedStep, schlesingerSignedStep, signedStepDisp, hneg,
          sub_eq_add_neg] using canSchlesingerStepInv_and_eq_schlesingerIter hsep hcan hk hk''
    obtain ⟨hwc, hweq⟩ := ih hw'
    exact ⟨⟨hs.1, by rw [hs.2]; exact hwc⟩,
      by rw [schlesingerWord_cons, hs.2, hweq, schlesingerWordDisp_cons, add_assoc]⟩

/-- Characteristic polynomials of `schlesingerIter`: `Sp C_j(k) = q ^ (-k_j) Sp X_j`. -/
theorem charpoly_schlesingerIter {q : Kˣ} {L : (Matrix n n K)ˣ} {N : ℕ}
    {X : Fin d → Matrix n n K} (hcan : CanSchlesingerRange q L N X)
    {k : Fin d → ℤ} (hk : ∀ j, |k j| ≤ (N : ℤ)) (j : Fin d) :
    (schlesingerIter q L N k X j).charpoly = (((q ^ (-k j) : Kˣ) : K) • X j).charpoly := by
  have hdisp : schlesingerWordDisp (negCornerWord d N ++ canonicalFwdWord (boxOffset N k)) j =
      k j := by
    rw [schlesingerWordDisp_append, Pi.add_apply, negCornerWord,
      schlesingerWordDisp_map_apply (monomialWord (fun _ : Fin d ↦ N)) Sum.inr (fun _ ↦ -1)
        (fun i j ↦ by simp [signedStepDisp, Pi.single_apply]),
      canonicalFwdWord, schlesingerWordDisp_map_apply (monomialWord (boxOffset N k)) Sum.inl
        (fun _ ↦ 1) (fun i j ↦ by simp [signedStepDisp, Pi.single_apply]),
      count_monomialWord, count_monomialWord]
    have := abs_le.mp (hk j); dsimp [boxOffset]; omega
  have hc := (canSchlesingerWord_append q L _ _ X).mpr
    ⟨hcan.1, canSchlesingerWord_canonicalFwdWord hcan.2 (boxOffset_le hk)⟩
  rw [schlesingerIter, charpoly_schlesingerWord hc j, hdisp]

/-- The discrete Schlesinger step equation holds for all `k` and `k + e_i` in range `N`. -/
theorem charmatrixProd_mul_map_C_mul_charmatrixProd_schlesingerIter {q : Kˣ}
    {L : (Matrix n n K)ˣ} {N : ℕ} {X : Fin d → Matrix n n K}
    (hsep : HasSeparatedOrbits q X) (hcan : CanSchlesingerRange q L N X)
    {k : Fin d → ℤ} {i : Fin d} (hk : ∀ j, |k j| ≤ (N : ℤ))
    (hki : ∀ j, |(k + Pi.single i (1 : ℤ) : Fin d → ℤ) j| ≤ (N : ℤ)) :
    charmatrixProd (fun r : Fin (d - i.val) ↦
        ((q⁻¹ : Kˣ) : K) • schlesingerIter q L N k X ⟨i.val + r.val, by omega⟩) *
      (L : Matrix n n K).map C *
      charmatrixProd (fun r : Fin i.val ↦ schlesingerIter q L N k X ⟨r.val, by omega⟩) =
    charmatrixProd (fun r : Fin (d - (i.val + 1)) ↦
        ((q⁻¹ : Kˣ) : K) •
          schlesingerIter q L N (k + Pi.single i (1 : ℤ)) X ⟨i.val + 1 + r.val, by omega⟩) *
      (L : Matrix n n K).map C *
      charmatrixProd (fun r : Fin (i.val + 1) ↦
        schlesingerIter q L N (k + Pi.single i (1 : ℤ)) X ⟨r.val, by omega⟩) := by
  obtain ⟨hc, heq⟩ := canSchlesingerStep_and_eq_schlesingerIter hsep hcan hk hki
  rw [← heq]
  exact charmatrixProd_mul_map_C_mul_charmatrixProd_schlesingerStep q L i hc

omit [NeZero d] in
private theorem sum_natAbs_step {k : Fin d → ℤ} {i : Fin d} {s : ℤ}
    (h : (k i + s).natAbs + 1 = (k i).natAbs) :
    (∑ j : Fin d, ((k + Pi.single i s : Fin d → ℤ) j).natAbs) + 1 = ∑ j : Fin d, (k j).natAbs := by
  have h1 := Finset.sum_erase_add Finset.univ
    (fun j ↦ ((k + Pi.single i s : Fin d → ℤ) j).natAbs) (Finset.mem_univ i)
  have h2 := Finset.sum_erase_add Finset.univ (fun j ↦ (k j).natAbs) (Finset.mem_univ i)
  have he : ∑ j ∈ Finset.univ.erase i, ((k + Pi.single i s : Fin d → ℤ) j).natAbs =
      ∑ j ∈ Finset.univ.erase i, (k j).natAbs :=
    Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
  rw [← h1, ← h2, he, show ((k + Pi.single i s : Fin d → ℤ) i).natAbs = (k i + s).natAbs by simp,
    add_assoc, h]

/-- **Uniqueness on the finite time range.** Any family satisfying the initial condition,
shifted characteristic polynomials, and step equations on `max_j |k_j| ≤ N` equals
`schlesingerIter q L N`. -/
theorem schlesingerIter_unique {q : Kˣ} {L : (Matrix n n K)ˣ} {N : ℕ}
    {X : Fin d → Matrix n n K} (hsep : HasSeparatedOrbits q X)
    (hcan : CanSchlesingerRange q L N X) (Y : (Fin d → ℤ) → (Fin d → Matrix n n K))
    (hY0 : Y 0 = X)
    (hchar : ∀ k, (∀ j, |k j| ≤ (N : ℤ)) → ∀ j,
      (Y k j).charpoly = (((q ^ (-k j) : Kˣ) : K) • X j).charpoly)
    (hstep : ∀ k (i : Fin d), (∀ j, |k j| ≤ (N : ℤ)) →
      (∀ j, |(k + Pi.single i (1 : ℤ) : Fin d → ℤ) j| ≤ (N : ℤ)) →
      charmatrixProd (fun r : Fin (d - i.val) ↦ ((q⁻¹ : Kˣ) : K) • Y k ⟨i.val + r.val, by omega⟩) *
        (L : Matrix n n K).map C * charmatrixProd (fun r : Fin i.val ↦ Y k ⟨r.val, by omega⟩) =
      charmatrixProd (fun r : Fin (d - (i.val + 1)) ↦
          ((q⁻¹ : Kˣ) : K) • Y (k + Pi.single i (1 : ℤ)) ⟨i.val + 1 + r.val, by omega⟩) *
        (L : Matrix n n K).map C *
        charmatrixProd (fun r : Fin (i.val + 1) ↦ Y (k + Pi.single i (1 : ℤ)) ⟨r.val, by omega⟩))
    {k : Fin d → ℤ} (hk : ∀ j, |k j| ≤ (N : ℤ)) :
    Y k = schlesingerIter q L N k X := by
  induction hs : (∑ j : Fin d, (k j).natAbs) generalizing k with
  | zero =>
    rw [show k = 0 from funext fun j ↦
      Int.natAbs_eq_zero.mp (Finset.sum_eq_zero_iff.mp hs j (Finset.mem_univ j)),
      hY0, schlesingerIter_zero hsep hcan]
  | succ m ih =>
    obtain ⟨i, hi⟩ : ∃ i : Fin d, k i ≠ 0 := by by_contra h; push Not at h; simp [h] at hs
    let s : ℤ := if k i < 0 then 1 else -1
    let k' : Fin d → ℤ := k + Pi.single i s
    have hk' : ∀ j, |k' j| ≤ (N : ℤ) := fun j ↦ by
      by_cases hji : j = i
      · subst hji; have := abs_le.mp (hk j); dsimp only [k', s, Pi.add_apply]
        rw [Pi.single_eq_same]; split_ifs <;> exact abs_le.mpr (by constructor <;> omega)
      · simp [k', hji, hk j]
    have hprev := ih hk' (Nat.succ.inj ((sum_natAbs_step (k := k) (i := i) (s := s)
      (by dsimp [s]; split_ifs <;> omega)).trans hs))
    have hsk' := hsep.of_shift (fun j ↦ -k' j) (charpoly_schlesingerIter hcan hk')
    have hch_s (j : Fin d) : (Y k j).charpoly =
        (if j = i then ((q ^ s : Kˣ) : K) • schlesingerIter q L N k' X j
         else schlesingerIter q L N k' X j).charpoly := by
      rw [hchar k hk j]; by_cases hji : j = i
      · subst hji; rw [ite_eq_left rfl, charpoly_smul_congr (charpoly_schlesingerIter hcan hk' j),
          smul_smul, ← Units.val_mul, ← _root_.zpow_add]
        simp only [k', Pi.add_apply, Pi.single_eq_same, neg_add, ← add_assoc,
          add_comm s (-k j), add_neg_cancel_right]
      · simp [k', hji, charpoly_schlesingerIter hcan hk' j]
    by_cases hneg : k i < 0
    · have hs1 : s = 1 := ite_eq_left hneg
      have hk1 : k + Pi.single i (1 : ℤ) = k' := by simp [k', hs1]
      have hk2 : k' - Pi.single i (1 : ℤ) = k := by rw [← hk1, add_sub_cancel_right]
      have hinv := canSchlesingerStepInv_and_eq_schlesingerIter hsep hcan hk' (hk2.symm ▸ hk)
      have heq_s := hstep k i hk (hk1.symm ▸ hk')
      rw [hk1, hprev] at heq_s; rw [hk2] at hinv; rw [← hinv.2]
      exact schlesingerStepInv_unique hsk' hinv.1 heq_s.symm (by simpa [hs1] using hch_s)
    · have hs1 : s = -1 := ite_eq_right hneg
      have hk1 : k' + Pi.single i (1 : ℤ) = k := funext fun j ↦ by
        by_cases hji : j = i <;> simp [k', hs1, hji]
      have hfwd := canSchlesingerStep_and_eq_schlesingerIter hsep hcan hk' (hk1.symm ▸ hk)
      have heq_s := hstep k' i hk' (hk1.symm ▸ hk)
      rw [hprev, hk1] at heq_s; rw [hk1] at hfwd; rw [← hfwd.2]
      exact schlesingerStep_unique hsk' hfwd.1 heq_s
        (by simpa [hs1, _root_.zpow_neg_one] using hch_s)

/-! ### Zariski-open domain and rationality -/

/-- The basic Zariski-open domain of initial tuples admissible on `max_j |k_j| ≤ N`. -/
def schlesingerRangeDomain (q : Kˣ) (L : (Matrix n n K)ˣ) (d N : ℕ) [NeZero d] :
    Set (Fin d × n × n → K) :=
  {x | MvPolynomial.eval x (schlesingerRangeDenom q L N) ≠ 0}

/-- The complement of `schlesingerRangeDomain` is Zariski-closed. -/
theorem isClosed_compl_schlesingerRangeDomain (q : Kˣ) (L : (Matrix n n K)ˣ) (d N : ℕ) [NeZero d] :
    (MvPolynomial.zariskiClosure K).IsClosed (schlesingerRangeDomain q L d N)ᶜ := by
  have heq : (schlesingerRangeDomain q L d N)ᶜ =
      MvPolynomial.zeroLocus K (Ideal.span {schlesingerRangeDenom q L N}) := by
    ext x; simp [schlesingerRangeDomain, MvPolynomial.zeroLocus_span, MvPolynomial.aeval_def]
  rw [heq]; exact MvPolynomial.zariskiClosure_isClosed_zeroLocus _

/-- A matrix tuple lies in `schlesingerRangeDomain` iff `CanSchlesingerRange`. -/
@[simp] theorem mem_schlesingerRangeDomain_iff (q : Kˣ) (L : (Matrix n n K)ˣ) (N : ℕ)
    (X : Fin d → Matrix n n K) :
    matrixTupleCoords (Fin d) n n K X ∈ schlesingerRangeDomain q L d N ↔
      CanSchlesingerRange q L N X := by
  simp only [schlesingerRangeDomain, Set.mem_ofPred_eq, schlesingerRangeDenom, map_mul,
    mul_ne_zero_iff, map_prod, Finset.prod_ne_zero_iff, Finset.mem_filter, Finset.mem_univ,
    true_and, ← RationalMapPresentation.mem_dom_iff, mem_dom_schlesingerWordPresentation_iff,
    canSchlesingerWord_append, CanSchlesingerRange, CanForwardBox]
  refine and_congr_right fun hn ↦ ⟨fun h m hm i hi ↦
    (h (fun j ↦ ⟨m j, Nat.lt_succ_of_le (hm j)⟩, i) hi).2,
    fun h p hp ↦ ⟨hn, h (fun j ↦ (p.1 j : ℕ)) (fun j ↦ Nat.le_of_lt_succ (p.1 j).isLt) p.2 hp⟩⟩

/-- On `CanSchlesingerRange q L N`, `schlesingerIterPresentation k` evaluates to
`schlesingerIter q L N k X`. -/
theorem eval_schlesingerIterPresentation {q : Kˣ} {L : (Matrix n n K)ˣ} {N : ℕ}
    {X : Fin d → Matrix n n K} (hcan : CanSchlesingerRange q L N X)
    {k : Fin d → ℤ} (hk : ∀ j, |k j| ≤ (N : ℤ)) :
    matrixTupleCoords (Fin d) n n K X ∈ (schlesingerIterPresentation q L N k).dom ∧
      (schlesingerIterPresentation q L N k).eval (matrixTupleCoords (Fin d) n n K X) =
        matrixTupleCoords (Fin d) n n K (schlesingerIter q L N k X) := by
  have hc := (canSchlesingerWord_append q L _ _ X).mpr
    ⟨hcan.1, canSchlesingerWord_canonicalFwdWord hcan.2 (boxOffset_le hk)⟩
  exact ⟨(mem_dom_schlesingerWordPresentation_iff q L _ X).mpr hc,
    eval_schlesingerWordPresentation q L _ hc⟩

end Field

end Units
