/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.LTheory.SplitQuadraticForm.Basic

/-!
# Stable isometry of split quadratic forms

Two nonsingular `X`-simple split `ε`-quadratic forms, of possibly different ranks, are stably
isometric when they become simply isometric after adding hyperbolic forms. This is an equivalence
relation compatible with block sums and negation: the hyperbolic forms added on both sides are
combined by block sums, `H_m ⊕ H_n ≅ H_(m + n)`, and `-H ≅ H`. It is the relation of having the
same class in the even L-group, by `TauCeti.EvenLGroup.mk_eq_mk_iff`.

## Main definitions

* `TauCeti.SplitQuadraticForm.IsStablyIsometric`: isometry after adding hyperbolic forms.

## Main results

* `TauCeti.SplitQuadraticForm.IsStablyIsometric.refl`,
  `TauCeti.SplitQuadraticForm.IsStablyIsometric.symm`,
  `TauCeti.SplitQuadraticForm.IsStablyIsometric.trans`: stable isometry is an equivalence
  relation.
* `TauCeti.SplitQuadraticForm.IsStablyIsometric.sum`,
  `TauCeti.SplitQuadraticForm.IsStablyIsometric.neg`: stable isometry is compatible with block
  sums and negation.

## References

* C. T. C. Wall, *Surgery on Compact Manifolds*, second edition (1999), §5.
-/

public section

noncomputable section

namespace TauCeti.SplitQuadraticForm

variable {R : Type*} [Ring R] [StarRing R] {ε : ℤˣ} {X : Decoration R} {r s t : ℕ}

/-- Two forms, of possibly different ranks, are **stably isometric** when they become simply
isometric after adding hyperbolic forms. -/
def IsStablyIsometric (F : SplitQuadraticForm R ε X r) (G : SplitQuadraticForm R ε X s) : Prop :=
  ∃ m n : ℕ, IsSimplyIsometric X ε (F.sum (hyperbolic R ε X m)).ψ (G.sum (hyperbolic R ε X n)).ψ

/-- The defining property of `TauCeti.SplitQuadraticForm.IsStablyIsometric`. -/
theorem isStablyIsometric_def {F : SplitQuadraticForm R ε X r}
    {G : SplitQuadraticForm R ε X s} :
    F.IsStablyIsometric G ↔ ∃ m n : ℕ,
      IsSimplyIsometric X ε (F.sum (hyperbolic R ε X m)).ψ (G.sum (hyperbolic R ε X n)).ψ :=
  Iff.rfl

/-- Forms with simply isometric matrices are stably isometric. -/
theorem IsStablyIsometric.of_isSimplyIsometric {F : SplitQuadraticForm R ε X r}
    {G : SplitQuadraticForm R ε X s} (h : IsSimplyIsometric X ε F.ψ G.ψ) :
    F.IsStablyIsometric G :=
  ⟨0, 0, (isSimplyIsometric_sum F _).trans <|
    (h.fromBlocks (.refl _)).trans (isSimplyIsometric_sum G _).symm⟩

/-- Stable isometry is reflexive. -/
@[refl]
theorem IsStablyIsometric.refl (F : SplitQuadraticForm R ε X r) : F.IsStablyIsometric F :=
  .of_isSimplyIsometric (.refl _)

/-- Stable isometry is symmetric. -/
@[symm]
theorem IsStablyIsometric.symm {F : SplitQuadraticForm R ε X r}
    {G : SplitQuadraticForm R ε X s} (h : F.IsStablyIsometric G) : G.IsStablyIsometric F := by
  obtain ⟨m, n, h⟩ := h
  exact ⟨n, m, h.symm⟩

/-- Stable isometry is transitive: from `F ⊕ H_m ≅ G ⊕ H_n` and `G ⊕ H_m' ≅ K ⊕ H_n'`,
`F ⊕ H_m ⊕ H_m' ≅ G ⊕ H_m' ⊕ H_n ≅ K ⊕ H_n' ⊕ H_n`. -/
@[trans]
theorem IsStablyIsometric.trans {F : SplitQuadraticForm R ε X r} {G : SplitQuadraticForm R ε X s}
    {K : SplitQuadraticForm R ε X t} (h : F.IsStablyIsometric G) (h' : G.IsStablyIsometric K) :
    F.IsStablyIsometric K := by
  obtain ⟨m, n, h⟩ := h
  obtain ⟨m', n', h'⟩ := h'
  have hH := isSimplyIsometric_hyperbolic_sum_hyperbolic (R := R) (ε := ε) (X := X)
  exact ⟨m + m', n' + n,
    (isSimplyIsometric_sum_sum (.refl F.ψ) (hH m m').symm).trans <|
      (isSimplyIsometric_sum_assoc F _ _).symm.trans <|
        (isSimplyIsometric_sum_sum h (.refl _)).trans <|
          (isSimplyIsometric_sum_assoc G _ _).trans <|
            (isSimplyIsometric_sum_sum (.refl G.ψ) (isSimplyIsometric_sum_comm _ _)).trans <|
              (isSimplyIsometric_sum_assoc G _ _).symm.trans <|
                (isSimplyIsometric_sum_sum h' (.refl _)).trans <|
                  (isSimplyIsometric_sum_assoc K _ _).trans
                    (isSimplyIsometric_sum_sum (.refl K.ψ) (hH n' n))⟩

/-- Stable isometry is compatible with block sums: the hyperbolic forms added to the two summands
are moved together by `TauCeti.SplitQuadraticForm.isSimplyIsometric_sum_sum_sum_comm`. -/
theorem IsStablyIsometric.sum {r' s' : ℕ} {F : SplitQuadraticForm R ε X r}
    {F' : SplitQuadraticForm R ε X r'} {G : SplitQuadraticForm R ε X s}
    {G' : SplitQuadraticForm R ε X s'} (h : F.IsStablyIsometric F')
    (h' : G.IsStablyIsometric G') : (F.sum G).IsStablyIsometric (F'.sum G') := by
  obtain ⟨m, n, h⟩ := h
  obtain ⟨m', n', h'⟩ := h'
  have hH := isSimplyIsometric_hyperbolic_sum_hyperbolic (R := R) (ε := ε) (X := X)
  exact ⟨m + m', n + n',
    (isSimplyIsometric_sum_sum (.refl _) (hH m m').symm).trans <|
      (isSimplyIsometric_sum_sum_sum_comm F G _ _).trans <|
        (isSimplyIsometric_sum_sum h h').trans <|
          (isSimplyIsometric_sum_sum_sum_comm F' _ G' _).trans
            (isSimplyIsometric_sum_sum (.refl _) (hH n n'))⟩

/-- Negation preserves stable isometry, since the negative of a hyperbolic form is simply isometric
to it. -/
theorem IsStablyIsometric.neg {F : SplitQuadraticForm R ε X r} {G : SplitQuadraticForm R ε X s}
    (h : F.IsStablyIsometric G) : (-F).IsStablyIsometric (-G) := by
  obtain ⟨m, n, h⟩ := h
  have h' := h.neg
  rw [← neg_ψ, ← neg_ψ, neg_sum, neg_sum] at h'
  exact ⟨m, n,
    (isSimplyIsometric_sum_sum (.refl _) (isSimplyIsometric_neg_hyperbolic m).symm).trans
      (h'.trans (isSimplyIsometric_sum_sum (.refl _) (isSimplyIsometric_neg_hyperbolic n)))⟩

end TauCeti.SplitQuadraticForm
