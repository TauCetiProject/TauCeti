/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.Inequalities
public import TauCeti.Combinatorics.AssociationScheme.Johnson
public import TauCeti.Combinatorics.SetFamily.InclusionMatrix
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Finset.Card
import TauCeti.Data.Matrix.DotProduct

/-!
# Delsarte designs in association schemes

A Delsarte `t`-design in a symmetric association scheme is a subset whose inner distribution
has vanishing transform on the first `t` primitive idempotents. This file defines
`TauCeti.IsDesign`, characterizes designs by an orthogonality condition on the column space of
`E_0 + ⋯ + E_t`, and identifies the designs of the Johnson scheme `J(α, k)`, with its primitive
idempotents in standard order, with the families whose `t`-subsets are contained in a constant
number of blocks.

## Main definitions

* `TauCeti.IsDesign`: a Delsarte `t`-design in an association scheme.

## Main results

* `TauCeti.isDesign_def`: unfolds `TauCeti.IsDesign` to its defining condition.
* `TauCeti.isDesign_iff_forall_mulVec_eq_zero`: a subset is a Delsarte `t`-design exactly when
  every primitive idempotent of positive index at most `t` kills its characteristic vector.
* `TauCeti.isDesign_iff_sum_Iic_mulVec_eq`: a subset is a Delsarte `t`-design exactly when
  the sum of the first `t + 1` primitive idempotents has the same action on its
  characteristic vector as `E_0`.
* `TauCeti.isDesign_iff_forall_sum_eq`: a subset is a Delsarte `t`-design exactly when it has
  the ambient density against every function in the column space of `E_0 + ⋯ + E_t`.
* `TauCeti.isDesign_johnson_iff`: in the Johnson scheme on the `k`-subsets of a finite type `α`
  with `2k ≤ |α|` and primitive idempotents in standard order (`E_0 + ⋯ + E_j` projects onto the
  span of the inclusion rows of the `j`-subsets), a family is a Delsarte `t`-design (for `t ≤ k`)
  exactly when every `t`-subset lies in the same number of members of the family.

## References

* W. J. Martin and H. Tanaka, *Commutative association schemes*, European J. Combin. 30 (2009),
  1497–1525, §5, Example 5.1.
-/

public section

noncomputable section

open Finset Matrix

namespace TauCeti

variable {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}

/-- A subset `Y` of a scheme is a Delsarte `t`-design when the transform `aQ` of its inner
distribution vanishes on the primitive idempotents of index `1 ≤ j ≤ t`. -/
def IsDesign (rel : X → X → Fin (d + 1)) (E : Fin (d + 1) → Matrix X X ℝ) (t : ℕ)
    (Y : Finset X) : Prop :=
  ∀ j : Fin (d + 1), 1 ≤ (j : ℕ) → (j : ℕ) ≤ t →
    ∑ i, innerDistribution rel Y i * dualEigenmatrix rel E i j = 0

omit [DecidableEq X] in
/-- Unfolds `IsDesign` to its defining condition. -/
theorem isDesign_def (rel : X → X → Fin (d + 1)) (E : Fin (d + 1) → Matrix X X ℝ) (t : ℕ)
    (Y : Finset X) :
    IsDesign rel E t Y ↔
      ∀ j : Fin (d + 1), 1 ≤ (j : ℕ) → (j : ℕ) ≤ t →
        ∑ i, innerDistribution rel Y i * dualEigenmatrix rel E i j = 0 :=
  Iff.rfl

/-- A subset `Y` of a scheme is a Delsarte `t`-design exactly when every primitive idempotent
of positive index at most `t` kills its characteristic vector. -/
theorem isDesign_iff_forall_mulVec_eq_zero {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) {t : ℕ} (Y : Finset X) :
    IsDesign rel E t Y ↔
      ∀ j : Fin (d + 1), 1 ≤ (j : ℕ) → (j : ℕ) ≤ t →
        E j *ᵥ (fun x : X => if x ∈ Y then (1 : ℝ) else 0) = 0 := by
  constructor
  · intro hdes j hj1 hjt
    exact ((sum_innerDistribution_mul_dualEigenmatrix_nonneg h hE Y j).2).mp
      (hdes j hj1 hjt)
  · intro hzero j hj1 hjt
    exact ((sum_innerDistribution_mul_dualEigenmatrix_nonneg h hE Y j).2).mpr
      (hzero j hj1 hjt)

/-- The sum of the primitive idempotents in `Iic t'` is symmetric. -/
private lemma sum_Iic_isSymm {rel : X → X → Fin (d + 1)} (h : IsAssocScheme rel)
    {E : Fin (d + 1) → Matrix X X ℝ} (hE : IsPrimitiveIdempotents rel E)
    (t' : Fin (d + 1)) :
    (∑ l ∈ Finset.Iic t', E l).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun l _ => hE.transpose_eq_self h l

/-- The sum of the primitive idempotents in `Iic t'` is idempotent. -/
private lemma sum_Iic_mul_self {rel : X → X → Fin (d + 1)}
    {E : Fin (d + 1) → Matrix X X ℝ} (hE : IsPrimitiveIdempotents rel E)
    (t' : Fin (d + 1)) :
    (∑ l ∈ Finset.Iic t', E l) * (∑ l ∈ Finset.Iic t', E l) =
      ∑ l ∈ Finset.Iic t', E l := by
  simpa using
    (hE.complete.toOrthogonalIdempotents.isIdempotentElem_sum (s := Finset.Iic t')).eq

/-- Multiplying the sum of the primitive idempotents in `Iic t'` by `E 0` returns `E 0`. -/
private lemma sum_Iic_mul_apply_zero {rel : X → X → Fin (d + 1)}
    {E : Fin (d + 1) → Matrix X X ℝ} (hE : IsPrimitiveIdempotents rel E)
    (t' : Fin (d + 1)) :
    (∑ l ∈ Finset.Iic t', E l) * E 0 = E 0 := by
  rw [Finset.sum_mul]
  calc ∑ l ∈ Finset.Iic t', E l * E 0
      = E 0 * E 0 := Finset.sum_eq_single 0 (fun l _ hne => by
          simpa [hne] using hE.complete.toOrthogonalIdempotents.mul_eq l 0)
          (fun h0 => (h0 (by simp)).elim)
    _ = E 0 := (hE.complete.idem 0).eq

/-- The sum over `Iic t'` acts on the characteristic vector of `Y` as `E 0` exactly when all
the summands of positive index kill it. -/
private lemma sum_Iic_mulVec_eq_apply_zero_iff
    {rel : X → X → Fin (d + 1)} {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) (t' : Fin (d + 1)) (Y : Finset X) :
    (∑ l ∈ Finset.Iic t', E l) *ᵥ (fun x : X => if x ∈ Y then (1 : ℝ) else 0) =
        E 0 *ᵥ (fun x : X => if x ∈ Y then (1 : ℝ) else 0) ↔
      ∀ l ∈ Finset.Iic t', l ≠ 0 →
        E l *ᵥ (fun x : X => if x ∈ Y then (1 : ℝ) else 0) = 0 := by
  classical
  constructor
  · intro hEq l hl hl0
    have h1 := congrArg (fun v : X → ℝ => E l *ᵥ v) hEq
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h1
    have hlP : E l * (∑ l' ∈ Finset.Iic t', E l') = E l :=
      hE.complete.toOrthogonalIdempotents.mul_sum_of_mem hl
    have hl0' : E l * E 0 = 0 := by
      simpa [hl0] using hE.complete.toOrthogonalIdempotents.mul_eq l 0
    simpa [hlP, hl0'] using h1
  · intro hzero
    rw [Matrix.sum_mulVec]
    exact Finset.sum_eq_single 0 (fun l hl hne => hzero l hl hne)
      (fun h0 => (h0 (by simp)).elim)

/-- `E 0` sends the characteristic vector of `Y` to the constant density `|Y| / |X|`. -/
private lemma apply_zero_mulVec_indicator {rel : X → X → Fin (d + 1)}
    {E : Fin (d + 1) → Matrix X X ℝ} (hE : IsPrimitiveIdempotents rel E) (Y : Finset X) :
    E 0 *ᵥ (fun x => if x ∈ Y then (1 : ℝ) else 0) =
      fun _ : X => (#Y : ℝ) / (Fintype.card X : ℝ) := by
  funext x
  rw [hE.apply_zero, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  simp only [Matrix.of_const_mulVec, one_mul, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.univ_inter]
  rw [div_eq_mul_inv, mul_comm]

/-- Pairing the centered characteristic vector of `Y` with `f` gives the difference between
the sample sum and the ambient density times the full sum. -/
private lemma dotProduct_indicator_sub_apply_zero {rel : X → X → Fin (d + 1)}
    {E : Fin (d + 1) → Matrix X X ℝ} (hE : IsPrimitiveIdempotents rel E) (Y : Finset X)
    (f : X → ℝ) :
    (((fun x : X => if x ∈ Y then (1 : ℝ) else 0) -
        (E 0 *ᵥ (fun x : X => if x ∈ Y then (1 : ℝ) else 0))) ⬝ᵥ f) =
      (∑ x ∈ Y, f x) - (#Y : ℝ) / (Fintype.card X : ℝ) * ∑ x, f x := by
  rw [apply_zero_mulVec_indicator hE Y]
  simp only [Pi.sub_apply, dotProduct, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · have hχsum : (∑ x : X, (if x ∈ Y then (1 : ℝ) else 0) * f x) = ∑ x ∈ Y, f x := by
      simp only [ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_filter]
      simp
    rw [hχsum]
  · rw [Finset.mul_sum]

/-- A subset `Y` of a scheme is a Delsarte `t`-design exactly when the sum of the first
`t + 1` primitive idempotents has the same action on its characteristic vector as `E_0`. -/
theorem isDesign_iff_sum_Iic_mulVec_eq {rel : X → X → Fin (d + 1)} (h : IsAssocScheme rel)
    {E : Fin (d + 1) → Matrix X X ℝ} (hE : IsPrimitiveIdempotents rel E)
    {t : ℕ} (ht : t ≤ d) (Y : Finset X) :
    IsDesign rel E t Y ↔
      (∑ l ∈ Finset.Iic (⟨t, Nat.lt_succ_of_le ht⟩ : Fin (d + 1)), E l) *ᵥ
          (fun x : X => if x ∈ Y then (1 : ℝ) else 0) =
        E 0 *ᵥ (fun x : X => if x ∈ Y then (1 : ℝ) else 0) := by
  rw [sum_Iic_mulVec_eq_apply_zero_iff hE]
  constructor
  · intro hdes l hl hl0
    have hl1 : 1 ≤ (l : ℕ) := by
      rw [Nat.one_le_iff_ne_zero]
      intro hval
      exact hl0 (Fin.ext (by simpa using hval))
    have hlt : (l : ℕ) ≤ t := by
      exact Fin.le_def.mp (Finset.mem_Iic.mp hl)
    exact ((sum_innerDistribution_mul_dualEigenmatrix_nonneg h hE Y l).2).mp
      (hdes l hl1 hlt)
  · intro hzero l hl1 hlt
    have hmem : l ∈ Finset.Iic (⟨t, Nat.lt_succ_of_le ht⟩ : Fin (d + 1)) := by
      simp only [Finset.mem_Iic, Fin.le_def]
      exact hlt
    have hne : l ≠ 0 := by
      intro h0
      rw [h0] at hl1
      simp at hl1
    exact ((sum_innerDistribution_mul_dualEigenmatrix_nonneg h hE Y l).2).mpr
      (hzero l hmem hne)

/-- A subset `Y` of a scheme is a Delsarte `t`-design exactly when it has the density of the
ambient space against every function in the column space of `E_0 + ⋯ + E_t`. -/
theorem isDesign_iff_forall_sum_eq {rel : X → X → Fin (d + 1)} (h : IsAssocScheme rel)
    {E : Fin (d + 1) → Matrix X X ℝ} (hE : IsPrimitiveIdempotents rel E)
    {t : ℕ} (ht : t ≤ d) (Y : Finset X) :
    IsDesign rel E t Y ↔
      ∀ f ∈ LinearMap.range (Matrix.toLin' (∑ l ∈ Finset.Iic
          (⟨t, Nat.lt_succ_of_le ht⟩ : Fin (d + 1)), E l)),
        ∑ x ∈ Y, f x = (#Y : ℝ) / (Fintype.card X : ℝ) * ∑ x, f x := by
  let t' : Fin (d + 1) := ⟨t, Nat.lt_succ_of_le ht⟩
  let P : Matrix X X ℝ := ∑ l ∈ Finset.Iic t', E l
  let χ : X → ℝ := fun x => if x ∈ Y then 1 else 0
  have hP_symm : P.IsSymm := sum_Iic_isSymm h hE t'
  have hP_idem : P * P = P := sum_Iic_mul_self hE t'
  have hz_iff : P *ᵥ (χ - E 0 *ᵥ χ) = 0 ↔ P *ᵥ χ = E 0 *ᵥ χ := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, sum_Iic_mul_apply_zero hE t', sub_eq_zero]
  rw [isDesign_iff_sum_Iic_mulVec_eq h hE ht Y, ← hz_iff,
    Matrix.IsSymm.mulVec_eq_zero_iff_forall_dotProduct_eq_zero hP_symm hP_idem]
  constructor
  · intro hsum f hf
    have hf' := hsum f hf
    rw [dotProduct_indicator_sub_apply_zero hE Y f] at hf'
    exact sub_eq_zero.mp hf'
  · intro hsum f hf
    rw [dotProduct_indicator_sub_apply_zero hE Y f]
    exact sub_eq_zero.mpr (hsum f hf)

/-- **Designs in the Johnson scheme.** For `2k ≤ |α|`, `t ≤ k` and the idempotents of the
Johnson scheme in their standard order, a family `Y` of `k`-subsets of a finite type `α` is a
Delsarte `t`-design exactly when every `t`-subset lies in the same number of members of `Y`. The
hypothesis `2 * k ≤ Fintype.card α` makes the Johnson relations an association scheme, and
`t ≤ k` is needed to index the primitive idempotents in `Fin (k + 1)`. -/
theorem isDesign_johnson_iff {α : Type*} [Fintype α] [DecidableEq α] {k t : ℕ}
    (hn : 2 * k ≤ Fintype.card α) (ht : t ≤ k)
    {E : Fin (k + 1) → Matrix (Set.powersetCard α k) (Set.powersetCard α k) ℝ}
    (hE : IsPrimitiveIdempotents (johnsonRel (α := α) (k := k)) E)
    (hspan : ∀ j : Fin (k + 1),
      LinearMap.range (Matrix.toLin' (∑ l ∈ Finset.Iic j, E l)) =
        Submodule.span ℝ (Set.range fun T : Set.powersetCard α (j : ℕ) =>
          T.val.containsVec k))
    (Y : Finset (Set.powersetCard α k)) :
    IsDesign (johnsonRel (α := α) (k := k)) E t Y ↔
      ∃ c : ℕ, ∀ T : Finset α, #T = t → #{B ∈ Y | T ⊆ B.val} = c := by
  classical
  have hscheme : IsAssocScheme (johnsonRel (α := α) (k := k)) :=
    isAssocScheme_johnsonRel (α := α) (k := k) hn
  have hmain := isDesign_iff_forall_sum_eq (d := k) hscheme hE ht Y
  have hcrit := Finset.card_filter_subset_eq_iff_sum_eq_mul_sum (α := α) (t := t) (k := k)
    (Y := Y)
  rw [hmain, hspan ⟨t, Nat.lt_succ_of_le ht⟩]
  simp only [Fin.val_mk]
  rw [← hcrit]
  have ht_le_card : t ≤ Fintype.card α := by omega
  constructor
  · intro h
    obtain ⟨T₀, -, hT₀⟩ :=
      Finset.exists_subset_card_eq (s := (Finset.univ : Finset α)) (n := t)
        (by simpa using ht_le_card)
    exact ⟨#{B ∈ Y | T₀ ⊆ B.val},
      fun T hT => h ⟨T, Set.powersetCard.mem_iff.mpr hT⟩
        ⟨T₀, Set.powersetCard.mem_iff.mpr hT₀⟩⟩
  · rintro ⟨c, hc⟩ T U
    rw [hc T.val (Set.powersetCard.card_eq T), hc U.val (Set.powersetCard.card_eq U)]

end TauCeti
