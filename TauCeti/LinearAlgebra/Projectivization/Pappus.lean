/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Projectivization.Collinear
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.LinearIndependent.Triple
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# Pappus' theorem and commutativity

For a division ring `K` and a `K`-module `V`, `Projectivization.IsPappian K V` says that Pappus'
theorem holds in `ℙ K V`: for collinear triples `A, B, C` and `A', B', C'` whose cross joins
`AB'` and `A'B`, `AC'` and `A'C`, `BC'` and `B'C` lie on distinct lines (each set of four points
is not collinear), the meets `X`, `Y`, `Z` of these pairs of lines are collinear. As in
`Projectivization.desargues`, a meet is not constructed: it is any point collinear with each of
the two pairs.

Pappus' theorem holds exactly when `K` is commutative or `V` has rank at most two
(`Projectivization.isPappian_iff`). When the rank is at most two, every set of points is
collinear, so no configuration satisfies the hypotheses.

## Main definitions

* `Projectivization.IsPappian`: Pappus' theorem holds in `ℙ K V`, with the unfolding lemma
  `Projectivization.isPappian_def` and the eliminator `Projectivization.IsPappian.isCollinear`.

## Main statements

* `Projectivization.isPappian_of_rank_le_two`: Pappus' theorem holds when `V` has rank at most
  two.
* `Projectivization.isPappian`: Pappus' theorem over a field.
* `Projectivization.not_isPappian_of_mul_ne_mul`: Pappus' theorem fails when `K` is not
  commutative and `V` has rank at least three.
* `Projectivization.isPappian_iff`: Pappus' theorem holds exactly when `K` is commutative or `V`
  has rank at most two.

## References

* R. Schultz, *Essential Concepts of Projective Geometry*, Theorem V.19, p. 100.
* R. Hartshorne, *Foundations of Projective Geometry*, Theorem 6.9, p. 47, and axiom P6, p. 37.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Projectivization

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

variable (K V) in
/-- Pappus' theorem holds in `ℙ K V`: for collinear triples `A, B, C` and `A', B', C'` whose
cross joins `AB'` and `A'B`, `AC'` and `A'C`, `BC'` and `B'C` lie on distinct lines, the three
cross meets `X`, `Y`, `Z` are collinear. -/
def IsPappian : Prop :=
  ∀ A B C A' B' C' X Y Z : ℙ K V,
    IsCollinear {A, B, C} → IsCollinear {A', B', C'} →
    ¬ IsCollinear {A, B', A', B} → ¬ IsCollinear {A, C', A', C} →
    ¬ IsCollinear {B, C', B', C} →
    IsCollinear {A, B', X} → IsCollinear {A', B, X} →
    IsCollinear {A, C', Y} → IsCollinear {A', C, Y} →
    IsCollinear {B, C', Z} → IsCollinear {B', C, Z} →
    IsCollinear {X, Y, Z}

/-- The unfolding lemma of `IsPappian`. -/
theorem isPappian_def : IsPappian K V ↔
    ∀ A B C A' B' C' X Y Z : ℙ K V,
      IsCollinear {A, B, C} → IsCollinear {A', B', C'} →
      ¬ IsCollinear {A, B', A', B} → ¬ IsCollinear {A, C', A', C} →
      ¬ IsCollinear {B, C', B', C} →
      IsCollinear {A, B', X} → IsCollinear {A', B, X} →
      IsCollinear {A, C', Y} → IsCollinear {A', C, Y} →
      IsCollinear {B, C', Z} → IsCollinear {B', C, Z} →
      IsCollinear {X, Y, Z} :=
  Iff.rfl

/-- Pappus' theorem in a Pappian space: the cross meets `X`, `Y`, `Z` of a configuration
satisfying the hypotheses of `IsPappian` are collinear. -/
theorem IsPappian.isCollinear (h : IsPappian K V) {A B C A' B' C' X Y Z : ℙ K V}
    (hABC : IsCollinear {A, B, C}) (hABC' : IsCollinear {A', B', C'})
    (hAB : ¬ IsCollinear {A, B', A', B}) (hAC : ¬ IsCollinear {A, C', A', C})
    (hBC : ¬ IsCollinear {B, C', B', C})
    (hX : IsCollinear {A, B', X}) (hX' : IsCollinear {A', B, X})
    (hY : IsCollinear {A, C', Y}) (hY' : IsCollinear {A', C, Y})
    (hZ : IsCollinear {B, C', Z}) (hZ' : IsCollinear {B', C, Z}) : IsCollinear {X, Y, Z} :=
  isPappian_def.1 h A B C A' B' C' X Y Z hABC hABC' hAB hAC hBC hX hX' hY hY' hZ hZ'

/-- Pappus' theorem holds when `V` has rank at most two: then every set of points is collinear,
so no configuration satisfies the hypotheses. -/
theorem isPappian_of_rank_le_two (h : Module.rank K V ≤ 2) : IsPappian K V :=
  isPappian_def.2 fun _ _ _ _ _ _ _ _ _ _ _ h₁ _ _ _ _ _ _ _ _ =>
    (h₁ (isCollinear_of_rank_le_two h _)).elim

/-! ### The counterexample over a noncommutative division ring -/

/-- The three meets of the counterexample are not collinear. -/
private theorem not_isCollinear_counterexample {a b : K} (hab : a * b ≠ b * a) {e₁ e₂ e₃ : V}
    (he : LinearIndependent K ![e₁, e₂, e₃]) (hX : e₂ + e₃ ≠ 0)
    (hY : e₁ + a • e₂ + (a + a * b) • e₃ ≠ 0)
    (hZ : e₁ + (1 + b - b * a) • e₂ + (1 + b) • e₃ ≠ 0) :
    ¬ IsCollinear {mk K _ hX, mk K _ hY, mk K _ hZ} := by
  refine (linearIndependent_iff_not_isCollinear_mk hX hY hZ).1
    (LinearIndependent.triple_iff.2 fun r s t h => ?_)
  obtain ⟨h₀, h₁, h₂⟩ := LinearIndependent.triple_iff.1 he (s + t) (r + s * a + t * (1 + b - b * a))
    (r + s * (a + a * b) + t * (1 + b)) (by rw [← h]; match_scalars <;> noncomm_ring)
  obtain rfl : s = -t := eq_neg_of_add_eq_zero_left h₀
  -- The difference of the last two coordinates is `t * (b * a - a * b)`.
  have hd : t * (b * a - a * b) = 0 := by
    rw [← sub_eq_zero.2 (h₂.trans h₁.symm)]
    noncomm_ring
  obtain rfl : t = 0 := (mul_eq_zero.1 hd).resolve_right (sub_ne_zero.2 (Ne.symm hab))
  refine ⟨?_, neg_zero, rfl⟩
  simpa using h₁

/-- The cross joins of the counterexample lie on distinct lines: each set of four points contains
three points that are not collinear. -/
private theorem not_isCollinear_counterexample_joins {a b : K} (ha : a ≠ 0) {e₁ e₂ e₃ : V}
    (he : LinearIndependent K ![e₁, e₂, e₃]) (hA : e₁ ≠ 0) (hB : e₂ ≠ 0)
    (hC : e₁ + a • e₂ ≠ 0) (hA' : e₃ ≠ 0) (hB' : e₁ + e₂ + e₃ ≠ 0)
    (hC' : e₁ + e₂ + (1 + b) • e₃ ≠ 0) :
    ¬ IsCollinear {mk K _ hA, mk K _ hB', mk K _ hA', mk K _ hB} ∧
      ¬ IsCollinear {mk K _ hA, mk K _ hC', mk K _ hA', mk K _ hC} ∧
      ¬ IsCollinear {mk K _ hB, mk K _ hC', mk K _ hB', mk K _ hC} := by
  have hind := LinearIndependent.triple_iff.1 he
  refine ⟨fun h => (linearIndependent_iff_not_isCollinear_mk hA hA' hB).1
      (LinearIndependent.triple_iff.2 fun r s t h₀ => ?_)
      (isCollinear_subset _ _ (by simp [Set.insert_subset_iff]) h),
    fun h => (linearIndependent_iff_not_isCollinear_mk hA hA' hC).1
      (LinearIndependent.triple_iff.2 fun r s t h₀ => ?_)
      (isCollinear_subset _ _ (by simp [Set.insert_subset_iff]) h),
    fun h => (linearIndependent_iff_not_isCollinear_mk hB hB' hC).1
      (LinearIndependent.triple_iff.2 fun r s t h₀ => ?_)
      (isCollinear_subset _ _ (by simp [Set.insert_subset_iff]) h)⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hind r t s (by rw [← h₀]; abel)
    exact ⟨h₁, h₃, h₂⟩
  · obtain ⟨h₁, h₂, rfl⟩ := hind (r + t) (t * a) s (by rw [← h₀]; match_scalars <;> noncomm_ring)
    obtain rfl : t = 0 := (mul_eq_zero.1 h₂).resolve_right ha
    exact ⟨by simpa using h₁, rfl, rfl⟩
  · obtain ⟨h₁, h₂, rfl⟩ := hind (s + t) (r + s + t * a) s
      (by rw [← h₀]; match_scalars <;> noncomm_ring)
    obtain rfl : t = 0 := by simpa using h₁
    exact ⟨by simpa using h₂, rfl, rfl⟩

/-- Pappus' theorem fails for the configuration `A = [e₁]`, `B = [e₂]`, `C = [e₁ + a e₂]`,
`A' = [e₃]`, `B' = [e₁ + e₂ + e₃]`, `C' = [e₁ + e₂ + (1 + b) e₃]` when `a * b ≠ b * a` and
`e₁, e₂, e₃` are linearly independent. -/
private theorem not_isPappian_of_linearIndependent {a b : K} (hab : a * b ≠ b * a)
    {e₁ e₂ e₃ : V} (he : LinearIndependent K ![e₁, e₂, e₃]) : ¬ IsPappian K V := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp at hab
  have hne (r s t : K) := he.smul_add_smul_add_smul_ne_zero (r := r) (s := s) (t := t)
  have hA : e₁ ≠ 0 := by simpa using hne 1 0 0 (by simp)
  have hB : e₂ ≠ 0 := by simpa using hne 0 1 0 (by simp)
  have hC : e₁ + a • e₂ ≠ 0 := by simpa using hne 1 a 0 (by simp)
  have hA' : e₃ ≠ 0 := by simpa using hne 0 0 1 (by simp)
  have hB' : e₁ + e₂ + e₃ ≠ 0 := by simpa using hne 1 1 1 (by simp)
  have hC' : e₁ + e₂ + (1 + b) • e₃ ≠ 0 := by simpa using hne 1 1 (1 + b) (by simp)
  have hX : e₂ + e₃ ≠ 0 := by simpa using hne 0 1 1 (by simp)
  have hY : e₁ + a • e₂ + (a + a * b) • e₃ ≠ 0 := by simpa using hne 1 a (a + a * b) (by simp)
  have hZ : e₁ + (1 + b - b * a) • e₂ + (1 + b) • e₃ ≠ 0 := by
    simpa using hne 1 (1 + b - b * a) (1 + b) (by simp)
  obtain ⟨h₁, h₂, h₃⟩ := not_isCollinear_counterexample_joins ha he hA hB hC hA' hB' hC'
  intro hP
  exact not_isCollinear_counterexample hab he hX hY hZ <| hP.isCollinear
    (isCollinear_mk_of_smul_add_smul_eq hA hB hC 1 a (by match_scalars <;> noncomm_ring))
    (isCollinear_mk_of_smul_add_smul_eq hA' hB' _ b 1 (by
      simp only [add_smul, one_smul]
      abel))
    h₁ h₂ h₃
    (isCollinear_mk_of_smul_add_smul_eq hA hB' hX (-1) 1 (by
      simp only [neg_smul, one_smul]
      abel))
    (isCollinear_mk_of_smul_add_smul_eq hA' hB hX 1 1 (by match_scalars <;> noncomm_ring))
    (isCollinear_mk_of_smul_add_smul_eq hA hC' hY (1 - a) a (by match_scalars <;> noncomm_ring))
    (isCollinear_mk_of_smul_add_smul_eq hA' hC hY (a + a * b) 1
      (by match_scalars <;> noncomm_ring))
    (isCollinear_mk_of_smul_add_smul_eq hB hC' hZ (b - b * a) 1
      (by match_scalars <;> noncomm_ring))
    (isCollinear_mk_of_smul_add_smul_eq hB' hC hZ (1 + b) (-b)
      (by
        simp only [smul_add, add_smul, sub_smul, neg_smul, one_smul, mul_smul]
        abel))

/-- Pappus' theorem fails in `ℙ K V` when `K` is not commutative and `V` has rank at least
three. -/
theorem not_isPappian_of_mul_ne_mul {a b : K} (hab : a * b ≠ b * a)
    (hV : 2 < Module.rank K V) : ¬ IsPappian K V := by
  have h3 : ((2 + 1 : ℕ) : Cardinal) ≤ Module.rank K V := by
    rw [Nat.cast_add_one]
    exact Cardinal.natCast_add_one_le_iff.2 (by exact_mod_cast hV)
  obtain ⟨e, he⟩ := exists_linearIndependent_of_le_rank (n := 3) h3
  refine not_isPappian_of_linearIndependent hab (e₁ := e 0) (e₂ := e 1) (e₃ := e 2) ?_
  convert he
  ext i
  fin_cases i <;> simp

/-! ### The configuration and its symmetries -/

section Config

variable {A B C A' B' C' X Y Z : ℙ K V}

/-- The hypotheses of `IsPappian` for the points `A, B, C, A', B', C', X, Y, Z`. -/
private structure PappusConfig (A B C A' B' C' X Y Z : ℙ K V) : Prop where
  col : IsCollinear {A, B, C}
  col' : IsCollinear {A', B', C'}
  ncolAB : ¬ IsCollinear {A, B', A', B}
  ncolAC : ¬ IsCollinear {A, C', A', C}
  ncolBC : ¬ IsCollinear {B, C', B', C}
  colX : IsCollinear {A, B', X}
  colX' : IsCollinear {A', B, X}
  colY : IsCollinear {A, C', Y}
  colY' : IsCollinear {A', C, Y}
  colZ : IsCollinear {B, C', Z}
  colZ' : IsCollinear {B', C, Z}

/-- The hypotheses are symmetric under the exchange of the two triples. -/
private theorem PappusConfig.symm (h : PappusConfig A B C A' B' C' X Y Z) :
    PappusConfig A' B' C' A B C X Y Z where
  col := h.col'
  col' := h.col
  ncolAB := h.ncolAB ∘ isCollinear_subset _ _ (by simp [Set.insert_subset_iff])
  ncolAC := h.ncolAC ∘ isCollinear_subset _ _ (by simp [Set.insert_subset_iff])
  ncolBC := h.ncolBC ∘ isCollinear_subset _ _ (by simp [Set.insert_subset_iff])
  colX := h.colX'
  colX' := h.colX
  colY := h.colY'
  colY' := h.colY
  colZ := h.colZ'
  colZ' := h.colZ

/-- The hypotheses are symmetric under the exchange of the first two indices. -/
private theorem PappusConfig.swap₁₂ (h : PappusConfig A B C A' B' C' X Y Z) :
    PappusConfig B A C B' A' C' X Z Y where
  col := isCollinear_subset _ _ (by simp [Set.insert_subset_iff]) h.col
  col' := isCollinear_subset _ _ (by simp [Set.insert_subset_iff]) h.col'
  ncolAB := h.ncolAB ∘ isCollinear_subset _ _ (by simp [Set.insert_subset_iff])
  ncolAC := h.ncolBC
  ncolBC := h.ncolAC
  colX := isCollinear_subset _ _ (by simp [Set.insert_subset_iff]) h.colX'
  colX' := isCollinear_subset _ _ (by simp [Set.insert_subset_iff]) h.colX
  colY := h.colZ
  colY' := h.colZ'
  colZ := h.colY
  colZ' := h.colY'

/-- The hypotheses are symmetric under the exchange of the last two indices. -/
private theorem PappusConfig.swap₂₃ (h : PappusConfig A B C A' B' C' X Y Z) :
    PappusConfig A C B A' C' B' Y X Z where
  col := isCollinear_subset _ _ (by simp [Set.insert_subset_iff]) h.col
  col' := isCollinear_subset _ _ (by simp [Set.insert_subset_iff]) h.col'
  ncolAB := h.ncolAC
  ncolAC := h.ncolAB
  ncolBC := h.ncolBC ∘ isCollinear_subset _ _ (by simp [Set.insert_subset_iff])
  colX := h.colY
  colX' := h.colY'
  colY := h.colX
  colY' := h.colX'
  colZ := isCollinear_subset _ _ (by simp [Set.insert_subset_iff]) h.colZ'
  colZ' := isCollinear_subset _ _ (by simp [Set.insert_subset_iff]) h.colZ

/-! ### The degenerate positions -/

/-- Pappus' theorem when `A = B'`: then `Y = A'` and `Z = B`, and the three meets lie on the
line `A'B`. -/
private theorem PappusConfig.isCollinear_of_eq_cross (h : PappusConfig A B C A' B' C' X Y Z)
    (hAB' : A = B') : IsCollinear {X, Y, Z} := by
  subst B'
  have h₁ : ¬ IsCollinear {A, A', B} :=
    h.ncolAB ∘ isCollinear_subset _ _ (by simp)
  have hAC : A ≠ C := by
    rintro rfl
    exact h.ncolAC (isCollinear_subset _ _ (by simp [Set.insert_subset_iff]) h.col')
  have hAC' : A ≠ C' := by
    rintro rfl
    exact h.ncolBC (isCollinear_subset _ _ (by simp [Set.insert_subset_iff]) h.col)
  have hA'C : A' ≠ C := by
    rintro rfl
    exact h₁ (isCollinear_subset _ _ (by simp [Set.insert_subset_iff]) h.col)
  have hBC' : B ≠ C' := by
    rintro rfl
    exact h₁ (isCollinear_subset _ _ (by simp [Set.insert_subset_iff]) h.col')
  rw [← meet_unique hAC' hA'C h.ncolAC
      (isCollinear_subset _ _ (by simp [Set.insert_subset_iff]) h.col')
      (isCollinear_triple_left_self _ _) h.colY h.colY',
    ← meet_unique hBC' hAC h.ncolBC (isCollinear_triple_left_self _ _)
      (isCollinear_subset _ _ (by simp [Set.insert_subset_iff]) h.col) h.colZ h.colZ']
  exact isCollinear_subset _ _ (by simp [Set.insert_subset_iff]) h.colX'

/-- Pappus' theorem when `A = B'`, or when one of the five other equalities between a point of
one triple and a non-corresponding point of the other triple holds. -/
private theorem PappusConfig.isCollinear_of_cross (h : PappusConfig A B C A' B' C' X Y Z)
    (hc : A = B' ∨ A' = B ∨ A = C' ∨ A' = C ∨ B = C' ∨ B' = C) : IsCollinear {X, Y, Z} := by
  rcases hc with e | e | e | e | e | e
  · exact h.isCollinear_of_eq_cross e
  · exact h.symm.isCollinear_of_eq_cross e
  · exact isCollinear_subset _ _ (by simp [Set.insert_subset_iff])
      (h.swap₂₃.isCollinear_of_eq_cross e)
  · exact isCollinear_subset _ _ (by simp [Set.insert_subset_iff])
      (h.swap₂₃.symm.isCollinear_of_eq_cross e)
  · exact isCollinear_subset _ _ (by simp [Set.insert_subset_iff])
      (h.swap₁₂.swap₂₃.isCollinear_of_eq_cross e)
  · exact isCollinear_subset _ _ (by simp [Set.insert_subset_iff])
      (h.swap₁₂.swap₂₃.symm.isCollinear_of_eq_cross e)

/-- Pappus' theorem when `A = B`: then `X = A`, and the three meets lie on the line `AC'`. -/
private theorem PappusConfig.isCollinear_of_eq_left (h : PappusConfig A B C A' B' C' X Y Z)
    (hAB : A = B) : IsCollinear {X, Y, Z} := by
  subst B
  -- With `B = A`, each of `B' = A`, `A' = A` and `C' = A` makes `{A, B', A', A}` collinear.
  have hAB' : A ≠ B' := fun e => h.ncolAB
    (isCollinear_subset _ _ (by simp [Set.insert_subset_iff, ← e]) (isCollinear_pair A A'))
  have hA'B : A' ≠ A := fun e => h.ncolAB
    (isCollinear_subset _ _ (by simp [Set.insert_subset_iff, e]) (isCollinear_pair A B'))
  have hAC' : A ≠ C' := fun e => h.ncolAB
    (isCollinear_subset _ {A', B', A} (by simp [Set.insert_subset_iff]) (by rw [e]; exact h.col'))
  rw [← meet_unique hAB' hA'B h.ncolAB (isCollinear_triple_left_self _ _)
    (isCollinear_triple_right_self _ _) h.colX h.colX']
  refine isCollinear_of_forall_submodule_le A C' ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  exact ⟨le_sup_left, (isCollinear_triple_iff_submodule_le_sup hAC').1 h.colY,
    (isCollinear_triple_iff_submodule_le_sup hAC').1 h.colZ⟩

/-- Pappus' theorem when two points of one triple are equal. -/
private theorem PappusConfig.isCollinear_of_eq (h : PappusConfig A B C A' B' C' X Y Z)
    (he : A = B ∨ A' = B' ∨ A = C ∨ A' = C' ∨ B = C ∨ B' = C') :
    IsCollinear {X, Y, Z} := by
  rcases he with e | e | e | e | e | e
  · exact h.isCollinear_of_eq_left e
  · exact h.symm.isCollinear_of_eq_left e
  · exact isCollinear_subset _ _ (by simp [Set.insert_subset_iff])
      (h.swap₂₃.isCollinear_of_eq_left e)
  · exact isCollinear_subset _ _ (by simp [Set.insert_subset_iff])
      (h.swap₂₃.symm.isCollinear_of_eq_left e)
  · exact isCollinear_subset _ _ (by simp [Set.insert_subset_iff])
      (h.swap₁₂.swap₂₃.isCollinear_of_eq_left e)
  · exact isCollinear_subset _ _ (by simp [Set.insert_subset_iff])
      (h.swap₁₂.swap₂₃.symm.isCollinear_of_eq_left e)

/-- Pappus' theorem when `A` lies on the line of `A', B', C'`: then `X = Y = A'`. -/
private theorem PappusConfig.isCollinear_of_mem_line (h : PappusConfig A B C A' B' C' X Y Z)
    (hA : IsCollinear {A', B', C', A}) (hAB' : A ≠ B') (hA'B : A' ≠ B) (hAC' : A ≠ C')
    (hA'C : A' ≠ C) : IsCollinear {X, Y, Z} := by
  rw [← meet_unique hAB' hA'B h.ncolAB
      (isCollinear_subset _ _ (by simp [Set.insert_subset_iff]) hA)
      (isCollinear_triple_left_self _ _) h.colX h.colX',
    ← meet_unique hAC' hA'C h.ncolAC
      (isCollinear_subset _ _ (by simp [Set.insert_subset_iff]) hA)
      (isCollinear_triple_left_self _ _) h.colY h.colY']
  exact isCollinear_subset _ _ (by simp) (isCollinear_pair A' Z)

/-- Pappus' theorem when a point `P` of both lines is one of the six points, and no point of one
triple equals a non-corresponding point of the other. -/
private theorem PappusConfig.isCollinear_of_mem {P : ℙ K V}
    (h : PappusConfig A B C A' B' C' X Y Z)
    (hP : IsCollinear {A, B, C, P}) (hP' : IsCollinear {A', B', C', P})
    (hAB' : A ≠ B') (hA'B : A' ≠ B) (hAC' : A ≠ C') (hA'C : A' ≠ C) (hBC' : B ≠ C')
    (hB'C : B' ≠ C) (hm : P = A ∨ P = A' ∨ P = B ∨ P = B' ∨ P = C ∨ P = C') :
    IsCollinear {X, Y, Z} := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.isCollinear_of_mem_line hP' hAB' hA'B hAC' hA'C
  · exact h.symm.isCollinear_of_mem_line hP hA'B hAB' hA'C hAC'
  · exact isCollinear_subset _ _ (by simp [Set.insert_subset_iff])
      (h.swap₁₂.isCollinear_of_mem_line
        (isCollinear_subset _ _ (by simp [Set.insert_subset_iff]) hP')
        hA'B.symm hAB'.symm hBC' hB'C)
  · exact isCollinear_subset _ _ (by simp [Set.insert_subset_iff])
      (h.swap₁₂.symm.isCollinear_of_mem_line
        (isCollinear_subset _ _ (by simp [Set.insert_subset_iff]) hP)
        hAB'.symm hA'B.symm hB'C hBC')
  · exact isCollinear_subset _ _ (by simp [Set.insert_subset_iff])
      (h.swap₂₃.swap₁₂.isCollinear_of_mem_line
        (isCollinear_subset _ _ (by simp [Set.insert_subset_iff]) hP')
        hA'C.symm hAC'.symm hB'C.symm hBC'.symm)
  · exact isCollinear_subset _ _ (by simp [Set.insert_subset_iff])
      (h.swap₂₃.swap₁₂.symm.isCollinear_of_mem_line
        (isCollinear_subset _ _ (by simp [Set.insert_subset_iff]) hP)
        hAC'.symm hA'C.symm hBC'.symm hB'C.symm)

/-- When the points of each triple are distinct and the meet `X` exists, the lines `ABC` and
`A'B'C'` have a common point. -/
private theorem PappusConfig.exists_meet (h : PappusConfig A B C A' B' C' X Y Z)
    (hAB : A ≠ B) (hA'B' : A' ≠ B') (hAB' : A ≠ B') (hA'B : A' ≠ B) :
    ∃ P, IsCollinear {A, B, C, P} ∧ IsCollinear {A', B', C', P} := by
  -- If `s • a + t • b'` and `s' • a' + t' • b` represent `X`, the common point is the point of
  -- `s • a - t' • b = s' • a' - t • b'`.
  obtain ⟨s, t, hst⟩ := Submodule.mem_span_pair.1 ((rep_mem_span_pair_iff_submodule_le _ _ _).2
    ((isCollinear_triple_iff_submodule_le_sup hAB').1 h.colX))
  obtain ⟨s', t', hst'⟩ := Submodule.mem_span_pair.1 ((rep_mem_span_pair_iff_submodule_le _ _ _).2
    ((isCollinear_triple_iff_submodule_le_sup hA'B).1 h.colX'))
  have hp : s • A.rep - t' • B.rep ≠ 0 := by
    intro hp
    have h₁ := LinearIndependent.pair_iff.1 (linearIndependent_pair_iff_ne.2 hAB) s (-t')
      (by rwa [neg_smul, ← sub_eq_add_neg])
    have hX₁ : t • B'.rep = X.rep := by rw [← hst, h₁.1, zero_smul, zero_add]
    have hX₂ : s' • A'.rep = X.rep := by rw [← hst', neg_eq_zero.1 h₁.2, zero_smul, add_zero]
    have h₂ := LinearIndependent.pair_iff.1 (linearIndependent_pair_iff_ne.2 hA'B') s' (-t)
      (by rw [neg_smul, ← sub_eq_add_neg, hX₁, hX₂, sub_self])
    exact X.rep_ne_zero (by rw [← hX₂, h₂.1, zero_smul])
  have hpeq : s' • A'.rep - t • B'.rep = s • A.rep - t' • B.rep := by
    rw [sub_eq_sub_iff_add_eq_add, hst', ← hst]
  -- A point on the line `xy` whose representative is a combination of those of `x` and `y`.
  have hline {x y z : ℙ K V} (r q : K) (hxy : x ≠ y) (hz : IsCollinear {x, y, z})
      (hrq : r • x.rep - q • y.rep = s • A.rep - t' • B.rep) :
      IsCollinear {x, y, z, Projectivization.mk K _ hp} := by
    refine isCollinear_of_forall_submodule_le x y ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
    refine ⟨le_sup_left, le_sup_right, (isCollinear_triple_iff_submodule_le_sup hxy).1 hz, ?_⟩
    rw [submodule_mk, Submodule.span_singleton_le_iff_mem, ← hrq, submodule_eq, submodule_eq,
      ← Submodule.span_insert]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  exact ⟨Projectivization.mk K _ hp, hline s t' hAB h.col rfl, hline s' t hA'B' h.col' hpeq⟩

end Config

/-! ### Pappus' theorem over a field -/

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {A B C A' B' C' X Y Z : ℙ K V}

/-- Pappus' theorem in coordinates: with `p`, `a`, `a'` linearly independent and the points
`A = [a]`, `B = [p + β a]`, `C = [p + γ a]`, `A' = [a']`, `B' = [p + β' a']`, `C' = [p + γ' a']`,
the meets are `X = [x]`, `Y = [y]` and `Z = [z]` with `x = p + β a + β' a'`,
`y = p + γ a + γ' a'` and `z = (γ γ') x - (β β') y`. -/
private theorem PappusConfig.isCollinear_of_mk_eq {p a a' : V} {β γ β' γ' : K}
    (hli : LinearIndependent K ![p, a, a']) (hβ : β ≠ 0) (hγ : γ ≠ 0) (hβγ' : β' ≠ γ')
    (ha : a ≠ 0) (ha' : a' ≠ 0)
    (hb : p + β • a ≠ 0) (hc : p + γ • a ≠ 0) (hb' : p + β' • a' ≠ 0) (hc' : p + γ' • a' ≠ 0)
    (hA : Projectivization.mk K a ha = A) (hB : Projectivization.mk K _ hb = B)
    (hC : Projectivization.mk K _ hc = C) (hA' : Projectivization.mk K a' ha' = A')
    (hB' : Projectivization.mk K _ hb' = B') (hC' : Projectivization.mk K _ hc' = C')
    (h : PappusConfig A B C A' B' C' X Y Z)
    (hAB' : A ≠ B') (hA'B : A' ≠ B) (hAC' : A ≠ C') (hA'C : A' ≠ C) (hBC' : B ≠ C')
    (hB'C : B' ≠ C) : IsCollinear {X, Y, Z} := by
  subst hA hB hC hA' hB' hC'
  have hne (r s t : K) := hli.smul_add_smul_add_smul_ne_zero (r := r) (s := s) (t := t)
  have hx : p + β • a + β' • a' ≠ 0 := by simpa using hne 1 β β' (by simp)
  have hy : p + γ • a + γ' • a' ≠ 0 := by simpa using hne 1 γ γ' (by simp)
  have hz := hne (γ * γ' - β * β') (β * γ * (γ' - β')) (β' * γ' * (γ - β))
    (Or.inr (Or.inl (mul_ne_zero (mul_ne_zero hβ hγ) (sub_ne_zero.2 hβγ'.symm))))
  rw [← meet_unique hAB' hA'B h.ncolAB
      (isCollinear_mk_of_smul_add_smul_eq ha hb' hx β 1 (by module))
      (isCollinear_mk_of_smul_add_smul_eq ha' hb hx β' 1 (by module)) h.colX h.colX',
    ← meet_unique hAC' hA'C h.ncolAC
      (isCollinear_mk_of_smul_add_smul_eq ha hc' hy γ 1 (by module))
      (isCollinear_mk_of_smul_add_smul_eq ha' hc hy γ' 1 (by module)) h.colY h.colY',
    ← meet_unique hBC' hB'C h.ncolBC
      (isCollinear_mk_of_smul_add_smul_eq hb hc' hz (γ * (γ' - β')) (β' * (γ - β)) (by module))
      (isCollinear_mk_of_smul_add_smul_eq hb' hc hz (γ' * (γ - β)) (β * (γ' - β')) (by module))
      h.colZ h.colZ']
  exact isCollinear_mk_of_smul_add_smul_eq hx hy hz (γ * γ') (-(β * β')) (by module)

/-- Pappus' theorem in general position: the lines `ABC` and `A'B'C'` meet at a point `P` that is
none of the six points, and the points of each triple are distinct. -/
private theorem PappusConfig.isCollinear_of_ne {P : ℙ K V}
    (h : PappusConfig A B C A' B' C' X Y Z)
    (hP : IsCollinear {A, B, C, P}) (hP' : IsCollinear {A', B', C', P})
    (hPA : P ≠ A) (hPA' : P ≠ A') (hPB : P ≠ B) (hPB' : P ≠ B') (hPC : P ≠ C) (hPC' : P ≠ C')
    (hAB : A ≠ B) (hA'B' : A' ≠ B') (hAC : A ≠ C) (hA'C' : A' ≠ C') (hB'C' : B' ≠ C')
    (hAB' : A ≠ B') (hA'B : A' ≠ B) (hAC' : A ≠ C') (hA'C : A' ≠ C) (hBC' : B ≠ C')
    (hB'C : B' ≠ C) : IsCollinear {X, Y, Z} := by
  -- `A'` is not on the line `PA`, which is the line `AB`.
  have hPAA' : ¬ IsCollinear {P, A, A'} := by
    intro hcol
    refine hPA' (meet_unique hAB hA'B'
      (h.ncolAB ∘ isCollinear_subset _ _ (by simp [Set.insert_subset_iff]))
      ((isCollinear_triple_iff_submodule_le_sup hAB).2 <|
        ((isCollinear_triple_iff_submodule_le_sup hPA).1 hcol).trans <|
          sup_le (hP.submodule_le_sup_of_mem_of_ne (by simp) (by simp) (by simp) hAB) le_sup_left)
      (isCollinear_triple_left_self _ _)
      (isCollinear_subset _ _ (by simp [Set.insert_subset_iff]) hP)
      (isCollinear_subset _ _ (by simp [Set.insert_subset_iff]) hP')).symm
  have hli := (linearIndependent_iff_not_isCollinear_mk (K := K) P.rep_ne_zero A.rep_ne_zero
    A'.rep_ne_zero).2 (by simpa only [mk_rep] using hPAA')
  obtain ⟨β, hβ, hb, hB⟩ := exists_mk_rep_add_smul_eq
    (isCollinear_subset _ _ (by simp [Set.insert_subset_iff]) hP) hPA hPB hAB
  obtain ⟨γ, hγ, hc, hC⟩ := exists_mk_rep_add_smul_eq
    (isCollinear_subset _ _ (by simp [Set.insert_subset_iff]) hP) hPA hPC hAC
  obtain ⟨β', -, hb', hB'⟩ := exists_mk_rep_add_smul_eq
    (isCollinear_subset _ _ (by simp [Set.insert_subset_iff]) hP') hPA' hPB' hA'B'
  obtain ⟨γ', -, hc', hC'⟩ := exists_mk_rep_add_smul_eq
    (isCollinear_subset _ _ (by simp [Set.insert_subset_iff]) hP') hPA' hPC' hA'C'
  have hβγ' : β' ≠ γ' := by
    rintro rfl
    exact hB'C' (hB'.symm.trans hC')
  exact h.isCollinear_of_mk_eq hli hβ hγ hβγ' A.rep_ne_zero A'.rep_ne_zero hb hc hb' hc'
    (mk_rep A) hB hC (mk_rep A') hB' hC' hAB' hA'B hAC' hA'C hBC' hB'C

/-- Pappus' theorem over a field, for points satisfying the hypotheses of `IsPappian`. -/
private theorem PappusConfig.isCollinear (h : PappusConfig A B C A' B' C' X Y Z) :
    IsCollinear {X, Y, Z} := by
  by_cases hc : A = B' ∨ A' = B ∨ A = C' ∨ A' = C ∨ B = C' ∨ B' = C
  · exact h.isCollinear_of_cross hc
  simp only [not_or] at hc
  obtain ⟨hAB', hA'B, hAC', hA'C, hBC', hB'C⟩ := hc
  by_cases he : A = B ∨ A' = B' ∨ A = C ∨ A' = C' ∨ B = C ∨ B' = C'
  · exact h.isCollinear_of_eq he
  simp only [not_or] at he
  obtain ⟨hAB, hA'B', hAC, hA'C', -, hB'C'⟩ := he
  obtain ⟨P, hP, hP'⟩ := h.exists_meet hAB hA'B' hAB' hA'B
  by_cases hm : P = A ∨ P = A' ∨ P = B ∨ P = B' ∨ P = C ∨ P = C'
  · exact h.isCollinear_of_mem hP hP' hAB' hA'B hAC' hA'C hBC' hB'C hm
  simp only [not_or] at hm
  obtain ⟨hPA, hPA', hPB, hPB', hPC, hPC'⟩ := hm
  exact h.isCollinear_of_ne hP hP' hPA hPA' hPB hPB' hPC hPC' hAB hA'B' hAC hA'C' hB'C' hAB'
    hA'B hAC' hA'C hBC' hB'C

variable (K V) in
/-- **Pappus' theorem** in the projective space `ℙ K V` over a field `K`, for every `V`. -/
theorem isPappian : IsPappian K V :=
  isPappian_def.2 fun _ _ _ _ _ _ _ _ _ hABC hABC' h₁ h₂ h₃ hX hX' hY hY' hZ hZ' =>
    PappusConfig.isCollinear ⟨hABC, hABC', h₁, h₂, h₃, hX, hX', hY, hY', hZ, hZ'⟩

end Field

/-- Pappus' theorem holds in `ℙ K V` exactly when `K` is commutative, or `V` has rank at most
two (then no configuration satisfies the hypotheses). -/
theorem isPappian_iff :
    IsPappian K V ↔ (∀ a b : K, a * b = b * a) ∨ Module.rank K V ≤ 2 := by
  refine ⟨fun h => ?_, ?_⟩
  · by_contra hc
    push Not at hc
    obtain ⟨⟨a, b, hab⟩, hV⟩ := hc
    exact not_isPappian_of_mul_ne_mul hab hV h
  · rintro (hK | hV)
    · -- This `Field` structure restricts to the given `DivisionRing` structure (structure eta).
      let : Field K := { ‹DivisionRing K› with mul_comm := hK }
      exact isPappian K V
    · exact isPappian_of_rank_le_two hV

end Projectivization
