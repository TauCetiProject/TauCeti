/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.Inequalities
public import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Symmetric
import TauCeti.RingTheory.Idempotents.Combination

/-!
# Delsarte designs in association schemes

A Delsarte `t`-design in a symmetric association scheme is a subset whose inner distribution
has vanishing transform on the primitive idempotents `E_1, …, E_t`. This file defines
`TauCeti.IsDesign` and characterizes designs by an orthogonality condition on the column space of
`E_0 + ⋯ + E_t`.

## Main definitions

* `TauCeti.IsDesign`: a Delsarte `t`-design in an association scheme.

## Main results

* `TauCeti.isDesign_def`: unfolds `TauCeti.IsDesign` to its defining condition.
* `TauCeti.isDesign_iff_forall_mulVec_eq_zero`: a subset is a Delsarte `t`-design exactly when
  every primitive idempotent of positive index at most `t` kills its characteristic vector.
* `TauCeti.IsDesign.mono`, `TauCeti.isDesign_zero`: the basic `t`-dependence of `IsDesign`;
  every subset is a `0`-design and a `t`-design is an `s`-design for `s ≤ t`.
* `TauCeti.isDesign_iff_sum_Iic_mulVec_eq`: a subset is a Delsarte `t`-design exactly when
  the sum of the first `t + 1` primitive idempotents has the same action on its
  characteristic vector as `E_0`.
* `TauCeti.isDesign_iff_forall_sum_eq`: a subset `Y` of `X` is a Delsarte `t`-design exactly
  when `∑ x ∈ Y, f x = (|Y| / |X|) * ∑ x, f x` for every function `f` in the column space of
  `E_0 + ⋯ + E_t`.

## References

* W. J. Martin and H. Tanaka, *Commutative association schemes*, European J. Combin. 30 (2009),
  1497–1525, §5.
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

omit [DecidableEq X] in
/-- A `t`-design is an `s`-design for every `s ≤ t`. -/
theorem IsDesign.mono {rel : X → X → Fin (d + 1)} {E : Fin (d + 1) → Matrix X X ℝ}
    {s t : ℕ} {Y : Finset X} (hst : s ≤ t) (h : IsDesign rel E t Y) : IsDesign rel E s Y :=
  fun j hj1 hjs => h j hj1 (hjs.trans hst)

omit [DecidableEq X] in
/-- Every subset is a Delsarte `0`-design. -/
@[simp]
theorem isDesign_zero {rel : X → X → Fin (d + 1)} {E : Fin (d + 1) → Matrix X X ℝ}
    (Y : Finset X) : IsDesign rel E 0 Y :=
  fun j _ hj0 => by omega

/-- A subset `Y` of a scheme is a Delsarte `t`-design exactly when every primitive idempotent
of positive index at most `t` kills its characteristic vector. -/
theorem isDesign_iff_forall_mulVec_eq_zero {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) {t : ℕ} (Y : Finset X) :
    IsDesign rel E t Y ↔
      ∀ j : Fin (d + 1), 1 ≤ (j : ℕ) → (j : ℕ) ≤ t →
        E j *ᵥ (fun x : X => if x ∈ Y then (1 : ℝ) else 0) = 0 := by
  rw [isDesign_def]
  exact forall₃_congr fun j _ _ =>
    (sum_innerDistribution_mul_dualEigenmatrix_nonneg h hE Y j).2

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
    Finset.univ_inter, div_eq_inv_mul]

/-- Pairing the centered characteristic vector of `Y` with `f` gives the difference between
the sum of `f` over `Y` and the density `|Y| / |X|` of `Y` in `X` times the sum of `f` over `X`. -/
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
  rw [isDesign_iff_forall_mulVec_eq_zero h hE, sum_Iic_mulVec_eq_apply_zero_iff hE]
  refine forall_congr' fun l => ?_
  simp only [Finset.mem_Iic, Fin.le_def]
  constructor
  · intro hdes hle hl0
    have hl1 : 1 ≤ (l : ℕ) := by
      rw [Nat.one_le_iff_ne_zero]
      intro h0
      exact hl0 (Fin.ext (by simpa using h0))
    exact hdes hl1 hle
  · intro hzero h1 hle
    refine hzero hle ?_
    intro h0
    rw [h0] at h1
    simp at h1

/-- A subset `Y` of a scheme is a Delsarte `t`-design exactly when
`∑ x ∈ Y, f x = (|Y| / |X|) * ∑ x, f x` for every function `f` in the column space of
`E_0 + ⋯ + E_t`; here `|Y| / |X|` is the density of `Y` in `X`. -/
theorem isDesign_iff_forall_sum_eq {rel : X → X → Fin (d + 1)} (h : IsAssocScheme rel)
    {E : Fin (d + 1) → Matrix X X ℝ} (hE : IsPrimitiveIdempotents rel E)
    {t : ℕ} (ht : t ≤ d) (Y : Finset X) :
    IsDesign rel E t Y ↔
      ∀ f ∈ LinearMap.range (∑ l ∈ Finset.Iic
          (⟨t, Nat.lt_succ_of_le ht⟩ : Fin (d + 1)), E l).mulVecLin,
        ∑ x ∈ Y, f x = (#Y : ℝ) / (Fintype.card X : ℝ) * ∑ x, f x := by
  set P : Matrix X X ℝ :=
    ∑ l ∈ Finset.Iic (⟨t, Nat.lt_succ_of_le ht⟩ : Fin (d + 1)), E l with hP
  set χ : X → ℝ := fun x => if x ∈ Y then 1 else 0 with hχ
  have hP_symm : P.IsSymm := by
    rw [hP]
    exact Matrix.IsSymm.sum fun l _ => hE.transpose_eq_self h l
  have hz_iff : P *ᵥ (χ - E 0 *ᵥ χ) = 0 ↔ P *ᵥ χ = E 0 *ᵥ χ := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    have hPE0 : P * E 0 = E 0 := by
      rw [hP]
      exact hE.complete.toOrthogonalIdempotents.sum_mul_of_mem
        (Finset.mem_Iic.2 (Fin.zero_le _))
    rw [hPE0, sub_eq_zero]
  rw [isDesign_iff_sum_Iic_mulVec_eq h hE ht Y, ← hP, ← hχ, ← hz_iff,
    Matrix.IsSymm.mulVec_eq_zero_iff_forall_dotProduct_eq_zero hP_symm]
  constructor
  · intro hsum f hf
    have hf' := hsum f hf
    rw [hχ, dotProduct_indicator_sub_apply_zero hE Y f] at hf'
    exact sub_eq_zero.mp hf'
  · intro hsum f hf
    rw [hχ, dotProduct_indicator_sub_apply_zero hE Y f]
    exact sub_eq_zero.mpr (hsum f hf)

end TauCeti
