/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.SignDetermination.Adapted
import Mathlib.Basic.Sign.Basic
import Mathlib.Data.Fin.Tuple.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.Rectangular
import TauCeti.LinearAlgebra.Matrix.Rank

/-! # Sparse reconstruction of sign counts

A finite family `obs : X → (Fin (s + 1) → SignType)` of observed sign words has a tail
family `fun x => Fin.tail (obs x)`, obtained by forgetting the first coordinate. Suppose
the distinct tail words are covered by columns `cols` which, together with rows `rows`, give
an invertible square restriction of `fullMatrix`. The candidate columns
`Fin.cons σ (cols c)` and candidate rows `Fin.cons e (rows c)` give a candidate matrix which
is the Kronecker product of `signMatrix` with the old square matrix
(`fullMatrix_submatrix_cons`, in `Moments.lean`). Hence it has the explicit left inverse
`signInverse ⊗ₖ M⁻¹`, and applied to the candidate moments that left inverse recovers the new
counts on all candidates (`signInverse_kronecker_inv_mulVec_moments`). Every other word has
count zero, so the candidate moments determine the whole new count table
(`occCount_eq_of_moments_cons_eq`).

The candidate columns are linearly independent. Any distinct subfamily of them, such as the
realized new words, therefore admits square invertible rows chosen among the candidate rows
(`exists_adapted_rows_succ`). Iterating along the suffixes of a tuple of length `s`, the count
table of a family indexed by `r` points is determined by the moments on a set of at most
`1 + 2sr` exponent words (`exists_finset_card_le_forall_occCount_eq`): one for the empty
word, and at each step two nonzero extensions of each of at most `r` adapted rows, since the
zero extension of a row repeats a moment of the tail.

For a finite sample of monoid homomorphisms `ev : S → B →* R` into an ordered ring and `s`
tests, the same bound determines the counts of the sign words from integer sums of signs
(`exists_finset_card_le_forall_occCount_sign_eq`), by the moment identity
`sum_sign_prod_pow`.

## References

S. Basu, R. Pollack, M.-F. Roy,
[*Algorithms in Real Algebraic Geometry*, second edition]
(https://doi.org/10.1007/3-540-33099-2), Proposition 10.59 and Algorithm 10.11.
C. Cordwell, Y. K. Tan, A. Platzer,
[*A Verified Decision Procedure for Univariate Real Arithmetic with the BKR Algorithm*]
(https://doi.org/10.4230/LIPIcs.ITP.2021.14), ITP 2021, §§2.3.1–2.3.4, for the combination
and reduction steps.
-/

public section

open scoped Matrix Kronecker
open Function (occCount)

namespace TauCeti.SignDetermination

variable {s : ℕ} {C : Type*}
variable [Fintype C] [DecidableEq C]

/-- If the old square restriction `M` is invertible, then `signInverse ⊗ₖ M⁻¹` is a left
inverse of the candidate matrix. -/
theorem signInverse_kronecker_inv_mul_fullMatrix_submatrix_cons
    (rows : C → Fin s → Fin 3) (cols : C → Fin s → SignType)
    (hE : IsUnit ((fullMatrix (Fin s)).submatrix rows cols)) :
    (signInverse ⊗ₖ ((fullMatrix (Fin s)).submatrix rows cols)⁻¹) *
        (fullMatrix (Fin (s + 1))).submatrix
          (fun p : Fin 3 × C => Fin.cons (α := fun _ => Fin 3) p.1 (rows p.2))
          (fun p : SignType × C => Fin.cons (α := fun _ => SignType) p.1 (cols p.2)) = 1 := by
  rw [fullMatrix_submatrix_cons, ← Matrix.mul_kronecker_mul, signInverse_mul_signMatrix,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hE), Matrix.one_kronecker_one]

/-- If the old square restriction is invertible, the candidate matrix has linearly
independent columns. -/
theorem linearIndependent_fullMatrix_submatrix_cons_col
    (rows : C → Fin s → Fin 3) (cols : C → Fin s → SignType)
    (hE : IsUnit ((fullMatrix (Fin s)).submatrix rows cols)) :
    LinearIndependent ℚ ((fullMatrix (Fin (s + 1))).submatrix
      (fun p : Fin 3 × C => Fin.cons (α := fun _ => Fin 3) p.1 (rows p.2))
      (fun p : SignType × C => Fin.cons (α := fun _ => SignType) p.1 (cols p.2))).col := by
  refine Matrix.mulVec_injective_iff.mp fun v w h => ?_
  have h' :=
    congrArg (fun u => (signInverse ⊗ₖ ((fullMatrix (Fin s)).submatrix rows cols)⁻¹) *ᵥ u) h
  simpa only [Matrix.mulVec_mulVec, signInverse_kronecker_inv_mul_fullMatrix_submatrix_cons rows
    cols hE, Matrix.one_mulVec] using h'

/-- **Recovery of the new counts.** Let the old square restriction `M` be invertible and let
its columns cover the tails of all observed words. Then `signInverse ⊗ₖ M⁻¹`, applied to the
moments on the candidate rows, gives the count of every candidate column. -/
theorem signInverse_kronecker_inv_mulVec_moments {X : Type*} [Fintype X]
    (obs : X → Fin (s + 1) → SignType) (rows : C → Fin s → Fin 3) (cols : C → Fin s → SignType)
    (hE : IsUnit ((fullMatrix (Fin s)).submatrix rows cols))
    (cover : ∀ x, ∃ c, cols c = Fin.tail (obs x)) :
    (signInverse ⊗ₖ ((fullMatrix (Fin s)).submatrix rows cols)⁻¹) *ᵥ
        (fun p : Fin 3 × C => ∑ x, ∏ j, (obs x j : ℚ) ^
          (Fin.cons (α := fun _ => Fin 3) p.1 (rows p.2) j).val) =
      fun p : SignType × C =>
        (occCount obs (Fin.cons (α := fun _ => SignType) p.1 (cols p.2)) : ℚ) := by
  have hcols : Function.Injective cols := Matrix.injective_col_indices_of_det_submatrix_ne_zero
    ((Matrix.isUnit_iff_isUnit_det _).mp hE).ne_zero
  have hinj : Function.Injective
      (fun p : SignType × C => Fin.cons (α := fun _ => SignType) p.1 (cols p.2)) := by
    intro p p' h
    obtain ⟨h1, h2⟩ := Fin.cons_inj.mp h
    exact Prod.ext h1 (hcols h2)
  have hcover : ∀ x, ∃ p : SignType × C,
      Fin.cons (α := fun _ => SignType) p.1 (cols p.2) = obs x := by
    intro x
    obtain ⟨c, hc⟩ := cover x
    exact ⟨(obs x 0, c), by rw [hc, Fin.cons_self_tail]⟩
  have hm := Function.mulVec_occCount obs _ hinj hcover
    (fun (p : Fin 3 × C) (σ : Fin (s + 1) → SignType) =>
      ∏ j, (σ j : ℚ) ^ (Fin.cons (α := fun _ => Fin 3) p.1 (rows p.2) j).val)
  rw [← hm, of_prod_pow_eq_fullMatrix_submatrix, Matrix.mulVec_mulVec,
    signInverse_kronecker_inv_mul_fullMatrix_submatrix_cons rows cols hE, Matrix.one_mulVec]

/-- **The step of sparse sign determination.** Let the old square restriction be invertible,
and let its columns cover the tails of two finite families of sign words. If the families
have the same moments on all candidate rows, they have the same count table. -/
theorem occCount_eq_of_moments_cons_eq {X Y : Type*} [Fintype X] [Fintype Y]
    (obs : X → Fin (s + 1) → SignType) (obs' : Y → Fin (s + 1) → SignType)
    (rows : C → Fin s → Fin 3) (cols : C → Fin s → SignType)
    (hE : IsUnit ((fullMatrix (Fin s)).submatrix rows cols))
    (cover : ∀ x, ∃ c, cols c = Fin.tail (obs x)) (cover' : ∀ y, ∃ c, cols c = Fin.tail (obs' y))
    (hmom : ∀ (e : Fin 3) (c : C),
      ∑ y, ∏ j, (obs' y j : ℚ) ^ (Fin.cons (α := fun _ => Fin 3) e (rows c) j).val =
        ∑ x, ∏ j, (obs x j : ℚ) ^ (Fin.cons (α := fun _ => Fin 3) e (rows c) j).val) :
    occCount obs' = occCount obs := by
  have h := signInverse_kronecker_inv_mulVec_moments obs' rows cols hE cover'
  simp_rw [hmom, signInverse_kronecker_inv_mulVec_moments obs rows cols hE cover] at h
  funext σ
  by_cases hσ : ∃ c, cols c = Fin.tail σ
  · obtain ⟨c, hc⟩ := hσ
    have := congrFun h (σ 0, c)
    rw [hc, Fin.cons_self_tail] at this
    exact_mod_cast this.symm
  · -- A word whose tail is not covered is attained by neither family.
    rw [Function.occCount_of_notMem_range obs' σ fun ⟨y, hy⟩ => hσ (hy ▸ cover' y),
      Function.occCount_of_notMem_range obs σ fun ⟨x, hx⟩ => hσ (hx ▸ cover x)]

/-- **Adapted rows within the candidate rows.** Let the old square restriction be
invertible. Distinct new sign words whose tails are old columns admit square invertible
rows, each an extension of an old row by a new first exponent. -/
theorem exists_adapted_rows_succ {C' : Type*} [Fintype C'] [DecidableEq C']
    (cols : C → Fin s → SignType) (rows : C → Fin s → Fin 3)
    (hE : IsUnit ((fullMatrix (Fin s)).submatrix rows cols))
    (cols' : C' → Fin (s + 1) → SignType) (hinj : Function.Injective cols')
    (htail : ∀ c', ∃ c, cols c = Fin.tail (cols' c')) :
    ∃ rows' : C' → Fin (s + 1) → Fin 3,
      (∀ c', ∃ c, rows c = Fin.tail (rows' c')) ∧
        IsUnit ((fullMatrix (Fin (s + 1))).submatrix rows' cols') := by
  choose f hf using htail
  let N := (fullMatrix (Fin (s + 1))).submatrix
    (fun p : Fin 3 × C => Fin.cons (α := fun _ => Fin 3) p.1 (rows p.2))
    (fun p : SignType × C => Fin.cons (α := fun _ => SignType) p.1 (cols p.2))
  let g : C' → SignType × C := fun c' => (cols' c' 0, f c')
  have hg : ∀ c', Fin.cons (α := fun _ => SignType) (g c').1 (cols (g c').2) = cols' c' := by
    intro c'
    simp only [g, hf, Fin.cons_self_tail]
  have hginj : Function.Injective g := fun a b hab => hinj (by rw [← hg a, ← hg b, hab])
  -- The columns of the candidate matrix at the new words are independent, so some candidate
  -- rows give a nonzero maximal minor.
  let A := N.submatrix id g
  have hA : LinearIndependent ℚ Aᵀ.row :=
    (linearIndependent_fullMatrix_submatrix_cons_col rows cols hE).comp g hginj
  obtain ⟨e, he⟩ := hA.exists_det_submatrix_ne_zero
  refine ⟨fun c' => Fin.cons (α := fun _ => Fin 3) (e c').1 (rows (e c').2),
    fun c' => ⟨(e c').2, by rw [Fin.tail_cons]⟩, ?_⟩
  have hsub : (fullMatrix (Fin (s + 1))).submatrix
      (fun c' => Fin.cons (α := fun _ => Fin 3) (e c').1 (rows (e c').2)) cols' =
        (Aᵀ.submatrix id e)ᵀ := by
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.transpose_apply, A, N, ← hg b, id]
  rw [hsub, Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
  exact he.isUnit

/-- The moments of a family at a word with first exponent zero are the moments of its tails. -/
private theorem sum_prod_pow_cons_zero {X : Type*} [Fintype X]
    (obs : X → Fin (s + 1) → SignType) (e : Fin s → Fin 3) :
    ∑ x, ∏ j, (obs x j : ℚ) ^ (Fin.cons (α := fun _ => Fin 3) 0 e j).val =
      ∑ x, ∏ j, (Fin.tail (obs x) j : ℚ) ^ (e j).val := by
  simp [Fin.prod_univ_succ, Fin.tail]

universe u in
open scoped Classical in
/-- The inductive form of `exists_finset_card_le_forall_occCount_eq`, which also carries
adapted rows of the realized words inside the selected exponent words. -/
private theorem exists_finset_card_le_adapted (X : Type*) [Fintype X] (s : ℕ)
    (obs : X → Fin s → SignType) :
    ∃ T : Finset (Fin s → Fin 3), T.card ≤ 1 + 2 * s * Fintype.card X ∧
      (∃ rows : {σ // 0 < occCount obs σ} → Fin s → Fin 3, (∀ σ, rows σ ∈ T) ∧
        IsUnit ((fullMatrix (Fin s)).submatrix rows
          (Subtype.val : {σ // 0 < occCount obs σ} → Fin s → SignType))) ∧
      ∀ {Y : Type u} [Fintype Y] (obs' : Y → Fin s → SignType),
        (∀ e ∈ T, ∑ y, ∏ j, (obs' y j : ℚ) ^ (e j).val = ∑ x, ∏ j, (obs x j : ℚ) ^ (e j).val) →
          occCount obs' = occCount obs := by
  induction s with
  | zero =>
    -- The single empty exponent word records the number of points.
    obtain ⟨rows, hrows⟩ := exists_isUnit_fullMatrix_submatrix
      (Subtype.val : {σ // 0 < occCount obs σ} → Fin 0 → SignType) Subtype.val_injective
    refine ⟨Finset.univ, by simp, ⟨rows, fun _ => Finset.mem_univ _, hrows⟩, ?_⟩
    intro Y _ obs' h
    have hcard := h default (Finset.mem_univ _)
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, Nat.cast_inj] at hcard
    funext σ
    simp only [Function.occCount_of_subsingleton, Nat.card_eq_fintype_card, hcard]
  | succ s ih =>
    obtain ⟨T, hT, ⟨rows, hrowsT, hE⟩, hdet⟩ := ih fun x => Fin.tail (obs x)
    let cand : Fin 3 × {σ // 0 < occCount (fun x => Fin.tail (obs x)) σ} →
        Fin (s + 1) → Fin 3 := fun p => Fin.cons p.1 (rows p.2)
    -- Zero extensions repeat old moments; only the extensions by `1` and `2` are new.
    let T' := T.image (Fin.cons 0) ∪ ((({1, 2} : Finset (Fin 3)) ×ˢ Finset.univ).image cand)
    have hcand : ∀ p, cand p ∈ T' := by
      rintro ⟨e, c⟩
      fin_cases e
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hrowsT c))
      all_goals exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simp))
    refine ⟨T', ?_, ?_, ?_⟩
    · calc T'.card ≤ T.card + 2 * Fintype.card X := by
            refine (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le ?_)
            refine Finset.card_image_le.trans ?_
            rw [Finset.card_product, Finset.card_univ]
            simpa only [Nat.card_eq_fintype_card] using
              Nat.mul_le_mul (by decide) (Function.card_occCount_pos_le fun x => Fin.tail (obs x))
        _ ≤ 1 + 2 * (s + 1) * Fintype.card X := by nlinarith
    · obtain ⟨rows', hrows', hunit⟩ := exists_adapted_rows_succ Subtype.val rows hE
        (Subtype.val : {σ // 0 < occCount obs σ} → Fin (s + 1) → SignType) Subtype.val_injective
        fun σ => by
          obtain ⟨x, hx⟩ := (Function.occCount_pos _ _).mp σ.property
          exact ⟨⟨Fin.tail σ.val, (Function.occCount_pos _ _).mpr ⟨x, by rw [hx]⟩⟩, rfl⟩
      refine ⟨rows', fun σ => ?_, hunit⟩
      obtain ⟨c, hc⟩ := hrows' σ
      rw [← Fin.cons_self_tail (rows' σ), ← hc]
      exact hcand (rows' σ 0, c)
    · intro Y _ obs' h
      have htail := hdet (fun y => Fin.tail (obs' y))
        (fun e he => by
          rw [← sum_prod_pow_cons_zero, ← sum_prod_pow_cons_zero]
          exact h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)))
      refine occCount_eq_of_moments_cons_eq obs obs' rows Subtype.val hE (fun x => ?_)
        (fun y => ?_) (fun e c => h _ (hcand (e, c)))
      · exact ⟨⟨_, (Function.occCount_pos _ _).mpr ⟨x, rfl⟩⟩, rfl⟩
      · exact ⟨⟨_, htail ▸ (Function.occCount_pos _ _).mpr ⟨y, rfl⟩⟩, rfl⟩

/-- **The `1 + 2sr` query bound.** For a family of sign words of length `s` indexed by `r`
points, there is a set of at most `1 + 2sr` exponent words such that every finite family with
the same moments on that set has the same count table. -/
theorem exists_finset_card_le_forall_occCount_eq {X : Type*} [Fintype X]
    (obs : X → Fin s → SignType) :
    ∃ T : Finset (Fin s → Fin 3), T.card ≤ 1 + 2 * s * Fintype.card X ∧
      ∀ {Y : Type*} [Fintype Y] (obs' : Y → Fin s → SignType),
        (∀ e ∈ T, ∑ y, ∏ j, (obs' y j : ℚ) ^ (e j).val = ∑ x, ∏ j, (obs x j : ℚ) ^ (e j).val) →
          occCount obs' = occCount obs := by
  obtain ⟨T, hT, -, hdet⟩ := exists_finset_card_le_adapted X s obs
  exact ⟨T, hT, hdet⟩

/-- The sparse moments characterize the count table among *all* natural-valued vectors.
In particular, neither the support nor the total mass of a candidate needs to be supplied. -/
theorem exists_finset_card_le_forall_mulVec_eq_iff {X : Type*} [Finite X]
    (obs : X → Fin s → SignType) :
    ∃ T : Finset (Fin s → Fin 3), T.card ≤ 1 + 2 * s * Nat.card X ∧
      ∀ c : (Fin s → SignType) → ℕ,
        (∀ e ∈ T, (fullMatrix (Fin s) *ᵥ fun σ => (c σ : ℚ)) e =
          (fullMatrix (Fin s) *ᵥ fun σ => (occCount obs σ : ℚ)) e) ↔ c = occCount obs := by
  classical
  let := Fintype.ofFinite X
  obtain ⟨T, hT, hdet⟩ := exists_finset_card_le_forall_occCount_eq obs
  refine ⟨T, by rwa [Nat.card_eq_fintype_card], fun c => ⟨fun h => ?_, by rintro rfl; simp⟩⟩
  -- Realize each candidate by taking exactly `c σ` copies of the word `σ`.
  let words : (Σ σ, Fin (c σ)) → Fin s → SignType := Sigma.fst
  have hc : occCount words = c := by
    funext σ
    have hσ := Function.occCount_sigma_fst (F := fun τ => Fin (c τ)) (f := id)
      (y := σ) (n := c σ) (fun τ hτ => (Nat.card_fin _).trans (congrArg c hτ))
    have hid : occCount id σ = 1 :=
      Function.occCount_apply_of_injective id Function.injective_id σ
    simpa only [words, id_eq, hid, mul_one] using hσ
  refine hc.symm.trans (hdet words fun e he => ?_)
  have hm := h e he
  rw [← hc, fullMatrix_mulVec_occCount, fullMatrix_mulVec_occCount] at hm
  exact hm

section Sample

variable {S B R : Type*} [Fintype S] [CommMonoid B] [CommRing R] [LinearOrder R]
  [IsStrictOrderedRing R]

/-- **The `1 + 2sr` query bound for samples.** For `s` tests on `r` sample points, there is a
set of at most `1 + 2sr` exponent words such that every finite sample of monoid homomorphisms
and tests with the same sums of signs at these words has the same sign word counts. -/
theorem exists_finset_card_le_forall_occCount_sign_eq (ev : S → B →* R) (q : Fin s → B) :
    ∃ T : Finset (Fin s → Fin 3), T.card ≤ 1 + 2 * s * Fintype.card S ∧
      ∀ {S' B' R' : Type*} [Fintype S'] [CommMonoid B'] [CommRing R'] [LinearOrder R']
        [IsStrictOrderedRing R'] (ev' : S' → B' →* R') (q' : Fin s → B'),
        (∀ e ∈ T, ∑ a, (SignType.sign (ev' a (∏ j, q' j ^ (e j).val)) : ℤ) =
          ∑ a, (SignType.sign (ev a (∏ j, q j ^ (e j).val)) : ℤ)) →
        occCount (fun a j => SignType.sign (ev' a (q' j))) =
          occCount (fun a j => SignType.sign (ev a (q j))) := by
  obtain ⟨T, hT, hdet⟩ :=
    exists_finset_card_le_forall_occCount_eq fun a j => SignType.sign (ev a (q j))
  refine ⟨T, hT, fun ev' q' h => hdet _ fun e he => ?_⟩
  have h' := congrArg (Int.cast : ℤ → ℚ) (h e he)
  simp only [Int.cast_sum, SignType.intCast_cast] at h'
  rwa [sum_sign_prod_pow, sum_sign_prod_pow] at h'

end Sample

end TauCeti.SignDetermination
