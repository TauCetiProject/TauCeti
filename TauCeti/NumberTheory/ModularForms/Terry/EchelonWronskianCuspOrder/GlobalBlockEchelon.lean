/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin Cheng Guu
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.EchelonWronskianCuspOrder.BlockEchelon
public import TauCeti.NumberTheory.ModularForms.Terry.EchelonWronskianCuspOrder.OrdinaryWronskian

/-!
# Combining equal-shift echelon blocks

The integer leading orders separate rows inside one equal-shift block.  The stipulated
nonintegral differences between distinct normalized shifts then separate the shifted orders
globally.  This is the precise bridge from block echelon reduction to the Wronskian Vandermonde.
-/

public noncomputable section

namespace TauCeti.EchelonWronskian

/-- Assemble row changes on the equal-shift blocks into one block-diagonal row change. -/
@[expose]
public def blockRowChange {β : Type*} [DecidableEq β] (m : β → ℕ)
    (U : ∀ b, Matrix (Fin (m b)) (Fin (m b)) ℂ) :
    Matrix (Σ b, Fin (m b)) (Σ b, Fin (m b)) ℂ :=
  Matrix.blockDiagonal' U

/-- Assemble the integer pivot orders produced separately in each equal-shift block. -/
@[expose]
public def blockPivotOrder {β : Type*} {m : β → ℕ} (p : ∀ b, Fin (m b) → ℤ) :
    (Σ b, Fin (m b)) → ℤ
  | ⟨b, i⟩ => p b i

/-- Assemble a scalar attached to every row of every equal-shift block. -/
@[expose]
public def blockRowScalar {β : Type*} {m : β → ℕ} (c : ∀ b, Fin (m b) → ℂ) :
    (Σ b, Fin (m b)) → ℂ
  | ⟨b, i⟩ => c b i

/-- Apply a constant row change to coefficient sequences indexed by an arbitrary finite type. -/
@[expose]
public def transformCoefficientsOn {ι : Type*} [Fintype ι]
    (U : Matrix ι ι ℂ) (a : ι → ℤ → ℂ) : ι → ℤ → ℂ :=
  fun i k => ∑ j, U i j * a j k

/-- Transport an assembled block row change back to the original `Fin n` indexing. -/
@[expose]
public def reindexBlockRowChange {β : Type*} [DecidableEq β] {m : β → ℕ} {n : ℕ}
    (e : Fin n ≃ (Σ b, Fin (m b)))
    (U : ∀ b, Matrix (Fin (m b)) (Fin (m b)) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.reindex e.symm e.symm (blockRowChange m U)

/-- The reindexed row change has no entries between distinct equal-shift blocks. -/
theorem reindexBlockRowChange_apply_of_fst_ne {β : Type*} [DecidableEq β]
    {m : β → ℕ} {n : ℕ} (e : Fin n ≃ (Σ b, Fin (m b)))
    (U : ∀ b, Matrix (Fin (m b)) (Fin (m b)) ℂ) (i j : Fin n)
    (hij : (e i).1 ≠ (e j).1) :
    reindexBlockRowChange e U i j = 0 := by
  rw [reindexBlockRowChange, Matrix.reindex_apply]
  simp [blockRowChange, Matrix.blockDiagonal'_apply, hij]

/-- Coefficient transformation is unchanged when both the matrix and coefficient family are
transported back along the original indexing equivalence. -/
theorem transformCoefficients_reindexBlockRowChange {β : Type*} [Fintype β] [DecidableEq β]
    {m : β → ℕ} {n : ℕ} (e : Fin n ≃ (Σ b, Fin (m b)))
    (U : ∀ b, Matrix (Fin (m b)) (Fin (m b)) ℂ)
    (a : (Σ b, Fin (m b)) → ℤ → ℂ) (i : Fin n) (k : ℤ) :
    transformCoefficients (reindexBlockRowChange e U) (fun j => a (e j)) i k =
      transformCoefficientsOn (blockRowChange m U) a (e i) k := by
  classical
  unfold transformCoefficients transformCoefficientsOn reindexBlockRowChange
  simp only [Matrix.reindex_apply]
  change (∑ j : Fin n, blockRowChange m U (e i) (e j) * a (e j) k) =
    ∑ x, blockRowChange m U (e i) x * a x k
  exact e.sum_comp (fun x => blockRowChange m U (e i) x * a x k)

/-- A block-diagonal matrix is invertible when every diagonal block is invertible. -/
theorem blockRowChange_det_ne_zero {β : Type*} [Fintype β] [DecidableEq β]
    (m : β → ℕ) (U : ∀ b, Matrix (Fin (m b)) (Fin (m b)) ℂ)
    (hU : ∀ b, (U b).det ≠ 0) : (blockRowChange m U).det ≠ 0 := by
  have hpi : IsUnit U := Pi.isUnit_iff.mpr fun b =>
    (Matrix.isUnit_iff_isUnit_det (U b)).mpr (isUnit_iff_ne_zero.mpr (hU b))
  have hblock : IsUnit (blockRowChange m U) :=
    hpi.map (Matrix.blockDiagonal'RingHom
      (o := β) (α := ℂ) (m' := fun b => Fin (m b)))
  exact (Matrix.isUnit_iff_isUnit_det _).mp hblock |>.ne_zero

/-- Reindexing the assembled row change preserves its nonzero determinant. -/
theorem reindexBlockRowChange_det_ne_zero {β : Type*} [Finite β] [DecidableEq β]
    {m : β → ℕ} {n : ℕ} (e : Fin n ≃ (Σ b, Fin (m b)))
    (U : ∀ b, Matrix (Fin (m b)) (Fin (m b)) ℂ)
    (hU : ∀ b, (U b).det ≠ 0) : (reindexBlockRowChange e U).det ≠ 0 := by
  letI : Fintype β := Fintype.ofFinite β
  rw [reindexBlockRowChange, Matrix.det_reindex_self]
  exact blockRowChange_det_ne_zero m U hU

/-- Applying the assembled block-diagonal row change to a coefficient family agrees with
applying the corresponding row change inside its own equal-shift block. -/
theorem transformCoefficients_blockRowChange {β : Type*} [Fintype β] [DecidableEq β]
    (m : β → ℕ) (U : ∀ b, Matrix (Fin (m b)) (Fin (m b)) ℂ)
    (a : (Σ b, Fin (m b)) → ℤ → ℂ) (b : β) (i : Fin (m b)) (k : ℤ) :
    transformCoefficientsOn (blockRowChange m U) a ⟨b, i⟩ k =
      transformCoefficients (U b) (fun j => a ⟨b, j⟩) i k := by
  classical
  simp only [transformCoefficientsOn, transformCoefficients, ← Finset.univ_sigma_univ,
    Finset.sum_sigma]
  rw [Fintype.sum_eq_single b]
  · simp [blockRowChange]
  · intro d hdb
    apply Finset.sum_eq_zero
    intro j _
    change Matrix.blockDiagonal' U ⟨b, i⟩ ⟨d, j⟩ * a ⟨d, j⟩ k = 0
    rw [Matrix.blockDiagonal'_apply_ne]
    · simp
    · exact hdb.symm

/-- Integer leading orders that distinguish rows inside each equal-shift block, together with
nonintegral differences between unequal shifts, give globally distinct shifted orders. -/
theorem shiftedOrder_injective {ι : Type*} (nu : ι → ℤ) (shift : ι → ℂ)
    (hsame : ∀ i j, shift i = shift j → nu i = nu j → i = j)
    (hdiff : ∀ i j, shift i ≠ shift j →
      shift i - shift j ∉ Set.range (fun z : ℤ ↦ (z : ℂ))) :
    Function.Injective (fun i ↦ (nu i : ℂ) + shift i) := by
  intro i j hij
  change (nu i : ℂ) + shift i = (nu j : ℂ) + shift j at hij
  by_cases hs : shift i = shift j
  · apply hsame i j hs
    have hcast : (nu i : ℂ) = (nu j : ℂ) := by
      rw [hs] at hij
      exact add_right_cancel hij
    exact_mod_cast hcast
  · exfalso
    apply hdiff i j hs
    refine ⟨nu j - nu i, ?_⟩
    push_cast
    linear_combination -hij

/-- Strictly increasing integer orders are sufficient for separation within an equal-shift
block. -/
theorem shiftedOrder_injective_of_strictMono {n : ℕ} (nu : Fin n → ℤ)
    (shift : Fin n → ℂ) (hnu : ∀ i j, shift i = shift j → i < j → nu i < nu j)
    (hdiff : ∀ i j, shift i ≠ shift j →
      shift i - shift j ∉ Set.range (fun z : ℤ ↦ (z : ℂ))) :
    Function.Injective (fun i ↦ (nu i : ℂ) + shift i) := by
  apply shiftedOrder_injective nu shift
  · intro i j hs hn
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (hn.not_lt (hnu i j hs hij)).elim
    · exact hij
    · exact (hn.symm.not_lt (hnu j i hs.symm hij)).elim
  · exact hdiff

/-- The complete block-assembly step.  Echelon data obtained independently in every equal-shift
block gives one invertible global row change, the expected leading and vanishing statements for
every transformed row, and globally distinct shifted orders. -/
theorem assemble_equalShift_echelon_blocks {β : Type*} [Fintype β] [DecidableEq β]
    (m : β → ℕ) (a : (Σ b, Fin (m b)) → ℤ → ℂ)
    (shift : β → ℂ) (p : ∀ b, Fin (m b) → ℤ)
    (U : ∀ b, Matrix (Fin (m b)) (Fin (m b)) ℂ)
    (c : ∀ b, Fin (m b) → ℂ)
    (hp : ∀ b, StrictMono (p b)) (hU : ∀ b, (U b).det ≠ 0)
    (hc : ∀ b i, c b i = transformCoefficients (U b) (fun j => a ⟨b, j⟩) i (p b i))
    (hc0 : ∀ b i, c b i ≠ 0)
    (hzero : ∀ b i k, k < p b i →
      transformCoefficients (U b) (fun j => a ⟨b, j⟩) i k = 0)
    (hdiff : ∀ b d, b ≠ d →
      shift b - shift d ∉ Set.range (fun z : ℤ => (z : ℂ))) :
    (blockRowChange m U).det ≠ 0 ∧
      (∀ x, blockRowScalar c x =
        transformCoefficientsOn (blockRowChange m U) a x (blockPivotOrder p x)) ∧
      (∀ x, blockRowScalar c x ≠ 0) ∧
      (∀ x k, k < blockPivotOrder p x →
        transformCoefficientsOn (blockRowChange m U) a x k = 0) ∧
      Function.Injective (fun x : Σ b, Fin (m b) =>
        (blockPivotOrder p x : ℂ) + shift x.1) := by
  classical
  have hshift : Function.Injective shift := by
    intro b d hbd
    by_contra hne
    apply hdiff b d hne
    exact ⟨0, by simp [hbd]⟩
  refine ⟨blockRowChange_det_ne_zero m U hU, ?_, ?_, ?_, ?_⟩
  · rintro ⟨b, i⟩
    rw [blockRowScalar, blockPivotOrder, transformCoefficients_blockRowChange]
    exact hc b i
  · rintro ⟨b, i⟩
    exact hc0 b i
  · rintro ⟨b, i⟩ k hk
    rw [transformCoefficients_blockRowChange]
    exact hzero b i k hk
  · apply shiftedOrder_injective (blockPivotOrder p) (fun x => shift x.1)
    · rintro ⟨b, i⟩ ⟨d, j⟩ hs horder
      have hbd : b = d := hshift hs
      subst d
      have hij : i = j := (hp b).injective (by simpa [blockPivotOrder] using horder)
      subst j
      rfl
    · rintro ⟨b, i⟩ ⟨d, j⟩ hs
      exact hdiff b d (fun hbd => hs (congrArg shift hbd))

/-- Starting only from the coefficient hypotheses in each equal-shift block, construct all block
echelon data and assemble it into one global invertible row change. -/
theorem exists_equalShift_echelon_blocks {β : Type*} [Fintype β] [DecidableEq β]
    (m : β → ℕ) (a : (Σ b, Fin (m b)) → ℤ → ℂ)
    (shift : β → ℂ) (lower upper : β → ℤ)
    (hbelow : ∀ b i k, k < lower b → a ⟨b, i⟩ k = 0)
    (hwindow : ∀ b (x : Fin (m b) → ℂ),
      (∀ k, lower b ≤ k → k ≤ upper b →
        coefficientEval (fun i t => a ⟨b, i⟩ t) k x = 0) → x = 0)
    (hdiff : ∀ b d, b ≠ d →
      shift b - shift d ∉ Set.range (fun z : ℤ => (z : ℂ))) :
    ∃ (p : ∀ b, Fin (m b) → ℤ)
      (U : ∀ b, Matrix (Fin (m b)) (Fin (m b)) ℂ)
      (c : ∀ b, Fin (m b) → ℂ),
      (∀ b, StrictMono (p b)) ∧
      (∀ b i, lower b ≤ p b i ∧ p b i ≤ upper b) ∧
      (blockRowChange m U).det ≠ 0 ∧
      (∀ x, blockRowScalar c x =
        transformCoefficientsOn (blockRowChange m U) a x (blockPivotOrder p x)) ∧
      (∀ x, blockRowScalar c x ≠ 0) ∧
      (∀ x k, k < blockPivotOrder p x →
        transformCoefficientsOn (blockRowChange m U) a x k = 0) ∧
      Function.Injective (fun x : Σ b, Fin (m b) =>
        (blockPivotOrder p x : ℂ) + shift x.1) := by
  classical
  have hblocks : ∀ b, ∃ (p : Fin (m b) → ℤ)
      (U : Matrix (Fin (m b)) (Fin (m b)) ℂ) (c : Fin (m b) → ℂ),
      StrictMono p ∧ (∀ i, lower b ≤ p i ∧ p i ≤ upper b) ∧ U.det ≠ 0 ∧
      (∀ i, c i = transformCoefficients U (fun j k => a ⟨b, j⟩ k) i (p i)) ∧
      (∀ i, c i ≠ 0) ∧
      (∀ i k, k < p i → transformCoefficients U (fun j t => a ⟨b, j⟩ t) i k = 0) := by
    intro b
    exact exists_exact_coefficient_echelon_with_leading
      (fun i k => a ⟨b, i⟩ k) (lower b) (upper b)
      (hbelow b) (hwindow b)
  choose p U c hp hpwin hU hc hc0 hzero using hblocks
  obtain ⟨hUglobal, hclead, hcglobal, hzeroglobal, hinj⟩ :=
    assemble_equalShift_echelon_blocks m a shift p U c hp hU hc hc0 hzero hdiff
  exact ⟨p, U, c, hp, hpwin, hUglobal, hclead, hcglobal, hzeroglobal, hinj⟩

/-- Original-`Fin n` form of the full equal-shift block construction.  The resulting matrix,
pivots and leading scalars act directly on the originally supplied ordering. -/
theorem exists_reindexed_equalShift_echelon {β : Type*} [Finite β]
    {m : β → ℕ} {n : ℕ} (e : Fin n ≃ (Σ b, Fin (m b)))
    (a : Fin n → ℤ → ℂ) (shift : β → ℂ) (lower upper : β → ℤ)
    (hbelow : ∀ i k, k < lower (e i).1 → a i k = 0)
    (hwindow : ∀ b (x : Fin (m b) → ℂ),
      (∀ k, lower b ≤ k → k ≤ upper b →
        coefficientEval (fun i t => a (e.symm ⟨b, i⟩) t) k x = 0) → x = 0)
    (hdiff : ∀ b d, b ≠ d →
      shift b - shift d ∉ Set.range (fun z : ℤ => (z : ℂ))) :
    ∃ (p : Fin n → ℤ) (U : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℂ),
      (∀ i, lower (e i).1 ≤ p i ∧ p i ≤ upper (e i).1) ∧ U.det ≠ 0 ∧
      (∀ i, c i = transformCoefficients U a i (p i)) ∧
      (∀ i, c i ≠ 0) ∧
      (∀ i k, k < p i → transformCoefficients U a i k = 0) ∧
      (∀ i j, (e i).1 ≠ (e j).1 → U i j = 0) ∧
      Function.Injective (fun i => (p i : ℂ) + shift (e i).1) := by
  classical
  letI : Fintype β := Fintype.ofFinite β
  let aσ : (Σ b, Fin (m b)) → ℤ → ℂ := fun x => a (e.symm x)
  have hbelowσ : ∀ b i k, k < lower b → aσ ⟨b, i⟩ k = 0 := by
    intro b i k hk
    simpa [aσ] using hbelow (e.symm ⟨b, i⟩) k (by simpa using hk)
  have hwindowσ : ∀ b (x : Fin (m b) → ℂ),
      (∀ k, lower b ≤ k → k ≤ upper b →
        coefficientEval (fun i t => aσ ⟨b, i⟩ t) k x = 0) → x = 0 := by
    simpa [aσ] using hwindow
  obtain ⟨p, Ub, c, _hp, hpwin, hU, hclead, hc, hzero, hinj⟩ :=
    exists_equalShift_echelon_blocks m aσ shift lower upper hbelowσ hwindowσ
      hdiff
  refine ⟨fun i => blockPivotOrder p (e i), reindexBlockRowChange e Ub,
    fun i => blockRowScalar c (e i), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact hpwin (e i).1 (e i).2
  · rw [reindexBlockRowChange, Matrix.det_reindex_self]
    exact hU
  · intro i
    rw [show transformCoefficients (reindexBlockRowChange e Ub) a i
        (blockPivotOrder p (e i)) =
        transformCoefficientsOn (blockRowChange m Ub) aσ (e i)
          (blockPivotOrder p (e i)) by
      simpa [aσ] using
        transformCoefficients_reindexBlockRowChange e Ub aσ i
          (blockPivotOrder p (e i))]
    simpa [aσ] using hclead (e i)
  · intro i
    exact hc (e i)
  · intro i k hk
    rw [show transformCoefficients (reindexBlockRowChange e Ub) a i k =
        transformCoefficientsOn (blockRowChange m Ub) aσ (e i) k by
      simpa [aσ] using transformCoefficients_reindexBlockRowChange e Ub aσ i k]
    simpa [aσ] using hzero (e i) k hk
  · intro i j hij
    exact reindexBlockRowChange_apply_of_fst_ne e Ub i j hij
  · exact hinj.comp e.injective

/-- Coefficient uniqueness derives the finite separating window in every equal-shift block;
no a priori universal coefficient bound is required.  The resulting echelon data acts on the
original `Fin n` ordering. -/
theorem exists_reindexed_equalShift_echelon_of_unique {β : Type*}
    [Finite β] {m : β → ℕ} {n : ℕ}
    (e : Fin n ≃ (Σ b, Fin (m b))) (a : Fin n → ℤ → ℂ)
    (shift : β → ℂ) (lower : β → ℤ)
    (hbelow : ∀ i k, k < lower (e i).1 → a i k = 0)
    (hsep : ∀ b (x : Fin (m b) → ℂ),
      (∀ k, coefficientEval (fun i t ↦ a (e.symm ⟨b, i⟩) t) k x = 0) → x = 0)
    (hdiff : ∀ b d, b ≠ d →
      shift b - shift d ∉ Set.range (fun z : ℤ ↦ (z : ℂ))) :
    ∃ (upper : β → ℤ) (p : Fin n → ℤ)
      (U : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℂ),
      (∀ i, lower (e i).1 ≤ p i ∧ p i ≤ upper (e i).1) ∧ U.det ≠ 0 ∧
      (∀ i, c i = transformCoefficients U a i (p i)) ∧
      (∀ i, c i ≠ 0) ∧
      (∀ i k, k < p i → transformCoefficients U a i k = 0) ∧
      (∀ i j, (e i).1 ≠ (e j).1 → U i j = 0) ∧
      Function.Injective (fun i ↦ (p i : ℂ) + shift (e i).1) := by
  classical
  letI : Fintype β := Fintype.ofFinite β
  have hwindow : ∀ b, ∃ N : ℤ, lower b ≤ N ∧
      ∀ x : Fin (m b) → ℂ, (∀ k, lower b ≤ k → k ≤ N →
        coefficientEval (fun i t ↦ a (e.symm ⟨b, i⟩) t) k x = 0) → x = 0 := by
    intro b
    apply exists_integer_separating_window
    · intro i k hk
      exact hbelow (e.symm ⟨b, i⟩) k (by simpa using hk)
    · exact hsep b
  choose upper _hlower hwindow using hwindow
  obtain ⟨p, U, c, hp, hU, hlead, hc, hzero, hblock, hinj⟩ :=
    exists_reindexed_equalShift_echelon e a shift lower upper hbelow hwindow hdiff
  exact ⟨upper, p, U, c, hp, hU, hlead, hc, hzero, hblock, hinj⟩

end TauCeti.EchelonWronskian

end
