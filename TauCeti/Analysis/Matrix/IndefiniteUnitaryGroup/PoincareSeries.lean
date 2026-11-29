/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Matrix.ColumnRowPartitioned
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Poincaré series on products of the domains of `U(p, q)`

The group acts on the matrix domain by fractional linear transformations. At the origin the
determinant of the defect matrix is the inverse squared modulus of the lower-right block
determinant. The uniform Poincaré series estimate follows by counting separated points in dyadic
matrix boxes; a discrete subgroup is entry-separated, so the estimate applies to every discrete
subgroup.

## References

* Levent Alpöge, *Formalization of the Riemann hypothesis for Dirichlet L-functions*,
  `ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/`
  <https://github.com/leanprover-community/riemann-hypothesis/tree/40e56bab026552e089d7afcfeff08d2defb9c005/src/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds>,
  in particular `SumBoundStatement.lean` (`SumBoundStatement`) and
  `SumBoundStatementPfC.lean` (`sumBd_sum`).
-/

public section

noncomputable section

open Matrix LieAlgebra.Orthogonal
open scoped ComplexOrder MatrixOrder

namespace TauCeti.Matrix.indefiniteUnitaryGroup

variable {p q f : ℕ}

private abbrev U (p q : ℕ) := indefiniteUnitaryGroup (Fin p) (Fin q) ℂ
private abbrev Mat (p q : ℕ) := Matrix (Fin p) (Fin q) ℂ
private abbrev BlockMat (p q : ℕ) := Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ

private abbrev matrix (g : U p q) : BlockMat p q := (g.val : BlockMat p q)

/-- The rectangular matrix domain of `U(p, q)`, defined by positivity of the defect
`1 - Z * Zᴴ`. -/
@[expose] def Domain (p q : ℕ) := {Z : Matrix (Fin p) (Fin q) ℂ // (1 - Z * Zᴴ).PosDef}

instance : Zero (Domain p q) :=
  ⟨⟨0, by simpa using (PosDef.one : (1 : Mat p p).PosDef)⟩⟩

private theorem posDef_one_sub_conjTranspose_mul {Z : Mat p q}
    (hZ : (1 - Z * Zᴴ).PosDef) : (1 - Zᴴ * Z).PosDef := by
  let _ : Invertible (1 : Mat p p) := invertibleOne
  let _ : Invertible (1 : Mat q q) := invertibleOne
  have h₁ : (fromBlocks (1 : Mat p p) Z Zᴴ (1 : Mat q q)).PosSemidef := by
    apply (PosDef.fromBlocks₂₂ _ _ PosDef.one).2
    simpa using hZ.posSemidef
  have h₂ : (1 - Zᴴ * Z).PosSemidef := by
    simpa using (PosDef.fromBlocks₁₁ _ _ PosDef.one).1 h₁
  exact h₂.posDef_iff_det_ne_zero.2 (by
    rw [← det_one_sub_mul_comm]
    exact hZ.det_pos.ne')

private def numerator (g : U p q) (Z : Mat p q) : Mat p q :=
  (matrix g).toBlocks₁₁ * Z + (matrix g).toBlocks₁₂

private def denominator (g : U p q) (Z : Mat p q) : Mat q q :=
  (matrix g).toBlocks₂₁ * Z + (matrix g).toBlocks₂₂

private theorem mul_graph (g : U p q) (Z : Mat p q) :
    matrix g * fromRows Z (1 : Mat q q) = fromRows (numerator g Z) (denominator g Z) := by
  conv_lhs => rw [← fromBlocks_toBlocks (matrix g)]
  rw [fromBlocks_mul_fromRows]
  simp [numerator, denominator]

private theorem graph_form (X : Mat p q) (Y : Mat q q) :
    (fromRows X Y)ᴴ * indefiniteDiagonal (Fin p) (Fin q) ℂ * fromRows X Y =
      Xᴴ * X - Yᴴ * Y := by
  rw [Matrix.mul_assoc, indefiniteDiagonal_eq_fromBlocks, fromBlocks_mul_fromRows,
    conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  simp [sub_eq_add_neg]

private theorem denominator_gram (g : U p q) (Z : Mat p q) :
    (denominator g Z)ᴴ * denominator g Z - (numerator g Z)ᴴ * numerator g Z = 1 - Zᴴ * Z := by
  let J := indefiniteDiagonal (Fin p) (Fin q) ℂ
  let F := fromRows Z (1 : Mat q q)
  have h : (matrix g * F)ᴴ * J * (matrix g * F) = Fᴴ * J * F := by
    calc
      _ = Fᴴ * (star (matrix g) * J * matrix g) * F := by
        simp only [conjTranspose_mul, Matrix.mul_assoc, star_eq_conjTranspose]
      _ = _ := by rw [mem_unitaryGroupOf_iff.mp g.property]
  dsimp only [J, F] at h
  rw [mul_graph, graph_form, graph_form] at h
  simpa using congrArg Neg.neg h

private theorem isUnit_denominator (g : U p q) (Z : Domain p q) :
    IsUnit (denominator g Z.val) := by
  have h := posDef_one_sub_conjTranspose_mul Z.property
  have hV : ((denominator g Z.val)ᴴ * denominator g Z.val).PosDef := by
    simpa only [← denominator_gram g Z.val, sub_add_cancel] using
      h.add_posSemidef (posSemidef_conjTranspose_mul_self (numerator g Z.val))
  exact isUnit_of_mul_isUnit_right hV.isUnit

private def fractionalLinear (g : U p q) (Z : Domain p q) : Domain p q :=
  ⟨numerator g Z.val * (denominator g Z.val)⁻¹, by
    let V := denominator g Z.val
    let Y := numerator g Z.val * V⁻¹
    have hV := isUnit_denominator g Z
    have hdet := (isUnit_iff_isUnit_det V).1 hV
    have hYV : Y * V = numerator g Z.val := by
      simp [Y, Matrix.mul_assoc, nonsing_inv_mul V hdet]
    have hgram : Vᴴ * (1 - Yᴴ * Y) * V = 1 - Z.valᴴ * Z.val := by
      calc
        _ = Vᴴ * V - (Y * V)ᴴ * (Y * V) := by
          simp [Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul, conjTranspose_mul]
        _ = _ := by rw [hYV, denominator_gram]
    have hY : (1 - Yᴴ * Y).PosDef := by
      apply (hV.posDef_star_left_conjugate_iff).1
      rw [star_eq_conjTranspose, hgram]
      exact posDef_one_sub_conjTranspose_mul Z.property
    simpa only [conjTranspose_conjTranspose] using
      posDef_one_sub_conjTranspose_mul (Z := Yᴴ)
        (by simpa only [conjTranspose_conjTranspose] using hY)⟩

private theorem graph_fractionalLinear (g : U p q) (Z : Domain p q) :
    fromRows (fractionalLinear g Z).val (1 : Mat q q) * denominator g Z.val =
      matrix g * fromRows Z.val (1 : Mat q q) := by
  rw [mul_graph, fromRows_mul]
  simp [fractionalLinear, Matrix.mul_assoc,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (isUnit_denominator g Z))]

private theorem eq_fractionalLinear_of_graph_mul {g : U p q} {Z W : Domain p q} {V : Mat q q}
    (h : fromRows W.val 1 * V = matrix g * fromRows Z.val (1 : Mat q q)) :
    W = fractionalLinear g Z := by
  rw [fromRows_mul, mul_graph, Matrix.one_mul] at h
  obtain ⟨hW, rfl⟩ := fromRows_inj h
  apply Subtype.ext
  -- The value of `fractionalLinear` is this quotient by definition.
  change W.val = numerator g Z.val * (denominator g Z.val)⁻¹
  rw [← hW, Matrix.mul_assoc, mul_nonsing_inv _
    ((isUnit_iff_isUnit_det _).1 (isUnit_denominator g Z)), Matrix.mul_one]

/-- The fractional linear action of `U(p, q)` on its matrix domain. -/
@[no_expose] instance instMulActionDomain :
    MulAction (indefiniteUnitaryGroup (Fin p) (Fin q) ℂ) (Domain p q) := by
  refine { smul := fractionalLinear, one_smul := ?one, mul_smul := ?mul }
  case one =>
    intro Z
    symm
    apply eq_fractionalLinear_of_graph_mul (V := 1)
    rw [show matrix (1 : U p q) = 1 from rfl, Matrix.mul_one, Matrix.one_mul]
  case mul =>
    intro g h Z
    symm
    -- The scalar action is `fractionalLinear` by construction.
    change fractionalLinear g (fractionalLinear h Z) = fractionalLinear (g * h) Z
    apply eq_fractionalLinear_of_graph_mul
      (V := denominator g (fractionalLinear h Z).val * denominator h Z.val)
    rw [← Matrix.mul_assoc, graph_fractionalLinear, Matrix.mul_assoc, graph_fractionalLinear,
      ← Matrix.mul_assoc]
    rfl

/-- The action in block coordinates, with the nonsingular inverse of the denominator. -/
theorem smul_val (g : indefiniteUnitaryGroup (Fin p) (Fin q) ℂ) (Z : Domain p q) :
    let M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ := g.val
    (g • Z).val =
      (M.toBlocks₁₁ * Z.val + M.toBlocks₁₂) * (M.toBlocks₂₁ * Z.val + M.toBlocks₂₂)⁻¹ := by
  rfl

private theorem exists_smul_zero_eq (Z : Domain p q) : ∃ g : U p q, g • 0 = Z := by
  -- The two block columns are orthogonal for the indefinite form. Normalize each
  -- by the inverse square root of its defect matrix.
  let P := 1 - Z.val * Z.valᴴ
  let Q := 1 - Z.valᴴ * Z.val
  let S := (CFC.sqrt P)⁻¹
  let T := (CFC.sqrt Q)⁻¹
  let J := indefiniteDiagonal (Fin p) (Fin q) ℂ
  let F := fromBlocks (1 : Mat p p) Z.val Z.valᴴ (1 : Mat q q)
  let E := fromBlocks S (0 : Mat p q) (0 : Mat q p) T
  have hP : P.PosDef := Z.property
  have hQ : Q.PosDef := posDef_one_sub_conjTranspose_mul hP
  have hF : Fᴴ * J * F = fromBlocks P 0 0 (-Q) := by
    simp [F, J, P, Q, indefiniteDiagonal_eq_fromBlocks, fromBlocks_conjTranspose,
      fromBlocks_multiply, sub_eq_add_neg]
  have hwhite {n : ℕ} {A : Mat n n} (hA : A.PosDef) :
      ((CFC.sqrt A)⁻¹)ᴴ * A * (CFC.sqrt A)⁻¹ = 1 := by
    have hs : ((CFC.sqrt A)⁻¹)ᴴ = (CFC.sqrt A)⁻¹ :=
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian.inv.eq
    simpa only [hs] using hA.inv_sqrt_mul_mul_conjTranspose_inv_sqrt
  have hE : Eᴴ * fromBlocks P 0 0 (-Q) * E = J := by
    have hS : Sᴴ * P * S = 1 := hwhite hP
    have hT : Tᴴ * Q * T = 1 := hwhite hQ
    simp [E, J, indefiniteDiagonal_eq_fromBlocks, fromBlocks_conjTranspose, fromBlocks_multiply,
      hS, hT]
  have hFE : (F * E)ᴴ * J * (F * E) = J := by
    calc
      _ = Eᴴ * (Fᴴ * J * F) * E := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = J := by rw [hF, hE]
  have hu : IsUnit (F * E) := by
    apply isUnit_of_mul_isUnit_right (x := (F * E)ᴴ * J)
    rw [hFE]
    exact isUnit_indefiniteDiagonal
  let g : U p q := ⟨hu.unit,
    mem_unitaryGroupOf_iff.2 (by simpa only [hu.unit_spec, star_eq_conjTranspose] using hFE)⟩
  refine ⟨g, (eq_fractionalLinear_of_graph_mul (g := g) (Z := 0) (W := Z) (V := T) ?_).symm⟩
  -- `matrix g` is the matrix of `hu.unit`, and `(0 : Domain p q).val` is `0`, by definition.
  change fromRows Z.val 1 * T = (hu.unit : BlockMat p q) * fromRows 0 1
  rw [hu.unit_spec]
  simp [F, E, fromBlocks_multiply, fromBlocks_mul_fromRows, fromRows_mul]

private theorem det_gram_re {n : ℕ} (D : Mat n n) :
    ((Dᴴ * D).det).re = Complex.normSq D.det := by
  rw [det_mul, det_conjTranspose, Complex.star_def, mul_comm, Complex.mul_conj]
  exact Complex.ofReal_re _

private theorem det_defect_smul_zero (g : U p q) :
    ((1 - (g • (0 : Domain p q)).val * (g • (0 : Domain p q)).valᴴ).det).re =
      (Complex.normSq (matrix g).toBlocks₂₂.det)⁻¹ := by
  let V := denominator g (0 : Mat p q)
  let W := (g • (0 : Domain p q)).val
  -- `(0 : Domain p q).val` is `0` and `W` is the quotient defining the action, by definition.
  have hV := (isUnit_iff_isUnit_det _).1 (isUnit_denominator g (0 : Domain p q))
  change IsUnit V.det at hV
  have hWV : W * V = numerator g (0 : Mat p q) := by
    change (numerator g 0 * V⁻¹) * V = numerator g 0
    rw [Matrix.mul_assoc, nonsing_inv_mul V hV, Matrix.mul_one]
  have hgram : Vᴴ * (1 - Wᴴ * W) * V = 1 := by
    calc
      _ = Vᴴ * V - (W * V)ᴴ * (W * V) := by
        simp [Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul, conjTranspose_mul]
      _ = 1 := by simpa [V, hWV] using denominator_gram g (0 : Mat p q)
  have hdet : (1 - Wᴴ * W).det * (Vᴴ * V).det = 1 := by
    simpa only [det_mul, det_one, mul_left_comm, mul_assoc] using congrArg det hgram
  have hnorm : (Vᴴ * V).det = (Complex.normSq V.det : ℂ) := by
    rw [det_mul, det_conjTranspose, Complex.star_def, mul_comm, Complex.mul_conj]
  have hn : Complex.normSq V.det ≠ 0 := by simpa using hV.ne_zero
  -- Fold the local abbreviation `W` in the goal.
  change ((1 - W * Wᴴ).det).re = _
  rw [hnorm] at hdet
  have heq := (eq_div_iff (by exact_mod_cast hn)).2 hdet
  rw [det_one_sub_mul_comm, heq]
  simp [V, denominator, ← Complex.ofReal_inv]

section Frobenius

open scoped Matrix.Norms.Frobenius

private theorem _root_.Matrix.re_trace_gram {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) :
    ((Mᴴ * M).trace).re = ‖M‖ ^ 2 := by
  have h := inner_self_eq_norm_sq (𝕜 := ℂ) M
  rwa [frobenius_inner_eq_trace_conjTranspose_mul] at h

private theorem one_add_sum_le_prod {ι : Type*} (t : Finset ι) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) :
    1 + ∑ i ∈ t, a i ≤ ∏ i ∈ t, (1 + a i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have ht : 0 ≤ ∑ k ∈ t, a k := Finset.sum_nonneg fun k _ ↦ ha k
    calc
      _ ≤ (1 + a i) * (1 + ∑ k ∈ t, a k) := by nlinarith [ha i]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (by linarith [ha i])

private theorem one_add_re_trace_le_re_det_one_add {n : ℕ} {M : Mat n n}
    (hM : M.PosSemidef) : 1 + M.trace.re ≤ (1 + M).det.re := by
  have hdet := hM.isHermitian.det_one_sub_smul (-1 : ℂ)
  have hprod : (1 + M).det = ((∏ i, (1 + hM.isHermitian.eigenvalues i) : ℝ) : ℂ) := by
    calc
      _ = ∏ i, (1 - (-1 : ℂ) * (hM.isHermitian.eigenvalues i : ℂ)) := by simpa using hdet
      _ = _ := by simp
  rw [hprod, Complex.ofReal_re, ← RCLike.re_to_complex, hM.isHermitian.re_trace_eq_sum_eigenvalues]
  exact one_add_sum_le_prod Finset.univ _ hM.eigenvalues_nonneg

private theorem block_gram (g : U p q) :
    let M := matrix g
    M.toBlocks₁₁ᴴ * M.toBlocks₁₁ = 1 + M.toBlocks₂₁ᴴ * M.toBlocks₂₁ ∧
    M.toBlocks₂₂ᴴ * M.toBlocks₂₂ = 1 + M.toBlocks₁₂ᴴ * M.toBlocks₁₂ ∧
    M.toBlocks₂₂ * M.toBlocks₂₂ᴴ = 1 + M.toBlocks₂₁ * M.toBlocks₂₁ᴴ := by
  dsimp only
  have hl := mem_unitaryGroupOf_iff.mp g.property
  have hr := mem_indefiniteUnitaryGroup_iff'.1 g.property
  rw [star_eq_conjTranspose] at hl hr
  conv_lhs at hl => rw [← fromBlocks_toBlocks (g.val : BlockMat p q)]
  conv_lhs at hr => rw [← fromBlocks_toBlocks (g.val : BlockMat p q)]
  simp only [indefiniteDiagonal_eq_fromBlocks, fromBlocks_conjTranspose, fromBlocks_multiply,
    Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add,
    Matrix.mul_neg, Matrix.neg_mul] at hl hr
  have hA := congrArg Matrix.toBlocks₁₁ hl
  have hD := congrArg Matrix.toBlocks₂₂ hl
  have hD' := congrArg Matrix.toBlocks₂₂ hr
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₂] at hA hD hD'
  simp only [← sub_eq_add_neg] at hA hD hD'
  exact ⟨eq_add_of_sub_eq hA,
    eq_add_of_sub_eq (by simpa only [neg_sub, neg_neg] using congrArg Neg.neg hD),
    eq_add_of_sub_eq (by simpa only [neg_sub, neg_neg] using congrArg Neg.neg hD')⟩

private theorem det_lowerRight_bounds (g : U p q) :
    let M := matrix g
    1 + ‖M.toBlocks₁₂‖ ^ 2 ≤ Complex.normSq M.toBlocks₂₂.det ∧
    1 + ‖M.toBlocks₂₁‖ ^ 2 ≤ Complex.normSq M.toBlocks₂₂.det := by
  dsimp only
  obtain ⟨-, hD, hD'⟩ := block_gram g
  constructor
  · rw [← det_gram_re, hD, ← re_trace_gram]
    exact one_add_re_trace_le_re_det_one_add (posSemidef_conjTranspose_mul_self _)
  · have h := one_add_re_trace_le_re_det_one_add
      (posSemidef_self_mul_conjTranspose (matrix g).toBlocks₂₁)
    have hnorm : (((matrix g).toBlocks₂₂ * (matrix g).toBlocks₂₂ᴴ).det).re =
        Complex.normSq (matrix g).toBlocks₂₂.det := by
      rw [det_mul, mul_comm, ← det_mul, det_gram_re]
    rwa [trace_mul_comm, re_trace_gram, ← hD', hnorm] at h

private theorem one_le_det_lowerRight (g : U p q) :
    1 ≤ Complex.normSq (matrix g).toBlocks₂₂.det :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans (det_lowerRight_bounds g).1

private theorem entry_sq_le_det_lowerRight (g : U p q) (i j : Fin p ⊕ Fin q) :
    ‖matrix g i j‖ ^ 2 ≤ ((p + q : ℕ) + 1 : ℝ) * Complex.normSq (matrix g).toBlocks₂₂.det := by
  obtain ⟨hA, hD, -⟩ := block_gram g
  obtain ⟨hB, hC⟩ := det_lowerRight_bounds g
  have htrace {n : ℕ} (S : Mat n n) : (trace (1 + S)).re = (n : ℝ) + S.trace.re := by
    simp [trace_add]
  have hfA : ‖(matrix g).toBlocks₁₁‖ ^ 2 = (p : ℝ) + ‖(matrix g).toBlocks₂₁‖ ^ 2 := by
    rw [← re_trace_gram, hA, htrace, re_trace_gram]
  have hfD : ‖(matrix g).toBlocks₂₂‖ ^ 2 = (q : ℝ) + ‖(matrix g).toBlocks₁₂‖ ^ 2 := by
    rw [← re_trace_gram, hD, htrace, re_trace_gram]
  have entry_sq_le {m n : ℕ} (M : Mat m n) (i : Fin m) (j : Fin n) : ‖M i j‖ ^ 2 ≤ ‖M‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le_frobenius_norm M i j) 2
  have h₁ := one_le_det_lowerRight g
  have hp : (p : ℝ) ≤ (p : ℝ) * Complex.normSq (matrix g).toBlocks₂₂.det :=
    le_mul_of_one_le_right (by positivity) h₁
  have hq : (q : ℝ) ≤ (q : ℝ) * Complex.normSq (matrix g).toBlocks₂₂.det :=
    le_mul_of_one_le_right (by positivity) h₁
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      exact (entry_sq_le (matrix g).toBlocks₁₁ i j).trans
        (by rw [hfA]; push_cast; nlinarith)
    | inr j =>
      exact (entry_sq_le (matrix g).toBlocks₁₂ i j).trans (by push_cast; nlinarith)
  | inr i =>
    cases j with
    | inl j =>
      exact (entry_sq_le (matrix g).toBlocks₂₁ i j).trans (by push_cast; nlinarith)
    | inr j =>
      exact (entry_sq_le (matrix g).toBlocks₂₂ i j).trans
        (by rw [hfD]; push_cast; nlinarith)

end Frobenius

private theorem norm_inv_entry (g : U p q) (i j : Fin p ⊕ Fin q) :
    ‖matrix g⁻¹ i j‖ = ‖matrix g j i‖ := by
  let J := indefiniteDiagonal (Fin p) (Fin q) ℂ
  have hJ (k : Fin p ⊕ Fin q) : ‖J k k‖ = 1 := by
    rcases indefiniteDiagonal_apply_self_eq_one_or_eq_neg_one (R := ℂ) k with hk | hk <;>
      simp [J, hk]
  have h : matrix g⁻¹ = J * star (matrix g) * J := by
    rw [matrix, Subgroup.coe_inv, val_inv_of_mem_indefiniteUnitaryGroup g.property]
  have he : (J * star (matrix g) * J) i j = J i i * star (matrix g j i) * J j j := by
    simp [J, indefiniteDiagonal, Matrix.mul_diagonal, Matrix.diagonal_mul,
      star_eq_conjTranspose, conjTranspose_apply, diagonal_apply_eq]
  rw [h, he, norm_mul, norm_mul, hJ, hJ]
  simp

/-- The potential on a product of the matrix domains, summed over its factors. -/
@[expose] def productPotential (Z : Fin f → Domain p q) : ℝ :=
  -∑ k, Real.log ((1 - (Z k).val * (Z k).valᴴ).det).re

/-- Every nonidentity element of the subgroup has an entry differing from that of the
identity by at least `c` in some factor. -/
@[expose] def EntrySeparated (c : ℝ)
    (Γ : Subgroup (Fin f → indefiniteUnitaryGroup (Fin p) (Fin q) ℂ)) : Prop :=
  ∀ γ : Γ, γ ≠ 1 → ∃ k i j,
    c ≤ ‖(((γ.val k).val : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) - 1) i j‖

private theorem exists_entry_sub_ge {c R : ℝ} (hc : 0 < c) (hR : 0 < R)
    {Γ : Subgroup (Fin f → U p q)} (hΓ : EntrySeparated c Γ) (G : Fin f → U p q)
    {γ η : Γ} (hne : γ ≠ η) (hη : ∀ k i j, ‖matrix (η.val k * G k) i j‖ ≤ R) :
    ∃ k i j, c / (((p + q : ℕ) + 1 : ℝ) * R) ≤
      ‖matrix (γ.val k * G k) i j - matrix (η.val k * G k) i j‖ := by
  let n : ℝ := (p + q : ℕ)
  let a : ℝ := c / ((n + 1) * R)
  have ha : 0 ≤ a := by positivity
  have hne' : γ * η⁻¹ ≠ 1 := by simpa [mul_inv_eq_one] using hne
  obtain ⟨k, i, j, hδ⟩ := hΓ (γ * η⁻¹) hne'
  let x := γ.val k * G k
  let y := η.val k * G k
  rw [Subgroup.coe_mul, Subgroup.coe_inv, Pi.mul_apply, Pi.inv_apply] at hδ
  have hrel : matrix (γ.val k * (η.val k)⁻¹) - 1 =
      (matrix x - matrix y) * matrix y⁻¹ := by
    simp [x, y, matrix, Matrix.sub_mul, Matrix.mul_assoc]
  by_contra! h
  rw [hrel, Matrix.mul_apply] at hδ
  have hsum : ‖∑ l, (matrix x - matrix y) i l * matrix y⁻¹ l j‖ ≤ n * (a * R) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _l : Fin p ⊕ Fin q, a * R := by
        apply Finset.sum_le_sum
        intro l _
        rw [norm_mul, norm_inv_entry]
        exact mul_le_mul (h k i l).le (hη k j l) (norm_nonneg _) ha
      _ = _ := by simp [n]
  have hfactor : a * R = c / (n + 1) := by
    dsimp only [a]
    have hn : 0 < n + 1 := by positivity
    field_simp
  have hlt : n * (c / (n + 1)) < c := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  exact (hδ.trans (hsum.trans_eq (congrArg (n * ·) hfactor))).not_gt hlt

private theorem abs_sub_lt_of_floor_mul_eq {a : ℝ} (ha : 0 < a) {u v : ℝ}
    (heq : ⌊a * u⌋ = ⌊a * v⌋) : |u - v| < 1 / a := by
  have hu := Int.floor_le (a * u)
  have hv := Int.floor_le (a * v)
  have hu' := Int.lt_floor_add_one (a * u)
  have hv' := Int.lt_floor_add_one (a * v)
  rw [heq] at hu hu'
  have habs : |a * u - a * v| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  rwa [← mul_sub, abs_mul, abs_of_pos ha, mul_comm, ← lt_div_iff₀ ha] at habs

private theorem card_le_of_separated_in_box {α ι : Type*} [Fintype ι] (t : Finset α)
    (x : α → ι → ℂ) {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R)
    (hbox : ∀ u ∈ t, ∀ i, ‖x u i‖ ≤ R)
    (hsep : ∀ u ∈ t, ∀ v ∈ t, u ≠ v → ∃ i, 2 / a ≤ ‖x u i - x v i‖) :
    (t.card : ℝ) ≤ (2 * (a * R) + 3) ^ (2 * Fintype.card ι) := by
  classical
  let N := ⌈a * R⌉
  have hN := Int.le_ceil (a * R)
  have hN₀ : 0 ≤ N := Int.ceil_nonneg (by positivity)
  let cell (y : ℝ) (hy : |y| ≤ R) : Set.Icc (-N) N := ⟨⌊a * y⌋, by
    have h : |a * y| ≤ a * R := by
      rw [abs_mul, abs_of_pos ha]
      exact mul_le_mul_of_nonneg_left hy ha.le
    refine ⟨Int.le_floor.mpr ?_, Int.floor_le_iff.mpr ?_⟩
    · push_cast
      linarith [(abs_le.mp h).1]
    · linarith [(abs_le.mp h).2]⟩
  -- Points in the same cell differ by less than `1 / a` in each real coordinate.
  let code (u : ↥t) (i : ι) : Set.Icc (-N) N × Set.Icc (-N) N :=
    (cell (x u i).re ((Complex.abs_re_le_norm _).trans (hbox u u.property i)),
      cell (x u i).im ((Complex.abs_im_le_norm _).trans (hbox u u.property i)))
  have hinj : Function.Injective code := by
    intro u v h
    apply Subtype.ext
    by_contra hne
    obtain ⟨i, hi⟩ := hsep u u.property v v.property hne
    have he := congrFun h i
    have hre : ⌊a * (x u i).re⌋ = ⌊a * (x v i).re⌋ :=
      congrArg (fun z ↦ z.1.val) he
    have him : ⌊a * (x u i).im⌋ = ⌊a * (x v i).im⌋ :=
      congrArg (fun z ↦ z.2.val) he
    have hnorm := Complex.norm_le_abs_re_add_abs_im (x u i - x v i)
    rw [Complex.sub_re, Complex.sub_im] at hnorm
    rw [show (2 : ℝ) / a = 1 / a + 1 / a by ring] at hi
    exact hi.not_gt (hnorm.trans_lt
      (add_lt_add (abs_sub_lt_of_floor_mul_eq ha hre) (abs_sub_lt_of_floor_mul_eq ha him)))
  have hcount := Fintype.card_le_of_injective code hinj
  rw [Fintype.card_fun, Fintype.card_prod, ← pow_two, ← pow_mul, Fintype.card_coe] at hcount
  have hcard : (Fintype.card (Set.Icc (-N) N) : ℝ) ≤ 2 * (a * R) + 3 := by
    rw [Fintype.card_Icc]
    have hint := Int.card_Icc_of_le (a := -N) (b := N) (by omega)
    have hreal := congrArg (fun z : ℤ ↦ (z : ℝ)) hint
    push_cast at hreal
    rw [hreal]
    exact (show (N : ℝ) + 1 - -(N : ℝ) ≤ 2 * (a * R) + 3 by
      linarith [Int.ceil_lt_add_one (a * R)])
  calc
    _ ≤ (Fintype.card (Set.Icc (-N) N) : ℝ) ^ (2 * Fintype.card ι) := by exact_mod_cast hcount
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hcard _

private theorem card_coset_le {c R : ℝ} (hc : 0 < c) (hR : 1 ≤ R)
    {Γ : Subgroup (Fin f → U p q)} (hΓ : EntrySeparated c Γ) (G : Fin f → U p q)
    (t : Finset Γ) (hbox : ∀ γ ∈ t, ∀ k i j, ‖matrix (γ.val k * G k) i j‖ ≤ R) :
    (t.card : ℝ) ≤ ((4 * ((p + q : ℕ) + 1 : ℝ) / c + 3) * R ^ 2) ^ (2 * f * (p + q) ^ 2) := by
  let n : ℝ := (p + q : ℕ)
  let a : ℝ := 2 * (n + 1) * R / c
  let ι := Fin f × (Fin p ⊕ Fin q) × (Fin p ⊕ Fin q)
  have ha : 0 < a := by positivity
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have he : 2 / a = c / ((n + 1) * R) := by
    dsimp only [a]
    have hn : 0 < n + 1 := by positivity
    field_simp
  have h := card_le_of_separated_in_box (ι := ι) t
    (fun γ i ↦ matrix (γ.val i.1 * G i.1) i.2.1 i.2.2) ha hR₀.le
    (fun γ hγ i ↦ hbox γ hγ i.1 i.2.1 i.2.2) (by
      intro γ _ η hη hne
      obtain ⟨k, i, j, hij⟩ := exists_entry_sub_ge hc hR₀ hΓ G hne (hbox η hη)
      exact ⟨(k, i, j), he.trans_le hij⟩)
  have hd : 2 * Fintype.card ι = 2 * f * (p + q) ^ 2 := by
    simp [ι, pow_two, mul_assoc]
  rw [hd] at h
  refine h.trans (pow_le_pow_left₀ (by positivity) ?_ _)
  have hbase : 2 * (a * R) = (4 * (n + 1) / c) * R ^ 2 := by
    dsimp only [a]
    ring
  rw [hbase, add_mul]
  nlinarith

private def originWeight (s : ℝ) (g : U p q) : ℝ :=
  (Complex.normSq (matrix g).toBlocks₂₂.det)⁻¹ ^ s

private theorem originWeight_nonneg (s : ℝ) (g : U p q) : 0 ≤ originWeight s g :=
  Real.rpow_nonneg (inv_nonneg.mpr (Complex.normSq_nonneg _)) _

private theorem originWeight_le_one {s : ℝ} (hs : 0 ≤ s) (g : U p q) :
    originWeight s g ≤ 1 := by
  unfold originWeight
  rw [← Real.one_rpow s]
  refine Real.rpow_le_rpow (inv_nonneg.mpr (Complex.normSq_nonneg _)) ?_ hs
  simpa using (inv_le_inv₀ (zero_lt_one.trans_le (one_le_det_lowerRight g)) zero_lt_one).2
    (one_le_det_lowerRight g)

private theorem originWeight_le_of_large_entry {s R : ℝ} (hs : 0 ≤ s) (hR : 0 < R)
    (g : U p q) (i j : Fin p ⊕ Fin q) (h : R ≤ ‖matrix g i j‖) :
    originWeight s g ≤ (((p + q : ℕ) + 1 : ℝ) / R ^ 2) ^ s := by
  have hsq := (pow_le_pow_left₀ hR.le h 2).trans (entry_sq_le_det_lowerRight g i j)
  have hd := zero_lt_one.trans_le (one_le_det_lowerRight g)
  unfold originWeight
  refine Real.rpow_le_rpow (by positivity) ?_ hs
  apply (le_div_iff₀ (by positivity)).2
  rw [mul_comm, ← div_eq_mul_inv]
  exact (div_le_iff₀ hd).2 hsq

private theorem exists_dyadic_bound {ι : Type*} [Finite ι] (x : ι → ℂ) :
    ∃ j : ℕ, ∀ i, ‖x i‖ ≤ (2 : ℝ) ^ j := by
  let _ := Fintype.ofFinite ι
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (∑ i, ‖x i‖) (by norm_num : 1 < (2 : ℝ))
  exact ⟨j, fun i ↦ (Finset.single_le_sum (fun k _ ↦ norm_nonneg (x k))
    (Finset.mem_univ i)).trans hj.le⟩

private theorem dyadic_radius_sq (j : ℕ) : ((2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

/-- A tuple outside every dyadic box of radius `2 ^ j'` with `j' < j` has weight decaying like
`4 ^ (-s * j)`. -/
private theorem prod_originWeight_le_of_forall_lt {s : ℝ} (hs : 0 ≤ s) (x : Fin f → U p q)
    {j : ℕ} (hout : ∀ j' < j, ∃ k i l, (2 : ℝ) ^ j' < ‖matrix (x k) i l‖) :
    ∏ k, originWeight s (x k) ≤ (4 * ((p + q : ℕ) + 1 : ℝ)) ^ s / ((4 : ℝ) ^ s) ^ j := by
  cases j with
  | zero =>
    have hB : 1 ≤ 4 * ((p + q : ℕ) + 1 : ℝ) := by
      linarith [(Nat.cast_nonneg (p + q) : (0 : ℝ) ≤ (p + q : ℕ))]
    simpa using (Finset.prod_le_one₀ (fun _ _ ↦ originWeight_nonneg _ _)
      (fun k _ ↦ originWeight_le_one hs (x k))).trans (Real.one_le_rpow hB hs)
  | succ j =>
    obtain ⟨k, i, l, hkl⟩ := hout j j.lt_succ_self
    calc
      _ ≤ originWeight s (x k) := by
        simpa only [Finset.prod_singleton] using
          (Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_univ {k})
            (fun k' _ ↦ originWeight_nonneg s (x k'))
            (fun k' _ _ ↦ originWeight_le_one hs (x k')))
      _ ≤ ((((p + q : ℕ) : ℝ) + 1) / ((2 : ℝ) ^ j) ^ 2) ^ s :=
        originWeight_le_of_large_entry hs (by positivity) _ i l hkl.le
      _ = _ := by
        rw [dyadic_radius_sq, Real.div_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast_mul (by norm_num : 0 ≤ (4 : ℝ)), mul_comm (j : ℝ) s,
          Real.rpow_mul_natCast (by norm_num : 0 ≤ (4 : ℝ)), pow_succ,
          Real.mul_rpow (by norm_num) (by positivity)]
        field_simp

private theorem exists_uniform_coset_sum_le (p q f : ℕ) {s c : ℝ}
    (hs : 2 * (f : ℝ) * ((p + q : ℕ) : ℝ) ^ 2 < s) (hc : 0 < c) :
    ∃ C : ℝ, ∀ (Γ : Subgroup (Fin f → U p q)), EntrySeparated c Γ →
      ∀ G : Fin f → U p q,
        Summable (fun γ : Γ ↦ ∏ k, originWeight s (γ.val k * G k)) ∧
        (∑' γ : Γ, ∏ k, originWeight s (γ.val k * G k)) ≤ C := by
  classical
  let n : ℝ := (p + q : ℕ)
  let d : ℕ := 2 * f * (p + q) ^ 2
  let A : ℝ := 4 * (n + 1) / c + 3
  let B : ℝ := 4 * (n + 1)
  let r : ℝ := (4 : ℝ) ^ d / (4 : ℝ) ^ s
  have hd : (d : ℝ) < s := by simpa [d] using hs
  have hs₀ : 0 ≤ s := (Nat.cast_nonneg d).trans hd.le
  have hr : r < 1 := by
    dsimp only [r]
    rw [div_lt_one (by positivity), ← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hd
  let bound (j : ℕ) : ℝ := A ^ d * B ^ s * r ^ j
  have hsumBound : Summable bound :=
    (summable_geometric_of_lt_one (by positivity : 0 ≤ r) hr).mul_left _
  refine ⟨∑' j, bound j, fun Γ hΓ G ↦ ?_⟩
  let x (γ : Γ) (k : Fin f) := γ.val k * G k
  let w (γ : Γ) := ∏ k, originWeight s (x γ k)
  have hw (γ : Γ) : 0 ≤ w γ := Finset.prod_nonneg fun _ _ ↦ originWeight_nonneg _ _
  let ι := Fin f × (Fin p ⊕ Fin q) × (Fin p ⊕ Fin q)
  have hsome (γ : Γ) : ∃ j : ℕ, ∀ k i l, ‖matrix (x γ k) i l‖ ≤ (2 : ℝ) ^ j := by
    obtain ⟨j, hj⟩ := exists_dyadic_bound fun i : ι ↦ matrix (x γ i.1) i.2.1 i.2.2
    exact ⟨j, fun k i l ↦ hj (k, i, l)⟩
  -- Take the first dyadic box containing the tuple, so the preceding radius
  -- gives a lower bound on some entry in every shell after the first.
  let shell (γ : Γ) := Nat.find (hsome γ)
  have hbox (γ : Γ) : ∀ k i l, ‖matrix (x γ k) i l‖ ≤ (2 : ℝ) ^ shell γ :=
    Nat.find_spec (hsome γ)
  have hdecay (γ : Γ) : w γ ≤ B ^ s / ((4 : ℝ) ^ s) ^ shell γ :=
    prod_originWeight_le_of_forall_lt hs₀ (x γ) fun j hj ↦ by
      simpa only [not_forall, not_le] using Nat.find_min (hsome γ) hj
  have hshell (t : Finset Γ) (j : ℕ) : ∑ γ ∈ t with shell γ = j, w γ ≤ bound j := by
    let T := t.filter fun γ ↦ shell γ = j
    have hT (γ : Γ) (hγ : γ ∈ T) : shell γ = j := (Finset.mem_filter.mp hγ).2
    have hcard : (T.card : ℝ) ≤ (A * ((2 : ℝ) ^ j) ^ 2) ^ d :=
      card_coset_le hc (one_le_pow₀ (by norm_num)) hΓ G T fun γ hγ k i l ↦ by
        simpa only [hT γ hγ] using hbox γ k i l
    calc
      _ ≤ ∑ _γ ∈ T, B ^ s / ((4 : ℝ) ^ s) ^ j :=
        Finset.sum_le_sum fun γ hγ ↦ hT γ hγ ▸ hdecay γ
      _ = (T.card : ℝ) * (B ^ s / ((4 : ℝ) ^ s) ^ j) := by simp
      _ ≤ (A * ((2 : ℝ) ^ j) ^ 2) ^ d * (B ^ s / ((4 : ℝ) ^ s) ^ j) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = bound j := by
        rw [dyadic_radius_sq, mul_pow, ← pow_mul, Nat.mul_comm j d, pow_mul]
        simp only [bound, r, div_pow]
        ring
  have hpartial (t : Finset Γ) : ∑ γ ∈ t, w γ ≤ ∑' j, bound j := by
    let J := t.image shell
    rw [← Finset.sum_fiberwise_of_maps_to (t := J) (fun γ hγ ↦ Finset.mem_image_of_mem shell hγ) w]
    exact (Finset.sum_le_sum fun j _ ↦ hshell t j).trans
      (hsumBound.sum_le_tsum J (fun _ _ ↦ by positivity))
  exact ⟨summable_of_sum_le hw hpartial, Real.tsum_le_of_sum_le hw hpartial⟩

private theorem weight_eq_prod_originWeight (s : ℝ) (Z : Fin f → Domain p q)
    (G : Fin f → U p q) (hG : ∀ k, G k • 0 = Z k) (g : Fin f → U p q) :
    Real.exp (-s * productPotential (fun k ↦ g k • Z k)) =
      ∏ k, originWeight s (g k * G k) := by
  rw [productPotential, mul_neg, neg_mul, neg_neg, Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro k _
  rw [← hG k, ← mul_smul, det_defect_smul_zero]
  rw [originWeight, Real.rpow_def_of_pos
    (inv_pos.mpr (zero_lt_one.trans_le (one_le_det_lowerRight _))), mul_comm s]

private theorem exists_uniform_summable_bound (p q f : ℕ) {s c : ℝ}
    (hs : 2 * (f : ℝ) * ((p + q : ℕ) : ℝ) ^ 2 < s) (hc : 0 < c) :
    ∃ C : ℝ, ∀ (Γ : Subgroup (Fin f → U p q)), EntrySeparated c Γ →
      ∀ Z : Fin f → Domain p q,
        Summable (fun γ : Γ ↦ Real.exp (-s * productPotential (fun k ↦ γ.val k • Z k))) ∧
        (∑' γ : Γ, Real.exp (-s * productPotential (fun k ↦ γ.val k • Z k))) ≤ C := by
  obtain ⟨C, hC⟩ := exists_uniform_coset_sum_le p q f hs hc
  refine ⟨C, fun Γ hΓ Z ↦ ?_⟩
  choose G hG using fun k ↦ exists_smul_zero_eq (Z k)
  simp_rw [weight_eq_prod_originWeight s Z G hG]
  exact hC Γ hΓ G

open scoped Matrix.Norms.Elementwise in
/-- A discrete subgroup is entry-separated for some positive constant: the identity is isolated,
so a small entrywise neighbourhood of it meets the subgroup only at the identity. -/
theorem exists_entrySeparated
    (Γ : Subgroup (Fin f → indefiniteUnitaryGroup (Fin p) (Fin q) ℂ)) [DiscreteTopology Γ] :
    ∃ c, 0 < c ∧ EntrySeparated c Γ := by
  have hemb : Topology.IsEmbedding (Pi.map fun _ : Fin f ↦ fun g : U p q ↦ matrix g) :=
    .piMap fun _ ↦ (unitaryGroupOf.isClosedEmbedding_val isUnit_indefiniteDiagonal).isEmbedding
  have h1 : ({1} : Set Γ) ∈ nhds (1 : Γ) := (isOpen_discrete _).mem_nhds rfl
  rw [(hemb.comp .subtypeVal).nhds_eq_comap, Filter.mem_comap] at h1
  obtain ⟨t, ht, htΓ⟩ := h1
  obtain ⟨c, hc, hball⟩ := Metric.mem_nhds_iff.1 ht
  refine ⟨c, hc, fun γ hγ ↦ ?_⟩
  by_contra! h
  refine hγ (htΓ (hball ?_))
  rw [Metric.mem_ball, dist_pi_lt_iff hc]
  intro k
  rw [dist_eq_norm, Matrix.norm_lt_iff hc]
  exact h k

/-- The Poincaré series of an entry-separated subgroup converges at every point of the product
domain when `s > 2 * f * (p + q)^2`. -/
theorem summable_poincareSeries {s c : ℝ}
    (hs : 2 * (f : ℝ) * ((p + q : ℕ) : ℝ) ^ 2 < s) (hc : 0 < c)
    {Γ : Subgroup (Fin f → indefiniteUnitaryGroup (Fin p) (Fin q) ℂ)}
    (hΓ : EntrySeparated c Γ) (Z : Fin f → Domain p q) :
    Summable (fun γ : Γ ↦ Real.exp (-s * productPotential (fun k ↦ γ.val k • Z k))) := by
  obtain ⟨_, h⟩ := exists_uniform_summable_bound p q f hs hc
  exact (h Γ hΓ Z).1

/-- A single bound for the Poincaré series on the product domain of `U(p, q)^f` works for
every subgroup with separation at least `c` and every point of the domain. -/
theorem exists_uniform_poincareSeries_bound (p q f : ℕ) {s c : ℝ}
    (hs : 2 * (f : ℝ) * ((p + q : ℕ) : ℝ) ^ 2 < s) (hc : 0 < c) :
    ∃ C : ℝ, ∀ (Γ : Subgroup (Fin f → indefiniteUnitaryGroup (Fin p) (Fin q) ℂ)),
      EntrySeparated c Γ → ∀ Z : Fin f → Domain p q,
        (∑' γ : Γ, Real.exp (-s * productPotential (fun k ↦ γ.val k • Z k))) ≤ C := by
  obtain ⟨C, hC⟩ := exists_uniform_summable_bound p q f hs hc
  exact ⟨C, fun Γ hΓ Z ↦ (hC Γ hΓ Z).2⟩

/-- The Poincaré series of a discrete subgroup converges on the product domain when
`s > 2 * f * (p + q)^2`, with a bound uniform over the points of the domain. -/
theorem exists_poincareSeries_bound_of_discreteTopology {s : ℝ}
    (hs : 2 * (f : ℝ) * ((p + q : ℕ) : ℝ) ^ 2 < s)
    (Γ : Subgroup (Fin f → indefiniteUnitaryGroup (Fin p) (Fin q) ℂ)) [DiscreteTopology Γ] :
    ∃ C : ℝ, ∀ Z : Fin f → Domain p q,
      Summable (fun γ : Γ ↦ Real.exp (-s * productPotential (fun k ↦ γ.val k • Z k))) ∧
      (∑' γ : Γ, Real.exp (-s * productPotential (fun k ↦ γ.val k • Z k))) ≤ C := by
  obtain ⟨c, hc, hΓ⟩ := exists_entrySeparated Γ
  obtain ⟨C, hC⟩ := exists_uniform_summable_bound p q f hs hc
  exact ⟨C, hC Γ hΓ⟩

end TauCeti.Matrix.indefiniteUnitaryGroup
