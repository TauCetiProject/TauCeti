/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import TauCeti.Order.Fin.Interlacing
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Sequences
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.LinearAlgebra.Lagrange
import TauCeti.Topology.Grassmannian.Orthonormal

/-!
# The converse of Cauchy interlacing

Cauchy's interlacing theorem says that the eigenvalues `β₀ ≥ ⋯ ≥ β_{n-1}` of the compression of a
symmetric operator `T` to a hyperplane interlace the eigenvalues `α₀ ≥ ⋯ ≥ αₙ` of `T`:
`α_{i+1} ≤ βᵢ ≤ αᵢ`. This file proves the converse: every sequence `β` interlacing the eigenvalues
of `T` is the eigenvalue list of the compression `V† T V` of `T` to some hyperplane `V`. It is the
inductive step for realizing prescribed data by positive definite matrices, as in the converse of
Mirsky's lemma on the ratios of leading principal minors.

In an orthonormal eigenbasis of `T` the statement is about real diagonal matrices: there are
orthonormal vectors `c₀, …, c_{n-1}` in `ℝⁿ⁺¹` with `⟪cᵢ, diag(α) cₗ⟫ = βᵢ δᵢₗ`, that is, a real
`n × (n + 1)` matrix `c` with `c cᵀ = 1` and `c diag(α) cᵀ = diag(β)`
(`TauCeti.Interlaces.exists_mul_diagonal_mul_transpose_eq_diagonal`).

* When the interlacing is strict, `α_{i+1} < βᵢ < αᵢ`, the Lagrange interpolation of
  `q = ∏ᵢ (X - βᵢ)` at the nodes `αⱼ` gives weights `wⱼ = q(αⱼ) / ∏_{k ≠ j} (αⱼ - αₖ)`, positive
  by the interlacing, with `∑ⱼ wⱼ / (αⱼ - βᵢ) = 0` for every `i` by the residue identity
  `Lagrange.sum_eval_div_sub_mul_eval_derivative_nodal`. The vectors
  `yᵢ = (√wⱼ / (αⱼ - βᵢ))ⱼ` are then pairwise orthogonal and satisfy
  `⟪yᵢ, diag(α) yₗ⟫ = βᵢ ⟪yᵢ, yₗ⟫`; normalizing them gives `c`. These are the vectors
  `(diag(α) - βᵢ)⁻¹ z` for the normal `z = (√wⱼ)ⱼ` of the hyperplane.
* In general, perturb `α` and `β` to strictly interlacing sequences converging to them. The
  matrices `c` with `c cᵀ = 1`, whose rows are orthonormal frames, form a compact set
  (`TauCeti.finiteOrthonormalFrame.isCompact_setOf_orthonormal`), so a subsequence of the
  matrices obtained for the perturbations converges, and its limit works for `α` and `β` by
  continuity.

## Main results

* `TauCeti.Interlaces.exists_mul_diagonal_mul_transpose_eq_diagonal`: if `β` interlaces `α`, then
  `c cᵀ = 1` and `c diag(α) cᵀ = diag(β)` for some real `n × (n + 1)` matrix `c`.
* `LinearMap.IsSymmetric.exists_hyperplane_eigenvalues_compression_eq`: **converse of Cauchy
  interlacing**, every `β` interlacing the eigenvalues of `T` is the eigenvalue list of the
  compression of `T` to a hyperplane.

## References

* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer, 1997,
  Theorem III.1.9, p. 61.
* R. A. Horn, C. R. Johnson, *Matrix Analysis*, Cambridge University Press, 1985,
  Theorem 4.3.10, pp. 186–187.
-/

public section

open Finset Polynomial Lagrange

namespace TauCeti

variable {n : ℕ} {α : Fin (n + 1) → ℝ} {β : Fin n → ℝ}

/-- If `β` strictly interlaces `α`, then `α` is strictly decreasing. -/
private lemma strictAnti_of_strictInterlaces
    (hβ : ∀ i : Fin n, α i.succ < β i ∧ β i < α i.castSucc) : StrictAnti α :=
  Fin.strictAnti_iff_succ_lt.2 fun i ↦ (hβ i).1.trans (hβ i).2

/-- If `β` strictly interlaces `α`, then no `βᵢ` is one of the `αⱼ`. -/
private lemma sub_ne_zero_of_strictInterlaces
    (hβ : ∀ i : Fin n, α i.succ < β i ∧ β i < α i.castSucc) (i : Fin n) (j : Fin (n + 1)) :
    α j - β i ≠ 0 := by
  have hα := strictAnti_of_strictInterlaces hβ
  intro h
  rcases le_or_gt j i.castSucc with hj | hj
  · linarith [hα.antitone hj, hβ i]
  · linarith [hα.antitone (Fin.castSucc_lt_iff_succ_le.1 hj), hβ i]

/-- For strictly interlacing `α` and `β`, the `βᵢ` are zeros of `t ↦ ∑ⱼ wⱼ / (αⱼ - t)` for some
positive weights `wⱼ`: the Lagrange weights `q(αⱼ) / ∏_{k ≠ j} (αⱼ - αₖ)` of
`q = ∏ᵢ (X - βᵢ)`. -/
private lemma exists_pos_forall_sum_div_sub_eq_zero
    (hβ : ∀ i : Fin n, α i.succ < β i ∧ β i < α i.castSucc) :
    ∃ w : Fin (n + 1) → ℝ, (∀ j, 0 < w j) ∧ ∀ i, ∑ j, w j / (α j - β i) = 0 := by
  have hα := strictAnti_of_strictInterlaces hβ
  refine ⟨fun j ↦ nodalWeight univ α j * (nodal univ β).eval (α j), fun j ↦ ?_, fun i ↦ ?_⟩
  · -- Pair the factor `αⱼ - βᵢ` of `q(αⱼ)` with the factor `αⱼ - α_{j.succAbove i}`: both are
    -- negative when `i < j` and positive otherwise.
    have key : nodalWeight univ α j * (nodal univ β).eval (α j) =
        ∏ i, (α j - β i) * (α j - α (j.succAbove i))⁻¹ := by
      rw [nodalWeight, ← compl_singleton, ← Fin.image_succAbove_univ,
        prod_image Fin.succAbove_right_injective.injOn, eval_nodal, prod_mul_distrib, mul_comm]
    dsimp only
    rw [key]
    refine prod_pos fun i _ ↦ ?_
    rcases lt_or_ge i.castSucc j with h | h
    · rw [Fin.succAbove_of_castSucc_lt _ _ h]
      have h₁ : α j ≤ α i.succ := hα.antitone (Fin.castSucc_lt_iff_succ_le.1 h)
      exact mul_pos_of_neg_of_neg (by linarith [hβ i]) (inv_lt_zero.2 (by linarith [hβ i]))
    · rw [Fin.succAbove_of_le_castSucc _ _ h]
      have h₁ : α i.castSucc ≤ α j := hα.antitone h
      exact mul_pos (by linarith [hβ i]) (inv_pos.2 (by linarith [hβ i]))
  · -- The residue identity for `nodal univ β` at its zero `βᵢ`.
    have h := sum_eval_div_sub_mul_eval_derivative_nodal (s := univ) (F := nodal univ β)
      hα.injective.injOn (fun j _ h ↦ sub_ne_zero_of_strictInterlaces hβ i j (sub_eq_zero.2 h.symm))
      (by simp only [degree_nodal, card_univ, Fintype.card_fin]; exact_mod_cast n.lt_succ_self)
    rw [eval_nodal_at_node (mem_univ i), zero_div, neg_zero] at h
    rw [← h]
    refine sum_congr rfl fun j _ ↦ ?_
    dsimp only
    rw [nodalWeight_eq_eval_derivative_nodal (mem_univ j), mul_comm (α j - β i), ← div_div,
      inv_mul_eq_div]

/-- Normalizing nonzero rows `yᵢ` that are pairwise orthogonal and satisfy
`⟪yᵢ, diag(d) yₗ⟫ = βᵢ ⟪yᵢ, yₗ⟫` gives a matrix `c` with `c cᵀ = 1` and
`c diag(d) cᵀ = diag(β)`. -/
private lemma exists_mul_diagonal_mul_transpose_eq_diagonal_of_rows {m : ℕ}
    {d : Fin m → ℝ} (y : Fin n → Fin m → ℝ) (hpos : ∀ i, 0 < ∑ j, y i j * y i j)
    (horth : ∀ i l, i ≠ l → ∑ j, y i j * y l j = 0)
    (hdiag : ∀ i l, ∑ j, y i j * d j * y l j = β i * ∑ j, y i j * y l j) :
    ∃ c : Matrix (Fin n) (Fin m) ℝ,
      c * c.transpose = 1 ∧ c * Matrix.diagonal d * c.transpose = Matrix.diagonal β := by
  set N : Fin n → ℝ := fun i ↦ √(∑ j, y i j * y i j)
  have hN : ∀ i, N i ≠ 0 := fun i ↦ (Real.sqrt_pos.2 (hpos i)).ne'
  have hNN : ∀ i, N i * N i = ∑ j, y i j * y i j := fun i ↦ Real.mul_self_sqrt (hpos i).le
  refine ⟨Matrix.of fun i j ↦ y i j / N i, ?_, ?_⟩
  · ext i l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    simp_rw [div_mul_div_comm, ← sum_div]
    split_ifs with h
    · subst h
      rw [hNN, div_self (hpos i).ne']
    · rw [horth i l h, zero_div]
  · ext i l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.diagonal_apply,
      mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
    have : ∀ j, y i j / N i * d j * (y l j / N l) = y i j * d j * y l j / (N i * N l) := by
      intro j
      field_simp [hN i, hN l]
    simp_rw [this, ← sum_div, hdiag]
    split_ifs with h
    · subst h
      rw [hNN, mul_div_assoc, div_self (hpos i).ne', mul_one]
    · rw [horth i l h, mul_zero, zero_div]

/-- The converse of interlacing for real diagonal matrices, when the interlacing is strict. The
rows of `c` are the normalized vectors `(√wⱼ / (αⱼ - βᵢ))ⱼ`, with the weights `wⱼ` of
`exists_pos_forall_sum_div_sub_eq_zero`. -/
private lemma exists_mul_diagonal_mul_transpose_eq_diagonal_of_strict
    (hβ : ∀ i : Fin n, α i.succ < β i ∧ β i < α i.castSucc) :
    ∃ c : Matrix (Fin n) (Fin (n + 1)) ℝ,
      c * c.transpose = 1 ∧ c * Matrix.diagonal α * c.transpose = Matrix.diagonal β := by
  obtain ⟨w, hw, hsum⟩ := exists_pos_forall_sum_div_sub_eq_zero hβ
  have hα := strictAnti_of_strictInterlaces hβ
  have hne := sub_ne_zero_of_strictInterlaces hβ
  have hβa : StrictAnti β := fun i l hil ↦
    ((hβ l).2.trans_le (hα.antitone (Fin.succ_le_castSucc_iff.2 hil))).trans (hβ i).1
  have hyy : ∀ i l j, √(w j) / (α j - β i) * (√(w j) / (α j - β l)) =
      w j / ((α j - β i) * (α j - β l)) := fun i l j ↦ by
    rw [div_mul_div_comm, Real.mul_self_sqrt (hw j).le]
  refine exists_mul_diagonal_mul_transpose_eq_diagonal_of_rows
    (fun i j ↦ √(w j) / (α j - β i)) (fun i ↦ ?_) (fun i l hil ↦ ?_) fun i l ↦ ?_
  · exact sum_pos (fun j _ ↦ by rw [hyy]; exact div_pos (hw j) (mul_self_pos.2 (hne i j)))
      univ_nonempty
  · -- `(βᵢ - βₗ) ⟪yᵢ, yₗ⟫ = ∑ⱼ wⱼ / (αⱼ - βᵢ) - ∑ⱼ wⱼ / (αⱼ - βₗ) = 0`.
    have h : (β i - β l) * ∑ j, √(w j) / (α j - β i) * (√(w j) / (α j - β l)) =
        ∑ j, w j / (α j - β i) - ∑ j, w j / (α j - β l) := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [hyy]
      field_simp [hne i j, hne l j]
      ring
    rw [hsum, hsum, sub_zero] at h
    exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 (hβa.injective.ne hil))
  · -- `⟪yᵢ, diag(α) yₗ⟫ = ∑ⱼ wⱼ / (αⱼ - βₗ) + βᵢ ⟪yᵢ, yₗ⟫`.
    have h : ∑ j, √(w j) / (α j - β i) * α j * (√(w j) / (α j - β l)) =
        ∑ j, w j / (α j - β l) + β i * ∑ j, √(w j) / (α j - β i) * (√(w j) / (α j - β l)) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [mul_right_comm, hyy]
      field_simp [hne i j, hne l j]
      ring
    rw [h, hsum, zero_add]

open Filter Topology in
/-- **Converse of interlacing for real diagonal matrices.** If `β` interlaces `α`, that is,
`α_{i+1} ≤ βᵢ ≤ αᵢ` for every `i` (`TauCeti.interlaces_succ_iff`), then some real
`n × (n + 1)` matrix `c` has orthonormal rows, `c cᵀ = 1`, and compresses `diag(α)` to
`c diag(α) cᵀ = diag(β)`. -/
theorem Interlaces.exists_mul_diagonal_mul_transpose_eq_diagonal (hβ : Interlaces β α) :
    ∃ c : Matrix (Fin n) (Fin (n + 1)) ℝ,
      c * c.transpose = 1 ∧ c * Matrix.diagonal α * c.transpose = Matrix.diagonal β := by
  rw [interlaces_succ_iff] at hβ
  -- Perturb `α` and `β` by `ε > 0` to strictly interlacing sequences.
  let αε : ℝ → Fin (n + 1) → ℝ := fun ε j ↦ α j - 2 * (j : ℕ) * ε
  let βε : ℝ → Fin n → ℝ := fun ε i ↦ β i - (2 * (i : ℕ) + 1) * ε
  have hstrict : ∀ ε : ℝ, 0 < ε → ∀ i : Fin n,
      αε ε i.succ < βε ε i ∧ βε ε i < αε ε i.castSucc := by
    intro ε hε i
    simp only [αε, βε, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    constructor <;> nlinarith [hβ i]
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  choose c hc using fun k ↦
    exists_mul_diagonal_mul_transpose_eq_diagonal_of_strict (hstrict (ε k) Nat.one_div_pos_of_nat)
  -- Matrices carry the product topology, which is first countable.
  have : FirstCountableTopology (Matrix (Fin n) (Fin (n + 1)) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin n → Fin (n + 1) → ℝ))
  -- The rows of a matrix `c` with `c cᵀ = 1` are an orthonormal frame, and these are compact.
  have key : ∀ c : Matrix (Fin n) (Fin (n + 1)) ℝ, c * c.transpose = 1 ↔
      Orthonormal ℝ fun i ↦ (WithLp.toLp 2 (c i) : EuclideanSpace ℝ (Fin (n + 1))) := fun c ↦ by
    rw [← Matrix.gram_eq_one_iff_orthonormal]
    congr! 1
    ext i l
    simp [Matrix.gram_apply, EuclideanSpace.inner_toLp_toLp, Matrix.mul_apply, dotProduct, mul_comm]
  -- Transport the compactness of frames in `Fin n → Fin (n + 1) → ℝ` along the homeomorphism
  -- `Matrix.ofHomeomorph` onto the matrices.
  have hK : IsCompact {c : Matrix (Fin n) (Fin (n + 1)) ℝ |
      Orthonormal ℝ fun i ↦ (WithLp.toLp 2 (c i) : EuclideanSpace ℝ (Fin (n + 1)))} := by
    simpa [Set.preimage_ofPred_eq, Matrix.coe_ofHomeomorph_symm, Matrix.row_def] using
      Matrix.ofHomeomorph.symm.isCompact_preimage.2
        (finiteOrthonormalFrame.isCompact_setOf_orthonormal (𝕜 := ℝ) (r := n) (N := n + 1))
  obtain ⟨c₀, hc₀, φ, hφ, hlim⟩ := hK.tendsto_subseq fun k ↦ (key (c k)).1 (hc k).1
  refine ⟨c₀, (key c₀).2 hc₀, ?_⟩
  have hεφ : Tendsto (fun k ↦ ε (φ k)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hαε : Continuous fun p : ℝ × Matrix (Fin n) (Fin (n + 1)) ℝ ↦
      p.2 * Matrix.diagonal (αε p.1) * p.2.transpose := by
    refine (continuous_snd.matrix_mul (Continuous.matrix_diagonal ?_)).matrix_mul
      continuous_snd.matrix_transpose
    fun_prop
  have hβε : Continuous fun e : ℝ ↦ Matrix.diagonal (βε e) := by
    refine Continuous.matrix_diagonal ?_
    fun_prop
  have h₁ := (hαε.tendsto (0, c₀)).comp (hεφ.prodMk_nhds hlim)
  have h₂ := (hβε.tendsto 0).comp hεφ
  have hαε0 : αε 0 = α := by ext; simp [αε]
  have hβε0 : βε 0 = β := by ext; simp [βε]
  rw [hαε0] at h₁
  rw [hβε0] at h₂
  exact tendsto_nhds_unique h₁ (h₂.congr fun k ↦ ((hc (φ k)).2).symm)

end TauCeti

namespace LinearMap.IsSymmetric

open Module (finrank)
open scoped InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {T : E →ₗ[𝕜] E}

/-- **Converse of Cauchy interlacing.** Let `T` be a symmetric operator on a space of dimension
`n + 1` with eigenvalues `α₀ ≥ ⋯ ≥ αₙ`. If `β` interlaces them, `α_{i+1} ≤ βᵢ ≤ αᵢ` for every `i`
(`TauCeti.interlaces_succ_iff`), then `β` is the decreasing eigenvalue list of the compression
`V† T V` of `T` to some hyperplane `V`. -/
theorem exists_hyperplane_eigenvalues_compression_eq (hT : T.IsSymmetric) {n : ℕ}
    (hn : finrank 𝕜 E = n + 1) {β : Fin n → ℝ} (hβ : TauCeti.Interlaces β (hT.eigenvalues hn)) :
    ∃ (V : Submodule 𝕜 E) (hV : finrank 𝕜 V = n)
      (hC : (adjoint V.subtype ∘ₗ T ∘ₗ V.subtype).IsSymmetric), hC.eigenvalues hV = β := by
  obtain ⟨c, hc₁, hc₂⟩ := hβ.exists_mul_diagonal_mul_transpose_eq_diagonal
  set e := hT.eigenvectorBasis hn
  set α := hT.eigenvalues hn
  -- The rows of `c`, read in the eigenbasis `e`, span the hyperplane.
  let x : Fin n → E := fun i ↦ ∑ j, (c i j : 𝕜) • e j
  have hinner : ∀ i l, ⟪x i, x l⟫_𝕜 = ((c * c.transpose) i l : 𝕜) := by
    intro i l
    simp [x, e.orthonormal.inner_sum, Matrix.mul_apply]
  have hTx : ∀ l, T (x l) = ∑ j, ((α j * c l j : ℝ) : 𝕜) • e j := by
    intro l
    simp [x, map_sum, map_smul, e, α, smul_smul, mul_comm]
  have hinnerT : ∀ i l, ⟪x i, T (x l)⟫_𝕜 = ((c * Matrix.diagonal α * c.transpose) i l : 𝕜) := by
    intro i l
    rw [hTx, Matrix.mul_apply]
    simp only [x, e.orthonormal.inner_sum, Matrix.mul_diagonal, Matrix.transpose_apply]
    push_cast
    simp only [RCLike.conj_ofReal]
    exact sum_congr rfl fun j _ ↦ by ring
  have hx : Orthonormal 𝕜 x := orthonormal_iff_ite.2 fun i l ↦ by
    rw [hinner, hc₁, Matrix.one_apply]
    split_ifs <;> simp
  set V := Submodule.span 𝕜 (Set.range x)
  let b : Module.Basis (Fin n) 𝕜 V := Module.Basis.span hx.linearIndependent
  have hb : ∀ i, (b i : E) = x i := fun i ↦
    congrArg Subtype.val (Module.Basis.span_apply hx.linearIndependent i)
  have hV : finrank 𝕜 V = n :=
    (finrank_span_eq_card hx.linearIndependent).trans (Fintype.card_fin n)
  refine ⟨V, hV, hT.adjoint_conj V.subtype, ?_⟩
  -- The vectors `x i` are eigenvectors of the compression, with eigenvalues `β i`.
  refine eigenvalues_eq_of_eigenbasis _ hV b hβ.antitone fun l ↦
    InnerProductSpace.ext_inner_left_basis b fun i ↦ ?_
  simp only [LinearMap.comp_apply, adjoint_inner_right, Submodule.subtype_apply,
    inner_smul_right, Submodule.coe_inner, hb]
  rw [hinnerT, hc₂, hinner, hc₁]
  by_cases h : i = l <;> simp [h, Matrix.one_apply]

end LinearMap.IsSymmetric
