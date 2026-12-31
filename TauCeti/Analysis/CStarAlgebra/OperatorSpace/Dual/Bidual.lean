/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import TauCeti.Analysis.CStarAlgebra.OperatorSpace.Dual.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.Matrix.EuclideanCLM
import TauCeti.Analysis.CStarAlgebra.Matrix.Order
import TauCeti.Analysis.CStarAlgebra.Matrix.Rectangular
import TauCeti.Analysis.CStarAlgebra.Matrix.Trace.State
import TauCeti.Analysis.CStarAlgebra.State.Spectrum
import TauCeti.Analysis.Convex.Minimax
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.Matrix.RowMajor.L2OpNorm
import TauCeti.Topology.Algebra.Module.Spaces.WeakDual

/-!
# An operator space embeds completely isometrically in its bidual

The norm of a matrix `x ∈ M_{m,n}(E)` over an operator space `E` is the supremum of the norms of the
scalar matrices `[f i j (x p q)]` over the matrices `f ∈ M_{m,n}(E*)` in the unit ball of the dual
operator space, that is, over the complete contractions from `E` to `M_{m,n}`. In other words, the
canonical map `E → E**` is a complete isometry.

## Main declarations

* `TauCeti.OperatorSpace.matrixNorm_le_of_forall_dual`,
  `TauCeti.OperatorSpace.matrixNorm_le_iff_forall_dual`: the norm of a matrix over `E` is
  determined by the matrices of functionals of norm at most `1`, of the same size.
* `TauCeti.OperatorSpace.isCompleteIsometry_inclusionInDoubleDual`: the canonical map `E → E**` is
  a complete isometry.
* `TauCeti.OperatorSpace.dual_injective`: an operator space structure is determined by its dual.
* `LinearMap.isCompleteContraction_precomp_iff`: a bounded map is a complete contraction exactly
  when its adjoint is.
* `LinearMap.IsCompleteQuotient.isCompleteIsometry_of_precomp`: a bounded map whose adjoint is a
  complete quotient map is a complete isometry.

## Proof

By Hahn–Banach some functional `F` of norm at most `1` on `M_{m,n}(E)` takes the value `‖x‖` at `x`.
By Ruan's axioms the triples `(α α⋆, β⋆ β, 2 Re F(α y β))`, for `‖y‖ ≤ 1` and scalar matrices `α`
and `β`, form a convex set, and each satisfies `2 Re F(α y β) ≤ p(α α⋆) + q(β⋆ β)` for some states
`p` of `M_m` and `q` of `M_n`. Kneser's minimax theorem gives states that satisfy it for all
triples. Written with density matrices, this is a bound `|F(α y β)| ≤ ‖g α‖ ‖β k‖` for the
Frobenius norm, where the squares of the Frobenius norms of the scalar matrices `g` and `k` are as
close to `1` as we want, and `g` and `k` are invertible. The functionals
`a ↦ F(g⁻¹ (a e_{ij}) k⁻¹)` then form a matrix `f` of norm at most `1` over the dual, and pairing
`[f i j (x p q)]` with the entries of `g` and `k` gives `F(x)`, which is `‖x‖`.

This is the argument of Ruan's representation theorem [Ruan 1988], presented in [Effros–Ruan, §2.3]
and [Pisier, §2.2]: a functional on matrices is dominated by a pair of states, found by a convexity
argument, and then factored through them. The complete isometry `E → E**` is due to Blecher
[Blecher 1992] and to Effros and Ruan [Effros–Ruan 1991]; see also [Effros–Ruan, Chapter 3] and
[Pisier, §2.3].

## References

* Z.-J. Ruan, *Subspaces of C*-algebras*, J. Funct. Anal. 76 (1988), 217–230.
* D. P. Blecher, *The standard dual of an operator space*, Pacific J. Math. 153 (1992), 15–30.
* E. G. Effros and Z.-J. Ruan, *A new approach to operator spaces*, Canad. Math. Bull. 34 (1991),
  329–337.
* E. G. Effros and Z.-J. Ruan, *Operator Spaces*, London Math. Soc. Monographs 23, Oxford
  University Press, 2000, §2.3 and Chapter 3.
* G. Pisier, *Introduction to Operator Space Theory*, London Math. Soc. Lecture Note Series 294,
  Cambridge University Press, 2003, §2.2 and §2.3.
-/

public section

open Matrix CStarMatrix
open scoped ComplexOrder

namespace TauCeti

namespace OperatorSpace

variable {m n : Type*} [Fintype m] [Fintype n]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

section Domination

variable [OperatorSpace E]

/-- The points `(α α⋆, β⋆ β, 2 Re F(α y β))` for matrices `y` of norm at most `1` and scalar
matrices `α` and `β`. -/
private def dominationSet (F : Matrix m n E →ₗ[ℂ] ℂ) :
    Set (CStarMatrix m m ℂ × CStarMatrix n n ℂ × ℝ) :=
  {w | ∃ (k l : Type) (_ : Fintype k) (_ : Fintype l) (α : Matrix m k ℂ) (y : Matrix k l E)
    (β : Matrix l n ℂ), matrixNorm y ≤ 1 ∧
      w = (ofMatrix (α * αᴴ), ofMatrix (βᴴ * β), 2 * (F (scalarMulMul α y β)).re)}

omit [Fintype m] [Fintype n] in
/-- The set `dominationSet F` is convex: a convex combination of the points of `(α, y, β)` and
`(α', y', β')` is the point of the scaled row `[√a α, √b α']`, the matrix `y ⊕ y'` and the scaled
column `[√a β, √b β']`. -/
private theorem convex_dominationSet (F : Matrix m n E →ₗ[ℂ] ℂ) :
    Convex ℝ (dominationSet F) := by
  rintro _ ⟨k, l, _, _, α, y, β, hy, rfl⟩ _ ⟨k', l', _, _, α', y', β', hy', rfl⟩ a b ha hb -
  have hsq {c : ℝ} (hc : 0 ≤ c) : ((√c : ℝ) : ℂ) * (√c : ℝ) = c := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc]
  refine ⟨k ⊕ k', l ⊕ l', inferInstance, inferInstance,
    fromCols (((√a : ℝ) : ℂ) • α) (((√b : ℝ) : ℂ) • α'), fromBlocks y 0 0 y',
    fromRows (((√a : ℝ) : ℂ) • β) (((√b : ℝ) : ℂ) • β'), by simpa using ⟨hy, hy'⟩, ?_⟩
  have hF : scalarMulMul (fromCols (((√a : ℝ) : ℂ) • α) (((√b : ℝ) : ℂ) • α')) (fromBlocks y 0 0 y')
      (fromRows (((√a : ℝ) : ℂ) • β) (((√b : ℝ) : ℂ) • β')) =
      (a : ℂ) • scalarMulMul α y β + (b : ℂ) • scalarMulMul α' y' β' := by
    rw [← hsq ha, ← hsq hb]
    ext i j
    simp [Fintype.sum_sum_type, Finset.smul_sum, smul_smul, mul_mul_mul_comm]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext i j
    simp [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows, smul_smul,
      hsq ha, hsq hb]
  · ext i j
    simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows, smul_smul,
      hsq ha, hsq hb]
  · rw [hF]
    simp only [Prod.smul_mk, CStarMatrix.smul_of, smul_eq_mul, Prod.mk_add_mk,
      CStarMatrix.of_add_of, Complex.coe_smul, map_add, LinearMap.map_smul_of_tower,
      Complex.real_smul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    ring

omit [Fintype m] in
/-- A complex functional commutes with real scalars, so its real part is real linear. -/
private theorem re_apply_real_smul (φ : WeakDual ℂ (CStarMatrix m m ℂ)) (r : ℝ)
    (M : CStarMatrix m m ℂ) : (φ (r • M)).re = r * (φ M).re := by
  rw [show φ (r • M) = r • φ M from
    (WeakDual.toStrongDual φ).toLinearMap.map_smul_of_tower r M, Complex.smul_re, smul_eq_mul]

/-- At each point of `dominationSet F`, for a functional `F` of norm at most `1`, some states bound
the third coordinate: states that attain the norms of `α α⋆` and `β⋆ β`. -/
private theorem exists_mem_stateSpace_le_of_mem_dominationSet [Nonempty m] [Nonempty n]
    {F : Matrix m n E →ₗ[ℂ] ℂ} (hF : ∀ y, ‖F y‖ ≤ matrixNorm y)
    {w : CStarMatrix m m ℂ × CStarMatrix n n ℂ × ℝ} (hw : w ∈ dominationSet F) :
    ∃ p ∈ stateSpace (CStarMatrix m m ℂ), ∃ q ∈ stateSpace (CStarMatrix n n ℂ),
      w.2.2 ≤ (p w.1).re + (q w.2.1).re := by
  classical
  obtain ⟨k, l, _, _, α, y, β, hy, rfl⟩ := hw
  obtain ⟨p, hp, hpα⟩ := exists_mem_stateSpace_apply_eq_norm_of_nonneg
    (a := ofMatrix (α * αᴴ))
    (CStarMatrix.nonneg_iff_posSemidef.2 (by simpa using posSemidef_self_mul_conjTranspose α))
  obtain ⟨q, hq, hqβ⟩ := exists_mem_stateSpace_apply_eq_norm_of_nonneg
    (a := ofMatrix (βᴴ * β))
    (CStarMatrix.nonneg_iff_posSemidef.2 (by simpa using posSemidef_conjTranspose_mul_self β))
  refine ⟨p, hp, q, hq, ?_⟩
  have h1 := ((Complex.re_le_norm _).trans (hF _)).trans (matrixNorm_scalarMulMul_le α y β)
  have h2 : ‖ofMatrix α‖ * matrixNorm y * ‖ofMatrix β‖ ≤ ‖ofMatrix α‖ * 1 * ‖ofMatrix β‖ := by
    gcongr
  have hα : ‖ofMatrix (α * αᴴ)‖ = ‖ofMatrix α‖ * ‖ofMatrix α‖ := by
    simpa using norm_mul_conjTranspose_self (ofMatrix α)
  have hβ : ‖ofMatrix (βᴴ * β)‖ = ‖ofMatrix β‖ * ‖ofMatrix β‖ := by
    simpa using norm_conjTranspose_mul_self (ofMatrix β)
  simp only [hpα, hqβ, hα, hβ, Complex.ofReal_re]
  nlinarith [sq_nonneg (‖ofMatrix α‖ - ‖ofMatrix β‖)]

/-- A linear functional `F` on `M_{m,n}(E)` of norm at most `1` is dominated by states `p` of `M_m`
and `q` of `M_n`: `2 Re F(α y β) ≤ p(α α⋆) + q(β⋆ β)` for all `y` of norm at most `1` and all scalar
matrices `α` and `β`. -/
private theorem exists_mem_stateSpace_re_apply_le [Nonempty m] [Nonempty n]
    (F : Matrix m n E →ₗ[ℂ] ℂ) (hF : ∀ y, ‖F y‖ ≤ matrixNorm y) :
    ∃ p ∈ stateSpace (CStarMatrix m m ℂ), ∃ q ∈ stateSpace (CStarMatrix n n ℂ),
      ∀ {k l : Type} [Fintype k] [Fintype l] (α : Matrix m k ℂ) (y : Matrix k l E)
        (β : Matrix l n ℂ), matrixNorm y ≤ 1 → 2 * (F (scalarMulMul α y β)).re ≤
          (p (ofMatrix (α * αᴴ))).re + (q (ofMatrix (βᴴ * β))).re := by
  classical
  let f (w : CStarMatrix m m ℂ × CStarMatrix n n ℂ × ℝ)
      (z : WeakDual ℂ (CStarMatrix m m ℂ) × WeakDual ℂ (CStarMatrix n n ℂ)) : ℝ :=
    w.2.2 - (z.1 w.1).re - (z.2 w.2.1).re
  have hcont (w) : Continuous (f w) := by
    have h₁ := WeakDual.continuous_eval
      (continuous_fst (X := WeakDual ℂ (CStarMatrix m m ℂ)) (Y := WeakDual ℂ (CStarMatrix n n ℂ)))
      w.1
    have h₂ := WeakDual.continuous_eval
      (continuous_snd (X := WeakDual ℂ (CStarMatrix m m ℂ)) (Y := WeakDual ℂ (CStarMatrix n n ℂ)))
      w.2.1
    exact (continuous_const.sub (Complex.continuous_re.comp h₁)).sub (Complex.continuous_re.comp h₂)
  obtain ⟨⟨p, q⟩, ⟨hp, hq⟩, h⟩ := Kneser.exists_iSup₂_eq_iSup₂_iInf₂
    (f := fun w z ↦ ((f w z : ℝ) : EReal))
    (stateSpace_nonempty.prod stateSpace_nonempty) (convex_dominationSet F)
    (convex_stateSpace.prod convex_stateSpace) (isCompact_stateSpace.prod isCompact_stateSpace)
    (fun _ _ _ _ ↦ EReal.coe_ne_bot _)
    (fun w _ ↦
      (continuous_coe_real_ereal.comp (hcont w)).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun w _ w' _ z _ a b _ _ _ ↦ by
      rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
      simp only [f, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, map_add,
        Complex.add_re, re_apply_real_smul, smul_eq_mul]
      exact le_of_eq (by ring))
    (fun w _ z _ z' _ a b _ _ hab ↦ by
      rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
      simp only [f, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, _root_.add_apply,
        _root_.smul_apply, Complex.add_re, Complex.smul_re, smul_eq_mul]
      exact le_of_eq (by linear_combination w.2.2 * (-hab)))
  refine ⟨p, hp, q, hq, fun {k l} _ _ α y β hy ↦ ?_⟩
  have hle : (⨆ w ∈ dominationSet F, ⨅ z ∈ stateSpace (CStarMatrix m m ℂ) ×ˢ
      stateSpace (CStarMatrix n n ℂ), ((f w z : ℝ) : EReal)) ≤ 0 := by
    refine iSup₂_le fun w hw ↦ ?_
    obtain ⟨p, hp, q, hq, hle⟩ := exists_mem_stateSpace_le_of_mem_dominationSet hF hw
    refine (iInf₂_le (p, q) ⟨hp, hq⟩).trans ?_
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    simp only [f]
    linarith
  have hw := (le_iSup₂ (f := fun w _ ↦ ((f w (p, q) : ℝ) : EReal)) _
    (⟨k, l, _, _, α, y, β, hy, rfl⟩ : _ ∈ dominationSet F)).trans (h.trans_le hle)
  rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hw
  simp only [f] at hw
  linarith

end Domination

open scoped Matrix.Norms.Frobenius in
/-- For a state `p` of `M_m` and `δ > 0` there is an invertible matrix `g` with `‖g‖² = 1 + δ m` and
`p(α α⋆) ≤ ‖g α‖²`, for the Frobenius norm, for every scalar matrix `α`. -/
private theorem exists_isUnit_re_apply_le [DecidableEq m] {p : WeakDual ℂ (CStarMatrix m m ℂ)}
    (hp : p ∈ stateSpace (CStarMatrix m m ℂ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : Matrix m m ℂ, IsUnit g ∧ ‖g‖ ^ 2 = 1 + δ * Fintype.card m ∧
      ∀ {k : Type} [Fintype k] (α : Matrix m k ℂ),
        (p (ofMatrix (α * αᴴ))).re ≤ ‖g * α‖ ^ 2 := by
  obtain ⟨ρ, hρ, htr, h⟩ := mem_stateSpace_iff_exists_posSemidef.1 hp
  have hpos : (ρ + (δ : ℂ) • (1 : Matrix m m ℂ)).PosDef :=
    PosDef.posSemidef_add hρ (PosDef.one.smul (by simpa using hδ))
  obtain ⟨g, hg⟩ := posSemidef_iff_eq_conjTranspose_mul_self.1 hpos.posSemidef
  refine ⟨g, isUnit_of_mul_isUnit_right (hg ▸ hpos.isUnit), ?_, fun {k} _ α ↦ ?_⟩
  · rw [← re_trace_conjTranspose_mul_self, ← hg]
    simp [htr]
  · have h1 : (g * α)ᴴ * (g * α) = αᴴ * ((ρ + (δ : ℂ) • (1 : Matrix m m ℂ)) * α) := by
      rw [hg, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    have hpα : (p (ofMatrix (α * αᴴ))).re = (αᴴ * (ρ * α)).trace.re := by
      rw [h, Equiv.symm_apply_apply, trace_mul_comm αᴴ, Matrix.mul_assoc]
    have hα : (αᴴ * α).trace.re = ‖α‖ ^ 2 := re_trace_conjTranspose_mul_self α
    have hgα : ‖g * α‖ ^ 2 = (αᴴ * (ρ * α)).trace.re + δ * ‖α‖ ^ 2 := by
      rw [← re_trace_conjTranspose_mul_self, h1, ← hα]
      simp [Matrix.add_mul, Matrix.mul_add]
    rw [hpα, hgα]
    exact le_add_of_nonneg_right (by positivity)

open scoped Matrix.Norms.Frobenius in
/-- **Factorization of functionals on matrices.** For a linear functional `F` on `M_{m,n}(E)` of
norm at most `1` and `δ > 0` there are invertible matrices `g` and `h` of Frobenius norms
`√(1 + δ m)` and `√(1 + δ n)` such that `|F(α y β)| ≤ ‖g α‖ ‖β h‖` for all `y` of norm at most `1`
and all scalar matrices `α` and `β`, for the Frobenius norm of scalar matrices. -/
private theorem exists_isUnit_norm_apply_le [OperatorSpace E] [Nonempty m] [Nonempty n]
    [DecidableEq m] [DecidableEq n]
    (F : Matrix m n E →ₗ[ℂ] ℂ) (hF : ∀ y, ‖F y‖ ≤ matrixNorm y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (g : Matrix m m ℂ) (h : Matrix n n ℂ), IsUnit g ∧ IsUnit h ∧
      ‖g‖ ^ 2 = 1 + δ * Fintype.card m ∧ ‖h‖ ^ 2 = 1 + δ * Fintype.card n ∧
      ∀ {k l : Type} [Fintype k] [Fintype l] (α : Matrix m k ℂ) (y : Matrix k l E)
        (β : Matrix l n ℂ), matrixNorm y ≤ 1 → ‖F (scalarMulMul α y β)‖ ≤ ‖g * α‖ * ‖β * h‖ := by
  obtain ⟨p, hp, q, hq, hpq⟩ := exists_mem_stateSpace_re_apply_le F hF
  obtain ⟨g, hg, hg1, hgp⟩ := exists_isUnit_re_apply_le hp hδ
  obtain ⟨h, hh, hh1, hhq⟩ := exists_isUnit_re_apply_le hq hδ
  refine ⟨g, hᴴ, hg, hh.star, hg1, by rwa [frobenius_norm_conjTranspose],
    fun {k l} _ _ α y β hy ↦ ?_⟩
  -- The bound `2 Re F(α y β) ≤ ‖g α‖² + ‖β h⋆‖²`.
  have key (α : Matrix m k ℂ) (β : Matrix l n ℂ) :
      2 * (F (scalarMulMul α y β)).re ≤ ‖g * α‖ ^ 2 + ‖β * hᴴ‖ ^ 2 := by
    refine (hpq α y β hy).trans (add_le_add (hgp α) ?_)
    have := hhq βᴴ
    rwa [Matrix.conjTranspose_conjTranspose, ← frobenius_norm_conjTranspose (h * βᴴ),
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at this
  rcases eq_or_ne α 0 with rfl | hα
  · simp
  rcases eq_or_ne β 0 with rfl | hβ
  · simp
  have ha : 0 < ‖g * α‖ := norm_pos_iff.2 fun h0 ↦ hα <| by
    rw [← nonsing_inv_mul_cancel_left g α ((isUnit_iff_isUnit_det g).1 hg), h0, Matrix.mul_zero]
  have hb : 0 < ‖β * hᴴ‖ := norm_pos_iff.2 fun h0 ↦ hβ <| by
    rw [← mul_nonsing_inv_cancel_right hᴴ β ((isUnit_iff_isUnit_det hᴴ).1 hh.star), h0,
      Matrix.zero_mul]
  -- Normalize `α` and `β`, and rotate `α` so that `F(α y β)` is nonnegative.
  obtain ⟨u, hu, huF⟩ := RCLike.exists_norm_eq_mul_self (F (scalarMulMul α y β))
  have h1 := key ((u * (‖g * α‖ : ℂ)⁻¹) • α) ((‖β * hᴴ‖ : ℂ)⁻¹ • β)
  have hF' : F (scalarMulMul ((u * (‖g * α‖ : ℂ)⁻¹) • α) y ((‖β * hᴴ‖ : ℂ)⁻¹ • β)) =
      ((‖F (scalarMulMul α y β)‖ / (‖g * α‖ * ‖β * hᴴ‖) : ℝ) : ℂ) := by
    push_cast
    rw [scalarMulMul_smul_left, scalarMulMul_smul_right, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul]
    -- `huF` states this with the coercion `ℝ → ℂ` of `RCLike`, which is `Complex.ofReal`.
    rw [show ((‖F (scalarMulMul α y β)‖ : ℝ) : ℂ) = u * F (scalarMulMul α y β) from huF]
    field_simp
  have hα1 : ‖g * ((u * (‖g * α‖ : ℂ)⁻¹) • α)‖ = 1 := by
    rw [Matrix.mul_smul, norm_smul]
    simp [hu, ha.ne']
  have hβ1 : ‖((‖β * hᴴ‖ : ℂ)⁻¹ • β) * hᴴ‖ = 1 := by
    rw [Matrix.smul_mul, norm_smul]
    simp [hb.ne']
  rw [hF', Complex.ofReal_re, hα1, hβ1] at h1
  exact (div_le_one (mul_pos ha hb)).1 (by linarith)

/-- For a linear functional `T` on `M_{m,n}(E)`, the matrix of functionals `a ↦ T(a e_{ij})` pairs
with matrices `y` over `E` by `∑ w i p v j q T(y p q e_{ij}) = T(w y vᵀ)`. -/
private theorem sum_mul_apply_single_eq {k l : Type*} [Fintype k] [Fintype l] [DecidableEq m]
    [DecidableEq n] (T : Matrix m n E →ₗ[ℂ] ℂ) (w : Matrix m k ℂ) (y : Matrix k l E)
    (v : Matrix l n ℂ) :
    ∑ i : m × k, ∑ j : n × l, w i.1 i.2 * v j.2 j.1 * T (single i.1 j.1 (y i.2 j.2)) =
      T (scalarMulMul w y v) := by
  rw [matrix_eq_sum_single (scalarMulMul w y v)]
  simp only [scalarMulMul_apply, ← singleLinearMap_apply (R := ℂ), map_sum, map_smul, smul_eq_mul,
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- **Hahn–Banach** for the matrix norms of an operator space: some linear functional on
`M_{m,n}(E)` of norm at most `1` takes the value `‖x‖` at `x`. -/
private theorem exists_linearMap_apply_eq_matrixNorm [OperatorSpace E] (x : Matrix m n E) :
    ∃ F : Matrix m n E →ₗ[ℂ] ℂ, (∀ y, ‖F y‖ ≤ matrixNorm y) ∧ F x = matrixNorm x := by
  let := matrixNormedAddCommGroup m n E
  let := matrixNormedSpace m n E
  obtain ⟨F, hF, hFx⟩ := exists_dual_vector'' ℂ x
  rw [norm_matrixNormedAddCommGroup] at hFx
  refine ⟨F.toLinearMap, fun y ↦ ?_, hFx⟩
  have h := F.le_of_opNorm_le hF y
  rwa [one_mul, norm_matrixNormedAddCommGroup] at h

variable {s : OperatorSpace E}

open scoped Matrix.Norms.Frobenius in
/-- A matrix `x ∈ M_{m,n}(E)` is almost normed by a matrix `f ∈ M_{m,n}(E*)` of norm at most `1`.
The entries of `f` are the functionals `a ↦ F(g⁻¹ (a e_{ij}) k⁻¹)`, for a functional `F` that
attains the norm of `x` and the matrices `g` and `k` of `exists_isUnit_norm_apply_le`. -/
private theorem exists_matrixNorm_dual_le_one_and_matrixNorm_le [Nonempty m] [Nonempty n]
    (x : Matrix m n E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : Matrix m n (StrongDual ℂ E), s.dual.matrixNorm f ≤ 1 ∧
      s.matrixNorm x ≤ ‖ofMatrix (kroneckerMap (fun φ a ↦ φ a) f x)‖ *
        (1 + δ * ((Fintype.card m + Fintype.card n : ℝ) / 2)) := by
  classical
  obtain ⟨F, hF, hFx⟩ := exists_linearMap_apply_eq_matrixNorm x
  obtain ⟨g, k, hg, hk, hg1, hk1, hgk⟩ := exists_isUnit_norm_apply_le F hF hδ
  rw [isUnit_iff_isUnit_det] at hg hk
  let T : Matrix m n E →ₗ[ℂ] ℂ := F ∘ₗ
    { toFun y := scalarMulMul g⁻¹ y k⁻¹
      map_add' y z := scalarMulMul_add _ y z _
      map_smul' c y := scalarMulMul_smul c _ y _ }
  have hT (y : Matrix m n E) : T y = F (scalarMulMul g⁻¹ y k⁻¹) := rfl
  let f : Matrix m n (StrongDual ℂ E) := of fun i j ↦
    (T ∘ₗ singleLinearMap ℂ i j).mkContinuous (‖ofMatrix g⁻¹‖ * ‖ofMatrix k⁻¹‖) fun a ↦ by
      refine (hF _).trans ((s.matrixNorm_scalarMulMul_le _ _ _).trans_eq ?_)
      simp [mul_right_comm]
  have hf (i : m) (j : n) (a : E) : f i j a = T (single i j a) := rfl
  refine ⟨f, matrixNorm_dual_le_iff_forall_le_one.2 fun r t y hy ↦
    (norm_ofMatrix_le_iff_forall_norm_sum_le zero_le_one).2 fun w v ↦ ?_, ?_⟩
  · have h := hgk (g⁻¹ * EuclideanSpace.toMatrix w) y ((EuclideanSpace.toMatrix v)ᵀ * k⁻¹) hy
    rw [← scalarMulMul_scalarMulMul, ← hT, ← sum_mul_apply_single_eq,
      mul_nonsing_inv_cancel_left _ _ hg, nonsing_inv_mul_cancel_right _ _ hk,
      frobenius_norm_transpose, EuclideanSpace.frobenius_norm_toMatrix,
      EuclideanSpace.frobenius_norm_toMatrix] at h
    simpa only [one_mul, kroneckerMap_apply, hf, EuclideanSpace.toMatrix_apply,
      Matrix.transpose_apply] using h
  -- Pair `f` with `x`, using the entries of `g` and `k` as test vectors: this gives `F x`.
  have hx : F x = ∑ i : m × m, ∑ j : n × n, g i.1 i.2 * k j.2 j.1 *
      kroneckerMap (fun φ a ↦ φ a) f x i j := by
    simp only [kroneckerMap_apply, hf]
    rw [sum_mul_apply_single_eq, hT, scalarMulMul_scalarMulMul, nonsing_inv_mul _ hg,
      mul_nonsing_inv _ hk, scalarMulMul_one_one]
  have h := (norm_ofMatrix_le_iff_forall_norm_sum_le
    (α := kroneckerMap (fun φ a ↦ φ a) f x) (norm_nonneg _)).1 le_rfl
    (EuclideanSpace.toMatrix.symm g) (EuclideanSpace.toMatrix.symm kᵀ)
  rw [← EuclideanSpace.frobenius_norm_toMatrix, ← EuclideanSpace.frobenius_norm_toMatrix,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply, frobenius_norm_transpose, mul_assoc] at h
  simp only [EuclideanSpace.toMatrix_symm_apply, Matrix.transpose_apply] at h
  have hnorm : s.matrixNorm x = ‖F x‖ := by
    rw [hFx, Complex.norm_real, Real.norm_of_nonneg (s.matrixNorm_nonneg x)]
  rw [hnorm, hx]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  linarith [two_mul_le_add_sq ‖g‖ ‖k‖]

/-- **The norm of an operator space is determined by its dual**: if `‖[f i j (x p q)]‖ ≤ c` for all
matrices `f ∈ M_{m,n}(E*)` of norm at most `1`, that is, for all complete contractions from `E` to
`M_{m,n}`, then `x ∈ M_{m,n}(E)` has norm at most `c`. -/
theorem matrixNorm_le_of_forall_dual {x : Matrix m n E} {c : ℝ}
    (h : ∀ f : Matrix m n (StrongDual ℂ E), s.dual.matrixNorm f ≤ 1 →
      ‖ofMatrix (kroneckerMap (fun φ a ↦ φ a) f x)‖ ≤ c) : s.matrixNorm x ≤ c := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (h 0 (by simp))
  rcases isEmpty_or_nonempty m with _ | _
  · simpa using hc
  rcases isEmpty_or_nonempty n with _ | _
  · simpa using hc
  let K : ℝ := (Fintype.card m + Fintype.card n : ℝ) / 2
  refine ge_of_tendsto (x := nhdsWithin 0 (Set.Ioi 0)) (f := fun δ : ℝ ↦ c * (1 + δ * K)) ?_
    (eventually_mem_nhdsWithin.mono fun δ hδ ↦ ?_)
  · exact ((by fun_prop : Continuous fun δ : ℝ ↦ c * (1 + δ * K)).tendsto' 0 c (by simp)).mono_left
      nhdsWithin_le_nhds
  · have hδ' : 0 < δ := hδ
    obtain ⟨f, hf, hx⟩ := exists_matrixNorm_dual_le_one_and_matrixNorm_le (s := s) x hδ'
    exact hx.trans (mul_le_mul_of_nonneg_right (h f hf) (by positivity))

/-- The norm of a matrix `x` over an operator space is at most `c` exactly when
`‖[f i j (x p q)]‖ ≤ c` for all matrices `f` of functionals, of the same size as `x`, that have
norm at most `1` over the dual. -/
theorem matrixNorm_le_iff_forall_dual {x : Matrix m n E} {c : ℝ} :
    s.matrixNorm x ≤ c ↔ ∀ f : Matrix m n (StrongDual ℂ E), s.dual.matrixNorm f ≤ 1 →
      ‖ofMatrix (kroneckerMap (fun φ a ↦ φ a) f x)‖ ≤ c :=
  ⟨fun h f hf ↦ (norm_ofMatrix_kroneckerMap_apply_le f x).trans
    ((mul_le_of_le_one_left (s.matrixNorm_nonneg x) hf).trans h), matrixNorm_le_of_forall_dual⟩

/-- Pairing the image of `x` in the bidual with `f` is pairing `f` with `x`, up to the order of the
two factors. -/
private theorem norm_ofMatrix_kroneckerMap_inclusionInDoubleDual {k l : Type*} [Fintype k]
    [Fintype l] (x : Matrix m n E) (f : Matrix k l (StrongDual ℂ E)) :
    ‖ofMatrix (kroneckerMap (fun (ψ : StrongDual ℂ (StrongDual ℂ E)) φ ↦ ψ φ)
      (x.map (NormedSpace.inclusionInDoubleDual ℂ E)) f)‖ =
      ‖ofMatrix (kroneckerMap (fun φ a ↦ φ a) f x)‖ := by
  have h : kroneckerMap (fun (ψ : StrongDual ℂ (StrongDual ℂ E)) φ ↦ ψ φ)
      (x.map (NormedSpace.inclusionInDoubleDual ℂ E)) f =
        kroneckerMap (fun a (φ : StrongDual ℂ E) ↦ φ a) x f := by
    ext
    simp
  rw [h, norm_ofMatrix_kroneckerMap_swap (fun (φ : StrongDual ℂ E) a ↦ φ a)]

/-- **An operator space embeds completely isometrically in its bidual**: the matrix norms of `E` are
those of the operator space `E**` on the image of the canonical map `E → E**`. -/
theorem isCompleteIsometry_inclusionInDoubleDual (s : OperatorSpace E) :
    LinearMap.IsCompleteIsometry (sE := s) (sF := s.dual.dual)
      (NormedSpace.inclusionInDoubleDual ℂ E).toLinearMap := by
  let := s.dual.dual
  refine LinearMap.isCompleteIsometry_def.2 fun m n x ↦ ?_
  rw [ContinuousLinearMap.coe_coe]
  refine le_antisymm ((matrixNorm_dual_le_iff (s.matrixNorm_nonneg x)).2 fun k l f ↦ ?_)
    (matrixNorm_le_of_forall_dual fun f hf ↦ ?_)
  · rw [norm_ofMatrix_kroneckerMap_inclusionInDoubleDual, mul_comm]
    exact norm_ofMatrix_kroneckerMap_apply_le f x
  · rw [← norm_ofMatrix_kroneckerMap_inclusionInDoubleDual]
    exact (norm_ofMatrix_kroneckerMap_apply_le _ f).trans
      (mul_le_of_le_one_right (s.dual.dual.matrixNorm_nonneg _) hf)

/-- An operator space structure on `E` is determined by the dual operator space `E*`. -/
theorem dual_injective : Function.Injective (dual : OperatorSpace E → _) := fun _ _ h ↦
  ext_of_square fun _ _ ↦ le_antisymm
    (matrixNorm_le_iff_forall_dual.2 fun f hf ↦ matrixNorm_le_iff_forall_dual.1 le_rfl f (h ▸ hf))
    (matrixNorm_le_iff_forall_dual.2 fun f hf ↦ matrixNorm_le_iff_forall_dual.1 le_rfl f (h ▸ hf))

/-- Two operator space structures on `E` are equal exactly when their duals are. -/
@[simp]
theorem dual_inj {s t : OperatorSpace E} : s.dual = t.dual ↔ s = t :=
  dual_injective.eq_iff

end OperatorSpace

end TauCeti

namespace LinearMap

open TauCeti.OperatorSpace NormedSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {s : TauCeti.OperatorSpace E} {t : TauCeti.OperatorSpace F} {u : E →L[ℂ] F}

/-- The second adjoint of `u` extends `u`: applied to matrices of the bidual, it sends the image of
`x` to the image of `[u (x i j)]`. -/
private theorem map_precomp_precomp_inclusionInDoubleDual {m n : Type*} (x : Matrix m n E) :
    (x.map (inclusionInDoubleDual ℂ E)).map
      (ContinuousLinearMap.precomp ℂ (ContinuousLinearMap.precomp ℂ u)) =
        (x.map u).map (inclusionInDoubleDual ℂ F) := by
  ext
  simp

/-- The canonical map `E → E**` preserves matrix norms. -/
private theorem matrixNorm_map_inclusionInDoubleDual (s : TauCeti.OperatorSpace E) {m n : Type*}
    [Fintype m] [Fintype n] (x : Matrix m n E) :
    s.dual.dual.matrixNorm (x.map (inclusionInDoubleDual ℂ E)) = s.matrixNorm x :=
  (isCompleteIsometry_inclusionInDoubleDual s).matrixNorm_map (sF := s.dual.dual) x

/-- The second adjoint of `u` has on the image of `x` the norm of `[u (x i j)]`. -/
private theorem matrixNorm_map_precomp_precomp_inclusionInDoubleDual {m n : Type*} [Fintype m]
    [Fintype n] (x : Matrix m n E) :
    t.dual.dual.matrixNorm ((x.map (inclusionInDoubleDual ℂ E)).map
      (ContinuousLinearMap.precomp ℂ (ContinuousLinearMap.precomp ℂ u))) =
        t.matrixNorm (x.map u) := by
  rw [map_precomp_precomp_inclusionInDoubleDual, matrixNorm_map_inclusionInDoubleDual]

/-- A bounded map between operator spaces is a complete contraction if and only if its adjoint
`φ ↦ φ ∘ u` is. -/
theorem isCompleteContraction_precomp_iff :
    IsCompleteContraction (sE := t.dual) (sF := s.dual)
      (ContinuousLinearMap.precomp ℂ u).toLinearMap ↔
        IsCompleteContraction (sE := s) (sF := t) u.toLinearMap := by
  refine ⟨fun h ↦ isCompleteContraction_def.2 fun m n x ↦ ?_, .precomp⟩
  have h1 := h.precomp.matrixNorm_map_le (sE := s.dual.dual) (sF := t.dual.dual)
    (x.map (inclusionInDoubleDual ℂ E))
  rwa [ContinuousLinearMap.coe_coe, matrixNorm_map_precomp_precomp_inclusionInDoubleDual,
    matrixNorm_map_inclusionInDoubleDual] at h1

/-- If the adjoint `φ ↦ φ ∘ u` of a bounded map `u` between operator spaces is a complete quotient
map, then `u` is a complete isometry. -/
theorem IsCompleteQuotient.isCompleteIsometry_of_precomp
    (h : IsCompleteQuotient (sE := t.dual) (sF := s.dual)
      (ContinuousLinearMap.precomp ℂ u).toLinearMap) :
    IsCompleteIsometry (sE := s) (sF := t) u.toLinearMap := by
  refine isCompleteIsometry_def.2 fun m n x ↦ ?_
  have h1 := h.isCompleteIsometry_precomp.matrixNorm_map (sE := s.dual.dual) (sF := t.dual.dual)
    (x.map (inclusionInDoubleDual ℂ E))
  rwa [ContinuousLinearMap.coe_coe, matrixNorm_map_precomp_precomp_inclusionInDoubleDual,
    matrixNorm_map_inclusionInDoubleDual] at h1

end LinearMap
