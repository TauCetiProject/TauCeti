/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.LinearAlgebra.Matrix.BlockSucc
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.SchurMatrix
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Cyclic vectors for lower triangular `GL_N` inside `GL_{N+1}`

This file proves the cyclic-vector property of the lower triangular subgroup of `GL_N` acting on
the dual Weyl module coordinates of `GL_{N+1}` via `Matrix.blockSucc`, which underlies
multiplicity-at-most-one branching from `GL_{N+1}` to `GL_N`.

## Main results

* `TauCeti.DualWeylModule.evalVector_of_blockTriangular_highestWeight` and
  `TauCeti.DualWeylModule.evalVector_of_blockTriangular_eq_zero`: for an upper triangular matrix
  `M : Matrix (Fin N) (Fin N) R`, `evalVector μ hμ M` takes value `∏ a, M a a ^ μ.rowLen a` at
  `BoundedSSYT.highestWeight μ hμ` and vanishes at every other tableau.
* `TauCeti.DualWeylModule.evalVector_of_blockTriangular` and
  `TauCeti.DualWeylModule.schurMatrix_mulVec_evalVector_one_of_blockTriangular`: an upper
  triangular matrix `B` scales `evalVector μ hμ 1` by `∏ a, B a a ^ μ.rowLen a`.
* `TauCeti.DualWeylModule.eq_zero_of_dotProduct_evalVector_eq_zero`: over an infinite field, a
  covector orthogonal to every evaluation vector `evalVector μ hμ z` is zero.
* `TauCeti.DualWeylModule.exists_lowerTriangular_upperTriangular_decomp`: over any commutative
  ring `R`, there exist `u` and an `R`-linear map `U` on `(N + 1) × (N + 1)` matrices such that
  `1 + U M` is upper triangular and `u + (M - u * U M) = blockSucc g * u` for some lower
  triangular `g`.
* `TauCeti.DualWeylModule.analyticOnNhd_eval_matrix`: evaluating a multivariate polynomial on the
  entries of a matrix is analytic on the whole matrix space.
* `TauCeti.DualWeylModule.exists_cyclic_lower_triangular`: over any `RCLike` field `𝕜` (`ℝ` or
  `ℂ`), there exists a vector `v : BoundedSSYT (N + 1) μ → 𝕜` whose translates
  `schurMatrix μ (blockSucc g) *ᵥ v` for lower triangular `g` span the coordinate space.

## Provenance

Adapted and generalized from `New.GL.exists_upperTriangular_decomp` and
`New.GL.exists_cyclic_lower_triangular` in `src/Lib/GLn/Branching/IntegralMap.lean` of
`grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC),
revision `72fead1`, where these results were stated over `ℂ` for products of general linear
groups; here the matrix decomposition holds over any commutative ring `R`, orthogonality to
evaluation vectors holds over any infinite field, and the cyclic-vector theorem holds over any
`RCLike` field `𝕜`.
-/

public section

namespace TauCeti

open MvPolynomial Matrix Finset

namespace DualWeylModule

variable {R : Type*} [CommRing R] {N : ℕ} {μ : YoungDiagram}

/-- For an upper triangular matrix `M : Matrix (Fin N) (Fin N) R`, the highest-weight entry of
`evalVector μ hμ M` is `∏ a, M a a ^ μ.rowLen a`. -/
theorem evalVector_of_blockTriangular_highestWeight (hμ : μ.colLen 0 ≤ N)
    {M : Matrix (Fin N) (Fin N) R} (hM : M.BlockTriangular id) :
    evalVector μ hμ M (BoundedSSYT.highestWeight μ hμ) = ∏ a : Fin N, M a a ^ μ.rowLen a := by
  rw [evalVector_apply, bideterminant_eq_prod_range R (hK := le_rfl), map_prod]
  have hprod : ∀ j ∈ range (μ.rowLen 0),
      eval (fun p ↦ M p.fst p.snd)
        (columnMinor R μ hμ (ssytFilling (BoundedSSYT.highestWeight μ hμ)) j) =
        ∏ a : Fin N, if (a : ℕ) < μ.colLen j then M a a else 1 := by
    intro j _
    rw [columnMinor_def, ← aeval_eq_eval, aeval_mvPolynomialMinor]
    have hrow (i : Fin (μ.colLen j)) :
        ssytFilling (BoundedSSYT.highestWeight μ hμ) i j
          (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt) =
        Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le j)).trans hμ) i :=
      Fin.ext (val_ssytFilling_highestWeight μ hμ _)
    have htri : (M.submatrix (fun i : Fin (μ.colLen j) ↦
          ssytFilling (BoundedSSYT.highestWeight μ hμ) i j
            (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt))
        (Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le j)).trans hμ))).BlockTriangular id := by
      intro a b hab
      rw [submatrix_apply, hrow a]
      exact hM (Fin.lt_def.mpr hab)
    rw [htri.det, Finset.image_id, ← Finset.prod_filter]
    refine Finset.prod_bij
      (fun i _ ↦ Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le j)).trans hμ) i)
      (fun i _ ↦ by simp [i.isLt])
      (fun i₁ _ i₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun a ha ↦ ⟨⟨a.val, (Finset.mem_filter.mp ha).right⟩, mem_univ _, rfl⟩)
      (fun i _ ↦ by simp [hrow i])
  rw [Finset.prod_congr rfl hprod, Finset.prod_comm]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [← Finset.prod_filter, Finset.prod_const]
  have hfilt : (range (μ.rowLen 0)).filter (fun j ↦ (a : ℕ) < μ.colLen j) =
      range (μ.rowLen a) := by
    ext j
    simp only [mem_filter, mem_range, ← YoungDiagram.mem_iff_lt_colLen,
      ← YoungDiagram.mem_iff_lt_rowLen]
    exact ⟨fun h ↦ h.right, fun h ↦
      ⟨YoungDiagram.mem_iff_lt_rowLen.mpr (YoungDiagram.snd_lt_of_rowLen_zero_le_of_mem le_rfl h),
        h⟩⟩
  rw [hfilt, Finset.card_range]

/-- For an upper triangular matrix `M : Matrix (Fin N) (Fin N) R`, `evalVector μ hμ M` vanishes
at every tableau other than `BoundedSSYT.highestWeight μ hμ`. -/
theorem evalVector_of_blockTriangular_eq_zero (hμ : μ.colLen 0 ≤ N) {M : Matrix (Fin N) (Fin N) R}
    (hM : M.BlockTriangular id) {T : BoundedSSYT N μ} (hT : T ≠ BoundedSSYT.highestWeight μ hμ) :
    evalVector μ hμ M T = 0 := by
  rw [evalVector_apply, bideterminant_eq_prod_range R (hK := le_rfl), map_prod]
  obtain ⟨⟨r, c⟩, hrc, hne⟩ : ∃ x ∈ μ.cells, T.val x.fst x.snd ≠ x.fst := by
    by_contra hall; push Not at hall; apply hT; ext i j
    by_cases hij : (i, j) ∈ μ
    · simpa [BoundedSSYT.val_highestWeight, SemistandardYoungTableau.highestWeight_apply, hij]
        using hall (i, j) ((YoungDiagram.mem_cells _).mpr hij)
    · simp [BoundedSSYT.val_highestWeight, SemistandardYoungTableau.highestWeight_apply, hij,
        T.val.zeros hij]
  have hmem : (r, c) ∈ μ := (YoungDiagram.mem_cells _).mp hrc
  have hgt : r < T.val r c :=
    lt_of_le_of_ne (SemistandardYoungTableau.le_entry T.val hmem) (Ne.symm hne)
  refine Finset.prod_eq_zero (Finset.mem_range.mpr
    (YoungDiagram.snd_lt_of_rowLen_zero_le_of_mem le_rfl hmem)) ?_
  rw [columnMinor_def, ← aeval_eq_eval, aeval_mvPolynomialMinor, Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  have hex : ∃ j : Fin (μ.colLen c), j.val ≤ r ∧ r ≤ (σ j).val := by
    by_contra hno; push Not at hno
    let s : Finset (Fin (μ.colLen c)) := univ.filter fun j ↦ j.val ≤ r
    let t : Finset (Fin (μ.colLen c)) := univ.filter fun k ↦ k.val < r
    have hle : s.card ≤ t.card := Finset.card_le_card_of_injOn σ
      (fun j hj ↦ by
        simp only [s, t, mem_coe, mem_filter, mem_univ, true_and] at hj ⊢; exact hno j hj)
      (fun _ _ _ _ h ↦ σ.injective h)
    have hlt : t.card < s.card := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨fun k hk ↦ by
        simp only [s, t, mem_filter, mem_univ, true_and] at hk ⊢; exact hk.le, fun heq ↦ by
        have hrm : (⟨r, YoungDiagram.mem_iff_lt_colLen.mp hmem⟩ : Fin (μ.colLen c)) ∈ s := by
          simp [s]
        rw [← heq] at hrm; simp [t] at hrm⟩)
    exact not_lt_of_ge hle hlt
  obtain ⟨j, hjr, hrσ⟩ := hex
  refine smul_eq_zero_of_right _ (Finset.prod_eq_zero (mem_univ j) ?_)
  have hσmem : ((σ j).val, c) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (σ j).isLt
  have hltFin : Fin.castLE ((μ.colLen_anti 0 c (Nat.zero_le c)).trans hμ) j <
      ssytFilling T (σ j) c hσmem := by
    rw [Fin.lt_def, Fin.val_castLE, val_ssytFilling]
    rcases eq_or_lt_of_le hrσ with heq | hltσ
    · rw [← heq]; exact lt_of_le_of_lt hjr hgt
    · exact lt_of_le_of_lt hjr (hgt.trans (T.val.col_strict hltσ hσmem))
  exact hM hltFin

/-- For an upper triangular matrix `B : Matrix (Fin N) (Fin N) R`, the evaluation vector
`evalVector μ hμ B` is `(∏ a, B a a ^ μ.rowLen a) • evalVector μ hμ 1`. -/
theorem evalVector_of_blockTriangular (hμ : μ.colLen 0 ≤ N) {B : Matrix (Fin N) (Fin N) R}
    (hB : B.BlockTriangular id) :
    evalVector μ hμ B = (∏ a : Fin N, B a a ^ μ.rowLen a) • evalVector μ hμ 1 := by
  ext T
  by_cases hT : T = BoundedSSYT.highestWeight μ hμ
  · subst hT
    rw [Pi.smul_apply, smul_eq_mul, evalVector_of_blockTriangular_highestWeight hμ hB,
      evalVector_of_blockTriangular_highestWeight hμ Matrix.blockTriangular_one]
    simp
  · rw [Pi.smul_apply, smul_eq_mul, evalVector_of_blockTriangular_eq_zero hμ hB hT,
      evalVector_of_blockTriangular_eq_zero hμ Matrix.blockTriangular_one hT, mul_zero]

/-- The Schur matrix of an upper triangular matrix `B` scales `evalVector μ hμ 1` by
`∏ a, B a a ^ μ.rowLen a`. -/
theorem schurMatrix_mulVec_evalVector_one_of_blockTriangular (hμ : μ.colLen 0 ≤ N)
    {B : Matrix (Fin N) (Fin N) R} (hB : B.BlockTriangular id) :
    schurMatrix μ B *ᵥ evalVector μ hμ 1 =
      (∏ a : Fin N, B a a ^ μ.rowLen a) • evalVector μ hμ 1 := by
  rw [schurMatrix_mulVec_evalVector, Matrix.mul_one, evalVector_of_blockTriangular hμ hB]

/-- Over an infinite field `K`, any covector orthogonal to every evaluation vector
`evalVector μ hμ z` is zero. -/
theorem eq_zero_of_dotProduct_evalVector_eq_zero {K : Type*} [Field K] [Infinite K] {n : ℕ}
    (hμ : μ.colLen 0 ≤ n) {r : BoundedSSYT N μ → K}
    (hr : ∀ z : Matrix (Fin N) (Fin n) K, r ⬝ᵥ evalVector μ hμ z = 0) :
    r = 0 := by
  classical
  have hspan := span_range_evalVector_eq_top (K := K) (N := N) μ hμ
    (s := fun _ ↦ Set.univ) (fun _ ↦ Set.infinite_univ) (g := 1) one_ne_zero
  ext T
  have hmem : (Pi.single T (1 : K) : BoundedSSYT N μ → K) ∈
      Submodule.span K (Set.range fun x : {x ∈ Set.pi Set.univ (fun _ ↦ Set.univ) |
        eval x (1 : MvPolynomial (Fin N × Fin n) K) ≠ 0} ↦
        evalVector μ hμ (Matrix.of fun a b ↦ x.val (a, b))) := by
    rw [hspan]; trivial
  have hdot : r ⬝ᵥ Pi.single T (1 : K) = 0 := by
    refine Submodule.span_induction (p := fun w _ ↦ r ⬝ᵥ w = 0) ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨x, rfl⟩; exact hr _
    · simp
    · intro x y _ _ hx hy; rw [dotProduct_add, hx, hy, add_zero]
    · intro c x _ hx; rw [dotProduct_smul, hx, smul_zero]
  simpa [dotProduct_single] using hdot

/-- Over any commutative ring `R`, there exist a matrix `u` and an `R`-linear map `U` on
`(N + 1) × (N + 1)` matrices such that for every `M`, `1 + U M` is upper triangular and
`u + (M - u * U M) = blockSucc g * u` for some lower triangular `g : Matrix (Fin N) (Fin N) R`. -/
theorem exists_lowerTriangular_upperTriangular_decomp (R : Type*) [CommRing R] (N : ℕ) :
    ∃ (u : Matrix (Fin (N + 1)) (Fin (N + 1)) R)
      (U : Matrix (Fin (N + 1)) (Fin (N + 1)) R →ₗ[R] Matrix (Fin (N + 1)) (Fin (N + 1)) R),
      (∀ M, ∃ g : Matrix (Fin N) (Fin N) R,
        gᵀ.BlockTriangular id ∧ u + (M - u * U M) = blockSucc g * u) ∧
      ∀ M, (1 + U M).BlockTriangular id := by
  let u : Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
    Matrix.of fun a c ↦ if a = Fin.last N ∨ a = c then 1 else 0
  let U₀ (M : Matrix (Fin (N + 1)) (Fin (N + 1)) R) : Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
    Matrix.of fun a c ↦
      (if a < c then M a c else 0) +
        if a = c then M (Fin.last N) c - ∑ d with d < c, M d c else 0
  let U : Matrix (Fin (N + 1)) (Fin (N + 1)) R →ₗ[R] Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
    { toFun := U₀
      map_add' := fun M₁ M₂ ↦ by
        ext a c; simp only [U₀, of_apply, Matrix.add_apply, sum_add_distrib]
        by_cases h1 : a < c <;> by_cases h2 : a = c <;> simp [h1, h2] <;> ring
      map_smul' := fun r M ↦ by
        ext a c
        simp only [U₀, of_apply, Matrix.smul_apply, smul_eq_mul, ← mul_sum, RingHom.id_apply]
        by_cases h1 : a < c <;> by_cases h2 : a = c <;> simp [h1, h2] <;> ring }
  refine ⟨u, U, fun M ↦ ?_, fun M a c hlt ↦ ?_⟩
  · refine ⟨(1 + M - U M).submatrix Fin.castSucc Fin.castSucc, fun i j hlt ↦ ?_, ?_⟩
    · have hlt' : j < i := hlt
      simp [U, U₀, hlt', ne_of_lt hlt']
    · ext a c
      have huU : (u * U M) a c = if a = Fin.last N then M (Fin.last N) c else U M a c := by
        rw [Matrix.mul_apply]
        by_cases ha : a = Fin.last N
        · subst ha
          have hsum : ∑ d : Fin (N + 1), U M d c = M (Fin.last N) c := by
            simp only [U, LinearMap.coe_mk, AddHom.coe_mk, U₀, of_apply, sum_add_distrib,
              sum_ite_eq', mem_univ, ↓reduceIte, ← sum_filter]; ring
          simpa [u] using hsum
        · simp [u, ha]
      simp only [Matrix.add_apply, Matrix.sub_apply, huU]
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      induction a using Fin.lastCases with
      | last => simp [u]
      | cast i =>
        simp only [Fin.castSucc_ne_last, ↓reduceIte, blockSucc_castSucc_castSucc,
          blockSucc_castSucc_last, zero_mul, add_zero, submatrix_apply, Matrix.sub_apply,
          Matrix.add_apply, Matrix.one_apply]
        induction c using Fin.lastCases with
        | last => simp [u, U, U₀, Fin.castSucc_lt_last i, Fin.castSucc_ne_last]
        | cast j => simp [u, Fin.castSucc_ne_last]; ring
  · have hlt' : c < a := hlt
    simp [U, U₀, ne_of_gt hlt', not_lt_of_gt hlt']

open scoped Matrix.Norms.Operator in
/-- Over any `RCLike` field `𝕜`, evaluating a multivariate polynomial on the entries of a matrix
is analytic on all of `Matrix (Fin N) (Fin M) 𝕜`. -/
theorem analyticOnNhd_eval_matrix {𝕜 : Type*} [RCLike 𝕜] {M : ℕ}
    (P : MvPolynomial (Fin N × Fin M) 𝕜) :
    AnalyticOnNhd 𝕜 (fun z : Matrix (Fin N) (Fin M) 𝕜 ↦ eval (fun p ↦ z p.fst p.snd) P)
      Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using analyticOnNhd_const
  | add p q hp hq =>
    intro z hz
    simpa only [map_add] using (hp z hz).fun_add (hq z hz)
  | mul_X p i hp =>
    let coord : Matrix (Fin N) (Fin M) 𝕜 →L[𝕜] 𝕜 :=
      LinearMap.toContinuousLinearMap
        { toFun := fun z ↦ z i.fst i.snd
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    intro z hz
    have hcoord : AnalyticAt 𝕜 (fun z : Matrix (Fin N) (Fin M) 𝕜 ↦ z i.fst i.snd) z :=
      coord.analyticAt z
    simpa only [map_mul, eval_X] using (hp z hz).fun_mul hcoord

open scoped Matrix.Norms.Operator in
/-- Over any `RCLike` field `𝕜`, there exists a vector `v : BoundedSSYT (N + 1) μ → 𝕜` whose
translates `schurMatrix μ (blockSucc g) *ᵥ v` for lower triangular `g : Matrix (Fin N) (Fin N) 𝕜`
span the whole coordinate space: any covector orthogonal to all of them is zero. -/
theorem exists_cyclic_lower_triangular {𝕜 : Type*} [RCLike 𝕜] (hμ : μ.colLen 0 ≤ N + 1) :
    ∃ v : BoundedSSYT (N + 1) μ → 𝕜, ∀ r : BoundedSSYT (N + 1) μ → 𝕜,
      (∀ g : Matrix (Fin N) (Fin N) 𝕜, gᵀ.BlockTriangular id →
        r ⬝ᵥ schurMatrix μ (blockSucc g) *ᵥ v = 0) →
      r = 0 := by
  obtain ⟨u, U, hdecomp, hupper⟩ := exists_lowerTriangular_upperTriangular_decomp 𝕜 N
  let v : BoundedSSYT (N + 1) μ → 𝕜 := schurMatrix μ u *ᵥ evalVector μ hμ 1
  refine ⟨v, fun r hr ↦ eq_zero_of_dotProduct_evalVector_eq_zero hμ ?_⟩
  let F : Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜 → 𝕜 := fun z ↦ r ⬝ᵥ evalVector μ hμ z
  have hF_analytic : AnalyticOnNhd 𝕜 F Set.univ := fun z hz ↦ by
    simpa only [F, dotProduct, evalVector_apply] using
      Finset.analyticAt_fun_sum univ fun T _ ↦
        analyticAt_const.fun_mul (analyticOnNhd_eval_matrix _ z hz)
  let Uc : Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜 →L[𝕜] Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜 :=
    U.toContinuousLinearMap
  let φ : Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜 → Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜 :=
    fun M ↦ (u + (M - u * Uc M)) * (1 + Uc M)
  have hφ_deriv : HasStrictFDerivAt φ
      (ContinuousLinearEquiv.refl 𝕜 (Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜) :
        Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜 →L[𝕜] Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜) 0 := by
    let L₁ : Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜 →L[𝕜] Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜 :=
      (LinearMap.id - (LinearMap.mulLeft 𝕜 u).comp U).toContinuousLinearMap
    have hmul : HasStrictFDerivAt (fun M ↦ (u + L₁ M) * (1 + Uc M))
        ((u + L₁ 0) • Uc + MulOpposite.op (1 + Uc 0) • L₁) 0 :=
      ((L₁.hasStrictFDerivAt (x := 0)).const_add u).fun_mul'
        ((Uc.hasStrictFDerivAt (x := 0)).const_add 1)
    have hfun : (fun M ↦ (u + L₁ M) * (1 + Uc M)) = φ := by funext M; simp [φ, L₁, Uc]
    have hder : ((u + L₁ 0) • Uc + MulOpposite.op (1 + Uc 0) • L₁) =
        (ContinuousLinearEquiv.refl 𝕜 (Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜) :
          Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜 →L[𝕜] Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜) := by
      ext M i j; simp [L₁, Uc]
    rwa [hfun, hder] at hmul
  have hF_nhds : F =ᶠ[nhds u] 0 := by
    let e := hφ_deriv.toOpenPartialHomeomorph φ
    have hmem : Set.range φ ∈ nhds u := by
      rw [← (by simp [φ] : φ 0 = u)]
      exact Filter.mem_of_superset (e.open_target.mem_nhds
        (e.map_source hφ_deriv.mem_toOpenPartialHomeomorph_source))
        (fun z hz ↦ ⟨e.symm z, e.right_inv hz⟩)
    filter_upwards [hmem] with z hz
    rcases hz with ⟨M, rfl⟩
    obtain ⟨g, hg, hM⟩ := hdecomp M
    have hFM : F (φ M) = r ⬝ᵥ schurMatrix μ (blockSucc g * u * (1 + U M)) *ᵥ evalVector μ hμ 1 := by
      simp only [F, φ, Uc, LinearMap.coe_toContinuousLinearMap']
      rw [hM, schurMatrix_mulVec_evalVector, Matrix.mul_one]
    rw [hFM, schurMatrix_mul, schurMatrix_mul, ← mulVec_mulVec, ← mulVec_mulVec,
      schurMatrix_mulVec_evalVector_one_of_blockTriangular hμ (hupper M),
      mulVec_smul, mulVec_smul, dotProduct_smul, smul_eq_mul, hr g hg, mul_zero, Pi.zero_apply]
  exact fun z ↦ hF_analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ u) hF_nhds (Set.mem_univ z)

end DualWeylModule

end TauCeti
