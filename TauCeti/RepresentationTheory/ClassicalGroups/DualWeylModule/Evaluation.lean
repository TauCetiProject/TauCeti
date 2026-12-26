/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Basis
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.GroupTheory.Perm.Fin
import TauCeti.RingTheory.MvPolynomial.Evaluation.Span

/-!
# Spanning a Weyl module by evaluations

In the basis dual to the standard bideterminant basis, an evaluation vector has coordinates
obtained by evaluating each standard bideterminant on the same matrix. These vectors span even
if each entry is restricted to an infinite subset of the field and a polynomial nonvanishing
condition is imposed. In particular, complex arrays with entries that are roots of unity can
be used to test linear maps on the Weyl module.

## Main definitions

* `TauCeti.DualWeylModule.evalVector μ hμ y`: the values of the standard bideterminants at a matrix
  `y`.

## Main results

* `TauCeti.DualWeylModule.evalVector_map`: base change of evaluation vectors.
* `TauCeti.DualWeylModule.evalVector_mvPolynomialX`: evaluation on the generic matrix recovers the
  standard bideterminants.
* `TauCeti.DualWeylModule.evalVector_submatrix_castLE`: an evaluation vector only depends on the
  first `μ.colLen 0` columns of the matrix.
* `TauCeti.DualWeylModule.evalVector_apply_highestWeight_of_blockTriangular`,
  `TauCeti.DualWeylModule.evalVector_apply_eq_zero_of_blockTriangular`,
  `TauCeti.DualWeylModule.evalVector_of_blockTriangular`, and
  `TauCeti.DualWeylModule.evalVector_one_eq_single_highestWeight`: upper triangular matrices scale
  `evalVector μ hμ 1` by the product of diagonal powers, and `evalVector μ hμ 1` is
  `Pi.single (highestWeight μ hμ) 1`.
* `TauCeti.DualWeylModule.evalVector_transpose_apply_highestWeight` and
  `TauCeti.DualWeylModule.evalVector_apply_highestWeight_of_isLowerTriangular`: the highest-weight
  entry is unchanged under transposition, and at a lower triangular matrix it is the product of
  diagonal powers.
* `TauCeti.DualWeylModule.span_range_evalVector_eq_top`,
  `TauCeti.DualWeylModule.span_range_evalVector_isUnit_det_eq_top`,
  `TauCeti.DualWeylModule.span_range_evalVector_map_eq_top`,
  `TauCeti.DualWeylModule.span_range_algebraMap_evalVector_eq_top`, and
  `TauCeti.DualWeylModule.eq_zero_of_dotProduct_evalVector_eq_zero`: evaluations on a box with
  infinite sides span (including square matrices with unit determinant, and the images of
  `R`-valued matrices under any ring homomorphism `φ : R →+* K` with infinite image, such as
  `R`-valued matrices over `FractionRing R`), so a covector orthogonal to all evaluation vectors
  is zero.

The evaluation criterion is the field case of `New.GL.ext_weylEval` in
[lsernau/grh-lean][short-proof], using the standard bideterminant basis.
The value at a lower triangular matrix follows the evaluation of the product of leading minors in
`New.mem_uniformClosure_nablaEval`, in `src/Lib/GaloisRep/WeightCongruence.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GLn/SchurModule/WeylKernel.lean
-/

public section

open MvPolynomial Set

namespace TauCeti.DualWeylModule

section EvalVector

variable {R : Type*} [CommRing R] {N n : ℕ} (μ : YoungDiagram)

/-- The **evaluation vector** of a matrix `y` with `n ≥ μ.colLen 0` columns: the values at `y` of
the standard bideterminants of the tableaux of shape `μ` in `N` letters. -/
noncomputable def evalVector (hμ : μ.colLen 0 ≤ n) (y : Matrix (Fin N) (Fin n) R) :
    BoundedSSYT N μ → R :=
  fun U => eval (fun p => y p.1 p.2) (bideterminant R μ hμ (ssytFilling U))

@[simp]
theorem evalVector_apply (hμ : μ.colLen 0 ≤ n) (y : Matrix (Fin N) (Fin n) R)
    (U : BoundedSSYT N μ) :
    evalVector μ hμ y U = eval (fun p => y p.1 p.2) (bideterminant R μ hμ (ssytFilling U)) :=
  (rfl)

/-- **Base change of evaluation vectors.** The evaluation vector of the image of `y` under a
homomorphism of commutative rings `φ : R → S` is the image of the evaluation vector of `y`. -/
theorem evalVector_map {S : Type*} [CommRing S] (hμ : μ.colLen 0 ≤ n) (φ : R →+* S)
    (y : Matrix (Fin N) (Fin n) R) :
    evalVector μ hμ (y.map φ) = φ ∘ evalVector μ hμ y := by
  have hy : (fun p : Fin N × Fin n ↦ y.map φ p.1 p.2) = φ ∘ fun p ↦ y p.1 p.2 :=
    funext fun _ ↦ Matrix.map_apply
  funext U
  rw [Function.comp_apply, evalVector_apply, evalVector_apply, ← map_bideterminant R φ, eval_map,
    eval₂_comp, hy]

/-- Evaluation vectors only see the first `μ.colLen 0` columns: restricting an `N × n'` matrix
to its first `n` columns does not change its evaluation vector. -/
theorem evalVector_submatrix_castLE {n' : ℕ} (hμ : μ.colLen 0 ≤ n) (hn : n ≤ n')
    (y : Matrix (Fin N) (Fin n') R) :
    evalVector μ hμ (y.submatrix id (Fin.castLE hn)) = evalVector μ (hμ.trans hn) y := by
  ext U
  simp only [evalVector_apply, bideterminant_eq_prod_univ, MvPolynomial.eval_prod,
    eval_columnMinor, Matrix.submatrix_submatrix, Function.id_comp]
  -- `Fin.castLE hn ∘ Fin.castLE _` and `Fin.castLE _` agree pointwise, so the minors coincide
  rfl

/-- The components of the evaluation vector of the generic matrix are the standard
bideterminants themselves. -/
theorem evalVector_mvPolynomialX (hμ : μ.colLen 0 ≤ n) (U : BoundedSSYT N μ) :
    evalVector μ hμ (Matrix.mvPolynomialX (Fin N) (Fin n) R) U =
      bideterminant R μ hμ (ssytFilling U) := by
  rw [evalVector_apply, ← map_bideterminant R (C (σ := Fin N × Fin n)), eval_map]
  simp only [Matrix.mvPolynomialX_apply, Prod.mk.eta, eval₂_eta]

end EvalVector

/-- Evaluation vectors of the matrices in a box with infinite sides span the Weyl module in dual
basis coordinates. The matrices can be restricted to the complement of
the zero locus of a nonzero polynomial, for example a product of specified minors. -/
theorem span_range_evalVector_eq_top {K : Type*} [Field K] {N n : ℕ}
    (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n) {s : Fin N × Fin n → Set K}
    (hs : ∀ i, (s i).Infinite) {g : MvPolynomial (Fin N × Fin n) K} (hg : g ≠ 0) :
    Submodule.span K (Set.range fun x : {x ∈ pi univ s | eval x g ≠ 0} ↦
      evalVector μ hμ (Matrix.of fun a b ↦ x.val (a, b))) = ⊤ := by
  have hv : (fun x : {x ∈ pi univ s | eval x g ≠ 0} ↦
      evalVector μ hμ (Matrix.of fun a b ↦ x.val (a, b))) =
        fun x U ↦ eval x.val (bideterminant K μ hμ (ssytFilling U)) := by
    funext x U
    simp only [evalVector_apply, Matrix.of_apply, Prod.mk.eta]
  rw [hv]
  exact (span_range_eval_eq_top_iff _ hs hg).2
    (linearIndependent_bideterminant_ssytFilling K N μ hμ)

/-- Over an infinite field `K`, the evaluation vectors of the square matrices with unit
determinant span the Weyl module in dual basis coordinates. -/
theorem span_range_evalVector_isUnit_det_eq_top {K : Type*} [Field K] [Infinite K] {N : ℕ}
    (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ N) :
    Submodule.span K (Set.range fun y : {y : Matrix (Fin N) (Fin N) K // IsUnit y.det} ↦
      evalVector μ hμ y.val) = ⊤ := by
  have hs := span_range_evalVector_eq_top (K := K) (N := N) μ hμ (s := fun _ ↦ Set.univ)
    (fun _ ↦ Set.infinite_univ) (Matrix.det_mvPolynomialX_ne_zero (Fin N) K)
  rw [eq_top_iff, ← hs, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  refine Submodule.subset_span ⟨⟨Matrix.of fun a b ↦ x.val (a, b), isUnit_iff_ne_zero.mpr ?_⟩, rfl⟩
  rw [← Matrix.eval_det_mvPolynomialX]
  exact x.property.right

/-- For a ring homomorphism `φ : R →+* K` into a field with infinite image, the evaluation vectors
`evalVector μ hμ (x.map φ)` at the images of `R`-valued matrices span `BoundedSSYT N μ → K`,
whenever `μ` has at most `n` rows. -/
theorem span_range_evalVector_map_eq_top {R K : Type*} [CommRing R] [Field K] {N n : ℕ}
    {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) (φ : R →+* K) (hφ : (Set.range φ).Infinite) :
    Submodule.span K (Set.range fun x : Matrix (Fin N) (Fin n) R ↦ evalVector μ hμ (x.map φ)) =
      ⊤ := by
  have hs := span_range_evalVector_eq_top (N := N) μ hμ (s := fun _ ↦ Set.range φ)
    (fun _ ↦ hφ) (g := 1) one_ne_zero
  rw [eq_top_iff, ← hs, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  obtain ⟨x', hx'⟩ : x.val ∈ Set.range (Pi.map fun _ : Fin N × Fin n ↦ φ) := by
    rw [Set.range_piMap]
    exact x.prop.1
  refine Submodule.subset_span ⟨Matrix.of fun a b ↦ x' (a, b), ?_⟩
  dsimp only
  congr 1
  ext a b
  simp [← hx']

/-- Over the fraction field of an infinite integral domain `R`, the images of the evaluation
vectors `evalVector μ hμ x` at `R`-valued matrices span `BoundedSSYT N μ → FractionRing R`,
whenever `μ` has at most `n` rows. -/
theorem span_range_algebraMap_evalVector_eq_top {R : Type*} [CommRing R] [IsDomain R] [Infinite R]
    {N n : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    Submodule.span (FractionRing R) (Set.range fun x : Matrix (Fin N) (Fin n) R ↦
        algebraMap R (FractionRing R) ∘ evalVector μ hμ x) = ⊤ := by
  simpa only [evalVector_map] using span_range_evalVector_map_eq_top (N := N) hμ _
    (Set.infinite_range_of_injective (IsFractionRing.injective R (FractionRing R)))

/-- Over an infinite field `K`, any covector orthogonal to every evaluation vector
`evalVector μ hμ z` is zero. -/
theorem eq_zero_of_dotProduct_evalVector_eq_zero {K : Type*} [Field K] [Infinite K] {N n : ℕ}
    {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) {r : BoundedSSYT N μ → K}
    (hr : ∀ z : Matrix (Fin N) (Fin n) K, r ⬝ᵥ evalVector μ hμ z = 0) :
    r = 0 := by
  classical
  have hspan := span_range_evalVector_eq_top (K := K) (N := N) μ hμ
    (s := fun _ ↦ Set.univ) (fun _ ↦ Set.infinite_univ) (g := 1) one_ne_zero
  have h0 : dotProductEquiv K (BoundedSSYT N μ) r = 0 :=
    LinearMap.ext_on_range hspan fun x ↦ hr _
  exact (dotProductEquiv K (BoundedSSYT N μ)).injective (by simpa using h0)

section BlockTriangular

open Matrix Finset

variable {R : Type*} [CommRing R] {N : ℕ} {μ : YoungDiagram}

/-- For an upper triangular matrix `M : Matrix (Fin N) (Fin N) R`, the highest-weight entry of
`evalVector μ hμ M` is `∏ a, M a a ^ μ.rowLen a`. -/
theorem evalVector_apply_highestWeight_of_blockTriangular (hμ : μ.colLen 0 ≤ N)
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
    rw [htri.det, Finset.image_id, Fin.prod_ite_lt_eq_prod_castLE
      ((μ.colLen_anti 0 j (Nat.zero_le j)).trans hμ)]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [hrow i]
  rw [Finset.prod_congr rfl hprod, Finset.prod_comm]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [← Finset.prod_filter, μ.filter_range_lt_colLen le_rfl a,
    Finset.prod_const, Finset.card_range]

/-- The highest-weight entry of the evaluation vector is a product of leading principal minors, so
it is the same at a square matrix and at its transpose. -/
theorem evalVector_transpose_apply_highestWeight (hμ : μ.colLen 0 ≤ N)
    (M : Matrix (Fin N) (Fin N) R) :
    evalVector μ hμ Mᵀ (BoundedSSYT.highestWeight μ hμ) =
      evalVector μ hμ M (BoundedSSYT.highestWeight μ hμ) := by
  simp only [evalVector_apply, bideterminant_eq_prod_univ, map_prod,
    eval_columnMinor_highestWeight]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [← transpose_submatrix, det_transpose]

/-- For a lower triangular matrix `M : Matrix (Fin N) (Fin N) R`, the highest-weight entry of
`evalVector μ hμ M` is `∏ a, M a a ^ μ.rowLen a`. -/
theorem evalVector_apply_highestWeight_of_isLowerTriangular (hμ : μ.colLen 0 ≤ N)
    {M : Matrix (Fin N) (Fin N) R} (hM : M.IsLowerTriangular) :
    evalVector μ hμ M (BoundedSSYT.highestWeight μ hμ) = ∏ a : Fin N, M a a ^ μ.rowLen a := by
  rw [← evalVector_transpose_apply_highestWeight,
    evalVector_apply_highestWeight_of_blockTriangular hμ (M := Mᵀ) fun _ _ h ↦ hM h]
  simp only [transpose_apply]

/-- For an upper triangular matrix `M : Matrix (Fin N) (Fin N) R`, `evalVector μ hμ M` vanishes
at every tableau other than `BoundedSSYT.highestWeight μ hμ`. -/
theorem evalVector_apply_eq_zero_of_blockTriangular (hμ : μ.colLen 0 ≤ N)
    {M : Matrix (Fin N) (Fin N) R} (hM : M.BlockTriangular id)
    {T : BoundedSSYT N μ} (hT : T ≠ BoundedSSYT.highestWeight μ hμ) :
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
  obtain ⟨j, hjr, hrσ⟩ :=
    Equiv.Perm.exists_le_and_le_apply σ ⟨r, YoungDiagram.mem_iff_lt_colLen.mp hmem⟩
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
    rw [Pi.smul_apply, smul_eq_mul, evalVector_apply_highestWeight_of_blockTriangular hμ hB,
      evalVector_apply_highestWeight_of_blockTriangular hμ Matrix.blockTriangular_one]
    simp
  · rw [Pi.smul_apply, smul_eq_mul, evalVector_apply_eq_zero_of_blockTriangular hμ hB hT,
      evalVector_apply_eq_zero_of_blockTriangular hμ Matrix.blockTriangular_one hT, mul_zero]

/-- The evaluation vector at the identity matrix `1 : Matrix (Fin N) (Fin N) R` is the standard
basis vector at `BoundedSSYT.highestWeight μ hμ`. -/
@[simp]
theorem evalVector_one_eq_single_highestWeight [DecidableEq (BoundedSSYT N μ)]
    (hμ : μ.colLen 0 ≤ N) :
    evalVector μ hμ (1 : Matrix (Fin N) (Fin N) R) =
      Pi.single (BoundedSSYT.highestWeight μ hμ) 1 := by
  ext T
  by_cases hT : T = BoundedSSYT.highestWeight μ hμ
  · subst hT
    simpa using evalVector_apply_highestWeight_of_blockTriangular hμ (R := R)
      Matrix.blockTriangular_one
  · rw [Pi.single_eq_of_ne hT]
    exact evalVector_apply_eq_zero_of_blockTriangular hμ Matrix.blockTriangular_one hT

end BlockTriangular

end TauCeti.DualWeylModule
