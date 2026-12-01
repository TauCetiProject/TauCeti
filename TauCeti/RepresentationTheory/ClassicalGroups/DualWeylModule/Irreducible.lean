/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.SchurMatrix
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.PolynomialFunctions.Unitary
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Evaluation
import TauCeti.RepresentationTheory.Compact.Semisimple
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Schur's lemma and irreducibility for the Schur matrices of the unitary group

Let `μ` be a Young diagram with at most `N` rows. The Schur matrices
`TauCeti.DualWeylModule.schurMatrix μ g` of the complex `N × N` matrices `g` act on `ℂ^{B(μ)}`,
`B(μ)` the semistandard tableaux of shape `μ` in the letters `0, …, N - 1`. This file proves that
already the unitary group `U(N)` acts irreducibly, with the scalars as its commutant.

**Schur's lemma** (`TauCeti.DualWeylModule.mem_range_scalar_of_commute_schurMatrix`): a complex
matrix `A` that commutes with `schurMatrix μ u` for every unitary `u` is a scalar. The argument
is the highest weight argument.
* The entries of `A * S(g) - S(g) * A` are polynomials in the entries of `g`, and `U(N)` is
  Zariski dense in the complex matrices (`MvPolynomial.eq_of_eval_eq_on_unitaryGroup`), so `A`
  commutes with `S(g)` for every complex matrix `g`
  (`TauCeti.DualWeylModule.commute_schurMatrix_of_forall_unitary`).
* The Schur matrix of `diagonal x` is diagonal, with entry `∏ a, x a ^ weight U a` at a tableau
  `U` (`TauCeti.DualWeylModule.schurMatrix_diagonal`). Distinct weights give distinct monomials,
  so `A T U = 0` whenever `T` and `U` have different weights.
* The evaluation vector `ev_{y₀}` at the identity frame `y₀`, the first `μ.colLen 0` columns of
  the identity matrix, is supported at the highest-weight tableau, whose row `i` is filled with
  `i`: a column minor of `y₀` vanishes unless its rows are the first ones, and a column of a
  semistandard tableau whose entries are the first `k` letters is `0, …, k - 1`. As the
  highest-weight tableau is the only tableau of its weight, `A` multiplies `ev_{y₀}` by a scalar
  `c`.
* Every evaluation vector is a translate `ev_y = S(z) *ᵥ ev_{y₀}`, with `z` the square matrix
  whose first columns are those of `y`, so `A` multiplies every evaluation vector by `c`. These
  span `ℂ^{B(μ)}` (`TauCeti.DualWeylModule.span_range_eval_bideterminant_eq_top`).

**Irreducibility** (`TauCeti.DualWeylModule.isIrreducible_unitarySchurRep`): the representation
`u ↦ schurMatrix μ u` of `U(N)` is irreducible. Its matrix coefficients are continuous, so it is
semisimple by Haar averaging (`Representation.isSemisimpleRepresentation_of_continuous`), and a
semisimple representation whose intertwiners are the scalars is irreducible
(`Representation.isIrreducible_of_finrank_intertwiningMap_self_eq_one`). Equivalently, the
translates `schurMatrix μ u *ᵥ v` of a nonzero vector `v` span `ℂ^{B(μ)}`
(`TauCeti.DualWeylModule.span_range_schurMatrix_mulVec_eq_top`).

## Main definitions

* `TauCeti.DualWeylModule.unitarySchurRep μ N`: the Schur matrices of the unitary matrices, as a
  representation of `U(N)` on `ℂ^{B(μ)}`.

## Main results

* `TauCeti.DualWeylModule.commute_schurMatrix_of_forall_unitary`: a matrix commuting with the Schur
  matrices of the unitary matrices commutes with all Schur matrices.
* `TauCeti.DualWeylModule.mem_range_scalar_of_commute_schurMatrix`: **Schur's lemma**.
* `TauCeti.DualWeylModule.isIrreducible_unitarySchurRep`: **irreducibility** under `U(N)`.
* `TauCeti.DualWeylModule.span_range_schurMatrix_mulVec_eq_top`: the unitary translates of a
  nonzero vector span.

## References

* R. Goodman and N. R. Wallach, *Symmetry, Representations, and Invariants*, Springer GTM 255
  (2009), Chapter 5 (the theorem of the highest weight and the unitarian trick).
* R. Howe, *Perspectives on invariant theory*, Israel Math. Conf. Proc. **8** (1995), §2.1.
* Schur's lemma and its highest weight proof (Zariski density of the unitary group, the frame
  vector as a highest weight vector, its translates spanning) follow
  `New.mem_range_scalar_of_commute_schur` in `src/Lib/GLn/SchurModule/WeylKernel.lean` of grh-lean
  (<https://github.com/lsernau/grh-lean>, Apache 2.0, Copyright 2026 Anthropic, PBC), adapted to
  the polynomial model and the standard basis of this library. The spanning statement is
  `New.span_conjWeylRep_eq_top` in `src/Lib/GLn/SchurModule/Polarisation.lean` there, derived
  from Schur orthogonality; here it is derived from complete reducibility.
-/

public section

noncomputable section

open Matrix MvPolynomial

namespace TauCeti.DualWeylModule

variable {N : ℕ} (μ : YoungDiagram)

/-! ### Zariski density -/

/-- **The unitarian trick for Schur matrices.** A complex matrix that commutes with the Schur
matrices of all unitary matrices commutes with the Schur matrix of every complex matrix: the
entries of `A * S(g) - S(g) * A` are polynomials in the entries of `g` vanishing on the unitary
group, which is Zariski dense. -/
theorem commute_schurMatrix_of_forall_unitary
    {A : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) ℂ}
    (hA : ∀ u ∈ unitaryGroup (Fin N) ℂ, Commute A (schurMatrix μ u))
    (g : Matrix (Fin N) (Fin N) ℂ) : Commute A (schurMatrix μ g) := by
  -- The generic Schur matrix, over the polynomials in the entries of an `N × N` matrix.
  set S := schurMatrix μ (mvPolynomialX (Fin N) (Fin N) ℂ)
  have hS (z : Matrix (Fin N) (Fin N) ℂ) :
      S.map (eval fun p : Fin N × Fin N => z p.1 p.2) = schurMatrix μ z := by
    rw [← schurMatrix_map]
    congr 1
    ext i j
    simp
  have hA' (z : Matrix (Fin N) (Fin N) ℂ) :
      (A.map C).map (eval fun p : Fin N × Fin N => z p.1 p.2) = A := by
    ext T U
    simp
  have hL (z : Matrix (Fin N) (Fin N) ℂ) :
      (A.map C * S).map (eval fun p : Fin N × Fin N => z p.1 p.2) = A * schurMatrix μ z := by
    rw [Matrix.map_mul, hA', hS]
  have hR (z : Matrix (Fin N) (Fin N) ℂ) :
      (S * A.map C).map (eval fun p : Fin N × Fin N => z p.1 p.2) = schurMatrix μ z * A := by
    rw [Matrix.map_mul, hA', hS]
  -- The entries of `A * S - S * A` vanish on the unitary group, hence everywhere.
  have key : A.map C * S = S * A.map C := by
    refine Matrix.ext fun T U => ?_
    refine eq_of_eval_eq_on_unitaryGroup (ι := Fin N) fun u hu => ?_
    simpa only [Matrix.map_apply] using
      congrArg (fun M => M T U) ((hL u).trans ((hA u hu).eq.trans (hR u).symm))
  refine (hL g).symm.trans ?_
  rw [key, hR g]

/-! ### The weight spaces -/

/-- Two tableaux of different weights are separated by a value of the corresponding monomials. -/
private theorem exists_prod_pow_weight_ne {T U : BoundedSSYT N μ}
    (h : BoundedSSYT.weight T ≠ BoundedSSYT.weight U) :
    ∃ x : Fin N → ℂ, ∏ a, x a ^ BoundedSSYT.weight T a ≠ ∏ a, x a ^ BoundedSSYT.weight U a := by
  by_contra! hx
  refine h ((monomial_left_inj (R := ℂ) one_ne_zero).mp (MvPolynomial.funext fun x => ?_))
  simpa [eval_monomial, Finsupp.prod_fintype] using hx x

/-- A matrix commuting with the Schur matrices of the diagonal matrices has no entries between
tableaux of different weights. -/
private theorem apply_eq_zero_of_weight_ne {A : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) ℂ}
    (hA : ∀ x : Fin N → ℂ, Commute A (schurMatrix μ (diagonal x))) {T U : BoundedSSYT N μ}
    (h : BoundedSSYT.weight T ≠ BoundedSSYT.weight U) : A T U = 0 := by
  classical
  obtain ⟨x, hx⟩ := exists_prod_pow_weight_ne μ h
  have h := congrArg (fun M => M T U) (hA x).eq
  simp only [schurMatrix_diagonal, mul_diagonal, diagonal_mul] at h
  have h' : A T U * (∏ a, x a ^ BoundedSSYT.weight U a - ∏ a, x a ^ BoundedSSYT.weight T a) = 0 :=
    by linear_combination h
  exact (mul_eq_zero.mp h').resolve_right (sub_ne_zero.mpr hx.symm)

/-! ### The evaluation vector at the identity frame -/

/-- The values of the standard bideterminants at the identity frame vanish away from the
highest-weight tableau: a nonzero column minor of the identity frame has the first letters as
its rows, and a column of a semistandard tableau holding the first `k` letters is
`0, …, k - 1`. -/
private theorem val_eq_highestWeight_of_evalVector_ne_zero (hμ : μ.colLen 0 ≤ N)
    {U : BoundedSSYT N μ}
    (hU : evalVector μ le_rfl ((1 : Matrix (Fin N) (Fin N) ℂ).submatrix id (Fin.castLE hμ)) U ≠ 0) :
    U.val = SemistandardYoungTableau.highestWeight μ := by
  -- The entries of the identity frame, as a function of the pairs of indices.
  have hy : (fun p : Fin N × Fin (μ.colLen 0) =>
      (1 : Matrix (Fin N) (Fin N) ℂ).submatrix id (Fin.castLE hμ) p.1 p.2) =
      fun p => if (p.1 : ℕ) = p.2 then 1 else 0 := by
    funext p
    simp only [submatrix_apply]
    -- `simp` does not see through the application of the matrix `1`, so rewrite its entry.
    rw [Matrix.one_apply]
    simp [Fin.ext_iff]
  rw [evalVector_apply, hy, bideterminant_eq_prod_range _ _ _ _ le_rfl, map_prod,
    Finset.prod_ne_zero_iff] at hU
  -- In each column `j`, the entry in row `a` is `a`.
  have hcol (j : ℕ) (hj : j < μ.rowLen 0) (a : Fin (μ.colLen j)) : U.val a j = a := by
    have h := hU j (Finset.mem_range.mpr hj)
    rw [columnMinor_def, mvPolynomialMinor_eq_det_submatrix, RingHom.map_det] at h
    -- Every entry of the column is smaller than its length, otherwise a row of the minor is zero.
    have hlt (b : Fin (μ.colLen j)) : U.val b j < μ.colLen j := by
      by_contra! hb
      refine h (det_eq_zero_of_row_eq_zero b fun c => ?_)
      simp only [RingHom.mapMatrix_apply, map_apply, submatrix_apply, mvPolynomialX_apply,
        eval_X, val_ssytFilling, Fin.val_castLE]
      exact ite_eq_right_iff.mpr fun h => absurd h (by omega)
    have hmono : StrictMono fun b : Fin (μ.colLen j) => (⟨U.val b j, hlt b⟩ : Fin (μ.colLen j)) :=
      fun b c hbc => U.val.col_strict hbc (YoungDiagram.mem_iff_lt_colLen.mpr c.isLt)
    exact congrArg Fin.val (congrFun hmono.eq_id a)
  ext i j
  rw [SemistandardYoungTableau.highestWeight_apply]
  split_ifs with hij
  · exact hcol j (YoungDiagram.mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le i) le_rfl hij))
      ⟨i, YoungDiagram.mem_iff_lt_colLen.mp hij⟩
  · exact U.val.zeros hij

/-- A matrix that has no entries between tableaux of different weights multiplies the evaluation
vector at the identity frame by a scalar: that vector is supported at the highest-weight tableau,
the only tableau of its weight. -/
private theorem exists_mulVec_evalVector_submatrix_one_eq_smul (hμ : μ.colLen 0 ≤ N)
    {A : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) ℂ}
    (hA : ∀ T U : BoundedSSYT N μ, BoundedSSYT.weight T ≠ BoundedSSYT.weight U → A T U = 0) :
    ∃ c : ℂ,
      A *ᵥ evalVector μ le_rfl ((1 : Matrix (Fin N) (Fin N) ℂ).submatrix id (Fin.castLE hμ)) =
        c • evalVector μ le_rfl ((1 : Matrix (Fin N) (Fin N) ℂ).submatrix id (Fin.castLE hμ)) := by
  set v := evalVector μ le_rfl ((1 : Matrix (Fin N) (Fin N) ℂ).submatrix id (Fin.castLE hμ))
  have hsupp {U U' : BoundedSSYT N μ} (hU : v U ≠ 0) (hU' : v U' ≠ 0) : U = U' :=
    Subtype.ext ((val_eq_highestWeight_of_evalVector_ne_zero μ hμ hU).trans
      (val_eq_highestWeight_of_evalVector_ne_zero μ hμ hU').symm)
  by_cases hv : ∃ U₀, v U₀ ≠ 0
  · obtain ⟨U₀, hU₀⟩ := hv
    refine ⟨A U₀ U₀, funext fun T => ?_⟩
    rw [mulVec, dotProduct, Finset.sum_eq_single U₀ (fun U _ hU => by
      rw [not_ne_iff.mp fun h => hU (hsupp h hU₀), mul_zero]) (by simp), Pi.smul_apply,
      smul_eq_mul]
    by_cases hT : T = U₀
    · rw [hT]
    -- The weight of `U₀` is that of the highest-weight tableau, which no other tableau has.
    have hw : BoundedSSYT.weight T ≠ BoundedSSYT.weight U₀ := fun hw => hT (Subtype.ext (by
      rw [val_eq_highestWeight_of_evalVector_ne_zero μ hμ hU₀]
      refine SemistandardYoungTableau.eq_highestWeight_of_content_eq_rowLen ?_
      rw [← BoundedSSYT.mapDomain_weight, hw, BoundedSSYT.mapDomain_weight,
        val_eq_highestWeight_of_evalVector_ne_zero μ hμ hU₀,
        SemistandardYoungTableau.content_highestWeight]))
    rw [hA T U₀ hw, zero_mul, not_ne_iff.mp fun h => hT (hsupp h hU₀), mul_zero]
  · simp only [ne_eq, not_exists, not_not] at hv
    exact ⟨0, by rw [show v = 0 from funext hv, mulVec_zero, smul_zero]⟩

/-- Every evaluation vector is a translate of the evaluation vector at the identity frame: the
matrix `y` is `z * y₀` for the square matrix `z` whose first columns are those of `y`. -/
private theorem exists_schurMatrix_mulVec_evalVector_submatrix_one (hμ : μ.colLen 0 ≤ N)
    (y : Matrix (Fin N) (Fin (μ.colLen 0)) ℂ) :
    ∃ z : Matrix (Fin N) (Fin N) ℂ,
      schurMatrix μ z *ᵥ
          evalVector μ le_rfl ((1 : Matrix (Fin N) (Fin N) ℂ).submatrix id (Fin.castLE hμ)) =
        evalVector μ le_rfl y := by
  refine ⟨of fun i (k : Fin N) => if h : (k : ℕ) < μ.colLen 0 then y i ⟨k, h⟩ else 0, ?_⟩
  rw [schurMatrix_mulVec_evalVector, ← submatrix_id_id (of _),
    ← submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.mul_one]
  congr 1
  ext i j
  simp

/-! ### Schur's lemma -/

/-- **Schur's lemma for the Schur matrices.** A complex matrix that commutes with the Schur
matrices `schurMatrix μ u` of all unitary `N × N` matrices `u` is a scalar. -/
theorem mem_range_scalar_of_commute_schurMatrix [DecidableEq (BoundedSSYT N μ)]
    {A : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) ℂ}
    (hA : ∀ u ∈ unitaryGroup (Fin N) ℂ, Commute A (schurMatrix μ u)) :
    A ∈ Set.range (scalar (BoundedSSYT N μ)) := by
  by_cases hμ : μ.colLen 0 ≤ N
  swap
  · have := BoundedSSYT.isEmpty_of_lt_colLen (n := N) (μ := μ) (not_le.mp hμ)
    exact ⟨0, Subsingleton.elim _ _⟩
  have hA' := commute_schurMatrix_of_forall_unitary μ hA
  obtain ⟨c, hc⟩ := exists_mulVec_evalVector_submatrix_one_eq_smul μ hμ
    fun T U => apply_eq_zero_of_weight_ne μ fun x => hA' (diagonal x)
  -- `A` multiplies every evaluation vector by `c`, and these span.
  have hev (y : Matrix (Fin N) (Fin (μ.colLen 0)) ℂ) :
      A *ᵥ evalVector μ le_rfl y = c • evalVector μ le_rfl y := by
    obtain ⟨z, hz⟩ := exists_schurMatrix_mulVec_evalVector_submatrix_one μ hμ y
    rw [← hz, mulVec_mulVec, (hA' z).eq, ← mulVec_mulVec, hc, mulVec_smul]
  have hspan := span_range_eval_bideterminant_eq_top (K := ℂ) (N := N) μ le_rfl
    (s := fun _ => Set.univ) (fun _ => Set.infinite_univ) one_ne_zero
  refine ⟨c, toLin'.injective (LinearMap.ext_on_range hspan fun x => ?_)⟩
  rw [toLin'_apply, toLin'_apply, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec,
    one_mulVec]
  -- The spanning vector at `x` is the evaluation vector of the matrix with entries `x`.
  have hx : evalVector μ le_rfl (of fun i j => x.val (i, j)) =
      fun T => eval x.val (bideterminant ℂ μ le_rfl (ssytFilling T)) := by
    funext T
    simp only [evalVector_apply, of_apply, Prod.mk.eta]
  rw [← hx]
  exact (hev _).symm

/-! ### Irreducibility -/

/-- The Schur matrices of the unitary matrices, as a representation of the unitary group `U(N)`
on `ℂ^{B(μ)}`, `B(μ)` the semistandard tableaux of shape `μ` in the letters `0, …, N - 1`. -/
def unitarySchurRep (N : ℕ) [DecidableEq (BoundedSSYT N μ)] :
    Representation ℂ (unitaryGroup (Fin N) ℂ) (BoundedSSYT N μ → ℂ) :=
  toLinAlgEquiv'.toAlgHom.toMonoidHom.comp
    ((schurMatrixHom μ).comp (unitaryGroup (Fin N) ℂ).subtype)

@[simp]
theorem unitarySchurRep_apply [DecidableEq (BoundedSSYT N μ)] (u : unitaryGroup (Fin N) ℂ)
    (v : BoundedSSYT N μ → ℂ) :
    unitarySchurRep μ N u v = schurMatrix μ (u : Matrix (Fin N) (Fin N) ℂ) *ᵥ v := by
  simp [unitarySchurRep]

/-- **Irreducibility.** For a Young diagram `μ` with at most `N` rows, the representation of the
unitary group `U(N)` by the Schur matrices is irreducible. -/
theorem isIrreducible_unitarySchurRep [DecidableEq (BoundedSSYT N μ)] (hμ : μ.colLen 0 ≤ N) :
    (unitarySchurRep μ N).IsIrreducible := by
  set ρ := unitarySchurRep μ N
  have : ρ.IsSemisimpleRepresentation := by
    refine ρ.isSemisimpleRepresentation_of_continuous fun f v => ?_
    simp only [ρ, unitarySchurRep_apply]
    exact f.continuous_of_finiteDimensional.comp (Continuous.matrix_mulVec
      ((continuous_schurMatrix μ).comp continuous_subtypeVal) continuous_const)
  -- The highest-weight tableau, so that `ℂ^{B(μ)}` is nonzero.
  have : Nonempty (BoundedSSYT N μ) := ⟨⟨SemistandardYoungTableau.highestWeight μ,
    fun i j hij => by
      simp only [SemistandardYoungTableau.highestWeight_apply, hij, ↓reduceIte]
      exact (YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le j)
        hij)).trans_le hμ⟩⟩
  have h1 : (1 : Representation.IntertwiningMap ρ ρ) ≠ 0 := by
    obtain ⟨v, hv⟩ := exists_ne (0 : BoundedSSYT N μ → ℂ)
    exact fun h => hv (by
      simpa using congrArg (fun f : Representation.IntertwiningMap ρ ρ => f v) h)
  refine Representation.isIrreducible_of_finrank_intertwiningMap_self_eq_one
    ((finrank_eq_one_iff_of_ne_zero' 1 h1).mpr fun f => ?_)
  -- The matrix of an intertwiner commutes with the Schur matrices of the unitary matrices.
  obtain ⟨c, hc⟩ := mem_range_scalar_of_commute_schurMatrix μ
    (A := LinearMap.toMatrix' f.toLinearMap) fun u hu => by
      have hρ : ρ ⟨u, hu⟩ = toLin' (schurMatrix μ u) :=
        LinearMap.ext fun v => by simp [ρ, toLin'_apply]
      have h := congrArg LinearMap.toMatrix' (f.isIntertwining' ⟨u, hu⟩)
      rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, hρ, LinearMap.toMatrix'_toLin']
        at h
  refine ⟨c, Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_)⟩
  have h := congrArg (fun M => M *ᵥ v) hc
  simp only [scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec,
    LinearMap.toMatrix'_mulVec] at h
  simpa using h

/-- **The unitary translates of a nonzero vector span.** For a nonzero `v ∈ ℂ^{B(μ)}`, the vectors
`schurMatrix μ u *ᵥ v`, `u` unitary, span `ℂ^{B(μ)}`. (A nonzero vector exists only when `μ` has
at most `N` rows.) -/
theorem span_range_schurMatrix_mulVec_eq_top {v : BoundedSSYT N μ → ℂ} (hv : v ≠ 0) :
    Submodule.span ℂ (Set.range fun u : unitaryGroup (Fin N) ℂ =>
      schurMatrix μ (u : Matrix (Fin N) (Fin N) ℂ) *ᵥ v) = ⊤ := by
  classical
  -- A shape with more than `N` rows has no tableau, and then there is no nonzero vector.
  have hμ : μ.colLen 0 ≤ N := by
    by_contra! hμ
    have := BoundedSSYT.isEmpty_of_lt_colLen (n := N) (μ := μ) hμ
    exact hv (Subsingleton.elim _ _)
  have := isIrreducible_unitarySchurRep μ hμ
  have hσ : Representation.cyclicSubrepresentation (unitarySchurRep μ N) v ≠ ⊥ := fun h => hv (by
    simpa [h] using Representation.mem_cyclicSubrepresentation_self (ρ := unitarySchurRep μ N) v)
  have h := congrArg Subrepresentation.toSubmodule ((eq_bot_or_eq_top _).resolve_left hσ)
  rw [Representation.toSubmodule_cyclicSubrepresentation] at h
  simpa using h

end TauCeti.DualWeylModule
