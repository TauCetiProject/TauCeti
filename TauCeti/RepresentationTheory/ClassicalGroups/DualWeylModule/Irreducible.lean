/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Unitary
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.PolynomialFunctions.Unitary
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Evaluation
import TauCeti.RepresentationTheory.Compact.Semisimple
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Schur's lemma and irreducibility for the Schur matrices

Let `μ` be a Young diagram and `B(μ)` the semistandard tableaux of shape `μ` in the letters
`0, …, N - 1`. This file shows that the matrices commuting with the Schur matrices
`TauCeti.DualWeylModule.schurMatrix μ g` are the scalars, and that already the unitary group `U(N)`
acts irreducibly on `ℂ^{B(μ)}` when `μ` has at most `N` rows.

* **Schur's lemma.** Over an infinite field, a matrix that commutes with the Schur matrix of every
  `N × N` matrix is a scalar (`TauCeti.DualWeylModule.mem_range_scalar_of_commute_schurMatrix`).
  Over `ℂ` it suffices that it commutes with the Schur matrices of the unitary matrices
  (`TauCeti.DualWeylModule.mem_range_scalar_of_commute_schurMatrix_on_unitaryGroup`), the form
  from which Schur orthogonality on `U(N)` follows.
* **Irreducibility.** The representation `TauCeti.DualWeylModule.unitarySchurRep μ N` of `U(N)` is
  irreducible (`TauCeti.DualWeylModule.isIrreducible_unitarySchurRep`). In the form used by
  polarisation arguments, the unitary translates `schurMatrix μ u *ᵥ v` of a nonzero vector `v`
  span `ℂ^{B(μ)}` (`TauCeti.DualWeylModule.span_range_schurMatrix_mulVec_unitaryGroup_eq_top`).

Schur's lemma is the highest weight argument. A matrix `A` commuting with the Schur matrices has no
entries between tableaux of different weights
(`TauCeti.DualWeylModule.apply_eq_zero_of_commute_schurMatrix_diagonal`). The evaluation vector at
the identity frame is the basis vector at the highest-weight tableau
(`TauCeti.DualWeylModule.evalVector_submatrix_one`), the only tableau of its weight, so `A`
multiplies it by a scalar `c`. Every evaluation vector is one of its translates
(`TauCeti.DualWeylModule.schurMatrix_mulVec_evalVector_submatrix_one`), and the evaluation vectors
span (`TauCeti.DualWeylModule.span_range_eval_bideterminant_eq_top`), so `A` is `c`. Over `ℂ` the
entries of `A * S(g) - S(g) * A` are polynomials in `g` vanishing on the Zariski dense subset
`U(N)` (`MvPolynomial.eq_of_eval_eq_on_unitaryGroup`), which gives
`TauCeti.DualWeylModule.commute_schurMatrix_of_forall_unitary`.

For irreducibility, the orbit maps are continuous
(`TauCeti.DualWeylModule.continuous_unitarySchurRep_apply`), so the representation is semisimple
by Haar averaging (`Representation.isSemisimpleRepresentation_of_continuous`), and a semisimple
representation whose self-intertwiners form a one-dimensional space is irreducible
(`Representation.isIrreducible_of_finrank_intertwiningMap_self_eq_one`).

## Main results

* `TauCeti.DualWeylModule.mem_range_scalar_of_commute_schurMatrix`: **Schur's lemma** over an
  infinite field.
* `TauCeti.DualWeylModule.commute_schurMatrix_of_forall_unitary`: a complex matrix commuting with
  the Schur matrices of the unitary matrices commutes with all Schur matrices.
* `TauCeti.DualWeylModule.mem_range_scalar_of_commute_schurMatrix_on_unitaryGroup`: **Schur's
  lemma** for the unitary group.
* `TauCeti.DualWeylModule.isIrreducible_unitarySchurRep`: **irreducibility** under `U(N)`.
* `TauCeti.DualWeylModule.span_range_schurMatrix_mulVec_unitaryGroup_eq_top`: the unitary
  translates of a nonzero vector span.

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

/-! ### Schur's lemma over an infinite field -/

/-- A scalar matrix acts on vectors by multiplication by the scalar. -/
private theorem scalar_mulVec {n K : Type*} [Fintype n] [DecidableEq n] [CommSemiring K] (c : K)
    (v : n → K) : scalar n c *ᵥ v = c • v := by
  rw [scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec]

/-- The highest-weight tableau is the only tableau of its weight. -/
private theorem eq_highestWeight_of_weight_eq (hμ : μ.colLen 0 ≤ N) {T : BoundedSSYT N μ}
    (h : BoundedSSYT.weight T = BoundedSSYT.weight (BoundedSSYT.highestWeight hμ)) :
    T = BoundedSSYT.highestWeight hμ := by
  refine Subtype.ext ((SemistandardYoungTableau.eq_highestWeight_of_content_eq_rowLen ?_).trans
    (BoundedSSYT.val_highestWeight hμ).symm)
  rw [← BoundedSSYT.mapDomain_weight, h, BoundedSSYT.mapDomain_weight,
    BoundedSSYT.val_highestWeight, SemistandardYoungTableau.content_highestWeight]

/-- **Schur's lemma for the Schur matrices.** Over an infinite field `K`, a matrix that commutes
with the Schur matrix `schurMatrix μ g` of every `N × N` matrix `g` is a scalar. -/
theorem mem_range_scalar_of_commute_schurMatrix {K : Type*} [Field K] [Infinite K]
    [DecidableEq (BoundedSSYT N μ)] {A : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) K}
    (hA : ∀ g : Matrix (Fin N) (Fin N) K, Commute A (schurMatrix μ g)) :
    A ∈ Set.range (scalar (BoundedSSYT N μ)) := by
  by_cases hμ : μ.colLen 0 ≤ N
  swap
  · have := BoundedSSYT.isEmpty_of_lt_colLen (n := N) (μ := μ) (not_le.mp hμ)
    exact ⟨0, Subsingleton.elim _ _⟩
  set U₀ := BoundedSSYT.highestWeight (n := N) hμ
  -- `A` multiplies the basis vector at `U₀` by `A U₀ U₀`, since `U₀` is the only tableau of its
  -- weight.
  have h₀ : A *ᵥ Pi.single U₀ 1 = A U₀ U₀ • Pi.single U₀ 1 := by
    rw [mulVec_single, MulOpposite.op_one, one_smul]
    funext T
    by_cases hT : T = U₀
    · simp [hT]
    have hw : BoundedSSYT.weight T ≠ BoundedSSYT.weight U₀ :=
      fun hw => hT (eq_highestWeight_of_weight_eq μ hμ hw)
    simp [hT, apply_eq_zero_of_commute_schurMatrix_diagonal μ (fun x => hA (diagonal x)) hw]
  -- That basis vector is the evaluation vector at the identity frame, and every evaluation vector
  -- is one of its translates, so `A` multiplies every evaluation vector by `A U₀ U₀`.
  have hev (y : Matrix (Fin N) (Fin (μ.colLen 0)) K) :
      A *ᵥ evalVector μ le_rfl y = A U₀ U₀ • evalVector μ le_rfl y := by
    rw [← schurMatrix_mulVec_evalVector_submatrix_one μ hμ y, evalVector_submatrix_one,
      mulVec_mulVec, (hA _).eq, ← mulVec_mulVec, h₀, mulVec_smul]
  -- The evaluation vectors span.
  have hspan := span_range_eval_bideterminant_eq_top (K := K) (N := N) μ le_rfl
    (s := fun _ => Set.univ) (fun _ => Set.infinite_univ) one_ne_zero
  refine ⟨A U₀ U₀, toLin'.injective (LinearMap.ext_on_range hspan fun x => ?_)⟩
  rw [toLin'_apply, toLin'_apply, scalar_mulVec]
  -- The spanning vector at `x` is the evaluation vector of the matrix with entries `x`.
  have hx : evalVector μ le_rfl (of fun i j => x.val (i, j)) =
      fun T => eval x.val (bideterminant K μ le_rfl (ssytFilling T)) := by
    funext T
    simp only [evalVector_apply, of_apply, Prod.mk.eta]
  rw [← hx]
  exact (hev _).symm

/-! ### The unitary group -/

/-- **The unitarian trick for Schur matrices.** A complex matrix that commutes with the Schur
matrices of all unitary matrices commutes with the Schur matrix of every complex matrix, singular
matrices included. -/
theorem commute_schurMatrix_of_forall_unitary
    {A : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) ℂ}
    (hA : ∀ u ∈ unitaryGroup (Fin N) ℂ, Commute A (schurMatrix μ u))
    (g : Matrix (Fin N) (Fin N) ℂ) : Commute A (schurMatrix μ g) := by
  -- The generic Schur matrix, over the polynomials in the entries of an `N × N` matrix.
  set S := schurMatrix μ (mvPolynomialX (Fin N) (Fin N) ℂ)
  have hS (z : Matrix (Fin N) (Fin N) ℂ) :
      S.map (eval fun p : Fin N × Fin N => z p.1 p.2) = schurMatrix μ z := by
    rw [← schurMatrix_map, ← RingHom.mapMatrix_apply, mvPolynomialX_mapMatrix_eval]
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
  -- The entries of `A * S - S * A` vanish on the unitary group, which is Zariski dense, hence
  -- everywhere.
  have key : A.map C * S = S * A.map C := by
    refine Matrix.ext fun T U => ?_
    refine eq_of_eval_eq_on_unitaryGroup (ι := Fin N) fun u hu => ?_
    simpa only [Matrix.map_apply] using
      congrArg (fun M => M T U) ((hL u).trans ((hA u hu).eq.trans (hR u).symm))
  rw [commute_iff_eq, ← hL g, key, hR g]

/-- **Schur's lemma for the Schur matrices of the unitary group.** A complex matrix that commutes
with the Schur matrices `schurMatrix μ u` of all unitary `N × N` matrices `u` is a scalar. -/
theorem mem_range_scalar_of_commute_schurMatrix_on_unitaryGroup [DecidableEq (BoundedSSYT N μ)]
    {A : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) ℂ}
    (hA : ∀ u ∈ unitaryGroup (Fin N) ℂ, Commute A (schurMatrix μ u)) :
    A ∈ Set.range (scalar (BoundedSSYT N μ)) :=
  mem_range_scalar_of_commute_schurMatrix μ (commute_schurMatrix_of_forall_unitary μ hA)

/-! ### Irreducibility -/

/-- **Irreducibility.** For a Young diagram `μ` with at most `N` rows, the representation of the
unitary group `U(N)` by the Schur matrices is irreducible. -/
theorem isIrreducible_unitarySchurRep [DecidableEq (BoundedSSYT N μ)] (hμ : μ.colLen 0 ≤ N) :
    (unitarySchurRep μ N).IsIrreducible := by
  have : (unitarySchurRep μ N).IsSemisimpleRepresentation :=
    (unitarySchurRep μ N).isSemisimpleRepresentation_of_continuous fun f v =>
      f.continuous_of_finiteDimensional.comp (continuous_unitarySchurRep_apply μ v)
  -- The highest-weight tableau, so that `ℂ^{B(μ)}` is nonzero.
  have : Nonempty (BoundedSSYT N μ) := ⟨BoundedSSYT.highestWeight hμ⟩
  have h1 :
      (1 : Representation.IntertwiningMap (unitarySchurRep μ N) (unitarySchurRep μ N)) ≠ 0 := by
    obtain ⟨v, hv⟩ := exists_ne (0 : BoundedSSYT N μ → ℂ)
    exact fun h => hv (by simpa using DFunLike.congr_fun h v)
  refine Representation.isIrreducible_of_finrank_intertwiningMap_self_eq_one
    ((finrank_eq_one_iff_of_ne_zero' 1 h1).mpr fun f => ?_)
  -- The matrix of an intertwiner commutes with the Schur matrices of the unitary matrices.
  obtain ⟨c, hc⟩ := mem_range_scalar_of_commute_schurMatrix_on_unitaryGroup μ
    (A := LinearMap.toMatrix' f.toLinearMap) fun u hu => by
      have h := congrArg LinearMap.toMatrix' (f.isIntertwining' ⟨u, hu⟩)
      rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, unitarySchurRep_apply,
        LinearMap.toMatrix'_toLin'] at h
      exact (commute_iff_eq _ _).mpr h
  refine ⟨c, Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_)⟩
  have h := congrArg (fun M => M *ᵥ v) hc
  simp only [scalar_mulVec, LinearMap.toMatrix'_mulVec] at h
  simpa using h

/-- **The unitary translates of a nonzero vector span.** For a nonzero `v ∈ ℂ^{B(μ)}`, the vectors
`schurMatrix μ u *ᵥ v`, `u` unitary, span `ℂ^{B(μ)}`. (A nonzero vector exists only when `μ` has
at most `N` rows.) -/
theorem span_range_schurMatrix_mulVec_unitaryGroup_eq_top {v : BoundedSSYT N μ → ℂ} (hv : v ≠ 0) :
    Submodule.span ℂ (Set.range fun u : unitaryGroup (Fin N) ℂ =>
      schurMatrix μ (u : Matrix (Fin N) (Fin N) ℂ) *ᵥ v) = ⊤ := by
  classical
  -- A shape with more than `N` rows has no tableau, and then there is no nonzero vector.
  have hμ : μ.colLen 0 ≤ N := by
    by_contra! hμ
    have := BoundedSSYT.isEmpty_of_lt_colLen (n := N) (μ := μ) hμ
    exact hv (Subsingleton.elim _ _)
  have := isIrreducible_unitarySchurRep μ hμ
  simpa using Representation.IsIrreducible.span_range_apply_eq_top (ρ := unitarySchurRep μ N) hv

end TauCeti.DualWeylModule
