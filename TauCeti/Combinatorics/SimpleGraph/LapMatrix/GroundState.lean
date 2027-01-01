/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Generalized
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Multiplicity
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# The ground state of a generalized Laplacian

Let `M` be a generalized Laplacian of a finite simple graph `G`
(`SimpleGraph.IsGeneralizedLaplacian`), for instance the Laplacian or the negated adjacency matrix.
If `G` is connected, then the least eigenvalue of `M` is simple and has an eigenvector with strictly
positive entries, the *ground state* of `M`
(`SimpleGraph.IsGeneralizedLaplacian.exists_isLeast_range_eigenvalues`). Conversely, on a connected
graph a nonzero eigenvector of `M` with nonnegative entries is strictly positive and belongs to the
least eigenvalue.

For a real number `c` larger than every diagonal entry of `M` the matrix `c - M` is nonnegative and,
if `G` is preconnected, irreducible. It has the eigenvectors of `M`, with the eigenvalue `c - θ` in
place of `θ`, so these statements are the Perron–Frobenius theorem for `c - M`. That the eigenvalue
of a positive eigenvector is the least one needs no connectedness.

In particular the kernel of a positive semidefinite generalized Laplacian of a connected graph has
dimension at most one.

## Main results

* `SimpleGraph.IsGeneralizedLaplacian.isIrreducible_smul_one_sub`: `c - M` is irreducible.
* `SimpleGraph.IsGeneralizedLaplacian.pos_of_mulVec_eq_smul`: on a preconnected graph, a nonzero
  eigenvector with nonnegative entries has positive entries.
* `SimpleGraph.IsGeneralizedLaplacian.exists_pos_mulVec_eq_smul`: on a nonempty preconnected
  graph there is an eigenvector with positive entries.
* `SimpleGraph.IsGeneralizedLaplacian.exists_eq_smul_of_mulVec_eq_smul`: on a preconnected graph,
  the eigenvectors for the eigenvalue of a positive eigenvector are its multiples.
* `SimpleGraph.IsGeneralizedLaplacian.isLeast_range_eigenvalues`: on a nonempty vertex type, the
  eigenvalue of a positive eigenvector is the least eigenvalue.
* `SimpleGraph.IsGeneralizedLaplacian.card_eigenvalues_eq_one`: on a connected graph, the
  eigenvalue of a positive eigenvector has multiplicity one.
* `SimpleGraph.IsGeneralizedLaplacian.exists_isLeast_range_eigenvalues`: on a connected graph the
  least eigenvalue has multiplicity one and an eigenvector with positive entries.
* `SimpleGraph.IsGeneralizedLaplacian.card_le_rank_add_one`: a positive semidefinite generalized
  Laplacian of a preconnected graph has corank at most one.

## References

* K. Naderi and K. Pankrashkin, *Introduction to Spectral Graph Theory*, Compact Textbooks in
  Mathematics, Birkhäuser, 2025, Proposition 3.3.2.
-/

public section

open Finset Matrix

namespace SimpleGraph.IsGeneralizedLaplacian

variable {V : Type*} {G : SimpleGraph V} {M : Matrix V V ℝ} {θ : ℝ} {ψ f : V → ℝ}

/-- If `M` is a generalized Laplacian of a preconnected graph and the real number `c` is larger than
every diagonal entry of `M`, then `c - M` is an irreducible nonnegative matrix. -/
theorem isIrreducible_smul_one_sub [DecidableEq V] (hM : G.IsGeneralizedLaplacian M)
    (hG : G.Preconnected) {c : ℝ} (hc : ∀ x, M x x < c) : (c • 1 - M).IsIrreducible := by
  have hpos {x y : V} (h : G.Adj x y ∨ x = y) : 0 < (c • 1 - M) x y := by
    rcases h with h | rfl
    · simpa [one_apply_ne h.ne] using hM.neg_of_adj h
    · simpa using hc x
  refine (isIrreducible_iff_forall_transGen fun x y ↦ ?_).2 fun x y ↦ ?_
  · by_cases h : G.Adj x y ∨ x = y
    · exact (hpos h).le
    · rw [not_or] at h
      simp [one_apply_ne h.2, hM.eq_zero_of_not_adj h.2 h.1]
  · rcases Relation.reflTransGen_iff_eq_or_transGen.1
      ((reachable_iff_reflTransGen x y).1 (hG x y)) with rfl | h
    · exact .single (hpos (.inr rfl))
    · exact Relation.TransGen.mono (fun _ _ h ↦ hpos (.inl h)) _ _ h

variable [Fintype V]

/-- For a generalized Laplacian `M` of a preconnected graph there are an irreducible matrix `A` and
a real number `c` such that the eigenvectors of `M` for `θ` are those of `A` for `c - θ`. -/
private theorem exists_isIrreducible_forall_mulVec_eq_smul_iff (hM : G.IsGeneralizedLaplacian M)
    (hG : G.Preconnected) : ∃ (A : Matrix V V ℝ) (c : ℝ), A.IsIrreducible ∧
      ∀ (θ : ℝ) (f : V → ℝ), A *ᵥ f = (c - θ) • f ↔ M *ᵥ f = θ • f := by
  classical
  obtain ⟨b, hb⟩ := Finite.bddAbove_range fun x ↦ M x x
  refine ⟨(b + 1) • 1 - M, b + 1, hM.isIrreducible_smul_one_sub hG fun x ↦
    (hb (Set.mem_range_self x)).trans_lt (lt_add_one b), fun θ f ↦ ?_⟩
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_smul, sub_right_inj]

/-- **Nonnegative eigenvectors are positive.** On a preconnected graph, a nonzero eigenvector of a
generalized Laplacian with nonnegative entries has strictly positive entries. -/
theorem pos_of_mulVec_eq_smul (hM : G.IsGeneralizedLaplacian M) (hG : G.Preconnected)
    (hψ : 0 ≤ ψ) (hψ0 : ψ ≠ 0) (h : M *ᵥ ψ = θ • ψ) (x : V) : 0 < ψ x := by
  obtain ⟨A, c, hA, hiff⟩ := hM.exists_isIrreducible_forall_mulVec_eq_smul_iff hG
  exact hA.pos_of_mulVec_eq_smul hψ hψ0 ((hiff θ ψ).2 h) x

/-- **Existence of a ground state.** A generalized Laplacian of a nonempty finite preconnected graph
has an eigenvector with strictly positive entries. The statement does not assume that the graph is
nonempty: on the empty vertex type the zero vector, which is not an eigenvector, satisfies the
equation and the positivity condition vacuously. -/
theorem exists_pos_mulVec_eq_smul (hM : G.IsGeneralizedLaplacian M) (hG : G.Preconnected) :
    ∃ θ : ℝ, ∃ ψ : V → ℝ, (∀ x, 0 < ψ x) ∧ M *ᵥ ψ = θ • ψ := by
  obtain ⟨A, c, hA, hiff⟩ := hM.exists_isIrreducible_forall_mulVec_eq_smul_iff hG
  obtain ⟨r, -, ψ, hψ, h⟩ := hA.exists_mulVec_eq_smul
  exact ⟨c - r, ψ, hψ, (hiff _ ψ).1 (by rwa [sub_sub_cancel])⟩

/-- **Uniqueness of the ground state.** On a preconnected graph, if a generalized Laplacian has an
eigenvector `ψ` for `θ` with strictly positive entries, then every vector `f` with `M f = θ f` is a
multiple of `ψ`. -/
theorem exists_eq_smul_of_mulVec_eq_smul (hM : G.IsGeneralizedLaplacian M) (hG : G.Preconnected)
    (hψ : ∀ x, 0 < ψ x) (h : M *ᵥ ψ = θ • ψ) (hf : M *ᵥ f = θ • f) : ∃ a : ℝ, f = a • ψ := by
  obtain ⟨A, c, hA, hiff⟩ := hM.exists_isIrreducible_forall_mulVec_eq_smul_iff hG
  exact hA.exists_eq_smul_of_mulVec_eq_smul hψ ((hiff θ ψ).2 h) ((hiff θ f).2 hf)

variable [DecidableEq V]

/-- **The eigenvalue of a positive eigenvector is the least one.** If a generalized Laplacian of a
graph on a nonempty vertex type has an eigenvector for `θ` with strictly positive entries, then `θ`
is its least eigenvalue. The graph need not be connected. -/
theorem isLeast_range_eigenvalues [Nonempty V] (hM : G.IsGeneralizedLaplacian M)
    (hψ : ∀ x, 0 < ψ x) (h : M *ᵥ ψ = θ • ψ) :
    IsLeast (Set.range hM.isHermitian.eigenvalues) θ := by
  constructor
  · rw [← hM.isHermitian.spectrum_real_eq_range_eigenvalues]
    refine mem_spectrum_iff_exists_mulVec_eq_smul.2 ⟨ψ, fun h0 ↦ ?_, h⟩
    exact (hψ (Classical.arbitrary V)).ne' (congrFun h0 _)
  · -- The off-diagonal entries of `-M` are nonnegative, so `M - θ` is positive semidefinite.
    have hpsd : (M - θ • 1).PosSemidef := by
      have hoff (x y : V) (hxy : x ≠ y) : 0 ≤ (-M) x y := by
        by_cases hadj : G.Adj x y
        · simpa using (hM.neg_of_adj hadj).le
        · simp [hM.eq_zero_of_not_adj hxy hadj]
      have h' := hM.isSymm.neg.posSemidef_smul_one_sub_of_pos_eigenvector hoff (a := -θ) hψ
        (by rw [neg_mulVec, h, neg_smul])
      rwa [neg_smul, sub_neg_eq_add, neg_add_eq_sub] at h'
    rintro _ ⟨i, rfl⟩
    rw [← hM.isHermitian.eigenvalues₀_equivOfCardEq_symm]
    exact (hM.isHermitian.posSemidef_sub_smul_one_iff θ).1 hpsd _

/-- **The least eigenvalue is simple.** On a connected graph, if a generalized Laplacian has an
eigenvector for `θ` with strictly positive entries, then `θ` has multiplicity one as an eigenvalue.
-/
theorem card_eigenvalues_eq_one (hM : G.IsGeneralizedLaplacian M) (hG : G.Connected)
    (hψ : ∀ x, 0 < ψ x) (h : M *ᵥ ψ = θ • ψ) :
    #{i | hM.isHermitian.eigenvalues i = θ} = 1 := by
  have hψ0 : ψ ≠ 0 := fun h0 ↦ by
    obtain ⟨x⟩ := hG.nonempty
    exact (hψ x).ne' (congrFun h0 x)
  have hspan : Module.End.eigenspace M.mulVecLin θ = Submodule.span ℝ {ψ} := by
    ext f
    rw [Module.End.mem_eigenspace_iff, mulVecLin_apply, Submodule.mem_span_singleton]
    constructor
    · intro hf
      obtain ⟨a, rfl⟩ := hM.exists_eq_smul_of_mulVec_eq_smul hG.preconnected hψ h hf
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      rw [mulVec_smul, h, smul_comm]
  rw [← Fintype.card_subtype, hM.isHermitian.card_eigenvalues_eq_card_eigenvalues₀ (· = θ),
    hM.isHermitian.card_filter_eigenvalues₀_eq]
  exact (congrArg (fun W : Submodule ℝ (V → ℝ) ↦ Module.finrank ℝ W) hspan).trans
    (finrank_span_singleton hψ0)

/-- **The ground state of a generalized Laplacian.** The least eigenvalue of a generalized Laplacian
of a finite connected graph has multiplicity one, and it has an eigenvector with strictly positive
entries. -/
theorem exists_isLeast_range_eigenvalues (hM : G.IsGeneralizedLaplacian M) (hG : G.Connected) :
    ∃ θ : ℝ, IsLeast (Set.range hM.isHermitian.eigenvalues) θ ∧
      #{i | hM.isHermitian.eigenvalues i = θ} = 1 ∧
      ∃ ψ : V → ℝ, (∀ x, 0 < ψ x) ∧ M *ᵥ ψ = θ • ψ := by
  have := hG.nonempty
  obtain ⟨θ, ψ, hψ, h⟩ := hM.exists_pos_mulVec_eq_smul hG.preconnected
  exact ⟨θ, hM.isLeast_range_eigenvalues hψ h, hM.card_eigenvalues_eq_one hG hψ h, ψ, hψ, h⟩

omit [DecidableEq V] in
/-- **Corank at most one.** A positive semidefinite generalized Laplacian of a preconnected graph
has corank at most one. -/
theorem card_le_rank_add_one (hM : G.IsGeneralizedLaplacian M) (hG : G.Preconnected)
    (hpsd : M.PosSemidef) : Fintype.card V ≤ M.rank + 1 := by
  classical
  cases isEmpty_or_nonempty V with
  | inl _ => simp
  | inr _ =>
    obtain ⟨θ, hθ, hcard, -⟩ := hM.exists_isLeast_range_eigenvalues ⟨hG⟩
    -- An eigenvalue `0` is the least one, so its multiplicity is at most one.
    have hle : #{i | hM.isHermitian.eigenvalues i = 0} ≤ 1 := by
      rw [← hcard]
      refine card_le_card fun i hi ↦ ?_
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      obtain ⟨j, hj⟩ := hθ.1
      exact le_antisymm (hi.trans_le (hj ▸ hpsd.eigenvalues_nonneg j))
        (hθ.2 (Set.mem_range_self i))
    have h := hM.isHermitian.card_eigenvalues₀_eq_zero_add_rank
    rw [← hM.isHermitian.card_eigenvalues_eq_card_eigenvalues₀ (· = 0), Fintype.card_subtype] at h
    omega

end SimpleGraph.IsGeneralizedLaplacian
