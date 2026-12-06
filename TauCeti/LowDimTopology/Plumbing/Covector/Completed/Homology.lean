/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Plumbing.Covector.Completed.Grading

/-!
# Completed lattice homology from the finitely supported complex

Let `P` be a negative-definite plumbing graph. The lattice complex on characteristic covectors has
two carriers: the finitely supported chains over `𝔽₂[U]`
(`TauCeti.PlumbingGraph.covectorDifferential`) and the completed chains over `𝔽₂⟦U⟧`, arbitrary
functions on the generators (`TauCeti.PlumbingGraph.completedCovectorDifferential`). The
coefficient change between them (`TauCeti.PlumbingGraph.covectorChainToCompleted`) is an injective
chain map but not onto, so the completed homology is not the base change of the finitely supported
one. This file shows how the completed homology is nevertheless computed from the finitely
supported complex, degree by degree in the absolute grading
`gr(U ^ j [K, E]) = 2 g(K, E) + |E| + (K² + |V|) / 4 - 2 j`.

The input is a finiteness theorem: on a negative-definite plumbing only finitely many monomials
`U ^ j [K, E]` have grading at least `p`
(`TauCeti.PlumbingGraph.IsNegativeDefinite.finite_setOfPred_le_covectorGrading`), since
`2 g(K, E) ≤ 0`, `|E| ≤ |V|` and the squares `K² ≤ 0` of the characteristic covectors tend to
`-∞`. Consequently:

* **The graded pieces are finite-dimensional.** The homogeneous finitely supported chains of each
  grading form a finite-dimensional `𝔽₂`-vector space
  (`TauCeti.PlumbingGraph.IsNegativeDefinite.finite_covectorChainGrading_piece`).
* **Homogeneous completed chains are finitely supported.** A completed chain of a single grading
  has only finitely many nonzero terms `U ^ j [K, E]`, so it is the image of a homogeneous finitely
  supported chain (`exists_mem_covectorChainGrading_piece_covectorChainToCompleted_eq` in the
  namespace `TauCeti.PlumbingGraph.IsNegativeDefinite`). Taking homogeneous components commutes
  with the coefficient change
  (`TauCeti.PlumbingGraph.covectorChainToCompleted_decompose`).
* **The coefficient change is injective on homology.** A finitely supported chain is a boundary
  exactly when its image is a completed boundary
  (`TauCeti.PlumbingGraph.IsNegativeDefinite.covectorChainToCompleted_mem_range_iff`).
* **Completed cycles and boundaries are products.** A completed chain is a cycle exactly when each
  of its homogeneous components is the image of a finitely supported cycle
  (`mem_ker_completedCovectorDifferential_iff_forall_exists`), and a boundary exactly when each
  component of grading `p` is the image of the boundary of a finitely supported chain of grading
  `p + 1` (`mem_range_completedCovectorDifferential_iff_forall_exists`), both in the namespace
  `TauCeti.PlumbingGraph.IsNegativeDefinite`.

Together with the decomposition of completed chains as the product of their homogeneous pieces
(`TauCeti.completedMonomialEquivPi`), this identifies the completed lattice homology with the
product over all gradings `p` of the degree-`p` homology of the finitely supported complex, each a
finite-dimensional `𝔽₂`-vector space. It is a statement about these carriers, proved from the
finiteness of the graded pieces; no equality of the completion of the homology with the homology of
the completion is assumed.

## Main results

* `TauCeti.PlumbingGraph.IsNegativeDefinite.finite_covectorChainGrading_piece`: the graded pieces
  of the finitely supported complex are finite-dimensional over `𝔽₂`.
* `exists_mem_covectorChainGrading_piece_covectorChainToCompleted_eq`, in the namespace
  `TauCeti.PlumbingGraph.IsNegativeDefinite`: homogeneous completed chains are images of
  homogeneous finitely supported chains.
* `TauCeti.PlumbingGraph.covectorChainToCompleted_decompose`: homogeneous components commute with
  the coefficient change.
* `TauCeti.PlumbingGraph.IsNegativeDefinite.covectorChainToCompleted_mem_range_iff`: the
  coefficient change detects boundaries.
* `mem_ker_completedCovectorDifferential_iff_forall_exists` and
  `mem_range_completedCovectorDifferential_iff_forall_exists`, in the namespace
  `TauCeti.PlumbingGraph.IsNegativeDefinite`: completed cycles and boundaries are the products of
  the finitely supported ones, degree by degree.

## References

* I. Zemke, *The equivalence of lattice and Heegaard Floer homology*,
  [arXiv:2111.14962](https://arxiv.org/abs/2111.14962), §2.3 (the complex on the generators
  `[K, E]` over `𝔽⟦U⟧`, as a direct product over the generators, and its grading).
-/

public section

namespace TauCeti

namespace PlumbingGraph

variable {V : Type*} [DecidableEq V] [Fintype V] {P : PlumbingGraph V}

/-! ### Finite graded pieces -/

/-- On a negative-definite plumbing only finitely many monomials `U ^ j [K, E]` have a given
absolute grading. -/
private theorem IsNegativeDefinite.finite_setOfPred_covectorGrading_eq (h : P.IsNegativeDefinite)
    (p : ℚ) : {Cj : P.CovectorCube × ℕ | P.covectorGrading Cj.1 Cj.2 = p}.Finite :=
  (h.finite_setOfPred_le_covectorGrading p).subset fun _ hCj => hCj.symm.le

/-- **The graded pieces are finite-dimensional.** On a negative-definite plumbing, the homogeneous
finitely supported chains of each absolute grading form a finite-dimensional `𝔽₂`-vector space. -/
theorem IsNegativeDefinite.finite_covectorChainGrading_piece (h : P.IsNegativeDefinite) (p : ℚ) :
    Module.Finite (ZMod 2) (P.covectorChainGrading.piece p) := by
  rw [covectorChainGrading_def, monomialGrading_piece]
  exact finite_monomialGradedPiece (h.finite_setOfPred_covectorGrading_eq p)

/-! ### Homogeneous completed chains are finitely supported -/

omit [DecidableEq V] [Fintype V] in
/-- The coefficient change reads the coefficients of a finitely supported chain as power series. -/
private theorem covectorChainToCompleted_eq_coe (x : P.CovectorChain) :
    P.covectorChainToCompleted x = fun C => (x C : PowerSeries (ZMod 2)) :=
  funext (P.covectorChainToCompleted_apply x)

/-- **Homogeneous completed chains are finitely supported.** On a negative-definite plumbing,
every homogeneous completed chain of grading `p` is the image of a homogeneous finitely supported
chain of grading `p`. -/
theorem IsNegativeDefinite.exists_mem_covectorChainGrading_piece_covectorChainToCompleted_eq
    (h : P.IsNegativeDefinite) {p : ℚ} {c : P.CompletedCovectorChain}
    (hc : c ∈ completedMonomialGradedPiece (ZMod 2) P.covectorGrading p) :
    ∃ x ∈ P.covectorChainGrading.piece p, P.covectorChainToCompleted x = c := by
  obtain ⟨x, hx, rfl⟩ :=
    exists_mem_monomialGradedPiece_coe_eq (h.finite_setOfPred_covectorGrading_eq p) hc
  refine ⟨x, ?_, covectorChainToCompleted_eq_coe x⟩
  rwa [covectorChainGrading_def, monomialGrading_piece]

/-- **Homogeneous components commute with the coefficient change.** The image of the grading-`p`
component of a finitely supported chain is the grading-`p` component of its image. -/
theorem covectorChainToCompleted_decompose (x : P.CovectorChain) (p : ℚ) :
    P.covectorChainToCompleted (DirectSum.decompose P.covectorChainGrading.piece x p) =
      completedMonomialComponent (ZMod 2) P.covectorGrading p (P.covectorChainToCompleted x) := by
  rw [covectorChainGrading_def]
  simp only [covectorChainToCompleted_eq_coe]
  exact coe_decompose_monomialGrading x p

/-! ### Cycles and boundaries -/

/-- **Homogeneous finite chains that are completed boundaries are finite boundaries.** On a
negative-definite plumbing, a homogeneous finitely supported chain of grading `p` whose image is a
completed boundary is the boundary of a homogeneous finitely supported chain of grading `p + 1`. -/
theorem IsNegativeDefinite.exists_mem_covectorChainGrading_piece_covectorDifferential_eq
    (h : P.IsNegativeDefinite) {p : ℚ} {x : P.CovectorChain}
    (hx : x ∈ P.covectorChainGrading.piece p)
    (hrange : P.covectorChainToCompleted x ∈ LinearMap.range P.completedCovectorDifferential) :
    ∃ y ∈ P.covectorChainGrading.piece (p + 1), P.covectorDifferential y = x := by
  obtain ⟨b, hb, hdb⟩ := exists_mem_completedMonomialGradedPiece_completedCovectorDifferential_eq
    h.det_intersectionMatrix_ne_zero
    (covectorChainToCompleted_mem_completedMonomialGradedPiece_iff.mpr hx) hrange
  obtain ⟨y, hy, rfl⟩ := h.exists_mem_covectorChainGrading_piece_covectorChainToCompleted_eq hb
  refine ⟨y, hy, P.covectorChainToCompleted_injective ?_⟩
  rw [← completedCovectorDifferential_covectorChainToCompleted, hdb]

/-- **The coefficient change is injective on homology.** On a negative-definite plumbing, a
finitely supported chain is a boundary exactly when its image is a completed boundary. -/
theorem IsNegativeDefinite.covectorChainToCompleted_mem_range_iff (h : P.IsNegativeDefinite)
    {x : P.CovectorChain} :
    P.covectorChainToCompleted x ∈ LinearMap.range P.completedCovectorDifferential ↔
      x ∈ LinearMap.range P.covectorDifferential := by
  classical
  refine ⟨fun hx => ?_, ?_⟩
  · -- Each homogeneous component of `x` has a completed boundary as image, so it is a boundary.
    rw [← DirectSum.sum_support_decompose P.covectorChainGrading.piece x]
    refine Submodule.sum_mem _ fun p _ => ?_
    obtain ⟨b, -, hdb⟩ :=
      (mem_range_completedCovectorDifferential_iff h.det_intersectionMatrix_ne_zero).1 hx p
    obtain ⟨y, -, hy⟩ := h.exists_mem_covectorChainGrading_piece_covectorDifferential_eq
      (SetLike.coe_mem _) ⟨b, by rw [hdb, covectorChainToCompleted_decompose]⟩
    exact ⟨y, hy⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, P.completedCovectorDifferential_covectorChainToCompleted y⟩

/-- **Homogeneous completed cycles are finite cycles.** On a negative-definite plumbing, every
homogeneous completed cycle of grading `p` is the image of a homogeneous finitely supported cycle
of grading `p`. -/
theorem IsNegativeDefinite.exists_mem_covectorChainGrading_piece_covectorDifferential_eq_zero
    (h : P.IsNegativeDefinite) {p : ℚ} {c : P.CompletedCovectorChain}
    (hc : c ∈ completedMonomialGradedPiece (ZMod 2) P.covectorGrading p)
    (hdc : P.completedCovectorDifferential c = 0) :
    ∃ x ∈ P.covectorChainGrading.piece p,
      P.covectorDifferential x = 0 ∧ P.covectorChainToCompleted x = c := by
  obtain ⟨x, hx, rfl⟩ := h.exists_mem_covectorChainGrading_piece_covectorChainToCompleted_eq hc
  refine ⟨x, hx, P.covectorChainToCompleted_injective ?_, rfl⟩
  rw [← completedCovectorDifferential_covectorChainToCompleted, hdc, map_zero]

/-- **Completed cycles are products of finite cycles.** On a negative-definite plumbing, a
completed chain is a cycle exactly when, in every grading `p`, its homogeneous component of
grading `p` is the image of a finitely supported cycle of grading `p`. -/
theorem IsNegativeDefinite.mem_ker_completedCovectorDifferential_iff_forall_exists
    (h : P.IsNegativeDefinite) {c : P.CompletedCovectorChain} :
    c ∈ LinearMap.ker P.completedCovectorDifferential ↔
      ∀ p, ∃ x ∈ P.covectorChainGrading.piece p, P.covectorDifferential x = 0 ∧
        P.covectorChainToCompleted x =
          completedMonomialComponent (ZMod 2) P.covectorGrading p c := by
  rw [mem_ker_completedCovectorDifferential_iff h.det_intersectionMatrix_ne_zero]
  refine forall_congr' fun p => ⟨fun hp =>
    h.exists_mem_covectorChainGrading_piece_covectorDifferential_eq_zero
      (completedMonomialComponent_mem p c) hp, ?_⟩
  rintro ⟨x, -, hx, hxc⟩
  rw [LinearMap.mem_ker, ← hxc, completedCovectorDifferential_covectorChainToCompleted, hx,
    map_zero]

/-- **Completed boundaries are products of finite boundaries.** On a negative-definite plumbing, a
completed chain is a boundary exactly when, in every grading `p`, its homogeneous component of
grading `p` is the image of the boundary of a finitely supported chain of grading `p + 1`. -/
theorem IsNegativeDefinite.mem_range_completedCovectorDifferential_iff_forall_exists
    (h : P.IsNegativeDefinite) {c : P.CompletedCovectorChain} :
    c ∈ LinearMap.range P.completedCovectorDifferential ↔
      ∀ p, ∃ y ∈ P.covectorChainGrading.piece (p + 1),
        P.covectorChainToCompleted (P.covectorDifferential y) =
          completedMonomialComponent (ZMod 2) P.covectorGrading p c := by
  rw [mem_range_completedCovectorDifferential_iff h.det_intersectionMatrix_ne_zero]
  refine forall_congr' fun p => ⟨?_, ?_⟩
  · rintro ⟨b, hb, hdb⟩
    obtain ⟨y, hy, rfl⟩ := h.exists_mem_covectorChainGrading_piece_covectorChainToCompleted_eq hb
    exact ⟨y, hy, by rw [← completedCovectorDifferential_covectorChainToCompleted, hdb]⟩
  · rintro ⟨y, hy, hyc⟩
    exact ⟨_, covectorChainToCompleted_mem_completedMonomialGradedPiece_iff.mpr hy,
      by rw [completedCovectorDifferential_covectorChainToCompleted, hyc]⟩

end PlumbingGraph

end TauCeti
