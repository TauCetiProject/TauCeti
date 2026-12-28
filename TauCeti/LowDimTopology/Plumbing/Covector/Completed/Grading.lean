/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Monomial.PowerSeries
public import TauCeti.LowDimTopology.Plumbing.Covector.Completed
public import TauCeti.LowDimTopology.Plumbing.Covector.Grading

/-!
# The absolute grading of the completed lattice complex

Let `P` be a plumbing graph whose intersection form is nonsingular, as it is for a
negative-definite plumbing. The completed lattice complex on characteristic covectors
(`TauCeti.PlumbingGraph.completedCovectorDifferential`) has as chains the arbitrary functions
`c : [K, E] ↦ c [K, E] ∈ 𝔽₂⟦U⟧`, the direct product of copies of `𝔽₂⟦U⟧` over the generators. The
monomial `U ^ j [K, E]` has the rational absolute grading
`gr(U ^ j [K, E]) = 2 g(K, E) + |E| + (K² - 3 σ - 2 |V|) / 4 - 2 j`, where `V` is the vertex set
and `σ` the signature of the intersection form (`TauCeti.PlumbingGraph.covectorGrading`).

This file grades the completed complex by this absolute grading. Its homogeneous chains of degree
`p` are the completed chains all of whose terms `U ^ j [K, E]` have grading `p`
(`TauCeti.completedMonomialGradedPiece`), and the degree-`p` component of a completed chain keeps
its terms of grading `p` (`TauCeti.completedMonomialComponent`). A completed chain is not the sum
of finitely many homogeneous ones: the completed chains are the direct product of their homogeneous
pieces (`TauCeti.completedMonomialEquivPi`).

* **The completed differential has degree `-1`.** Each term of the differential of a generator
  lowers the grading by one (`TauCeti.PlumbingGraph.covectorGrading_add_of_coeff_ne_zero`), and
  every component of the completed differential is a finite sum of such terms. So the degree
  `p - 1` component of `∂ c` is the differential of the degree `p` component of `c`
  (`TauCeti.PlumbingGraph.completedMonomialComponent_sub_one_completedCovectorDifferential`), and
  the completed differential is homogeneous of degree `-1`
  (`TauCeti.PlumbingGraph.completedCovectorDifferential_isHomogeneous`).
* **Cycles and boundaries are graded.** A completed chain is a cycle exactly when each of its
  homogeneous components is a cycle
  (`TauCeti.PlumbingGraph.mem_ker_completedCovectorDifferential_iff`), and it is a boundary
  exactly when each of its components of degree `p` is the boundary of a homogeneous chain of
  degree `p + 1` (`TauCeti.PlumbingGraph.mem_range_completedCovectorDifferential_iff`). Under the
  product decomposition, the completed cycles and boundaries are therefore the products of the
  homogeneous cycles and boundaries, degree by degree; in particular a homogeneous completed
  boundary is the boundary of a homogeneous chain one degree higher
  (`exists_mem_completedMonomialGradedPiece_completedCovectorDifferential_eq` in the namespace
  `TauCeti.PlumbingGraph`).
* **The coefficient change preserves the grading.** A finitely supported chain has the same
  grading as its image among the completed chains
  (`TauCeti.PlumbingGraph.covectorChainToCompleted_mem_completedMonomialGradedPiece_iff`), and
  taking homogeneous components commutes with it
  (`TauCeti.PlumbingGraph.covectorChainToCompleted_decompose`).

These are the grading conventions on the lattice side of the comparison between completed lattice
homology and completed Heegaard Floer homology, which is graded for rational homology spheres.

## Main results

* `TauCeti.PlumbingGraph.completedMonomialComponent_sub_one_completedCovectorDifferential`: taking
  homogeneous components commutes with the completed differential, lowering the degree by one.
* `TauCeti.PlumbingGraph.completedCovectorDifferential_isHomogeneous`: the completed differential
  is homogeneous of degree `-1`.
* `TauCeti.PlumbingGraph.mem_ker_completedCovectorDifferential_iff`,
  `TauCeti.PlumbingGraph.mem_range_completedCovectorDifferential_iff`: completed cycles and
  boundaries are detected degree by degree.
* `TauCeti.PlumbingGraph.covectorChainToCompleted_mem_completedMonomialGradedPiece_iff`: the
  coefficient change from the finite-support complex preserves the grading.
* `TauCeti.PlumbingGraph.covectorChainToCompleted_decompose`: homogeneous components commute with
  the coefficient change.

## References

* I. Zemke, *The equivalence of lattice and Heegaard Floer homology*,
  [arXiv:2111.14962](https://arxiv.org/abs/2111.14962), §2.3 (the completed complex over
  `𝔽⟦U⟧`).
* P. Ozsváth, A. Stipsicz and Z. Szabó, *A spectral sequence on lattice homology*,
  [arXiv:1206.1654](https://arxiv.org/abs/1206.1654), §3, equation (3.4) (the
  grading of `U ^ j [K, E]`).
-/

public section

namespace TauCeti

namespace PlumbingGraph

variable {V : Type*} [DecidableEq V] [Fintype V] {P : PlumbingGraph V}

/-- `TauCeti.PlumbingGraph.covectorGrading_add_of_coeff_ne_zero` in the form of the degree-shift
hypothesis of the completed monomial grading lemmas, with shift `-1`. -/
private theorem covectorGrading_add_eq_add_neg_one (hQ : P.intersectionMatrix.det ≠ 0)
    (C D : P.CovectorCube) (k j : ℕ) (hj : (P.covectorDifferentialOnGenerator C D).coeff j ≠ 0) :
    P.covectorGrading D (k + j) = P.covectorGrading C k + -1 := by
  rw [covectorGrading_add_of_coeff_ne_zero hQ hj k, sub_eq_add_neg]

/-- **The completed differential commutes with homogeneous components.** For a nonsingular
intersection form, the component of degree `p - 1` of the completed differential of a completed
chain is the completed differential of its component of degree `p`. -/
theorem completedMonomialComponent_sub_one_completedCovectorDifferential
    (hQ : P.intersectionMatrix.det ≠ 0) (p : ℚ) (c : P.CompletedCovectorChain) :
    completedMonomialComponent (ZMod 2) P.covectorGrading (p - 1)
        (P.completedCovectorDifferential c) =
      P.completedCovectorDifferential (completedMonomialComponent (ZMod 2) P.covectorGrading p c) :=
  sub_eq_add_neg p 1 ▸ completedMonomialComponent_add_apply_eq_apply_completedMonomialComponent
    P.completedCovectorDifferential (fun C D => P.covectorDifferentialOnGenerator C D)
    (fun D => P.finite_setOf_covectorDifferentialOnGenerator_apply_ne_zero D)
    P.completedCovectorDifferential_apply (covectorGrading_add_eq_add_neg_one hQ) p c

/-- **The completed differential has degree `-1`.** For a nonsingular intersection form, the
completed differential lowers the absolute grading of homogeneous completed chains by one. -/
theorem completedCovectorDifferential_isHomogeneous (hQ : P.intersectionMatrix.det ≠ 0) :
    LinearMap.IsHomogeneous P.completedCovectorDifferential
      (completedMonomialGradedPiece (ZMod 2) P.covectorGrading)
      (completedMonomialGradedPiece (ZMod 2) P.covectorGrading) (-1) :=
  isHomogeneous_completedMonomialGradedPiece P.completedCovectorDifferential
    (fun C D => P.covectorDifferentialOnGenerator C D)
    (fun D => P.finite_setOf_covectorDifferentialOnGenerator_apply_ne_zero D)
    P.completedCovectorDifferential_apply (covectorGrading_add_eq_add_neg_one hQ)

/-- **Completed cycles are graded.** For a nonsingular intersection form, a completed chain is a
cycle exactly when each of its homogeneous components is a cycle. -/
theorem mem_ker_completedCovectorDifferential_iff (hQ : P.intersectionMatrix.det ≠ 0)
    {c : P.CompletedCovectorChain} :
    c ∈ LinearMap.ker P.completedCovectorDifferential ↔
      ∀ p, completedMonomialComponent (ZMod 2) P.covectorGrading p c ∈
        LinearMap.ker P.completedCovectorDifferential := by
  simp only [LinearMap.mem_ker]
  refine ⟨fun hc p => ?_, fun hc =>
    ext_completedMonomialComponent (R := ZMod 2) (deg := P.covectorGrading) fun p => ?_⟩
  · rw [← completedMonomialComponent_sub_one_completedCovectorDifferential hQ, hc, map_zero]
  · rw [map_zero, ← add_sub_cancel_right p 1,
      completedMonomialComponent_sub_one_completedCovectorDifferential hQ, hc]

/-- **Completed boundaries are graded.** For a nonsingular intersection form, a completed chain is
a boundary exactly when, in every degree `p`, its homogeneous component of degree `p` is the
boundary of a homogeneous completed chain of degree `p + 1`. -/
theorem mem_range_completedCovectorDifferential_iff (hQ : P.intersectionMatrix.det ≠ 0)
    {c : P.CompletedCovectorChain} :
    c ∈ LinearMap.range P.completedCovectorDifferential ↔
      ∀ p, ∃ b ∈ completedMonomialGradedPiece (ZMod 2) P.covectorGrading (p + 1),
        P.completedCovectorDifferential b =
          completedMonomialComponent (ZMod 2) P.covectorGrading p c := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨b, rfl⟩ p
    refine ⟨_, completedMonomialComponent_mem (p + 1) b, ?_⟩
    rw [← completedMonomialComponent_sub_one_completedCovectorDifferential hQ,
      add_sub_cancel_right]
  -- Choose homogeneous primitives degree by degree and assemble them into one completed chain.
  choose b hb hdb using h
  have hmem (q : ℚ) : b (q - 1) ∈ completedMonomialGradedPiece (ZMod 2) P.covectorGrading q := by
    simpa using hb (q - 1)
  obtain ⟨B, hB⟩ := exists_forall_completedMonomialComponent_eq (R := ZMod 2)
    (deg := P.covectorGrading) fun q => ⟨b (q - 1), hmem q⟩
  refine ⟨B, ext_completedMonomialComponent (R := ZMod 2) (deg := P.covectorGrading) fun p => ?_⟩
  rw [← add_sub_cancel_right p 1,
    completedMonomialComponent_sub_one_completedCovectorDifferential hQ, hB]
  exact hdb _

/-- **Homogeneous boundaries have homogeneous primitives.** For a nonsingular intersection form, a
homogeneous completed chain of degree `p` that is a completed boundary is the boundary of a
homogeneous completed chain of degree `p + 1`. -/
theorem exists_mem_completedMonomialGradedPiece_completedCovectorDifferential_eq
    (hQ : P.intersectionMatrix.det ≠ 0) {p : ℚ} {c : P.CompletedCovectorChain}
    (hc : c ∈ completedMonomialGradedPiece (ZMod 2) P.covectorGrading p)
    (hrange : c ∈ LinearMap.range P.completedCovectorDifferential) :
    ∃ b ∈ completedMonomialGradedPiece (ZMod 2) P.covectorGrading (p + 1),
      P.completedCovectorDifferential b = c := by
  simpa only [completedMonomialComponent_of_mem hc] using
    (mem_range_completedCovectorDifferential_iff hQ).1 hrange p

/-- **The coefficient change preserves the grading.** A finitely supported chain is homogeneous of
degree `p` exactly when its image among the completed chains is. -/
theorem covectorChainToCompleted_mem_completedMonomialGradedPiece_iff {p : ℚ}
    {x : P.CovectorChain} :
    P.covectorChainToCompleted x ∈ completedMonomialGradedPiece (ZMod 2) P.covectorGrading p ↔
      x ∈ P.covectorChainGrading.piece p := by
  rw [covectorChainToCompleted_eq_coe, mem_covectorChainGrading_piece_iff,
    ← mem_monomialGradedPiece_iff (R := ZMod 2) (deg := P.covectorGrading)]
  exact coe_mem_completedMonomialGradedPiece_iff

/-- **Homogeneous components commute with the coefficient change.** The image of the grading-`p`
component of a finitely supported chain is the grading-`p` component of its image. -/
theorem covectorChainToCompleted_decompose (x : P.CovectorChain) (p : ℚ) :
    P.covectorChainToCompleted (DirectSum.decompose P.covectorChainGrading.piece x p) =
      completedMonomialComponent (ZMod 2) P.covectorGrading p (P.covectorChainToCompleted x) := by
  rw [covectorChainGrading_def]
  simp only [covectorChainToCompleted_eq_coe]
  exact coe_decompose_monomialGrading x p

end PlumbingGraph

end TauCeti
