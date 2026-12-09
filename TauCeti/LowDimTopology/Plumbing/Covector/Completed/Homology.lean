/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Monomial.CompletedHomology
public import TauCeti.LowDimTopology.Plumbing.Covector.Completed.Grading
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# Completed lattice homology from the finitely supported complex

Let `P` be a negative-definite plumbing graph. The lattice complex on characteristic covectors has
two carriers: the finitely supported chains over `𝔽₂[U]`
(`TauCeti.PlumbingGraph.covectorDifferential`) and the completed chains over `𝔽₂⟦U⟧`, arbitrary
functions on the generators (`TauCeti.PlumbingGraph.completedCovectorDifferential`). The
coefficient change between them (`TauCeti.PlumbingGraph.covectorChainToCompleted`) is an injective
chain map but not onto, so the completed homology cannot be read off from the finitely supported
one without an argument. This file supplies that argument, computing the completed cycles and
boundaries from the finitely supported complex degree by degree in the absolute grading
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
  namespace `TauCeti.PlumbingGraph.IsNegativeDefinite`).
* **The coefficient change is injective on homology.** A finitely supported chain is a boundary
  exactly when its image is a completed boundary
  (`TauCeti.PlumbingGraph.IsNegativeDefinite.covectorChainToCompleted_mem_range_iff`).
* **Completed cycles and boundaries are products.** A completed chain is a cycle exactly when each
  of its homogeneous components is the image of a finitely supported cycle
  (`mem_ker_completedCovectorDifferential_iff_forall_exists`), and a boundary exactly when each
  component of grading `p` is the image of the boundary of a finitely supported chain of grading
  `p + 1` (`mem_range_completedCovectorDifferential_iff_forall_exists`), both in the namespace
  `TauCeti.PlumbingGraph.IsNegativeDefinite`.

**Completed lattice homology is a product.** These characterizations identify the completed lattice
homology with the product, over all gradings `p`, of the degree-`p` pieces of the homology of the
finitely supported complex (`TauCeti.PlumbingGraph.covectorHomologyGrading`), each a
finite-dimensional `𝔽₂`-vector space
(`TauCeti.PlumbingGraph.IsNegativeDefinite.finite_covectorHomologyGrading_piece`). The coefficient
change restricts to an isomorphism of the homogeneous pieces of the two carriers
(`TauCeti.PlumbingGraph.IsNegativeDefinite.covectorChainPieceEquiv`), and the class of a completed
cycle goes to the family of the classes of the finitely supported cycles which these isomorphisms
match with its homogeneous components
(`TauCeti.PlumbingGraph.IsNegativeDefinite.completedCovectorHomologyEquivPi`). This is an
isomorphism of `𝔽₂`-vector spaces, under which `U` moves the entry of grading `p + 2` to grading
`p` (`coe_completedCovectorHomologyEquivPi_X_smul` in the namespace
`TauCeti.PlumbingGraph.IsNegativeDefinite`). These are the general comparisons
`TauCeti.mem_ker_iff_forall_exists_completedMonomialComponent`,
`TauCeti.mem_range_iff_forall_exists_completedMonomialComponent` and
`TauCeti.completedMonomialHomologyEquivPi` for completions of monomially graded complexes, which
work on the chain carriers, from the finiteness of the graded pieces; no equality of the completion
of the homology with the homology of the completion is assumed. The categorical completed lattice
homology `TauCeti.PlumbingGraph.completedCovectorHomology` is identified with the concrete quotient
`ker ∂ ⧸ im ∂` used here by `LinearMap.homologyIso`.

## Main definitions

* `TauCeti.PlumbingGraph.IsNegativeDefinite.covectorChainPieceEquiv`: the coefficient change on
  homogeneous pieces.
* `TauCeti.PlumbingGraph.IsNegativeDefinite.completedCovectorHomologyEquivPi`: completed lattice
  homology as the product of the graded finitely supported homologies.

## Main results

* `exists_mem_covectorChainGrading_piece_covectorChainToCompleted_eq`, in the namespace
  `TauCeti.PlumbingGraph.IsNegativeDefinite`: homogeneous completed chains are images of
  homogeneous finitely supported chains.
* `TauCeti.PlumbingGraph.IsNegativeDefinite.covectorChainToCompleted_mem_range_iff`: the
  coefficient change detects boundaries.
* `mem_ker_completedCovectorDifferential_iff_forall_exists` and
  `mem_range_completedCovectorDifferential_iff_forall_exists`, in the namespace
  `TauCeti.PlumbingGraph.IsNegativeDefinite`: completed cycles and boundaries are the products of
  the finitely supported ones, degree by degree.
* `TauCeti.PlumbingGraph.IsNegativeDefinite.completedCovectorHomologyEquivPi`: the completed
  lattice homology is the product of the graded pieces of the finitely supported lattice homology,
  with `completedCovectorHomologyEquivPi_homologyπ` and
  `coe_completedCovectorHomologyEquivPi_X_smul` in the namespace
  `TauCeti.PlumbingGraph.IsNegativeDefinite` computing it on cycles and on multiples by `U`.

## References

* I. Zemke, *The equivalence of lattice and Heegaard Floer homology*,
  [arXiv:2111.14962](https://arxiv.org/abs/2111.14962), §2.3 (the complex on the generators
  `[K, E]` over `𝔽⟦U⟧`, as a direct product over the generators, and its grading).
-/

public section

namespace TauCeti

namespace PlumbingGraph

variable {V : Type*} [DecidableEq V] [Fintype V] {P : PlumbingGraph V}

/-! ### Homogeneous completed chains are finitely supported -/

/-- **Homogeneous completed chains are finitely supported.** On a negative-definite plumbing,
every homogeneous completed chain of grading `p` is the image of a homogeneous finitely supported
chain of grading `p`. -/
theorem IsNegativeDefinite.exists_mem_covectorChainGrading_piece_covectorChainToCompleted_eq
    (h : P.IsNegativeDefinite) {p : ℚ} {c : P.CompletedCovectorChain}
    (hc : c ∈ completedMonomialGradedPiece (ZMod 2) P.covectorGrading p) :
    ∃ x ∈ P.covectorChainGrading.piece p, P.covectorChainToCompleted x = c := by
  obtain ⟨x, hx, rfl⟩ :=
    exists_mem_monomialGradedPiece_coe_eq (h.finite_setOfPred_covectorGrading_eq p) hc
  refine ⟨x, ?_, P.covectorChainToCompleted_eq_coe x⟩
  rwa [covectorChainGrading_def, monomialGrading_piece]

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

/-- The pieces of the grading of the finitely supported chains are the monomial pieces of the
absolute grading. -/
private theorem covectorChainGrading_piece_eq (p : ℚ) :
    P.covectorChainGrading.piece p = monomialGradedPiece (ZMod 2) P.covectorGrading p := by
  rw [covectorChainGrading_def, monomialGrading_piece]

/-- The completed differential extends the finitely supported one, in the form of the hypothesis of
`TauCeti.completedMonomialHomologyEquivPi`. -/
private theorem completedCovectorDifferential_coe (x : P.CovectorChain) :
    P.completedCovectorDifferential (fun C => (x C : PowerSeries (ZMod 2))) =
      fun C => (P.covectorDifferential x C : PowerSeries (ZMod 2)) := by
  simpa only [covectorChainToCompleted_eq_coe] using
    P.completedCovectorDifferential_covectorChainToCompleted x

/-- The completed differential commutes with homogeneous components, shifting the degree by `-1`,
in the form of the hypothesis of `TauCeti.completedMonomialHomologyEquivPi`. -/
private theorem completedMonomialComponent_add_neg_one_completedCovectorDifferential
    (hQ : P.intersectionMatrix.det ≠ 0) (p : ℚ) (c : P.CompletedCovectorChain) :
    completedMonomialComponent (ZMod 2) P.covectorGrading (p + -1)
        (P.completedCovectorDifferential c) =
      P.completedCovectorDifferential
        (completedMonomialComponent (ZMod 2) P.covectorGrading p c) := by
  rw [← sub_eq_add_neg, completedMonomialComponent_sub_one_completedCovectorDifferential hQ]

/-- **Completed cycles are products of finite cycles.** On a negative-definite plumbing, a
completed chain is a cycle exactly when, in every grading `p`, its homogeneous component of
grading `p` is the image of a finitely supported cycle of grading `p`. -/
theorem IsNegativeDefinite.mem_ker_completedCovectorDifferential_iff_forall_exists
    (h : P.IsNegativeDefinite) {c : P.CompletedCovectorChain} :
    c ∈ LinearMap.ker P.completedCovectorDifferential ↔
      ∀ p, ∃ x ∈ P.covectorChainGrading.piece p, P.covectorDifferential x = 0 ∧
        P.covectorChainToCompleted x =
          completedMonomialComponent (ZMod 2) P.covectorGrading p c := by
  simp_rw [covectorChainGrading_piece_eq, covectorChainToCompleted_eq_coe]
  exact mem_ker_iff_forall_exists_completedMonomialComponent completedCovectorDifferential_coe
    (completedMonomialComponent_add_neg_one_completedCovectorDifferential
      h.det_intersectionMatrix_ne_zero) h.finite_setOfPred_covectorGrading_eq

/-- **Completed boundaries are products of finite boundaries.** On a negative-definite plumbing, a
completed chain is a boundary exactly when, in every grading `p`, its homogeneous component of
grading `p` is the image of the boundary of a finitely supported chain of grading `p + 1`. -/
theorem IsNegativeDefinite.mem_range_completedCovectorDifferential_iff_forall_exists
    (h : P.IsNegativeDefinite) {c : P.CompletedCovectorChain} :
    c ∈ LinearMap.range P.completedCovectorDifferential ↔
      ∀ p, ∃ y ∈ P.covectorChainGrading.piece (p + 1),
        P.covectorChainToCompleted (P.covectorDifferential y) =
          completedMonomialComponent (ZMod 2) P.covectorGrading p c := by
  simp_rw [covectorChainGrading_piece_eq, covectorChainToCompleted_eq_coe]
  rw [mem_range_iff_forall_exists_completedMonomialComponent completedCovectorDifferential_coe
    (completedMonomialComponent_add_neg_one_completedCovectorDifferential
      h.det_intersectionMatrix_ne_zero) h.finite_setOfPred_covectorGrading_eq]
  refine ⟨fun H p => ?_, fun H a => ?_⟩
  · have := H (p + 1)
    rwa [add_neg_cancel_right] at this
  · have := H (a + -1)
    rwa [neg_add_cancel_right] at this

/-! ### The coefficient change on homogeneous pieces -/

/-- **The coefficient change identifies the homogeneous pieces.** On a negative-definite plumbing,
the coefficient change restricts to an `𝔽₂`-linear equivalence from the homogeneous finitely
supported chains of grading `p` onto the homogeneous completed chains of grading `p`: the
equivalence `TauCeti.monomialGradedPieceEquivCompleted` for the finitely many monomials of grading
`p`. -/
noncomputable def IsNegativeDefinite.covectorChainPieceEquiv (h : P.IsNegativeDefinite) (p : ℚ) :
    P.covectorChainGrading.piece p ≃ₗ[ZMod 2]
      completedMonomialGradedPiece (ZMod 2) P.covectorGrading p :=
  (LinearEquiv.ofEq _ _ (by rw [covectorChainGrading_def, monomialGrading_piece])).trans
    (monomialGradedPieceEquivCompleted (h.finite_setOfPred_covectorGrading_eq p))

/-- The equivalence of homogeneous pieces is the coefficient change. -/
@[simp]
theorem IsNegativeDefinite.coe_covectorChainPieceEquiv_apply (h : P.IsNegativeDefinite) {p : ℚ}
    (x : P.covectorChainGrading.piece p) :
    (h.covectorChainPieceEquiv p x : P.CompletedCovectorChain) = P.covectorChainToCompleted x := by
  simp [covectorChainPieceEquiv, covectorChainToCompleted_eq_coe]

/-- The inverse of the equivalence of homogeneous pieces is a section of the coefficient change. -/
@[simp]
theorem IsNegativeDefinite.covectorChainToCompleted_covectorChainPieceEquiv_symm_apply
    (h : P.IsNegativeDefinite) {p : ℚ}
    (c : completedMonomialGradedPiece (ZMod 2) P.covectorGrading p) :
    P.covectorChainToCompleted ((h.covectorChainPieceEquiv p).symm c) = c := by
  rw [← h.coe_covectorChainPieceEquiv_apply, LinearEquiv.apply_symm_apply]

/-! ### Completed lattice homology is the product of the graded pieces -/

/-- The pieces of the grading of the finitely supported lattice homology are those induced by the
grading of the chains. -/
private theorem homology_piece_eq_covectorHomologyGrading_piece (hQ : P.intersectionMatrix.det ≠ 0)
    (p : ℚ) :
    (P.covectorChainGrading.homology (covectorDifferential_isHomogeneous hQ)
        P.covectorDifferential_comp_self).piece p = (covectorHomologyGrading hQ).piece p :=
  Submodule.ext fun _ =>
    (InternalGrading.mem_homology_piece_iff _ _ _).trans
      (mem_covectorHomologyGrading_piece_iff hQ).symm

/-- **Completed lattice homology is the product of the graded finitely supported homologies.** On a
negative-definite plumbing, the homology of the completed lattice complex over `𝔽₂[[U]]` is, as an
`𝔽₂`-vector space, the product over all gradings `p` of the degree-`p` pieces of the homology of
the finitely supported lattice complex over `𝔽₂[U]`, each finite-dimensional
(`finite_covectorHomologyGrading_piece`). The degree-`p` entry
of the class of a completed cycle is the class of the finitely supported cycle with image its
grading-`p` component (`completedCovectorHomologyEquivPi_homologyπ`), and `U` acts on the product
by moving each entry down two gradings (`coe_completedCovectorHomologyEquivPi_X_smul`).

The categorical completed lattice homology `TauCeti.PlumbingGraph.completedCovectorHomology` is
identified with the concrete homology on the left by `LinearMap.homologyIso`. -/
noncomputable def IsNegativeDefinite.completedCovectorHomologyEquivPi (h : P.IsNegativeDefinite) :
    P.completedCovectorDifferential.homology P.completedCovectorDifferential_comp_self ≃ₗ[ZMod 2]
      ∀ p, (covectorHomologyGrading h.det_intersectionMatrix_ne_zero).piece p :=
  (completedMonomialHomologyEquivPi completedCovectorDifferential_coe
      (completedMonomialComponent_add_neg_one_completedCovectorDifferential
        h.det_intersectionMatrix_ne_zero)
      h.finite_setOfPred_covectorGrading_eq covectorChainGrading_piece_eq
      (covectorDifferential_isHomogeneous h.det_intersectionMatrix_ne_zero)
      P.covectorDifferential_comp_self P.completedCovectorDifferential_comp_self).trans
    (LinearEquiv.piCongrRight fun p =>
      LinearEquiv.ofEq _ _ (homology_piece_eq_covectorHomologyGrading_piece _ p))

/-- The degree-`p` entry of the class of a completed cycle `c` is the class of a finitely supported
cycle `x` whose image is the grading-`p` component of `c`. -/
theorem IsNegativeDefinite.completedCovectorHomologyEquivPi_homologyπ (h : P.IsNegativeDefinite)
    {c : P.CompletedCovectorChain} (hc : c ∈ LinearMap.ker P.completedCovectorDifferential)
    {p : ℚ} {x : P.CovectorChain} (hx : x ∈ LinearMap.ker P.covectorDifferential)
    (hxc : P.covectorChainToCompleted x =
      completedMonomialComponent (ZMod 2) P.covectorGrading p c) :
    (h.completedCovectorHomologyEquivPi (P.completedCovectorDifferential.homologyπ _ ⟨c, hc⟩) p :
        P.covectorDifferential.homology P.covectorDifferential_comp_self) =
      P.covectorDifferential.homologyπ _ ⟨x, hx⟩ := by
  rw [completedCovectorHomologyEquivPi, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
    LinearEquiv.coe_ofEq_apply]
  exact completedMonomialHomologyEquivPi_homologyπ _ _ _ _ _ _ _ hc hx
    (by rwa [← covectorChainToCompleted_eq_coe])

/-- **`U` moves the entries down two gradings.** The degree-`p` entry of `U` times a class of
completed lattice homology is `U` times the degree-`(p + 2)` entry of the class. -/
@[simp]
theorem IsNegativeDefinite.coe_completedCovectorHomologyEquivPi_X_smul (h : P.IsNegativeDefinite)
    (y : P.completedCovectorDifferential.homology P.completedCovectorDifferential_comp_self)
    (p : ℚ) :
    (h.completedCovectorHomologyEquivPi ((PowerSeries.X : PowerSeries (ZMod 2)) • y) p :
        P.covectorDifferential.homology P.covectorDifferential_comp_self) =
      (Polynomial.X : PlumbingCoefficient) •
        (h.completedCovectorHomologyEquivPi y (p + 2) :
          P.covectorDifferential.homology P.covectorDifferential_comp_self) := by
  rw [completedCovectorHomologyEquivPi, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.piCongrRight_apply, LinearEquiv.piCongrRight_apply, LinearEquiv.coe_ofEq_apply,
    LinearEquiv.coe_ofEq_apply]
  exact coe_completedMonomialHomologyEquivPi_X_smul _ _ _ _ _ _ _ P.covectorGrading_succ y p

end PlumbingGraph

end TauCeti
