/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Homology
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
`TauCeti.PlumbingGraph.IsNegativeDefinite`). The proof works on the chain carriers, from the
finiteness of the graded pieces; no equality of the completion of the homology with the homology
of the completion is assumed. The categorical completed lattice homology
`TauCeti.PlumbingGraph.completedCovectorHomology` is identified with the concrete quotient
`ker ∂ ⧸ im ∂` used here by `LinearMap.homologyIso`.

## Main definitions

* `TauCeti.PlumbingGraph.IsNegativeDefinite.covectorChainPieceEquiv`: the coefficient change on
  homogeneous pieces.
* `TauCeti.PlumbingGraph.covectorHomologyGrading`: the absolute grading of the finitely supported
  lattice homology.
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

/-! ### The coefficient change on homogeneous pieces -/

/-- **The coefficient change identifies the homogeneous pieces.** On a negative-definite plumbing,
the coefficient change restricts to an `𝔽₂`-linear equivalence from the homogeneous finitely
supported chains of grading `p` onto the homogeneous completed chains of grading `p`. -/
noncomputable def IsNegativeDefinite.covectorChainPieceEquiv (h : P.IsNegativeDefinite) (p : ℚ) :
    P.covectorChainGrading.piece p ≃ₗ[ZMod 2]
      completedMonomialGradedPiece (ZMod 2) P.covectorGrading p :=
  LinearEquiv.ofBijective
    ((P.covectorChainToCompleted.restrictScalars (ZMod 2)).restrict fun _ hx =>
      covectorChainToCompleted_mem_completedMonomialGradedPiece_iff.mpr hx)
    ⟨fun _ _ hxy => Subtype.ext (P.covectorChainToCompleted_injective (congrArg Subtype.val hxy)),
      fun c => by
        obtain ⟨x, hx, hxc⟩ :=
          h.exists_mem_covectorChainGrading_piece_covectorChainToCompleted_eq c.property
        exact ⟨⟨x, hx⟩, Subtype.ext hxc⟩⟩

/-- The equivalence of homogeneous pieces is the coefficient change. -/
@[simp]
theorem IsNegativeDefinite.coe_covectorChainPieceEquiv_apply (h : P.IsNegativeDefinite) {p : ℚ}
    (x : P.covectorChainGrading.piece p) :
    (h.covectorChainPieceEquiv p x : P.CompletedCovectorChain) = P.covectorChainToCompleted x :=
  (rfl)

/-- The inverse of the equivalence of homogeneous pieces is a section of the coefficient change. -/
@[simp]
theorem IsNegativeDefinite.covectorChainToCompleted_covectorChainPieceEquiv_symm_apply
    (h : P.IsNegativeDefinite) {p : ℚ}
    (c : completedMonomialGradedPiece (ZMod 2) P.covectorGrading p) :
    P.covectorChainToCompleted ((h.covectorChainPieceEquiv p).symm c) = c := by
  rw [← h.coe_covectorChainPieceEquiv_apply, LinearEquiv.apply_symm_apply]

/-! ### The graded finitely supported homology -/

/-- The absolute grading of the finitely supported lattice homology `ker ∂ ⧸ im ∂` over `𝔽₂[U]`,
for a nonsingular intersection form: its degree-`p` piece consists of the classes of the
homogeneous cycles of grading `p` (`mem_covectorHomologyGrading_piece_iff`). -/
noncomputable def covectorHomologyGrading (hQ : P.intersectionMatrix.det ≠ 0) :
    InternalGrading (ZMod 2) (P.covectorDifferential.homology P.covectorDifferential_comp_self) ℚ :=
  P.covectorChainGrading.homology (covectorDifferential_isHomogeneous hQ)
    P.covectorDifferential_comp_self

/-- A class of finitely supported lattice homology has degree `p` exactly when it is the class of
a homogeneous cycle of grading `p`. -/
theorem mem_covectorHomologyGrading_piece_iff (hQ : P.intersectionMatrix.det ≠ 0) {p : ℚ}
    {y : P.covectorDifferential.homology P.covectorDifferential_comp_self} :
    y ∈ (covectorHomologyGrading hQ).piece p ↔
      ∃ z : LinearMap.ker P.covectorDifferential, (z : P.CovectorChain) ∈
        P.covectorChainGrading.piece p ∧ P.covectorDifferential.homologyπ _ z = y :=
  InternalGrading.mem_homology_piece_iff _ _ _

/-- **The graded pieces of the finitely supported lattice homology are finite-dimensional** on a
negative-definite plumbing, since the graded pieces of its chains are. -/
theorem IsNegativeDefinite.finite_covectorHomologyGrading_piece (h : P.IsNegativeDefinite)
    (p : ℚ) :
    Module.Finite (ZMod 2)
      ((covectorHomologyGrading h.det_intersectionMatrix_ne_zero).piece p) := by
  have := h.finite_covectorChainGrading_piece p
  have : Finite (P.covectorChainGrading.piece p) := Module.finite_of_finite (ZMod 2)
  exact InternalGrading.finite_homology_piece _ _ _ p

/-! ### Completed lattice homology is the product of the graded pieces -/

/-- The finitely supported chain of grading `p` whose image is the grading-`p` component of a
completed chain. -/
private noncomputable def componentChain (h : P.IsNegativeDefinite) (p : ℚ) :
    P.CompletedCovectorChain →ₗ[ZMod 2] P.CovectorChain :=
  (P.covectorChainGrading.piece p).subtype ∘ₗ (h.covectorChainPieceEquiv p).symm.toLinearMap ∘ₗ
    (completedMonomialComponent (ZMod 2) P.covectorGrading p).codRestrict _
      (completedMonomialComponent_mem p)

private theorem componentChain_mem (h : P.IsNegativeDefinite) (p : ℚ)
    (c : P.CompletedCovectorChain) : componentChain h p c ∈ P.covectorChainGrading.piece p :=
  Submodule.coe_mem _

private theorem covectorChainToCompleted_componentChain (h : P.IsNegativeDefinite) (p : ℚ)
    (c : P.CompletedCovectorChain) :
    P.covectorChainToCompleted (componentChain h p c) =
      completedMonomialComponent (ZMod 2) P.covectorGrading p c :=
  h.covectorChainToCompleted_covectorChainPieceEquiv_symm_apply _

/-- A finitely supported chain is the chain `componentChain h p c` as soon as its image is the
grading-`p` component of `c`. -/
private theorem componentChain_eq (h : P.IsNegativeDefinite) {p : ℚ}
    {c : P.CompletedCovectorChain} {x : P.CovectorChain}
    (hxc : P.covectorChainToCompleted x =
      completedMonomialComponent (ZMod 2) P.covectorGrading p c) :
    componentChain h p c = x :=
  P.covectorChainToCompleted_injective (by rw [covectorChainToCompleted_componentChain, hxc])

private theorem covectorDifferential_componentChain (h : P.IsNegativeDefinite) (p : ℚ)
    (c : P.CompletedCovectorChain) :
    P.covectorDifferential (componentChain h p c) =
      componentChain h (p - 1) (P.completedCovectorDifferential c) := by
  refine (componentChain_eq h ?_).symm
  rw [← P.completedCovectorDifferential_covectorChainToCompleted,
    covectorChainToCompleted_componentChain,
    completedMonomialComponent_sub_one_completedCovectorDifferential
      h.det_intersectionMatrix_ne_zero]

private theorem componentChain_mem_ker (h : P.IsNegativeDefinite) (p : ℚ)
    (z : LinearMap.ker P.completedCovectorDifferential) :
    componentChain h p z ∈ LinearMap.ker P.covectorDifferential := by
  rw [LinearMap.mem_ker, covectorDifferential_componentChain, LinearMap.mem_ker.mp z.property,
    map_zero]

/-- The finitely supported cycle of grading `p` whose image is the grading-`p` component of a
completed cycle. -/
private noncomputable def componentCycle (h : P.IsNegativeDefinite) (p : ℚ) :
    LinearMap.ker P.completedCovectorDifferential →ₗ[ZMod 2] LinearMap.ker P.covectorDifferential
    where
  toFun z := ⟨componentChain h p z, componentChain_mem_ker h p z⟩
  map_add' z w := Subtype.ext (by simp only [Submodule.coe_add, map_add])
  map_smul' a z := Subtype.ext (by simp only [Submodule.coe_smul_of_tower, map_smul,
    RingHom.id_apply])

/-- The class of the grading-`p` part of a completed cycle, in the degree-`p` piece of the finitely
supported lattice homology. -/
private noncomputable def homologyComponent (h : P.IsNegativeDefinite) (p : ℚ) :
    LinearMap.ker P.completedCovectorDifferential →ₗ[ZMod 2]
      (covectorHomologyGrading h.det_intersectionMatrix_ne_zero).piece p :=
  LinearMap.codRestrict _
    ((P.covectorDifferential.homologyπ P.covectorDifferential_comp_self).restrictScalars (ZMod 2) ∘ₗ
      componentCycle h p)
    fun z => InternalGrading.homologyπ_mem_homology_piece _ _ _ (componentChain_mem h p z)

private theorem coe_homologyComponent_apply (h : P.IsNegativeDefinite) (p : ℚ)
    (z : LinearMap.ker P.completedCovectorDifferential) :
    (homologyComponent h p z : P.covectorDifferential.homology P.covectorDifferential_comp_self) =
      P.covectorDifferential.homologyπ _ ⟨componentChain h p z, componentChain_mem_ker h p z⟩ :=
  (rfl)

/-- Completed boundaries have finitely supported boundaries as graded parts. -/
private theorem homologyComponent_eq_zero_iff (h : P.IsNegativeDefinite)
    (z : LinearMap.ker P.completedCovectorDifferential) :
    (∀ p, homologyComponent h p z = 0) ↔
      (z : P.CompletedCovectorChain) ∈ LinearMap.range P.completedCovectorDifferential := by
  rw [h.mem_range_completedCovectorDifferential_iff_forall_exists]
  refine forall_congr' fun p => ?_
  rw [← Submodule.coe_eq_zero, coe_homologyComponent_apply, LinearMap.homologyπ_eq_zero_iff]
  refine ⟨fun hp => ?_, fun ⟨y, _, hy⟩ => ⟨y, (componentChain_eq h hy).symm⟩⟩
  obtain ⟨y, hy, hdy⟩ := h.exists_mem_covectorChainGrading_piece_covectorDifferential_eq
    (componentChain_mem h p z) ((h.covectorChainToCompleted_mem_range_iff).mpr hp)
  exact ⟨y, hy, by rw [hdy, covectorChainToCompleted_componentChain]⟩

/-- The map from completed lattice homology to the product of the graded pieces of the finitely
supported lattice homology. -/
private noncomputable def completedCovectorHomologyToPi (h : P.IsNegativeDefinite) :
    P.completedCovectorDifferential.homology P.completedCovectorDifferential_comp_self →ₗ[ZMod 2]
      ∀ p, (covectorHomologyGrading h.det_intersectionMatrix_ne_zero).piece p :=
  (P.completedCovectorDifferential.boundariesInKer.restrictScalars (ZMod 2)).liftQ
      (LinearMap.pi (homologyComponent h)) (fun z hz => by
        rw [LinearMap.mem_ker]
        exact funext ((homologyComponent_eq_zero_iff h z).mpr hz)) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv (ZMod 2)
      P.completedCovectorDifferential.boundariesInKer).symm.toLinearMap

private theorem completedCovectorHomologyToPi_homologyπ (h : P.IsNegativeDefinite)
    (z : LinearMap.ker P.completedCovectorDifferential) :
    completedCovectorHomologyToPi h (P.completedCovectorDifferential.homologyπ _ z) =
      fun p => homologyComponent h p z := by
  simp only [completedCovectorHomologyToPi, LinearMap.coe_comp, Function.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearMap.homologyπ_apply,
    Submodule.Quotient.restrictScalarsEquiv_symm_mk, Submodule.liftQ_apply]
  exact funext fun p => LinearMap.pi_apply _ _ _

private theorem completedCovectorHomologyToPi_bijective (h : P.IsNegativeDefinite) :
    Function.Bijective (completedCovectorHomologyToPi h) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun y hy => ?_, fun F => ?_⟩
  · -- A class whose graded parts all vanish is the class of a completed boundary.
    obtain ⟨z, rfl⟩ := LinearMap.homologyπ_surjective _ _ y
    rw [completedCovectorHomologyToPi_homologyπ] at hy
    rw [LinearMap.homologyπ_eq_zero_iff]
    exact (homologyComponent_eq_zero_iff h z).mp fun p => congr_fun hy p
  · -- Represent each graded class by a homogeneous finite cycle and assemble their images.
    choose z hz hzF using fun p =>
      (mem_covectorHomologyGrading_piece_iff h.det_intersectionMatrix_ne_zero).mp (F p).property
    obtain ⟨c, hc⟩ := exists_forall_completedMonomialComponent_eq (R := ZMod 2)
      (deg := P.covectorGrading) fun p => ⟨P.covectorChainToCompleted (z p),
        covectorChainToCompleted_mem_completedMonomialGradedPiece_iff.mpr (hz p)⟩
    have hcyc : c ∈ LinearMap.ker P.completedCovectorDifferential :=
      h.mem_ker_completedCovectorDifferential_iff_forall_exists.mpr fun p =>
        ⟨z p, hz p, (z p).property, (hc p).symm⟩
    refine ⟨P.completedCovectorDifferential.homologyπ _ ⟨c, hcyc⟩, ?_⟩
    rw [completedCovectorHomologyToPi_homologyπ]
    funext p
    refine Subtype.ext ?_
    rw [coe_homologyComponent_apply, ← hzF p]
    congr 2
    exact componentChain_eq h (hc p).symm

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
  LinearEquiv.ofBijective _ (completedCovectorHomologyToPi_bijective h)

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
  rw [completedCovectorHomologyEquivPi, LinearEquiv.ofBijective_apply,
    completedCovectorHomologyToPi_homologyπ, coe_homologyComponent_apply]
  congr 2
  exact componentChain_eq h hxc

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
  obtain ⟨⟨c, hc⟩, rfl⟩ := LinearMap.homologyπ_surjective _ _ y
  obtain ⟨x, hx, hxc⟩ : ∃ x ∈ LinearMap.ker P.covectorDifferential,
      P.covectorChainToCompleted x =
        completedMonomialComponent (ZMod 2) P.covectorGrading (p + 2) c :=
    ⟨componentChain h (p + 2) c, componentChain_mem_ker h (p + 2) ⟨c, hc⟩,
      covectorChainToCompleted_componentChain h (p + 2) c⟩
  have hX := completedMonomialComponent_sub_X_smul P.covectorGrading_succ (p + 2) c
  rw [add_sub_cancel_right] at hX
  have hxc' : P.covectorChainToCompleted ((Polynomial.X : PlumbingCoefficient) • x) =
      completedMonomialComponent (ZMod 2) P.covectorGrading p
        ((PowerSeries.X : PowerSeries (ZMod 2)) • c) := by
    rw [map_smul, hxc, hX]
    funext C
    simp only [Pi.smul_apply, Polynomial.smul_eq_coe_mul, Polynomial.coe_X, smul_eq_mul]
  rw [LinearMap.smul_homologyπ, h.completedCovectorHomologyEquivPi_homologyπ hc hx hxc,
    LinearMap.smul_homologyπ]
  exact h.completedCovectorHomologyEquivPi_homologyπ _ _ hxc'

end PlumbingGraph

end TauCeti
