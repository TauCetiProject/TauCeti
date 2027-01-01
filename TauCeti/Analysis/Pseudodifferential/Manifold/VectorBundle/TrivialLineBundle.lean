/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Topology
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Trivial
import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame.Trivial

/-!
# Pseudodifferential operators on functions as operators on the trivial line bundle

Let `M` be a manifold modelled on `ℝⁿ`. The complex-valued smooth functions on `M` are the smooth
sections of the trivial line bundle `M × ℂ` (`ContMDiffSection.trivialEquiv`). This file shows that,
under this identification, the classical pseudodifferential operators of order `m` on functions are
the classical pseudodifferential operators of order `m` from the trivial line bundle to itself, with
the same topology (`TauCeti.classicalPseudodifferentialOperators.trivialLineBundleCLE`). Statements
on operators between vector bundles thus contain the statements on operators on functions.

The identification of a single order extends to all linear operators: conjugation by
`ContMDiffSection.trivialEquiv` is an isomorphism of algebras
`TauCeti.trivialLineBundleAlgEquiv` from the endomorphisms of `C^∞(M, ℂ)` to those of the smooth
sections of `M × ℂ`. It preserves and reflects every order, including the order `-∞`, and it
preserves principal symbols: the principal symbol of the operator on sections is multiplication by
the principal symbol of the operator on functions
(`TauCeti.sectionClassicalPrincipalSymbol_trivialLineBundleAlgEquiv`). So it preserves and reflects
ellipticity (`TauCeti.isSectionClassicalElliptic_trivialLineBundleAlgEquiv_iff`), and it does not
change the eigenvalues (`TauCeti.hasEigenvalue_trivialLineBundleAlgEquiv_iff`).

In one direction, `P` becomes `s ↦ P (s) · 1`, a scalar operator tensored with the global frame `1`
of the bundle; in the other direction, an operator between sections is replaced by its matrix entry
in this frame.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985, §18.1,
  Definitions 18.1.20 and 18.1.32.
-/

public section

noncomputable section

open Bundle ContMDiffSection Set
open scoped ContDiff Manifold

namespace TauCeti.classicalPseudodifferentialOperators

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] {m : ℝ}

/-- **Operators on functions are operators on the trivial line bundle.** The classical
pseudodifferential operators of order `m` on the complex-valued smooth functions on `M` are
continuously linearly equivalent to those from the trivial line bundle `M × ℂ` to itself: `P`
corresponds to the operator `s ↦ P s`, where sections are read as functions. -/
def trivialLineBundleCLE :
    classicalPseudodifferentialOperators (n := n) (M := M) m ≃L[ℂ]
      sectionClassicalPseudodifferentialOperators (n := n) (V := ℂ) (E := Bundle.Trivial M ℂ)
        (W := ℂ) (F := Bundle.Trivial M ℂ) m :=
  have : MemTrivializationAtlas (Bundle.Trivial.trivialization M ℂ) := ⟨mem_singleton _⟩
  have h : tsupport (1 : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) ⊆
      (Bundle.Trivial.trivialization M ℂ).baseSet := by
    rw [Bundle.Trivial.trivialization_baseSet]
    exact subset_univ _
  { toFun P := ⟨_,
      toSpanSingleton_comp_comp_cutoffFrameCoeff_mem_sectionClassicalPseudodifferentialOperators
        P.property (Bundle.Trivial.trivialization M ℂ) 1 h (.id ℂ ℂ)
        (trivialConst 𝓘(ℝ, CoordinateSpace n) M ∞ (1 : ℂ))⟩
    invFun := sectionClassicalPseudodifferentialOperators.entry
      (Bundle.Trivial.trivialization M ℂ) 1 h 1
      (Bundle.Trivial.trivialization M ℂ) 1 h (.id ℂ ℂ)
    map_add' P Q := by ext; simp
    map_smul' c P := by ext; simp
    left_inv P := by
      ext f x
      simp
    right_inv Q := by
      ext s x
      simp
    continuous_toFun := by
      open sectionClassicalPseudodifferentialOperators in
      exact continuous_toSpanSingleton_comp_comp_cutoffFrameCoeff _ _ _ _ _
    continuous_invFun :=
      sectionClassicalPseudodifferentialOperators.continuous_entry _ _ _ _ _ _ _ _ }

/-- The operator on the trivial line bundle corresponding to `P` acts on a section as `P` acts on
it as a function. -/
@[simp]
theorem trivialLineBundleCLE_apply_apply
    (P : classicalPseudodifferentialOperators (n := n) (M := M) m)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); ℂ, Bundle.Trivial M ℂ⟯) (x : M) :
    (trivialLineBundleCLE P).val s x = P.val (trivialEquiv s) x := by
  have : MemTrivializationAtlas (Bundle.Trivial.trivialization M ℂ) := ⟨mem_singleton _⟩
  simp [trivialLineBundleCLE]

/-- The operator on functions corresponding to an operator `Q` on the trivial line bundle acts on a
function as `Q` acts on it as a section. -/
@[simp]
theorem trivialLineBundleCLE_symm_apply_apply
    (Q : sectionClassicalPseudodifferentialOperators (n := n) (V := ℂ) (E := Bundle.Trivial M ℂ)
        (W := ℂ) (F := Bundle.Trivial M ℂ) m)
    (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    (trivialLineBundleCLE.symm Q).val f x = Q.val (trivialEquiv.symm f) x := by
  obtain ⟨P, rfl⟩ := trivialLineBundleCLE.surjective Q
  simp

end TauCeti.classicalPseudodifferentialOperators

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {P : Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {m : ℝ}

variable (n M) in
/-- **Operators on functions as operators on the trivial line bundle.** The isomorphism from the
algebra of linear operators on the complex-valued smooth functions on `M` to the algebra of linear
operators on the smooth sections of the trivial line bundle `M × ℂ`, which reads sections as
functions. -/
def trivialLineBundleAlgEquiv :
    Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ ≃ₐ[ℂ]
      Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); ℂ, Bundle.Trivial M ℂ⟯ :=
  LinearEquiv.conjAlgEquiv ℂ
    { (trivialEquiv (I := 𝓘(ℝ, CoordinateSpace n)) (M := M) (F := ℂ) (n := ∞)).symm with
      map_smul' c f := by ext x; simp }

/-- The operator on the trivial line bundle corresponding to `P` acts on a section as `P` acts on
it as a function. -/
@[simp]
theorem trivialLineBundleAlgEquiv_apply_apply
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); ℂ, Bundle.Trivial M ℂ⟯) (x : M) :
    trivialLineBundleAlgEquiv n M P s x = P (trivialEquiv s) x :=
  trivialEquiv_symm_apply (P (trivialEquiv s)) x

/-- The operator on functions corresponding to an operator `Q` on the trivial line bundle acts on a
function as `Q` acts on it as a section. -/
@[simp]
theorem trivialLineBundleAlgEquiv_symm_apply_apply
    (Q : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); ℂ, Bundle.Trivial M ℂ⟯)
    (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    (trivialLineBundleAlgEquiv n M).symm Q f x = Q (trivialEquiv.symm f) x :=
  trivialEquiv_apply (Q (trivialEquiv.symm f)) x

/-- **The trivial line bundle has the same eigensections.** A section of `M × ℂ` is an eigenvector
of the operator corresponding to `P` exactly when it is one of `P`, read as a function. -/
@[simp]
theorem hasEigenvector_trivialLineBundleAlgEquiv_iff {z : ℂ}
    {s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); ℂ, Bundle.Trivial M ℂ⟯} :
    (trivialLineBundleAlgEquiv n M P).HasEigenvector z s ↔
      P.HasEigenvector z (trivialEquiv s) := by
  rw [Module.End.hasEigenvector_iff, Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff,
    Module.End.mem_eigenspace_iff, Ne, Ne, EmbeddingLike.map_eq_zero_iff]
  refine and_congr_left' ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
  · ext x
    simpa using congr($h x)

/-- **The trivial line bundle has the same eigenvalues.** -/
@[simp]
theorem hasEigenvalue_trivialLineBundleAlgEquiv_iff {z : ℂ} :
    (trivialLineBundleAlgEquiv n M P).HasEigenvalue z ↔ P.HasEigenvalue z := by
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · obtain ⟨s, hs⟩ := hz.exists_hasEigenvector
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (hasEigenvector_trivialLineBundleAlgEquiv_iff.1 hs)
  · obtain ⟨f, hf⟩ := hz.exists_hasEigenvector
    exact Module.End.hasEigenvalue_of_hasEigenvector (x := trivialEquiv.symm f)
      (hasEigenvector_trivialLineBundleAlgEquiv_iff.2 (by rwa [LinearEquiv.apply_symm_apply]))

variable [T2Space M]

/-- On the classical pseudodifferential operators of order `m`, the isomorphism of algebras
`TauCeti.trivialLineBundleAlgEquiv` is the continuous linear equivalence
`TauCeti.classicalPseudodifferentialOperators.trivialLineBundleCLE`. -/
theorem classicalPseudodifferentialOperators.coe_trivialLineBundleCLE_apply
    (P : classicalPseudodifferentialOperators (n := n) (M := M) m) :
    (trivialLineBundleCLE P).val = trivialLineBundleAlgEquiv n M P.val := by
  ext s x
  simp

/-- **The trivial line bundle has the same operators of order `m`.** -/
@[simp]
theorem trivialLineBundleAlgEquiv_mem_sectionClassicalPseudodifferentialOperators_iff :
    trivialLineBundleAlgEquiv n M P ∈ sectionClassicalPseudodifferentialOperators m ↔
      P ∈ classicalPseudodifferentialOperators m := by
  constructor
  · intro h
    obtain ⟨Q, hQ⟩ := classicalPseudodifferentialOperators.trivialLineBundleCLE.surjective ⟨_, h⟩
    have hQP := congrArg Subtype.val hQ
    rw [classicalPseudodifferentialOperators.coe_trivialLineBundleCLE_apply] at hQP
    exact (trivialLineBundleAlgEquiv n M).injective hQP ▸ Q.property
  · intro h
    rw [← classicalPseudodifferentialOperators.coe_trivialLineBundleCLE_apply ⟨P, h⟩]
    exact (classicalPseudodifferentialOperators.trivialLineBundleCLE ⟨P, h⟩).property

/-- **The trivial line bundle has the same operators of order `-∞`.** -/
@[simp]
theorem trivialLineBundleAlgEquiv_mem_sectionSmoothingPseudodifferentialOperators_iff :
    trivialLineBundleAlgEquiv n M P ∈ sectionSmoothingPseudodifferentialOperators ↔
      P ∈ smoothingPseudodifferentialOperators := by
  simp only [mem_sectionSmoothingPseudodifferentialOperators_iff,
    mem_smoothingPseudodifferentialOperators_iff,
    trivialLineBundleAlgEquiv_mem_sectionClassicalPseudodifferentialOperators_iff]

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]

/-- **The principal symbol on the trivial line bundle.** The principal symbol of order `m` of the
operator on the trivial line bundle corresponding to `P` is multiplication by the principal symbol
of `P`. -/
@[simp]
theorem sectionClassicalPrincipalSymbol_trivialLineBundleAlgEquiv (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol m (trivialLineBundleAlgEquiv n M P) x ξ =
      classicalPrincipalSymbol m P x ξ • LinearMap.id := by
  by_cases hP : P ∈ classicalPseudodifferentialOperators m
  · have : MemTrivializationAtlas (Bundle.Trivial.trivialization M ℂ) := ⟨mem_singleton _⟩
    have h : tsupport (1 : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) ⊆
        (Bundle.Trivial.trivialization M ℂ).baseSet := by
      rw [Bundle.Trivial.trivialization_baseSet]
      exact subset_univ _
    -- `P` is the matrix entry of the operator on sections in the global frame `1`.
    have hentry : sectionEntry (Bundle.Trivial.trivialization M ℂ) 1 h 1
        (Bundle.Trivial.trivialization M ℂ) 1 h (.id ℂ ℂ) (trivialLineBundleAlgEquiv n M P) =
          P := by
      ext f x
      simp
    refine LinearMap.ext_ring ?_
    have hσ := classicalPrincipalSymbol_sectionEntry
      (trivialLineBundleAlgEquiv_mem_sectionClassicalPseudodifferentialOperators_iff.2 hP)
      (Bundle.Trivial.trivialization M ℂ) 1 h (1 : ℂ) (Bundle.Trivial.trivialization M ℂ) 1 h
      (.id ℂ ℂ) x ξ
    rw [hentry] at hσ
    simpa using hσ.symm
  · rw [classicalPrincipalSymbol_of_notMem hP, sectionClassicalPrincipalSymbol_of_notMem
      (mt trivialLineBundleAlgEquiv_mem_sectionClassicalPseudodifferentialOperators_iff.1 hP),
      zero_smul]

/-- **The trivial line bundle has the same elliptic operators of order `m`.** -/
@[simp]
theorem isSectionClassicalElliptic_trivialLineBundleAlgEquiv_iff :
    IsSectionClassicalElliptic m (trivialLineBundleAlgEquiv n M P) ↔ IsClassicalElliptic m P := by
  simp only [isSectionClassicalElliptic_iff, isSectionClassicalEllipticAt_iff,
    isClassicalElliptic_iff, isClassicalEllipticAt_iff,
    sectionClassicalPrincipalSymbol_trivialLineBundleAlgEquiv]
  refine forall₃_congr fun x ξ _ ↦ ⟨fun h h0 ↦ ?_, fun h ↦ ?_⟩
  · rw [h0, zero_smul] at h
    exact one_ne_zero (α := ℂ) (h.1 rfl)
  · exact (LinearEquiv.smulOfNeZero ℂ ℂ _ h).bijective

end TauCeti
