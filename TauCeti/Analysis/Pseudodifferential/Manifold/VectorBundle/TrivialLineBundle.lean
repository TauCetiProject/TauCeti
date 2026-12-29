/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Topology
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Trivial

/-!
# Pseudodifferential operators on functions as operators on the trivial line bundle

Let `M` be a manifold modelled on `ℝⁿ`. The complex-valued smooth functions on `M` are the smooth
sections of the trivial line bundle `M × ℂ` (`ContMDiffSection.trivialEquiv`). This file shows that,
under this identification, the classical pseudodifferential operators of order `m` on functions are
the classical pseudodifferential operators of order `m` from the trivial line bundle to itself, with
the same topology (`TauCeti.classicalPseudodifferentialOperators.trivialLineBundleCLE`). Statements
on operators between vector bundles thus contain the statements on operators on functions.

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

/-- The constant cutoff `1` is supported in the base set of the global trivialization. -/
private theorem tsupport_one_subset : tsupport (1 : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) ⊆
    (Bundle.Trivial.trivialization M ℂ).baseSet :=
  subset_univ _

/-- The frame coefficient of a section of the trivial line bundle in the global frame `1` is the
section, read as a function. -/
private theorem cutoffFrameCoeff_trivialization
    [MemTrivializationAtlas (Bundle.Trivial.trivialization M ℂ)]
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); ℂ, Bundle.Trivial M ℂ⟯) :
    (Bundle.Trivial.trivialization M ℂ).cutoffFrameCoeff 1 tsupport_one_subset (.id ℂ ℂ) s =
      trivialEquiv s :=
  ContMDiffMap.ext fun x ↦ by
    rw [Trivialization.cutoffFrameCoeff_apply]
    simp

/-- A function `f`, read as a section of the trivial line bundle, is `f` times the global frame
`1`. -/
private theorem smul_cutoffFrameSection_trivialization
    [MemTrivializationAtlas (Bundle.Trivial.trivialization M ℂ)]
    (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    f • (Bundle.Trivial.trivialization M ℂ).cutoffFrameSection 1 tsupport_one_subset (1 : ℂ) =
      trivialEquiv.symm f :=
  ContMDiffSection.ext fun x ↦ by
    rw [ContMDiffSection.smul_apply_of_normedAlgebra, Trivialization.cutoffFrameSection_apply]
    simp

variable [T2Space M] {m : ℝ}

/-- **Operators on functions are operators on the trivial line bundle.** The classical
pseudodifferential operators of order `m` on the complex-valued smooth functions on `M` are
continuously linearly equivalent to those from the trivial line bundle `M × ℂ` to itself: `P`
corresponds to the operator `s ↦ P s`, where sections are read as functions. -/
def trivialLineBundleCLE :
    classicalPseudodifferentialOperators (n := n) (M := M) m ≃L[ℂ]
      sectionClassicalPseudodifferentialOperators (n := n) (V := ℂ) (E := Bundle.Trivial M ℂ)
        (W := ℂ) (F := Bundle.Trivial M ℂ) m :=
  have : MemTrivializationAtlas (Bundle.Trivial.trivialization M ℂ) := ⟨mem_singleton _⟩
  { toFun P := ⟨_,
      toSpanSingleton_comp_comp_cutoffFrameCoeff_mem_sectionClassicalPseudodifferentialOperators
        P.property (Bundle.Trivial.trivialization M ℂ) 1 tsupport_one_subset (.id ℂ ℂ)
        (trivialConst 𝓘(ℝ, CoordinateSpace n) M ∞ (1 : ℂ))⟩
    invFun := sectionClassicalPseudodifferentialOperators.entry
      (Bundle.Trivial.trivialization M ℂ) 1 tsupport_one_subset 1
      (Bundle.Trivial.trivialization M ℂ) 1 tsupport_one_subset (.id ℂ ℂ)
    map_add' P Q := by ext; simp
    map_smul' c P := by ext; simp
    left_inv P := by
      ext f x
      rw [sectionClassicalPseudodifferentialOperators.coe_entry_apply,
        sectionEntry_apply_eq_cutoffFrameCoeff, cutoffFrameCoeff_trivialization,
        smul_cutoffFrameSection_trivialization]
      simp [cutoffFrameCoeff_trivialization]
    right_inv Q := by
      ext s x
      simp only [LinearMap.comp_apply, cutoffFrameCoeff_trivialization]
      rw [sectionClassicalPseudodifferentialOperators.coe_entry_apply,
        sectionEntry_apply_eq_cutoffFrameCoeff, cutoffFrameCoeff_trivialization,
        smul_cutoffFrameSection_trivialization]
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
  simp [trivialLineBundleCLE, cutoffFrameCoeff_trivialization]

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
