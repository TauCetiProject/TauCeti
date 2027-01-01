/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.FilteredAlgebra.PrincipalSymbol
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.FilteredAlgebra.PrincipalSymbol
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.TrivialLineBundle
import Mathlib.RingTheory.Congruence.Hom

/-!
# The full symbol algebra of functions is that of the trivial line bundle

Let `M` be a manifold modelled on `ℝⁿ`. Reading the complex-valued smooth functions on `M` as the
smooth sections of the trivial line bundle `M × ℂ` identifies the linear operators on the two spaces
(`TauCeti.trivialLineBundleAlgEquiv`), and it preserves and reflects every order. So it restricts to
an isomorphism of the algebras `Ψ^ℝ` of classical pseudodifferential operators of all real orders
(`TauCeti.classicalPseudodifferentialRealOrderAlgebraEquivTrivialLineBundle`), and since it
identifies the operators of order `-∞`, it descends to an isomorphism of the full symbol algebras
`Ψ^ℝ / Ψ^{-∞}` (`TauCeti.classicalFullSymbolAlgebraEquivTrivialLineBundle`).

This isomorphism preserves and reflects the order of a full symbol
(`TauCeti.classicalFullSymbolAlgebraEquivTrivialLineBundle_mem_fullSymbolsOfOrder_iff`), and it
turns the principal symbol of a full symbol of order `m` into multiplication by it
(`TauCeti.sectionClassicalFullSymbolPrincipalSymbol_trivialLineBundle`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985, §18.1,
  Definitions 18.1.20 and 18.1.32.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]

/-- **The trivial line bundle has the same operators of real orders.** An operator on functions is a
finite sum of classical operators of arbitrary real orders exactly when the corresponding operator
on the trivial line bundle is. -/
@[simp]
theorem trivialLineBundleAlgEquiv_mem_sectionClassicalPseudodifferentialRealOrderAlgebra_iff
    {P : Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} :
    trivialLineBundleAlgEquiv n M P ∈
        sectionClassicalPseudodifferentialRealOrderAlgebra n M ℂ (Bundle.Trivial M ℂ) ↔
      P ∈ classicalPseudodifferentialRealOrderAlgebra n M := by
  have h (m : ℝ) : sectionClassicalPseudodifferentialOperators (n := n) (V := ℂ)
      (E := Bundle.Trivial M ℂ) (W := ℂ) (F := Bundle.Trivial M ℂ) m =
        (classicalPseudodifferentialOperators m).map
          (trivialLineBundleAlgEquiv n M).toLinearEquiv.toLinearMap := by
    ext Q
    obtain ⟨P, rfl⟩ := (trivialLineBundleAlgEquiv n M).surjective Q
    simp
  rw [mem_sectionClassicalPseudodifferentialRealOrderAlgebra_iff,
    sectionClassicalPseudodifferentialRealOrderOperators_eq_iSup,
    mem_classicalPseudodifferentialRealOrderAlgebra_iff]
  simp_rw [h, ← Submodule.map_iSup]
  exact (trivialLineBundleAlgEquiv n M).injective.mem_set_image

variable (n M) in
/-- The isomorphism from the algebra `Ψ^ℝ` of the classical pseudodifferential operators of all real
orders on functions to that of the trivial line bundle `M × ℂ`, which reads sections as
functions. -/
def classicalPseudodifferentialRealOrderAlgebraEquivTrivialLineBundle :
    classicalPseudodifferentialRealOrderAlgebra n M ≃ₐ[ℂ]
      sectionClassicalPseudodifferentialRealOrderAlgebra n M ℂ (Bundle.Trivial M ℂ) :=
  ((trivialLineBundleAlgEquiv n M).subalgebraMap _).trans <| Subalgebra.equivOfEq _ _ <| by
    ext Q
    obtain ⟨P, rfl⟩ := (trivialLineBundleAlgEquiv n M).surjective Q
    simp [Subalgebra.mem_map]

@[simp]
theorem coe_classicalPseudodifferentialRealOrderAlgebraEquivTrivialLineBundle_apply
    (P : classicalPseudodifferentialRealOrderAlgebra n M) :
    (classicalPseudodifferentialRealOrderAlgebraEquivTrivialLineBundle n M P).val =
      trivialLineBundleAlgEquiv n M P.val :=
  (rfl)

@[simp]
theorem coe_classicalPseudodifferentialRealOrderAlgebraEquivTrivialLineBundle_symm_apply
    (Q : sectionClassicalPseudodifferentialRealOrderAlgebra n M ℂ (Bundle.Trivial M ℂ)) :
    ((classicalPseudodifferentialRealOrderAlgebraEquivTrivialLineBundle n M).symm Q).val =
      (trivialLineBundleAlgEquiv n M).symm Q.val := by
  rw [AlgEquiv.eq_symm_apply,
    ← coe_classicalPseudodifferentialRealOrderAlgebraEquivTrivialLineBundle_apply,
    AlgEquiv.apply_symm_apply]

variable (n M) in
/-- **The full symbol algebra of functions is that of the trivial line bundle.** The isomorphism
`Ψ^ℝ / Ψ^{-∞} ≃ Ψ^ℝ(M × ℂ) / Ψ^{-∞}(M × ℂ)` induced by reading sections as functions. -/
def classicalFullSymbolAlgebraEquivTrivialLineBundle :
    ClassicalFullSymbolAlgebra n M ≃ₐ[ℂ]
      SectionClassicalFullSymbolAlgebra n M ℂ (Bundle.Trivial M ℂ) :=
  RingCon.congrₐ ℂ (classicalPseudodifferentialRealOrderAlgebraEquivTrivialLineBundle n M) <| by
    ext P Q
    refine Iff.trans ?_ (RingCon.comap_rel
      (f := classicalPseudodifferentialRealOrderAlgebraEquivTrivialLineBundle n M)).symm
    simp only [TwoSidedIdeal.rel_iff, mem_smoothingPseudodifferentialTwoSidedIdeal_iff,
      mem_sectionSmoothingPseudodifferentialTwoSidedIdeal_iff, Subalgebra.coe_sub,
      coe_classicalPseudodifferentialRealOrderAlgebraEquivTrivialLineBundle_apply, ← map_sub,
      trivialLineBundleAlgEquiv_mem_sectionSmoothingPseudodifferentialOperators_iff]

/-- The full symbol of `P` corresponds to the full symbol of the operator on the trivial line bundle
corresponding to `P`. -/
@[simp]
theorem classicalFullSymbolAlgebraEquivTrivialLineBundle_classicalFullSymbol
    (P : classicalPseudodifferentialRealOrderAlgebra n M) :
    classicalFullSymbolAlgebraEquivTrivialLineBundle n M (classicalFullSymbol n M P) =
      sectionClassicalFullSymbol n M ℂ (Bundle.Trivial M ℂ)
        (classicalPseudodifferentialRealOrderAlgebraEquivTrivialLineBundle n M P) := by
  rw [classicalFullSymbol_apply, sectionClassicalFullSymbol_apply,
    classicalFullSymbolAlgebraEquivTrivialLineBundle, RingCon.congrₐ_mk]

/-- The full symbol of an operator `Q` on the trivial line bundle corresponds to the full symbol of
the operator on functions corresponding to `Q`. -/
@[simp]
theorem classicalFullSymbolAlgebraEquivTrivialLineBundle_symm_sectionClassicalFullSymbol
    (Q : sectionClassicalPseudodifferentialRealOrderAlgebra n M ℂ (Bundle.Trivial M ℂ)) :
    (classicalFullSymbolAlgebraEquivTrivialLineBundle n M).symm
        (sectionClassicalFullSymbol n M ℂ (Bundle.Trivial M ℂ) Q) =
      classicalFullSymbol n M
        ((classicalPseudodifferentialRealOrderAlgebraEquivTrivialLineBundle n M).symm Q) := by
  rw [AlgEquiv.symm_apply_eq, classicalFullSymbolAlgebraEquivTrivialLineBundle_classicalFullSymbol,
    AlgEquiv.apply_symm_apply]

variable {m : ℝ}

/-- **Functions and the trivial line bundle have the same full symbols of order `m`.** -/
@[simp]
theorem classicalFullSymbolAlgebraEquivTrivialLineBundle_mem_fullSymbolsOfOrder_iff
    {a : ClassicalFullSymbolAlgebra n M} :
    classicalFullSymbolAlgebraEquivTrivialLineBundle n M a ∈
        sectionClassicalFullSymbolsOfOrder n M ℂ (Bundle.Trivial M ℂ) m ↔
      a ∈ classicalFullSymbolsOfOrder n M m := by
  obtain ⟨P, rfl⟩ := classicalFullSymbol_surjective a
  simp

/-- **The principal symbol of a full symbol of the trivial line bundle.** The principal symbol of
the full symbol of order `m` of the trivial line bundle corresponding to `a` is multiplication by
the principal symbol of `a`. -/
theorem sectionClassicalFullSymbolPrincipalSymbol_trivialLineBundle
    (a : classicalFullSymbolsOfOrder n M m) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    (sectionClassicalFullSymbolPrincipalSymbol n M ℂ (Bundle.Trivial M ℂ) m
      ⟨classicalFullSymbolAlgebraEquivTrivialLineBundle n M a.val,
        classicalFullSymbolAlgebraEquivTrivialLineBundle_mem_fullSymbolsOfOrder_iff.2
          a.property⟩).val x ξ =
      (classicalFullSymbolPrincipalSymbol n M m a).val x ξ • LinearMap.id := by
  obtain ⟨P, rfl⟩ := classicalFullSymbolLinearMap_surjective a
  have h : (⟨classicalFullSymbolAlgebraEquivTrivialLineBundle n M
      (classicalFullSymbolLinearMap n M m P).val,
        classicalFullSymbolAlgebraEquivTrivialLineBundle_mem_fullSymbolsOfOrder_iff.2
          (classicalFullSymbolLinearMap n M m P).property⟩ :
        sectionClassicalFullSymbolsOfOrder n M ℂ (Bundle.Trivial M ℂ) m) =
      sectionClassicalFullSymbolLinearMap n M ℂ (Bundle.Trivial M ℂ) m
        ⟨trivialLineBundleAlgEquiv n M P.val,
          trivialLineBundleAlgEquiv_mem_sectionClassicalPseudodifferentialOperators_iff.2
            P.property⟩ := by
    refine Subtype.ext <| (congrArg (classicalFullSymbolAlgebraEquivTrivialLineBundle n M)
      (coe_classicalFullSymbolLinearMap_apply P)).trans ?_
    rw [coe_sectionClassicalFullSymbolLinearMap_apply,
      classicalFullSymbolAlgebraEquivTrivialLineBundle_classicalFullSymbol]
    exact congrArg _ (Subtype.ext
      (coe_classicalPseudodifferentialRealOrderAlgebraEquivTrivialLineBundle_apply _))
  rw [h, sectionClassicalFullSymbolPrincipalSymbol_sectionClassicalFullSymbolLinearMap,
    classicalFullSymbolPrincipalSymbol_classicalFullSymbolLinearMap,
    coe_sectionClassicalPrincipalSymbolLinearMap_apply, coe_classicalPrincipalSymbolLinearMap_apply,
    sectionClassicalPrincipalSymbol_trivialLineBundleAlgEquiv]

end TauCeti
