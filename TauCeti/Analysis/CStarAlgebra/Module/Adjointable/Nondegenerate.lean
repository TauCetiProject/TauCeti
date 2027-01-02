/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Compact
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Complex.Basic
import TauCeti.Analysis.CStarAlgebra.CohenFactorization
import TauCeti.Analysis.CStarAlgebra.Hom

/-!
# Nondegenerate left actions on Hilbert C⋆-modules

A left action of `B` on a Hilbert `A`-module `F` is a `⋆`-homomorphism
`φ : B →⋆ₙₐ[ℂ] TauCeti.AdjointableMap A F F`; with it, `(F, φ)` is a `B`–`A` correspondence. The
action is *nondegenerate* when the vectors `φ b y` span a dense subspace of `F`. This is the
Hilbert-module counterpart of `NonUnitalStarAlgHom.IsNondegenerate` for representations on a
Hilbert space.

## Main declarations

* `NonUnitalStarAlgHom.IsNondegenerateAction`: the span of the `φ b y` is dense in `F`, with
  `isNondegenerateAction_iff_dense` and `isNondegenerateAction_iff` for the closure form.
* `NonUnitalStarAlgHom.isNondegenerateAction_iff_tendsto`: nondegeneracy means that the operators
  `φ e` converge pointwise to the identity along a left approximate unit, bounded or not.
* `NonUnitalStarAlgHom.IsNondegenerateAction.tendsto_comp_of_mem_compactOperator`: then `φ e ∘ T`
  converges to `T` in norm for every module-compact operator `T`.
* `NonUnitalStarAlgHom.isNondegenerateAction_compToAdjointableMap_iff`: for a representation on a
  Hilbert space, the two notions of nondegeneracy agree.

## References

* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapter 2.
-/

public section

open Filter TauCeti Topology
open scoped CStarAlgebra

namespace NonUnitalStarAlgHom

variable {A B F : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A] [StarModule ℂ A]
  [PartialOrder A] [Norm A] [NonUnitalNonAssocSemiring B] [Module ℂ B] [Star B]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]

/-- A left action `φ` of `B` on a Hilbert `A`-module `F` is *nondegenerate* when the vectors
`φ b y` span a dense subspace of `F`. -/
def IsNondegenerateAction (φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F) : Prop :=
  Dense (Submodule.span ℂ (Set.range fun p : B × F => φ p.1 p.2) : Set F)

variable {φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F}

/-- Unfolding lemma: nondegeneracy is density of the span of the vectors `φ b y`. -/
theorem isNondegenerateAction_iff_dense :
    φ.IsNondegenerateAction ↔
      Dense (Submodule.span ℂ (Set.range fun p : B × F => φ p.1 p.2) : Set F) :=
  Iff.rfl

/-- A left action is nondegenerate exactly when the closed span of the vectors `φ b y` is the
whole module. -/
theorem isNondegenerateAction_iff :
    φ.IsNondegenerateAction ↔
      (Submodule.span ℂ (Set.range fun p : B × F => φ p.1 p.2)).topologicalClosure = ⊤ :=
  Submodule.dense_iff_topologicalClosure_eq_top

/-- A left action `φ` is nondegenerate as soon as some family of vectors of the form `φ b y` spans a
dense subspace. -/
theorem IsNondegenerateAction.of_dense_span_range {ι : Type*} {b : ι → B} {y : ι → F}
    (h : Dense (Submodule.span ℂ (Set.range fun i ↦ φ (b i) (y i)) : Set F)) :
    φ.IsNondegenerateAction :=
  isNondegenerateAction_iff_dense.mpr <| h.mono <| Submodule.span_mono <| by
    rintro _ ⟨i, rfl⟩
    exact ⟨(b i, y i), rfl⟩

open scoped ComplexOrder WithCStarModule in
/-- A representation `π` on a Hilbert space `H`, as an action on the Hilbert C⋆-module `H` over `ℂ`,
is nondegenerate exactly when the vectors `π b x` span a dense subspace of `H`. This is
nondegeneracy of `π` (`NonUnitalStarAlgHom.isNondegenerate_iff_dense`). -/
theorem isNondegenerateAction_compToAdjointableMap_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {π : B →⋆ₙₐ[ℂ] (H →L[ℂ] H)} :
    π.compToAdjointableMap.IsNondegenerateAction ↔
      Dense (Submodule.span ℂ (⋃ b, Set.range (π b)) : Set H) := by
  have h : (Set.range fun p : B × H => π.compToAdjointableMap p.1 p.2) = ⋃ b, Set.range (π b) :=
    Set.ext fun _ => by simp [Prod.exists]
  rw [isNondegenerateAction_iff_dense, h]

/-- Let `e` be a net in `B` with `e * b → b` for all `b : B`. A left action `φ` on a Hilbert
C⋆-module is nondegenerate exactly when `φ e` converges pointwise to the identity. Neither
boundedness of the net nor completeness of the module is assumed. -/
theorem isNondegenerateAction_iff_tendsto {A B F : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [NonUnitalCStarAlgebra B] [NormedAddCommGroup F]
    [NormedSpace ℂ F] [SMul A F] [CStarModule A F] {φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F}
    {l : Filter B} [l.NeBot] (hl : ∀ b, Tendsto (· * b) l (𝓝 b)) :
    φ.IsNondegenerateAction ↔ ∀ y, Tendsto (fun e ↦ φ e y) l (𝓝 y) := by
  refine ⟨fun hφ y ↦ ?_, fun h y ↦ mem_closure_of_tendsto (h y) (.of_forall fun e ↦
    Submodule.subset_span ⟨(e, y), rfl⟩)⟩
  let L : B →L[ℂ] F →L[ℂ] F :=
    AdjointableMap.toContinuousLinearMapₗᵢ.toContinuousLinearMap ∘L φ.toContinuousLinearMap
  have hy : y ∈ L.essentialSubmodule := by
    rw [ContinuousLinearMap.essentialSubmodule_eq_topologicalClosure_span]
    have h : Dense (Submodule.span ℂ (Set.range fun p : B × F ↦ L p.1 p.2) : Set F) := by
      simpa [L] using isNondegenerateAction_iff_dense.mp hφ
    exact h y
  simpa [L] using L.tendsto_apply_of_mem_essentialSubmodule_of_tendsto_mul_right
    (fun b c z ↦ by simp [L, mul_apply_eq_comp]) hl hy

/-- Let `φ` be a nondegenerate left action of `B` on `F` and `e` a net in `B` with `e * b → b` for
all `b : B`. Then `φ e ∘ T → T` in norm for every module-compact `T : E → F`. Neither boundedness of
the net nor completeness of the modules is assumed. -/
theorem IsNondegenerateAction.tendsto_comp_of_mem_compactOperator {A B E F : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [NonUnitalCStarAlgebra B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]
    {φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F} (hφ : φ.IsNondegenerateAction) {l : Filter B}
    (hl : ∀ b, Tendsto (· * b) l (𝓝 b)) {T : AdjointableMap A E F}
    (hT : T ∈ AdjointableMap.compactOperator A E F) :
    Tendsto (fun e ↦ (φ e).comp T) l (𝓝 T) := by
  -- `B` acts on `AdjointableMap A E F` by composition, and `T` is in the essential submodule.
  let L : B →L[ℂ] AdjointableMap A E F →L[ℂ] AdjointableMap A E F :=
    AdjointableMap.compL ∘L φ.toContinuousLinearMap
  have hTL : T ∈ L.essentialSubmodule := by
    refine (AdjointableMap.compactOperator_le_iff L.isClosed_essentialSubmodule).mpr
      (fun x y ↦ AdjointableMap.rankOne_mem_of_dense_span L.isClosed_essentialSubmodule
        (isNondegenerateAction_iff_dense.mp hφ) y ?_ x) hT
    rintro _ ⟨⟨b, z⟩, rfl⟩
    simpa [L] using L.apply_mem_essentialSubmodule b (AdjointableMap.rankOne A z y)
  simpa [L] using L.tendsto_apply_of_mem_essentialSubmodule_of_tendsto_mul_right
    (fun a b S ↦ by simp [L, AdjointableMap.mul_def, AdjointableMap.comp_assoc]) hl hTL

end NonUnitalStarAlgHom
