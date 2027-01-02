/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable
import TauCeti.Analysis.CStarAlgebra.CohenFactorization
import TauCeti.Analysis.CStarAlgebra.Hom
import TauCeti.Analysis.Normed.Operator.Completion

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

## References

* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapter 2.
-/

public section

open Filter TauCeti Topology UniformSpace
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

/-- The action of `B` by the operators `φ b` on the completion of `F`, as a bounded bilinear map. -/
private noncomputable def completionAction {A B F : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [NonUnitalCStarAlgebra B] [NormedAddCommGroup F]
    [NormedSpace ℂ F] [SMul A F] [CStarModule A F] (φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F) :
    B →L[ℂ] Completion F →L[ℂ] Completion F :=
  LinearMap.mkContinuous
    { toFun b := (φ b).toContinuousLinearMap.completion
      map_add' b c := by
        ext y
        induction y using Completion.induction_on with
        | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
        | ih y => simp [ContinuousLinearMap.completion_apply_coe, Completion.coe_add]
      map_smul' c b := by
        ext y
        induction y using Completion.induction_on with
        | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
        | ih y => simp [ContinuousLinearMap.completion_apply_coe, Completion.coe_smul] }
    1 fun b ↦ by simpa using NonUnitalStarAlgHom.norm_apply_le_of_normedStarGroup φ b

private theorem completionAction_coe {A B F : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [NonUnitalCStarAlgebra B] [NormedAddCommGroup F]
    [NormedSpace ℂ F] [SMul A F] [CStarModule A F] (φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F) (b : B)
    (y : F) : completionAction φ b (y : Completion F) = (φ b y : F) := by
  simp [completionAction, ContinuousLinearMap.completion_apply_coe]

/-- Let `e` be a net in `B` with `e * b → b` for all `b : B`. A left action `φ` on a Hilbert
C⋆-module is nondegenerate exactly when `φ e` converges pointwise to the identity. Neither
boundedness of the net nor completeness of the module is assumed: by Cohen–Hewitt factorization,
every vector of `F` has the form `φ b z` with `z` in the completion of `F`. -/
theorem isNondegenerateAction_iff_tendsto {A B F : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [NonUnitalCStarAlgebra B] [NormedAddCommGroup F]
    [NormedSpace ℂ F] [SMul A F] [CStarModule A F] {φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F}
    {l : Filter B} [l.NeBot] (hl : ∀ b, Tendsto (· * b) l (𝓝 b)) :
    φ.IsNondegenerateAction ↔ ∀ y, Tendsto (fun e ↦ φ e y) l (𝓝 y) := by
  refine ⟨fun hφ y ↦ ?_, fun h y ↦ mem_closure_of_tendsto (h y) (.of_forall fun e ↦
    Submodule.subset_span ⟨(e, y), rfl⟩)⟩
  have hmul (b c : B) (z : Completion F) :
      completionAction φ (b * c) z = completionAction φ b (completionAction φ c z) := by
    induction z using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih z => simp [completionAction_coe, mul_apply_eq_comp]
  have hy : (y : Completion F) ∈ (completionAction φ).essentialSubmodule := by
    refine closure_minimal (SetLike.coe_subset_coe.mpr <| Submodule.span_le
      (p := (completionAction φ).essentialSubmodule.comap
        (Completion.toComplₗᵢ (𝕜 := ℂ) (E := F)).toLinearMap) |>.mpr ?_)
      ((completionAction φ).isClosed_essentialSubmodule.preimage (Completion.continuous_coe F))
      (hφ y)
    rintro _ ⟨⟨b, w⟩, rfl⟩
    simpa [completionAction_coe] using (completionAction φ).apply_mem_essentialSubmodule b w
  obtain ⟨b, z, -, -, -, hz⟩ :=
    (completionAction φ).exists_norm_le_one_apply_eq_of_mem_essentialSubmodule hmul hy one_pos
  rw [(Completion.isUniformInducing_coe F).isInducing.tendsto_nhds_iff]
  have hlim := (((completionAction φ).continuous.clm_apply (continuous_const (y := z))).tendsto
    b).comp (hl b)
  simpa [Function.comp_def, hmul, hz, completionAction_coe] using hlim

end NonUnitalStarAlgHom
