/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Representative
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.Span.Flip
import TauCeti.RepresentationTheory.Continuous.GFinite.Model

/-!
# Representative functions are the translation-finite functions

The right translates `f (· * g)` of a representative function `f` on a topological monoid `G` span a
finite-dimensional space, and so do its left translates. This file proves the converses: a
continuous function on `G` with either property is a representative function. So `𝓡(G)` can be
described without mentioning representations.

If the right translates of `f` span a finite-dimensional space `W`, then `G` acts on `W` by right
translation, and `f (g) = ev₁ (g • f)` is a matrix coefficient of this representation. It is
continuous even if the multiplication of `G` is only separately continuous, because the point
evaluations span the dual of `W`. The left translates `f (g * ·)` and the right translates
`f (· * h)` are the rows and the columns of the function `(g, h) ↦ f (g * h)`, so they span spaces
which are finite-dimensional together.

## Main statements

* `TauCeti.mem_representativeSubmodule_iff_finiteDimensional_span_range_comp_mulRight`: the
  representative functions are those whose right translates span a finite-dimensional space.
* `TauCeti.mem_representativeSubmodule_iff_finiteDimensional_span_range_comp_mulLeft`: the same for
  left translates.

## References

* T. Bröcker, T. tom Dieck, *Representations of Compact Lie Groups*, Chapter III, Section 1.
-/

public section

open _root_.ContRepresentation

open scoped InnerProductSpace

namespace TauCeti

variable {𝕜 G : Type*} [RCLike 𝕜] [Monoid G] [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- **The representative functions are the continuous functions whose right translates span a
finite-dimensional space.** -/
theorem mem_representativeSubmodule_iff_finiteDimensional_span_range_comp_mulRight {f : C(G, 𝕜)} :
    f ∈ representativeSubmodule 𝕜 G ↔ FiniteDimensional 𝕜
      (Submodule.span 𝕜 (Set.range fun g : G => f.comp (ContinuousMap.mulRight g))) := by
  refine ⟨finiteDimensional_span_range_comp_mulRight, fun hf ↦ ?_⟩
  -- `f` lies in a finite-dimensional subrepresentation `W` of the right regular representation.
  let ρ : Representation 𝕜 G C(G, 𝕜) :=
    { toFun g :=
        { toFun a := a.comp (ContinuousMap.mulRight g)
          map_add' _ _ := rfl
          map_smul' _ _ := rfl }
      map_one' := by ext; simp
      map_mul' g h := by ext; simp [mul_assoc] }
  obtain ⟨W, _, hfW⟩ := (ρ.isGFinite_iff_exists_subrepresentation f).1 ((ρ.isGFinite_iff f).2 hf)
  -- The functionals on `W` are combinations of evaluations at points `h`, for which the matrix
  -- coefficient at `v ∈ W` is `g ↦ v (h * g)`. So all matrix coefficients are continuous.
  have hcont (l : Module.Dual 𝕜 W.toSubmodule) (v : W.toSubmodule) :
      Continuous fun g ↦ l (W.toRepresentation g v) := by
    have hl : l ∈ Submodule.span 𝕜 (Set.range fun h : G ↦
        (ContinuousMap.evalCLM 𝕜 h).toLinearMap ∘ₗ W.toSubmodule.subtype) := by
      refine FiniteDimensional.mem_span_of_iInf_ker_le_ker (𝕜 := 𝕜) (E := W.toSubmodule)
        fun u hu ↦ ?_
      have : u = 0 := Subtype.ext <| ContinuousMap.ext fun h ↦ by
        simpa using (Submodule.mem_iInf _).1 hu h
      simp [this]
    induction hl using Submodule.span_induction with
    | mem l hl =>
      obtain ⟨h, rfl⟩ := hl
      have hv (g : G) : ((ContinuousMap.evalCLM 𝕜 h).toLinearMap ∘ₗ W.toSubmodule.subtype)
          (W.toRepresentation g v) = (v : C(G, 𝕜)) (h * g) := by
        simp [ρ]
      simp only [hv]
      exact (v : C(G, 𝕜)).continuous.comp (continuous_const_mul h)
    | zero => exact continuous_const
    | add l l' _ _ h h' => exact (h.add h').congr fun _ ↦ (LinearMap.add_apply l l' _).symm
    | smul c l _ h => exact (h.const_smul c).congr fun _ ↦ (LinearMap.smul_apply c l _).symm
  obtain ⟨T, π, hπ, hT⟩ :=
    Representation.exists_equiv_contRepresentation_euclideanSpace_of_continuous
      (V := W.toSubmodule) W.toRepresentation hcont
  -- `f g` is the value at `1` of `ρ g f`, which is a linear functional of `π g (T f)`.
  let ℓ : EuclideanSpace 𝕜 (Fin _) →ₗ[𝕜] 𝕜 :=
    (ContinuousMap.evalCLM 𝕜 (1 : G)).toLinearMap ∘ₗ W.toSubmodule.subtype ∘ₗ T.symm.toLinearMap
  have hℓ (g : G) : f g = ℓ (π g (T ⟨f, hfW⟩)) := by simp [ℓ, hT, ρ]
  let w := (InnerProductSpace.toDual 𝕜 _).symm ℓ.toContinuousLinearMap
  have h : f = star (matrixCoeff π hπ (T ⟨f, hfW⟩) w) := by
    ext g
    simp [hℓ, w]
  rw [h]
  exact star_mem_representativeSubmodule (matrixCoeff_mem_representativeSubmodule π hπ _ _)

/-- **The representative functions are the continuous functions whose left translates span a
finite-dimensional space.** -/
theorem mem_representativeSubmodule_iff_finiteDimensional_span_range_comp_mulLeft {f : C(G, 𝕜)} :
    f ∈ representativeSubmodule 𝕜 G ↔ FiniteDimensional 𝕜
      (Submodule.span 𝕜 (Set.range fun g : G => f.comp (ContinuousMap.mulLeft g))) := by
  refine ⟨fun hf ↦ finiteDimensional_span_range_comp_mulLeft hf id, fun hf ↦ ?_⟩
  rw [mem_representativeSubmodule_iff_finiteDimensional_span_range_comp_mulRight]
  -- The left and the right translates are the rows and the columns of `(g, h) ↦ f (g * h)`.
  let c : C(G, 𝕜) →ₗ[𝕜] G → 𝕜 := FunLike.coeLinearMap 𝕜 C(G, 𝕜)
  have hc : Function.Injective c := DFunLike.coe_injective
  have hrow : (Submodule.span 𝕜 (Set.range fun g h ↦ f (g * h))).FG := by
    have := ((Submodule.fg_iff_finiteDimensional _).2 hf).map c
    rwa [Submodule.map_span, ← Set.range_comp] at this
  let S := Submodule.span 𝕜 (Set.range fun g : G => f.comp (ContinuousMap.mulRight g))
  have hS : FiniteDimensional 𝕜 (S.map c) := by
    rw [Submodule.map_span, ← Set.range_comp]
    exact (Submodule.fg_iff_finiteDimensional _).1 (fg_span_range_flip hrow)
  exact .of_injective (c.submoduleMap S) fun _ _ h ↦ Subtype.ext <| hc <| by
    simpa only [LinearMap.submoduleMap_coe_apply] using congrArg Subtype.val h

end TauCeti
