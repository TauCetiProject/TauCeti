/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
import TauCeti.Geometry.Manifold.VectorBundle.Section.FiniteSpan
import TauCeti.Geometry.Manifold.VectorBundle.Section.Generic
import TauCeti.Geometry.Manifold.VectorBundle.Section.SmoothZero

/-!
# Zero sets of generic sections as embedded submanifolds

A smooth real vector bundle `V` over a closed manifold `M` has a smooth section `s` which is
transverse to the zero section: its linearization at every zero is surjective. The zero set of such
a section is a smooth submanifold of codimension the rank of `V`, whose tangent space at a zero is
the kernel of the linearization. `TauCeti.exists_contMDiffSection_smoothEmbedding_zero` records this
with the inclusion of the zero set as a `TauCeti.SmoothEmbedding`.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer, 1982, Section 12.
-/

public section

open Bundle Module Set Function
open scoped Manifold ContDiff

namespace TauCeti

variable {E M F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]

variable (V Y) in
/-- **A smooth vector bundle over a closed manifold has a section with embedded zero set**: there is
a smooth section `s` with surjective linearization at every zero, whose zero set is a smooth
manifold modelled on `Y`, for `dim Y + rank V = dim M`. Its inclusion `f` is a smooth embedding, and
the image of the tangent space of the zero set under `df` is the kernel of the linearization. -/
theorem exists_contMDiffSection_smoothEmbedding_zero
    (hY : finrank ℝ Y + finrank ℝ F = finrank ℝ E) :
    ∃ (s : ContMDiffSection 𝓘(ℝ, E) F ∞ V) (_ : ChartedSpace Y {x | s x = 0})
      (_ : IsManifold 𝓘(ℝ, Y) ∞ {x | s x = 0})
      (f : SmoothEmbedding 𝓘(ℝ, Y) 𝓘(ℝ, E) ∞ {x | s x = 0} M),
      ⇑f = Subtype.val ∧
      (∀ x, s x = 0 → Surjective (sectionLinearization (F := F) 𝓘(ℝ, E) id s x)) ∧
      ∀ z, (mfderiv 𝓘(ℝ, Y) 𝓘(ℝ, E) f z).range =
        (sectionLinearization (F := F) 𝓘(ℝ, E) id s (f z)).ker := by
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  obtain ⟨m, t, hspan⟩ :=
    exists_fin_spanning_contMDiffSection (n := ∞) (I := 𝓘(ℝ, E)) (F := F) (V := V)
  obtain ⟨a, ha⟩ := (ContMDiffSection.dense_setOf_isRegular_affineFamily 0 t hspan).nonempty
  let s := ContMDiffSection.affineFamily 0 t a
  have hreg : ∀ x, s x = 0 → Surjective (sectionLinearization (F := F) 𝓘(ℝ, E) id s x) :=
    isRegularSectionParameter_iff.1 ha
  -- The kernels of the linearizations at the zeros have the dimension of `Y`.
  have hker (x : M) (hx : s x = 0) :
      Nonempty ((sectionLinearization (F := F) 𝓘(ℝ, E) id s x).ker ≃L[ℝ] Y) := by
    have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) x) := inferInstanceAs (FiniteDimensional ℝ E)
    have h :=
      (sectionLinearization (F := F) 𝓘(ℝ, E) id s x).toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 (hreg x hx), finrank_top, VectorBundle.finrank_eq ℝ F V] at h
    have h' : finrank ℝ (TangentSpace 𝓘(ℝ, E) x) = finrank ℝ E := rfl
    exact ⟨ContinuousLinearEquiv.ofFinrankEq (by lia)⟩
  have hcompl (x : M) :
      (sectionLinearization (F := F) 𝓘(ℝ, E) id s x).ker.ClosedComplemented := by
    -- The tangent space is the model space `E`, whose norm provides the complement.
    let S : Submodule ℝ E := (sectionLinearization (F := F) 𝓘(ℝ, E) id s x).ker
    exact Submodule.ClosedComplemented.of_finiteDimensional S
  obtain ⟨cs, hM, himm, hrange⟩ := exists_isManifold_sectionZero_of_contMDiff_of_closedComplemented
    (Y := Y) (m := ∞) (I := 𝓘(ℝ, E)) (F := F) (b := id) (s := s) (by simp)
    (fun x _ ↦ s.contMDiff x) hreg
    (fun x _ ↦ hcompl x) hker
  exact ⟨s, cs, hM, ⟨⟨Subtype.val, himm.contMDiff⟩, ⟨himm.isImmersion, .subtypeVal⟩⟩,
    rfl, hreg, hrange⟩

end TauCeti
