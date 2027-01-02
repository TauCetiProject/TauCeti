/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.InnerProductSpace.Positive.Monotone
public import TauCeti.Analysis.VonNeumannAlgebra.Basic
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant

/-!
# Maximal elements in von Neumann algebras

An increasing net in a von Neumann algebra that is bounded above in the operator order
converges strongly in the algebra. This gives a maximal element criterion for sets defined
by inequalities that pass to such limits, including comparisons of normal functionals.
-/

public section

open Filter Topology Set
open ContinuousLinearMap (toPointwiseConvergenceCLM)

universe u

namespace VonNeumannAlgebra

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

/-- A nonempty set in a von Neumann algebra that is bounded above and closed under
strong limits of increasing nets has a maximal element. -/
theorem exists_maximal_of_monotone_stronglyClosed
    {s : Set M.toStarSubalgebra} (hs : s.Nonempty) (hb : BddAbove s)
    (hc : ∀ (ι : Type u) [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
      (x : ι → M.toStarSubalgebra) (y : M.toStarSubalgebra), (∀ i, x i ∈ s) → Monotone x →
      Tendsto (fun i ↦ toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H (x i : H →L[ℂ] H))
        atTop (𝓝 (toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H (y : H →L[ℂ] H))) →
      y ∈ s) :
    ∃ a, Maximal (· ∈ s) a := by
  obtain ⟨x, hx⟩ := hs
  refine (zorn_le_nonempty₀ s ?_ x hx).imp fun _ h ↦ h.2
  intro c hcs hchain y hy
  let := hchain.directedOn.isDirectedOrder
  let : Nonempty c := ⟨⟨y, hy⟩⟩
  let f : c → H →L[ℂ] H := fun i ↦ (i.val : H →L[ℂ] H)
  have hf : Monotone f := fun _ _ h ↦ h
  obtain ⟨b, hb⟩ := hb
  have hbd : BddAbove (range f) := by
    refine ⟨b, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hb (hcs i.property)
  have hlim := ContinuousLinearMap.tendsto_toPointwiseConvergenceCLM_ciSup hf hbd
  obtain ⟨T, hT, heq⟩ := M.isClosed_image_toPointwiseConvergenceCLM.mem_of_tendsto hlim
    (.of_forall fun i ↦ ⟨f i, i.val.property, rfl⟩)
  have hmem : (⨆ i, f i) ∈ M := ContinuousLinearMap.toPointwiseConvergenceCLM_injective heq ▸ hT
  refine ⟨⟨_, hmem⟩, hc c Subtype.val _ (fun i ↦ hcs i.property) (Subtype.val_monotone _) hlim,
    fun z hz ↦ ?_⟩
  exact hf.directed_le.le_ciSup hbd (⟨z, hz⟩ : c)

end VonNeumannAlgebra
