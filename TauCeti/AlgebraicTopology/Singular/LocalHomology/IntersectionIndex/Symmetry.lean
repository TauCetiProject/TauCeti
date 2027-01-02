/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.IntersectionIndex
import TauCeti.AlgebraicTopology.Singular.LocalHomology.RegularValue

/-!
# Symmetry of the local intersection index

Exchanging the two maps `f, g : P → X` into an oriented `n`-manifold multiplies their local
intersection index (`TauCeti.HomologicalOrientation.intersectionIndex`) by `(-1) ^ n`.

## Main results

* `TauCeti.HomologicalOrientation.intersectionIndex_comm`: exchanging the maps multiplies the
  intersection index by `(-1) ^ n`.

## References

* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter VII, §4.
* G. E. Bredon, *Topology and Geometry*, Graduate Texts in Mathematics 139, Springer (1993),
  Chapter VI, §11.
-/

public section

noncomputable section

open Module Set Topology TopologicalSpace

namespace TauCeti

namespace HomologicalOrientation

variable {P E : Type} [TopologicalSpace P] [T2Space P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E P] {n : ℕ} (o : HomologicalOrientation P E n)
  {X F : Type} [TopologicalSpace X] [T2Space X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [ChartedSpace F X] (oX : HomologicalOrientation X F n)

/-- **Exchanging the two maps** multiplies the intersection index by `(-1) ^ n`, where `n` is the
dimension of the target. -/
theorem intersectionIndex_comm (hF : finrank ℝ F = n) (f g : C(P, X)) (p : P) :
    o.intersectionIndex oX g f p = (-1) ^ n * o.intersectionIndex oX f g p := by
  by_cases h : f p = g p
  swap
  · rw [o.intersectionIndex_of_ne oX f g h, o.intersectionIndex_of_ne oX g f (Ne.symm h), mul_zero]
  let φ := chartAt F (f p)
  let S : Opens X := ⟨φ.source, φ.open_source⟩
  let φS : C(S, F) := ⟨φ.sourceRestrict, φ.isOpenEmbedding_sourceRestrict.continuous⟩
  have hp : f p ∈ S := mem_chart_source F (f p)
  have hφS : IsLocalHomeomorph φS := φ.isOpenEmbedding_sourceRestrict.isLocalHomeomorph
  obtain ⟨oF, hoF⟩ := (oX.comap S.isOpenEmbedding').exists_localIndex_eq_one_of_isLocalHomeomorphOn
    hF hφS.isLocalHomeomorphOn (mem_univ (⟨f p, hp⟩ : S))
  let W : Opens P := ⟨f ⁻¹' S ∩ g ⁻¹' S,
    (S.isOpen.preimage f.continuous).inter (S.isOpen.preimage g.continuous)⟩
  have hpW : p ∈ W := ⟨hp, show g p ∈ S from h ▸ hp⟩
  have hf : Continuous fun q : W ↦ φ (f q) :=
    φ.continuousOn.comp_continuous (f.continuous.comp continuous_subtypeVal) fun q ↦ q.property.1
  have hg : Continuous fun q : W ↦ φ (g q) :=
    φ.continuousOn.comp_continuous (g.continuous.comp continuous_subtypeVal) fun q ↦ q.property.2
  let δ : C(W, F) := ⟨fun q ↦ φ (f q) - φ (g q), hf.sub hg⟩
  have h₁ := o.intersectionIndex_eq_localIndex_sub oX f g hF oF (φ := φ) (S := S) subset_rfl
    (φS := φS) (fun _ ↦ by simp [φS]) hp hoF h (W := W) hpW (δ := δ) (.of_forall fun _ ↦ rfl)
  have hp' : g p ∈ S := h ▸ hp
  have hoF' : (oX.comap S.isOpenEmbedding').localIndex oF φS ⟨g p, hp'⟩ = 1 := by
    rw [show (⟨g p, hp'⟩ : S) = ⟨f p, hp⟩ from Subtype.ext h.symm]
    exact hoF
  have h₂ := o.intersectionIndex_eq_localIndex_sub oX g f hF oF (φ := φ) (S := S) subset_rfl
    (φS := φS) (fun _ ↦ by simp [φS]) hp' hoF' h.symm (W := W) hpW (δ := -δ)
    (.of_forall fun q ↦ neg_sub (φ (f q)) (φ (g q)))
  rw [h₁, h₂, (o.comap W.isOpenEmbedding').localIndex_neg_map oF hF]

end HomologicalOrientation

end TauCeti
