/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.CompactPerturbation
public import TauCeti.Analysis.Fredholm.Snake
public import TauCeti.Analysis.Normed.Operator.Compact.Parametrix

/-!
# Parametrices of Fredholm operators

Over a locally compact nontrivially normed field, a Fredholm map has a parametrix,
and either compact error suffices to recognize one. For real or complex Banach spaces,
the converse follows from `TauCeti.isFredholm_iff_exists_isCompactOperator_comp_sub_one`.

The triangular parametrix from `ContinuousLinearMap.IsParametrix.coprod_prod_zero_coprod`
has index the negative of the sum given by
`ContinuousLinearMap.IsFredholm.index_eq_add_of_exact` for the original operator.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F G H : Type*}

section TVS

variable [LocallyCompactSpace 𝕜]
  [TopologicalSpace E] [AddCommGroup E] [Module 𝕜 E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E]
  [TopologicalSpace F] [AddCommGroup F] [Module 𝕜 F] [IsTopologicalAddGroup F]
  [ContinuousSMul 𝕜 F]
  {T : E →L[𝕜] F} {S : F →L[𝕜] E}

/-- Every Fredholm map has a parametrix, without completeness of the spaces. -/
theorem IsFredholm.exists_isParametrix (hT : T.IsFredholm) :
    ∃ S : F →L[𝕜] E, T.IsParametrix S := by
  simpa only [isParametrix_def] using hT.exists_isCompactOperator_comp_sub_one

/-- For a Fredholm map, compactness of the error on the domain suffices to recognize
a parametrix. -/
theorem IsFredholm.isParametrix_iff_left (hT : T.IsFredholm) :
    T.IsParametrix S ↔ IsCompactOperator ⇑(S ∘L T - 1) := by
  obtain ⟨V, hV⟩ := hT.exists_isParametrix
  exact ⟨IsParametrix.left, fun h ↦
    hV.isParametrix_iff_isCompactOperator_sub.mpr (h.sub_of_comp_sub_one hV.right)⟩

/-- For a Fredholm map, compactness of the error on the codomain suffices to recognize
a parametrix. -/
theorem IsFredholm.isParametrix_iff_right (hT : T.IsFredholm) :
    T.IsParametrix S ↔ IsCompactOperator ⇑(T ∘L S - 1) := by
  obtain ⟨V, hV⟩ := hT.exists_isParametrix
  refine ⟨IsParametrix.right, fun h ↦ hV.isParametrix_iff_isCompactOperator_sub.mpr ?_⟩
  rw [isCompactOperator_sub_comm]
  exact hV.left.sub_of_comp_sub_one h

end TVS

variable [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  {T : E →L[𝕜] F} {S : F →L[𝕜] E}
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H] [CompleteSpace H]
  {D : G →L[𝕜] H} {W : H →L[𝕜] G}

/-- A map with a parametrix between real or complex Banach spaces is Fredholm. -/
theorem IsParametrix.isFredholm (h : T.IsParametrix S) : T.IsFredholm := by
  let := IsRCLikeNormedField.rclike 𝕜
  exact .of_isCompactOperator_comp_sub_one h.left h.right

/-- The parametrix built from the diagonal blocks has index the negative of the
sum in the snake lemma for the original triangular operator. -/
theorem IsParametrix.index_coprod_prod_zero_coprod (hT : T.IsParametrix S)
    (hD : D.IsParametrix W) (B : G →L[𝕜] F) :
    ((S.coprod (-(S ∘L B ∘L W))).prod ((0 : F →L[𝕜] G).coprod W)).index =
      -(T.index + D.index) := by
  let := IsRCLikeNormedField.rclike 𝕜
  have h := hT.coprod_prod_zero_coprod hD B
  rw [index_eq_neg_of_isCompactOperator_comp_sub_one h.left h.right,
    hT.isFredholm.index_coprod_prod_zero_coprod hD.isFredholm]

end ContinuousLinearMap
