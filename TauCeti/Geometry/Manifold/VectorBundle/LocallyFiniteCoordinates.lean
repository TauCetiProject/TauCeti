/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
import TauCeti.Geometry.Manifold.PartitionOfUnity.Square
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization.Cutoff

/-!
# Locally finite global coordinates on a vector bundle

A trivialization identifies the fibres of a vector bundle `V → M` with the model fibre `F` only over
its base set. This file cuts the trivializations off by a square partition of unity `∑ᵢ χᵢ² = 1`
subordinate to their base sets. The maps `Lᵢ = χᵢ eᵢ : V x → F` and `Rᵢ = χᵢ eᵢ⁻¹ : F → V x` are
then defined on all fibres, they are as regular as the bundle and locally finite in `x`, and

`∑ᵢ Rᵢ (Lᵢ v) = v`

for every vector `v` of every fibre (`Bundle.exists_locallyFinite_contMDiff_coordinates`). In other
words, a `C^n` vector bundle `V`, `n ≤ ∞`, is a `C^n` retract of a locally finite sum of trivial
bundles with fibre `F`.

This reduces linear problems for sections of `V`, or for sections along a map into `M`, to problems
for functions with values in the fixed vector space `F`: solve for the coordinates `Lᵢ s` and
reassemble with the `Rᵢ`. The manifold `M` need not be compact. Over a compact manifold finitely
many coordinates suffice.
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold

namespace Bundle

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommMonoid (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {n : ℕ∞ω} [ENat.LEInfty n] [ContMDiffVectorBundle n F V I]

variable (I F V) in
/-- **Locally finite global coordinates on a vector bundle.** For a `C^n` vector bundle `V`, with
`n ≤ ∞`, over a smooth σ-compact Hausdorff manifold there are linear maps `L i x : V x → F` and
`R i x : F → V x`, defined on every fibre, `C^n` on the total spaces and locally finite in `x`, with
`∑ᵢ R i x (L i x v) = v` for every vector `v` of every fibre. -/
theorem exists_locallyFinite_contMDiff_coordinates [FiniteDimensional ℝ EM] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] :
    ∃ (L : M → ∀ x, V x →L[ℝ] F) (R : M → ∀ x, F →L[ℝ] V x),
      (∀ i, ContMDiff (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, F) n fun p : TotalSpace F V ↦ L i p.proj p.snd) ∧
      (∀ i, ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) n
        fun p : M × F ↦ TotalSpace.mk' F (E := V) p.1 (R i p.1 p.2)) ∧
      LocallyFinite (fun i ↦ {x | L i x ≠ 0}) ∧ LocallyFinite (fun i ↦ {x | R i x ≠ 0}) ∧
      ∀ x (v : V x), ∑ᶠ i, R i x (L i x v) = v := by
  obtain ⟨f, hf, χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_sq (I := I)
    (isClosed_univ (X := M)) (fun z ↦ (trivializationAt F V z).baseSet)
    (fun z ↦ (trivializationAt F V z).open_baseSet)
    fun x _ ↦ mem_iUnion.2 ⟨x, mem_baseSet_trivializationAt F V x⟩
  have hsupp (i : M) : Function.support (χ i) = Function.support (f i) := by
    ext x
    simp [(hχ i x).2]
  have hts (i : M) : tsupport (χ i) ⊆ (trivializationAt F V i).baseSet := by
    rw [tsupport, hsupp]
    exact hf i
  refine ⟨fun i x ↦ χ i x • (trivializationAt F V i).continuousLinearMapAt ℝ x,
    fun i x ↦ ((trivializationAt F V i).symmL ℝ x).comp (χ i x • ContinuousLinearMap.id ℝ F),
    fun i ↦ Trivialization.contMDiff_smul_continuousLinearMapAt _
      ((χ i).contMDiff.of_le ENat.LEInfty.out) (hts i),
    fun i ↦ Trivialization.contMDiff_symmL_smul _
      ((χ i).contMDiff.of_le ENat.LEInfty.out) (hts i),
    f.locallyFinite.subset fun i x hx ↦ ?_, f.locallyFinite.subset fun i x hx ↦ ?_,
    fun x v ↦ ?_⟩
  · rw [← hsupp]
    exact fun h ↦ hx (by simp [h])
  · rw [← hsupp]
    exact fun h ↦ hx (by simp [h])
  · have h (i : M) :
        (((trivializationAt F V i).symmL ℝ x).comp (χ i x • ContinuousLinearMap.id ℝ F))
          ((χ i x • (trivializationAt F V i).continuousLinearMapAt ℝ x) v) = f i x • v := by
      by_cases hx : x ∈ (trivializationAt F V i).baseSet
      · have he := (trivializationAt F V i).symmL_continuousLinearMapAt (R := ℝ) hx v
        simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul, he, smul_smul,
          ContinuousLinearMap.id_apply, (hχ i x).2, sq]
      · simp [(hχ i x).2, image_eq_zero_of_notMem_tsupport fun h ↦ hx (hts i h)]
    simp only [h]
    rw [← finsum_smul' (f.locallyFinite.point_finite x), f.sum_eq_one (mem_univ x), one_smul]

end Bundle
