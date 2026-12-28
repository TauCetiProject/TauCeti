/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
import TauCeti.Geometry.Manifold.PartitionOfUnity.Square
import TauCeti.Geometry.Manifold.VectorBundle.Scalar

/-!
# Locally finite global coordinates on a vector bundle

A trivialization identifies the fibres of a vector bundle `V → M` with the model fibre `F` only over
its base set. This file cuts the trivializations off by a square partition of unity `∑ᵢ χᵢ² = 1`
subordinate to their base sets. The maps `Lᵢ = χᵢ eᵢ : V x → F` and `Rᵢ = χᵢ eᵢ⁻¹ : F → V x` are
then defined on all fibres and smooth, they are locally finite in `x`, and

`∑ᵢ Rᵢ (Lᵢ v) = v`

for every vector `v` of every fibre (`Bundle.exists_locallyFinite_contMDiff_coordinates`). In other
words, `V` is a smooth retract of a locally finite sum of trivial bundles with fibre `F`.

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
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

/-- A cut-off trivialization `v ↦ χ(x) e(v)`, for `v` in the fibre over `x`, is smooth on the total
space. -/
private theorem contMDiff_smul_continuousLinearMapAt (e : Trivialization F (π F V))
    [MemTrivializationAtlas e] {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (hs : tsupport χ ⊆ e.baseSet) :
    ContMDiff (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞ fun p : TotalSpace F V ↦
      (χ p.proj • e.continuousLinearMapAt ℝ p.proj) p.snd := by
  intro p
  have hχp : ContMDiffAt (I.prod 𝓘(ℝ, F)) 𝓘(ℝ) ∞ (fun p : TotalSpace F V ↦ χ p.proj) p :=
    (hχ.comp (contMDiff_proj V)) p
  by_cases hp : p.proj ∈ e.baseSet
  · have he := (e.contMDiffAt (IB := I) (n := ∞) (e.mem_source.2 hp)).snd
    refine (hχp.smul he).congr_of_eventuallyEq ?_
    filter_upwards [(e.open_baseSet.preimage (FiberBundle.continuous_proj F V)).mem_nhds hp]
      with q hq
    simp [Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hq]
  · refine contMDiffAt_const (c := (0 : F)) |>.congr_of_eventuallyEq ?_
    filter_upwards [((isClosed_tsupport χ).isOpen_compl.preimage
      (FiberBundle.continuous_proj F V)).mem_nhds fun h ↦ hp (hs h)] with q hq
    simp [image_eq_zero_of_notMem_tsupport hq]

/-- A cut-off inverse trivialization `(x, w) ↦ χ(x) e⁻¹(x, w)` is smooth as a map into the total
space. -/
private theorem contMDiff_smul_symmL (e : Trivialization F (π F V))
    [MemTrivializationAtlas e] {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (hs : tsupport χ ⊆ e.baseSet) :
    ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞ fun p : M × F ↦
      TotalSpace.mk' F (E := V) p.1 (e.symmL ℝ p.1 (χ p.1 • p.2)) := by
  intro p
  have hχp : ContMDiffAt (I.prod 𝓘(ℝ, F)) 𝓘(ℝ) ∞ (fun p : M × F ↦ χ p.1) p :=
    (hχ.comp contMDiff_fst) p
  by_cases hp : p.1 ∈ e.baseSet
  · have he := e.contMDiffAt_symm (IB := I) (n := ∞) (x := p) (e.mem_target.2 hp)
    have hbase : ∀ᶠ q : M × F in nhds p, q.1 ∈ e.baseSet :=
      (e.open_baseSet.preimage continuous_fst).mem_nhds hp
    refine (hχp.smul_totalSpace he).congr_of_eventuallyEq ?_
    filter_upwards [hbase] with q hq
    rw [← e.mk_symm hq, map_smul, e.symmL_apply (R := ℝ) hq]
  · refine ((contMDiff_zeroSection ℝ V).comp contMDiff_fst p).congr_of_eventuallyEq ?_
    filter_upwards [((isClosed_tsupport χ).isOpen_compl.preimage
      (continuous_fst (Y := F))).mem_nhds fun h ↦ hp (hs h)] with q hq
    simp [image_eq_zero_of_notMem_tsupport hq, zeroSection]

variable (I F V) in
/-- **Locally finite global coordinates on a vector bundle.** Over a σ-compact Hausdorff manifold
there are linear maps `L i x : V x → F` and `R i x : F → V x`, defined on every fibre, smooth on the
total spaces and locally finite in `x`, with `∑ᵢ R i x (L i x v) = v` for every vector `v` of every
fibre. -/
theorem exists_locallyFinite_contMDiff_coordinates [FiniteDimensional ℝ EM] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] :
    ∃ (L : M → ∀ x, V x →L[ℝ] F) (R : M → ∀ x, F →L[ℝ] V x),
      (∀ i, ContMDiff (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞ fun p : TotalSpace F V ↦ L i p.proj p.snd) ∧
      (∀ i, ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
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
    fun i ↦ contMDiff_smul_continuousLinearMapAt _ (χ i).contMDiff (hts i),
    fun i ↦ contMDiff_smul_symmL _ (χ i).contMDiff (hts i),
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
    rw [← finsum_smul, f.sum_eq_one (mem_univ x), one_smul]

end Bundle
