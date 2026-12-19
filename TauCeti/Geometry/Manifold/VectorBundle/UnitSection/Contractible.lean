/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Geometry.Manifold.VectorBundle.UnitSection
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback.Riemannian
import TauCeti.Geometry.Manifold.VectorBundle.Section.Nonvanishing
import TauCeti.Topology.VectorBundle.Contractible

/-!
# Unit sections along a map near a contractible compact set

Let `V` be a smooth Riemannian vector bundle of positive rank over a manifold `M`, and `f : N → M`
a smooth map from a finite-dimensional σ-compact Hausdorff manifold. A section of `V` along `f` is a
family `e y ∈ V (f y)`, that is a section of the pullback bundle `f *ᵖ V`. Near a point, smooth
unit sections of `V` exist (`TauCeti.VectorBundle.exists_contMDiff_section_norm_eq_one`), and their
composites with `f` are unit sections along `f`. Near a large set this fails in general: a line
bundle over a closed surface of nonzero degree has no nowhere-vanishing section.

This file shows that a compact set `K ⊆ N` which is contractible, such as the closed disc
parametrizing a disc mapped into `M`, behaves like a point: some smooth section of `V` along `f`
has unit length on an open set containing `K`
(`TauCeti.VectorBundle.exists_contMDiff_along_norm_eq_one_of_isCompact_of_contractibleSpace`).
Over the contractible compact space `K` the bundle has a continuous frame along `f`
(`TauCeti.exists_continuous_frame`), and applying it to a nonzero vector of the model fibre gives a
section along `f` which is continuous and nowhere zero on `K`. Read as a section of `f *ᵖ V` it is
replaced by a smooth section, still nowhere zero on `K`
(`TauCeti.exists_contMDiffSection_forall_mem_ne_zero_of_continuousOn`), which is normalized near
`K` (`TauCeti.VectorBundle.exists_contMDiff_eqOn_inv_norm_smul_of_isCompact`).

Unit sections along disc maps are the frames in which Taubes reads the framed charges of discs in
a Hermitian line: the coordinates of a section `α / |α|` in such a frame are a loop in the circle
whose degree is the charge.

## Main results

* `TauCeti.VectorBundle.exists_contMDiff_along_norm_eq_one_of_isCompact_of_contractibleSpace`:
  a smooth section of `V` along `f` of unit length on an open set containing a contractible
  compact `K`.
-/

public section

open Bundle Set
open scoped Manifold ContDiff

namespace TauCeti.VectorBundle

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N] [T2Space N]
  [SigmaCompactSpace N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

/-- **Unit sections along a map near a contractible compact set.** Let `V` be a smooth Riemannian
vector bundle of positive rank and `f : N → M` a smooth map from a finite-dimensional σ-compact
Hausdorff manifold. For every compact `K ⊆ N` which is contractible, such as the closed disc
parametrizing a disc mapped into `M`, some smooth section `e` of `V` along `f` has unit length on
an open set containing `K`. -/
theorem exists_contMDiff_along_norm_eq_one_of_isCompact_of_contractibleSpace
    (hF : 0 < Module.finrank ℝ F) {f : N → M} (hf : ContMDiff IN I ∞ f) {K : Set N}
    (hK : IsCompact K) [ContractibleSpace K] :
    ∃ e : Π y, V (f y),
      ContMDiff IN (I.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F (E := V) (f y) (e y)) ∧
        ∃ W : Set N, IsOpen W ∧ K ⊆ W ∧ ∀ y ∈ W, ‖e y‖ = 1 := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let g : C^∞⟮IN, N; I, M⟯ := ⟨f, hf⟩
  let f' : C(N, M) := ContinuousMap.ofClass g
  -- A continuous frame of `V` along `f` over `K`, applied to a nonzero vector `v₀` of `F`.
  obtain ⟨φ, hφ⟩ := exists_continuous_frame (𝕜 := ℝ) (F := F) (E := V)
    (hf.continuous.comp continuous_subtypeVal : Continuous fun y : K ↦ f y)
  have : Nontrivial F := Module.nontrivial_of_finrank_pos hF
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : F)
  classical
  let s : Π y, V (f y) := fun y ↦ if hy : y ∈ K then φ ⟨y, hy⟩ v₀ else 0
  have hsK (y : K) : s y = φ y v₀ := dite_eq_left y.property
  have hs : ContinuousOn (fun y ↦ TotalSpace.mk' F (E := V) (f y) (s y)) K := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (hφ.comp (continuous_id.prodMk continuous_const : Continuous fun y : K ↦ (y, v₀))).congr
      fun y ↦ ?_
    simp only [Function.comp_apply, domRestrict_apply, hsK, id]
  have hs0 (y : N) (hy : y ∈ K) : s y ≠ 0 := by
    rw [hsK ⟨y, hy⟩]
    exact (map_ne_zero_iff _ (φ ⟨y, hy⟩).injective).2 hv₀
  -- Read as a section of `f *ᵖ V`, `s` is continuous on `K`: the total space of the pullback
  -- carries the topology induced from `N` and the total space of `V`.
  have hs' : ContinuousOn (fun y ↦ TotalSpace.mk' F (E := f' *ᵖ V) y (s y)) K := by
    rw [(inducing_pullbackTotalSpaceEmbedding F V f').continuousOn_iff]
    exact continuousOn_id.prodMk hs
  -- A smooth section of `f *ᵖ V`, nowhere zero on `K`.
  obtain ⟨t, ht⟩ := exists_contMDiffSection_forall_mem_ne_zero_of_continuousOn (I := IN) (n := ⊤)
    (V := f' *ᵖ V) hK.isClosed hs' hs0
  -- Normalize `t` near `K`.
  obtain ⟨u, hu, W, hW, hKW, hWu⟩ :=
    exists_contMDiff_eqOn_inv_norm_smul_of_isCompact (IB := IN) t.contMDiff hK ht
  have hu₁ (y : N) (hy : y ∈ W) : ‖u y‖ = 1 := by
    rw [(hWu y hy).2]
    exact norm_smul_inv_norm (𝕜 := ℝ) (hWu y hy).1
  exact ⟨u, (Bundle.Pullback.contMDiff_mk_iff f' hf).1 hu, W, hW, hKW, hu₁⟩

end TauCeti.VectorBundle
