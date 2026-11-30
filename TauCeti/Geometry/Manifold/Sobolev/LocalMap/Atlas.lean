/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Analysis.Sobolev.Local.ChangeOfVariables
public import TauCeti.Geometry.Manifold.Sobolev.LocalMap
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Analysis.Complex.RealDeriv
import TauCeti.Analysis.Sobolev.Local.ChainRule
import TauCeti.Analysis.Sobolev.Local.Haar
import TauCeti.Analysis.Sobolev.Local.Locality
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.Sobolev.ChartTransition

/-!
# Chart calculus for local Sobolev maps of order at most one

Let `X` be a Riemann surface and `M` a smooth manifold without boundary modelled on a real Banach
space. The local Sobolev class `TauCeti.MemWkpLocMapOn I p k u s` tests the coordinate expressions
of `u : X → M` in all charts of the maximal atlases. For `k ≤ 1` and open `s` we show that it
suffices to test the charts of any subfamilies of the maximal atlases covering `s` and `u '' s`,
and that composition with `C^ℓ` maps, `ℓ ≥ k`, preserves the class. Composition is treated for
the classes `TauCeti.MemWkpLocMapOnGroupoid` of any structure groupoid, so it also applies up to
the boundary of a bordered surface.

Changing the holomorphic chart is the change of variables `MemWkpLoc.comp_contDiffOn_diffeo`
along the transition map, which is real `C¹` with invertible derivative. Changing the chart of
`M`, or composing with a `C^ℓ` map, is the chain rule `MemWkpLoc.contDiffOn_comp` for continuous
`W^{1,p}_loc` maps. The two steps are glued with the locality of the planar classes,
`memWkpLoc_iff_locally`. At order zero the class consists of the continuous maps
(`TauCeti.memWkpLocMapOnGroupoid_zero_iff`).

## Main declarations

* `TauCeti.memWkpLoc_extend_comp`: changing the target chart through a `C¹` map preserves the
  planar class of order one on any set.
* `TauCeti.memWkpLocMapOn_iff_of_subset_maximalAtlas`: **chart independence**, testing families of
  charts covering `s` and `u '' s`; `TauCeti.memWkpLocMapOn_iff_atlas` and
  `TauCeti.memWkpLocMapOn_iff_chartAt` for the atlases and the preferred charts, and the versions
  for `TauCeti.MemWkpLocMap`.
* `TauCeti.MemWkpLocMapOnGroupoid.contMDiffOn_comp`, `ContMDiff.comp_memWkpLocMapGroupoid`:
  composition with `C^ℓ` maps into any manifold modelled on a real Banach space, for the classes
  of any structure groupoid, in particular also up to the boundary of a bordered surface.
* `Diffeomorph.memWkpLocMapOnGroupoid_diffeomorph_comp_iff`,
  `Diffeomorph.memWkpLocMapGroupoid_diffeomorph_comp_iff`: invariance under diffeomorphisms of the
  target.
* `TauCeti.memWkpLoc_mulLeft_two_chart_iff`: on `X = ℂ` the charts `z` and `2 z` give the same
  coordinate tests at every order, with first derivatives scaled by `2`
  (`TauCeti.HasWeakFDerivOn.comp_two_mul`); `TauCeti.conj_chart_notMem_maximalAtlas`: the
  conjugation chart is not a holomorphic chart.

## Implementation notes

The target `M` is assumed boundaryless: for a model with corners the transition maps of `M` are
`C¹` only within the range of the model, while the chain rule for `MemWkpLoc` composes with maps
that are `C¹` on an open set. The target `N` of a composition may have corners. The gluing proofs
are stated for the charts of any structure groupoid and take the planar change of variables and
chain rule of the given order as hypotheses, so that
`TauCeti.Geometry.Manifold.Sobolev.LocalMap.Atlas.Higher` reuses them at every order for
`2 < p < ∞`, and `TauCeti.Geometry.Manifold.Sobolev.LocalMap.Bordered.Atlas` up to the boundary.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix B.1.
-/

public section

open Set Filter MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ F' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {p : ENNReal} {k : ℕ} {u : X → M} {s : Set X}

/-! ### Gluing coordinate expressions along changes of chart -/

/-- **Change of holomorphic chart.** Precomposition with the transition map `φ ∘ φ'⁻¹` between
two holomorphic charts preserves the local classes of order at most one. -/
private theorem memWkpLoc_comp_chart_transition {φ φ' : OpenPartialHomeomorph X ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) (hφ' : φ' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℂ → E} {U W : Set ℂ} (hk : k ≤ 1)
    (hg : MemWkpLoc p U k g) (hW : W ⊆ φ'.target ∩ φ'.symm ⁻¹' φ.source)
    (hmaps : MapsTo (φ ∘ φ'.symm) W U) : MemWkpLoc p W k (g ∘ φ ∘ φ'.symm) :=
  (hg.comp_symm_trans_of_mem_maximalAtlas hk
    (IsManifold.maximalAtlas_subset_restrictScalars_of_ne_zero 1 one_ne_zero hφ')
    (IsManifold.maximalAtlas_subset_restrictScalars_of_ne_zero 1 one_ne_zero hφ)).mono
      fun _ hz ↦ ⟨hW hz, hmaps hz⟩

/-- **Change of target chart through a `C^k` map.** Let `ψ ∘ v` be such that its composition with
every `C^k` map on an open set containing `(ψ ∘ v) '' W` is in `W^{k,p}_loc(W)`, with `v` mapping
`W` into the source of `ψ`. If `f` is `C^k` on an open set containing `v '' W`, then
`ψ' ∘ f ∘ v` is in `W^{k,p}_loc(W)` for every chart `ψ'` of the target whose source contains
`f '' (v '' W)`. -/
private theorem memWkpLoc_extend_comp_of_planar [I.Boundaryless]
    {ψ : OpenPartialHomeomorph M H} (hψ : ψ ∈ IsManifold.maximalAtlas I ∞ M)
    {ψ' : OpenPartialHomeomorph N H'} (hψ' : ψ' ∈ IsManifold.maximalAtlas I' ∞ N)
    {f : M → N} {t : Set M} (hf : ContMDiffOn I I' k f t) (ht : IsOpen t)
    {v : ℂ → M} {W : Set ℂ}
    (hchain : ∀ {g : F → F'} {O : Set F}, IsOpen O → ContDiffOn ℝ k g O →
      MapsTo (ψ.extend I ∘ v) W O → MemWkpLoc p W k (g ∘ ψ.extend I ∘ v))
    (hmaps : MapsTo v W (ψ.source ∩ (t ∩ f ⁻¹' ψ'.source))) :
    MemWkpLoc p W k (ψ'.extend I' ∘ f ∘ v) := by
  have hO : IsOpen ((ψ.extend I).target ∩ (ψ.extend I).symm ⁻¹' (t ∩ f ⁻¹' ψ'.source)) :=
    ψ.continuousOn_extend_symm.isOpen_inter_preimage ψ.isOpen_extend_target
      (hf.continuousOn.isOpen_inter_preimage ht ψ'.open_source)
  have hsymm : ContMDiffOn 𝓘(ℝ, F) I k (ψ.extend I).symm (ψ.extend I).target := by
    rw [ψ.extend_target']
    exact (contMDiffOn_extend_symm hψ).of_le (by exact_mod_cast le_top)
  have hh : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, F') k (ψ'.extend I' ∘ f ∘ (ψ.extend I).symm)
      ((ψ.extend I).target ∩ (ψ.extend I).symm ⁻¹' (t ∩ f ⁻¹' ψ'.source)) :=
    ((ψ'.contMDiffOn_extend hψ').of_le (by exact_mod_cast le_top)).comp
      (hf.comp (hsymm.mono inter_subset_left) fun _ hy ↦ hy.2.1) fun _ hy ↦ hy.2.2
  have hmaps' : MapsTo (ψ.extend I ∘ v) W
      ((ψ.extend I).target ∩ (ψ.extend I).symm ⁻¹' (t ∩ f ⁻¹' ψ'.source)) := fun w hw ↦ by
    have hvw := hmaps hw
    refine ⟨(ψ.extend I).map_source (by simpa using hvw.1), ?_⟩
    simpa [ψ.left_inv hvw.1] using hvw.2
  refine (hchain hO (contMDiffOn_iff_contDiffOn.1 hh) hmaps').congr fun w hw ↦ ?_
  simp [ψ.left_inv (hmaps hw).1]

/-- **Change of target chart through a `C¹` map.** If `ψ ∘ v` is a continuous `W^{1,p}_loc` map on
a set `W` with `v` mapping `W` into the source of `ψ`, and `f` is `C¹` on an open set
containing `v '' W`, then `ψ' ∘ f ∘ v` is in `W^{1,p}_loc(W)` for every chart `ψ'` of the target
whose source contains `f '' (v '' W)`. -/
theorem memWkpLoc_extend_comp [I.Boundaryless] [CompleteSpace F']
    {ψ : OpenPartialHomeomorph M H} (hψ : ψ ∈ IsManifold.maximalAtlas I ∞ M)
    {ψ' : OpenPartialHomeomorph N H'} (hψ' : ψ' ∈ IsManifold.maximalAtlas I' ∞ N)
    {f : M → N} {t : Set M} (hf : ContMDiffOn I I' 1 f t) (ht : IsOpen t)
    {v : ℂ → M} {W : Set ℂ} (hv : MemWkpLoc p W 1 (ψ.extend I ∘ v))
    (hvc : ContinuousOn (ψ.extend I ∘ v) W)
    (hmaps : MapsTo v W (ψ.source ∩ (t ∩ f ⁻¹' ψ'.source))) :
    MemWkpLoc p W 1 (ψ'.extend I' ∘ f ∘ v) :=
  memWkpLoc_extend_comp_of_planar hψ hψ' hf ht (fun hO hg hm ↦ hv.contDiffOn_comp hvc hO hg hm)
    hmaps

section Groupoid

variable {H₀ : Type*} [TopologicalSpace H₀] {Y : Type*} [TopologicalSpace Y] [ChartedSpace H₀ Y]
  {G : StructureGroupoid H₀} {J : ModelWithCorners ℝ ℂ H₀} {v : Y → M} {S : Set Y}

/-- **Chart independence from the planar calculus.** Let `k ≥ 1` be an order for which the planar
classes `MemWkpLoc p _ k` of maps into `F` are preserved by precomposition with transition maps of
charts of the structure groupoid `G`, read in `ℂ` through `J`, and by composing continuous maps on
coordinate domains with `C^k` maps on open sets. The coordinate domains are the parts
`(φ.extend J).target ∩ (φ.extend J).symm ⁻¹' T` of extended chart targets over open sets `T`.
Then for open `S` it suffices to test the coordinate expressions in the charts of a family `A` of
charts of `G` covering `S` and a family `B` of smooth charts of `M` covering `v '' S`. -/
private theorem memWkpLocMapOnGroupoid_iff_of_subset_maximalAtlas_of_planar [I.Boundaryless]
    [CompleteSpace F]
    (htrans : 1 ≤ k → ∀ {φ φ' : OpenPartialHomeomorph Y H₀},
      φ ∈ G.maximalAtlas Y → φ' ∈ G.maximalAtlas Y → ∀ {g : ℂ → F} {T T' : Set Y}, IsOpen T →
      IsOpen T' → MemWkpLoc p ((φ.extend J).target ∩ (φ.extend J).symm ⁻¹' T) k g →
      (φ'.extend J).target ∩ (φ'.extend J).symm ⁻¹' T' ⊆
        (φ'.extend J).target ∩ (φ'.extend J).symm ⁻¹' φ.source →
      MapsTo (φ.extend J ∘ (φ'.extend J).symm)
        ((φ'.extend J).target ∩ (φ'.extend J).symm ⁻¹' T')
        ((φ.extend J).target ∩ (φ.extend J).symm ⁻¹' T) →
      MemWkpLoc p ((φ'.extend J).target ∩ (φ'.extend J).symm ⁻¹' T') k
        (g ∘ φ.extend J ∘ (φ'.extend J).symm))
    (hchain : 1 ≤ k → ∀ {φ : OpenPartialHomeomorph Y H₀} {T : Set Y} {w : ℂ → F} {g : F → F}
      {O : Set F}, φ ∈ G.maximalAtlas Y → IsOpen T →
      MemWkpLoc p ((φ.extend J).target ∩ (φ.extend J).symm ⁻¹' T) k w →
      ContinuousOn w ((φ.extend J).target ∩ (φ.extend J).symm ⁻¹' T) → IsOpen O →
      ContDiffOn ℝ k g O → MapsTo w ((φ.extend J).target ∩ (φ.extend J).symm ⁻¹' T) O →
      MemWkpLoc p ((φ.extend J).target ∩ (φ.extend J).symm ⁻¹' T) k (g ∘ w))
    (hS : IsOpen S)
    {A : Set (OpenPartialHomeomorph Y H₀)} (hA : A ⊆ G.maximalAtlas Y)
    (hAS : ∀ x ∈ S, ∃ φ ∈ A, x ∈ φ.source)
    {B : Set (OpenPartialHomeomorph M H)} (hB : B ⊆ IsManifold.maximalAtlas I ∞ M)
    (hBS : ∀ x ∈ S, ∃ ψ ∈ B, v x ∈ ψ.source) :
    MemWkpLocMapOnGroupoid G J I p k v S ↔ ContinuousOn v S ∧ ∀ φ ∈ A, ∀ ψ ∈ B,
      MemWkpLoc p ((φ.extend J).target ∩ (φ.extend J).symm ⁻¹' (S ∩ v ⁻¹' ψ.source)) k
        (ψ.extend I ∘ v ∘ (φ.extend J).symm) := by
  refine ⟨fun hv ↦ ⟨hv.continuousOn, fun φ hφ ψ hψ ↦ hv.memWkpLoc_chart (hA hφ) (hB hψ)⟩,
    fun ⟨hc, h⟩ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact memWkpLocMapOnGroupoid_zero_iff.2 hc
  refine memWkpLocMapOnGroupoid_iff.2 ⟨hc, fun φ' hφ' ψ' hψ' ↦ ?_⟩
  -- Change the chart of the surface, for each chart of `B`.
  have h1 : ∀ ψ ∈ B, MemWkpLoc p ((φ'.extend J).target ∩
      (φ'.extend J).symm ⁻¹' (S ∩ v ⁻¹' ψ.source)) k (ψ.extend I ∘ v ∘ (φ'.extend J).symm) := by
    intro ψ hψ
    have hO := hc.isOpen_inter_preimage hS ψ.open_source
    refine memWkpLoc_iff_locally.2 fun z hz ↦ ?_
    obtain ⟨φ, hφA, hxφ⟩ := hAS _ hz.2.1
    refine ⟨_, inter_mem_nhdsWithin _ ((φ'.continuousAt_extend_symm' hz.1).preimage_mem_nhds
      (φ.open_source.mem_nhds hxφ)), ?_⟩
    refine ((htrans hk (hA hφA) hφ' hO (hO.inter φ.open_source) (h φ hφA ψ hψ)
      (fun w hw ↦ ⟨hw.1, hw.2.2⟩) fun w hw ↦ ?_).congr fun w hw ↦ ?_).mono
        fun w hw ↦ ⟨hw.1.1, hw.1.2, hw.2⟩
    · refine ⟨(φ.extend J).map_source (by rw [φ.extend_source]; exact hw.2.2), ?_⟩
      rw [mem_preimage, Function.comp_apply, φ.extend_left_inv hw.2.2]
      exact hw.2.1
    · simp only [Function.comp_apply, φ.extend_left_inv hw.2.2]
  -- Change the chart of `M`.
  refine memWkpLoc_iff_locally.2 fun z hz ↦ ?_
  obtain ⟨ψ, hψB, hxψ⟩ := hBS _ hz.2.1
  have hO := hc.isOpen_inter_preimage hS ψ.open_source
  have hO' := (hc.mono inter_subset_left).isOpen_inter_preimage
    (hc.isOpen_inter_preimage hS ψ'.open_source) ψ.open_source
  refine ⟨_, inter_mem_nhdsWithin _ ((φ'.continuousAt_extend_symm' hz.1).preimage_mem_nhds
    (hO.mem_nhds ⟨hz.2.1, hxψ⟩)), ?_⟩
  exact (memWkpLoc_extend_comp_of_planar (hB hψB) hψ' contMDiffOn_id isOpen_univ
    (fun hO'' hg hm ↦ hchain hk hφ' hO' ((h1 ψ hψB).mono fun w hw ↦ ⟨hw.1, hw.2.1.1, hw.2.2⟩)
      ((hc.extend_comp_extend_symm φ' ψ).mono fun w hw ↦ ⟨hw.1, hw.2.1.1, hw.2.2⟩) hO'' hg hm)
    fun w hw ↦ ⟨hw.2.2, mem_univ _, hw.2.1.2⟩).mono fun w hw ↦ ⟨hw.1.1, hw.1.2, hw.2.2⟩

/-- **Composition with `C^ℓ` maps from the planar calculus.** Let `k ≥ 1` be an order for which
the planar class `MemWkpLoc p _ k` is preserved by composing continuous maps into `F` on the
coordinate domains `(φ.extend J).target ∩ (φ.extend J).symm ⁻¹' T` of charts `φ` of `G` over open
sets `T` with `C^k` maps into `F'` on open sets. If `v` is a local Sobolev map of order `k` on an
open set `S`, mapping `S` into an open set `t` on which `f : M → N` is `C^ℓ` with `k ≤ ℓ`, then
`f ∘ v` is a local Sobolev map of order `k` on `S`. -/
private theorem MemWkpLocMapOnGroupoid.contMDiffOn_comp_of_planar [IsManifold I ∞ M]
    [I.Boundaryless] [CompleteSpace F']
    (hchain : 1 ≤ k → ∀ {φ : OpenPartialHomeomorph Y H₀} {T : Set Y} {w : ℂ → F} {g : F → F'}
      {O : Set F}, φ ∈ G.maximalAtlas Y → IsOpen T →
      MemWkpLoc p ((φ.extend J).target ∩ (φ.extend J).symm ⁻¹' T) k w →
      ContinuousOn w ((φ.extend J).target ∩ (φ.extend J).symm ⁻¹' T) → IsOpen O →
      ContDiffOn ℝ k g O → MapsTo w ((φ.extend J).target ∩ (φ.extend J).symm ⁻¹' T) O →
      MemWkpLoc p ((φ.extend J).target ∩ (φ.extend J).symm ⁻¹' T) k (g ∘ w))
    {n : ℕ∞ω} {f : M → N} {t : Set M} (hv : MemWkpLocMapOnGroupoid G J I p k v S)
    (hf : ContMDiffOn I I' n f t) (hkn : (k : ℕ∞ω) ≤ n) (hS : IsOpen S) (ht : IsOpen t)
    (hSt : MapsTo v S t) : MemWkpLocMapOnGroupoid G J I' p k (f ∘ v) S := by
  have hc : ContinuousOn (f ∘ v) S := hf.continuousOn.comp hv.continuousOn hSt
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact memWkpLocMapOnGroupoid_zero_iff.2 hc
  refine memWkpLocMapOnGroupoid_iff.2
    ⟨hc, fun φ hφ ψ' hψ' ↦ memWkpLoc_iff_locally.2 fun z hz ↦ ?_⟩
  set ψ := chartAt H (v ((φ.extend J).symm z))
  have hO : IsOpen (S ∩ v ⁻¹' ψ.source) := hv.continuousOn.isOpen_inter_preimage hS ψ.open_source
  have hO' := (hv.continuousOn.mono inter_subset_left).isOpen_inter_preimage
    (hc.isOpen_inter_preimage hS ψ'.open_source) ψ.open_source
  refine ⟨_, inter_mem_nhdsWithin _ ((φ.continuousAt_extend_symm' hz.1).preimage_mem_nhds
    (hO.mem_nhds ⟨hz.2.1, mem_chart_source _ _⟩)), ?_⟩
  exact (memWkpLoc_extend_comp_of_planar (IsManifold.chart_mem_maximalAtlas _) hψ' (hf.of_le hkn)
    ht (fun hO'' hg hm ↦ hchain hk hφ hO'
      ((hv.memWkpLoc_chart hφ (IsManifold.chart_mem_maximalAtlas _)).mono
        fun w hw ↦ ⟨hw.1, hw.2.1.1, hw.2.2⟩)
      ((hv.continuousOn.extend_comp_extend_symm φ ψ).mono fun w hw ↦ ⟨hw.1, hw.2.1.1, hw.2.2⟩)
      hO'' hg hm)
    fun w hw ↦ ⟨hw.2.2, hSt hw.2.1.1, hw.2.1.2⟩).mono fun w hw ↦ ⟨hw.1.1, hw.1.2, hw.2.2⟩

end Groupoid

/-- **Chart independence from the planar calculus**, for holomorphic charts. Let `k ≥ 1` be an
order for which the planar classes `MemWkpLoc p _ k` of maps into `F` are preserved by
precomposition with transition maps of holomorphic charts and by composing continuous maps on open
sets with `C^k` maps on open sets. Then for open `s` it suffices to test the coordinate
expressions in the charts of a family `A` of holomorphic charts covering `s` and a family `B` of
smooth charts of `M` covering `u '' s`. -/
private theorem memWkpLocMapOn_iff_of_subset_maximalAtlas_of_planar [I.Boundaryless]
    [CompleteSpace F]
    (htrans : 1 ≤ k → ∀ {φ φ' : OpenPartialHomeomorph X ℂ},
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X → φ' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X →
      ∀ {g : ℂ → F} {U W : Set ℂ}, IsOpen U → IsOpen W → MemWkpLoc p U k g →
      W ⊆ φ'.target ∩ φ'.symm ⁻¹' φ.source → MapsTo (φ ∘ φ'.symm) W U →
      MemWkpLoc p W k (g ∘ φ ∘ φ'.symm))
    (hchain : 1 ≤ k → ∀ {v : ℂ → F} {g : F → F} {W : Set ℂ} {O : Set F}, IsOpen W →
      MemWkpLoc p W k v → ContinuousOn v W → IsOpen O → ContDiffOn ℝ k g O → MapsTo v W O →
      MemWkpLoc p W k (g ∘ v))
    (hs : IsOpen s)
    {A : Set (OpenPartialHomeomorph X ℂ)} (hA : A ⊆ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    (hAs : ∀ x ∈ s, ∃ φ ∈ A, x ∈ φ.source)
    {B : Set (OpenPartialHomeomorph M H)} (hB : B ⊆ IsManifold.maximalAtlas I ∞ M)
    (hBs : ∀ x ∈ s, ∃ ψ ∈ B, u x ∈ ψ.source) :
    MemWkpLocMapOn I p k u s ↔ ContinuousOn u s ∧ ∀ φ ∈ A, ∀ ψ ∈ B,
      MemWkpLoc p (φ.target ∩ φ.symm ⁻¹' (s ∩ u ⁻¹' ψ.source)) k (ψ.extend I ∘ u ∘ φ.symm) := by
  refine (memWkpLocMapOnGroupoid_iff_of_subset_maximalAtlas_of_planar
    (fun hk φ φ' hφ hφ' _ T T' hT hT' hg hW hmaps ↦ ?_)
    (fun hk φ _ _ _ _ _ hT hw hwc hO hg hmaps ↦ hchain hk
      (φ.continuousOn_extend_symm.isOpen_inter_preimage φ.isOpen_extend_target hT) hw hwc hO hg
      hmaps)
    hs hA hAs hB hBs).trans ?_
  · simp only [mfld_simps] at hg hW hmaps ⊢
    exact htrans hk hφ hφ' (φ.isOpen_inter_preimage_symm hT) (φ'.isOpen_inter_preimage_symm hT')
      hg hW hmaps
  · simp only [mfld_simps]

/-! ### Chart independence -/

section ChartIndependence

variable [I.Boundaryless] [CompleteSpace F]

/-- **Chart independence of the local Sobolev class.** For `k ≤ 1` and open `s`, it suffices to
test the coordinate expressions in the charts of a family `A` of holomorphic charts covering `s`
and a family `B` of smooth charts of `M` covering `u '' s`. -/
theorem memWkpLocMapOn_iff_of_subset_maximalAtlas (hk : k ≤ 1) (hs : IsOpen s)
    {A : Set (OpenPartialHomeomorph X ℂ)} (hA : A ⊆ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    (hAs : ∀ x ∈ s, ∃ φ ∈ A, x ∈ φ.source)
    {B : Set (OpenPartialHomeomorph M H)} (hB : B ⊆ IsManifold.maximalAtlas I ∞ M)
    (hBs : ∀ x ∈ s, ∃ ψ ∈ B, u x ∈ ψ.source) :
    MemWkpLocMapOn I p k u s ↔ ContinuousOn u s ∧ ∀ φ ∈ A, ∀ ψ ∈ B,
      MemWkpLoc p (φ.target ∩ φ.symm ⁻¹' (s ∩ u ⁻¹' ψ.source)) k (ψ.extend I ∘ u ∘ φ.symm) :=
  memWkpLocMapOn_iff_of_subset_maximalAtlas_of_planar
    (fun _ _ _ hφ hφ' _ _ _ _ _ hg hW hmaps ↦ memWkpLoc_comp_chart_transition hφ hφ' hk hg hW hmaps)
    (fun hk' _ _ _ _ _ hv hvc hO hg hmaps ↦ by
      obtain rfl := le_antisymm hk hk'
      exact hv.contDiffOn_comp hvc hO hg hmaps)
    hs hA hAs hB hBs

/-- **Chart independence on the whole surface.** For `k ≤ 1`, it suffices to test the coordinate
expressions in the charts of a family `A` of holomorphic charts covering `X` and a family `B` of
smooth charts covering the image of `u`. -/
theorem memWkpLocMap_iff_of_subset_maximalAtlas (hk : k ≤ 1)
    {A : Set (OpenPartialHomeomorph X ℂ)} (hA : A ⊆ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    (hAs : ∀ x, ∃ φ ∈ A, x ∈ φ.source)
    {B : Set (OpenPartialHomeomorph M H)} (hB : B ⊆ IsManifold.maximalAtlas I ∞ M)
    (hBs : ∀ x, ∃ ψ ∈ B, u x ∈ ψ.source) :
    MemWkpLocMap I p k u ↔ Continuous u ∧ ∀ φ ∈ A, ∀ ψ ∈ B,
      MemWkpLoc p (φ.target ∩ φ.symm ⁻¹' (u ⁻¹' ψ.source)) k (ψ.extend I ∘ u ∘ φ.symm) := by
  have h : MemWkpLocMapOn I p k u univ ↔ MemWkpLocMap I p k u :=
    memWkpLocMapOnGroupoid_univ
  rw [← h, memWkpLocMapOn_iff_of_subset_maximalAtlas hk isOpen_univ hA
    (fun x _ ↦ hAs x) hB (fun x _ ↦ hBs x)]
  simp only [continuousOn_univ, univ_inter]

/-- Chart independence: for `k ≤ 1` and open `s`, it suffices to test the charts of the atlases
of `X` and `M`. -/
theorem memWkpLocMapOn_iff_atlas [IsManifold 𝓘(ℂ) 1 X] [IsManifold I ∞ M] (hk : k ≤ 1)
    (hs : IsOpen s) :
    MemWkpLocMapOn I p k u s ↔ ContinuousOn u s ∧ ∀ φ ∈ atlas ℂ X, ∀ ψ ∈ atlas H M,
      MemWkpLoc p (φ.target ∩ φ.symm ⁻¹' (s ∩ u ⁻¹' ψ.source)) k (ψ.extend I ∘ u ∘ φ.symm) :=
  memWkpLocMapOn_iff_of_subset_maximalAtlas hk hs IsManifold.subset_maximalAtlas
    (fun x _ ↦ ⟨_, chart_mem_atlas ℂ x, mem_chart_source ℂ x⟩) IsManifold.subset_maximalAtlas
    fun x _ ↦ ⟨_, chart_mem_atlas H (u x), mem_chart_source H (u x)⟩

/-- Chart independence: for `k ≤ 1`, it suffices to test the charts of the atlases of `X` and
`M`. -/
theorem memWkpLocMap_iff_atlas [IsManifold 𝓘(ℂ) 1 X] [IsManifold I ∞ M] (hk : k ≤ 1) :
    MemWkpLocMap I p k u ↔ Continuous u ∧ ∀ φ ∈ atlas ℂ X, ∀ ψ ∈ atlas H M,
      MemWkpLoc p (φ.target ∩ φ.symm ⁻¹' (u ⁻¹' ψ.source)) k (ψ.extend I ∘ u ∘ φ.symm) :=
  memWkpLocMap_iff_of_subset_maximalAtlas hk IsManifold.subset_maximalAtlas
    (fun x ↦ ⟨_, chart_mem_atlas ℂ x, mem_chart_source ℂ x⟩) IsManifold.subset_maximalAtlas
    fun x ↦ ⟨_, chart_mem_atlas H (u x), mem_chart_source H (u x)⟩

/-- Chart independence: for `k ≤ 1` and open `s`, it suffices to test the preferred charts of `X`
and `M`. -/
theorem memWkpLocMapOn_iff_chartAt [IsManifold 𝓘(ℂ) 1 X] [IsManifold I ∞ M] (hk : k ≤ 1)
    (hs : IsOpen s) :
    MemWkpLocMapOn I p k u s ↔ ContinuousOn u s ∧ ∀ x : X, ∀ y : M,
      MemWkpLoc p ((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' (s ∩ u ⁻¹' (chartAt H y).source))
        k (extChartAt I y ∘ u ∘ (chartAt ℂ x).symm) := by
  rw [memWkpLocMapOn_iff_of_subset_maximalAtlas hk hs (A := range (chartAt ℂ))
    (range_subset_iff.2 IsManifold.chart_mem_maximalAtlas)
    (fun x _ ↦ ⟨_, mem_range_self x, mem_chart_source ℂ x⟩)
    (B := range (chartAt H)) (range_subset_iff.2 IsManifold.chart_mem_maximalAtlas)
    fun x _ ↦ ⟨_, mem_range_self (u x), mem_chart_source H (u x)⟩]
  simp only [forall_mem_range, extChartAt]

/-- Chart independence: for `k ≤ 1`, it suffices to test the preferred charts of `X` and `M`. -/
theorem memWkpLocMap_iff_chartAt [IsManifold 𝓘(ℂ) 1 X] [IsManifold I ∞ M] (hk : k ≤ 1) :
    MemWkpLocMap I p k u ↔ Continuous u ∧ ∀ x : X, ∀ y : M,
      MemWkpLoc p ((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' (u ⁻¹' (chartAt H y).source))
        k (extChartAt I y ∘ u ∘ (chartAt ℂ x).symm) := by
  have h : MemWkpLocMapOn I p k u univ ↔ MemWkpLocMap I p k u :=
    memWkpLocMapOnGroupoid_univ
  rw [← h, memWkpLocMapOn_iff_chartAt hk isOpen_univ]
  simp only [continuousOn_univ, univ_inter]

end ChartIndependence

/-! ### Composition with differentiable maps -/

section Composition

variable {H₀ : Type*} [TopologicalSpace H₀] {Y : Type*} [TopologicalSpace Y] [ChartedSpace H₀ Y]
  {G : StructureGroupoid H₀} {J : ModelWithCorners ℝ ℂ H₀} {v : Y → M} {S : Set Y}
  [IsManifold I ∞ M] [I.Boundaryless] [CompleteSpace F']

/-- **Composition with `C^ℓ` maps.** If `v` is a local Sobolev map of order `k ≤ 1` on an open set
`S`, for the charts of any structure groupoid, mapping `S` into an open set `t` on which
`f : M → N` is `C^ℓ` with `k ≤ ℓ`, then `f ∘ v` is a local Sobolev map of order `k` on `S`. The
manifold `N` may have corners. -/
theorem MemWkpLocMapOnGroupoid.contMDiffOn_comp {n : ℕ∞ω} {f : M → N} {t : Set M}
    (hv : MemWkpLocMapOnGroupoid G J I p k v S) (hk : k ≤ 1) (hf : ContMDiffOn I I' n f t)
    (hkn : (k : ℕ∞ω) ≤ n) (hS : IsOpen S) (ht : IsOpen t) (hSt : MapsTo v S t) :
    MemWkpLocMapOnGroupoid G J I' p k (f ∘ v) S :=
  hv.contMDiffOn_comp_of_planar (fun hk' _ _ _ _ _ _ _ hw hwc hO hg hmaps ↦ by
      obtain rfl := le_antisymm hk hk'
      exact hw.contDiffOn_comp hwc hO hg hmaps)
    hf hkn hS ht hSt

/-- **Composition with `C^ℓ` maps.** If `v` is a local Sobolev map of order `k ≤ 1`, for the
charts of any structure groupoid, and `f : M → N` is `C^ℓ` with `k ≤ ℓ`, then `f ∘ v` is a local
Sobolev map of order `k`. -/
theorem _root_.ContMDiff.comp_memWkpLocMapGroupoid {n : ℕ∞ω} {f : M → N}
    (hf : ContMDiff I I' n f) (hv : MemWkpLocMapGroupoid G J I p k v) (hk : k ≤ 1)
    (hkn : (k : ℕ∞ω) ≤ n) : MemWkpLocMapGroupoid G J I' p k (f ∘ v) :=
  memWkpLocMapOnGroupoid_univ.mp ((memWkpLocMapOnGroupoid_univ.mpr hv).contMDiffOn_comp hk
    hf.contMDiffOn hkn isOpen_univ isOpen_univ (mapsTo_univ _ _))

variable [IsManifold I' ∞ N] [I'.Boundaryless] [CompleteSpace F]

/-- Composition with a `C^ℓ` diffeomorphism, `ℓ ≥ k`, preserves and reflects the local Sobolev
classes of order `k ≤ 1` on open sets, for the charts of any structure groupoid. -/
theorem _root_.Diffeomorph.memWkpLocMapOnGroupoid_diffeomorph_comp_iff {n : ℕ∞ω}
    (e : M ≃ₘ^n⟮I, I'⟯ N) (hk : k ≤ 1) (hkn : (k : ℕ∞ω) ≤ n) (hS : IsOpen S) :
    MemWkpLocMapOnGroupoid G J I' p k (e ∘ v) S ↔ MemWkpLocMapOnGroupoid G J I p k v S := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.contMDiffOn_comp hk e.contMDiff.contMDiffOn hkn hS isOpen_univ
    (mapsTo_univ _ _)⟩
  have := h.contMDiffOn_comp hk e.symm.contMDiff.contMDiffOn hkn hS isOpen_univ (mapsTo_univ _ _)
  simpa [Function.comp_def] using this

/-- Composition with a `C^ℓ` diffeomorphism, `ℓ ≥ k`, preserves and reflects the local Sobolev
classes of order `k ≤ 1`, for the charts of any structure groupoid. -/
theorem _root_.Diffeomorph.memWkpLocMapGroupoid_diffeomorph_comp_iff {n : ℕ∞ω}
    (e : M ≃ₘ^n⟮I, I'⟯ N) (hk : k ≤ 1) (hkn : (k : ℕ∞ω) ≤ n) :
    MemWkpLocMapGroupoid G J I' p k (e ∘ v) ↔ MemWkpLocMapGroupoid G J I p k v := by
  rw [← memWkpLocMapOnGroupoid_univ, ← memWkpLocMapOnGroupoid_univ,
    e.memWkpLocMapOnGroupoid_diffeomorph_comp_iff hk hkn isOpen_univ]

end Composition

/-! ### Checks on the plane -/

section Checks

/-- The chart `z ↦ 2 z` of `ℂ` is a holomorphic chart. -/
theorem mulLeft_two_chart_mem_maximalAtlas :
    (Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero).toOpenPartialHomeomorph ∈
      IsManifold.maximalAtlas 𝓘(ℂ) 1 ℂ := by
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_ <;>
  · rw [contMDiffOn_iff_contDiffOn]
    exact (contDiff_const.mul contDiff_id).contDiffOn

omit [ChartedSpace H M] in
/-- **The charts `z` and `2 z` give the same coordinate tests.** For `v : ℂ → M`, every order `k`
and every chart `ψ` of `M`, the coordinate expression of `v` on `S` in the chart `z ↦ 2 z` is in the
planar class `MemWkpLoc p _ k` exactly when the coordinate expression in the identity chart is. -/
theorem memWkpLoc_mulLeft_two_chart_iff {v : ℂ → M} {S : Set ℂ} (ψ : OpenPartialHomeomorph M H) :
    MemWkpLoc p ((Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero).toOpenPartialHomeomorph.target ∩
        (Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero).toOpenPartialHomeomorph.symm ⁻¹'
          (S ∩ v ⁻¹' ψ.source)) k
      (ψ.extend I ∘ v ∘ (Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero).toOpenPartialHomeomorph.symm) ↔
    MemWkpLoc p ((OpenPartialHomeomorph.refl ℂ).target ∩ (OpenPartialHomeomorph.refl ℂ).symm ⁻¹'
        (S ∩ v ⁻¹' ψ.source)) k (ψ.extend I ∘ v ∘ (OpenPartialHomeomorph.refl ℂ).symm) := by
  set A : ℂ ≃L[ℝ] ℂ := (LinearEquiv.smulOfNeZero ℝ ℂ 2 two_ne_zero).toContinuousLinearEquiv
  have hA : ∀ z, A z = 2 * z := fun z ↦ by simp [A, Complex.real_smul]
  have hAs : ∀ z, A.symm z = 2⁻¹ * z := fun z ↦ by
    rw [A.symm_apply_eq, hA, mul_inv_cancel_left₀ two_ne_zero]
  simp only [mfld_simps, Homeomorph.mulLeft₀_symm_apply]
  constructor
  · intro h
    simpa [Function.comp_def, hA, ← mul_assoc] using
      h.comp_continuousLinearEquiv_add A 0 (U := S ∩ v ⁻¹' ψ.source) fun z hz ↦ by
        simpa [hA, ← mul_assoc] using hz
  · intro h
    simpa [Function.comp_def, hAs] using
      h.comp_continuousLinearEquiv_add A.symm 0 fun z hz ↦ by simpa [hAs] using hz

/-- The conjugation chart `z ↦ conj z` of `ℂ` is not a holomorphic chart, so it is never tested
in the definition of the local Sobolev class. -/
theorem conj_chart_notMem_maximalAtlas :
    Complex.conjCLE.toHomeomorph.toOpenPartialHomeomorph ∉ IsManifold.maximalAtlas 𝓘(ℂ) 1 ℂ := by
  intro h
  have hd := contMDiffOn_of_mem_maximalAtlas h
  rw [Homeomorph.toOpenPartialHomeomorph_source, contMDiffOn_univ, contMDiff_iff_contDiff] at hd
  exact Complex.not_differentiableAt_conj 0 ((hd.differentiable one_ne_zero) 0)

end Checks

end TauCeti
