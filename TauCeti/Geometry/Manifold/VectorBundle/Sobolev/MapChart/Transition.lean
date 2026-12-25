/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.MapChart.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ContinuousW1p
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Superposition

/-!
# Smoothness of the transition maps between charts of spaces of Sobolev maps

Let `Φ₁` and `Φ₂` be fibrewise charts of class `C^{m+1}`, from open subsets of the total spaces of
two vector bundles `V` and `W` over a closed manifold `M` onto open subsets of `M × N`. Each defines
a chart `TauCeti.SobolevSection.mapChart` of the space of `W^{1,p}` maps from `M` to `N`. This file
shows that the transition map between the two charts is of class `C^m`, from an open subset of the
Banach space `W^{1,p}(V)` to the Banach space `W^{1,p}(W)`. The transition map is the superposition
operator of the fibrewise map `Φ₂⁻¹ ∘ Φ₁`, so this is the omega lemma
(`TauCeti.SobolevSection.contDiffOn_superposition`).

## Main results

* `TauCeti.SobolevSection.isOpen_mapChart_trans_symm_source`: the domain of a transition map is
  open.
* `TauCeti.SobolevSection.contDiffOn_mapChart_trans_symm`: the transition map is of
  class `C^m`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1.
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set TopologicalSpace
open scoped Manifold ContDiff ENNReal Topology

universe u

namespace TauCeti.SobolevSection

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {A : FiniteBundleAtlas E M F V} {B : FiniteBundleAtlas E M G W} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {n : ℕ∞ω}
  {Φ₁ : PartialDiffeomorph (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod J) (TotalSpace F V) (M × N) n}
  {Φ₂ : PartialDiffeomorph (𝓘(ℝ, E).prod 𝓘(ℝ, G)) (𝓘(ℝ, E).prod J) (TotalSpace G W) (M × N) n}
  (hn : 1 ≤ n) (h₁ : HasContinuousRepresentatives A volume p 1)
  (h₂ : HasContinuousRepresentatives B volume p 1)
  (hproj₁ : ∀ z ∈ Φ₁.source, (Φ₁ z).1 = z.proj) (hproj₂ : ∀ z ∈ Φ₂.source, (Φ₂ z).1 = z.proj)

section Domain

variable [IsManifold 𝓘(ℝ, E) 1 M] [ContMDiffVectorBundle 1 F V 𝓘(ℝ, E)]
  [ContMDiffVectorBundle 1 G W 𝓘(ℝ, E)]

/-- The domain of the transition map consists of the `w` with values in the overlap of the two
fibrewise charts. -/
theorem mapChart_trans_symm_source :
    ((mapChart (A := A) (p := p) Φ₁ h₁ hn hproj₁).trans
      (mapChart (A := B) (p := p) Φ₂ h₂ hn hproj₂).symm).source =
        {w | ∀ x, TotalSpace.mk' F x (toSection w x) ∈ Φ₁.source ∩ Φ₁ ⁻¹' Φ₂.target} := by
  ext w
  rw [PartialEquiv.trans_source, PartialEquiv.symm_source, mapChart_source, mapChart_target,
    mem_inter_iff, mem_preimage]
  refine ⟨fun hw x ↦ ⟨hw.1 x, ?_⟩, fun hw ↦ ⟨fun x ↦ (hw x).1,
    funext (mapChart_apply h₁ hn hproj₁ w) ▸
      isSobolevMap_snd_comp_toSection h₁ hn fun x ↦ (hw x).1, fun x ↦ ?_⟩⟩
  · have := hw.2.2 x
    rwa [mapChart_apply, show (x, (Φ₁ (TotalSpace.mk' F x (toSection w x))).2) =
      Φ₁ (TotalSpace.mk' F x (toSection w x)) from Prod.ext (hproj₁ _ (hw.1 x)).symm rfl] at this
  · rw [mapChart_apply, show (x, (Φ₁ (TotalSpace.mk' F x (toSection w x))).2) =
      Φ₁ (TotalSpace.mk' F x (toSection w x)) from Prod.ext (hproj₁ _ (hw x).1).symm rfl]
    exact (hw x).2

/-- The domain of the transition map between two charts of the space of Sobolev maps is open. -/
theorem isOpen_mapChart_trans_symm_source :
    IsOpen ((mapChart (A := A) (p := p) Φ₁ h₁ hn hproj₁).trans
      (mapChart (A := B) (p := p) Φ₂ h₂ hn hproj₂).symm).source := by
  rw [mapChart_trans_symm_source]
  exact isOpen_setOf_forall_mk_toSection_mem h₁ (Φ₁.contMDiffOn.continuousOn.isOpen_inter_preimage
    Φ₁.open_source Φ₂.open_target)

end Domain

/-- **The transition maps are smooth.** The transition map between the charts of the space of
`W^{1,p}` maps from `M` to `N` defined by two fibrewise charts of class `C^{m+1}` is a `C^m` map
from an open subset of the Banach space `W^{1,p}(V)` to the Banach space `W^{1,p}(W)`. -/
theorem contDiffOn_mapChart_trans_symm [IsManifold 𝓘(ℝ, E) ∞ M]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, E)] {m : ℕ∞}
    (hmn : ((m + 1 : ℕ∞) : ℕ∞ω) ≤ n) :
    ContDiffOn ℝ (m : ℕ∞ω) ((mapChart (A := A) (p := p) Φ₁ h₁ hn hproj₁).trans
      (mapChart (A := B) (p := p) Φ₂ h₂ hn hproj₂).symm)
      ((mapChart (A := A) (p := p) Φ₁ h₁ hn hproj₁).trans
        (mapChart (A := B) (p := p) Φ₂ h₂ hn hproj₂).symm).source := by
  classical
  have hO : IsOpen (Φ₁.source ∩ Φ₁ ⁻¹' Φ₂.target) :=
    Φ₁.contMDiffOn.continuousOn.isOpen_inter_preimage Φ₁.open_source Φ₂.open_target
  -- The fibrewise map `Φ₂⁻¹ ∘ Φ₁` on the overlap.
  have hex (x : M) (v : V x) : ∃ v' : W x, TotalSpace.mk' F x v ∈ Φ₁.source ∩ Φ₁ ⁻¹' Φ₂.target →
      TotalSpace.mk' G x v' = Φ₂.symm (Φ₁ (TotalSpace.mk' F x v)) := by
    by_cases hv : TotalSpace.mk' F x v ∈ Φ₁.source ∩ Φ₁ ⁻¹' Φ₂.target
    · have hbase : (Φ₂.symm (Φ₁ (TotalSpace.mk' F x v))).proj = x :=
        (hproj₂ _ (Φ₂.toPartialEquiv.map_target hv.2)).symm.trans
          ((congrArg Prod.fst (Φ₂.toPartialEquiv.right_inv hv.2)).trans (hproj₁ _ hv.1))
      generalize Φ₂.symm (Φ₁ (TotalSpace.mk' F x v)) = z at hbase
      subst hbase
      exact ⟨z.snd, fun _ ↦ rfl⟩
    · exact ⟨0, fun h ↦ (hv h).elim⟩
  choose Ψ hΨ using hex
  have hΨs : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod 𝓘(ℝ, G)) n
      (fun z : TotalSpace F V ↦ TotalSpace.mk' G z.proj (Ψ z.proj z.snd))
      (Φ₁.source ∩ Φ₁ ⁻¹' Φ₂.target) :=
    (Φ₂.symm.contMDiffOn.comp (Φ₁.contMDiffOn.mono inter_subset_left) inter_subset_right).congr
      fun z hz ↦ hΨ z.proj z.snd hz
  rw [mapChart_trans_symm_source]
  refine (contDiffOn_superposition B h₁ m hO (Φ := Ψ) (hΨs.of_le hmn)).congr
    fun w hw ↦ toSection_injective h₂ (funext fun x ↦ TotalSpace.mk_injective (F := G) x ?_)
  have hw' := hw
  rw [← mapChart_trans_symm_source hn h₁ h₂ hproj₁ hproj₂] at hw'
  have hs := toSection_superposition B h₁ (Φ := Ψ) (w := w) fun x ↦
    ((hΨs.contMDiffAt (hO.mem_nhds (hw x))).of_le hn)
  have hx : (x, (Φ₁ (TotalSpace.mk' F x (toSection w x))).2) =
      Φ₁ (TotalSpace.mk' F x (toSection w x)) := Prod.ext (hproj₁ _ (hw x).1).symm rfl
  refine (mk_toSection_mapChart_symm h₂ hn hproj₂ hw'.2 x).trans ?_
  refine (congrArg (fun y ↦ Φ₂.symm (x, y)) (mapChart_apply h₁ hn hproj₁ w x)).trans
    ((congrArg Φ₂.symm hx).trans ?_)
  rw [hs]
  exact (hΨ x _ (hw x)).symm

end TauCeti.SobolevSection
