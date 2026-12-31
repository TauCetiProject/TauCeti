/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Sobolev.Map
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Morrey
import TauCeti.Data.Bundle.PartialEquiv
import TauCeti.Geometry.Manifold.Sobolev.Map.ChainRule
import TauCeti.Geometry.Manifold.Sobolev.Map.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.SobolevMap

/-!
# Charts of spaces of Sobolev maps from fibrewise charts

Let `M` be a closed manifold and `N` a manifold without boundary. A fibrewise chart around a map
`u : M → N` is a diffeomorphism `Φ (x, v) = (x, φ_x v)` from an open subset of the total space of a
vector bundle `V → M` onto an open subset of `M × N`; the main example, for `V = u^* TN`, is
`Φ (x, v) = (x, exp_{u x} v)`. When the elements of `W^{1,p}(V)` have continuous representatives,
for instance for `p` above the dimension of `M`, composition with `Φ` turns sections into maps. This
file shows that `w ↦ (x ↦ φ_x (w x))` is a bijection from the elements of the Banach space
`W^{1,p}(V)` with values in the source of `Φ` onto the Sobolev maps `f : M → N` whose graph lies in
the target of `Φ`. The graph condition is open in the topology of uniform convergence
(`ContinuousMap.isOpen_setOfPred_forall_prodMk_mem`).

## Main definitions

* `TauCeti.SobolevSection.mapChart`: this bijection, as a `PartialEquiv` from `W^{1,p}(V)` to the
  functions `M → N`.

## Main results

* `TauCeti.SobolevSection.mapChart_source`, `TauCeti.SobolevSection.mapChart_target`,
  `TauCeti.SobolevSection.mapChart_apply`: its source, target and values.
* `TauCeti.SobolevSection.mk_toSection_mapChart_symm`: the inverse sends `f` to the section
  `x ↦ Φ⁻¹ (x, f x)`.
* `TauCeti.SobolevSection.isOpen_mapChart_source`: the source is open in `W^{1,p}(V)`.
* `TauCeti.SobolevSection.mapChart_ofExponentLEL`,
  `TauCeti.SobolevSection.ofExponentLEL_mem_mapChart_source_iff`: the chart commutes with lowering
  the exponent `p`.
* `TauCeti.SobolevSection.tendsto_nhds_of_eventually_coe_eq_mapChart`: the chart is continuous for
  the topology of uniform convergence on the maps `M → N`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set TopologicalSpace
open scoped Manifold ContDiff ENNReal Topology

universe u

namespace TauCeti

namespace SobolevSection

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle 1 F V 𝓘(ℝ, E)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {A : FiniteBundleAtlas E M F V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ∞ω}
  {Φ : PartialDiffeomorph (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod J) (TotalSpace F V) (M × N) n}

/-- Suppose that the elements of `W^{1,p}(V)` have continuous representatives. The map
`x ↦ φ_x (w x)` defined by an element `w` of `W^{1,p}(V)` with values in the source of a fibrewise
chart `Φ` of class `C¹` is a Sobolev map. -/
theorem isSobolevMap_snd_comp_toSection (h : HasContinuousRepresentatives A volume p 1)
    (hn : 1 ≤ n) {w : SobolevSection A volume p 1}
    (hw : ∀ x, TotalSpace.mk' F x (toSection w x) ∈ Φ.source) :
    IsSobolevMap 𝓘(ℝ, E) J p fun x ↦ (Φ (TotalSpace.mk' F x (toSection w x))).2 :=
  ((isSobolevMap_mk_iff_exists_represents A).2 ⟨continuous_toSection h w, w,
    chartValueL_ae_eq_coord_toSection h w⟩).contMDiffOn_comp
      (contMDiff_snd.comp_contMDiffOn Φ.contMDiffOn) hn Φ.open_source hw

omit [CompleteSpace E'] in
/-- If the graph of a Sobolev map `f` lies in the target of a fibrewise chart `Φ` of class `C¹`,
then the section `x ↦ Φ⁻¹ (x, f x)` is the continuous representative of an element of
`W^{1,p}(V)`. -/
theorem exists_forall_mk_toSection_eq_symm (hn : 1 ≤ n)
    (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj) {f : M → N} (hf : IsSobolevMap 𝓘(ℝ, E) J p f)
    (hfΦ : ∀ x, (x, f x) ∈ Φ.target) :
    ∃ w : SobolevSection A volume p 1,
      ∀ x, TotalSpace.mk' F x (toSection w x) = Φ.symm (x, f x) := by
  choose s hs using fun x ↦ Φ.toPartialEquiv.exists_mk_eq_symm hproj (hfΦ x)
  have hS : IsSobolevMap 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) p fun x ↦ TotalSpace.mk' F x (s x) := by
    simp only [hs]
    exact (isSobolevMap_id.prodMk hf).contMDiffOn_comp Φ.symm.contMDiffOn hn Φ.open_target hfΦ
  obtain ⟨hc, w, hw⟩ := (isSobolevMap_mk_iff_exists_represents A).1 hS
  exact ⟨w, fun x ↦ by rw [← eq_toSection hc hw]; exact hs x⟩

variable (Φ) in
open scoped Classical in
/-- **The chart of a space of Sobolev maps defined by a fibrewise chart.** Let `Φ` be a
diffeomorphism of class `C^n`, `1 ≤ n`, from an open subset of the total space of `V` onto an open
subset of `M × N`, over the identity of `M`, and suppose that the elements of `W^{1,p}(V)` have
continuous representatives. The map `w ↦ (x ↦ (Φ (x, w x)).2)` is a bijection from the elements of
`W^{1,p}(V)` with values in the source of `Φ` onto the maps in `W^{1,p}_loc(M, N)` with graph in the
target of `Φ`. -/
def mapChart (h : HasContinuousRepresentatives A volume p 1) (hn : 1 ≤ n)
    (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj) :
    PartialEquiv (SobolevSection A volume p 1) (M → N) where
  toFun w x := (Φ (TotalSpace.mk' F x (toSection w x))).2
  invFun f := if hf : ∃ w : SobolevSection A volume p 1,
    ∀ x, TotalSpace.mk' F x (toSection w x) = Φ.symm (x, f x) then hf.choose else 0
  source := {w | ∀ x, TotalSpace.mk' F x (toSection w x) ∈ Φ.source}
  target := {f | IsSobolevMap 𝓘(ℝ, E) J p f ∧ ∀ x, (x, f x) ∈ Φ.target}
  map_source' w hw := by
    refine ⟨isSobolevMap_snd_comp_toSection h hn hw, fun x ↦ ?_⟩
    rw [Φ.toPartialEquiv.prodMk_snd_apply_mk hproj (hw x)]
    exact Φ.toPartialEquiv.map_source (hw x)
  map_target' f hf := by
    have hex := exists_forall_mk_toSection_eq_symm (A := A) hn hproj hf.1 hf.2
    rw [dite_eq_left hex]
    exact fun x ↦ hex.choose_spec x ▸ Φ.toPartialEquiv.map_target (hf.2 x)
  left_inv' w hw := by
    have hw' (x : M) : (x, (Φ (TotalSpace.mk' F x (toSection w x))).2) =
        Φ (TotalSpace.mk' F x (toSection w x)) := Φ.toPartialEquiv.prodMk_snd_apply_mk hproj (hw x)
    have hex : ∃ v : SobolevSection A volume p 1, ∀ x, TotalSpace.mk' F x (toSection v x) =
        Φ.symm (x, (Φ (TotalSpace.mk' F x (toSection w x))).2) :=
      ⟨w, fun x ↦ by rw [hw' x]; exact (Φ.toPartialEquiv.left_inv (hw x)).symm⟩
    rw [dite_eq_left hex]
    refine toSection_injective h (funext fun x ↦ TotalSpace.mk_injective (F := F) x ?_)
    refine (hex.choose_spec x).trans ?_
    rw [hw' x]
    exact Φ.toPartialEquiv.left_inv (hw x)
  right_inv' f hf := by
    have hex := exists_forall_mk_toSection_eq_symm (A := A) hn hproj hf.1 hf.2
    rw [dite_eq_left hex]
    funext x
    rw [hex.choose_spec x]
    exact congrArg Prod.snd (Φ.toPartialEquiv.right_inv (hf.2 x))

variable (h : HasContinuousRepresentatives A volume p 1) (hn : 1 ≤ n)
  (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj)

/-- The value of the chart at `w` is the map `x ↦ (Φ (x, w x)).2`. -/
@[simp]
theorem mapChart_apply (w : SobolevSection A volume p 1) (x : M) :
    mapChart Φ h hn hproj w x = (Φ (TotalSpace.mk' F x (toSection w x))).2 := (rfl)

/-- The source of the chart consists of the elements of `W^{1,p}(V)` with values in the source of
`Φ`. -/
@[simp]
theorem mapChart_source : (mapChart (A := A) (p := p) Φ h hn hproj).source =
    {w | ∀ x, TotalSpace.mk' F x (toSection w x) ∈ Φ.source} := (rfl)

/-- **The chart does not depend on the exponent.** For `p ≤ q`, the chart on `W^{1,p}(V)` takes at
the image of `w ∈ W^{1,q}(V)` the value of the chart on `W^{1,q}(V)` at `w`. -/
@[simp]
theorem mapChart_ofExponentLEL {q : ℝ≥0∞} [Fact (1 ≤ q)] (hpq : p ≤ q)
    (w : SobolevSection A volume q 1) :
    mapChart Φ h hn hproj (A.sectionChartData.ofExponentLEL volume 1 hpq w) =
      mapChart Φ (h.mono hpq le_rfl) hn hproj w := by
  funext x
  rw [mapChart_apply, mapChart_apply, toSection_ofExponentLEL hpq (h.mono hpq le_rfl)]

/-- For `p ≤ q`, an element of `W^{1,q}(V)` lies in the source of the chart exactly when its image
in `W^{1,p}(V)` does. -/
theorem ofExponentLEL_mem_mapChart_source_iff {q : ℝ≥0∞} [Fact (1 ≤ q)] (hpq : p ≤ q)
    {w : SobolevSection A volume q 1} :
    A.sectionChartData.ofExponentLEL volume 1 hpq w ∈ (mapChart Φ h hn hproj).source ↔
      w ∈ (mapChart Φ (h.mono hpq le_rfl) hn hproj).source := by
  simp only [mapChart_source, mem_ofPred_eq, toSection_ofExponentLEL hpq (h.mono hpq le_rfl)]

/-- The source of the chart is open in the Banach space `W^{1,p}(V)`. -/
theorem isOpen_mapChart_source : IsOpen (mapChart (A := A) (p := p) Φ h hn hproj).source := by
  rw [mapChart_source]
  exact isOpen_setOfPred_forall_mk_toSection_mem h Φ.open_source

/-- **The chart is continuous for uniform convergence**: if `w i → w₀` in `W^{1,p}(V)`, with `w₀`
in the source of the chart, then the continuous maps `x ↦ (Φ (x, w i x)).2` converge to
`x ↦ (Φ (x, w₀ x)).2` in the compact-open topology. -/
theorem tendsto_nhds_of_eventually_coe_eq_mapChart [T2Space M] {w₀ : SobolevSection A volume p 1}
    (hw₀ : w₀ ∈ (mapChart Φ h hn hproj).source) {ι : Type*} {l : Filter ι}
    {w : ι → SobolevSection A volume p 1} (hw : Tendsto w l (𝓝 w₀)) {v₀ : C(M, N)}
    (hv₀ : ⇑v₀ = mapChart Φ h hn hproj w₀) {v : ι → C(M, N)}
    (hv : ∀ᶠ i in l, ⇑(v i) = mapChart Φ h hn hproj (w i)) : Tendsto v l (𝓝 v₀) := by
  rw [ContinuousMap.tendsto_nhds_compactOpen]
  intro K hK O hO hKO
  -- The vectors `z` in the source of `Φ` with `(Φ z).2 ∈ O` if `z.proj ∈ K` form an open set.
  have hopen := Φ.contMDiffOn.continuousOn.isOpen_inter_preimage Φ.open_source
    ((hK.isClosed.isOpen_compl.prod isOpen_univ).union (isOpen_univ.prod hO))
  have h0 (x : M) : TotalSpace.mk' F x (toSection w₀ x) ∈
      Φ.source ∩ Φ ⁻¹' (Kᶜ ×ˢ univ ∪ univ ×ˢ O) := by
    refine ⟨hw₀ x, ?_⟩
    by_cases hxK : x ∈ K
    · refine Or.inr ⟨mem_univ _, ?_⟩
      rw [← mapChart_apply h hn hproj, ← congrFun hv₀ x]
      exact hKO hxK
    · exact Or.inl ⟨(hproj _ (hw₀ x)).symm ▸ hxK, mem_univ _⟩
  filter_upwards [hv, hw.eventually
    ((isOpen_setOfPred_forall_mk_toSection_mem h hopen).mem_nhds h0)] with i hi hmem x hx
  rw [hi, mapChart_apply]
  exact ((hmem x).2.resolve_left fun h' ↦ h'.1 ((hproj _ (hmem x).1).symm ▸ hx)).2

/-- The target of the chart consists of the Sobolev maps with graph in the target of `Φ`. -/
@[simp]
theorem mapChart_target : (mapChart (A := A) (p := p) Φ h hn hproj).target =
    {f | IsSobolevMap 𝓘(ℝ, E) J p f ∧ ∀ x, (x, f x) ∈ Φ.target} := (rfl)

/-- The inverse of the chart sends a Sobolev map `f` with graph in the target of `Φ` to the element
of `W^{1,p}(V)` with continuous representative `x ↦ Φ⁻¹ (x, f x)`. -/
theorem mk_toSection_mapChart_symm {f : M → N} (hf : f ∈ (mapChart (A := A) Φ h hn hproj).target)
    (x : M) : TotalSpace.mk' F x (toSection ((mapChart (A := A) Φ h hn hproj).symm f) x) =
      Φ.symm (x, f x) := by
  have hs := (mapChart (A := A) Φ h hn hproj).map_target hf x
  have hr := congrFun ((mapChart (A := A) Φ h hn hproj).right_inv hf) x
  rw [mapChart_apply] at hr
  have hx : Φ (TotalSpace.mk' F x (toSection ((mapChart (A := A) Φ h hn hproj).symm f) x)) =
      (x, f x) := Prod.ext (hproj _ hs) hr
  rw [← hx]
  exact (Φ.toPartialEquiv.left_inv hs).symm

end SobolevSection

end TauCeti
