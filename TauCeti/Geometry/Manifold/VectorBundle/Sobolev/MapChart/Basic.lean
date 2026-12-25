/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Sobolev.Map
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Morrey
import TauCeti.Geometry.Manifold.Sobolev.Map.ChainRule
import TauCeti.Geometry.Manifold.Sobolev.Map.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ContinuousW1p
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
* `PartialDiffeomorph.prodMk_snd_apply_mk`, `PartialDiffeomorph.exists_mk_eq_symm`: a fibrewise
  chart `Φ` satisfies `Φ (x, v) = (x, (Φ (x, v)).2)`, and `Φ⁻¹ (x, y)` lies in the fibre over `x`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1.
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set TopologicalSpace
open scoped Manifold ContDiff ENNReal Topology

universe u

namespace PartialDiffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners 𝕜 E₁ H₁}
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners 𝕜 E₂ H₂}
  {M N F : Type*} {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [ChartedSpace H₁ (TotalSpace F V)] [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H₂ (M × N)] {n : ℕ∞ω}
  (Φ : PartialDiffeomorph I₁ I₂ (TotalSpace F V) (M × N) n)

/-- A fibrewise chart `Φ`, a partial diffeomorphism from the total space of `V` to `M × N` over the
identity of `M`, sends a vector `v` over `x` in its source to a pair with first component `x`. -/
theorem prodMk_snd_apply_mk (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj) {x : M} {v : V x}
    (hv : TotalSpace.mk' F x v ∈ Φ.source) :
    (x, (Φ (TotalSpace.mk' F x v)).2) = Φ (TotalSpace.mk' F x v) :=
  Prod.ext (hproj _ hv).symm rfl

/-- The inverse of a fibrewise chart `Φ`, a partial diffeomorphism from the total space of `V` to
`M × N` over the identity of `M`, sends `(x, y)` in its domain to a vector over `x`. -/
theorem exists_mk_eq_symm (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj) {x : M} {y : N}
    (h : (x, y) ∈ Φ.target) : ∃ v : V x, TotalSpace.mk' F x v = Φ.symm (x, y) := by
  rw [← mem_range, TotalSpace.range_mk, mem_preimage, mem_singleton_iff]
  exact (hproj _ (Φ.toPartialEquiv.map_target h)).symm.trans
    (congrArg Prod.fst (Φ.toPartialEquiv.right_inv h))

end PartialDiffeomorph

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

/-- The map `x ↦ φ_x (w x)` defined by an element of `W^{1,p}(V)` with values in the source of a
fibrewise chart `Φ` is a Sobolev map. -/
theorem isSobolevMap_snd_comp_toSection (h : HasContinuousRepresentatives A volume p 1)
    (hn : 1 ≤ n) {w : SobolevSection A volume p 1}
    (hw : ∀ x, TotalSpace.mk' F x (toSection w x) ∈ Φ.source) :
    IsSobolevMap 𝓘(ℝ, E) J p fun x ↦ (Φ (TotalSpace.mk' F x (toSection w x))).2 :=
  ((isSobolevMap_mk_iff_exists_represents A).2 ⟨continuous_toSection h w, w,
    chartValueL_ae_eq_coord_toSection h w⟩).contMDiffOn_comp
      (contMDiff_snd.comp_contMDiffOn Φ.contMDiffOn) hn Φ.open_source hw

omit [CompleteSpace E'] in
/-- If the graph of a Sobolev map `f` lies in the target of a fibrewise chart `Φ`, then the section
`x ↦ Φ⁻¹ (x, f x)` is the continuous representative of an element of `W^{1,p}(V)`. -/
theorem exists_forall_mk_toSection_eq_symm (hn : 1 ≤ n)
    (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj) {f : M → N} (hf : IsSobolevMap 𝓘(ℝ, E) J p f)
    (hfΦ : ∀ x, (x, f x) ∈ Φ.target) :
    ∃ w : SobolevSection A volume p 1,
      ∀ x, TotalSpace.mk' F x (toSection w x) = Φ.symm (x, f x) := by
  choose s hs using fun x ↦ Φ.exists_mk_eq_symm hproj (hfΦ x)
  have hS : IsSobolevMap 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) p fun x ↦ TotalSpace.mk' F x (s x) := by
    simp only [hs]
    exact (isSobolevMap_id.prodMk hf).contMDiffOn_comp Φ.symm.contMDiffOn hn Φ.open_target hfΦ
  obtain ⟨hc, w, hw⟩ := (isSobolevMap_mk_iff_exists_represents A).1 hS
  exact ⟨w, fun x ↦ by rw [← hs, eq_toSection hc hw]⟩

variable (Φ) in
open scoped Classical in
/-- **The chart of a space of Sobolev maps defined by a fibrewise chart.** Let `Φ` be a
diffeomorphism of class `C^n`, `1 ≤ n`, from an open subset of the total space of `V` onto an open
subset of `M × N`, over the identity of `M`. The map `w ↦ (x ↦ (Φ (x, w x)).2)` is a bijection from
the elements of `W^{1,p}(V)` with values in the source of `Φ` onto the maps in `W^{1,p}_loc(M, N)`
with graph in the target of `Φ`. -/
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
    rw [Φ.prodMk_snd_apply_mk hproj (hw x)]
    exact Φ.toPartialEquiv.map_source (hw x)
  map_target' f hf := by
    have hex := exists_forall_mk_toSection_eq_symm (A := A) hn hproj hf.1 hf.2
    rw [dite_eq_left hex]
    exact fun x ↦ hex.choose_spec x ▸ Φ.toPartialEquiv.map_target (hf.2 x)
  left_inv' w hw := by
    have hw' (x : M) : (x, (Φ (TotalSpace.mk' F x (toSection w x))).2) =
        Φ (TotalSpace.mk' F x (toSection w x)) := Φ.prodMk_snd_apply_mk hproj (hw x)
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

/-- The source of the chart is open in the Banach space `W^{1,p}(V)`. -/
theorem isOpen_mapChart_source : IsOpen (mapChart (A := A) (p := p) Φ h hn hproj).source := by
  rw [mapChart_source]
  exact isOpen_setOfPred_forall_mk_toSection_mem h Φ.open_source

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
