/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Hom
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Covariant derivatives read in the charts of a finite bundle atlas

Let `A` be a finite bundle atlas of a real vector bundle `V → M`. An operator `D` from sections of
`V` to `V`-valued one-forms is read in chart `i` through the preferred trivializations of the
tangent bundle and of `V` at the centre of the chart. Its **zeroth-order term**
`A.chartZeroOrder D i`, an `F →L[ℝ] E →L[ℝ] F`-valued function on the chart target, records the
readings of `D` on the frame of chart `i`.

The flat covariant derivative `Manifold.frameCovariantDerivative` of a local frame over the
trivialization of chart `i` is the covariant derivative for which that frame is parallel. Read in
chart `i` it is the ordinary derivative of the reading `A.coord i s` of the section. A covariant
derivative `∇` differs from it by a tensor, so in chart `i` it reads as

`(∇ s)ᵢ = d sᵢ + Zᵢ sᵢ`,

where `sᵢ = A.coord i s` and `Zᵢ = A.chartZeroOrder ∇ i` is the connection form of `∇` in the
frame of chart `i`. On the overlap of two charts the zeroth-order terms are related through the
coordinate change `g` of `V` and the derivative of the chart transition `τ`, up to the derivative
of `g`: `d (g v) + Z' (g v) = g ∘ Z v ∘ dτ`. This is the chart calculus behind the realization of a
smooth covariant derivative on Sobolev sections, whose chart data are `d uᵢ + Zᵢ uᵢ` for the chart
data `uᵢ` of a Sobolev section.

## Main definitions

* `TauCeti.FiniteBundleAtlas.chartZeroOrder`: the zeroth-order term of an operator from sections
  of `V` to `V`-valued one-forms in chart `i`.

## Main results

* `TauCeti.FiniteBundleAtlas.inCoordinates_frameCovariantDerivative`: the flat covariant derivative
  of the frame of chart `i` reads in chart `i` as the derivative of the reading of the section.
* `TauCeti.FiniteBundleAtlas.contDiffOn_chartZeroOrder_of_contMDiffCovariantDerivativeOn`: the
  zeroth-order term of an operator sending smooth sections to smooth one-forms is smooth.
* `TauCeti.FiniteBundleAtlas.exists_norm_chartZeroOrder_apply_le_of_continuousOn`: a continuous
  zeroth-order term is bounded on the closure of the chart image.
* `TauCeti.FiniteBundleAtlas.chartZeroOrder_apply_eq_coord_tangentHom_of_coord_tangentHom_eq`,
  `TauCeti.FiniteBundleAtlas.map_fderiv_coordChangeL_add_chartZeroOrder`: for an operator reading
  in the charts as `L (d sᵢ) + Zᵢ sᵢ` with a continuous linear leading part `L`, `Zᵢ v` is the
  reading of the operator on the section reading as the constant `v`, and the zeroth-order terms of
  two charts on their overlap satisfy `L (d (g v)) + Z' (g v) = g ∘ Z v ∘ dτ`. Covariant
  derivatives (`L` the identity) and real Cauchy–Riemann operators (`L` the complex antilinear
  part) both read this way.
* `IsCovariantDerivativeOn.coord_tangentHom_eq_fderiv_add_chartZeroOrder`: the chart formula
  `(∇ s)ᵢ = d sᵢ + Zᵢ sᵢ` of a covariant derivative, and
  `IsCovariantDerivativeOn.norm_fderiv_coord_le`: the resulting bound
  `‖d sᵢ‖ ≤ ‖(∇ s)ᵢ‖ + ‖Zᵢ‖ ‖sᵢ‖`.
* `IsCovariantDerivativeOn.chartZeroOrder_apply_eq_coord_tangentHom`: on the image of chart `i`,
  `Zᵢ v` is the reading of `∇` on the section reading as the constant `v`.
* `IsCovariantDerivativeOn.fderiv_coordChangeL_add_chartZeroOrder`: the zeroth-order terms of two
  charts on their overlap.
* `IsCovariantDerivativeOn.contDiffOn_chartZeroOrder`: the zeroth-order terms of a smooth covariant
  derivative are smooth.
-/
public section

noncomputable section

open Bundle Module Set
open scoped Manifold ContDiff Topology

universe u

namespace TauCeti

namespace FiniteBundleAtlas

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  (A : FiniteBundleAtlas E M F V)

/-- The reading in chart `i` of the flat covariant derivative of the frame of chart `i` is the
derivative of the reading of the section. -/
theorem inCoordinates_frameCovariantDerivative [ContMDiffVectorBundle 1 F V 𝓘(ℝ, E)]
    {ι : Type*} [Fintype ι] (b : Basis ι ℝ F) (i : Fin A.n) {z : E} (hz : z ∈ A.image i)
    {s : Π x, V x} (hs : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F))
      (fun x ↦ TotalSpace.mk' F x (s x)) ((A.chart i).symm z)) :
    ContinuousLinearMap.inCoordinates E (TangentSpace 𝓘(ℝ, E)) F V (A.center i)
        ((A.chart i).symm z) (A.center i) ((A.chart i).symm z)
        (Manifold.frameCovariantDerivative 𝓘(ℝ, E) b (A.triv i) s ((A.chart i).symm z)) =
      fderiv ℝ (A.coord i s) z := by
  set x := (A.chart i).symm z
  set e := A.triv i
  have hxd : x ∈ A.dom i := A.symm_mem_dom hz
  have hx : x ∈ e.baseSet := A.dom_subset_baseSet i hxd
  have hxc : x ∈ (chartAt E (A.center i)).source := A.dom_subset_chart_source i hxd
  have hzt : z ∈ (extChartAt 𝓘(ℝ, E) (A.center i)).target := by
    simpa using A.closure_image_subset_target i (subset_closure hz)
  -- First, the frame derivative is the derivative of the fibre coordinate `g` of `s` in `e`,
  -- carried back to `V` by `e`.
  set g : M → F := fun y ↦ (e ⟨y, s y⟩).2
  have hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) g x := (e.mdifferentiableAt_section_iff _ s hx).1 hs
  have hcoeff (k : ι) : (fun y ↦ e.localFrameCoeff 𝓘(ℝ, E) b k y (s y)) =ᶠ[𝓝 x]
      fun y ↦ b.coord k (g y) := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    rw [e.localFrameCoeff_eq_coeff hy, Basis.coord_apply]
  rw [Manifold.frameCovariantDerivative_eq_symmL_comp b hg.hasMFDerivAt hcoeff]
  -- Second, the reading of `s` is `g` composed with the inverse of the extended chart, so its
  -- derivative is the chain rule composite.
  have hφ := mdifferentiableWithinAt_extChartAt_symm (I := 𝓘(ℝ, E)) hzt
  rw [modelWithCornersSelf_coe, range_id, mdifferentiableWithinAt_univ] at hφ
  have hφz : (extChartAt 𝓘(ℝ, E) (A.center i)).symm z = x := by simp [x]
  have hcomp : A.coord i s = g ∘ (extChartAt 𝓘(ℝ, E) (A.center i)).symm := by
    ext y
    simp [g, coord_def, e]
  have hd := (hφz ▸ hg).hasMFDerivAt.comp z hφ.hasMFDerivAt
  -- The manifold derivatives between model spaces are maps `E →L[ℝ] F` up to the `TangentSpace`
  -- type synonyms, which `hasMFDerivAt_iff_hasFDerivAt` needs to see through.
  have hd' : HasFDerivAt (g ∘ (extChartAt 𝓘(ℝ, E) (A.center i)).symm)
      (show E →L[ℝ] F from (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) g x).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (A.center i)).symm z)) z :=
    hasMFDerivAt_iff_hasFDerivAt.1 hd
  -- Third, the trivializations of the tangent bundle and of `V` at the centre cancel the chart
  -- derivative and `e` in the reading.
  rw [hcomp, hd'.fderiv, ContinuousLinearMap.inCoordinates,
    ← ContinuousLinearMap.comp_assoc, TangentBundle.symmL_trivializationAt hxc]
  have hzx : extChartAt 𝓘(ℝ, E) (A.center i) x = z := by
    simpa [x] using (A.chart i).right_inv (by simpa using hzt)
  rw [hzx]
  ext v
  -- Unfold the compositions; the tangent space of the model space is `E` by definition.
  change (trivializationAt F V (A.center i)).continuousLinearMapAt ℝ x
      ((trivializationAt F V (A.center i)).symmL ℝ x (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) g x
        (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (A.center i)).symm
          (range 𝓘(ℝ, E)) z v))) =
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) g x
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (A.center i)).symm z v)
  rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ]
  exact (trivializationAt F V (A.center i)).continuousLinearMapAt_symmL hx _

/-! ### The zeroth-order term of an operator in a chart -/

section ZeroOrder

variable [FiniteDimensional ℝ F]

/-- The zeroth-order term of an operator `D` from sections of `V` to `V`-valued one-forms in chart
`i` of `A`: at `z`, the map sending `v = ∑ k, vᵏ bₖ` to `∑ k, vᵏ • (D eₖ)ᵢ z`, where `b` is the
basis `Module.finBasis ℝ F`, `eₖ` is the frame section of chart `i` reading as `bₖ`, and
`(D eₖ)ᵢ` is the reading of `D eₖ` in chart `i`. For a covariant derivative, its values on the
image of chart `i` do not depend on the basis
(`IsCovariantDerivativeOn.chartZeroOrder_apply_eq_coord_tangentHom`). -/
def chartZeroOrder (D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x)
    (i : Fin A.n) (z : E) : F →L[ℝ] E →L[ℝ] F :=
  ∑ k, (LinearMap.toContinuousLinearMap ((finBasis ℝ F).coord k)).smulRight
    (A.tangentHom.coord i (D ((A.triv i).localFrame (finBasis ℝ F) k)) z)

theorem chartZeroOrder_apply (D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x)
    (i : Fin A.n) (z : E) (v : F) :
    A.chartZeroOrder D i z v =
      ∑ k, (finBasis ℝ F).coord k v •
        A.tangentHom.coord i (D ((A.triv i).localFrame (finBasis ℝ F) k)) z := by
  simp [chartZeroOrder]

/-- **Boundedness of the zeroth-order term.** If the zeroth-order term of `D` in chart `i` is
continuous on the points of the chart target lying over the base set of the trivialization of chart
`i`, it is bounded on the closure of the image of chart `i`, a compact subset of that set. -/
theorem exists_norm_chartZeroOrder_apply_le_of_continuousOn
    {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x} {i : Fin A.n}
    (hc : ContinuousOn (A.chartZeroOrder D i)
      ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet)) :
    ∃ C, ∀ z ∈ closure (A.image i : Set E), ∀ v, ‖A.chartZeroOrder D i z v‖ ≤ C * ‖v‖ := by
  obtain ⟨C, hC⟩ := (A.isCompact_chart_image_closure_dom i).exists_bound_of_continuousOn
    (f := A.chartZeroOrder D i) (hc.mono (A.chart_image_closure_dom_subset i))
  exact ⟨C, fun z hz v ↦ (A.chartZeroOrder D i z).le_of_opNorm_le
    (hC z (A.closure_image_subset_chart_image_closure_dom i hz)) v⟩

end ZeroOrder

/-! ### Operators with a chart formula -/

section ChartFormula

variable [FiniteDimensional ℝ F] [ContMDiffVectorBundle 1 F V 𝓘(ℝ, E)]
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x}
  (L : (E →L[ℝ] F) →L[ℝ] E →L[ℝ] F)

/-- Let `D` read in chart `i` at `z` as `L (d sᵢ) + Zᵢ sᵢ` for a continuous linear leading part `L`.
On the image of chart `i`, the zeroth-order term of chart `i` applied to `v` is then the reading of
`D` on the section reading as the constant `v` in the trivialization of chart `i`. In particular it
does not depend on the basis of `F` used to define it. -/
theorem chartZeroOrder_apply_eq_coord_tangentHom_of_coord_tangentHom_eq {i : Fin A.n} {z : E}
    (hz : z ∈ A.image i)
    (hD : ∀ s : Π x, V x, MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F))
      (fun x ↦ TotalSpace.mk' F x (s x)) ((A.chart i).symm z) →
      A.tangentHom.coord i (D s) z =
        L (fderiv ℝ (A.coord i s) z) + A.chartZeroOrder D i z (A.coord i s z))
    (v : F) :
    A.chartZeroOrder D i z v = A.tangentHom.coord i (D fun x ↦ (A.triv i).symm x v) z := by
  have hc : A.coord i (fun x ↦ (A.triv i).symm x v) =ᶠ[𝓝 z] fun _ ↦ v := by
    filter_upwards [(A.image i).isOpen.mem_nhds hz] with y hy using A.coord_triv_symm v hy
  rw [hD _ (Manifold.mdifferentiableAt_symm_of_mem_baseSet v
      (A.dom_subset_baseSet i (A.symm_mem_dom hz))),
    hc.fderiv_eq, fderiv_const_apply, map_zero, zero_add, A.coord_triv_symm v hz]

/-- **Change of chart.** Let `D` read in charts `i` and `i'` as `L (d sᵢ) + Zᵢ sᵢ` for a continuous
linear leading part `L`. On the overlap of the two charts, let `g` be the coordinate change of `V`
from the trivialization of chart `i` to that of chart `i'`, read in chart `i'`, and let `τ` be the
chart transition. The zeroth-order terms of `D` in the two charts are related by
`L (d (g v)) + Z' (g v) = g ∘ Z v ∘ dτ`. -/
theorem map_fderiv_coordChangeL_add_chartZeroOrder {i i' : Fin A.n}
    (hD : ∀ ⦃z : E⦄, z ∈ A.image i → ∀ s : Π x, V x, MDifferentiableAt 𝓘(ℝ, E)
      (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (fun x ↦ TotalSpace.mk' F x (s x)) ((A.chart i).symm z) →
      A.tangentHom.coord i (D s) z =
        L (fderiv ℝ (A.coord i s) z) + A.chartZeroOrder D i z (A.coord i s z))
    (hD' : ∀ ⦃z : E⦄, z ∈ A.image i' → ∀ s : Π x, V x, MDifferentiableAt 𝓘(ℝ, E)
      (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (fun x ↦ TotalSpace.mk' F x (s x)) ((A.chart i').symm z) →
      A.tangentHom.coord i' (D s) z =
        L (fderiv ℝ (A.coord i' s) z) + A.chartZeroOrder D i' z (A.coord i' s z))
    {z : E} (hz : z ∈ A.overlap i i') (v : F) :
    L (fderiv ℝ (fun y ↦ (A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm y) v) z) +
      A.chartZeroOrder D i' z ((A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm z) v) =
    ((A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm z) : F →L[ℝ] F).comp
      ((A.chartZeroOrder D i (A.transition i i' z) v).comp (fderiv ℝ (A.transition i i') z)) := by
  have hz' : z ∈ A.image i' := A.overlap_subset_image i i' hz
  have hτ : A.transition i i' z ∈ A.image i :=
    A.overlap_subset_image i' i (A.transition_mem_overlap hz)
  have hx : (A.chart i').symm z ∈ (A.triv i).baseSet := by
    obtain ⟨x, hx, rfl⟩ := A.mem_overlap.1 hz
    rw [(A.chart i').left_inv (A.dom_subset_chart_source i' hx.2)]
    exact A.dom_subset_baseSet i hx.1
  -- In chart `i'`, the section reading as the constant `v` in chart `i` reads as `g v`.
  have hc : A.coord i' (fun x ↦ (A.triv i).symm x v) =ᶠ[𝓝 z]
      fun y ↦ (A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm y) v := by
    filter_upwards [(A.isOpen_overlap i i').mem_nhds hz] with y hy
    rw [A.coord_eq_coordChange _ hy,
      A.coord_triv_symm v (A.overlap_subset_image i' i (A.transition_mem_overlap hy))]
  rw [← hc.fderiv_eq, ← hc.eq_of_nhds,
    ← hD' hz' _ (Manifold.mdifferentiableAt_symm_of_mem_baseSet v hx),
    A.coord_tangentHom_eq_coordChange _ hz,
    A.chartZeroOrder_apply_eq_coord_tangentHom_of_coord_tangentHom_eq L hτ (hD hτ)]

end ChartFormula

/-! ### Smoothness of the zeroth-order term -/

section Smooth

variable [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x} {n : ℕ∞ω} [ENat.LEInfty n]

/-- **Smoothness of the zeroth-order term.** Let `D` send sections of `V` to `V`-valued one-forms
and let `u` be an open set such that `D` is `C^n` on the points of `u` in the chart source and the
base set of the trivialization of chart `i`, sending sections which are `C^(n + 1)` there to `C^n`
one-forms. Then the zeroth-order term of `D` in chart `i` is `C^n` on the points of the chart
target lying over `u` and that base set. -/
theorem contDiffOn_chartZeroOrder_of_contMDiffCovariantDerivativeOn {u : Set M} (hu : IsOpen u)
    (i : Fin A.n)
    (hD : ContMDiffCovariantDerivativeOn F n D ((A.chart i).source ∩ ((A.triv i).baseSet ∩ u))) :
    ContDiffOn ℝ n (A.chartZeroOrder D i)
      ((A.chart i).target ∩ (A.chart i).symm ⁻¹' ((A.triv i).baseSet ∩ u)) := by
  lift n to ℕ∞ using ENat.LEInfty.ne_top n
  set a : Set M := (A.chart i).source ∩ ((A.triv i).baseSet ∩ u)
  have ha : IsOpen a := (A.chart i).open_source.inter ((A.triv i).open_baseSet.inter hu)
  -- Each frame section is smooth over the base set, so `D` sends it to a `C^n` one-form on `a`,
  -- whose reading in chart `i` is `C^n`.
  refine ContDiffOn.sum fun k _ ↦ contDiffOn_const.smulRight ?_
  have hframe := (((A.triv i).contMDiffOn_localFrame_baseSet (I := 𝓘(ℝ, E)) ∞
    (finBasis ℝ F) k).of_le
      (show (n : ℕ∞ω) + 1 ≤ ∞ from mod_cast (le_top : n + 1 ≤ ⊤))).mono
      (show a ⊆ (A.triv i).baseSet from fun x hx ↦ hx.2.1)
  have hω := ((A.tangentHom.triv i).contMDiffOn_section_iff ha ?_).1 (hD.contMDiff hframe)
  · exact ((hω.contDiffOn_comp_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas _)).congr fun y _ ↦ (A.tangentHom.coord_def i _ y)).mono
        fun y hy ↦ ⟨hy.1, (A.chart i).map_target hy.1, hy.2⟩
  · intro x hx
    simp only [hom_trivializationAt_baseSet, TangentBundle.trivializationAt_baseSet]
    exact ⟨hx.1, hx.2.1⟩

end Smooth

end FiniteBundleAtlas

end TauCeti

/-! ### Covariant derivatives in a chart -/

namespace IsCovariantDerivativeOn

open TauCeti TauCeti.FiniteBundleAtlas

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V 𝓘(ℝ, E)]
  {cov : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x}

/-- **The chart formula of a covariant derivative.** In chart `i` of a finite bundle atlas, a
covariant derivative `∇` over the base set of the trivialization of chart `i` reads as the
derivative of the reading of the section plus the zeroth-order term `chartZeroOrder`:
`(∇ s)ᵢ = d sᵢ + Zᵢ sᵢ`. -/
theorem coord_tangentHom_eq_fderiv_add_chartZeroOrder {A : FiniteBundleAtlas E M F V}
    {i : Fin A.n} (hcov : IsCovariantDerivativeOn F cov (A.triv i).baseSet) {z : E}
    (hz : z ∈ A.image i) {s : Π x, V x}
    (hs : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F))
      (fun x ↦ TotalSpace.mk' F x (s x)) ((A.chart i).symm z)) :
    A.tangentHom.coord i (cov s) z =
      fderiv ℝ (A.coord i s) z + A.chartZeroOrder cov i z (A.coord i s z) := by
  have hx : (A.chart i).symm z ∈ (A.triv i).baseSet := A.dom_subset_baseSet i (A.symm_mem_dom hz)
  rw [coord_tangentHom, Manifold.covariantDerivative_eq_frameCovariantDerivative_add_sum
      (finBasis ℝ F) hcov hx hs,
    ← A.inCoordinates_frameCovariantDerivative (finBasis ℝ F) i hz hs]
  ext v
  simp only [ContinuousLinearMap.inCoordinates, chartZeroOrder_apply, coord_tangentHom,
    ContinuousLinearMap.comp_apply, add_apply, FunLike.coe_sum,
    Finset.sum_apply, smul_apply, map_add, map_sum, map_smul, add_right_inj]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [(A.triv i).localFrameCoeff_eq_coeff hx, Basis.coord_apply, coord_def]

/-- **The derivative of a reading through the covariant derivative.** In chart `i`, at a point where
the section `s` is differentiable, the derivative `d sᵢ = (∇ s)ᵢ - Zᵢ sᵢ` of its reading is bounded
by the readings of `∇ s` and of `s`: `‖d sᵢ‖ ≤ ‖(∇ s)ᵢ‖ + ‖Zᵢ‖ ‖sᵢ‖`, for the zeroth-order term `Zᵢ`
of `∇`. -/
theorem norm_fderiv_coord_le {A : FiniteBundleAtlas E M F V} {i : Fin A.n}
    (hcov : IsCovariantDerivativeOn F cov (A.triv i).baseSet) {z : E} (hz : z ∈ A.image i)
    {s : Π x, V x} (hs : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F))
      (fun x ↦ TotalSpace.mk' F x (s x)) ((A.chart i).symm z)) :
    ‖fderiv ℝ (A.coord i s) z‖ ≤
      ‖A.tangentHom.coord i (cov s) z‖ + ‖A.chartZeroOrder cov i z‖ * ‖A.coord i s z‖ := by
  rw [← sub_eq_iff_eq_add.2 (hcov.coord_tangentHom_eq_fderiv_add_chartZeroOrder hz hs)]
  exact (norm_sub_le _ _).trans (add_le_add_right (ContinuousLinearMap.le_opNorm _ _) _)

/-- On the image of chart `i`, the zeroth-order term of a covariant derivative in chart `i` applied
to `v` is the reading of the covariant derivative of the section reading as the constant `v` in the
trivialization of chart `i`. In particular it does not depend on the basis of `F` used to define
it. -/
theorem chartZeroOrder_apply_eq_coord_tangentHom {A : FiniteBundleAtlas E M F V} {i : Fin A.n}
    (hcov : IsCovariantDerivativeOn F cov (A.triv i).baseSet) {z : E} (hz : z ∈ A.image i)
    (v : F) :
    A.chartZeroOrder cov i z v = A.tangentHom.coord i (cov fun x ↦ (A.triv i).symm x v) z :=
  A.chartZeroOrder_apply_eq_coord_tangentHom_of_coord_tangentHom_eq
    (ContinuousLinearMap.id ℝ (E →L[ℝ] F)) hz
    (fun _ hs ↦ hcov.coord_tangentHom_eq_fderiv_add_chartZeroOrder hz hs) v

/-- **Change of chart.** On the overlap of charts `i` and `i'`, let `g` be the coordinate change of
`V` from the trivialization of chart `i` to that of chart `i'`, read in chart `i'`, and let `τ` be
the chart transition. The zeroth-order terms of a covariant derivative in the two charts are related
by `d (g v) + Z' (g v) = g ∘ Z v ∘ dτ`. -/
theorem fderiv_coordChangeL_add_chartZeroOrder {A : FiniteBundleAtlas E M F V} {i i' : Fin A.n}
    (hcov : IsCovariantDerivativeOn F cov ((A.triv i).baseSet ∪ (A.triv i').baseSet)) {z : E}
    (hz : z ∈ A.overlap i i') (v : F) :
    fderiv ℝ (fun y ↦ (A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm y) v) z +
      A.chartZeroOrder cov i' z ((A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm z) v) =
    ((A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm z) : F →L[ℝ] F).comp
      ((A.chartZeroOrder cov i (A.transition i i' z) v).comp (fderiv ℝ (A.transition i i') z)) :=
  A.map_fderiv_coordChangeL_add_chartZeroOrder (ContinuousLinearMap.id ℝ (E →L[ℝ] F))
    (fun _ hz _ hs ↦ (hcov.mono subset_union_left).coord_tangentHom_eq_fderiv_add_chartZeroOrder
      hz hs)
    (fun _ hz _ hs ↦ (hcov.mono subset_union_right).coord_tangentHom_eq_fderiv_add_chartZeroOrder
      hz hs) hz v

omit [ContMDiffVectorBundle 1 F V 𝓘(ℝ, E)] in
/-- **Smoothness of the zeroth-order term.** If a covariant derivative over the base set of the
trivialization of chart `i` is `C^n` on `M`, its zeroth-order term in chart `i` is `C^n` on the open
set of points of the chart target lying over that base set, which contains the chart image. -/
theorem contDiffOn_chartZeroOrder [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] {n : ℕ∞ω} [ENat.LEInfty n]
    {A : FiniteBundleAtlas E M F V} {i : Fin A.n}
    (hcov : IsCovariantDerivativeOn F cov (A.triv i).baseSet)
    (hs : ContMDiffCovariantDerivativeOn F n cov univ) :
    ContDiffOn ℝ n (A.chartZeroOrder cov i)
      ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet) := by
  have ha : IsOpen ((A.chart i).source ∩ ((A.triv i).baseSet ∩ univ)) :=
    (A.chart i).open_source.inter ((A.triv i).open_baseSet.inter isOpen_univ)
  simpa only [inter_univ] using A.contDiffOn_chartZeroOrder_of_contMDiffCovariantDerivativeOn
    isOpen_univ i (hs.mono_of_isOpen (hcov.mono fun _ hx ↦ hx.2.1) ha (subset_univ _))

end IsCovariantDerivativeOn
