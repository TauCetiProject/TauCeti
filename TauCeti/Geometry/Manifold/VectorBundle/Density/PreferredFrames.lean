/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.Density.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.BaseSetChart
import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Map
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.CoordChange
import TauCeti.Topology.VectorBundle.Coordinates

/-!
# Preferred frames of the dual-density bundle

Let `W` be a real vector bundle with normed model fibre over a `C¹` manifold with corners.
In preferred frames, a section of `W →L |Λ|` pairs with a section of `W` by applying the local
covector to the local representative (`TauCeti.RoughDensity.inChartAt_pairing`).

A change of frame acts on the covector by precomposition with the change of frame of `W` and
multiplication by the absolute determinant of the tangent coordinate change
(`TauCeti.coordChangeL_trivializationAt_dualDensity`). For the trivial real line bundle
this leaves just the determinant (`TauCeti.coordChangeL_scalarDensity_apply`). Under a
transition of restricted charts the Jacobian cancels this factor
(`TauCeti.abs_det_smul_coordChangeL_scalarDensity`).
-/

public noncomputable section

open Bundle Set
open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace G W)]
  [FiberBundle G W] [VectorBundle ℝ G W]

/-- **Paired densities in preferred charts.** Read in the preferred chart at `α` and the fixed basis
of the model, the density `x ↦ φ x (u x)` paired from a section `φ` of the dual-density bundle and
a section `u` of `W` is the reading of `φ` in the preferred frame of the dual-density bundle,
applied to the reading of `u` in the preferred trivialization of `W`. -/
theorem RoughDensity.inChartAt_pairing (φ : (x : M) → W x →L[ℝ] DensityBundle I M x)
    (u : (x : M) → W x)
    (α : M) {y : E} (hy : y ∈ (extChartAt I α).target)
    (hyb : (extChartAt I α).symm y ∈ (trivializationAt G W α).baseSet) :
    RoughDensity.inChartAt (fun x ↦ φ x (u x)) (Module.finBasis ℝ E) α y =
      (trivializationAt (G →L[ℝ] ℝ) (fun x ↦ W x →L[ℝ] DensityBundle I M x) α
        ⟨(extChartAt I α).symm y, φ ((extChartAt I α).symm y)⟩).2
        (trivializationAt G W α ⟨(extChartAt I α).symm y, u ((extChartAt I α).symm y)⟩).2 := by
  have hxd : (extChartAt I α).symm y ∈ (trivializationAt ℝ (DensityBundle I M) α).baseSet := by
    rw [DensityBundle.baseSet_trivializationAt]
    exact extChartAt_symm_mem_chart_source hy
  rw [RoughDensity.inChartAt_finBasis_eq_trivializationAt _ α hy]
  simpa only [FirstJetBundle.localRep_apply] using
    (FirstJetBundle.localRep_apply_localRep φ u hyb hxd).symm

/-- In the preferred frame at `α`, a scalar dual density `L : ℝ →L |Λ|` at a point of the chart
domain is read through its value `L 1`, read in the preferred frame of the density line. -/
theorem trivializationAt_scalarDensity_apply_one {α x : M} (hα : x ∈ (extChartAt I α).source)
    (L : Trivial M ℝ x →L[ℝ] DensityBundle I M x) :
    (trivializationAt (ℝ →L[ℝ] ℝ) (fun x ↦ Trivial M ℝ x →L[ℝ] DensityBundle I M x) α
      ⟨x, L⟩).2 1 = (trivializationAt ℝ (DensityBundle I M) α ⟨x, L 1⟩).2 := by
  classical
  -- The paired densities in a chart only see the value of the section at the point.
  let φ : (y : M) → Trivial M ℝ y →L[ℝ] DensityBundle I M y := Pi.single x L
  have h := RoughDensity.inChartAt_pairing (G := ℝ) (W := Trivial M ℝ) φ (fun _ ↦ (1 : ℝ)) α
    ((extChartAt I α).map_source hα) (by simp)
  rw [RoughDensity.inChartAt_finBasis_eq_trivializationAt _ α ((extChartAt I α).map_source hα),
    (extChartAt I α).left_inv hα] at h
  simpa [φ] using h.symm

/-- **Change of preferred frame of the dual-density bundle.** Between the preferred frames at `α'`
and at `α` of the dual-density bundle `W →L |Λ|`, a covector `v` of the model fibre changes into
`|det G_T| • (v ∘ G_W)`, where `G_W` is the change of preferred frame of `W` from `α` to `α'`, and
`G_T = tangentCoordChange I α α' x` the tangent coordinate change from the chart at `α` to the
chart at `α'`, whose determinant is the change of preferred frame of the density line. -/
theorem coordChangeL_trivializationAt_dualDensity {α α' x : M}
    (hx : x ∈ (trivializationAt (G →L[ℝ] ℝ) (fun x ↦ W x →L[ℝ] DensityBundle I M x) α').baseSet ∩
      (trivializationAt (G →L[ℝ] ℝ) (fun x ↦ W x →L[ℝ] DensityBundle I M x) α).baseSet)
    (v : G →L[ℝ] ℝ) :
    (trivializationAt (G →L[ℝ] ℝ) (fun x ↦ W x →L[ℝ] DensityBundle I M x) α').coordChangeL ℝ
        (trivializationAt (G →L[ℝ] ℝ) (fun x ↦ W x →L[ℝ] DensityBundle I M x) α) x v =
      |(tangentCoordChange I α α' x).det| •
        v.comp ((trivializationAt G W α).coordChangeL ℝ (trivializationAt G W α') x :
          G →L[ℝ] G) := by
  have hxW := hx
  rw [hom_trivializationAt_baseSet, hom_trivializationAt_baseSet] at hxW
  have hxD : x ∈ (chartAt H α').source ∩ (chartAt H α).source := by
    rw [← DensityBundle.baseSet_trivializationAt (I := I),
      ← DensityBundle.baseSet_trivializationAt (I := I)]
    exact ⟨hxW.1.2, hxW.2.2⟩
  -- Read in the frames at `α`, the covector `v` given in the frames at `α'` is conjugated by the
  -- frame changes of `W` and of the density line.
  rw [Trivialization.coordChangeL_apply _ _ hx, hom_trivializationAt_apply,
    ContinuousLinearMap.inCoordinates_eq_coordChangeL_comp (x₁ := α') (y₁ := α') _ hxW.2.1
      hxW.1.1 hxW.2.2 hxW.1.2]
  -- In the frames at `α'`, the point given by `v` in those frames reads as `v`.
  have hv := congrArg Prod.snd (Trivialization.apply_mk_symm _ hx.1 v)
  simp only [hom_trivializationAt_apply] at hv
  rw [hv, DensityBundle.coordChangeL_trivializationAt hxD]
  ext w
  simp

/-- The preferred frames of the scalar dual densities at `α` and `β` differ by the absolute
determinant of the derivative of the chart transition `ext_β ∘ ext_α⁻¹`. -/
theorem coordChangeL_scalarDensity_apply {α β x : M}
    (hα : x ∈ (extChartAt I α).source) (hβ : x ∈ (extChartAt I β).source) (w : ℝ →L[ℝ] ℝ) :
    (trivializationAt (ℝ →L[ℝ] ℝ) (fun x ↦ Trivial M ℝ x →L[ℝ] DensityBundle I M x) β).coordChangeL
      ℝ (trivializationAt (ℝ →L[ℝ] ℝ) (fun x ↦ Trivial M ℝ x →L[ℝ] DensityBundle I M x) α) x w =
      |(fderivWithin ℝ (extChartAt I β ∘ (extChartAt I α).symm) (range I)
        (extChartAt I α x)).det| • w := by
  have hb (γ : M) (hγ : x ∈ (extChartAt I γ).source) : x ∈ (trivializationAt (ℝ →L[ℝ] ℝ)
      (fun x ↦ Trivial M ℝ x →L[ℝ] DensityBundle I M x) γ).baseSet := by
    rw [hom_trivializationAt_baseSet, DensityBundle.baseSet_trivializationAt]
    exact ⟨by simp, by rwa [← extChartAt_source (I := I)]⟩
  rw [coordChangeL_trivializationAt_dualDensity ⟨hb β hβ, hb α hα⟩, tangentCoordChange_def]
  congr 1
  rw [show (trivializationAt ℝ (Trivial M ℝ) α).coordChangeL ℝ
      (trivializationAt ℝ (Trivial M ℝ) β) x = .refl ℝ ℝ from
    Bundle.Trivial.trivialization.coordChangeL (𝕜 := ℝ) M ℝ x]
  rfl

/-- Any subset of the preferred dual-density frame domain at `α` lies in both the
chart source and the preferred frame domain of `W` at `α`. -/
theorem source_subset_of_subset_baseSet {α : M} {s : Set M}
    (hct : s ⊆ (trivializationAt (G →L[ℝ] ℝ)
      (fun x ↦ W x →L[ℝ] DensityBundle I M x) α).baseSet) :
    s ⊆ (chartAt H α).source ∩ (trivializationAt G W α).baseSet := by
  rw [hom_trivializationAt_baseSet, DensityBundle.baseSet_trivializationAt, Set.inter_comm] at hct
  exact hct

/-- Restricting a preferred chart to the dual-density frame gives exactly the domain of the
local representative of a section of `W`. The density frame imposes no further restriction
within the chart. -/
theorem baseSetChart_target_dualDensity [I.Boundaryless] (α : M) :
    (baseSetChart (G →L[ℝ] ℝ) I (fun x ↦ W x →L[ℝ] DensityBundle I M x) α).target =
      (extChartAt I α).target ∩ (extChartAt I α).symm ⁻¹' (trivializationAt G W α).baseSet := by
  rw [baseSetChart_target, hom_trivializationAt_baseSet, DensityBundle.baseSet_trivializationAt]
  exact Set.ext fun _ ↦ ⟨fun h ↦ ⟨h.1, h.2.1⟩,
    fun h ↦ ⟨h.1, h.2, extChartAt_symm_mem_chart_source h.1⟩⟩

variable {α β : M} {c c' : OpenPartialHomeomorph M E}

/-- On the source of the chart transition `κ = c ∘ c'⁻¹`, the change from the frame of the scalar
dual densities at `β` to the frame at `α` is multiplication by `|det Dκ|⁻¹`. -/
theorem abs_det_smul_coordChangeL_scalarDensity {y : E}
    (hs : c.source ⊆ (extChartAt I α).source) (hcα : ∀ x ∈ c.source, c x = extChartAt I α x)
    (hs' : c'.source ⊆ (extChartAt I β).source) (hcβ : ∀ x ∈ c'.source, c' x = extChartAt I β x)
    (hy : y ∈ (c'.symm.trans c).source) (w : ℝ →L[ℝ] ℝ) :
    |(fderiv ℝ (c'.symm.trans c) y).det| • (trivializationAt (ℝ →L[ℝ] ℝ)
        (fun x ↦ Trivial M ℝ x →L[ℝ] DensityBundle I M x) β).coordChangeL ℝ
        (trivializationAt (ℝ →L[ℝ] ℝ) (fun x ↦ Trivial M ℝ x →L[ℝ] DensityBundle I M x) α)
        (c'.symm y) w = w := by
  rw [coordChangeL_scalarDensity_apply (x := c'.symm y) (hs hy.2) (hs' (c'.map_target hy.1)),
    ← tangentCoordChange_def, smul_smul,
    abs_det_fderiv_mul_abs_det_tangentCoordChange hs hs' hcα hcβ hy, one_smul]

end TauCeti
