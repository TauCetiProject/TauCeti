/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Submersion
public import TauCeti.Geometry.Manifold.Lorentzian.Null.Hypersurface
public import TauCeti.Geometry.Manifold.RegularValue.Level.Open
import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# Optical functions

Let `g` be a nondegenerate metric of any signature and any class, continuous metrics included, on
a finite-dimensional manifold `M`. An *optical function* on an open set `U` is a `C¹` function `u`
with `du ≠ 0` that solves the eikonal equation `g⁻¹(du, du) = 0` on `U`. In terms of the metric
gradient `grad u = (du)^♯` the equation says that `grad u` is null.

The levels of an optical function are null hypersurfaces with null normal `-grad u`. This is proved
first for every codimension-one immersion along which `u` is locally constant, on manifolds that
may have boundary and corners, and then, when `M` has no boundary, for the level sets
`{x ∈ U | u x = c}` themselves, with their regular-level atlas
`TauCeti.regularLevelOnChartedSpace`. On a manifold without boundary `u` is a submersion at the
points of `U`, so in suitable charts it is a linear projection and its levels are the plaques of a
foliation by null hypersurfaces. At a corner `du ≠ 0` is not enough for this.

The sign of `-grad u` is chosen for the signature `(n, 1)`: in Minkowski space
`-grad (t - ‖x‖) = (1, x / ‖x‖)` is future-directed.

## Main definitions

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsOpticalFunctionOn`: optical functions on an open
  set.

## Main results

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsOpticalFunctionOn.isNullHypersurface` and
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsOpticalFunctionOn.isNormalOn_neg_gradient`:
  codimension-one immersions into the levels of an optical function are null hypersurfaces, and
  `-grad u` is a null normal of every continuous map into a level. Such a
  map is only needed near a point, see `IsOpticalFunctionOn.exists_isNormalOn_neg_gradient`.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsOpticalFunctionOn.isNullHypersurface_level`:
  the level sets of an optical function are null hypersurfaces.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsOpticalFunctionOn.isSubmersionAtOfComplement`:
  an optical function is a submersion.
-/

public section

noncomputable section

open Bundle Function Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H' S] {k : ℕ∞ω}
  (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)

/-- An **optical function** on an open set `U` for a nondegenerate metric `g` of any signature: a
`C¹` function `u` with `du ≠ 0` and `g⁻¹(du, du) = 0` on `U`. The equation is written for the
gradient `grad u = (du)^♯`, as `g(grad u, grad u) = 0`; see `dualForm_mvfderiv`. -/
structure IsOpticalFunctionOn (u : M → ℝ) (U : Set M) : Prop where
  /-- The domain is open. -/
  isOpen : IsOpen U
  /-- The function is `C¹` on the domain. -/
  contMDiffOn : ContMDiffOn I 𝓘(ℝ) 1 u U
  /-- The differential vanishes nowhere on the domain. -/
  mvfderiv_ne_zero : ∀ x ∈ U, mvfderiv I u x ≠ 0
  /-- The eikonal equation. -/
  eikonal : ∀ x ∈ U, g x (g.gradient u x) (g.gradient u x) = 0

namespace IsOpticalFunctionOn

variable {g} {u : M → ℝ} {U : Set M} (hu : g.IsOpticalFunctionOn u U)
include hu

/-- An optical function is `C¹` at every point of its domain. -/
theorem contMDiffAt {x : M} (hx : x ∈ U) : ContMDiffAt I 𝓘(ℝ) 1 u x :=
  hu.contMDiffOn.contMDiffAt (hu.isOpen.mem_nhds hx)

/-- An optical function on a set is one on every open subset. -/
theorem mono {V : Set M} (hV : IsOpen V) (hVU : V ⊆ U) : g.IsOpticalFunctionOn u V :=
  ⟨hV, hu.contMDiffOn.mono hVU, fun x hx ↦ hu.mvfderiv_ne_zero x (hVU hx),
    fun x hx ↦ hu.eikonal x (hVU hx)⟩

/-- The gradient of an optical function is null. -/
theorem isNull_gradient {x : M} (hx : x ∈ U) : (g x).toBilinForm.IsNull (g.gradient u x) :=
  LinearMap.BilinForm.isNull_iff.mpr ⟨by
    rw [ContinuousLinearMap.toBilinForm_apply, hu.eikonal x hx],
    g.gradient_eq_zero_iff.not.mpr (hu.mvfderiv_ne_zero x hx)⟩

/-- Every point of the domain of an optical function is a regular point. -/
theorem isRegularPoint {x : M} (hx : x ∈ U) : IsRegularPoint I 𝓘(ℝ) u x :=
  isRegularPoint_iff_mvfderiv_ne_zero.mpr (hu.mvfderiv_ne_zero x hx)

section Immersion

variable {F : S → M}

/-- **Levels of optical functions are null.** A codimension-one immersion along which an optical
function is locally constant is a null hypersurface. -/
theorem isNullHypersurface (hFU : ∀ y, F y ∈ U)
    (hconst : ∀ y, ∀ᶠ z in 𝓝 y, u (F z) = u (F y)) (hF : Manifold.IsImmersion J I 1 F)
    (hdim : finrank ℝ E' + 1 = finrank ℝ E) : g.IsNullHypersurface J F :=
  ⟨hF, hdim, fun y ↦ (not_restrict_range_mfderiv_nondegenerate_iff
    (hF.mfderiv_injective one_ne_zero y) hdim (hconst y) (hu.mvfderiv_ne_zero _ (hFU y))).mpr
      (hu.eikonal _ (hFU y))⟩

/-- **The null normal of an optical function.** Along a map, continuous on `s`, on which an optical
function `u` is locally constant at the points of `s`, `-grad u` is a normal on `s`; it is a null
normal when the map is a null hypersurface, see `isNullHypersurface`. -/
theorem isNormalOn_neg_gradient {s : Set S} (hF : ContinuousOn F s) (hFU : ∀ y ∈ s, F y ∈ U)
    (hconst : ∀ y ∈ s, ∀ᶠ z in 𝓝 y, u (F z) = u (F y)) :
    g.IsNormalOn J F (fun y ↦ -g.gradient u (F y)) s := by
  have h : g.IsNormalOn J F (fun y ↦ g.gradient u (F y)) s :=
    isNormalOn_gradient hF (fun y hy ↦ hu.contMDiffAt (hFU y hy))
      (fun y hy ↦ hu.mvfderiv_ne_zero _ (hFU y hy)) hconst
  simpa only [neg_one_smul] using
    h.smul (c := fun _ ↦ -1) continuousOn_const fun _ _ ↦ neg_ne_zero.mpr one_ne_zero

/-- Along a continuous map on which an optical function `u` is constant near `y`, `-grad u` is a
normal on a neighbourhood of `y`. -/
theorem exists_isNormalOn_neg_gradient {y : S} (hF : Continuous F) (hFU : F y ∈ U)
    (hconst : ∀ᶠ z in 𝓝 y, u (F z) = u (F y)) :
    ∃ s ∈ 𝓝 y, g.IsNormalOn J F (fun z ↦ -g.gradient u (F z)) s := by
  refine ⟨{z | F z ∈ U ∧ ∀ᶠ w in 𝓝 z, u (F w) = u (F z)}, ?_,
    hu.isNormalOn_neg_gradient hF.continuousOn (fun _ hz ↦ hz.1) fun _ hz ↦ hz.2⟩
  filter_upwards [hF.continuousAt.eventually (hu.isOpen.mem_nhds hFU), hconst,
    eventually_eventually_nhds.mpr hconst] with z hz h h'
  exact ⟨hz, h'.mono fun w hw ↦ hw.trans h.symm⟩

end Immersion

section Boundaryless

variable [I.Boundaryless]

/-- On a manifold without boundary an optical function is a `C¹` submersion: near every point of
its domain it is a linear projection in suitable charts, whose fibres are the plaques of the
foliation by its null levels. -/
theorem isSubmersionAtOfComplement {x : M} (hx : x ∈ U) :
    Manifold.IsSubmersionAtOfComplement (Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ) I 𝓘(ℝ) 1 u x :=
  hu.contMDiffOn.isSubmersionAtOfComplement_of_surjective_mfderiv hu.isOpen hx le_rfl
    (isRegularPoint_iff.mp (hu.isRegularPoint hx))

variable {n : ℕ} (hn : n + 1 = finrank ℝ E) (c : ℝ)

/-- The regular-level atlas of the level `{x ∈ U | u x = c}` of an optical function on a manifold
without boundary. -/
abbrev levelChartedSpace : ChartedSpace (Fin n → ℝ) {x : M // x ∈ U ∧ u x = c} :=
  regularLevelOnChartedSpace (U := ⟨U, hu.isOpen⟩) (fun _ hx ↦ hu.contMDiffAt hx.1)
    (fun _ ↦ Iff.rfl) (fun _ hx ↦ hu.isRegularPoint hx.1)
    (by rw [finrank_self, ← hn, Nat.add_sub_cancel])

/-- The level of an optical function is a `C¹` embedded submanifold. -/
theorem isSmoothEmbedding_level :
    letI := hu.levelChartedSpace hn c
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin n → ℝ) I 1
      (Subtype.val : {x : M // x ∈ U ∧ u x = c} → M) :=
  isSmoothEmbedding_coe_regularLevelOn (U := ⟨U, hu.isOpen⟩) le_rfl
    (fun _ hx ↦ hu.contMDiffAt hx.1) (fun _ ↦ Iff.rfl) (fun _ hx ↦ hu.isRegularPoint hx.1)
    (by rw [finrank_self, ← hn, Nat.add_sub_cancel])

/-- **The level sets of an optical function are null hypersurfaces.** Each level
`{x ∈ U | u x = c}`, with its regular-level atlas, is embedded in `M` as a null hypersurface with
null normal `-grad u`. -/
theorem isNullHypersurface_level :
    letI := hu.levelChartedSpace hn c
    g.IsNullHypersurface 𝓘(ℝ, Fin n → ℝ) (Subtype.val : {x : M // x ∈ U ∧ u x = c} → M) ∧
      g.IsNormalOn 𝓘(ℝ, Fin n → ℝ) (Subtype.val : {x : M // x ∈ U ∧ u x = c} → M)
        (fun x ↦ -g.gradient u x) univ := by
  let := hu.levelChartedSpace hn c
  have hF := (hu.isSmoothEmbedding_level hn c).isImmersion
  have hconst (y : {x : M // x ∈ U ∧ u x = c}) :
      ∀ᶠ z : {x : M // x ∈ U ∧ u x = c} in 𝓝 y, u z = u y :=
    .of_forall fun z ↦ z.property.2.trans y.property.2.symm
  refine ⟨hu.isNullHypersurface (fun y ↦ y.property.1) hconst hF
      (by rw [finrank_fin_fun, hn]),
    hu.isNormalOn_neg_gradient hF.contMDiff.continuous.continuousOn (fun y _ ↦ y.property.1)
      fun y _ ↦ hconst y⟩

end Boundaryless

end IsOpticalFunctionOn

end TauCeti.Manifold.ContMDiffNondegenerateMetric
