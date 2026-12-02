/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Coordinates of vector-bundle sections along maps

Reading a dependent section in a fixed bundle trivialization gives a model-fibre-valued map
on the parameter domain. This permits manifold differentiation, in particular for covariant
differentiation of tangent fields along maps in submanifold geometry.

The coordinate reading and its algebra laws require only a vector bundle over a topological
space. A section continuous into the total space has a continuous coordinate reading in any
trivialization containing the image point. For a differentiable base map, differentiability of
the total-space section at a point is equivalent to differentiability of its coordinate reading
in any trivialization containing the image point. The corresponding equivalences within a set
hold both for differentiability and for higher manifold regularity. On a boundaryless source, a
`C^n` section read through an inverse chart is `C^n` in the ordinary sense
(`TauCeti.Manifold.contDiffAt_sectionCoord_comp_extChartAt_symm`), and a differentiable one is
differentiable
(`TauCeti.Manifold.differentiableAt_sectionCoord_comp_extChartAt_symm`). A differentiable coordinate
reading has differentiable coordinates in any basis of the model fibre
(`TauCeti.Manifold.mdifferentiableAt_repr_sectionCoord`). On the base set, a section
expands in the local frame of a model-fibre basis with coefficients read from its coordinate
reading (`TauCeti.Manifold.eq_sum_repr_sectionCoord_smul_localFrame`).
-/

public section

open Bundle Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {M : Type*} [TopologicalSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]

variable {N : Type*} (γ : N → M) (W : ∀ t, V (γ t))

variable (𝕜) in
/-- The model-fibre reading of a section `W` along `γ` in the vector-bundle trivialization
centred at `x`. The continuous linear map is defined everywhere, carrying Mathlib's junk value
`0` at parameters with `γ t` outside `(trivializationAt F V x).baseSet`. -/
def sectionCoord (x : M) (t : N) : F :=
  (trivializationAt F V x).continuousLinearMapAt 𝕜 (γ t) (W t)

/-- The defining formula for the coordinate reading of a section along a map. -/
@[simp]
theorem sectionCoord_apply (x : M) (t : N) :
    sectionCoord 𝕜 (F := F) (V := V) γ W x t =
      (trivializationAt F V x).continuousLinearMapAt 𝕜 (γ t) (W t) :=
  (rfl)

/-- Coordinate reading commutes with pointwise addition of sections along a map. -/
@[simp]
theorem sectionCoord_fun_add (W' : ∀ t, V (γ t)) (x : M) :
    sectionCoord 𝕜 (F := F) γ (fun t ↦ W t + W' t) x =
      sectionCoord 𝕜 (F := F) γ W x + sectionCoord 𝕜 (F := F) γ W' x := by
  funext t
  exact map_add _ _ _

/-- Coordinate reading commutes with pointwise subtraction of sections along a map. -/
@[simp]
theorem sectionCoord_fun_sub (W' : ∀ t, V (γ t)) (x : M) :
    sectionCoord 𝕜 (F := F) γ (fun t ↦ W t - W' t) x =
      sectionCoord 𝕜 (F := F) γ W x - sectionCoord 𝕜 (F := F) γ W' x := by
  funext t
  exact map_sub _ _ _

/-- Coordinate reading commutes with finite sums of sections along a map. -/
@[simp]
theorem sectionCoord_fun_sum {ι : Type*} (A : Finset ι) (U : ι → ∀ t, V (γ t)) (x : M) :
    sectionCoord 𝕜 (F := F) γ (fun t ↦ ∑ i ∈ A, U i t) x =
      fun t ↦ ∑ i ∈ A, sectionCoord 𝕜 (F := F) γ (U i) x t := by
  classical
  funext t
  simp only [sectionCoord_apply, map_sum]

/-- Coordinate reading commutes with pointwise scalar multiplication of a section along a map. -/
@[simp]
theorem sectionCoord_fun_smul (f : N → 𝕜) (x : M) :
    sectionCoord 𝕜 (F := F) γ (fun t ↦ f t • W t) x = f • sectionCoord 𝕜 (F := F) γ W x := by
  funext t
  exact map_smul _ _ _

/-- Coordinate reading commutes with negation. -/
@[simp]
theorem sectionCoord_fun_neg (x : M) :
    sectionCoord 𝕜 (F := F) γ (fun t ↦ -W t) x = -sectionCoord 𝕜 (F := F) γ W x := by
  funext t
  exact map_neg _ _

/-- Coordinate reading commutes with addition of Pi sections. -/
@[simp]
theorem sectionCoord_add (W' : ∀ t, V (γ t)) (x : M) :
    sectionCoord 𝕜 (F := F) γ (W + W') x =
      sectionCoord 𝕜 (F := F) γ W x + sectionCoord 𝕜 (F := F) γ W' x := by
  ext t
  simp only [sectionCoord_apply, Pi.add_apply, map_add]

/-- Coordinate reading commutes with subtraction of Pi sections. -/
@[simp]
theorem sectionCoord_sub (W' : ∀ t, V (γ t)) (x : M) :
    sectionCoord 𝕜 (F := F) γ (W - W') x =
      sectionCoord 𝕜 (F := F) γ W x - sectionCoord 𝕜 (F := F) γ W' x := by
  ext t
  simp only [sectionCoord_apply, Pi.sub_apply, map_sub]

/-- Coordinate reading commutes with negation of Pi sections. -/
@[simp]
theorem sectionCoord_neg (x : M) :
    sectionCoord 𝕜 (F := F) γ (-W) x =
      -sectionCoord 𝕜 (F := F) γ W x := by
  ext t
  simp only [sectionCoord_apply, Pi.neg_apply, map_neg]

/-- Coordinate reading commutes with pointwise scalar multiplication of Pi sections. -/
@[simp]
theorem sectionCoord_smul (f : N → 𝕜) (x : M) :
    sectionCoord 𝕜 (F := F) γ (f • W) x =
      f • sectionCoord 𝕜 (F := F) γ W x := by
  ext t
  simp only [sectionCoord_apply, Pi.smul_apply', map_smul]

/-- Coordinate reading commutes with finite sums of Pi sections. -/
@[simp]
theorem sectionCoord_sum {ι : Type*} (A : Finset ι) (U : ι → ∀ t, V (γ t)) (x : M) :
    sectionCoord 𝕜 (F := F) γ (∑ i ∈ A, U i) x =
      ∑ i ∈ A, sectionCoord 𝕜 (F := F) γ (U i) x := by
  ext t
  simp only [sectionCoord_apply, Finset.sum_apply, map_sum]

/-- Coordinate reading commutes with multiplication by a constant scalar. -/
@[simp]
theorem sectionCoord_const_smul (c : 𝕜) (x : M) :
    sectionCoord 𝕜 (F := F) γ (c • W) x = c • sectionCoord 𝕜 (F := F) γ W x := by
  funext t
  exact map_smul _ _ _

/-- The zero section along a map has zero coordinate reading. -/
@[simp, to_fun (attr := simp) sectionCoord_fun_zero]
theorem sectionCoord_zero (x : M) :
    sectionCoord 𝕜 (F := F) γ (0 : ∀ t, V (γ t)) x = (0 : N → F) := by
  funext t
  exact map_zero _

/-- The coordinate reading of a reparametrized section is the composition of its reading with the
reparametrizing function. -/
@[simp]
theorem sectionCoord_comp {P : Type*} (φ : P → N) (x : M) :
    sectionCoord 𝕜 (F := F) (γ ∘ φ) (fun t ↦ W (φ t)) x =
      sectionCoord 𝕜 (F := F) γ W x ∘ φ := by
  ext t
  simp only [sectionCoord_apply, Function.comp_apply]

/-- Inverting the coordinate reading recovers the section on the trivialization base set. -/
theorem symmL_sectionCoord (x : M) (t : N)
    (hx : γ t ∈ (trivializationAt F V x).baseSet) :
    (trivializationAt F V x).symmL 𝕜 (γ t) (sectionCoord 𝕜 (F := F) γ W x t) = W t := by
  rw [sectionCoord_apply]
  exact (trivializationAt F V x).symmL_continuousLinearMapAt hx (W t)

/-- The coordinate reading at its own base point always reconstructs the section. -/
theorem symmL_sectionCoord_self (t : N) :
    (trivializationAt F V (γ t)).symmL 𝕜 (γ t)
      (sectionCoord 𝕜 (F := F) γ W (γ t) t) = W t :=
  symmL_sectionCoord γ W (γ t) t (FiberBundle.mem_baseSet_trivializationAt F V (γ t))

/-! ### Local-frame expansion -/

/-- At a parameter where `γ t` lies in the trivialization base set at `x`, `W t` expands in the
local frame of a finite model-fibre basis `b` with coefficients read from `sectionCoord γ W x t`. -/
theorem eq_sum_repr_sectionCoord_smul_localFrame {ι : Type*} [Fintype ι]
    (b : Module.Basis ι 𝕜 F) {x : M} {t : N}
    (hx : γ t ∈ (trivializationAt F V x).baseSet) :
    W t = ∑ i, b.repr (sectionCoord 𝕜 (F := F) γ W x t) i •
      (trivializationAt F V x).localFrame b i (γ t) := by
  simpa only [sectionCoord_apply] using
    b.eq_sum_repr_continuousLinearMapAt_smul_localFrame (𝕜 := 𝕜) hx (W t)

/-- Along a filter `l` where `γ` tends to a point `y` in the trivialization base set at `x`, `W`
eventually expands in the local frame of a finite model-fibre basis `b` with coefficients read from
`sectionCoord γ W x`. -/
theorem eventually_eq_sum_repr_sectionCoord_smul_localFrame {ι : Type*} [Fintype ι]
    (b : Module.Basis ι 𝕜 F) {x y : M} {l : Filter N}
    (hγ : Tendsto γ l (𝓝 y)) (hy : y ∈ (trivializationAt F V x).baseSet) :
    ∀ᶠ r in l, W r = ∑ i, b.repr (sectionCoord 𝕜 (F := F) γ W x r) i •
      (trivializationAt F V x).localFrame b i (γ r) :=
  (hγ.eventually ((trivializationAt F V x).open_baseSet.mem_nhds hy)).mono fun _ hr ↦
    eq_sum_repr_sectionCoord_smul_localFrame γ W b hr

section Continuity

variable [TopologicalSpace N]

variable (𝕜) in
/-- A section continuous into the total space within a set has a continuous coordinate reading
within that set in any canonical trivialization whose base set contains the image point. -/
theorem continuousWithinAt_sectionCoord {s : Set N} {x : M} {t : N}
    (h : ContinuousWithinAt (fun r ↦ TotalSpace.mk' F (γ r) (W r)) s t)
    (hx : γ t ∈ (trivializationAt F V x).baseSet) :
    ContinuousWithinAt (sectionCoord 𝕜 (F := F) γ W x) s t :=
  (((trivializationAt F V x).tendsto_mk_nhds_mk_iff 𝕜 hx).1 h.tendsto).2

variable (𝕜) in
/-- A section continuous into the total space at a point has a continuous coordinate reading at
that point in any canonical trivialization whose base set contains the image point. -/
theorem continuousAt_sectionCoord {x : M} {t : N}
    (h : ContinuousAt (fun r ↦ TotalSpace.mk' F (γ r) (W r)) t)
    (hx : γ t ∈ (trivializationAt F V x).baseSet) :
    ContinuousAt (sectionCoord 𝕜 (F := F) γ W x) t := by
  rw [← continuousWithinAt_univ]
  exact continuousWithinAt_sectionCoord 𝕜 γ W h.continuousWithinAt hx

end Continuity

variable
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [ChartedSpace H M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [ContMDiffVectorBundle 1 F V I]

/-- A section differentiable into the total space within a set has a differentiable coordinate
reading within that set whenever the image point belongs to the trivialization base set. -/
theorem mdifferentiableWithinAt_sectionCoord {s : Set N} {x : M} {t : N}
    (h : MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F))
      (fun r ↦ TotalSpace.mk' F (γ r) (W r)) s t)
    (hx : γ t ∈ (trivializationAt F V x).baseSet) :
    MDifferentiableWithinAt J 𝓘(𝕜, F) (sectionCoord 𝕜 (F := F) γ W x) s t := by
  let e := trivializationAt F V x
  obtain ⟨hf, hc⟩ := (e.mdifferentiableWithinAt_totalSpace_iff I
    (fun r ↦ TotalSpace.mk' F (γ r) (W r))
    (e.coe_mem_source.mpr hx)).mp h
  have hbase : ∀ᶠ r in 𝓝[s] t, γ r ∈ e.baseSet :=
    hf.continuousWithinAt.preimage_mem_nhdsWithin (e.open_baseSet.mem_nhds hx)
  exact hc.congr_of_eventuallyEq
    (hbase.mono fun r hr ↦ e.continuousLinearMapAt_apply_of_mem 𝕜 hr (W r))
    (e.continuousLinearMapAt_apply_of_mem 𝕜 hx (W t))

/-- A section differentiable into the total space at a point has a differentiable coordinate
reading at that point whenever its image belongs to the trivialization base set. -/
theorem mdifferentiableAt_sectionCoord {x : M} {t : N}
    (h : MDifferentiableAt J (I.prod 𝓘(𝕜, F))
      (fun r ↦ TotalSpace.mk' F (γ r) (W r)) t)
    (hx : γ t ∈ (trivializationAt F V x).baseSet) :
    MDifferentiableAt J 𝓘(𝕜, F) (sectionCoord 𝕜 (F := F) γ W x) t := by
  rw [← mdifferentiableWithinAt_univ]
  exact mdifferentiableWithinAt_sectionCoord γ W h.mdifferentiableWithinAt hx

/-- For a base map differentiable within a set, differentiability of the coordinate reading
characterizes that of the total-space section within the set. -/
theorem mdifferentiableWithinAt_sectionCoord_iff {s : Set N} {x : M} {t : N}
    (hγ : MDifferentiableWithinAt J I γ s t)
    (hx : γ t ∈ (trivializationAt F V x).baseSet) :
    MDifferentiableWithinAt J 𝓘(𝕜, F) (sectionCoord 𝕜 (F := F) γ W x) s t ↔
      MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F))
        (fun r ↦ TotalSpace.mk' F (γ r) (W r)) s t := by
  refine ⟨fun h ↦ ?_, fun h ↦ mdifferentiableWithinAt_sectionCoord γ W h hx⟩
  let e := trivializationAt F V x
  rw [e.mdifferentiableWithinAt_totalSpace_iff I
    (fun r ↦ TotalSpace.mk' F (γ r) (W r)) (e.coe_mem_source.mpr hx)]
  refine ⟨hγ, h.congr_of_eventuallyEq ?_ ?_⟩
  · filter_upwards
      [hγ.continuousWithinAt.preimage_mem_nhdsWithin (e.open_baseSet.mem_nhds hx)] with r hr
    exact (e.continuousLinearMapAt_apply_of_mem 𝕜 hr (W r)).symm
  · exact (e.continuousLinearMapAt_apply_of_mem 𝕜 hx (W t)).symm

/-- For a differentiable base map, differentiability of the coordinate reading characterizes
that of the total-space section. -/
theorem mdifferentiableAt_sectionCoord_iff {x : M} {t : N}
    (hγ : MDifferentiableAt J I γ t)
    (hx : γ t ∈ (trivializationAt F V x).baseSet) :
    MDifferentiableAt J 𝓘(𝕜, F) (sectionCoord 𝕜 (F := F) γ W x) t ↔
      MDifferentiableAt J (I.prod 𝓘(𝕜, F))
        (fun r ↦ TotalSpace.mk' F (γ r) (W r)) t := by
  rw [← mdifferentiableWithinAt_univ, ← mdifferentiableWithinAt_univ]
  exact mdifferentiableWithinAt_sectionCoord_iff γ W (s := Set.univ)
    hγ.mdifferentiableWithinAt hx

/-- A section along a map is differentiable into the total space at `t` exactly when
the base map and the coordinate reading in the preferred trivialization at `γ t` are
differentiable there. -/
theorem mdifferentiableAt_totalSpace_mk_iff {t : N} :
    MDifferentiableAt J (I.prod 𝓘(𝕜, F)) (fun r ↦ TotalSpace.mk' F (γ r) (W r)) t ↔
      MDifferentiableAt J I γ t ∧
        MDifferentiableAt J 𝓘(𝕜, F) (sectionCoord 𝕜 (F := F) γ W (γ t)) t := by
  have hx := FiberBundle.mem_baseSet_trivializationAt F V (γ t)
  constructor
  · intro h
    exact ⟨((mdifferentiableAt_totalSpace I _).mp h).1, mdifferentiableAt_sectionCoord γ W h hx⟩
  · rintro ⟨hγ, hW⟩
    exact (mdifferentiableAt_sectionCoord_iff γ W hγ hx).mp hW

/-- If the coordinate reading `sectionCoord γ W x` is differentiable at `t`, then each coordinate
function in a model-fibre basis `b` is differentiable at `t`. -/
theorem mdifferentiableAt_repr_sectionCoord [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
    {ι : Type*} (b : Module.Basis ι 𝕜 F) {x : M} {t : N}
    (hW : MDifferentiableAt J 𝓘(𝕜, F) (sectionCoord 𝕜 (F := F) γ W x) t) (i : ι) :
    MDifferentiableAt J 𝓘(𝕜, 𝕜) (fun r ↦ b.repr (sectionCoord 𝕜 (F := F) γ W x r) i) t :=
  (b.coord i).toContinuousLinearMap.differentiableAt.comp_mdifferentiableAt hW

omit [ContMDiffVectorBundle 1 F V I] in
/-- For a base map of class `C^n` within a set, the coordinate reading characterizes
`C^n` regularity of the total-space section within that set. -/
theorem contMDiffWithinAt_sectionCoord_iff {n : ℕ∞ω} {s : Set N} {x : M} {t : N}
    [ContMDiffVectorBundle n F V I]
    (hγ : ContMDiffWithinAt J I n γ s t)
    (hx : γ t ∈ (trivializationAt F V x).baseSet) :
    ContMDiffWithinAt J 𝓘(𝕜, F) n (sectionCoord 𝕜 (F := F) γ W x) s t ↔
      ContMDiffWithinAt J (I.prod 𝓘(𝕜, F)) n
        (fun r ↦ TotalSpace.mk' F (γ r) (W r)) s t := by
  let e := trivializationAt F V x
  have hbase : ∀ᶠ r in 𝓝[s] t, γ r ∈ e.baseSet :=
    hγ.continuousWithinAt.preimage_mem_nhdsWithin (e.open_baseSet.mem_nhds hx)
  have heq : sectionCoord 𝕜 (F := F) γ W x =ᶠ[𝓝[s] t]
      fun r ↦ (e (TotalSpace.mk' F (γ r) (W r))).2 := by
    filter_upwards [hbase] with r hr
    rw [sectionCoord_apply]
    exact e.continuousLinearMapAt_apply_of_mem 𝕜 hr _
  have heq₀ : sectionCoord 𝕜 (F := F) γ W x t =
      (e (TotalSpace.mk' F (γ t) (W t))).2 := by
    rw [sectionCoord_apply]
    exact e.continuousLinearMapAt_apply_of_mem 𝕜 hx _
  rw [e.contMDiffWithinAt_iff (f := fun r ↦ TotalSpace.mk' F (γ r) (W r))
    (e.coe_mem_source.mpr hx)]
  exact ⟨fun h ↦ ⟨hγ, h.congr_of_eventuallyEq heq.symm heq₀.symm⟩,
    fun h ↦ h.2.congr_of_eventuallyEq heq heq₀⟩

omit [ContMDiffVectorBundle 1 F V I] in
/-- A section of class `C^n` at `t` into the total space has a coordinate reading of class `C^n`
at `t` whenever the image point belongs to the trivialization base set. -/
theorem contMDiffAt_sectionCoord {n : ℕ∞ω} {x : M} {t : N} [ContMDiffVectorBundle n F V I]
    (h : ContMDiffAt J (I.prod 𝓘(𝕜, F)) n (fun r ↦ TotalSpace.mk' F (γ r) (W r)) t)
    (hx : γ t ∈ (trivializationAt F V x).baseSet) :
    ContMDiffAt J 𝓘(𝕜, F) n (sectionCoord 𝕜 (F := F) γ W x) t := by
  rw [← contMDiffWithinAt_univ] at h ⊢
  exact (contMDiffWithinAt_sectionCoord_iff γ W
    ((Bundle.contMDiffAt_proj V).comp_contMDiffWithinAt t h) hx).2 h

omit [ContMDiffVectorBundle 1 F V I] in
/-- On a boundaryless source, a section along `γ` that is `C^n` into the total space at the
point over `z` has a `C^n` coordinate reading at `z` when parametrized by the inverse chart at
`p`, in any trivialization whose base set contains the image point. -/
theorem contDiffAt_sectionCoord_comp_extChartAt_symm {n : ℕ∞ω} [ContMDiffVectorBundle n F V I]
    [IsManifold J n N] [J.Boundaryless] {x : M} {p : N} {z : E'}
    (hz : z ∈ (extChartAt J p).target)
    (hW : ContMDiffAt J (I.prod 𝓘(𝕜, F)) n
      (fun r ↦ TotalSpace.mk' F (γ r) (W r)) ((extChartAt J p).symm z))
    (hx : γ ((extChartAt J p).symm z) ∈ (trivializationAt F V x).baseSet) :
    ContDiffAt 𝕜 n (sectionCoord 𝕜 (F := F) γ W x ∘ (extChartAt J p).symm) z :=
  (contMDiffAt_sectionCoord γ W hW hx).contDiffAt_comp_extChartAt_symm_of_mem_target hz

/-- On a boundaryless source, a section along `γ` that is differentiable into the total space at
the point over `z` has a differentiable coordinate reading at `z` when parametrized by the inverse
chart at `p`, in any trivialization whose base set contains the image point. -/
theorem differentiableAt_sectionCoord_comp_extChartAt_symm [IsManifold J 1 N] [J.Boundaryless]
    {x : M} {p : N} {z : E'} (hz : z ∈ (extChartAt J p).target)
    (hW : MDifferentiableAt J (I.prod 𝓘(𝕜, F))
      (fun r ↦ TotalSpace.mk' F (γ r) (W r)) ((extChartAt J p).symm z))
    (hx : γ ((extChartAt J p).symm z) ∈ (trivializationAt F V x).baseSet) :
    DifferentiableAt 𝕜 (sectionCoord 𝕜 (F := F) γ W x ∘ (extChartAt J p).symm) z := by
  have h := (mdifferentiableAt_sectionCoord γ W hW hx).comp_mdifferentiableWithinAt z
    (mdifferentiableWithinAt_extChartAt_symm hz)
  rw [J.range_eq_univ, mdifferentiableWithinAt_univ] at h
  exact h.differentiableAt

end TauCeti.Manifold
