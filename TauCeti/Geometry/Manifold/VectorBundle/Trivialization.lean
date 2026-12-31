/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import TauCeti.Topology.VectorBundle.Trivialization
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Submersion
import TauCeti.Geometry.Manifold.VectorBundle.MaximalAtlas

/-!
# The fibre coordinate and partial diffeomorphism of a bundle trivialization

Near a point `v₀` of the total space of a fibre bundle, every point can be read in the preferred
trivialization at the base point `v₀.proj`. For a `C^n` model of the total space, the fibre
coordinate of such a point in that trivialization is `C^n` at `v₀`, and in the preferred chart at
`v₀` its derivative is the second projection. That points near `v₀` lie over the base set of the
trivialization is the topological fact
`Bundle.TotalSpace.eventually_proj_mem_baseSet_trivializationAt`.

For a vector bundle, the same reading applies to a `C^n` map from a normed space into the total
space: its fibre part, read through the linear map of the trivialization at the image of the base
point, is a `C^n` map between normed spaces there. Read in the same way, the inclusion of a fibre
into the total space is a continuous linear isomorphism onto the model fibre; hence it is `C^n`
and has injective derivative, whose image is the kernel of the derivative of the projection.
Moreover, every atlas trivialization of a `C^n` vector bundle is a `C^n` partial diffeomorphism
between its source in `TotalSpace F E` and its target `e.baseSet ×ˢ univ` in `B × F`, and hence a
`C^n` local diffeomorphism in both directions. A trivialization over the whole base which is
`C^n` with `C^n` partial inverse is a `C^n` diffeomorphism of the total space onto `B × F`.
Read back through such a trivialization, a `C^n` family of vectors of the model fibre is a `C^n`
section. The matrix of a fibre map in two trivializations is that map conjugated by the frames of
the trivializations.

## Main results

* `Bundle.Trivialization.contMDiffOn_scalarCoordChange`: scalar transitions between two
  maximal-atlas linear frames are `C^n` on their common base.

* `Bundle.TotalSpace.contMDiffAt_trivializationAt_snd`: the fibre coordinate in the
  trivialization at `v₀.proj` is `C^n` at `v₀`.
* `Bundle.TotalSpace.mfderiv_trivializationAt_snd`: in the preferred chart at `v₀`, the derivative
  of that fibre coordinate is the second projection.
* `ContMDiffAt.contDiffAt_continuousLinearMapAt_trivializationAt`: a `C^n` map from a normed space
  into the total space of a vector bundle has `C^n` fibre coordinates in the trivialization at the
  base point of its value.
* `TauCeti.Manifold.contMDiff_totalSpaceMk`, `TauCeti.Manifold.injective_mfderiv_totalSpaceMk`:
  the inclusion of a fibre into the total space of a vector bundle is `C^n` and has injective
  derivative.
* `TauCeti.Manifold.ker_mfderiv_proj_eq_range_mfderiv_totalSpaceMk`: the vertical tangent
  vectors, those killed by the derivative of the projection, are the derivatives of the inclusion
  of the fibre.
* `Bundle.Trivialization.toPartialDiffeomorph`, `Bundle.Trivialization.isLocalDiffeomorphAt`,
  `Bundle.Trivialization.isLocalDiffeomorphAt_symm`: an atlas trivialization of a `C^n` vector
  bundle as a `C^n` partial diffeomorphism and local diffeomorphism.
* `Bundle.Trivialization.toDiffeomorphOfBaseSetEqUniv`: a `C^n` trivialization over the whole
  base, with `C^n` partial inverse, as a `C^n` diffeomorphism `TotalSpace F E ≃ B × F`.
* `Bundle.Trivialization.contMDiffOn_section_symm`: a `C^n` family of vectors of the model fibre,
  read through an atlas trivialization, is a `C^n` section over its base set;
  `TauCeti.Manifold.contMDiffOn_symm_baseSet` and
  `TauCeti.Manifold.mdifferentiableAt_symm_of_mem_baseSet` are the special cases for a constant
  model vector, and `Bundle.Trivialization.contMDiff_section_symmL` extends a family supported in
  the base set by zero to a global `C^n` section.
* `Bundle.Trivialization.contMDiffOn_symmL_comp`: along a `C^n` map `b` into the base set of an
  atlas trivialization, a `C^n` family `u` of model-fibre vectors read through it,
  `p ↦ e.symmL (b p) (u p)`, is `C^n` into the total space;
  `Bundle.Trivialization.contMDiffAt_symmL_comp` is the version at a point.
* `Bundle.Trivialization.contMDiff_symmL_comp`: if instead `b` maps only the topological support of
  `u` into the base set, the same family, extended by zero, is `C^n` on the whole source.
* `Bundle.Trivialization.contDiffOn_coordChangeL_comp_symm`: the bundle transition operator
  composed with an inverse extended chart is `C^n` on subsets of the chart target whose
  inverse-chart images lie in both trivialization base sets.
* `Bundle.Trivialization.isOpen_interior_extChartAt_target_inter_symm_preimage_baseSet`: the
  interior of an extended chart target intersected with the inverse-chart preimage of a
  trivialization's base set is open.
* `TauCeti.contDiffOn_trivialization_comp_chart_symm_of_contMDiff`: the expression of a `C^n`
  section in a chart of the maximal atlas and an atlas trivialization is `C^n`.
* `TauCeti.Manifold.contDiffOn_trivializationAt_extChartAt_symm_prod`: the coordinates, in the
  trivialization at `α` and along the chart at `α`, of a section depending jointly on a parameter
  in a normed space are `C^n` in the parameter and the chart coordinate.
* `TauCeti.continuousAt_comp_symmL_of_contMDiffOn`: covectors `ℓ y` on the fibres along a
  continuous map that are `C^n` in the frames are continuous in the frames.
* `TauCeti.exists_mem_maximalAtlas_source_subset_baseSet`: a chart of the maximal atlas at a
  point over which two fibre bundles are trivial.
* `Bundle.Trivialization.arrowCongr_eq_comp_continuousLinearEquivAt_trans`: the matrix of a fibre
  map in two trivializations, read through identifications of the model fibres, is the map
  conjugated by the frames `L ∘ tₓ` and `L' ∘ t'ₓ`.
-/

public noncomputable section

open Bundle
open scoped Manifold

namespace Bundle.TotalSpace

variable {n : WithTop ℕ∞} {𝕜 B F : Type*} {E : B → Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B]
  [ChartedSpace HB B] [FiberBundle F E]

/-- The fibre coordinate in the trivialization at `v₀.proj` is `C^n` at `v₀`. -/
theorem contMDiffAt_trivializationAt_snd (v₀ : TotalSpace F E) :
    ContMDiffAt (IB.prod 𝓘(𝕜, F)) 𝓘(𝕜, F) n
      (fun v ↦ (trivializationAt F E v₀.proj v).2) v₀ :=
  (contMDiffAt_totalSpace_iff.1 contMDiffAt_id).2

/-- **The derivative of the fibre coordinate is the second projection.** Tangent vectors at `v₀`
are read in the preferred chart at `v₀`, as pairs of a base and a fibre coordinate; in these
coordinates the derivative of the fibre coordinate in the trivialization at `v₀.proj` keeps the
fibre coordinate. -/
theorem mfderiv_trivializationAt_snd (v₀ : TotalSpace F E) :
    mfderiv (IB.prod 𝓘(𝕜, F)) 𝓘(𝕜, F) (fun v ↦ (trivializationAt F E v₀.proj v).2) v₀ =
      ContinuousLinearMap.snd 𝕜 EB F := by
  refine HasMFDerivAt.mfderiv
    ⟨(contMDiffAt_trivializationAt_snd (n := 0) (IB := IB) v₀).continuousAt, ?_⟩
  -- In the preferred chart at `v₀` the fibre coordinate is the second projection of the model.
  have hchart : ∀ y ∈ (extChartAt (IB.prod 𝓘(𝕜, F)) v₀).target,
      writtenInExtChartAt (IB.prod 𝓘(𝕜, F)) 𝓘(𝕜, F) v₀
        (fun v ↦ (trivializationAt F E v₀.proj v).2) y = y.2 := fun y hy ↦ by
    simpa [writtenInExtChartAt] using
      congrArg Prod.snd (FiberBundle.writtenInExtChartAt_trivializationAt hy)
  have hy := mem_extChartAt_target (I := IB.prod 𝓘(𝕜, F)) v₀
  refine (hasFDerivAt_snd (𝕜 := 𝕜) (E := EB) (F := F)).hasFDerivWithinAt.congr_of_eventuallyEq
    ?_ (hchart _ hy)
  filter_upwards [extChartAt_target_mem_nhdsWithin_of_mem hy] with y hy
  exact hchart y hy

end Bundle.TotalSpace

namespace ContMDiffAt

variable {n : WithTop ℕ∞} {𝕜 B F : Type*} {E : B → Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B]
  [ChartedSpace HB B] [FiberBundle F E] [VectorBundle 𝕜 F E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] {b : G → B} {s : ∀ z, E (b z)} {z₀ : G}

/-- A `C^n` map `z ↦ (b z, s z)` from a normed space into the total space of a vector bundle has
`C^n` fibre coordinates in the trivialization at `b z₀`, read through its linear map. -/
theorem contDiffAt_continuousLinearMapAt_trivializationAt
    (h : ContMDiffAt 𝓘(𝕜, G) (IB.prod 𝓘(𝕜, F)) n (fun z ↦ TotalSpace.mk' F (b z) (s z)) z₀) :
    ContDiffAt 𝕜 n (fun z ↦ (trivializationAt F E (b z₀)).continuousLinearMapAt 𝕜 (b z) (s z))
      z₀ := by
  refine (contMDiffAt_iff_contDiffAt.mp
    (contMDiffAt_totalSpace_iff.mp h).2).congr_of_eventuallyEq ?_
  filter_upwards [(contMDiffAt_totalSpace_iff.mp h).1.continuousAt.preimage_mem_nhds
    ((trivializationAt F E (b z₀)).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt F E _))] with z hz
  exact (trivializationAt F E (b z₀)).continuousLinearMapAt_apply_of_mem (R := 𝕜) hz _

end ContMDiffAt

namespace TauCeti.Manifold

variable {n : WithTop ℕ∞} {𝕜 B F : Type*} {E : B → Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B]
  [ChartedSpace HB B] [FiberBundle F E] [VectorBundle 𝕜 F E]

/-- The inclusion of a fibre into the total space of a vector bundle is `C^n`: read in the
trivialization at the base point, it is a continuous linear map into the model fibre. -/
theorem contMDiff_totalSpaceMk (b : B) :
    ContMDiff 𝓘(𝕜, E b) (IB.prod 𝓘(𝕜, F)) n (TotalSpace.mk b : E b → TotalSpace F E) := by
  let e := trivializationAt F E b
  have hb : b ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt F E b
  intro y
  refine contMDiffAt_totalSpace_iff.2 ⟨contMDiffAt_const, ?_⟩
  exact (e.continuousLinearMapAt 𝕜 b).contMDiff.contMDiffAt.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y' ↦ (e.continuousLinearMapAt_apply_of_mem 𝕜 hb y').symm)

/-- The inclusion of a fibre into the total space of a vector bundle has injective derivative:
composed with the fibre coordinate of the trivialization at the base point, it is the linear
isomorphism of that fibre with the model fibre. -/
theorem injective_mfderiv_totalSpaceMk (b : B) (y : E b) :
    Function.Injective
      (mfderiv 𝓘(𝕜, E b) (IB.prod 𝓘(𝕜, F)) (TotalSpace.mk b : E b → TotalSpace F E) y) := by
  let e := trivializationAt F E b
  have hb : b ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt F E b
  have hι : MDifferentiableAt 𝓘(𝕜, E b) (IB.prod 𝓘(𝕜, F))
      (TotalSpace.mk b : E b → TotalSpace F E) y :=
    ((contMDiff_totalSpaceMk (n := 1) b).mdifferentiable one_ne_zero) y
  have hσ : MDifferentiableAt (IB.prod 𝓘(𝕜, F)) 𝓘(𝕜, F) (fun z : TotalSpace F E ↦ (e z).2)
      (TotalSpace.mk b y) :=
    (Bundle.TotalSpace.contMDiffAt_trivializationAt_snd (n := 1) (IB := IB)
      (TotalSpace.mk' F b y)).mdifferentiableAt one_ne_zero
  have hcomp : (fun z : TotalSpace F E ↦ (e z).2) ∘ (TotalSpace.mk b : E b → TotalSpace F E) =
      e.continuousLinearMapAt 𝕜 b :=
    funext fun y' ↦ (e.continuousLinearMapAt_apply_of_mem 𝕜 hb y').symm
  intro w₁ w₂ hw
  -- After the fibre coordinate, the derivative is the injective map `e.continuousLinearMapAt`.
  have h := congrArg (mfderiv (IB.prod 𝓘(𝕜, F)) 𝓘(𝕜, F) (fun z : TotalSpace F E ↦ (e z).2)
    (TotalSpace.mk b y)) hw
  rw [← mfderiv_comp_apply y hσ hι, ← mfderiv_comp_apply y hσ hι, hcomp,
    ContinuousLinearMap.mfderiv_eq] at h
  exact (e.symmL_continuousLinearMapAt (R := 𝕜) hb w₁).symm.trans
    ((congrArg (e.symmL 𝕜 b) h).trans (e.symmL_continuousLinearMapAt (R := 𝕜) hb w₂))

/-- **The vertical tangent space of a vector bundle.** At a point `⟨b, y⟩` of the total space,
the kernel of the derivative of the projection is the image of the derivative of the inclusion of
the fibre over `b`. -/
theorem ker_mfderiv_proj_eq_range_mfderiv_totalSpaceMk (b : B) (y : E b) :
    (mfderiv (IB.prod 𝓘(𝕜, F)) IB (π F E) ⟨b, y⟩).ker =
      (mfderiv 𝓘(𝕜, E b) (IB.prod 𝓘(𝕜, F)) (TotalSpace.mk b : E b → TotalSpace F E) y).range := by
  let e := trivializationAt F E b
  have hb : b ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt F E b
  have hπ : MDifferentiableAt (IB.prod 𝓘(𝕜, F)) IB (π F E) ⟨b, y⟩ :=
    (Bundle.contMDiff_proj E (n := 1) _).mdifferentiableAt one_ne_zero
  have hι : MDifferentiableAt 𝓘(𝕜, E b) (IB.prod 𝓘(𝕜, F))
      (TotalSpace.mk b : E b → TotalSpace F E) y :=
    ((contMDiff_totalSpaceMk (n := 1) b).mdifferentiable one_ne_zero) y
  have hσ : MDifferentiableAt (IB.prod 𝓘(𝕜, F)) 𝓘(𝕜, F) (fun z : TotalSpace F E ↦ (e z).2)
      (TotalSpace.mk b y) :=
    (Bundle.TotalSpace.contMDiffAt_trivializationAt_snd (n := 1) (IB := IB)
      (TotalSpace.mk' F b y)).mdifferentiableAt one_ne_zero
  -- The image lies in the kernel since the projection is constant on the fibre.
  have hle : (mfderiv 𝓘(𝕜, E b) (IB.prod 𝓘(𝕜, F))
      (TotalSpace.mk b : E b → TotalSpace F E) y).range ≤
      (mfderiv (IB.prod 𝓘(𝕜, F)) IB (π F E) ⟨b, y⟩).ker := by
    rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
      ← mfderiv_comp_apply y hπ hι]
    have hfun : (π F E ∘ (TotalSpace.mk b : E b → TotalSpace F E)) = fun _ ↦ b := rfl
    rw [hfun, mfderiv_const]
    rfl
  refine le_antisymm (fun v hv ↦ ?_) hle
  -- In the preferred chart at `⟨b, y⟩`, a vector of the kernel has zero base coordinate, and it
  -- is the image of the vector of `E b` with the same fibre coordinate.
  refine ⟨e.symmL 𝕜 b (ContinuousLinearMap.snd 𝕜 EB F v), ?_⟩
  set u := mfderiv 𝓘(𝕜, E b) (IB.prod 𝓘(𝕜, F)) (TotalSpace.mk b : E b → TotalSpace F E) y
    (e.symmL 𝕜 b (ContinuousLinearMap.snd 𝕜 EB F v))
  have hu : u ∈ (mfderiv (IB.prod 𝓘(𝕜, F)) IB (π F E) ⟨b, y⟩).ker := hle ⟨_, rfl⟩
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Bundle.mfderiv_proj] at hu hv
  have hsnd : ContinuousLinearMap.snd 𝕜 EB F u = ContinuousLinearMap.snd 𝕜 EB F v := by
    have hcomp : (fun z : TotalSpace F E ↦ (e z).2) ∘ (TotalSpace.mk b : E b → TotalSpace F E) =
        e.continuousLinearMapAt 𝕜 b :=
      funext fun y' ↦ (e.continuousLinearMapAt_apply_of_mem 𝕜 hb y').symm
    have h := mfderiv_comp_apply y hσ hι (e.symmL 𝕜 b (ContinuousLinearMap.snd 𝕜 EB F v))
    rw [hcomp, ContinuousLinearMap.mfderiv_eq,
      Bundle.TotalSpace.mfderiv_trivializationAt_snd (IB := IB) (TotalSpace.mk' F b y)] at h
    exact h.symm.trans (e.continuousLinearMapAt_symmL hb _)
  exact Prod.ext (hu.trans hv.symm) hsnd

end TauCeti.Manifold

namespace Bundle.Trivialization

variable {𝕜 B F : Type*} {E : B → Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] (IB : ModelWithCorners 𝕜 EB HB) [TopologicalSpace B]
  [ChartedSpace HB B] (n : WithTop ℕ∞) [FiberBundle F E] [VectorBundle 𝕜 F E]
  [ContMDiffVectorBundle n F E IB]
  (e : Trivialization F (π F E)) [MemTrivializationAtlas e]

/-- An atlas trivialization of a `C^n` vector bundle as a `C^n` partial diffeomorphism between
its open source in `TotalSpace F E` and its open target `e.baseSet ×ˢ univ` in `B × F`. -/
def toPartialDiffeomorph :
    PartialDiffeomorph (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F)) (TotalSpace F E) (B × F) n where
  toPartialEquiv := e.toPartialEquiv
  open_source := e.open_source
  open_target := e.open_target
  contMDiffOn_toFun := e.contMDiffOn
  contMDiffOn_invFun := e.contMDiffOn_symm

/-- The underlying `PartialEquiv` of `e.toPartialDiffeomorph` is `e.toPartialEquiv`. -/
@[simp]
theorem toPartialDiffeomorph_toPartialEquiv :
    (e.toPartialDiffeomorph IB n).toPartialEquiv = e.toPartialEquiv := (rfl)

/-- The source of `e.toPartialDiffeomorph` is `e.source`. -/
theorem toPartialDiffeomorph_source : (e.toPartialDiffeomorph IB n).source = e.source := (rfl)

/-- The target of `e.toPartialDiffeomorph` is `e.target`. -/
theorem toPartialDiffeomorph_target : (e.toPartialDiffeomorph IB n).target = e.target := (rfl)

/-- Coercing `e.toPartialDiffeomorph` to a function recovers `e`. -/
theorem coe_toPartialDiffeomorph : ⇑(e.toPartialDiffeomorph IB n) = e := e.coe_coe.symm

/-- Applying the partial inverse of `e.toPartialDiffeomorph` agrees with
`e.toOpenPartialHomeomorph.symm`. -/
theorem toPartialDiffeomorph_symm_apply (q : B × F) :
    (e.toPartialDiffeomorph IB n).toPartialEquiv.symm q = e.toOpenPartialHomeomorph.symm q := (rfl)

variable {IB n e}

/-- An atlas trivialization of a `C^n` vector bundle is a `C^n` local diffeomorphism at every
point of its source. -/
theorem isLocalDiffeomorphAt {p : TotalSpace F E} (hp : p ∈ e.source) :
    IsLocalDiffeomorphAt (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F)) n e p :=
  TauCeti.isLocalDiffeomorphAt_of_eqOn (Φ := e.toPartialDiffeomorph IB n) hp
    fun _ _ ↦ (congrFun e.coe_coe _).symm

/-- The partial inverse of an atlas trivialization of a `C^n` vector bundle is a `C^n` local
diffeomorphism at every point of its target. -/
theorem isLocalDiffeomorphAt_symm {q : B × F} (hq : q ∈ e.target) :
    IsLocalDiffeomorphAt (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F)) n e.toOpenPartialHomeomorph.symm q :=
  TauCeti.isLocalDiffeomorphAt_of_eqOn (Φ := (e.toPartialDiffeomorph IB n).symm) hq
    fun _ _ ↦ rfl

end Bundle.Trivialization

namespace Bundle.Trivialization

variable {𝕜 B F : Type*} {E : B → Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace (TotalSpace F E)]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B]
  [ChartedSpace HB B] {ET : Type*} [NormedAddCommGroup ET] [NormedSpace 𝕜 ET]
  {HT : Type*} [TopologicalSpace HT] {IT : ModelWithCorners 𝕜 ET HT}
  [ChartedSpace HT (TotalSpace F E)] {n : WithTop ℕ∞} (e : Trivialization F (π F E))

/-- A trivialization over the whole base which is `C^n` with `C^n` partial inverse is a `C^n`
diffeomorphism of the total space onto `B × F`. -/
def toDiffeomorphOfBaseSetEqUniv (he : e.baseSet = Set.univ)
    (h : ContMDiff IT (IB.prod 𝓘(𝕜, F)) n e)
    (h' : ContMDiff (IB.prod 𝓘(𝕜, F)) IT n e.toOpenPartialHomeomorph.symm) :
    TotalSpace F E ≃ₘ^n⟮IT, IB.prod 𝓘(𝕜, F)⟯ B × F where
  toEquiv := (e.toHomeomorphOfBaseSetEqUniv he).toEquiv
  contMDiff_toFun := by
    rw [Homeomorph.coe_toEquiv, coe_toHomeomorphOfBaseSetEqUniv]
    exact h
  contMDiff_invFun := by
    rw [Homeomorph.coe_symm_toEquiv, coe_toHomeomorphOfBaseSetEqUniv_symm]
    exact h'

/-- The diffeomorphism of a smooth trivialization over the whole base is the trivialization. -/
@[simp]
theorem coe_toDiffeomorphOfBaseSetEqUniv (he : e.baseSet = Set.univ)
    (h : ContMDiff IT (IB.prod 𝓘(𝕜, F)) n e)
    (h' : ContMDiff (IB.prod 𝓘(𝕜, F)) IT n e.toOpenPartialHomeomorph.symm) :
    ⇑(e.toDiffeomorphOfBaseSetEqUniv he h h') = e := by
  rw [← Diffeomorph.coe_toHomeomorph]
  exact e.coe_toHomeomorphOfBaseSetEqUniv he

/-- The inverse of the diffeomorphism of a smooth trivialization over the whole base is the
partial inverse of the trivialization. -/
@[simp]
theorem coe_toDiffeomorphOfBaseSetEqUniv_symm (he : e.baseSet = Set.univ)
    (h : ContMDiff IT (IB.prod 𝓘(𝕜, F)) n e)
    (h' : ContMDiff (IB.prod 𝓘(𝕜, F)) IT n e.toOpenPartialHomeomorph.symm) :
    ⇑(e.toDiffeomorphOfBaseSetEqUniv he h h').symm = e.toOpenPartialHomeomorph.symm := by
  rw [← Diffeomorph.coe_toHomeomorph_symm]
  exact e.coe_toHomeomorphOfBaseSetEqUniv_symm he

end Bundle.Trivialization


namespace Bundle.Trivialization

open TopologicalSpace
open scoped ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {n : ℕ∞ω} [ContMDiffVectorBundle n F V I]
  (e e' : Trivialization F (π F V)) [MemTrivializationAtlas e] [MemTrivializationAtlas e']
  {U : Opens M} (hU : (U : Set M) ⊆ e.baseSet) (hU' : (U : Set M) ⊆ e'.baseSet)

/-- The actual frame-change operator as a smooth map on any common open frame domain. -/
def frameTransitionMap : C^n⟮I, U; 𝓘(𝕜, F →L[𝕜] F), F →L[𝕜] F⟯ :=
  ⟨fun x ↦ (e.coordChangeL 𝕜 e' x : F →L[𝕜] F), fun x ↦
    (contMDiffAt_coordChangeL (e := e) (e' := e') (hU x.property) (hU' x.property)).comp x
      contMDiff_subtypeVal.contMDiffAt⟩

/-- Evaluation of the smooth frame-change operator is the native bundle coordinate change. -/
@[simp]
theorem frameTransitionMap_apply (x : U) :
    frameTransitionMap (I := I) (n := n) e e' hU hU' x =
      (e.coordChangeL 𝕜 e' x : F →L[𝕜] F) := by
  rfl

/-- Composing the bundle transition operator `e.coordChangeL 𝕜 e'` with the inverse of an extended
chart at `x` gives a `C^n` map on any subset `S` of `(extChartAt I x).target` whose inverse-chart
images lie in both trivialization base sets (boundary and corner charts included). -/
theorem contDiffOn_coordChangeL_comp_symm [IsManifold I n M] (x : M) {S : Set E}
    (hS : S ⊆ (extChartAt I x).target)
    (hbase : ∀ z ∈ S, (extChartAt I x).symm z ∈ e.baseSet ∩ e'.baseSet) :
    ContDiffOn 𝕜 n (fun z ↦ (e.coordChangeL 𝕜 e' ((extChartAt I x).symm z) : F →L[𝕜] F)) S :=
  fun z hz ↦
    ((contMDiffAt_coordChangeL (e := e) (e' := e') (hbase z hz).1
      (hbase z hz).2).comp_contMDiffWithinAt z
        ((contMDiffOn_extChartAt_symm x z (hS hz)).mono hS)).contDiffWithinAt

end Bundle.Trivialization

namespace Bundle.Trivialization

variable {𝕜 B F : Type*} {E : B → Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B]
  [ChartedSpace HB B] {n : WithTop ℕ∞} [FiberBundle F E] [VectorBundle 𝕜 F E]
  [ContMDiffVectorBundle n F E IB]
  (e : Trivialization F (π F E)) [MemTrivializationAtlas e]

/-- **A `C^n` family of vectors of the model fibre, read through a trivialization, is a `C^n`
section.** Over any subset `U` of the base set of an atlas trivialization `e`, the section
`x ↦ e.symm x (u x)` is `C^n` when `u` is. -/
theorem contMDiffOn_section_symm {U : Set B} (hUe : U ⊆ e.baseSet) {u : B → F}
    (hu : ContMDiffOn IB 𝓘(𝕜, F) n u U) :
    ContMDiffOn IB (IB.prod 𝓘(𝕜, F)) n (fun x ↦ TotalSpace.mk' F x (e.symm x (u x))) U :=
  (e.contMDiffOn_iff (fun _ hx ↦ e.mem_source.mpr (hUe hx))).mpr
    ⟨contMDiffOn_id, hu.congr fun x hx ↦ by rw [e.apply_mk_symm (hUe hx)]⟩

/-- **A `C^n` family of model-fibre vectors read along a map through a trivialization.** For a
map `b : P → B` and a family `u : P → F` of model-fibre vectors, both `C^n` on `s`, with `b`
mapping `s` into the base set of an atlas trivialization `e`, the family
`p ↦ e.symmL (b p) (u p)` is `C^n` into the total space on `s`. -/
theorem contMDiffOn_symmL_comp {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP]
    [TopologicalSpace HP] {IP : ModelWithCorners 𝕜 EP HP} [TopologicalSpace P]
    [ChartedSpace HP P] {b : P → B} {u : P → F} {s : Set P} (hb : ContMDiffOn IP IB n b s)
    (hu : ContMDiffOn IP 𝓘(𝕜, F) n u s) (hs : Set.MapsTo b s e.baseSet) :
    ContMDiffOn IP (IB.prod 𝓘(𝕜, F)) n
      (fun p ↦ TotalSpace.mk' F (b p) (e.symmL 𝕜 (b p) (u p))) s :=
  (e.contMDiffOn_symm.comp (hb.prodMk hu) fun p hp ↦ e.mem_target.2 (hs hp)).congr fun p hp ↦ by
    rw [Function.comp_apply, e.symmL_apply (hs hp)]
    exact e.mk_symm (hs hp) (u p)

/-- **A `C^n` family of model-fibre vectors read along a map through a trivialization, at a point.**
For a map `b : P → B` and a family `u : P → F` of model-fibre vectors, both `C^n` at `p₀`, with
`b p₀` in the base set of an atlas trivialization `e`, the family `p ↦ e.symmL (b p) (u p)` is `C^n`
into the total space at `p₀`. -/
theorem contMDiffAt_symmL_comp {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP]
    [TopologicalSpace HP] {IP : ModelWithCorners 𝕜 EP HP} [TopologicalSpace P]
    [ChartedSpace HP P] {b : P → B} {u : P → F} {p₀ : P} (hb : ContMDiffAt IP IB n b p₀)
    (hu : ContMDiffAt IP 𝓘(𝕜, F) n u p₀) (hp₀ : b p₀ ∈ e.baseSet) :
    ContMDiffAt IP (IB.prod 𝓘(𝕜, F)) n
      (fun p ↦ TotalSpace.mk' F (b p) (e.symmL 𝕜 (b p) (u p))) p₀ := by
  have h := (e.contMDiffOn_symmL_comp (IP := IB.prod 𝓘(𝕜, F)) (n := n) contMDiffOn_fst
    contMDiffOn_snd (s := Prod.fst ⁻¹' e.baseSet) fun _ hq ↦ hq).contMDiffAt
      (x := (b p₀, u p₀)) (continuousAt_fst.preimage_mem_nhds (e.open_baseSet.mem_nhds hp₀))
  exact h.comp p₀ (hb.prodMk hu)

/-- A `C^n` family of model-fibre vectors, read through the linear inverse of an atlas
trivialization, is a `C^n` section on any subset of its base set. -/
theorem contMDiffOn_section_symmL {U : Set B} (hUe : U ⊆ e.baseSet)
    {u : B → F} (hu : ContMDiffOn IB 𝓘(𝕜, F) n u U) :
    ContMDiffOn IB (IB.prod 𝓘(𝕜, F)) n (fun x ↦ TotalSpace.mk' F x (e.symmL 𝕜 x (u x))) U :=
  e.contMDiffOn_symmL_comp contMDiffOn_id hu hUe

/-- **A `C^n` family of model-fibre vectors along a map, supported over the base set of a
trivialization, extends by zero.** For `C^n` maps `b : P → B` and `u : P → F` such that `b` maps
the topological support of `u` into the base set of an atlas trivialization `e`, the family
`p ↦ e.symmL 𝕜 (b p) (u p)`, which vanishes where `b p` is off the base set, is `C^n` from all of
`P` into the total space. -/
theorem contMDiff_symmL_comp {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP]
    [TopologicalSpace HP] {IP : ModelWithCorners 𝕜 EP HP} [TopologicalSpace P]
    [ChartedSpace HP P] {b : P → B} {u : P → F} (hb : ContMDiff IP IB n b)
    (hu : ContMDiff IP 𝓘(𝕜, F) n u) (hs : Set.MapsTo b (tsupport u) e.baseSet) :
    ContMDiff IP (IB.prod 𝓘(𝕜, F)) n
      fun p ↦ TotalSpace.mk' F (b p) (e.symmL 𝕜 (b p) (u p)) := by
  refine contMDiff_of_locally_contMDiffOn fun p ↦ ?_
  by_cases hp : b p ∈ e.baseSet
  · exact ⟨_, e.open_baseSet.preimage hb.continuous, hp,
      e.contMDiffOn_symmL_comp hb.contMDiffOn hu.contMDiffOn fun _ hq ↦ hq⟩
  · -- Off the support of `u` the family is the zero section along `b`.
    refine ⟨(tsupport u)ᶜ, (isClosed_tsupport u).isOpen_compl, fun h ↦ hp (hs h), ?_⟩
    refine ((Bundle.contMDiff_zeroSection 𝕜 E).comp hb).contMDiffOn.congr fun q hq ↦ ?_
    rw [image_eq_zero_of_notMem_tsupport hq, map_zero, Function.comp_apply, zeroSection]

/-- **A `C^n` family of vectors of the model fibre supported in the base set of a trivialization is
a global `C^n` section.** If the topological support of `u` lies in the base set of an atlas
trivialization `e`, the section `x ↦ e.symmL 𝕜 x (u x)`, which vanishes off the base set, is
`C^n` on all of `B`. -/
theorem contMDiff_section_symmL {u : B → F} (hu : ContMDiff IB 𝓘(𝕜, F) n u)
    (hue : tsupport u ⊆ e.baseSet) :
    ContMDiff IB (IB.prod 𝓘(𝕜, F)) n fun x ↦ TotalSpace.mk' F x (e.symmL 𝕜 x (u x)) :=
  e.contMDiff_symmL_comp contMDiff_id hu hue

end Bundle.Trivialization

namespace TauCeti.Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommMonoid (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {e : Trivialization F (π F V)} [MemTrivializationAtlas e]

/-- The section with constant coordinates `v` in a trivialization `e` is `C^n` on the base set of
`e`. -/
theorem contMDiffOn_symm_baseSet {n : WithTop ℕ∞} [ContMDiffVectorBundle n F V I] (v : F) :
    ContMDiffOn I (I.prod 𝓘(𝕜, F)) n (fun y ↦ TotalSpace.mk' F y (e.symm y v)) e.baseSet :=
  e.contMDiffOn_section_symm subset_rfl contMDiffOn_const

/-- The section with constant coordinates `v` in a trivialization `e` is differentiable at each
point of the base set of `e`. -/
theorem mdifferentiableAt_symm_of_mem_baseSet [ContMDiffVectorBundle 1 F V I] (v : F) {x : M}
    (hx : x ∈ e.baseSet) :
    MDifferentiableAt I (I.prod 𝓘(𝕜, F)) (fun y ↦ TotalSpace.mk' F y (e.symm y v)) x :=
  ((contMDiffOn_symm_baseSet (n := 1) v).contMDiffAt (e.open_baseSet.mem_nhds hx)).mdifferentiableAt
    one_ne_zero

end TauCeti.Manifold

namespace Bundle.Trivialization

open Set

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {Z F : Type*} [TopologicalSpace Z] [TopologicalSpace F] {p : Z → B}

/-- The interior of an extended chart target intersected with the inverse-chart preimage of a
trivialization's base set is open in the model space. -/
theorem isOpen_interior_extChartAt_target_inter_symm_preimage_baseSet
    (e : Trivialization F p) (x : B) :
    IsOpen (interior (extChartAt IB x).target ∩ (extChartAt IB x).symm ⁻¹' e.baseSet) :=
  ((continuousOn_extChartAt_symm x).mono interior_subset).isOpen_inter_preimage
    isOpen_interior e.open_baseSet

end Bundle.Trivialization

namespace TauCeti

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommMonoid (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] {n : WithTop ℕ∞} [ContMDiffVectorBundle n F V 𝓘(𝕜, E)]

/-- **The expression of a `C^n` section in a chart and a trivialization is `C^n`.** For a chart `φ`
of the maximal `C^n` atlas of `M` and a trivialization `e` of the bundle's trivialization atlas, the
expression `y ↦ (e ⟨φ.symm y, s (φ.symm y)⟩).2` of a `C^n` section `s` is `C^n` on the open set of
points of `φ.target` lying over `e.baseSet`. -/
theorem contDiffOn_trivialization_comp_chart_symm_of_contMDiff {s : ∀ x, V x}
    (hs : ContMDiff 𝓘(𝕜, E) (𝓘(𝕜, E).prod 𝓘(𝕜, F)) n fun x ↦ TotalSpace.mk' F x (s x))
    {φ : OpenPartialHomeomorph M E} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M)
    (e : Trivialization F (π F V)) [MemTrivializationAtlas e] :
    ContDiffOn 𝕜 n (fun y ↦ (e ⟨φ.symm y, s (φ.symm y)⟩).2) (φ.target ∩ φ.symm ⁻¹' e.baseSet) :=
  (e.contMDiffOn_section_baseSet_iff.1 hs.contMDiffOn).contDiffOn_comp_symm_of_mem_maximalAtlas hφ

end TauCeti

namespace TauCeti

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) (n : WithTop ℕ∞) [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I n M]
  (F₁ : Type*) [TopologicalSpace F₁] (E₁ : M → Type*) [TopologicalSpace (TotalSpace F₁ E₁)]
  [∀ x, TopologicalSpace (E₁ x)] [FiberBundle F₁ E₁]
  (F₂ : Type*) [TopologicalSpace F₂] (E₂ : M → Type*) [TopologicalSpace (TotalSpace F₂ E₂)]
  [∀ x, TopologicalSpace (E₂ x)] [FiberBundle F₂ E₂]

/-- **A chart over which two bundles are trivial.** At every point `x` of `M` there is a chart of
the maximal `C^n` atlas whose source contains `x` and lies in the base sets of the preferred
trivializations at `x` of two fibre bundles over `M`: restrict the preferred chart at `x` to the
intersection of these base sets. -/
theorem exists_mem_maximalAtlas_source_subset_baseSet (x : M) :
    ∃ e ∈ IsManifold.maximalAtlas I n M, x ∈ e.source ∧
      e.source ⊆ (trivializationAt F₁ E₁ x).baseSet ∧
        e.source ⊆ (trivializationAt F₂ E₂ x).baseSet := by
  obtain ⟨e, he, hx, hs⟩ := OpenPartialHomeomorph.exists_mem_maximalAtlas_source_subset (I := I)
    (n := n) ((trivializationAt F₁ E₁ x).open_baseSet.inter
      (trivializationAt F₂ E₂ x).open_baseSet)
    ⟨FiberBundle.mem_baseSet_trivializationAt' x, FiberBundle.mem_baseSet_trivializationAt' x⟩
  exact ⟨e, he, hx, fun _ hy ↦ (hs hy).1, fun _ hy ↦ (hs hy).2⟩

end TauCeti

namespace TauCeti.Manifold

variable {𝕜 Q F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup Q] [NormedSpace 𝕜 Q]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommMonoid (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] {n : WithTop ℕ∞} [IsManifold I n M]
  [ContMDiffVectorBundle n F V I]

/-- **The chart coordinates of a parametrized `C^n` section are `C^n`.** The coordinates, in the
trivialization at `α`, of a section `(q, x) ↦ σ q x` of a vector bundle `V` over `M` depending on a
point `q` of a normed space `Q`, read along the chart at `α`, are `C^n` on
`U × (extChartAt I α).target` when the section is jointly `C^n` at every point of `U × M` and the
chart target lies over the base set of the trivialization. Unlike
`TauCeti.Manifold.contDiffOn_trivializationAt_extChartAt_symm`, which treats a single tangent vector
field, the section here is of any vector bundle and depends jointly on the parameter `q`. -/
theorem contDiffOn_trivializationAt_extChartAt_symm_prod {U : Set Q} {σ : Q → (x : M) → V x}
    {α : M}
    (hbase : ∀ w ∈ (extChartAt I α).target,
      (extChartAt I α).symm w ∈ (trivializationAt F V α).baseSet)
    (hσ : ∀ q ∈ U, ∀ x, ContMDiffAt (𝓘(𝕜, Q).prod I) (I.prod 𝓘(𝕜, F)) n
      (fun p : Q × M ↦ TotalSpace.mk' F p.2 (σ p.1 p.2)) (q, x)) :
    ContDiffOn 𝕜 n (fun p : Q × E ↦ (trivializationAt F V α
        ⟨(extChartAt I α).symm p.2, σ p.1 ((extChartAt I α).symm p.2)⟩).2)
      (U ×ˢ (extChartAt I α).target) := by
  rintro ⟨q, y⟩ ⟨hq, hy⟩
  -- The coordinates of the section in the trivialization at `α` are `C^n` at `(q, x)`, for the
  -- point `x` with chart coordinate `y`.
  have hcoord := ((Bundle.Trivialization.contMDiffAt_iff (e := trivializationAt F V α)
    (f := fun p : Q × M ↦ TotalSpace.mk' F p.2 (σ p.1 p.2))
    ((trivializationAt F V α).mem_source.2 (hbase y hy))).1
    (hσ q hq ((extChartAt I α).symm y))).2
  -- The map `(q, y) ↦ (q, x)` into `Q × M` is `C^n` over the chart target.
  have hψ : ContMDiffWithinAt 𝓘(𝕜, Q × E) (𝓘(𝕜, Q).prod I) n
      (fun p : Q × E ↦ (p.1, (extChartAt I α).symm p.2)) (U ×ˢ (extChartAt I α).target) (q, y) :=
    (contDiff_fst.contMDiff _).contMDiffWithinAt.prodMk
      (((contMDiffOn_extChartAt_symm (I := I) (n := n) α _ hy).comp (q, y)
        (contDiff_snd.contMDiff _).contMDiffWithinAt fun _ hp ↦ hp.2))
  exact (contMDiffWithinAt_iff_contDiffWithinAt.1 (hcoord.comp_contMDiffWithinAt (q, y) hψ) :)

end TauCeti.Manifold

namespace Bundle.Trivialization

open Set
open scoped ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V]

/-- The scalar transition between holomorphic or smooth rank-one coordinates has the
regularity of the native bundle atlas. -/
theorem contMDiffOn_scalarCoordChange {n : ℕ∞ω}
    (e e' : Trivialization F (π F V)) [e.IsLinear 𝕜] [e'.IsLinear 𝕜]
    (q q' : F ≃L[𝕜] 𝕜)
    (he : e.toOpenPartialHomeomorph ∈
      (contMDiffFiberwiseLinear B F IB n).maximalAtlas (TotalSpace F V))
    (he' : e'.toOpenPartialHomeomorph ∈
      (contMDiffFiberwiseLinear B F IB n).maximalAtlas (TotalSpace F V)) :
    ContMDiffOn IB 𝓘(𝕜) n (e.scalarCoordChange e' q q') (e.baseSet ∩ e'.baseSet) := by
  have h := q'.contDiff.contMDiff.comp_contMDiffOn
    ((contMDiffOn_coordChangeL_of_mem_maximalAtlas he he').clm_apply
      (contMDiffOn_const (c := q.symm 1)))
  exact h.congr fun x _ ↦ by
    simpa only [Function.comp_apply, ContinuousLinearEquiv.coe_coe] using
      e.scalarCoordChange_def e' q q' x

end Bundle.Trivialization

namespace Bundle.Trivialization

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]

/-- **A fibre map read in two frames.** At a point `x` of the base sets of trivializations `t` of
`E` and `t'` of `E'`, let `A v = t'ₓ (a (tₓ⁻¹ v))` be the matrix of a map `a : E_x → E'_x`. Read
through identifications `L`, `L'` of the model fibres, it is `a` conjugated by the frames
`T = L ∘ tₓ` and `T' = L' ∘ t'ₓ`: `L' A L⁻¹ = T' a T⁻¹`. -/
theorem arrowCongr_eq_comp_continuousLinearEquivAt_trans (t : Trivialization F (π F E))
    [MemTrivializationAtlas t] {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    {E' : B → Type*} [TopologicalSpace (TotalSpace F' E')] [∀ x, NormedAddCommGroup (E' x)]
    [∀ x, NormedSpace 𝕜 (E' x)] [FiberBundle F' E'] [VectorBundle 𝕜 F' E']
    (t' : Trivialization F' (π F' E')) [MemTrivializationAtlas t'] {x : B} (hx : x ∈ t.baseSet)
    (hx' : x ∈ t'.baseSet) {G G' : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    [NormedAddCommGroup G'] [NormedSpace 𝕜 G'] (L : F ≃L[𝕜] G) (L' : F' ≃L[𝕜] G')
    {A : F →L[𝕜] F'} {a : E x →L[𝕜] E' x}
    (hA : ∀ v, A v = t'.continuousLinearMapAt 𝕜 x (a (t.symm x v))) :
    L.arrowCongr L' A = ((t'.continuousLinearEquivAt 𝕜 x hx').trans L' : E' x →L[𝕜] G') ∘L a ∘L
      (((t.continuousLinearEquivAt 𝕜 x hx).trans L).symm : G →L[𝕜] E x) := by
  ext1 w
  simp [ContinuousLinearEquiv.arrowCongr_apply, hA, Trivialization.coe_linearMapAt_of_mem t' hx']

end Bundle.Trivialization

namespace TauCeti

/-- Covectors `ℓ y` on the fibres `V (ι y)` that are `C^n` in `y` in the frames along a continuous
map `ι` are continuous in the frames: near `y₀` the map `y ↦ ℓ y ∘ t⁻¹` is `C^n` on the open set
`ι⁻¹ t.baseSet`, which contains `y₀`. -/
theorem continuousAt_comp_symmL_of_contMDiffOn {M F : Type*} [TopologicalSpace M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] {n : WithTop ℕ∞}
    {ι : N → M} (hι : Continuous ι) {ℓ : (y : N) → V (ι y) →L[ℝ] ℝ}
    (hℓ : ∀ y₀, ContMDiffOn J 𝓘(ℝ, F →L[ℝ] ℝ) n
      (fun y ↦ ℓ y ∘L (trivializationAt F V (ι y₀)).symmL ℝ (ι y))
      (ι ⁻¹' (trivializationAt F V (ι y₀)).baseSet)) (y₀ : N) :
    ContinuousAt (fun y ↦ ℓ y ∘L (trivializationAt F V (ι y₀)).symmL ℝ (ι y)) y₀ :=
  (hℓ y₀).continuousOn.continuousAt <| ((trivializationAt F V (ι y₀)).open_baseSet.preimage hι)
    |>.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' _)

end TauCeti
