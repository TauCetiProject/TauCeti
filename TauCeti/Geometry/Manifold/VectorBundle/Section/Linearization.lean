/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import TauCeti.Analysis.Fredholm.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
public import Mathlib.Topology.VectorBundle.FiniteDimensional

import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap
import TauCeti.Topology.VectorBundle.Coordinates

/-!
# Linearization of a section at a zero

At a zero of a differentiable section, differentiating its fiber coordinates and transporting
back to the fiber gives a linear map from the tangent space of the source to the fiber,
independent of the trivialization. Away from a zero, the derivative of the transition function
contributes an additional term, so no such independence is asserted.

We work with a section along a map from a manifold `M` to the base of the bundle. This includes
sections over Banach manifolds, and sections over Banach spaces with their canonical manifold
structure `𝓘(𝕜, X)`, for which `mvfderiv_eq_fderiv` recovers the Fréchet derivative. The
coordinate-change formula shows that Fredholmness, the index, and regularity (surjectivity) at
zeros can be checked in any bundle trivialization, and the chain rule
`sectionLinearization_comp` passes between a manifold source and its source charts.

For the bundle of a `VectorBundleCore` the preferred trivialization at a point reads the fiber
there as the model fiber, so at every point, a zero or not, the linearization is the derivative of
the fiber coordinates in that trivialization
(`VectorBundleCore.sectionLinearization_eq_mvfderiv_localTriv`).

The linearization of a pulled-back section is the linearization of the original section along
the pulling-back map (`TauCeti.sectionLinearization_pullback`). In particular, restricting a
section to an open subset precomposes its linearization with the derivative of the inclusion
(`TauCeti.sectionLinearization_restrict`).

The convention is that of McDuff--Salamon, *J-holomorphic Curves and Symplectic Topology*,
2nd ed., Appendix A.3. The calculation uses Mathlib's bundle coordinate changes and the
zero-value derivative rule `TauCeti.mvfderiv_eq_comp_of_eventuallyEq_clm_apply`.
-/

public section

open Bundle Set
open scoped Manifold Topology

namespace TauCeti

variable {𝕜 EM HM M B F : Type*} {E : B → Type*}
  [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
  [TopologicalSpace HM] {IM : ModelWithCorners 𝕜 EM HM}
  [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace B]
  [∀ a, TopologicalSpace (E a)] [TopologicalSpace (TotalSpace F E)]
  [∀ a, AddCommGroup (E a)] [∀ a, Module 𝕜 (E a)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]
  {b : M → B} {s : ∀ y, E (b y)} {x : M}

variable {e e' : Trivialization F (π F E)}
  [MemTrivializationAtlas e] [MemTrivializationAtlas e']

variable (IM) in
/-- Differentiate a section along `b` in the preferred trivialization at `b x`, then transport
the derivative back to that fiber. At a zero of a differentiable section this is independent
of the trivialization, as expressed by `sectionLinearization_eq_symmL_comp`.

As with `mfderiv`, this expression is defined even where differentiability fails. -/
noncomputable def sectionLinearization (b : M → B) (s : ∀ y, E (b y)) (x : M) :
    TangentSpace IM x →L[𝕜] E (b x) :=
  ((trivializationAt F E (b x)).symmL 𝕜 (b x)).comp
    (mvfderiv IM (fun y ↦ (trivializationAt F E (b x) ⟨b y, s y⟩).2) x)

/-- The defining expression for the linearization in the preferred trivialization. -/
theorem sectionLinearization_def :
    sectionLinearization (F := F) IM b s x =
      ((trivializationAt F E (b x)).symmL 𝕜 (b x)).comp
        (mvfderiv IM (fun y ↦ (trivializationAt F E (b x) ⟨b y, s y⟩).2) x) :=
  (rfl)

/-- For finite-dimensional source and model fiber, the intrinsic section linearization has
index equal to the source dimension minus the fiber dimension, even away from zeros and
without differentiability assumptions. -/
theorem index_sectionLinearization_of_finiteDimensional
    [FiniteDimensional 𝕜 EM] [FiniteDimensional 𝕜 F] :
    LinearMap.index (sectionLinearization (F := F) IM b s x).toLinearMap =
      (Module.finrank 𝕜 EM : ℤ) - Module.finrank 𝕜 F := by
  let := VectorBundle.finiteDimensional 𝕜 F E (b x)
  -- The tangent fiber is the model space, independently of differentiability of the atlas.
  let : FiniteDimensional 𝕜 (TangentSpace IM x) := inferInstanceAs (FiniteDimensional 𝕜 EM)
  have hdim : Module.finrank 𝕜 (TangentSpace IM x) = Module.finrank 𝕜 EM := rfl
  rw [LinearMap.index_eq_of_finiteDimensional, hdim,
    VectorBundle.finrank_eq 𝕜 F E (b x)]

/-- The zero section along a continuous map has zero linearization. -/
@[simp]
theorem sectionLinearization_zero (hb : ContinuousAt b x) :
    sectionLinearization (F := F) IM b (fun y ↦ (0 : E (b y))) x = 0 := by
  have hcoord : (fun y ↦ (trivializationAt F E (b x) ⟨b y, (0 : E (b y))⟩).2)
      =ᶠ[𝓝 x] fun _ ↦ (0 : F) := by
    filter_upwards [hb.preimage_mem_nhds
      ((trivializationAt F E (b x)).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt F E (b x)))] with y hy
    exact congrArg Prod.snd ((trivializationAt F E (b x)).zeroSection 𝕜 hy)
  rw [sectionLinearization_def, mvfderiv, hcoord.mfderiv_eq, mfderiv_const]
  simp

/-- At a zero of a section along a continuous map, its coordinate derivatives in two
bundle trivializations differ by postcomposition with the fiber coordinate change. -/
theorem mvfderiv_section_coordChange_of_eq_zero
    (hb : ContinuousAt b x)
    (he : b x ∈ e.baseSet) (he' : b x ∈ e'.baseSet)
    (hs : MDifferentiableAt IM 𝓘(𝕜, F) (fun y ↦ (e ⟨b y, s y⟩).2) x) (hzero : s x = 0) :
    mvfderiv IM (fun y ↦ (e' ⟨b y, s y⟩).2) x =
      (e.coordChangeL 𝕜 e' (b x) : F →L[𝕜] F).comp
        (mvfderiv IM (fun y ↦ (e ⟨b y, s y⟩).2) x) := by
  have hc : ContinuousAt (fun y ↦ (e.coordChangeL 𝕜 e' (b y) : F →L[𝕜] F)) x :=
    ((continuousOn_coordChange 𝕜 e e').continuousAt
      ((e.open_baseSet.inter e'.open_baseSet).mem_nhds ⟨he, he'⟩)).comp hb
  have hz : (e ⟨b x, s x⟩).2 = 0 := by
    rw [hzero]
    exact congrArg Prod.snd (e.zeroSection 𝕜 he)
  have hcoord : (fun y ↦ (e.coordChangeL 𝕜 e' (b y) : F →L[𝕜] F) ((e ⟨b y, s y⟩).2))
      =ᶠ[𝓝 x] (fun y ↦ (e' ⟨b y, s y⟩).2) := by
    filter_upwards [hb.preimage_mem_nhds
      ((e.open_baseSet.inter e'.open_baseSet).mem_nhds ⟨he, he'⟩)] with y hy
    rw [ContinuousLinearEquiv.coe_coe, Trivialization.coordChangeL_apply e e' hy,
      e.symm_apply_apply_mk hy.1]
  exact mvfderiv_eq_comp_of_eventuallyEq_clm_apply hcoord hc hs hz

/-- At a zero, the linearization can be computed in any bundle trivialization whose fiber
coordinates are differentiable at the point. -/
theorem sectionLinearization_eq_symmL_comp
    (hb : ContinuousAt b x) (he : b x ∈ e.baseSet)
    (hs : MDifferentiableAt IM 𝓘(𝕜, F) (fun y ↦ (e ⟨b y, s y⟩).2) x) (hzero : s x = 0) :
    sectionLinearization (F := F) IM b s x =
      (e.symmL 𝕜 (b x)).comp (mvfderiv IM (fun y ↦ (e ⟨b y, s y⟩).2) x) := by
  rw [sectionLinearization_def, mvfderiv_section_coordChange_of_eq_zero hb he
    (mem_baseSet_trivializationAt F E (b x)) hs hzero]
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [Trivialization.coordChangeL_apply e (trivializationAt F E (b x))
    ⟨he, mem_baseSet_trivializationAt F E (b x)⟩,
    Trivialization.symmL_apply _ (mem_baseSet_trivializationAt F E (b x)),
    Trivialization.symm_apply_apply_mk _ (mem_baseSet_trivializationAt F E (b x)),
    Trivialization.symmL_apply _ he]

/-- Reading the intrinsic linearization in a trivialization recovers the derivative of the
section's fiber coordinates. -/
@[simp]
theorem continuousLinearMapAt_comp_sectionLinearization
    (hb : ContinuousAt b x) (he : b x ∈ e.baseSet)
    (hs : MDifferentiableAt IM 𝓘(𝕜, F) (fun y ↦ (e ⟨b y, s y⟩).2) x) (hzero : s x = 0) :
    (e.continuousLinearMapAt 𝕜 (b x)).comp (sectionLinearization (F := F) IM b s x) =
      mvfderiv IM (fun y ↦ (e ⟨b y, s y⟩).2) x := by
  rw [sectionLinearization_eq_symmL_comp hb he hs hzero]
  ext v
  simp only [ContinuousLinearMap.comp_apply, e.continuousLinearMapAt_symmL he]

/-- On a manifold modelled on its model space, the fiber coordinates of a section at a zero, read
in the preferred chart, have Fréchet derivative the intrinsic linearization read in the
trivialization. -/
theorem hasFDerivAt_comp_chartAt_symm_sectionLinearization {N : Type*} [TopologicalSpace N]
    [ChartedSpace EM N] {b : N → B} {s : ∀ y, E (b y)} {x : N}
    (hb : ContinuousAt b x) (he : b x ∈ e.baseSet)
    (hs : MDifferentiableAt 𝓘(𝕜, EM) 𝓘(𝕜, F) (fun y ↦ (e ⟨b y, s y⟩).2) x) (hzero : s x = 0) :
    HasFDerivAt ((fun y ↦ (e ⟨b y, s y⟩).2) ∘ (chartAt EM x).symm)
      ((e.continuousLinearMapAt 𝕜 (b x)).comp (sectionLinearization (F := F) 𝓘(𝕜, EM) b s x))
      (chartAt EM x x) := by
  -- `MDifferentiableAt.differentiableAt_comp_extChartAt_symm` is stated with `extChartAt`; for
  -- the model with corners `𝓘(𝕜, EM)` the extended chart and its inverse are the chart and its
  -- inverse, which these two rewriting lemmas record.
  have hd : DifferentiableAt 𝕜 ((fun y ↦ (e ⟨b y, s y⟩).2) ∘ (chartAt EM x).symm)
      (chartAt EM x x) := by
    simpa only [extChartAt_model_symm_eq_chartAt_symm, extChartAt_model_apply_eq_chartAt_apply]
      using hs.differentiableAt_comp_extChartAt_symm
  have h := hd.hasFDerivAt
  rw [fderiv_comp_chartAt_symm, ← continuousLinearMapAt_comp_sectionLinearization hb he hs hzero]
    at h
  exact h

/-- A zero is regular for the intrinsic linearization exactly when its coordinate derivative
is surjective. -/
theorem surjective_sectionLinearization_iff
    (hb : ContinuousAt b x) (he : b x ∈ e.baseSet)
    (hs : MDifferentiableAt IM 𝓘(𝕜, F) (fun y ↦ (e ⟨b y, s y⟩).2) x) (hzero : s x = 0) :
    Function.Surjective (sectionLinearization (F := F) IM b s x) ↔
      Function.Surjective (mvfderiv IM (fun y ↦ (e ⟨b y, s y⟩).2) x) := by
  rw [sectionLinearization_eq_symmL_comp hb he hs hzero,
    ← e.symm_continuousLinearEquivAt_eq' he]
  exact Function.Surjective.of_comp_iff' (e.continuousLinearEquivAt 𝕜 (b x) he).symm.bijective _

/-- A zero has injective intrinsic linearization exactly when its coordinate derivative is
injective. -/
theorem injective_sectionLinearization_iff
    (hb : ContinuousAt b x) (he : b x ∈ e.baseSet)
    (hs : MDifferentiableAt IM 𝓘(𝕜, F) (fun y ↦ (e ⟨b y, s y⟩).2) x) (hzero : s x = 0) :
    Function.Injective (sectionLinearization (F := F) IM b s x) ↔
      Function.Injective (mvfderiv IM (fun y ↦ (e ⟨b y, s y⟩).2) x) := by
  rw [sectionLinearization_eq_symmL_comp hb he hs hzero,
    ← e.symm_continuousLinearEquivAt_eq' he]
  exact (e.continuousLinearEquivAt 𝕜 (b x) he).symm.injective.of_comp_iff _

/-- When the model space of the source and the fiber have the same finite dimension, a surjective
linearization is a continuous linear equivalence. -/
theorem exists_continuousLinearEquiv_eq_sectionLinearization_of_surjective [CompleteSpace 𝕜]
    [FiniteDimensional 𝕜 EM] [FiniteDimensional 𝕜 F]
    (hfin : Module.finrank 𝕜 EM = Module.finrank 𝕜 F)
    (hreg : Function.Surjective (sectionLinearization (F := F) IM b s x)) :
    ∃ D : TangentSpace IM x ≃L[𝕜] E (b x),
      (D : TangentSpace IM x →L[𝕜] E (b x)) = sectionLinearization (F := F) IM b s x := by
  let := VectorBundle.finiteDimensional 𝕜 F E (b x)
  let : FiniteDimensional 𝕜 (TangentSpace IM x) := inferInstanceAs (FiniteDimensional 𝕜 EM)
  set A := sectionLinearization (F := F) IM b s x
  have hinj : Function.Injective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hfin.trans (VectorBundle.finrank_eq 𝕜 F E (b x)).symm) (f := A.toLinearMap)).2 hreg
  -- Read in the preferred trivialization `t` at `b x`, `A` is a linear isomorphism onto the
  -- normed space `F`, hence a continuous linear equivalence.
  set t := trivializationAt F E (b x)
  have ht : b x ∈ t.baseSet := mem_baseSet_trivializationAt F E (b x)
  let B : TangentSpace IM x →L[𝕜] F :=
    (t.continuousLinearEquivAt 𝕜 (b x) ht : E (b x) →L[𝕜] F).comp A
  have hB : Function.Bijective B :=
    ⟨(t.continuousLinearEquivAt 𝕜 (b x) ht).injective.comp hinj,
      (t.continuousLinearEquivAt 𝕜 (b x) ht).surjective.comp hreg⟩
  exact ⟨(LinearEquiv.ofBijective B.toLinearMap hB).toContinuousLinearEquiv.trans
      (t.continuousLinearEquivAt 𝕜 (b x) ht).symm, ContinuousLinearMap.ext fun v ↦
    (t.continuousLinearEquivAt 𝕜 (b x) ht).symm_apply_apply (A v)⟩

/-- At a zero, the intrinsic linearization has the same kernel as the derivative of any
differentiable fiber-coordinate expression. -/
theorem ker_sectionLinearization
    (hb : ContinuousAt b x) (he : b x ∈ e.baseSet)
    (hs : MDifferentiableAt IM 𝓘(𝕜, F) (fun y ↦ (e ⟨b y, s y⟩).2) x) (hzero : s x = 0) :
    (sectionLinearization (F := F) IM b s x).ker =
      (mvfderiv IM (fun y ↦ (e ⟨b y, s y⟩).2) x).ker := by
  rw [sectionLinearization_eq_symmL_comp hb he hs hzero,
    ← e.symm_continuousLinearEquivAt_eq' he]
  ext v
  simp

/-- At a zero, the kernel inclusion composed with the inverse of a kernel-model equivalence
has range equal to the kernel of the intrinsic section linearization. -/
theorem range_subtypeL_comp_eq_ker_sectionLinearization {T : TangentSpace IM x →L[𝕜] F}
    {G : Type*} [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]
    (hb : ContinuousAt b x) (he : b x ∈ e.baseSet)
    (hf : HasMFDerivAt IM 𝓘(𝕜, F) (fun y ↦ (e ⟨b y, s y⟩).2) x T) (hz : s x = 0)
    (K : T.ker ≃L[𝕜] G) :
    (T.ker.subtypeL.comp (K.symm : G →L[𝕜] T.ker)).range =
      (sectionLinearization (F := F) IM b s x).ker := by
  have hT : mvfderiv IM (fun y ↦ (e ⟨b y, s y⟩).2) x = T := by
    rw [hf.mdifferentiableAt.mvfderiv]
    exact hf.2.fderivWithin IM.uniqueDiffWithinAt_image
  rw [ker_sectionLinearization hb he hf.mdifferentiableAt hz, hT]
  simp only [ContinuousLinearMap.toLinearMap_comp, Submodule.toLinearMap_subtypeL,
    ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap]
  rw [LinearMap.range_comp_of_range_eq_top T.ker.subtype K.symm.toLinearEquiv.range]
  exact Submodule.range_subtype _

/-- At a zero, the intrinsic linearization and any differentiable fiber-coordinate
expression have the same Fredholm index. -/
theorem index_sectionLinearization
    (hb : ContinuousAt b x) (he : b x ∈ e.baseSet)
    (hs : MDifferentiableAt IM 𝓘(𝕜, F) (fun y ↦ (e ⟨b y, s y⟩).2) x) (hzero : s x = 0) :
    LinearMap.index (sectionLinearization (F := F) IM b s x).toLinearMap =
      LinearMap.index (mvfderiv IM (fun y ↦ (e ⟨b y, s y⟩).2) x).toLinearMap := by
  rw [sectionLinearization_eq_symmL_comp hb he hs hzero,
    ← e.symm_continuousLinearEquivAt_eq' he, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap]
  rw [LinearMap.index_equiv_comp]

/-- A section's intrinsic linearization at a zero is Fredholm exactly when its derivative
in any differentiable fiber-coordinate expression is Fredholm. -/
theorem isFredholm_sectionLinearization_iff
    (hb : ContinuousAt b x) (he : b x ∈ e.baseSet)
    (hs : MDifferentiableAt IM 𝓘(𝕜, F) (fun y ↦ (e ⟨b y, s y⟩).2) x) (hzero : s x = 0) :
    ContinuousLinearMap.IsFredholm (sectionLinearization (F := F) IM b s x) ↔
      ContinuousLinearMap.IsFredholm (mvfderiv IM (fun y ↦ (e ⟨b y, s y⟩).2) x) := by
  rw [sectionLinearization_eq_symmL_comp hb he hs hzero,
    ← e.symm_continuousLinearEquivAt_eq' he]
  let A := e.continuousLinearEquivAt 𝕜 (b x) he
  constructor
  · intro h
    simpa only [A, ← ContinuousLinearMap.comp_assoc, ContinuousLinearEquiv.coe_comp_coe_symm,
      ContinuousLinearMap.id_comp] using h.equiv_comp A
  · intro h
    exact h.equiv_comp A.symm

/-- The Fredholm index of a section's coordinate derivative at a zero is independent of
the bundle trivialization. No Fredholm hypothesis is needed for this equality of indices. -/
theorem index_mvfderiv_section_coordChange_of_eq_zero
    (hb : ContinuousAt b x)
    (he : b x ∈ e.baseSet) (he' : b x ∈ e'.baseSet)
    (hs : MDifferentiableAt IM 𝓘(𝕜, F) (fun y ↦ (e ⟨b y, s y⟩).2) x) (hzero : s x = 0) :
    LinearMap.index (mvfderiv IM (fun y ↦ (e' ⟨b y, s y⟩).2) x).toLinearMap =
      LinearMap.index (mvfderiv IM (fun y ↦ (e ⟨b y, s y⟩).2) x).toLinearMap := by
  rw [mvfderiv_section_coordChange_of_eq_zero hb he he' hs hzero,
    ContinuousLinearMap.toLinearMap_comp, ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
    LinearMap.index_equiv_comp]

/-- Fredholmness of a section's coordinate derivative at a zero is independent of
the bundle trivialization. -/
theorem isFredholm_mvfderiv_section_coordChange_iff_of_eq_zero
    (hb : ContinuousAt b x)
    (he : b x ∈ e.baseSet) (he' : b x ∈ e'.baseSet)
    (hs : MDifferentiableAt IM 𝓘(𝕜, F) (fun y ↦ (e ⟨b y, s y⟩).2) x) (hzero : s x = 0) :
    ContinuousLinearMap.IsFredholm (mvfderiv IM (fun y ↦ (e' ⟨b y, s y⟩).2) x) ↔
      ContinuousLinearMap.IsFredholm (mvfderiv IM (fun y ↦ (e ⟨b y, s y⟩).2) x) := by
  rw [mvfderiv_section_coordChange_of_eq_zero hb he he' hs hzero]
  let A := e.coordChangeL 𝕜 e' (b x)
  refine ⟨fun h ↦ ?_, fun h ↦ h.equiv_comp A⟩
  simpa only [A, ← ContinuousLinearMap.comp_assoc, ContinuousLinearEquiv.coe_symm_comp_coe,
    ContinuousLinearMap.id_comp] using h.equiv_comp A.symm

/-- Surjectivity of a section's coordinate derivative at a zero is independent of
the bundle trivialization, so regular zeros can be tested in any fiber coordinates. -/
theorem surjective_mvfderiv_section_coordChange_iff_of_eq_zero
    (hb : ContinuousAt b x)
    (he : b x ∈ e.baseSet) (he' : b x ∈ e'.baseSet)
    (hs : MDifferentiableAt IM 𝓘(𝕜, F) (fun y ↦ (e ⟨b y, s y⟩).2) x) (hzero : s x = 0) :
    Function.Surjective (mvfderiv IM (fun y ↦ (e' ⟨b y, s y⟩).2) x) ↔
      Function.Surjective (mvfderiv IM (fun y ↦ (e ⟨b y, s y⟩).2) x) := by
  rw [mvfderiv_section_coordChange_of_eq_zero hb he he' hs hzero]
  exact Function.Surjective.of_comp_iff'
    (e.coordChangeL 𝕜 e' (b x)).bijective _

/-- In a trivial bundle, the linearization of a section along any map is just the
vector-valued manifold derivative of its fiber component. -/
@[simp]
theorem sectionLinearization_trivial (b : M → B) (f : M → F) (x : M) :
    sectionLinearization (F := F) (E := Bundle.Trivial B F) IM b f x = mvfderiv IM f x := by
  rw [sectionLinearization_def]
  simp only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply,
    Bundle.Trivial.symmL_trivialization, ContinuousLinearMap.id_comp]

/-- In the bundle of a vector bundle core, the linearization of a section along any map, at any
point, is the derivative of the fiber coordinates in the core trivialization preferred at the image
of the point. Neither a zero of the section nor differentiability is needed, because this
trivialization is the identity on the fiber there. -/
theorem _root_.VectorBundleCore.sectionLinearization_eq_mvfderiv_localTriv {κ : Type*}
    (Z : VectorBundleCore 𝕜 B F κ) (b : M → B) (s : ∀ y, Z.Fiber (b y)) (x : M) :
    sectionLinearization (F := F) IM b s x =
      mvfderiv IM (fun y ↦ (Z.localTriv (Z.indexAt (b x)) ⟨b y, s y⟩).2) x := by
  rw [sectionLinearization_def, Z.trivializationAt_symmL (mem_baseSet_trivializationAt _ _ _),
    Z.coordChange_self_eq_id (Z.mem_baseSet_at (b x)), Z.trivializationAt, ← Z.localTrivAt_def]
  -- The fiber at `b x` is by definition the model fiber.
  exact ContinuousLinearMap.id_comp _

variable {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace 𝕜 EN]
  [TopologicalSpace HN] {IN : ModelWithCorners 𝕜 EN HN}
  [TopologicalSpace N] [ChartedSpace HN N]

/-- Pulling a section back along a differentiable map precomposes its intrinsic linearization
with the differential of that map. This is the chain rule used to pass between a manifold source
and a source chart. -/
theorem sectionLinearization_comp {g : N → M} {y : N}
    (hg : MDifferentiableAt IN IM g y)
    (hs : MDifferentiableAt IM 𝓘(𝕜, F)
      (fun z ↦ (trivializationAt F E (b (g y)) ⟨b z, s z⟩).2) (g y)) :
    sectionLinearization (F := F) IN (b ∘ g) (fun z ↦ s (g z)) y =
      (sectionLinearization (F := F) IM b s (g y)).comp (mfderiv IN IM g y) := by
  rw [sectionLinearization_def, sectionLinearization_def]
  -- The dependent pullback does not syntactically expose the coordinate expression as a
  -- composition, so make that composition explicit before applying the manifold chain rule.
  change ((trivializationAt F E (b (g y))).symmL 𝕜 (b (g y))).comp
      (mvfderiv IN ((fun z ↦
        (trivializationAt F E (b (g y)) ⟨b z, s z⟩).2) ∘ g) y) = _
  rw [mvfderiv_comp y hs hg, ContinuousLinearMap.comp_assoc]

section LinearizationChart

variable {𝕜 X M F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [TopologicalSpace M] [ChartedSpace X M]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : M → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  {s : ∀ x, E x}

/-- **A section has derivative the identity in the chart given by its linearization.** Let `z` be
a zero of `s` whose fibre coordinate in a trivialization `e` is differentiable at `z`, and let
`Λ : X ≃ F` agree with the linearization of `s` at `z` read in `e`. Then in the chart
`Λ ∘ chartAt X z` the fibre coordinate of `s` has derivative the identity at the image of `z`. -/
theorem
  _root_.Bundle.Trivialization.hasFDerivAt_comp_chartAt_transHomeomorph_symm_sectionLinearization_id
    (e : Trivialization F (π F E))
    [MemTrivializationAtlas e] {z : M} (hze : z ∈ e.baseSet) (hz : s z = 0)
    (hg : MDifferentiableAt 𝓘(𝕜, X) 𝓘(𝕜, F) (fun y ↦ (e ⟨y, s y⟩).2) z) (Λ : X ≃L[𝕜] F)
    (hΛ : ∀ v, Λ v = e.continuousLinearMapAt 𝕜 z (sectionLinearization (F := F) 𝓘(𝕜, X) id s z v)) :
    HasFDerivAt (fun y ↦ (e (TotalSpace.mk' F
        (((chartAt X z).transHomeomorph Λ.toHomeomorph).symm y)
        (s (((chartAt X z).transHomeomorph Λ.toHomeomorph).symm y)))).2)
      (ContinuousLinearMap.id 𝕜 F) ((chartAt X z).transHomeomorph Λ.toHomeomorph z) := by
  set φ := (chartAt X z).transHomeomorph Λ.toHomeomorph
  -- The derivative in `chartAt X z` is the linearization read in `e`, so precomposing with
  -- `Λ⁻¹` gives the identity.
  have hgc := hasFDerivAt_comp_chartAt_symm_sectionLinearization continuousAt_id hze hg hz
  have hpt : chartAt X z z = Λ.symm (φ z) := (Λ.symm_apply_apply _).symm
  rw [hpt] at hgc
  -- Read the linearization as a map out of `X` itself, not out of its tangent space at `z`.
  replace hgc : HasFDerivAt _ ((e.continuousLinearMapAt 𝕜 z).comp
      (sectionLinearization (F := F) 𝓘(𝕜, X) id s z) : X →L[𝕜] F) _ := hgc
  have h₂ := hgc.comp (φ z) Λ.symm.hasFDerivAt
  convert h₂ using 1
  · ext v
    rw [OpenPartialHomeomorph.transHomeomorph_symm_apply,
      ContinuousLinearEquiv.coe_symm_toHomeomorph, Function.comp_apply, Function.comp_apply,
      Function.comp_apply]
    -- The two sides differ only by the base map `id` of the linearization.
    rfl
  ext v
  -- The composite passes through `TangentSpace 𝓘(𝕜, X) z`, which is `X` only after unfolding,
  -- so its topology instance differs syntactically from that of `X` and
  -- `ContinuousLinearMap.comp_apply` fails to rewrite. `change` evaluates the two compositions
  -- at `v` definitionally, and drops the coercion of `Λ.symm` to a continuous linear map.
  change v = e.continuousLinearMapAt 𝕜 z
    (sectionLinearization (F := F) 𝓘(𝕜, X) id s z (Λ.symm v))
  rw [← hΛ]
  exact (Λ.apply_symm_apply v).symm

end LinearizationChart

section Pullback

open scoped ContDiff

variable {𝕜 EM HM M EN HN N F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] [TopologicalSpace HM]
  {IM : ModelWithCorners 𝕜 EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup EN] [NormedSpace 𝕜 EN] [TopologicalSpace HN]
  {IN : ModelWithCorners 𝕜 EN HN} [TopologicalSpace N] [ChartedSpace HN N]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V] {n : ℕ∞ω}

/-- The linearization of the pullback of a section along a `C^n` map `g` is the linearization of
the section along `g`: the pullback trivialization reads the section in the trivialization at
`g y`. -/
theorem sectionLinearization_pullback (s : Cₛ^n⟮IM; F, V⟯) (g : C^n⟮IN, N; IM, M⟯) (y : N) :
    sectionLinearization (F := F) IN id (s.pullback g) y =
      sectionLinearization (F := F) IN g (fun z ↦ s (g z)) y := by
  rw [sectionLinearization_def, sectionLinearization_def]
  ext v
  have hread (z : N) : s.pullback g z = s (g z) := s.pullback_apply g z
  simp only [ContinuousLinearMap.comp_apply, trivializationAt,
    FiberBundle.pullback_trivializationAt', Trivialization.pullback_apply,
    Trivialization.pullback_symmL_apply, hread, id_eq]
  -- Both sides now use the trivialization at `g y`; they differ only in how the pullback fibre
  -- and the fibre `V (g y)` are written, which agree by definition of the pullback bundle.
  rfl

/-- The linearization of the restriction of a `C^n` section, `n ≠ 0`, to an open subset is
the linearization of the section composed with the derivative of the inclusion. -/
theorem sectionLinearization_restrict (hn : n ≠ 0) (U : TopologicalSpace.Opens M)
    (s : Cₛ^n⟮IM; F, V⟯) (x : U) :
    sectionLinearization (F := F) IM id (s.restrict U) x =
      (sectionLinearization (F := F) IM id s x.val).comp (mfderiv IM IM Subtype.val x) := by
  rw [ContMDiffSection.restrict_eq_pullback]
  refine (sectionLinearization_pullback s _ x).trans ?_
  exact sectionLinearization_comp (b := id) (s := s)
    ((contMDiff_subtypeVal (n := n) x).mdifferentiableAt hn)
    ((contMDiffAt_totalSpace_iff.mp (s.contMDiff x.val)).2.mdifferentiableAt hn)

end Pullback

end TauCeti
