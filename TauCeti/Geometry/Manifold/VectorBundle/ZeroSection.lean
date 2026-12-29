/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import TauCeti.Geometry.Manifold.VectorBundle.TotalSpace.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Tangent spaces along the zero section

The tangent space of a vector bundle at its zero vector splits canonically into the tangent
space of the base and the fibre. The horizontal summand is the differential of the zero
section; the vertical summand is the velocity of scalar multiplication through zero.
Neither a connection nor a norm on the individual fibres is needed.

This decomposition lets one compute the total differential of a map out of a vector bundle
from its restriction to the zero section and its derivatives along the fibres. In particular,
these are the two parts of the differential of the normal exponential in the tubular
neighbourhood theorem.

The horizontal computation generalizes Mathlib's
`TangentBundle.tangentMap_tangentBundle_pure`, by Sébastien Gouëzel and Floris van Doorn,
from tangent bundles to vector bundles. The vertical computation uses the scalar-curve case
`Bundle.TotalSpace.hasMFDerivAt_smul_curve` of the total-space curve criterion. For a bundle
with normed fibres, the vertical vector given by `v` is the image of `v` under the differential of
the inclusion of the fibre
(`TauCeti.Bundle.zeroSectionTangentEquiv_symm_inr_eq_mfderiv_totalSpaceMk`).

For a map of total spaces which preserves the zero section and is linear, `v ↦ L v`, on the fibre
over `b`, such as the map of a family of linear maps over the identity of the base, the two
computations give its differential at `0_b` in these splittings: `(u, v) ↦ (u, L v)`
(`TauCeti.Bundle.zeroSectionTangentEquiv_mfderiv_zeroSectionTangentEquiv_symm`). The vertical part
needs only the linearity on the fibre over `b`
(`TauCeti.Bundle.mfderiv_zeroSectionTangentEquiv_symm_inr`).

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Theorem 6.24.
-/

public noncomputable section

open Bundle Filter Set
open scoped Manifold Topology

namespace TauCeti.Bundle

variable {𝕜 B E H F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace B] [ChartedSpace H B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : B → Type*} [∀ b, AddCommMonoid (V b)] [∀ b, Module 𝕜 (V b)]
  [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]

/-- The tangent space at a zero vector, identified with the base tangent space times the fibre.
The intrinsic characterization is given by `zeroSectionTangentEquiv_mfderiv_zeroSection` and
`zeroSectionTangentEquiv_symm_inr`. -/
def zeroSectionTangentEquiv (b : B) :
    TangentSpace (I.prod 𝓘(𝕜, F)) (zeroSection F V b) ≃L[𝕜] TangentSpace I b × V b :=
  -- Tangent spaces use the model spaces in the preferred charts. The first factor is thus
  -- already the preferred tangent coordinate at `b`; convert only the fibre coordinate.
  (ContinuousLinearEquiv.refl 𝕜 (TangentSpace I b)).prodCongr
    ((trivializationAt F V b).continuousLinearEquivAt 𝕜 b
      (mem_baseSet_trivializationAt F V b)).symm

/-- The splitting retains the base tangent coordinate and converts the preferred fibre
coordinate back to an intrinsic fibre vector. -/
theorem zeroSectionTangentEquiv_apply (b : B)
    (w : TangentSpace (I.prod 𝓘(𝕜, F)) (zeroSection F V b)) :
    zeroSectionTangentEquiv (I := I) b w =
      (w.1, (trivializationAt F V b).symmL 𝕜 b w.2) := by
  -- The product equivalence acts on the model underlying the dependent tangent space.
  change (w.1, ((trivializationAt F V b).continuousLinearEquivAt 𝕜 b
    (mem_baseSet_trivializationAt F V b)).symm w.2) = _
  rw [Trivialization.symm_continuousLinearEquivAt_eq]

/-- The inverse splitting reads the fibre vector in the preferred trivialization. -/
theorem zeroSectionTangentEquiv_symm_apply (b : B) (w : TangentSpace I b × V b) :
    (zeroSectionTangentEquiv (I := I) b).symm w =
      (w.1, (trivializationAt F V b).continuousLinearMapAt 𝕜 b w.2) := by
  -- The inverse product equivalence acts on the model underlying the dependent tangent space.
  change (w.1, (trivializationAt F V b).continuousLinearEquivAt 𝕜 b
    (mem_baseSet_trivializationAt F V b) w.2) = _
  rw [Trivialization.coe_continuousLinearEquivAt_eq]

/-- A fibre vector gives the vertical tangent vector via the velocity of its scalar line
through zero. -/
theorem zeroSectionTangentEquiv_symm_inr (b : B) (v : V b) :
    (zeroSectionTangentEquiv (I := I) b).symm (0, v) =
      mfderiv 𝓘(𝕜) (I.prod 𝓘(𝕜, F))
        (fun t : 𝕜 ↦ (⟨b, t • v⟩ : TotalSpace F V)) 0 (1 : 𝕜) := by
  -- The scalar line through `v` has velocity `(0, ξ)` at `0`, with `ξ` the fibre
  -- coordinate of `v`.
  have hd : HasMFDerivAt 𝓘(𝕜) (I.prod 𝓘(𝕜, F))
      (fun t : 𝕜 ↦ (⟨b, t • v⟩ : TotalSpace F V)) 0
      ((1 : 𝕜 →L[𝕜] 𝕜).smulRight
        ((0 : E), (trivializationAt F V b (⟨b, v⟩ : TotalSpace F V)).2)) := by
    simpa only [one_smul] using TotalSpace.hasMFDerivAt_smul_curve
      (⟨b, v⟩ : TotalSpace F V) (hasDerivAt_id' (0 : 𝕜))
  rw [hd.mfderiv, zeroSectionTangentEquiv_symm_apply,
    Trivialization.continuousLinearMapAt_apply_of_mem 𝕜 _
      (mem_baseSet_trivializationAt F V b)]
  exact (one_smul 𝕜 _).symm

section NormedFiber

variable {N : B → Type*} [∀ b, NormedAddCommGroup (N b)] [∀ b, NormedSpace 𝕜 (N b)]
  [TopologicalSpace (TotalSpace F N)] [FiberBundle F N] [VectorBundle 𝕜 F N]

/-- The vertical tangent vector at the zero vector over `b` given by a fibre vector `v` is the image
of `v` under the differential of the inclusion of the fibre over `b`. -/
theorem zeroSectionTangentEquiv_symm_inr_eq_mfderiv_totalSpaceMk (b : B) (v : N b) :
    (zeroSectionTangentEquiv (I := I) b).symm (0, v) =
      mfderiv 𝓘(𝕜, N b) (I.prod 𝓘(𝕜, F)) (TotalSpace.mk b) (0 : N b) v := by
  have hmk : MDifferentiableAt 𝓘(𝕜, N b) (I.prod 𝓘(𝕜, F)) (TotalSpace.mk b) (0 : N b) :=
    (Manifold.contMDiff_totalSpaceMk (n := 1) (F := F) b).mdifferentiable one_ne_zero _
  have hline : HasMFDerivAt 𝓘(𝕜) 𝓘(𝕜, N b) (fun t : 𝕜 ↦ t • v) 0
      (ContinuousLinearMap.toSpanSingleton 𝕜 v) :=
    (ContinuousLinearMap.toSpanSingleton 𝕜 v).hasFDerivAt.hasMFDerivAt
  -- the scalar line `t ↦ t • v` in the fibre has velocity `v` at `0`
  refine (zeroSectionTangentEquiv_symm_inr b v).trans
    ((mfderiv_comp_apply_of_eq (0 : 𝕜) hmk hline.mdifferentiableAt (zero_smul 𝕜 v)
      (1 : 𝕜)).trans ?_)
  rw [hline.mfderiv]
  exact congrArg (mfderiv 𝓘(𝕜, N b) (I.prod 𝓘(𝕜, F)) (TotalSpace.mk b) (0 : N b)) (one_smul 𝕜 v)

end NormedFiber

/-- In preferred tangent coordinates, the differential of the zero section is the first
summand inclusion. -/
theorem mfderiv_zeroSection (b : B) :
    mfderiv I (I.prod 𝓘(𝕜, F)) (zeroSection F V) b =
      ContinuousLinearMap.inl 𝕜 (TangentSpace I b) F := by
  -- In the preferred charts the zero section is the first summand inclusion.
  have key : ∀ y ∈ (extChartAt I b).target,
      (extChartAt I b).symm y ∈ (trivializationAt F V b).baseSet →
      writtenInExtChartAt I (I.prod 𝓘(𝕜, F)) b (zeroSection F V) y =
        ContinuousLinearMap.inl 𝕜 E F y := by
    intro y hy hs
    have h0 := (trivializationAt F V b).zeroSection 𝕜 hs
    simp only [writtenInExtChartAt, Function.comp_apply, FiberBundle.extChartAt,
      PartialEquiv.trans_apply, PartialEquiv.prod_coe, PartialEquiv.refl_coe, id_eq]
    -- The partial equivalence and the trivialization have the same underlying function.
    change (extChartAt I b ((trivializationAt F V b) (zeroSection F V _)).1,
      ((trivializationAt F V b) (zeroSection F V _)).2) = _
    rw [h0]
    exact Prod.ext ((extChartAt I b).right_inv hy) rfl
  have hb : (extChartAt I b).symm (extChartAt I b b) ∈ (trivializationAt F V b).baseSet := by
    rw [extChartAt_to_inv]
    exact mem_baseSet_trivializationAt F V b
  refine HasMFDerivAt.mfderiv ⟨(Trivialization.continuous_zeroSection 𝕜 (E := V)).continuousAt, ?_⟩
  refine (ContinuousLinearMap.inl 𝕜 E F).hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq
    ?_ (key _ (mem_extChartAt_target b) hb)
  filter_upwards [extChartAt_target_mem_nhdsWithin_of_mem (I := I) (mem_extChartAt_target b),
    nhdsWithin_le_nhds ((continuousAt_extChartAt_symm b).eventually
      ((trivializationAt F V b).open_baseSet.mem_nhds hb))] with y hy hs using key y hy hs

/-- In the preferred chart at `0_b`, the tangent space of the zero section is the axis `E × 0`. -/
theorem range_mfderiv_zeroSection (b : B) :
    LinearMap.range (mfderiv I (I.prod 𝓘(𝕜, F)) (zeroSection F V) b).toLinearMap =
      LinearMap.range (LinearMap.inl 𝕜 (TangentSpace I b) F) := by
  rw [mfderiv_zeroSection]
  exact congrArg LinearMap.range (ContinuousLinearMap.coe_inl ..)

/-- The differential of the zero section is the horizontal summand of the canonical
splitting. -/
@[simp]
theorem zeroSectionTangentEquiv_mfderiv_zeroSection (b : B) (u : TangentSpace I b) :
    zeroSectionTangentEquiv (I := I) b
      (mfderiv I (I.prod 𝓘(𝕜, F)) (zeroSection F V) b u) = (u, 0) := by
  rw [zeroSectionTangentEquiv_apply]
  -- The differential lands in a dependent tangent space represented by the model product.
  erw [mfderiv_zeroSection]
  exact Prod.ext rfl (map_zero _)

/-- The inverse splitting is the sum of the differential of the zero section and the
velocity of the scalar line through the given fibre vector. This characterizes the splitting
without reference to a trivialization. -/
theorem zeroSectionTangentEquiv_symm_eq (b : B) (u : TangentSpace I b) (v : V b) :
    (zeroSectionTangentEquiv (I := I) b).symm (u, v) =
      mfderiv I (I.prod 𝓘(𝕜, F)) (zeroSection F V) b u +
        (zeroSectionTangentEquiv (I := I) b).symm (0, v) := by
  apply (zeroSectionTangentEquiv (I := I) b).injective
  simp

section BundleMap

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {W : B → Type*} [∀ b, AddCommMonoid (W b)] [∀ b, Module 𝕜 (W b)]
  [∀ b, TopologicalSpace (W b)] [TopologicalSpace (TotalSpace F' W)]
  [FiberBundle F' W] [VectorBundle 𝕜 F' W]

/-- **The differential of a fibrewise linear map on the vertical vectors.** If a map `f` of total
spaces is the linear map `L : V b →ₗ W b` on the fibre over `b`, and is differentiable at the zero
vector over `b`, then its differential there sends the vertical vector given by `v` to the vertical
vector given by `L v`. -/
theorem mfderiv_zeroSectionTangentEquiv_symm_inr {f : TotalSpace F V → TotalSpace F' W}
    {b : B} {L : V b →ₗ[𝕜] W b} (hfL : ∀ v : V b, f ⟨b, v⟩ = ⟨b, L v⟩)
    (hf : MDifferentiableAt (I.prod 𝓘(𝕜, F)) (I.prod 𝓘(𝕜, F')) f (zeroSection F V b)) (v : V b) :
    mfderiv (I.prod 𝓘(𝕜, F)) (I.prod 𝓘(𝕜, F')) f (zeroSection F V b)
        ((zeroSectionTangentEquiv (I := I) b).symm (0, v)) =
      (zeroSectionTangentEquiv (I := I) (V := W) b).symm (0, L v) := by
  -- `f` maps the scalar line through `v` to the scalar line through `L v`.
  have hline : f ∘ (fun t : 𝕜 ↦ (⟨b, t • v⟩ : TotalSpace F V)) =
      fun t : 𝕜 ↦ (⟨b, t • L v⟩ : TotalSpace F' W) := by
    funext t
    rw [Function.comp_apply, hfL, map_smul]
  have hcurve : MDifferentiableAt 𝓘(𝕜) (I.prod 𝓘(𝕜, F))
      (fun t : 𝕜 ↦ (⟨b, t • v⟩ : TotalSpace F V)) 0 := by
    simpa only [one_smul] using (TotalSpace.hasMFDerivAt_smul_curve (IB := I)
      (⟨b, v⟩ : TotalSpace F V) (hasDerivAt_id' (0 : 𝕜))).mdifferentiableAt
  have hc0 : (⟨b, (0 : 𝕜) • v⟩ : TotalSpace F V) = zeroSection F V b := by
    rw [zero_smul]
    rfl
  have hcomp := mfderiv_comp_apply (0 : 𝕜) (hc0 ▸ hf) hcurve (1 : 𝕜)
  rw [hline, hc0] at hcomp
  rw [zeroSectionTangentEquiv_symm_inr, zeroSectionTangentEquiv_symm_inr]
  exact hcomp.symm

/-- **The differential of a fibrewise linear map along the zero section.** Let `f` be a map of
total spaces which sends the zero section to the zero section, and the fibre over `b` to the fibre
over `b` by a linear map `L : V b →ₗ W b`, and let `f` be differentiable at the zero vector over
`b`. In the canonical splittings of the tangent spaces along the zero sections, the differential
of `f` at `0_b` keeps the base component and applies `L` to the fibre component:
`(u, v) ↦ (u, L v)`. This applies to the map of total spaces of a family of linear maps over the
identity of the base. -/
theorem zeroSectionTangentEquiv_mfderiv_zeroSectionTangentEquiv_symm
    {f : TotalSpace F V → TotalSpace F' W} (h0 : ∀ b', f (zeroSection F V b') = zeroSection F' W b')
    {b : B} {L : V b →ₗ[𝕜] W b} (hfL : ∀ v : V b, f ⟨b, v⟩ = ⟨b, L v⟩)
    (hf : MDifferentiableAt (I.prod 𝓘(𝕜, F)) (I.prod 𝓘(𝕜, F')) f (zeroSection F V b))
    (u : TangentSpace I b) (v : V b) :
    zeroSectionTangentEquiv (I := I) b
        (mfderiv (I.prod 𝓘(𝕜, F)) (I.prod 𝓘(𝕜, F')) f (zeroSection F V b)
          ((zeroSectionTangentEquiv (I := I) b).symm (u, v))) =
      (u, L v) := by
  -- The horizontal part is the differential of `f ∘ 0 = 0`.
  have hhor : mfderiv (I.prod 𝓘(𝕜, F)) (I.prod 𝓘(𝕜, F')) f (zeroSection F V b)
      (mfderiv I (I.prod 𝓘(𝕜, F)) (zeroSection F V) b u) =
        mfderiv I (I.prod 𝓘(𝕜, F')) (zeroSection F' W) b u := by
    have hf0 : f ∘ zeroSection F V = zeroSection F' W := funext h0
    rw [← mfderiv_comp_apply b hf (mdifferentiableAt_zeroSection 𝕜 V), hf0]
  rw [zeroSectionTangentEquiv_symm_eq, map_add, hhor,
    mfderiv_zeroSectionTangentEquiv_symm_inr hfL hf]
  exact (congrArg (zeroSectionTangentEquiv (I := I) b)
    (zeroSectionTangentEquiv_symm_eq (V := W) b u (L v)).symm).trans
      (ContinuousLinearEquiv.apply_symm_apply _ _)

end BundleMap

/-! ### Smoothness of the vertical lift -/

section Smooth

open scoped ContDiff

variable [IsManifold I ∞ B] [ContMDiffVectorBundle ∞ F V I]

/-- In the chart of the total space at a zero vector over `b₀`, the vertical vector at the zero
vector over `b` given by a fibre vector `v` has coordinates `(0, ξ)`, where `ξ` is the fibre
coordinate of `v` in the trivialization at `b₀`. -/
theorem trivializationAt_zeroSectionTangentEquiv_symm_inr {b₀ : B} (w : TotalSpace F V)
    (hw : w.proj ∈ (trivializationAt F V b₀).baseSet ∩ (chartAt H b₀).source) :
    (trivializationAt (E × F) (TangentSpace (I.prod 𝓘(𝕜, F))) (zeroSection F V b₀)
        ⟨zeroSection F V w.proj, (zeroSectionTangentEquiv (I := I) w.proj).symm (0, w.snd)⟩).2 =
      ((0 : E), (trivializationAt F V b₀ w).2) := by
  set q := w.proj
  set x₀ := zeroSection F V b₀
  have hq : q ∈ (trivializationAt F V b₀).baseSet := hw.1
  have hsrc : zeroSection F V q ∈ (chartAt (ModelProd H F) x₀).source := by
    simp only [FiberBundle.chartedSpace_chartAt, mfld_simps, Trivialization.mem_source, x₀,
      zeroSection_proj]
    exact ⟨hq, by
      rw [(trivializationAt F V b₀).coe_fst' (x := zeroSection F V q) hq]
      exact hw.2⟩
  -- The tangent trivialization at `x₀` is the differential of the extended chart at `x₀`.
  refine (Trivialization.continuousLinearMapAt_apply_of_mem (R := 𝕜)
    (trivializationAt (E × F) (TangentSpace (I.prod 𝓘(𝕜, F))) x₀)
      (by rwa [TangentBundle.trivializationAt_baseSet]) _).symm.trans ?_
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hsrc]
  -- The vertical vector is the velocity of the scalar line `t ↦ t • w` through zero.
  rw [zeroSectionTangentEquiv_symm_inr]
  set c : 𝕜 → TotalSpace F V := fun t ↦ ⟨q, t • w.snd⟩
  have hc0 : c 0 = zeroSection F V q := by simp [c, zeroSection]
  have hcd : MDifferentiableAt 𝓘(𝕜) (I.prod 𝓘(𝕜, F)) c 0 := by
    simpa only [one_smul] using (TotalSpace.hasMFDerivAt_smul_curve w
      (hasDerivAt_id' (0 : 𝕜))).mdifferentiableAt
  -- Read in the chart at `x₀`, the line is `t ↦ (φ q, t • ξ)`.
  have hline : (extChartAt (I.prod 𝓘(𝕜, F)) x₀ ∘ c) =
      fun t ↦ (extChartAt I b₀ q, t • (trivializationAt F V b₀ w).2) := by
    funext t
    simp only [Function.comp_apply, FiberBundle.extChartAt, PartialEquiv.trans_apply,
      PartialEquiv.prod_coe, PartialEquiv.refl_coe, id_eq, c, x₀, zeroSection_proj]
    refine Prod.ext ?_ ?_
    · simp only [OpenPartialHomeomorph.coe_toPartialEquiv, Trivialization.coe_coe]
      rw [(trivializationAt F V b₀).coe_fst' (x := ⟨q, t • w.snd⟩) hq]
    · exact ((trivializationAt F V b₀).linear 𝕜 hq).map_smul t w.snd
  have hd : HasFDerivAt (fun t : 𝕜 ↦ (extChartAt I b₀ q, t • (trivializationAt F V b₀ w).2))
      ((0 : 𝕜 →L[𝕜] E).prod ((ContinuousLinearMap.id 𝕜 𝕜).smulRight
        (trivializationAt F V b₀ w).2)) 0 :=
    (hasFDerivAt_const (extChartAt I b₀ q) (0 : 𝕜)).prodMk
      ((hasFDerivAt_id (0 : 𝕜)).smul_const (trivializationAt F V b₀ w).2)
  rw [← hc0]
  refine (mfderiv_comp_apply 0 (mdifferentiableAt_extChartAt (hc0 ▸ hsrc)) hcd (1 : 𝕜)).symm.trans
    ?_
  -- The velocity of `t ↦ (φ q, t • ξ)` at `0` is `(0, 1 • ξ)`.
  rw [hline, (hasMFDerivAt_iff_hasFDerivAt.2 hd).mfderiv]
  exact Prod.ext rfl (one_smul 𝕜 _)

/-- **The vertical lift along the zero section is smooth.** Sending a vector `v` over `b` to the
vertical tangent vector at the zero vector over `b` that it defines, the velocity of `t ↦ t • v`
at `0`, is a smooth map from the total space to its tangent bundle. -/
theorem contMDiff_zeroSectionTangentEquiv_symm_inr :
    ContMDiff (I.prod 𝓘(𝕜, F)) ((I.prod 𝓘(𝕜, F)).prod 𝓘(𝕜, E × F)) ∞
      (fun w : TotalSpace F V ↦ (⟨zeroSection F V w.proj,
        (zeroSectionTangentEquiv (I := I) w.proj).symm (0, w.snd)⟩ :
          TangentBundle (I.prod 𝓘(𝕜, F)) (TotalSpace F V))) := by
  intro w₀
  rw [contMDiffAt_totalSpace_iff]
  refine ⟨((contMDiff_zeroSection 𝕜 V).comp (contMDiff_proj V)) w₀, ?_⟩
  -- Near `w₀` the fibre coordinate is `(0, ξ)`, for the fibre coordinate `ξ` of `w`.
  have hξ := (contMDiffAt_totalSpace_iff.1
    (contMDiffAt_id (I := I.prod 𝓘(𝕜, F)) (n := ∞) (x := w₀))).2
  refine ((contMDiffAt_const (c := (0 : E))).prodMk_space hξ).congr_of_eventuallyEq ?_
  have hU : IsOpen ((trivializationAt F V w₀.proj).baseSet ∩ (chartAt H w₀.proj).source) :=
    (trivializationAt F V w₀.proj).open_baseSet.inter (chartAt H w₀.proj).open_source
  filter_upwards [(FiberBundle.continuous_proj F V).continuousAt.preimage_mem_nhds (hU.mem_nhds
    ⟨FiberBundle.mem_baseSet_trivializationAt F V w₀.proj, mem_chart_source H w₀.proj⟩)]
    with w hw
  exact trivializationAt_zeroSectionTangentEquiv_symm_inr w hw

end Smooth

end TauCeti.Bundle
