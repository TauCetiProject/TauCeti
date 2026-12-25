/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.CauchyRiemann
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Support
import TauCeti.Analysis.Complex.Wirtinger.Potential
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Section.TestFunction

/-!
# Local solvability of `∂bar` in a holomorphic vector bundle

A smooth local coefficient of a `(0,1)`-form on a complex curve has a local conjugate-Wirtinger
primitive. The primitive can be realized in any holomorphic bundle frame by a global smooth
section with compact support in a prescribed neighbourhood. Its value at the centre can be
specified independently of the forcing. This is the local correction used before dividing by
the canonical section of a point twist.

Read in a chart and a holomorphic frame, the equation `∂bar s = η` for a smooth `(0,1)`-form `η`
with values in the bundle is such a conjugate-Wirtinger equation. So every smooth `(0,1)`-form is
locally `∂bar` of a smooth section, which again can be taken global with compact support near the
point and with any value there.

## Main results

* `Bundle.Trivialization.exists_contMDiffSection_eventually_conjWirtingerDeriv_chartReading_eq`:
  local primitives in a given chart and holomorphic frame.
* `TauCeti.exists_contMDiffSection_eventually_dbarSection_eq`: near every point, a smooth
  `(0,1)`-form with values in a holomorphic vector bundle is `∂bar` of a smooth section.

## References

* O. Forster, *Lectures on Riemann Surfaces*, GTM 81, §13 (Theorem 13.2, Dolbeault's lemma).
-/

public noncomputable section

open Bundle Filter Set TauCeti
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace Bundle.Trivialization

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
  [IsManifold 𝓘(ℂ) ∞ X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℂ)]
  (t : Trivialization F (π F V)) [MemTrivializationAtlas t]
  {c : OpenPartialHomeomorph X ℂ} (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ∞ X)
  {x : X} (hxc : x ∈ c.source) (hxt : x ∈ t.baseSet)
  {U : Set X} (hU : IsOpen U) (hxU : x ∈ U)

include hc hxc hxt hU hxU in
/-- Given a smooth local forcing `f` in a holomorphic coordinate and frame, one can solve its
conjugate-Wirtinger equation near `x` by a smooth section compactly supported in `U`. The fibre
value `v` at `x` is arbitrary. The equation is stated for the actual section reading and for
all complex tangent vectors of the coordinate plane. -/
theorem exists_contMDiffSection_eventually_conjWirtingerDeriv_chartReading_eq [CompleteSpace F]
    {W : Set ℂ} (hW : IsOpen W) (hxW : c x ∈ W) {f : ℂ → F} (hf : ContDiffOn ℝ ∞ f W)
    (v : V x) :
    ∃ s : Cₛ^∞⟮𝓘(ℝ, ℂ); F, V⟯, IsCompact s.tsupport ∧ s.tsupport ⊆ U ∧ s x = v ∧
      ContDiffAt ℝ ∞ (fun z ↦ (t ⟨c.symm z, s (c.symm z)⟩).2) (c x) ∧
      ∀ᶠ z in 𝓝 (c x), ∀ w : ℂ,
        conjWirtingerDeriv (fun y ↦ (t ⟨c.symm y, s (c.symm y)⟩).2) z w = star w • f z := by
  obtain ⟨g, hg, heq⟩ := exists_contDiff_conjWirtingerDeriv_apply_one_eventually_eq le_top hW hf hxW
  let a := (t ⟨x, v⟩).2 - g (c x)
  let G : ℂ → F := fun z ↦ g z + a
  have hG : ContDiff ℝ ∞ G := hg.add contDiff_const
  have : IsManifold 𝓘(ℝ, ℂ) ∞ X := IsManifold.restrictScalars ℝ ‹IsManifold 𝓘(ℂ) ∞ X›
  let : VectorBundle ℝ F V := VectorBundle.restrictScalars ℝ ℂ F V
  have : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ) :=
    ContMDiffVectorBundle.restrictScalars_modelWithCornersSelf ℝ
      (inferInstance : ContMDiffVectorBundle ∞ F V 𝓘(ℂ))
  have hcℝ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c c.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.maximalAtlas_subset_restrictScalars ℝ hc)
  obtain ⟨s, hs, hsU, hread⟩ :=
    t.exists_contMDiffSection_chartReading_eventuallyEq c hcℝ hxc hxt hU hxU hG
  refine ⟨s, hs, hsU, ?_, hG.contDiffAt.congr_of_eventuallyEq hread, ?_⟩
  · have hvalue : G (c x) = (t ⟨x, v⟩).2 := by simp only [G, a, add_sub_cancel]
    have hreadx : (t ⟨c.symm (c x), s (c.symm (c x))⟩).2 = G (c x) := hread.self_of_nhds
    rw [c.left_inv hxc] at hreadx
    have heqv : (t ⟨x, s x⟩).2 = (t ⟨x, v⟩).2 := hreadx.trans hvalue
    apply (t.linearEquivAt ℂ x hxt).injective
    rw [Trivialization.linearEquivAt_apply, Trivialization.linearEquivAt_apply, heqv]
  · filter_upwards [eventually_eventually_nhds.2 hread, heq] with z hz hzEq
    intro w
    have hzG : (fun y ↦ (t ⟨c.symm y, s (c.symm y)⟩).2) =ᶠ[𝓝 z] G := hz
    have hd := hzG.conjWirtingerDeriv_eq.trans (conjWirtingerDeriv_add_const g a z)
    rw [hd, conjWirtingerDeriv_apply_eq_conj_smul_apply_one, hzEq, Complex.star_def]

end Bundle.Trivialization

namespace TauCeti

open SmoothAlmostComplexStructure

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ∞ X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℂ)]

local instance instVectorBundleRealLocalForcing : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

/-- The coefficient of `d(conj z)` of a smooth `(0,1)`-form, read in the chart and the frame at `x`,
is smooth. It is the reading of the value of the form on the coordinate vector `∂/∂x`. -/
private theorem contDiffOn_chartReading_apply_one (η : smoothZeroOneSections F V) (x : X) :
    ContDiffOn ℝ ∞ (fun z : ℂ ↦ (trivializationAt F V x ⟨(chartAt ℂ x).symm z,
        η.val ((chartAt ℂ x).symm z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ x).symm z (1 : ℂ))⟩).2)
      ((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' (trivializationAt F V x).baseSet) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ X := IsManifold.restrictScalars ℝ ‹IsManifold 𝓘(ℂ) ∞ X›
  have : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ) :=
    ContMDiffVectorBundle.restrictScalars_modelWithCornersSelf ℝ
      (inferInstance : ContMDiffVectorBundle ∞ F V 𝓘(ℂ))
  rintro z ⟨hz, hzt⟩
  have hc : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ x).symm z :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := x)).contMDiffAt
      ((chartAt ℂ x).open_target.mem_nhds hz)
  have h := ((η.val.contMDiff _).comp z hc).clm_bundle_apply
    (hc.mfderiv_apply_modelSpace (b := id) (n := ∞) contDiffAt_id
      (contDiffAt_const (c := (1 : ℂ))) (by simp))
  exact (((trivializationAt F V x).contMDiffAt_iff (IB := 𝓘(ℝ, ℂ))
    (by rw [Trivialization.mem_source]; exact hzt)).1 h).2.contDiffAt.contDiffWithinAt

/-- **Local solvability of `∂bar`.** Let `V` be a holomorphic vector bundle of finite rank on a
Riemann surface and `η` a smooth `(0,1)`-form with values in `V`. Every point `x` has a
neighbourhood on which `η = ∂bar s`, for a global smooth section `s` of `V`. The section can be
chosen with compact support in a given neighbourhood `U` of `x` and with a given value at `x`. -/
theorem exists_contMDiffSection_eventually_dbarSection_eq [T2Space X] [FiniteDimensional ℂ F]
    (η : smoothZeroOneSections F V) {x : X} {U : Set X} (hU : IsOpen U) (hxU : x ∈ U) (v : V x) :
    ∃ s : Cₛ^∞⟮𝓘(ℝ, ℂ); F, V⟯, IsCompact s.tsupport ∧ s.tsupport ⊆ U ∧ s x = v ∧
      ∀ᶠ y in 𝓝 x, dbarSection ℂ F s y = η.val y := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have : ContMDiffVectorBundle 1 F V 𝓘(ℝ, ℂ) :=
    ContMDiffVectorBundle.restrictScalars_modelWithCornersSelf ℝ
      (inferInstance : ContMDiffVectorBundle 1 F V 𝓘(ℂ))
  set c := chartAt ℂ x
  set t := trivializationAt F V x
  have hxc : x ∈ c.source := mem_chart_source ℂ x
  have hxt : x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt F V x
  obtain ⟨s, hs, hsU, hsx, -, h⟩ :=
    t.exists_contMDiffSection_eventually_conjWirtingerDeriv_chartReading_eq
      (IsManifold.chart_mem_maximalAtlas x) hxc hxt hU hxU
      (c.isOpen_inter_preimage_symm t.open_baseSet) (by simp [c, hxt])
      (contDiffOn_chartReading_apply_one η x) v
  refine ⟨s, hs, hsU, hsx, ?_⟩
  filter_upwards [(c.continuousAt hxc).eventually h, c.open_source.mem_nhds hxc,
    t.open_baseSet.mem_nhds hxt] with y hy hyc hyt
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ c.target, c.symm z = y := ⟨_, c.map_source hyc, c.left_inv hyc⟩
  rw [c.right_inv hz] at hy
  have hsm := (s.contMDiff (c.symm z)).mdifferentiableAt (by simp)
  have hf := (t.mdifferentiableAt_section_iff 𝓘(ℝ, ℂ) s hyt).1 hsm
  have key := (conjWirtingerDeriv_comp_apply_of_mdifferentiableAt
    (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x) hz) hf 1).symm.trans (hy 1)
  -- Both sides are `(0,1)`-forms, so it suffices to compare them on one nonzero tangent vector.
  have h01 := (mem_zeroOneFormSubmodule_iff _ _ _).1 (sub_mem
    ((mem_zeroOneFormSubmodule_iff _ _ _).2
      (isRealCauchyRiemannOperator_dbarSection (E := ℂ) (F := F).isZeroOneForm s (c.symm z)))
    ((mem_zeroOneFormSubmodule_iff _ _ _).2 (mem_smoothZeroOneSections_iff.1 η.property _)))
  by_contra hne
  refine h01.apply_ne_zero (sub_ne_zero.2 hne)
    (w := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm z (1 : ℂ)) ?_ ?_
  · obtain ⟨e, he⟩ := isInvertible_mfderiv_chart_symm (𝕜 := ℝ) (E := ℂ)
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := 1) x) hz
    rw [← he, ContinuousLinearEquiv.coe_coe]
    exact e.map_ne_zero_iff.2 (one_ne_zero : (1 : ℂ) ≠ 0)
  · rw [sub_apply, sub_eq_zero, dbarSection_eq_symmL_comp_dbarFunction t hyt hsm,
      ContinuousLinearMap.comp_apply, key, star_one, one_smul, t.symmL_apply hyt]
    exact t.symm_apply_apply_mk hyt _

end TauCeti
