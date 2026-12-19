/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Support
import TauCeti.Analysis.Complex.Wirtinger.Potential
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.Section.TestFunction

/-!
# Local forcing in a holomorphic bundle frame

A smooth local coefficient of a `(0,1)`-form on a complex curve has a local conjugate-Wirtinger
primitive. The primitive can be realized in any holomorphic bundle frame by a global smooth
section with compact support in a prescribed neighbourhood. Its value at the centre can be
specified independently of the forcing. This is the local correction used before dividing by
the canonical section of a point twist.
-/

public noncomputable section

open Filter Set TauCeti
open scoped ContDiff Manifold Topology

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
