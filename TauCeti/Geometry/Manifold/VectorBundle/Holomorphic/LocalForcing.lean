/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Support
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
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

open Bundle Filter Set
open scoped ContDiff Distributions Manifold Topology

namespace TauCeti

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
private theorem exists_compactSection_chartReading_eq_near {g : ℂ → F} (hg : ContDiff ℝ ∞ g) :
    ∃ s : Cₛ^∞⟮𝓘(ℝ, ℂ); F, V⟯, IsCompact s.tsupport ∧ s.tsupport ⊆ U ∧
      (fun z ↦ (t ⟨c.symm z, s (c.symm z)⟩).2) =ᶠ[𝓝 (c x)] g := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ X := IsManifold.restrictScalars ℝ ‹IsManifold 𝓘(ℂ) ∞ X›
  let : VectorBundle ℝ F V := VectorBundle.restrictScalars ℝ ℂ F V
  have : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ) :=
    ContMDiffVectorBundle.restrictScalars_modelWithCornersSelf ℝ
      (inferInstance : ContMDiffVectorBundle ∞ F V 𝓘(ℂ))
  let b := c.restr t.baseSet
  have hbsource : b.source = c.source ∩ t.baseSet := c.restr_source' _ t.open_baseSet
  have hbt : b.source ⊆ t.baseSet := hbsource ▸ inter_subset_right
  have hxb : x ∈ b.source := hbsource.symm ▸ ⟨hxc, hxt⟩
  have hcb : b ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ X :=
    restr_mem_maximalAtlas _ (IsManifold.maximalAtlas_subset_restrictScalars ℝ hc) t.open_baseSet
  have hb : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ b b.source := contMDiffOn_of_mem_maximalAtlas hcb
  have hz : c x ∈ b.target := b.map_source hxb
  let Ω := b.target ∩ b.symm ⁻¹' U
  have hΩ : IsOpen Ω := b.symm.isOpen_inter_preimage hU
  have hxΩ : c x ∈ Ω := ⟨hz, by
    change c.symm (c x) ∈ U
    rwa [c.left_inv hxc]⟩
  obtain ⟨χ, hχ, -, hχone, hχc, hχΩ⟩ := isCompact_singleton.exists_contDiff_cutoff_eventuallyEq_one
    hΩ (singleton_subset_iff.2 hxΩ)
  have hχg : tsupport (χ • g) ⊆ Ω := (tsupport_smul_subset_left χ g).trans hχΩ
  let φ : 𝓓(⟨b.target, b.open_target⟩, F) :=
    ⟨χ • g, hχ.smul hg, hχc.smul_right, hχg.trans inter_subset_left⟩
  let s := t.chartTestSection b hb hbt φ
  have hs : IsCompact s.val.tsupport := ContMDiffSection.mem_compactlySupported.1 s.property
  have hsU : s.val.tsupport ⊆ U := by
    rw [t.tsupport_chartTestSection b hb hbt φ]
    rintro _ ⟨z, hz', rfl⟩
    exact (hχg hz').2
  refine ⟨s.val, hs, hsU, ?_⟩
  filter_upwards [b.open_target.mem_nhds hz, hχone (c x) (mem_singleton _)] with w hw hχw
  have hmem := b.map_target hw
  have h := t.continuousLinearMapAt_chartTestSection b hb hbt φ hmem
  rw [t.continuousLinearMapAt_apply_of_mem ℝ (hbt hmem), b.right_inv hw] at h
  change (t ⟨b.symm w, s.val (b.symm w)⟩).2 = g w
  exact h.trans (by change χ w • g w = g w; rw [hχw, one_smul])

include hc hxc hxt hU hxU in
/-- Given a smooth local forcing `f` in a holomorphic coordinate and frame, one can solve its
conjugate-Wirtinger equation near `x` by a smooth section compactly supported in `U`. The fibre
value `v` at `x` is arbitrary. The equation is stated for the actual section reading and for
all complex tangent vectors of the coordinate plane. -/
theorem exists_smoothSection_conjWirtingerDeriv_chartReading_eq_near [CompleteSpace F]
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
  obtain ⟨s, hs, hsU, hread⟩ := exists_compactSection_chartReading_eq_near t hc hxc hxt hU hxU hG
  refine ⟨s, hs, hsU, ?_, hG.contDiffAt.congr_of_eventuallyEq hread, ?_⟩
  · have hvalue : G (c x) = (t ⟨x, v⟩).2 := by
      change g (c x) + ((t ⟨x, v⟩).2 - g (c x)) = _
      rw [add_comm, sub_add_cancel]
    apply (t.linearEquivAt ℂ x hxt).injective
    have hleft := congrArg (fun y ↦ (t ⟨y, s y⟩).2) (c.left_inv hxc)
    simpa only [Trivialization.linearEquivAt_apply] using
      hleft.symm.trans (hread.self_of_nhds.trans hvalue)
  · filter_upwards [eventually_eventually_nhds.2 hread, heq] with z hz hzEq
    intro w
    have hd : conjWirtingerDeriv (fun y ↦ (t ⟨c.symm y, s (c.symm y)⟩).2) z =
        conjWirtingerDeriv g z := by
      rw [conjWirtingerDeriv_eq_complexAntilinearPart, Filter.EventuallyEq.fderiv_eq hz,
        ← conjWirtingerDeriv_eq_complexAntilinearPart, conjWirtingerDeriv_add_const]
    rw [hd]
    calc
      conjWirtingerDeriv g z w = conjWirtingerDeriv g z (w • (1 : ℂ)) := by
        rw [smul_eq_mul, mul_one]
      _ = star w • conjWirtingerDeriv g z 1 := map_smulₛₗ _ _ _
      _ = _ := by rw [hzEq]

end TauCeti
