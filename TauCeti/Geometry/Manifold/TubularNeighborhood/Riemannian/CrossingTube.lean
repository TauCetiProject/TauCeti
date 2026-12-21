/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Metric
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Riemannian.Coordinates
public import TauCeti.Topology.VectorBundle.SphereBundle.RadialCover
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# The crossing cover of a tubular neighbourhood

A tubular neighbourhood of a smooth codimension-one embedding has a two-sheeted cover from
the unit normal bundle times the real line. Its sheets choose a unit normal and express the
normal vector as a signed multiple of that unit normal. The two sheets exchange under simultaneous
reversal of the unit vector and signed coordinate. The tubular identification uses the normal
exponential construction of the Riemannian tubular neighbourhood theorem (Hirsch,
*Differential Topology*, Chapter 4, Theorem 6.3).
-/

public noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold

namespace TauCeti.SmoothEmbedding

universe u v

variable {E H G N : Type*} {V : Type v} {M : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [T2Space N] [SecondCountableTopology N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ V (fun y : N ↦ TangentSpace J y)]

/-- A predicate on a homeomorphism `Ψ` from the total space of a real line bundle onto an open set
`U` and a map `g` from the base. It says that `Ψ ∘ sphereBundleRadialMap` is a two-sheeted
covering of `U`, that its zero slice maps by `g ∘ proj`, that it is invariant under simultaneous
negation of the unit vector and the real coordinate, and that a point lies in `range g` exactly
when its signed coordinate is zero. -/
structure IsCrossingTube {B : Type u} [TopologicalSpace B]
    (W : B → Type v) [TopologicalSpace (TotalSpace ℝ W)]
    [∀ b, NormedAddCommGroup (W b)] [∀ b, InnerProductSpace ℝ (W b)]
    [FiberBundle ℝ W] [VectorBundle ℝ ℝ W]
    {U : TopologicalSpace.Opens N} (Ψ : TotalSpace ℝ W ≃ₜ U) (g : B → N) : Prop where
  isCoveringMap : IsCoveringMap (Ψ ∘ sphereBundleRadialMap ℝ W)
  natCard_preimage_singleton (y : U) : Nat.card ((Ψ ∘ sphereBundleRadialMap ℝ W) ⁻¹' {y}) = 2
  apply_zero (u : sphereBundle ℝ W) : (Ψ (sphereBundleRadialMap ℝ W (u, 0)) : N) = g u.val.proj
  apply_neg_neg (u : sphereBundle ℝ W) (t : ℝ) :
    Ψ (sphereBundleRadialMap ℝ W (sphereBundleNeg ℝ W u, -t)) =
      Ψ (sphereBundleRadialMap ℝ W (u, t))
  mem_range_iff (z : sphereBundle ℝ W × ℝ) :
    (Ψ (sphereBundleRadialMap ℝ W z) : N) ∈ range g ↔ z.2 = 0

omit [T2Space N] [SecondCountableTopology N] in
private theorem crossingTube_properties {B : Type u} [TopologicalSpace B]
    (W : B → Type v) [TopologicalSpace (TotalSpace ℝ W)]
    [∀ b, NormedAddCommGroup (W b)] [∀ b, InnerProductSpace ℝ (W b)]
    [FiberBundle ℝ W] [VectorBundle ℝ ℝ W] [IsContinuousRiemannianBundle ℝ W]
    {U : TopologicalSpace.Opens N} (Ψ : TotalSpace ℝ W ≃ₜ U) (g : B → N)
    (hΨ : ∀ x, (Ψ (zeroSection ℝ W x) : N) = g x) :
    IsCrossingTube W Ψ g := by
  have hℝ : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  refine ⟨(isCoveringMap_sphereBundleRadialMap ℝ W hℝ).homeomorph_comp Ψ, ?_, ?_, ?_, ?_⟩
  · intro y
    rw [Set.preimage_comp, ← Ψ.image_symm, Set.image_singleton]
    exact natCard_sphereBundleRadialMap_preimage_singleton ℝ W hℝ (Ψ.symm y)
  · intro u
    simpa only [sphereBundleRadialMap_zero] using hΨ u.val.proj
  · intro u t
    exact congrArg Ψ (sphereBundleRadialMap_neg_neg ℝ W u t)
  · rintro ⟨u, t⟩
    constructor
    · rintro ⟨x, hx⟩
      have he : Ψ (zeroSection ℝ W x) = Ψ (sphereBundleRadialMap ℝ W (u, t)) :=
        Subtype.ext ((hΨ x).trans hx)
      have h : zeroSection ℝ W x = sphereBundleRadialMap ℝ W (u, t) := Ψ.injective he
      apply abs_eq_zero.mp
      calc
        |t| = ‖(sphereBundleRadialMap ℝ W (u, t)).snd‖ :=
          (norm_sphereBundleRadialMap ℝ W u t).symm
        _ = ‖(zeroSection ℝ W x).snd‖ :=
          congrArg (fun v : TotalSpace ℝ W ↦ ‖v.snd‖) h.symm
        _ = 0 := norm_zero
    · rintro (rfl : t = 0)
      rw [sphereBundleRadialMap_zero, hΨ]
      exact mem_range_self _

/-- For a codimension-one smooth embedding `f` and any open set `O` containing `range f`, there
is an open set `U ⊆ O` containing `range f` and a smooth diffeomorphism `Φ` from the total space
of the normal bundle onto `U` that makes `U` a crossing tube for `f` (`IsCrossingTube`). -/
theorem exists_crossingTube
    (f : SmoothEmbedding I J ∞ M N)
    (hdim : Module.finrank ℝ V = Module.finrank ℝ E + 1)
    {O : Set N} (hO : IsOpen O) (hfO : range f ⊆ O) :
    let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    let hline : Module.finrank ℝ ℝ = Module.finrank ℝ V - Module.finrank ℝ E := by
      rw [hdim, Nat.add_sub_cancel_left, Module.finrank_self]
    let ν : M → Type v := fun x ↦ f.isImmersion.NormalSpace x hn
    letI := f.normalSpaceFiberBundle hn hline
    letI := f.normalSpaceVectorBundle hn hline
    letI : RiemannianBundle ν := ⟨f.normalRiemannianMetric hn⟩
    ∃ U : TopologicalSpace.Opens N, (U : Set N) ⊆ O ∧ range f ⊆ (U : Set N) ∧
      ∃ Φ : TotalSpace ℝ ν ≃ₘ^∞⟮I.prod 𝓘(ℝ, ℝ), J⟯ U,
        IsCrossingTube ν Φ.toHomeomorph (f : M → N) := by
  intro hn hline ν
  let := f.normalSpaceFiberBundle hn hline
  let := f.normalSpaceVectorBundle hn hline
  let : RiemannianBundle ν := ⟨f.normalRiemannianMetric hn⟩
  let : ∀ x, NormedAddCommGroup (ν x) := fun _ ↦ inferInstance
  let : ∀ x, InnerProductSpace ℝ (ν x) := fun _ ↦ inferInstance
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have : IsManifold J (∞ + 1) N := by simpa using (inferInstance : IsManifold J ∞ N)
  let := f.isContMDiffRiemannianBundle_normalRiemannianMetric (m := ∞) hn (by simp) hline
  let : IsContinuousRiemannianBundle ℝ ν :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨U, hU, Φ, hΦ, -⟩ := f.exists_diffeomorph_normalBundle_riemannian_subset hline hO hfO
  have hImage (x : M) : f x ∈ (U : Set N) := by
    rw [← hΦ x]
    exact (Φ (zeroSection ℝ ν x)).property
  have hCover := crossingTube_properties ν Φ.toHomeomorph (f : M → N) hΦ
  exact ⟨U, hU, range_subset_iff.mpr hImage, Φ, hCover⟩

end TauCeti.SmoothEmbedding
