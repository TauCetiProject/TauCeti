/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

import TauCeti.Analysis.Normed.Ring.Units
import TauCeti.Analysis.Normed.Operator.ApproximateInverse
import TauCeti.Geometry.Manifold.ContMDiff.ContinuousLinearEquiv
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Basic
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Trivial
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Topology.VectorBundle.Pullback
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Smoothing frames of a vector bundle along a map

Let `E` be a `C^n` vector bundle with model fibre `F` over a manifold `B`, let `f : Y → B` be a
`C^n` map from a σ-compact Hausdorff manifold with a finite-dimensional model, and let `G` be a
finite-dimensional real normed space. A *frame of `E` along `f`* is a family of linear
isomorphisms `φ y : G ≃ E (f y)`; it is continuous, or `C^n`, when
`(y, v) ↦ φ y v` is continuous, or `C^n`, into the total space. This file proves that every
continuous frame along `f` is close to a `C^n` frame, and that the `C^n` frame can be taken equal
to the given one near a closed set where the given frame is already `C^n`:

* `TauCeti.exists_contMDiff_frame_of_frame`: for every `ε > 0` there is a `C^n` frame `φ` with
  `‖φ₀(y)⁻¹ ∘ φ(y) - 1‖ < ε` at every `y`;
* `TauCeti.exists_contMDiff_frame_eventuallyEq_of_frame`: if moreover `φ₀` is `C^n` over an open
  set `U` containing a closed set `S`, then `φ` can be taken equal to `φ₀` near `S`.

In a frame along a map, given only through its values `y ↦ φ y v` on fixed vectors, a `C^n` section
along the map has `C^n` coordinates (`ContMDiffWithinAt.inverse_frame_apply`,
`ContMDiffAt.inverse_frame_apply`), and a differentiable one has differentiable coordinates
(`MDifferentiableWithinAt.inverse_frame_apply`, `MDifferentiableAt.inverse_frame_apply`). This holds
over any complete field, at any point where `φ y` is invertible. In contrast,
`ContMDiffAt.clm_bundle_inverse` treats inverses of `C^n` morphisms of vector bundles.

Consequently two `C^n` frames along `f` differ by a `C^n` family of automorphisms of `G`
(`TauCeti.contMDiffAt_trans_symm_of_contMDiffAt_frame`). At a single point, two invertible frames of
the fibres at equal points differ by an isomorphism of their models
(`ContinuousLinearMap.IsInvertible.exists_equiv_forall_mk_eq`). A `C^n` frame along `f` over an open
subset of `Y`, as a manifold, extends to a frame along `f` which is `C^n` over that subset
(`TauCeti.exists_contMDiffOn_frame_extension`). A family `Θ` of linear maps `G → E b` over a set `W`
of pairs `(p, b)`, `C^n` into the total space and invertible, gives frames `Θ_(a y)(f y)` along `f`,
`C^n` where `a` and `f` are (`TauCeti.exists_contMDiffOn_frame_eq_of_isInvertible`).

For `ε ≤ 1` the segment from `1` to `φ₀(y)⁻¹ ∘ φ(y)` stays in the ball of radius one about the
identity, where every endomorphism is invertible, so composing it with `φ₀(y)` gives a homotopy of
continuous frames from `φ₀` to `φ`.

Continuous frames along maps arise topologically, for instance from the contractibility of the
domain (`TauCeti.exists_continuous_frame`), while the analysis of operators written in a frame,
such as Cauchy–Riemann operators along maps into an almost complex manifold, needs frames that can
be differentiated.

The proof is the usual partition-of-unity argument. Near a point `y₀`, read `φ₀ y₀` in the
trivialization of `E` at `f y₀` as an isomorphism `C : G ≃ F`; the frame
`y ↦ e.symm (f y) ∘ C` is `C^n` near `y₀` and agrees with `φ₀` at `y₀`. A family of linear maps
`A y : G → E (f y)` is a section over `Y` of the Hom bundle from the trivial bundle with fibre `G`
to the pullback `f *ᵖ E`, and the condition `‖φ₀(y)⁻¹ ∘ A - 1‖ < ε` is convex in `A`, so Mathlib's
`exists_contMDiffSection_forall_mem_convex_of_local` glues these local frames into a `C^n` family
of linear maps satisfying it. For `ε ≤ 1` each of these maps is an isomorphism
(`TauCeti.exists_frame_apply_eq_of_norm_sub_one_lt`). The relative version interpolates between
`φ₀` and this frame by a cutoff equal to one near `S`, again a convex combination.

## References

* M. W. Hirsch, *Differential topology*, Graduate Texts in Mathematics 33, Springer (1976),
  Chapter 2, Section 2, on the approximation of continuous sections of vector bundles by smooth
  ones.
-/

public section

open Bundle Filter Set Function
open scoped ContDiff Manifold Topology

noncomputable section

/-- **Two invertible frames at equal points differ by an isomorphism of their models.** If
`A : G →L[𝕜] V x` and `A' : G' →L[𝕜] V x'` are invertible and `x = x'`, then `A = A' ∘ g` in the
total space for a continuous linear equivalence `g : G ≃L[𝕜] G'`. -/
theorem ContinuousLinearMap.IsInvertible.exists_equiv_forall_mk_eq {𝕜 B F G G' : Type*}
    [Semiring 𝕜] {V : B → Type*} [∀ x, TopologicalSpace (V x)] [∀ x, AddCommMonoid (V x)]
    [∀ x, Module 𝕜 (V x)] [TopologicalSpace G] [AddCommMonoid G] [Module 𝕜 G]
    [TopologicalSpace G'] [AddCommMonoid G'] [Module 𝕜 G'] {x x' : B} {A : G →L[𝕜] V x}
    {A' : G' →L[𝕜] V x'} (hA : A.IsInvertible) (hA' : A'.IsInvertible) (h : x = x') :
    ∃ g : G ≃L[𝕜] G', ∀ k, TotalSpace.mk' F x (A k) = TotalSpace.mk' F x' (A' (g k)) := by
  subst h
  obtain ⟨a, rfl⟩ := hA
  obtain ⟨a', rfl⟩ := hA'
  exact ⟨a.trans a'.symm, fun k ↦ by simp⟩

section Coordinates

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP] [TopologicalSpace HP]
  {IP : ModelWithCorners 𝕜 EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 G]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {n : WithTop ℕ∞} {b : P → B} {Φ : ∀ p, G →L[𝕜] V (b p)} {s : ∀ p, V (b p)} {u : Set P}
  {p₀ : P}

/-- **Coordinates in a frame along a map are regular, within a set.** Let `s` be a section of the
vector bundle `V` along `b`, and `Φ p : G →L[𝕜] V (b p)` a family of linear maps from a
finite-dimensional space, such that `s` and all `p ↦ Φ p v` are `C^n` within `u` at `p₀` as maps
into the total space. If `Φ p₀` is invertible, then the coordinates `(Φ p)⁻¹ (s p)` of `s` are `C^n`
within `u` at `p₀`. -/
theorem ContMDiffWithinAt.inverse_frame_apply
    (hs : ContMDiffWithinAt IP (IB.prod 𝓘(𝕜, F)) n (fun p ↦ TotalSpace.mk' F (b p) (s p)) u p₀)
    (hΦ : ∀ v,
      ContMDiffWithinAt IP (IB.prod 𝓘(𝕜, F)) n (fun p ↦ TotalSpace.mk' F (b p) (Φ p v)) u p₀)
    (hi : (Φ p₀).IsInvertible) :
    ContMDiffWithinAt IP 𝓘(𝕜, G) n (fun p ↦ (Φ p).inverse (s p)) u p₀ := by
  have : CompleteSpace G := FiniteDimensional.completeSpace 𝕜 G
  set e := trivializationAt F V (b p₀)
  have hb₀ : b p₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' (b p₀)
  have hbase : ∀ᶠ p in 𝓝[u] p₀, b p ∈ e.baseSet :=
    (contMDiffWithinAt_totalSpace_iff.1 hs).1.continuousWithinAt.eventually
      (e.open_baseSet.mem_nhds hb₀)
  -- A section which is `C^n` into the total space has a `C^n` reading in `e`.
  have hread {t : ∀ p, V (b p)}
      (ht : ContMDiffWithinAt IP (IB.prod 𝓘(𝕜, F)) n (fun p ↦ TotalSpace.mk' F (b p) (t p)) u p₀) :
      ContMDiffWithinAt IP 𝓘(𝕜, F) n (fun p ↦ e.continuousLinearMapAt 𝕜 (b p) (t p)) u p₀ :=
    (contMDiffWithinAt_totalSpace_iff.1 ht).2.congr_of_eventuallyEq
      (hbase.mono fun p hp ↦ e.continuousLinearMapAt_apply_of_mem 𝕜 hp _)
      (e.continuousLinearMapAt_apply_of_mem 𝕜 hb₀ _)
  have hT : ContMDiffWithinAt IP 𝓘(𝕜, G →L[𝕜] F) n
      (fun p ↦ (e.continuousLinearMapAt 𝕜 (b p)).comp (Φ p)) u p₀ :=
    TauCeti.contMDiffWithinAt_clm_apply.2 fun v ↦ hread (hΦ v)
  have hinv := hT.clm_inverse ((e.isInvertible_continuousLinearMapAt_comp_iff hb₀).2 hi)
  exact (hinv.clm_apply (hread hs)).congr_of_eventuallyEq
    (hbase.mono fun p hp ↦ (e.inverse_continuousLinearMapAt_comp_apply hp _ _).symm)
    (e.inverse_continuousLinearMapAt_comp_apply hb₀ _ _).symm

/-- **Coordinates in a frame along a map are regular.** Let `s` be a section of the vector bundle
`V` along `b`, and `Φ p : G →L[𝕜] V (b p)` a family of linear maps from a finite-dimensional space,
such that `s` and all `p ↦ Φ p v` are `C^n` at `p₀` as maps into the total space. If `Φ p₀` is
invertible, then the coordinates `(Φ p)⁻¹ (s p)` of `s` are `C^n` at `p₀`. -/
theorem ContMDiffAt.inverse_frame_apply
    (hs : ContMDiffAt IP (IB.prod 𝓘(𝕜, F)) n (fun p ↦ TotalSpace.mk' F (b p) (s p)) p₀)
    (hΦ : ∀ v, ContMDiffAt IP (IB.prod 𝓘(𝕜, F)) n (fun p ↦ TotalSpace.mk' F (b p) (Φ p v)) p₀)
    (hi : (Φ p₀).IsInvertible) :
    ContMDiffAt IP 𝓘(𝕜, G) n (fun p ↦ (Φ p).inverse (s p)) p₀ :=
  contMDiffWithinAt_univ.1 <|
    hs.contMDiffWithinAt.inverse_frame_apply (fun v ↦ (hΦ v).contMDiffWithinAt) hi

/-- **Coordinates in a frame along a map are differentiable, within a set.** If a section `s` of `V`
along `b` and all `p ↦ Φ p v`, for a family `Φ p : G →L[𝕜] V (b p)` of linear maps from a
finite-dimensional space, are differentiable within `u` at `p₀` as maps into the total space, and
`Φ p₀` is invertible, then the coordinates `(Φ p)⁻¹ (s p)` of `s` are differentiable within `u` at
`p₀`. -/
theorem MDifferentiableWithinAt.inverse_frame_apply
    (hs : MDifferentiableWithinAt IP (IB.prod 𝓘(𝕜, F)) (fun p ↦ TotalSpace.mk' F (b p) (s p)) u p₀)
    (hΦ : ∀ v,
      MDifferentiableWithinAt IP (IB.prod 𝓘(𝕜, F)) (fun p ↦ TotalSpace.mk' F (b p) (Φ p v)) u p₀)
    (hi : (Φ p₀).IsInvertible) :
    MDifferentiableWithinAt IP 𝓘(𝕜, G) (fun p ↦ (Φ p).inverse (s p)) u p₀ := by
  have : CompleteSpace G := FiniteDimensional.completeSpace 𝕜 G
  set e := trivializationAt F V (b p₀)
  have hb₀ : b p₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' (b p₀)
  have hbase : ∀ᶠ p in 𝓝[u] p₀, b p ∈ e.baseSet :=
    ((mdifferentiableWithinAt_totalSpace_iff IB _).1 hs).1.continuousWithinAt.eventually
      (e.open_baseSet.mem_nhds hb₀)
  -- A section which is differentiable into the total space has a differentiable reading in `e`.
  have hread {t : ∀ p, V (b p)}
      (ht : MDifferentiableWithinAt IP (IB.prod 𝓘(𝕜, F))
        (fun p ↦ TotalSpace.mk' F (b p) (t p)) u p₀) :
      MDifferentiableWithinAt IP 𝓘(𝕜, F) (fun p ↦ e.continuousLinearMapAt 𝕜 (b p) (t p)) u p₀ :=
    ((mdifferentiableWithinAt_totalSpace_iff IB _).1 ht).2.congr_of_eventuallyEq
      (hbase.mono fun p hp ↦ e.continuousLinearMapAt_apply_of_mem 𝕜 hp _)
      (e.continuousLinearMapAt_apply_of_mem 𝕜 hb₀ _)
  have hT : MDifferentiableWithinAt IP 𝓘(𝕜, G →L[𝕜] F)
      (fun p ↦ (e.continuousLinearMapAt 𝕜 (b p)).comp (Φ p)) u p₀ :=
    TauCeti.mdifferentiableWithinAt_clm_apply.2 fun v ↦ hread (hΦ v)
  have hinv : MDifferentiableWithinAt IP 𝓘(𝕜, F →L[𝕜] G)
      (fun p ↦ ((e.continuousLinearMapAt 𝕜 (b p)).comp (Φ p)).inverse) u p₀ :=
    ((((e.isInvertible_continuousLinearMapAt_comp_iff hb₀).2 hi).contDiffAt_map_inverse
      (n := 1)).differentiableAt one_ne_zero).mdifferentiableAt.comp_mdifferentiableWithinAt p₀ hT
  exact (hinv.clm_apply (hread hs)).congr_of_eventuallyEq
    (hbase.mono fun p hp ↦ (e.inverse_continuousLinearMapAt_comp_apply hp _ _).symm)
    (e.inverse_continuousLinearMapAt_comp_apply hb₀ _ _).symm

/-- **Coordinates in a frame along a map are differentiable.** If a section `s` of `V` along `b`
and all `p ↦ Φ p v`, for a family `Φ p : G →L[𝕜] V (b p)` of linear maps from a finite-dimensional
space, are differentiable at `p₀` as maps into the total space, and `Φ p₀` is invertible, then the
coordinates `(Φ p)⁻¹ (s p)` of `s` are differentiable at `p₀`. -/
theorem MDifferentiableAt.inverse_frame_apply
    (hs : MDifferentiableAt IP (IB.prod 𝓘(𝕜, F)) (fun p ↦ TotalSpace.mk' F (b p) (s p)) p₀)
    (hΦ : ∀ v, MDifferentiableAt IP (IB.prod 𝓘(𝕜, F)) (fun p ↦ TotalSpace.mk' F (b p) (Φ p v)) p₀)
    (hi : (Φ p₀).IsInvertible) :
    MDifferentiableAt IP 𝓘(𝕜, G) (fun p ↦ (Φ p).inverse (s p)) p₀ :=
  mdifferentiableWithinAt_univ.1 <|
    hs.mdifferentiableWithinAt.inverse_frame_apply (fun v ↦ (hΦ v).mdifferentiableWithinAt) hi

end Coordinates

namespace TauCeti

variable
  {EY HY Y : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [FiniteDimensional ℝ EY]
  [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY} [TopologicalSpace Y]
  [ChartedSpace HY Y] [IsManifold IY ∞ Y] [T2Space Y] [SigmaCompactSpace Y]
  {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {n : ℕ∞} [ContMDiffVectorBundle n F E IB]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {f : Y → B}

omit [FiniteDimensional ℝ EY] [IsManifold IY ∞ Y] [T2Space Y] [SigmaCompactSpace Y]
  [ContMDiffVectorBundle n F E IB] in
/-- **Two `C^n` frames differ by a `C^n` family of automorphisms.** If the values of the frames `φ`
and `ψ` of `E` along `f` at every fixed vector are `C^n` at `y₀`, so is the transition
`y ↦ (ψ y)⁻¹ ∘ φ y`, as a map into the endomorphisms of the model of the frames. -/
theorem contMDiffAt_trans_symm_of_contMDiffAt_frame {φ ψ : ∀ y, G ≃L[ℝ] E (f y)} {y₀ : Y}
    (hφ : ∀ v, ContMDiffAt IY (IB.prod 𝓘(ℝ, F)) n (fun y ↦ TotalSpace.mk' F (f y) (φ y v)) y₀)
    (hψ : ∀ v, ContMDiffAt IY (IB.prod 𝓘(ℝ, F)) n (fun y ↦ TotalSpace.mk' F (f y) (ψ y v)) y₀) :
    ContMDiffAt IY 𝓘(ℝ, G →L[ℝ] G) n (fun y ↦ ((φ y).trans (ψ y).symm : G →L[ℝ] G)) y₀ := by
  exact contMDiffAt_clm_apply.2 fun v ↦ by
    simpa using (hφ v).inverse_frame_apply (Φ := fun y ↦ (ψ y : G →L[ℝ] E (f y))) hψ
      ContinuousLinearMap.isInvertible_equiv

omit [FiniteDimensional ℝ EY] [IsManifold IY ∞ Y] [T2Space Y] [SigmaCompactSpace Y]
  [VectorBundle ℝ F E] [ContMDiffVectorBundle n F E IB] [FiniteDimensional ℝ G] in
/-- **Extending a frame from an open subset.** A `C^n` frame `χ` of `E` along `f` over an open
subset `U` of `Y`, regarded as a manifold, is the restriction to `U` of a frame along `f` which is
`C^n` over `U`; off `U` it takes the values of any given frame `φ₀`. -/
theorem exists_contMDiffOn_frame_extension (φ₀ : ∀ y, G ≃L[ℝ] E (f y))
    {U : TopologicalSpace.Opens Y} {χ : ∀ y : U, G ≃L[ℝ] E (f y)}
    (hχ : ContMDiff (IY.prod 𝓘(ℝ, G)) (IB.prod 𝓘(ℝ, F)) n
      fun q : U × G ↦ TotalSpace.mk' F (f q.1) (χ q.1 q.2)) :
    ∃ φ : ∀ y, G ≃L[ℝ] E (f y),
      ContMDiffOn (IY.prod 𝓘(ℝ, G)) (IB.prod 𝓘(ℝ, F)) n
        (fun q : Y × G ↦ TotalSpace.mk' F (f q.1) (φ q.1 q.2)) ((U : Set Y) ×ˢ univ) ∧
      (∀ y : U, φ y = χ y) ∧ ∀ y ∉ U, φ y = φ₀ y := by
  classical
  let φ (y : Y) : G ≃L[ℝ] E (f y) := if hy : y ∈ U then χ ⟨y, hy⟩ else φ₀ y
  have hφ {y : Y} (hy : y ∈ U) : φ y = χ ⟨y, hy⟩ := dite_eq_left hy
  refine ⟨φ, ?_, fun y ↦ hφ y.property, fun y hy ↦ dite_eq_right hy⟩
  rintro ⟨y, v⟩ ⟨hy, -⟩
  -- Near `y`, `φ` is `χ` read through the inverse `s` of the inclusion of `U`, which is `C^n`.
  let Φ := PartialDiffeomorph.subtypeVal IY n U ⟨⟨y, hy⟩⟩
  have hs : ContMDiffAt IY IY n Φ.toPartialEquiv.symm y :=
    Φ.contMDiffOn_invFun.contMDiffAt (by
      rw [PartialDiffeomorph.subtypeVal_target]
      exact U.isOpen.mem_nhds hy)
  refine ContMDiffAt.contMDiffWithinAt (((hχ (Φ.toPartialEquiv.symm y, v)).comp (y, v)
    ((hs.comp (y, v) contMDiffAt_fst).prodMk contMDiffAt_snd)).congr_of_eventuallyEq ?_)
  filter_upwards [(U.isOpen.prod isOpen_univ).mem_nhds
    (⟨hy, mem_univ v⟩ : (y, v) ∈ (U : Set Y) ×ˢ univ)] with p hp
  simp only [Function.comp_apply, hφ hp.1]
  exact congrArg (fun y : U ↦ TotalSpace.mk' F (f y) (χ y p.2))
    (PartialDiffeomorph.subtypeVal_symm_apply U _ hp.1).symm

omit [FiniteDimensional ℝ EY] [IsManifold IY ∞ Y] [T2Space Y] [SigmaCompactSpace Y]
  [VectorBundle ℝ F E] [FiniteDimensional ℝ G] in
/-- **Frames along a map read from a family of linear maps.** Let `Θ p b : G → E b` be linear maps
over a subset `W` of `P × B`, `C^n` into the total space of `E`. Let `a : Y → P` and `f` be `C^n` on
a set `S`, with `(a y, f y) ∈ W` and `Θ (a y) (f y)` invertible for `y ∈ S`. Then there is a frame
`ψ` of `E` along `f` which over `S` is `Θ (a y) (f y)` and `C^n` into the total space; off `S` it
takes the values of any given frame `φ₀`. -/
theorem exists_contMDiffOn_frame_eq_of_isInvertible {n : WithTop ℕ∞}
    {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
    {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
    (φ₀ : ∀ y, G ≃L[ℝ] E (f y)) {W : Set (P × B)} {Θ : P → ∀ b, G →L[ℝ] E b}
    (hΘ : ContMDiffOn ((IP.prod IB).prod 𝓘(ℝ, G)) (IB.prod 𝓘(ℝ, F)) n
      (fun q : (P × B) × G ↦ TotalSpace.mk' F q.1.2 (Θ q.1.1 q.1.2 q.2)) (W ×ˢ univ))
    {a : Y → P} {S : Set Y} (ha : ContMDiffOn IY IP n a S) (hf : ContMDiffOn IY IB n f S)
    (hW : ∀ y ∈ S, (a y, f y) ∈ W) (hΘi : ∀ y ∈ S, (Θ (a y) (f y)).IsInvertible) :
    ∃ ψ : ∀ y, G ≃L[ℝ] E (f y),
      ContMDiffOn (IY.prod 𝓘(ℝ, G)) (IB.prod 𝓘(ℝ, F)) n
        (fun q : Y × G ↦ TotalSpace.mk' F (f q.1) (ψ q.1 q.2)) (S ×ˢ univ) ∧
      ∀ y ∈ S, ∀ v, ψ y v = Θ (a y) (f y) v := by
  classical
  let ψ (y : Y) : G ≃L[ℝ] E (f y) :=
    if h : (Θ (a y) (f y)).IsInvertible then h.toContinuousLinearEquiv else φ₀ y
  have hψ (y : Y) (hy : y ∈ S) (v : G) : ψ y v = Θ (a y) (f y) v := by
    simp only [ψ, hΘi y hy, ↓reduceDIte,
      ContinuousLinearMap.IsInvertible.toContinuousLinearEquiv_apply]
  have hc : ContMDiffOn (IY.prod 𝓘(ℝ, G)) ((IP.prod IB).prod 𝓘(ℝ, G)) n
      (fun q : Y × G ↦ ((a q.1, f q.1), q.2)) (S ×ˢ univ) :=
    ((ha.comp (contMDiffOn_fst (s := S ×ˢ univ)) fun _ hq ↦ hq.1).prodMk
      (hf.comp (contMDiffOn_fst (s := S ×ˢ univ)) fun _ hq ↦ hq.1)).prodMk contMDiffOn_snd
  refine ⟨ψ, (hΘ.comp hc fun q hq ↦ ⟨hW q.1 hq.1, mem_univ _⟩).congr fun q hq ↦ ?_, hψ⟩
  simp only [comp_apply, hψ q.1 hq.1]

omit [FiniteDimensional ℝ EY] [IsManifold IY ∞ Y] [T2Space Y] [SigmaCompactSpace Y] in
/-- **The local frames of the proof.** Near every point `y₀`, the frame `φ₀ y₀` read in the
trivialization `e` of `E` at `f y₀` gives the frame `y ↦ e.symm (f y) ∘ C`, `C^n` over the base set
and within `δ` of `φ₀` near `y₀`. -/
private theorem exists_mem_nhds_contMDiffOn_frame (hf : ContMDiff IY IB n f)
    {φ₀ : ∀ y, G ≃L[ℝ] E (f y)}
    (hφ₀ : Continuous fun q : Y × G ↦ TotalSpace.mk' F (f q.1) (φ₀ q.1 q.2))
    {δ : ℝ} (hδ : 0 < δ) (y₀ : Y) :
    ∃ W ∈ 𝓝 y₀, ∃ A : ∀ y, G →L[ℝ] E (f y),
      ContMDiffOn (IY.prod 𝓘(ℝ, G)) (IB.prod 𝓘(ℝ, F)) n
        (fun q : Y × G ↦ TotalSpace.mk' F (f q.1) (A q.1 q.2)) (W ×ˢ univ) ∧
      ∀ y ∈ W, ‖((φ₀ y).symm : E (f y) →L[ℝ] G) ∘L A y - 1‖ < δ := by
  set e := trivializationAt F E (f y₀)
  have hy₀ : f y₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' (f y₀)
  -- The reading of `φ₀ y₀` in `e`.
  let C : G ≃L[ℝ] F := (φ₀ y₀).trans (e.continuousLinearEquivAt ℝ (f y₀) hy₀)
  let A : ∀ y, G →L[ℝ] E (f y) := fun y ↦ (e.symmL ℝ (f y)).comp (C : G →L[ℝ] F)
  -- The reading `R y` of `φ₀ y` in `e`, and its comparison `K y` with the reading at `y₀`.
  let R : Y → G →L[ℝ] F := fun y ↦ (e.continuousLinearMapAt ℝ (f y)).comp (φ₀ y : G →L[ℝ] _)
  let K : Y → G →L[ℝ] G := fun y ↦ (C.symm : F →L[ℝ] G).comp (R y)
  have hR : ContinuousAt R y₀ := by
    refine continuousAt_clm_apply.2 fun v ↦ ?_
    have h := Manifold.continuousAt_sectionCoord ℝ (fun q : Y × G ↦ f q.1)
      (fun q ↦ φ₀ q.1 q.2) (x := f y₀) (t := (y₀, v)) hφ₀.continuousAt hy₀
    simpa [R, Function.comp_def] using h.comp (x := y₀) (Continuous.prodMk_left v).continuousAt
  have hRC : R y₀ = (C : G →L[ℝ] F) := by
    ext v
    simp [R, C, e.continuousLinearMapAt_apply_of_mem ℝ hy₀,
      Trivialization.continuousLinearEquivAt_apply]
  have hK₀ : K y₀ = 1 := by
    ext v
    simp [K, hRC]
  -- `y ↦ (K y)⁻¹` is continuous at `y₀`, where it is `1`.
  have hinv : Tendsto (fun y ↦ Ring.inverse (K y)) (𝓝 y₀) (𝓝 1) := by
    have hKc : ContinuousAt K y₀ := (continuous_const.clm_comp continuous_id).continuousAt.comp hR
    have h := (hKc.ringInverse (by rw [hK₀]; exact isUnit_one)).tendsto
    rwa [hK₀, Ring.inverse_one] at h
  -- Over the base set, `(K y)⁻¹` is the comparison of the local frame with `φ₀`.
  have hKA {y : Y} (hy : f y ∈ e.baseSet) :
      Ring.inverse (K y) = ((φ₀ y).symm : E (f y) →L[ℝ] G) ∘L A y := by
    let u : (G →L[ℝ] G)ˣ :=
      { val := K y
        inv := ((φ₀ y).symm : E (f y) →L[ℝ] G) ∘L A y
        val_inv := by
          ext v
          simp [K, R, A, e.continuousLinearMapAt_symmL hy]
        inv_val := by
          ext v
          rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def]
          dsimp only [K, R, A]
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
            ContinuousLinearEquiv.apply_symm_apply, e.symmL_continuousLinearMapAt hy,
            ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearMap.id_apply] }
    exact Ring.inverse_unit u
  refine ⟨f ⁻¹' e.baseSet ∩ {y | ‖Ring.inverse (K y) - 1‖ < δ},
    inter_mem (hf.continuous.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hy₀))
      ((hinv.sub_const 1).norm.eventually (gt_mem_nhds (by simpa using hδ))), A,
    e.contMDiffOn_symmL_comp (hf.comp contMDiff_fst).contMDiffOn
      ((C : G →L[ℝ] F).contDiff.contMDiff.comp contMDiff_snd).contMDiffOn fun q hq ↦ hq.1.1,
    fun y hy ↦ by rw [← hKA hy.1]; exact hy.2⟩

/-- **Smoothing a frame along a map.** Let `E` be a `C^n` vector bundle over `B`, `f : Y → B` a
`C^n` map from a σ-compact Hausdorff manifold with finite-dimensional model, and `G` a
finite-dimensional real normed space. Every frame `φ₀ y : G ≃ E (f y)` along `f` which is
continuous into the total space is within `ε` of a frame `φ` along `f` which is `C^n` into the
total space: `‖φ₀(y)⁻¹ ∘ φ(y) - 1‖ < ε` for every `y`. -/
theorem exists_contMDiff_frame_of_frame (hf : ContMDiff IY IB n f)
    {φ₀ : ∀ y, G ≃L[ℝ] E (f y)}
    (hφ₀ : Continuous fun q : Y × G ↦ TotalSpace.mk' F (f q.1) (φ₀ q.1 q.2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ∀ y, G ≃L[ℝ] E (f y),
      ContMDiff (IY.prod 𝓘(ℝ, G)) (IB.prod 𝓘(ℝ, F)) n
        (fun q : Y × G ↦ TotalSpace.mk' F (f q.1) (φ q.1 q.2)) ∧
      ∀ y, ‖((φ y).trans (φ₀ y).symm : G →L[ℝ] G) - 1‖ < ε := by
  -- The fibres of `E` are topological vector spaces, as the Hom bundle construction requires.
  have := VectorBundle.isTopologicalAddGroup ℝ F E
  have := VectorBundle.continuousSMul ℝ F E
  let g : C(Y, B) := ⟨f, hf.continuous⟩
  have := Bundle.Pullback.contMDiffVectorBundle (F := F) (E := E) (n := n) (f := g) hf
  -- A frame is a section of the Hom bundle from the trivial bundle with fibre `G` to `f *ᵖ E`, and
  -- `‖φ₀(y)⁻¹ ∘ A - 1‖ < δ` is a convex condition on its value `A` at `y`.
  set δ := min ε 1
  have hconv (y : Y) :
      Convex ℝ {A : G →L[ℝ] E (f y) | ‖((φ₀ y).symm : E (f y) →L[ℝ] G) ∘L A - 1‖ < δ} := by
    intro A hA A' hA' a b ha hb hab
    have h := convex_ball (1 : G →L[ℝ] G) δ (mem_ball_iff_norm.2 hA) (mem_ball_iff_norm.2 hA')
      ha hb hab
    rw [mem_ofPred_eq, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.comp_smul]
    exact mem_ball_iff_norm.1 h
  have hloc (y₀ : Y) : ∃ U ∈ 𝓝 y₀, ∃ A : ∀ y, Trivial Y G y →L[ℝ] ((g : Y → B) *ᵖ E) y,
      ContMDiffOn IY (IY.prod 𝓘(ℝ, G →L[ℝ] F)) n (fun y ↦ TotalSpace.mk' (G →L[ℝ] F) y (A y)) U ∧
      ∀ y ∈ U, ‖((φ₀ y).symm : E (f y) →L[ℝ] G) ∘L A y - 1‖ < δ := by
    obtain ⟨W, hW, A, hA, hAδ⟩ := exists_mem_nhds_contMDiffOn_frame hf hφ₀ (lt_min hε one_pos) y₀
    refine ⟨interior W, interior_mem_nhds.2 hW, A, fun y hy ↦ ?_,
      fun y hy ↦ hAδ y (interior_subset hy)⟩
    refine ((Bundle.Pullback.contMDiffAt_hom_trivial_section_iff g (hf y) A).2 fun v ↦
      hA.contMDiffAt ?_).contMDiffWithinAt
    exact prod_mem_nhds (mem_of_superset (isOpen_interior.mem_nhds hy) interior_subset) univ_mem
  obtain ⟨A, hA⟩ := exists_contMDiffSection_forall_mem_convex_of_local IY
    (fun y ↦ Trivial Y G y →L[ℝ] ((g : Y → B) *ᵖ E) y) _ hconv hloc
  obtain ⟨φ, hφ, hφA⟩ := exists_frame_apply_eq_of_norm_sub_one_lt (φ₀ := φ₀)
    (T := fun y ↦ ((φ₀ y).symm : E (f y) →L[ℝ] G) ∘L A y)
    fun y ↦ lt_of_lt_of_le (hA y) (min_le_right _ _)
  refine ⟨φ, fun q ↦ ?_, fun y ↦ by rw [hφA y]; exact lt_of_lt_of_le (hA y) (min_le_left _ _)⟩
  have h := (Bundle.Pullback.contMDiff_hom_trivial_section_iff g hf A).1 A.contMDiff q
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ congrArg (TotalSpace.mk' F (f p.1))
    ((hφ p.1 p.2).trans ((φ₀ p.1).apply_symm_apply (A p.1 p.2))))

omit [FiniteDimensional ℝ EY] [IsManifold IY ∞ Y] [T2Space Y] [SigmaCompactSpace Y]
  [FiniteDimensional ℝ G] in
/-- A convex combination of the identity with an endomorphism within `ε` of it is within `ε` of
it. -/
private theorem norm_smul_one_add_smul_sub_one_lt {T : G →L[ℝ] G} {ε : ℝ} (hε : 0 < ε)
    (hT : ‖T - 1‖ < ε) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : ‖c • 1 + (1 - c) • T - 1‖ < ε := by
  have h := convex_ball (1 : G →L[ℝ] G) ε (Metric.mem_ball_self hε) (mem_ball_iff_norm.2 hT)
    hc.1 (sub_nonneg.2 hc.2) (add_sub_cancel c 1)
  exact mem_ball_iff_norm.1 h

/-- **Smoothing a frame along a map, relative to a closed set.** Under the hypotheses of
`TauCeti.exists_contMDiff_frame_of_frame`, suppose moreover that the frame `φ₀` is `C^n` into the
total space over an open set `U` containing a closed set `S`. Then the `C^n` frame `φ` within `ε`
of `φ₀` can be chosen equal to `φ₀` on a neighbourhood of `S`. -/
theorem exists_contMDiff_frame_eventuallyEq_of_frame (hf : ContMDiff IY IB n f)
    {φ₀ : ∀ y, G ≃L[ℝ] E (f y)}
    (hφ₀ : Continuous fun q : Y × G ↦ TotalSpace.mk' F (f q.1) (φ₀ q.1 q.2))
    {U S : Set Y} (hU : IsOpen U) (hS : IsClosed S) (hSU : S ⊆ U)
    (hφ₀U : ContMDiffOn (IY.prod 𝓘(ℝ, G)) (IB.prod 𝓘(ℝ, F)) n
      (fun q : Y × G ↦ TotalSpace.mk' F (f q.1) (φ₀ q.1 q.2)) (U ×ˢ univ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ∀ y, G ≃L[ℝ] E (f y),
      ContMDiff (IY.prod 𝓘(ℝ, G)) (IB.prod 𝓘(ℝ, F)) n
        (fun q : Y × G ↦ TotalSpace.mk' F (f q.1) (φ q.1 q.2)) ∧
      (∀ y, ‖((φ y).trans (φ₀ y).symm : G →L[ℝ] G) - 1‖ < ε) ∧
      ∀ᶠ y in 𝓝ˢ S, φ y = φ₀ y := by
  have : LocallyCompactSpace HY := IY.locallyCompactSpace
  have : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace HY Y
  set δ := min ε 1
  have hδ : 0 < δ := lt_min hε one_pos
  obtain ⟨φ₁, hφ₁, hφ₁δ⟩ := exists_contMDiff_frame_of_frame hf hφ₀ hδ
  -- A cutoff `χ`, equal to one near `S`, with support in `U`.
  obtain ⟨V, hV, hSV, hVU⟩ := normal_exists_closure_subset hS hU hSU
  obtain ⟨χ, hχS, hχV, hχ01⟩ := exists_contMDiffMap_one_nhds_of_subset_interior IY (n := n) hS
    (hSV.trans (hV.subset_interior_iff.2 subset_closure))
  have hχU : tsupport χ ⊆ U :=
    (closure_minimal (fun y hy ↦ by_contra fun h ↦ (mem_support.1 hy) (hχV y h))
      isClosed_closure).trans hVU
  -- The interpolated comparison with `φ₀` is within `δ` of the identity.
  have hT (y : Y) := norm_smul_one_add_smul_sub_one_lt hδ (hφ₁δ y) (hχ01 y)
  obtain ⟨φ, hφ, hφT⟩ := exists_frame_apply_eq_of_norm_sub_one_lt (φ₀ := φ₀) fun y ↦
    (hT y).trans_le (min_le_right _ _)
  have happly (y : Y) (v : G) : φ y v = χ y • φ₀ y v + (1 - χ y) • φ₁ y v := by
    simp [hφ, map_add, map_smul]
  refine ⟨φ, fun q ↦ ?_, fun y ↦ by rw [hφT y]; exact (hT y).trans_le (min_le_left _ _), ?_⟩
  · simp_rw [happly]
    by_cases hq : q.1 ∈ U
    · -- Over `U` both terms are `C^n`.
      have hq' : U ×ˢ (univ : Set G) ∈ 𝓝 q := prod_mem_nhds (hU.mem_nhds hq) univ_mem
      have hχq : ContMDiffAt (IY.prod 𝓘(ℝ, G)) 𝓘(ℝ) n (fun p : Y × G ↦ χ p.1) q :=
        (χ.contMDiff.comp contMDiff_fst).contMDiffAt
      have h1χq : ContMDiffAt (IY.prod 𝓘(ℝ, G)) 𝓘(ℝ) n (fun p : Y × G ↦ 1 - χ p.1) q :=
        contMDiffAt_const.sub hχq
      exact (hχq.smul_totalSpace (hφ₀U.contMDiffAt hq')).add_sectionAlong
        (h1χq.smul_totalSpace (hφ₁ q))
    · -- Off the support of `χ` the frame is `φ₁`.
      refine (hφ₁ q).congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
        ((isClosed_tsupport χ).isOpen_compl.mem_nhds fun h ↦ hq (hχU h))] with p hp
      rw [mem_preimage, mem_compl_iff, notMem_tsupport_iff_eventuallyEq] at hp
      simp [hp.self_of_nhds]
  · filter_upwards [hχS] with y hy
    ext v
    simp [happly, hy]

end TauCeti
