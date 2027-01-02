/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Topology.VectorBundle.Pullback

/-!
# Families of linear maps along a map of the bases

Let `E₁ → B` and `E₂ → B'` be vector bundles, `f : B → B'` a map, and `ϕ x : E₁ x →L[𝕜] E₂ (f x)` a
family of linear maps along `f`, for instance the differentials of a map between manifolds. When
the model fibre of `E₁` is finite-dimensional, the regularity of the map of total spaces
`(x, v) ↦ (f x, ϕ x v)` gives that of the coordinate expressions
`ContinuousLinearMap.inCoordinates` of `ϕ`, as functions with values in the normed space of
operators between the model fibres
(`TauCeti.contMDiffAt_inCoordinates_of_forall_contMDiffAt`).

More generally, for maps `g : Q → B` and `h : Q → B'` and a family `A q : E₁ (g q) →L[𝕜] E₂ (h q)`,
the regularity of these coordinate expressions can be tested on sections of `E₁`
(`TauCeti.contMDiffAt_inCoordinates_of_forall_section`); the other results at a point follow.

The case `f = id` is covered by `TauCeti.contMDiffAt_hom_bundle_iff`, in terms of the bundle of
linear maps.

A family `A y : V (f y) →L[ℝ] W (f y)` of linear maps between the fibres of two bundles over the
target of `f : P → M` is `C^n` as a map into the total space of `Hom(V, W)` as soon as it sends
smooth sections of `V` along `f` to `C^n` sections of `W` along `f`
(`TauCeti.Manifold.contMDiffOn_hom_along_of_forall_contMDiff`). When `f` is the projection of the
total space of a bundle over `M`, this applies to linear maps between fibres over `M` that depend on
a point of the total space. At a single point it is enough to test on sections of `V` over the
target of `f` (`TauCeti.contMDiffAt_hom_along_of_forall_contMDiffAt`).
-/

public section

open Bundle Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EB' : Type*} [NormedAddCommGroup EB'] [NormedSpace 𝕜 EB'] {HB' : Type*} [TopologicalSpace HB']
  {IB' : ModelWithCorners 𝕜 EB' HB'} {B' : Type*} [TopologicalSpace B'] [ChartedSpace HB' B']
  {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {E₁ : B → Type*} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
  [∀ x, TopologicalSpace (E₁ x)] [TopologicalSpace (TotalSpace F₁ E₁)]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  {E₂ : B' → Type*} [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
  [∀ x, TopologicalSpace (E₂ x)] [TopologicalSpace (TotalSpace F₂ E₂)]
  [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]

/-- **Coordinates of a family of linear maps, tested on sections.** Let `g : Q → B` be continuous at
`q₀`, `h : Q → B'` a map and `A q : E₁ (g q) →L[𝕜] E₂ (h q)` a family of linear maps, where the
fibres of `E₁` are finite-dimensional. If `q ↦ A q (s (g q))` is `C^n` at `q₀` for every section `s`
of `E₁` which is `C^n` at `g q₀`, then the coordinate expression of `A` in the preferred
trivializations at `x₀` and `y₀` is `C^n` at `q₀`, for the operator norm, as soon as these
trivializations are defined at `g q₀` and `h q₀`. The manifold `Q` may be infinite-dimensional. -/
theorem contMDiffAt_inCoordinates_of_forall_section [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F₁]
    [ContMDiffVectorBundle n F₁ E₁ IB] [ContMDiffVectorBundle n F₂ E₂ IB']
    {EQ : Type*} [NormedAddCommGroup EQ] [NormedSpace 𝕜 EQ] {HQ : Type*} [TopologicalSpace HQ]
    {IQ : ModelWithCorners 𝕜 EQ HQ} {Q : Type*} [TopologicalSpace Q] [ChartedSpace HQ Q]
    {g : Q → B} {h : Q → B'} {A : ∀ q, E₁ (g q) →L[𝕜] E₂ (h q)} {q₀ : Q} {x₀ : B} {y₀ : B'}
    (hg : ContinuousAt g q₀) (hx : g q₀ ∈ (trivializationAt F₁ E₁ x₀).baseSet)
    (hy : h q₀ ∈ (trivializationAt F₂ E₂ y₀).baseSet)
    (hA : ∀ s : Π x, E₁ x,
      ContMDiffAt IB (IB.prod 𝓘(𝕜, F₁)) n (fun x ↦ TotalSpace.mk' F₁ x (s x)) (g q₀) →
        ContMDiffAt IQ (IB'.prod 𝓘(𝕜, F₂)) n
          (fun q ↦ TotalSpace.mk' F₂ (h q) (A q (s (g q)))) q₀) :
    ContMDiffAt IQ 𝓘(𝕜, F₁ →L[𝕜] F₂) n
      (fun q ↦ ContinuousLinearMap.inCoordinates F₁ E₁ F₂ E₂ x₀ (g q) y₀ (h q) (A q)) q₀ := by
  refine contMDiffAt_clm_apply.2 fun v ↦ ?_
  let e₁ := trivializationAt F₁ E₁ x₀
  let e₂ := trivializationAt F₂ E₂ y₀
  -- The section `x ↦ e₁.symm x v` is `C^n` near `g q₀`: read in `e₁`, it is constant.
  have hs := hA (fun x ↦ e₁.symm x v)
    ((Manifold.contMDiffOn_symm_baseSet (e := e₁) v).contMDiffAt (e₁.open_baseSet.mem_nhds hx))
  have hbase : ContMDiffAt IQ IB' n h q₀ := (contMDiff_proj E₂ _).comp q₀ hs
  -- Read the image of this section in `e₂`.
  refine ((e₂.contMDiffAt_iff (f := fun q ↦ TotalSpace.mk' F₂ (h q) (A q (e₁.symm (g q) v)))
    (e₂.mem_source.2 hy)).1 hs).2.congr_of_eventuallyEq ?_
  filter_upwards [hg (e₁.open_baseSet.mem_nhds hx),
    hbase.continuousAt (e₂.open_baseSet.mem_nhds hy)] with q hq₁ hq₂
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  rw [e₁.symmL_apply hq₁, Trivialization.continuousLinearMapAt_apply_of_mem 𝕜 _ hq₂]

/-- **Coordinates of a family of linear maps along a map.** Let `ϕ x : E₁ x →L[𝕜] E₂ (f x)`. If
the induced map of total spaces `(x, v) ↦ (f x, ϕ x v)` is `C^n` at every point over `x`, then the
coordinate expression of `ϕ` in the preferred trivializations at `x₀` and `y₀` is `C^n` at `x`, for
the operator norm, as soon as these trivializations are defined at `x` and `f x`. -/
theorem contMDiffAt_inCoordinates_of_forall_contMDiffAt [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F₁]
    [ContMDiffVectorBundle n F₁ E₁ IB] [ContMDiffVectorBundle n F₂ E₂ IB']
    {f : B → B'} {ϕ : ∀ x, E₁ x →L[𝕜] E₂ (f x)} {x₀ x : B} {y₀ : B'}
    (hx : x ∈ (trivializationAt F₁ E₁ x₀).baseSet) (hy : f x ∈ (trivializationAt F₂ E₂ y₀).baseSet)
    (hϕ : ∀ v : E₁ x, ContMDiffAt (IB.prod 𝓘(𝕜, F₁)) (IB'.prod 𝓘(𝕜, F₂)) n
      (fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ (f p.proj) (ϕ p.proj p.snd)) ⟨x, v⟩) :
    ContMDiffAt IB 𝓘(𝕜, F₁ →L[𝕜] F₂) n
      (fun y ↦ ContinuousLinearMap.inCoordinates F₁ E₁ F₂ E₂ x₀ y y₀ (f y) (ϕ y)) x :=
  contMDiffAt_inCoordinates_of_forall_section continuousAt_id hx hy fun s hs ↦
    (hϕ (s x)).comp x hs

/-- **Testing a family of linear maps along a map on sections of the target, at a point.** Let
`f : B' → B` be a map and `A q : E₁ (f q) →L[𝕜] W (f q)` a family of linear maps, where the fibres
of `E₁` are finite-dimensional. Then `A` is `C^n` at `q₀`, as a map into the total space of
`Hom(E₁, W)`, as soon as `q ↦ A q (s (f q))` is `C^n` at `q₀` for every section `s` of `E₁` over
`B` which is `C^n` at `f q₀`. Testing on the zero section shows that `f` is then `C^n` at `q₀`.
Compared with `TauCeti.Manifold.contMDiffOn_hom_along_of_forall_contMDiff`
the test sections come from the base `B`, and `B'` may be an infinite-dimensional manifold. -/
theorem contMDiffAt_hom_along_of_forall_contMDiffAt [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F₁]
    {W : B → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)] [∀ x, TopologicalSpace (W x)]
    [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul 𝕜 (W x)]
    [TopologicalSpace (TotalSpace F₂ W)] [FiberBundle F₂ W] [VectorBundle 𝕜 F₂ W]
    [ContMDiffVectorBundle n F₁ E₁ IB] [ContMDiffVectorBundle n F₂ W IB]
    {f : B' → B} {q₀ : B'} {A : Π q, E₁ (f q) →L[𝕜] W (f q)}
    (hA : ∀ s : Π x, E₁ x,
      ContMDiffAt IB (IB.prod 𝓘(𝕜, F₁)) n (fun x ↦ TotalSpace.mk' F₁ x (s x)) (f q₀) →
        ContMDiffAt IB' (IB.prod 𝓘(𝕜, F₂)) n
          (fun q ↦ TotalSpace.mk' F₂ (f q) (A q (s (f q)))) q₀) :
    ContMDiffAt IB' (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun q ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun x ↦ E₁ x →L[𝕜] W x) (f q) (A q)) q₀ := by
  have hf : ContMDiffAt IB' IB n f q₀ :=
    (contMDiff_proj W _).comp q₀ (hA (fun _ ↦ 0) (contMDiff_zeroSection 𝕜 E₁ _))
  exact (contMDiffAt_hom_bundle _).2 ⟨hf, contMDiffAt_inCoordinates_of_forall_section
    hf.continuousAt (FiberBundle.mem_baseSet_trivializationAt F₁ E₁ _)
    (FiberBundle.mem_baseSet_trivializationAt F₂ W _) hA⟩

namespace Manifold

variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [T2Space P] [IsManifold IP ∞ P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W]

/-- **Testing a family of linear maps along a map on sections.** Let `f : P → M` be a `C^m` map and
`A y : V (f y) →L[ℝ] W (f y)` a family of linear maps, where the fibres of `V` are
finite-dimensional. Then `A` is `C^n` on a set `u`, as a map into the total space of `Hom(V, W)`, as
soon as `y ↦ A y (s y)` is `C^n` there for every globally `C^m` section `s` of `V` along `f`, for
`n ≤ m ≤ ∞`. This is `contMDiffOn_hom_of_forall_contMDiff` for the pullback bundles along `f`. -/
theorem contMDiffOn_hom_along_of_forall_contMDiff {n m : ℕ∞ω} (hn : n ≤ m) (hm : m ≤ ∞)
    [ContMDiffVectorBundle m F V I] [ContMDiffVectorBundle n G W I] {f : P → M}
    (hf : ContMDiff IP I m f) {u : Set P} {A : Π y : P, V (f y) →L[ℝ] W (f y)}
    (hA : ∀ s : Π y : P, V (f y),
      ContMDiff IP (I.prod 𝓘(ℝ, F)) m (fun y ↦ TotalSpace.mk' F (f y) (s y)) →
        ContMDiffOn IP (I.prod 𝓘(ℝ, G)) n (fun y ↦ TotalSpace.mk' G (f y) (A y (s y))) u) :
    ContMDiffOn IP (I.prod 𝓘(ℝ, F →L[ℝ] G)) n
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) (f y) (A y)) u := by
  let g : C(P, M) := ⟨f, hf.continuous⟩
  have hg : ContMDiff IP I m g := hf
  have : ContMDiffVectorBundle m F ((g : P → M) *ᵖ V) IP :=
    Bundle.Pullback.contMDiffVectorBundle hg
  have : ContMDiffVectorBundle n G ((g : P → M) *ᵖ W) IP :=
    Bundle.Pullback.contMDiffVectorBundle (hg.of_le hn)
  have h := contMDiffOn_hom_of_forall_contMDiff (I := IP) (V := (g : P → M) *ᵖ V)
    (W := (g : P → M) *ᵖ W) (u := u) (A := A) hn hm fun s hs y hy ↦
      (Bundle.Pullback.contMDiffWithinAt_iff g (hg.of_le hn y)).2 ⟨contMDiffWithinAt_id,
        hA s ((Bundle.Pullback.contMDiff_mk_iff g hg).1 hs) y hy⟩
  exact fun y hy ↦ (contMDiffWithinAt_hom_bundle _).2 ⟨(hf.of_le hn y).contMDiffWithinAt,
    ((contMDiffWithinAt_hom_bundle _).1 (h y hy)).2.congr
      (fun z _ ↦ (ContinuousLinearMap.inCoordinates_pullback g g y z y z (A z)).symm)
        (ContinuousLinearMap.inCoordinates_pullback g g y y y y (A y)).symm⟩

end Manifold

end TauCeti
