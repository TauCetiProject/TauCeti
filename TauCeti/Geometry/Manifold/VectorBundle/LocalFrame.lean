/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.VectorBundle.FrameTrivialization
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Local frames: duality with the coefficient functionals, and testing hom-bundle sections

Let `e` be an atlas trivialization of a smooth vector bundle `V → M` and `b` a basis of its model
fibre. Over `e.baseSet`, the functionals `e.localFrameCoeff I b` are dual to the frame
`e.localFrame b`. Applying `IsLocalFrameOn.trace_eq_sum_coeff` to this frame expresses the trace
of a fibre endomorphism as the sum of its diagonal coefficients.

This file then uses a local frame of the *source* bundle to test smoothness of a section of a
bundle of continuous linear maps: such a section is `C^n` on a subset of the two base sets as soon
as its evaluations on the frame sections are. Read through a trivialization, a continuous linear
map out of a finite-dimensional space is recovered from its values on a basis by
`T = ∑ j, (b.coord j).smulRight (T (b j))`, and each summand depends continuously linearly on
`T (b j)`. This is the criterion through which a covariant derivative is proved to be `C^n`:
`ContMDiffCovariantDerivativeOn` asks for smoothness of the hom-bundle section `∇σ`, while the
constructions of connections produce smoothness of the vector fields `∇_X σ` one direction `X` at
a time. Applied twice, the same criterion tests a section of the bundle of bilinear maps into any
normed space on pairs of frame vectors, as for a fibre metric or a fibrewise symplectic form.

## Main results

* `TauCeti.Manifold.localFrameCoeff_localFrame`, `TauCeti.Manifold.localFrameCoeff_basisAt`, and
  `TauCeti.Manifold.trace_eq_sum_localFrameCoeff`: duality and trace identities for a
  trivialization frame `e.localFrame b`.
* `TauCeti.Manifold.basisAt_apply`, `TauCeti.Manifold.symmL_basis_eq_localFrame`, and
  `TauCeti.Manifold.continuousLinearMapAt_localFrame`: a trivialization transports basis vectors
  to its local frame and reads those frame vectors back as basis vectors.
* `Module.Basis.eq_sum_repr_continuousLinearMapAt_smul_localFrame`: a fibre vector is the sum of
  the local-frame vectors weighted by the coordinates of its reading in `e`.
* `Bundle.Trivialization.span_range_localFrame_map`: the image of a local frame under a linear
  map spans the range of that map at every point of the base set.
* `Bundle.Trivialization.contMDiffOn_localFrame_baseSet_of_basis`: a local frame formed over
  another scalar field is still `C^n` on the base set for the given smooth bundle structure.
* `TauCeti.Manifold.coordChangeL_toMatrix`: a trivialization coordinate change has the
  change-of-basis matrix between the corresponding local frames.
* `TauCeti.Manifold.contMDiffOn_hom_of_localFrame`: a section of the bundle of continuous linear
  maps, possibly along a base map, is `C^n` once its evaluations on a local frame of the source
  bundle are.
* `TauCeti.Manifold.contMDiffOn_bilinear_of_localFrame`: a field of bilinear maps into a normed
  space, possibly along a base map, is `C^n` once its evaluations on pairs of local-frame vectors
  are.
* `Bundle.Trivialization.exists_contMDiff_eventuallyEq_localFrame`: near a point of its base set,
  the local frame of a `C^n` trivialization agrees uniformly with a family of globally `C^n`
  sections.
* `Bundle.Trivialization.contMDiff_mul_localFrameCoeff`: the local-frame coefficients of a `C^n`
  section, multiplied by a `C^n` function supported in the base set, are globally `C^n`.
* `IsLocalFrameOn.of_linearEquiv`: `C^n` sections whose values at each point are the images of a
  fixed basis under a linear equivalence with the fibre form a `C^n` local frame.
-/

public section

open Bundle Module Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {x : M} {ι : Type*} (b : Basis ι 𝕜 F)
  {e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)} [MemTrivializationAtlas e]

section

variable [ContMDiffVectorBundle 1 F V I]

/-- A local frame is dual to its own coefficient functionals. -/
theorem localFrameCoeff_localFrame [DecidableEq ι] (hx : x ∈ e.baseSet) (i j : ι) :
    e.localFrameCoeff I b i x (e.localFrame b j x) = if i = j then 1 else 0 := by
  have hcoeff : e.localFrameCoeff I b = (e.isLocalFrameOn_localFrame_baseSet I 1 b).coeff := rfl
  rw [hcoeff, IsLocalFrameOn.coeff_apply_self _ hx]
  simp [eq_comm]

/-- A local frame is dual to its own coefficient functionals on the basis sections at `x`. -/
@[simp]
theorem localFrameCoeff_basisAt [DecidableEq ι] (hx : x ∈ e.baseSet) (i j : ι) :
    e.localFrameCoeff I b i x (e.basisAt b hx j) = if i = j then 1 else 0 := by
  rw [← e.localFrame_apply_of_mem_baseSet b hx, localFrameCoeff_localFrame b hx]

variable (I) in
/-- Over the base set of a trivialization, the trace of a fibre endomorphism is the sum of its
diagonal coefficients in the local frame. -/
theorem trace_eq_sum_localFrameCoeff [Fintype ι] (hx : x ∈ e.baseSet) (B : V x →ₗ[𝕜] V x) :
    LinearMap.trace 𝕜 (V x) B = ∑ i, e.localFrameCoeff I b i x (B (e.localFrame b i x)) :=
  (e.isLocalFrameOn_localFrame_baseSet I 1 b).trace_eq_sum_coeff hx B

end

/-- Over the base set of a trivialization, the image of its local frame under a linear map
spans the range of that map. No regularity or injectivity of the map is required. -/
theorem _root_.Bundle.Trivialization.span_range_localFrame_map
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)) [MemTrivializationAtlas e]
    (b : Basis ι 𝕜 F) {W : Type*} [AddCommMonoid W] [Module 𝕜 W]
    (A : V x →ₗ[𝕜] W) (hx : x ∈ e.baseSet) :
    Submodule.span 𝕜 (Set.range (fun i ↦ A (e.localFrame b i x))) = A.range := by
  simp_rw [e.localFrame_apply_of_mem_baseSet b hx]
  rw [Set.range_comp', ← Submodule.map_span, (e.basisAt b hx).span_eq, Submodule.map_top]

/-- The basis of a fibre given by a trivialization is the continuous inverse of the
trivialization applied to the model-fibre basis. -/
theorem basisAt_apply (hx : x ∈ e.baseSet) (i : ι) : e.basisAt b hx i = e.symmL 𝕜 x (b i) := by
  rw [Bundle.Trivialization.basisAt, Module.Basis.map_apply,
    Bundle.Trivialization.linearEquivAt_symm_apply, e.symmL_apply hx]

/-- The continuous inverse of a trivialization transports a model-fibre basis vector to the
corresponding local-frame vector. Outside the base set both sides are zero. -/
theorem symmL_basis_eq_localFrame (i : ι) :
    e.symmL 𝕜 x (b i) = e.localFrame b i x := by
  by_cases hx : x ∈ e.baseSet
  · rw [e.localFrame_apply_of_mem_baseSet b hx, basisAt_apply]
  · rw [e.symmL_apply_of_notMem hx, e.localFrame_apply_of_notMem b hx]

/-- A trivialization reads a vector of its local frame as the corresponding model-fibre basis
vector. -/
theorem continuousLinearMapAt_localFrame (hx : x ∈ e.baseSet) (i : ι) :
    e.continuousLinearMapAt 𝕜 x (e.localFrame b i x) = b i := by
  rw [← symmL_basis_eq_localFrame b i, e.continuousLinearMapAt_symmL hx]

/-- A vector of the fibre over a point of the base set of a trivialization `e` is the sum of the
local-frame vectors weighted by the coordinates of its reading in `e`. -/
theorem _root_.Module.Basis.eq_sum_repr_continuousLinearMapAt_smul_localFrame [Fintype ι]
    (hx : x ∈ e.baseSet) (v : V x) :
    v = ∑ i, b.repr (e.continuousLinearMapAt 𝕜 x v) i • e.localFrame b i x := by
  simpa only [symmL_basis_eq_localFrame b] using (e.sum_repr_smul_symmL b hx v).symm

section OtherField

variable {𝕜' : Type*} [NontriviallyNormedField 𝕜'] [NormedSpace 𝕜' F]
  [∀ x, Module 𝕜' (V x)] [VectorBundle 𝕜' F V]

/-- A local frame formed using another scalar field is smooth for the given smooth bundle
structure: its vectors still have constant coordinates in the same trivialization. -/
theorem _root_.Bundle.Trivialization.contMDiffOn_localFrame_baseSet_of_basis
    {n : ℕ∞ω} [ContMDiffVectorBundle n F V I]
    (e : Trivialization F (π F V)) [MemTrivializationAtlas e] (b' : Basis ι 𝕜' F) (i : ι) :
    ContMDiffOn I (I.prod 𝓘(𝕜, F)) n (T% (e.localFrame b' i)) e.baseSet :=
  e.contMDiffOn_section_baseSet_iff.2 <| (contMDiffOn_const (c := b' i)).congr fun x hx ↦ by
    simp [hx, Bundle.Trivialization.basisAt]

end OtherField

/-- The matrix of a coordinate change between two vector-bundle trivializations is the
change-of-basis matrix between the corresponding local frames. -/
theorem coordChangeL_toMatrix [Fintype ι] [DecidableEq ι]
    {e' : Trivialization F (TotalSpace.proj : TotalSpace F V → M)} [MemTrivializationAtlas e']
    (hx : x ∈ e.baseSet) (hx' : x ∈ e'.baseSet) :
    LinearMap.toMatrix b b (e.coordChangeL 𝕜 e' x).toLinearMap =
      (e'.basisAt b hx').toMatrix (e.basisAt b hx) := by
  rw [LinearMap.toMatrix_eq_basisToMatrix, Bundle.Trivialization.basisAt,
    Module.Basis.toMatrix_map]
  congr 1
  funext i
  simp only [Function.comp_apply, LinearEquiv.symm_symm]
  exact congr_fun (Bundle.Trivialization.coe_coordChangeL e e' ⟨hx, hx'⟩) (b i)

/-! ### Testing a hom-bundle section on a local frame -/

section Hom

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {V' : M → Type*} [TopologicalSpace (TotalSpace F' V')]
  [∀ x, AddCommGroup (V' x)] [∀ x, Module 𝕜 (V' x)] [∀ x, TopologicalSpace (V' x)]
  [FiberBundle F' V'] [VectorBundle 𝕜 F' V']
  {e' : Trivialization F' (TotalSpace.proj : TotalSpace F' V' → M)} [MemTrivializationAtlas e']
  {n : ℕ∞ω}

variable [∀ x, IsTopologicalAddGroup (V' x)] [∀ x, ContinuousSMul 𝕜 (V' x)]
  [ContMDiffVectorBundle n F V I] [ContMDiffVectorBundle n F' V' I]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace 𝕜 EN]
  {HN : Type*} [TopologicalSpace HN] {J : ModelWithCorners 𝕜 EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

/-- **A hom-bundle section is tested on a local frame.** Let `A y : V (f y) →L V' (f y)` be
continuous linear maps between fibres over a `C^n` base map `f : N → M` which sends `u` into
`e.baseSet ∩ e'.baseSet`. Then `y ↦ A y` is `C^n` on `u` as soon as each of its evaluations
`A y (e.localFrame b j (f y))` on the local frame of the source bundle is. For `f = id` this tests
a section of the bundle of continuous linear maps from `V` to `V'`. -/
theorem contMDiffOn_hom_of_localFrame {f : N → M} {u : Set N} (hf : ContMDiffOn J I n f u)
    (hu : MapsTo f u (e.baseSet ∩ e'.baseSet)) {A : Π y : N, V (f y) →L[𝕜] V' (f y)}
    (hA : ∀ j : ι, ContMDiffOn J (I.prod 𝓘(𝕜, F')) n
      (fun y ↦ TotalSpace.mk' F' (f y) (A y (e.localFrame b j (f y)))) u) :
    ContMDiffOn J (I.prod 𝓘(𝕜, F →L[𝕜] F')) n
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] F') (E := fun x ↦ V x →L[𝕜] V' x) (f y) (A y)) u := by
  classical
  let := FiniteDimensional.fintypeBasisIndex b
  set eh := e.continuousLinearMap (RingHom.id 𝕜) e' with heh
  apply (eh.contMDiffOn_iff (fun y hy ↦ eh.mem_source.mpr (by simpa [heh] using hu hy))).2
  refine ⟨hf, ?_⟩
  -- The `j`-th coordinate of the trivialized section is the trivialized evaluation on the frame.
  have key {y : N} (hy : y ∈ u) (j : ι) :
      (eh ⟨f y, A y⟩).2 (b j) = (e' ⟨f y, A y (e.localFrame b j (f y))⟩).2 := by
    simp [heh, Bundle.Trivialization.continuousLinearMap_apply,
      symmL_basis_eq_localFrame b,
      Bundle.Trivialization.continuousLinearMapAt_apply_of_mem 𝕜 e' (hu hy).2]
  have hcoord (j : ι) : ContMDiffOn J 𝓘(𝕜, F') n (fun y ↦ (eh ⟨f y, A y⟩).2 (b j)) u := by
    refine ContMDiffOn.congr ?_ fun y hy ↦ key hy j
    exact ((e'.contMDiffOn_iff (fun y hy ↦ e'.mem_source.mpr (hu hy).2)).1 (hA j)).2
  have hsum : ContMDiffOn J 𝓘(𝕜, F →L[𝕜] F') n
      (fun y ↦ ∑ j, (LinearMap.toContinuousLinearMap (b.coord j)).smulRight
        ((eh ⟨f y, A y⟩).2 (b j))) u := by
    refine contMDiffOn_finsetSum fun j _ ↦ ?_
    exact ContMDiffOn.clm_apply
      (g := fun _ ↦ ContinuousLinearMap.smulRightL 𝕜 𝕜 𝕜 F F'
        (LinearMap.toContinuousLinearMap (b.coord j))) contMDiffOn_const (hcoord j)
  apply hsum.congr
  intro y _
  refine ContinuousLinearMap.coe_injective (b.ext fun j ↦ ?_)
  simp [Basis.coord_apply, Finsupp.single_apply]

/-- **A bilinear field along a base map is tested on pairs of local-frame vectors.**
Let `f : N → M` be `C^n` on `u` and send `u` into `e.baseSet`. A field of continuous bilinear
maps `A y : V (f y) →L[𝕜] V (f y) →L[𝕜] G` into a normed space `G` is `C^n` on `u` if its
evaluations on pairs of local-frame vectors at `f y` are `C^n` there. Taking `f = id` gives the
criterion for a section of the bundle of bilinear maps. -/
theorem contMDiffOn_bilinear_of_localFrame {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {f : N → M} {u : Set N} (hf : ContMDiffOn J I n f u) (hu : MapsTo f u e.baseSet)
    {A : Π y : N, V (f y) →L[𝕜] V (f y) →L[𝕜] G}
    (hA : ∀ i j : ι, ContMDiffOn J 𝓘(𝕜, G) n
      (fun y ↦ A y (e.localFrame b i (f y)) (e.localFrame b j (f y))) u) :
    ContMDiffOn J (I.prod 𝓘(𝕜, F →L[𝕜] F →L[𝕜] G)) n
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] F →L[𝕜] G)
        (E := fun x ↦ V x →L[𝕜] V x →L[𝕜] G) (f y) (A y)) u := by
  let eG := Trivial.trivialization M G
  have : MemTrivializationAtlas eG := ⟨rfl⟩
  -- Test the outer and then the inner linear maps on the local frame.
  apply contMDiffOn_hom_of_localFrame (V' := fun y ↦ V y →L[𝕜] G)
    (e' := e.continuousLinearMap (RingHom.id 𝕜) eG) b hf
    (fun y hy ↦ ⟨hu hy, hu hy, mem_univ _⟩)
  intro i
  apply contMDiffOn_hom_of_localFrame (V' := Trivial M G) (e' := eG) b hf
    (fun y hy ↦ ⟨hu hy, mem_univ _⟩)
  intro j y hy
  rw [Bundle.contMDiffWithinAt_totalSpace_iff]
  refine ⟨hf y hy, ?_⟩
  simpa [Trivial.fiberBundle_trivializationAt'] using hA i j y hy

end Hom

end TauCeti.Manifold

namespace Bundle.Trivialization

/-- Near a point `x` of the base set of a trivialization `e` of a `C^n` real vector bundle over a
finite-dimensional Hausdorff `C^n` manifold, the local frame `e.localFrame b` agrees uniformly on a
neighbourhood of `x` with a family of globally `C^n` sections, for `n ≤ ∞`. -/
theorem exists_contMDiff_eventuallyEq_localFrame
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {n : ℕ∞ω} [IsManifold I n M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle n F V I]
    {ι : Type*} (e : Trivialization F (π F V)) [MemTrivializationAtlas e] (b : Basis ι ℝ F)
    {x : M} (hn : n ≤ ∞) (hx : x ∈ e.baseSet) :
    ∃ s : ι → Π y : M, V y, (∀ i, CMDiff n (T% (s i))) ∧
      ∀ᶠ y in 𝓝 x, ∀ i, s i y = e.localFrame b i y := by
  -- Cut the frame off by a bump function equal to one near `x`, supported in `e.baseSet`.
  let : ENat.LEInfty n := ⟨hn⟩
  obtain ⟨ρ, hρ, hρ1⟩ :=
    ContMDiffMap.exists_tsupport_subset_eventually_eq_one (I := I) (n := n)
      (e.open_baseSet.mem_nhds hx)
  refine ⟨fun i ↦ (ρ : M → ℝ) • e.localFrame b i,
    fun i ↦ ρ.contMDiff.contMDiffOn.smul_section_of_tsupport e.open_baseSet hρ
      (e.contMDiffOn_localFrame_baseSet _ b i), ?_⟩
  filter_upwards [hρ1] with y hy i
  simp [hy]

/-- The coefficients of a `C^n` section in the local frame of a trivialization `e`, multiplied by a
`C^n` function `ρ` supported in `e.baseSet`, are globally `C^n`. Only regularity on `e.baseSet`
is needed. -/
theorem contMDiff_mul_localFrameCoeff
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle 𝕜 F V] {n : ℕ∞ω} [ContMDiffVectorBundle 1 F V I]
    [ContMDiffVectorBundle n F V I]
    {ι : Type*} (e : Trivialization F (π F V)) [MemTrivializationAtlas e] (b : Basis ι 𝕜 F)
    {ρ : M → 𝕜} (hρ_diff : CMDiff[e.baseSet] n ρ) (hρ : tsupport ρ ⊆ e.baseSet)
    {s : Π y : M, V y} (hs : CMDiff[e.baseSet] n (T% s)) (i : ι) :
    CMDiff n (fun y ↦ ρ y * e.localFrameCoeff I b i y (s y)) := by
  refine contMDiff_of_tsupport fun y hy ↦ ?_
  have hy : y ∈ e.baseSet := hρ (tsupport_mul_subset_left hy)
  have hnhds : e.baseSet ∈ nhds y := e.open_baseSet.mem_nhds hy
  exact (hρ_diff.contMDiffAt hnhds).mul
    (contMDiffAt_localFrameCoeff b hy (hs.contMDiffAt hnhds) i)

end Bundle.Trivialization

namespace IsLocalFrameOn

/-- Sections `s i` that are `C^n` on `u` and, at every point `x ∈ u`, are the images of a basis
`b` of a fixed module `W` under a linear equivalence `φ x : W ≃ₗ[𝕜] V x`, form a `C^n` local
frame on `u`. On a Lie group, translating a basis of the Lie algebra gives such a family. -/
theorem of_linearEquiv
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] {n : ℕ∞ω} {ι : Type*} {s : ι → Π x : M, V x} {u : Set M}
    {W : Type*} [AddCommGroup W] [Module 𝕜 W] (b : Basis ι 𝕜 W) (φ : Π x : M, W ≃ₗ[𝕜] V x)
    (hφ : ∀ x ∈ u, ∀ i, φ x (b i) = s i x) (hs : ∀ i, CMDiff[u] n (T% (s i))) :
    IsLocalFrameOn I F n s u := by
  have hb {x : M} (hx : x ∈ u) : (s · x) = b.map (φ x) := by
    funext i
    simp [hφ x hx]
  exact
    { linearIndependent := fun hx ↦ by rw [hb hx]; exact (b.map _).linearIndependent
      generating := fun hx ↦ by rw [hb hx, Basis.span_eq]
      contMDiffOn := hs }

end IsLocalFrameOn
