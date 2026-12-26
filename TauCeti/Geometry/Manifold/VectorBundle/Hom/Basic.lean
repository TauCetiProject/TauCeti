/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
public import TauCeti.Topology.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.LinearAlgebra.Trace.Basic
import TauCeti.Topology.Algebra.Module.Trace
import TauCeti.Topology.VectorBundle.Coordinates
import TauCeti.Topology.VectorBundle.Trivialization
import TauCeti.Data.Bundle
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Geometry.Manifold.VectorBundle.Trivial
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Testing smooth bundle homomorphisms on sections

A section of a hom bundle with finite-dimensional source fibres is smooth if and only if
it sends every globally smooth section to a smooth section. This turns smoothness of
tensorial operations on sections into smoothness of the associated tensor field, by
applying the criterion once for each argument. Its sufficient direction also holds for `C^n`
smoothness on a set (`TauCeti.Manifold.contMDiffOn_hom_of_forall_contMDiff`).

The criterion applies over arbitrary smooth finite-dimensional manifolds, including
noncompact manifolds and manifolds with boundary, and places no finite-dimensionality
assumption on the target fibres.

Composition of differentiable Hom-bundle sections is differentiable, including within
parameter sets (`MDifferentiableWithinAt.clm_bundle_comp`).

The file also records that pulling back a fixed continuous bilinear form on the model fibre
along a trivialization gives a `C^n` field of bilinear forms over its base set
(`TauCeti.Manifold.contMDiffOn_trivializationAt_pullbackForm`), conversely that a field of
bilinear forms which is `C^n` at a point reads in the trivialization at that point as a family of
bilinear forms on the model fibre which is `C^n` there
(`TauCeti.Manifold.exists_contMDiffAt_apply_eq_apply_symm`). Over the whole base set of an atlas
trivialization of a `C^n` vector bundle, a `C^n` field of bilinear forms reads as a `C^n` family of
bilinear forms on the model fibre (`Bundle.Trivialization.contMDiffOn_compl₁₂_symmₗ`). Fibrewise
inversion preserves smoothness of a hom-bundle section at every point where the section is
invertible (`ContMDiffWithinAt.clm_bundle_inverse` and its variants). The latter is the bundle
form of the smoothness of inversion of continuous linear maps between Banach spaces; in
particular the inverses of a `C^n` family of equivalences are `C^n`
(`ContMDiff.clm_bundle_equiv_symm`). A constant
bilinear pairing between trivial bundles is a smooth hom-bundle section
(`TauCeti.contMDiff_const_bundlePairing`). A hom-bundle section whose coordinate expressions are
constant on the common frame domains is smooth
(`TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const`); in particular so is a constant linear
map between trivial bundles (`TauCeti.contMDiff_const_trivialHom`), the bundle map
`(x, c) ↦ ∑ j, c j • t j x` from a trivial bundle defined by finitely many `C^n` sections `t j`
(`TauCeti.contMDiff_hom_sum_smulRight`), and a constant linear map
between the model fibres of two vector bundle cores over `M` with the same chart domains and
preferred charts which intertwines their coordinate changes
(`VectorBundleCore.contMDiff_hom_const_of_coordChange`). A fibrewise map whose
expressions in the preferred trivializations are `C^n` families of continuous linear maps of the
model fibres is `C^n` on total spaces (`TauCeti.contMDiff_bundleMap_of_contMDiffOn_coordinates`, and
`TauCeti.contMDiff_bundleMap_of_contMDiffOn_symm` with the expressions read through the inverse
trivializations). For a family of `𝕜`-linear fibre maps `A q : E₁ (a q) → E₂ (c q)` with
finite-dimensional source model fibre, parametrized by a real manifold, and `C^n` families `c q`
and `v q ∈ E₁ (a q)`, the map `q ↦ A q (v q)` is `C^n` into the total space when the expressions
of `A` in the preferred trivializations are `C^n` on each fixed vector of the source model fibre
(`TauCeti.contMDiffAt_mk_apply_of_symmL`).

Fibrewise composition preserves joint `Cⁿ` regularity along any common base map
(`ContMDiff.clm_bundle_comp`, and `ContMDiffWithinAt.clm_bundle_comp` within a set). The
corresponding native section operation is `ContMDiffSection.clmComp`; it requires no finite rank
or completeness assumption. It is associative (`ContMDiffSection.clmComp_assoc`) with unit the
identity bundle map `ContMDiffSection.clmId`, and a `C^n` bundle map `φ` over the identity sends a
`C^n` section `s` to the `C^n` section `x ↦ φ x (s x)` (`ContMDiffSection.clmApply`).
Multiplying a `C^n` hom-bundle section by a constant scalar acting on the target fibres gives a
`C^n` section (`TauCeti.Manifold.contMDiffOn_hom_const_smul`), with no finiteness or regularity
assumption on the bundles.

Negation of a hom-bundle section along any base map preserves its regularity
(`ContMDiff.clm_bundle_neg`). Taking the ordinary trace of an endomorphism family along a
base map preserves its regularity, including within sets
(`ContMDiffWithinAt.trace_clm_bundle` and `MDifferentiableWithinAt.trace_clm_bundle`), without any
differentiability assumption on the bundle transition maps and no finite-dimensionality
assumption on the model fibre (the trace of an endomorphism of a fibre without a finite basis is
`0`).

Finally, a family of fibrewise linear maps with finite-dimensional model source is a `C^n`
section of the hom bundle exactly when the map of total spaces it induces is `C^n`
(`TauCeti.contMDiff_hom_bundle_iff`, with a pointwise version
`TauCeti.contMDiffAt_hom_bundle_iff`); this needs neither bundle to be a `C^n` vector bundle.
The same holds for families depending on a parameter in a manifold `P`, as sections along the
projection `P × B → B` and maps `P × TotalSpace F₁ E₁ → TotalSpace F₂ E₂`
(`TauCeti.contMDiff_hom_bundle_prod_iff`, `TauCeti.contMDiffAt_hom_bundle_prod_iff`).
Combined with fibrewise inversion, a `C^n` family of fibrewise linear equivalences therefore
induces a `C^n` diffeomorphism of total spaces (`TauCeti.bundleDiffeomorph`, or
`TauCeti.bundleDiffeomorphOfHom` from a `C^n` Hom-bundle section), whose inverse is
automatically `C^n`. Over the model `𝓘(ℂ, EB)` with `n = ∞`, these are the holomorphic bundle
morphisms and equivalences of holomorphic vector bundles. They are the `C^n` counterparts of
`TauCeti.continuous_hom_bundle_iff`, `TauCeti.bundleHomeomorph`, and
`TauCeti.bundleHomeomorphOfHom`. A family of fibrewise linear
maps is realized by a `C^n` diffeomorphism of total spaces exactly when its total-space map is
`C^n` and its fibre maps are bijective (`TauCeti.exists_bundleDiffeomorph_iff`).

For the tangent bundle, a parametrized family of endomorphisms of the tangent spaces that is a
`C^n` Hom-bundle section along `P × M → M`, read at a fixed base point `x`, is a `C^n` family of
endomorphisms of `T_x M`, which is the model space `E` by definition
(`TauCeti.contMDiff_apply_prodMk_const_of_contMDiff_hom_bundle`).
-/

public section

open Bundle FiberBundle Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M F₁ F₂ F₃ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] {n : WithTop ℕ∞}

/-- A constant bilinear pairing is a smooth section of the hom bundle between trivial
coefficient bundles. -/
theorem contMDiff_const_bundlePairing (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) :
    ContMDiff I (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂ →L[ℝ] F₃)) n
      (fun y ↦ TotalSpace.mk' (F₁ →L[ℝ] F₂ →L[ℝ] F₃)
        (E := fun z ↦ Trivial M F₁ z →L[ℝ] Trivial M F₂ z →L[ℝ] Trivial M F₃ z) y μ) := by
  intro x
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  have heq : (fun y ↦ ContinuousLinearMap.inCoordinates F₁ (Trivial M F₁)
      (F₂ →L[ℝ] F₃) (fun z ↦ Trivial M F₂ z →L[ℝ] Trivial M F₃ z) x y x y μ) =
      fun _ ↦ μ := by
    funext y
    ext v w
    rw [inCoordinates_apply_eq₂ (by simp [Trivial.eq_trivialization M F₁])
      (by simp [Trivial.eq_trivialization M F₂])
      (by simp [Trivial.eq_trivialization M F₃])]
    simp [Trivial.eq_trivialization M F₁, Trivial.eq_trivialization M F₂,
      Trivial.eq_trivialization M F₃]
  rw [heq]
  exact contMDiffAt_const

end TauCeti

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]

omit [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I] in
/-- A hom-bundle section with finite-dimensional source fibres is `C^n` on a set as soon as its
evaluation on every globally `C^m` section, for `n ≤ m ≤ ∞`, is `C^n` there. -/
theorem contMDiffOn_hom_of_forall_contMDiff {n m : ℕ∞ω} (hn : n ≤ m) (hm : m ≤ ∞)
    [ContMDiffVectorBundle m F V I]
    [ContMDiffVectorBundle n G W I] {u : Set M} {A : Π x : M, V x →L[ℝ] W x}
    (hA : ∀ s : Π x : M, V x, CMDiff m (T% s) →
      ContMDiffOn I (I.prod 𝓘(ℝ, G)) n (fun y ↦ TotalSpace.mk' G y (A y (s y))) u) :
    ContMDiffOn I (I.prod 𝓘(ℝ, F →L[ℝ] G)) n
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] G) y (A y)) u := by
  have : ContMDiffVectorBundle n F V I := .of_le hn
  let : IsManifold I m M := IsManifold.of_le hm
  refine contMDiffOn_of_locally_contMDiffOn fun x _ ↦ ?_
  let e := trivializationAt F V x
  let e' := trivializationAt G W x
  let b := Module.Basis.ofVectorSpace ℝ F
  have := FiniteDimensional.fintypeBasisIndex b
  obtain ⟨s, hs, hse⟩ :=
    e.exists_contMDiff_eventuallyEq_localFrame (I := I) (n := m) b hm
      (mem_baseSet_trivializationAt F V x)
  obtain ⟨t, ht, hto, hxt⟩ := eventually_nhds_iff.1 hse
  refine ⟨t ∩ (e.baseSet ∩ e'.baseSet), hto.inter (e.open_baseSet.inter e'.open_baseSet),
    ⟨hxt, mem_baseSet_trivializationAt F V x, mem_baseSet_trivializationAt G W x⟩, ?_⟩
  refine contMDiffOn_hom_of_localFrame (n := n) (b := b) (e := e) (e' := e') (f := id)
    (u := u ∩ (t ∩ (e.baseSet ∩ e'.baseSet))) (A := A)
    (contMDiffOn_id (I := I)) (fun y hy ↦ hy.2.2) fun i ↦ ?_
  refine ((hA (s i) (hs i)).mono inter_subset_left).congr fun y hy ↦ ?_
  simp [ht y hy.2.1 i]

/-- A hom-bundle section with finite-dimensional source fibres is smooth exactly when
its evaluation on every globally smooth section is smooth. The target fibres need not
be finite-dimensional, and the base need not be compact or boundaryless. -/
theorem contMDiff_hom_iff (A : Π x : M, V x →L[ℝ] W x) :
    ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] G) x (A x)) ↔
      ∀ s : Π x : M, V x, CMDiff ∞ (T% s) →
        ContMDiff I (I.prod 𝓘(ℝ, G)) ∞ (fun x ↦ TotalSpace.mk' G x (A x (s x))) :=
  ⟨fun hA _ hs ↦ hA.clm_bundle_apply hs, fun hA ↦ contMDiffOn_univ.1
    (contMDiffOn_hom_of_forall_contMDiff le_rfl le_rfl fun s hs ↦ (hA s hs).contMDiffOn)⟩

section PullbackForm

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- The field of bilinear forms `b ↦ φ (e b ·) (e b ·)` obtained by pulling back a fixed bilinear
form `φ` on the model fibre along the preferred trivialization `e` at `x` is `C^n` on the base set
of `e`. -/
theorem contMDiffOn_trivializationAt_pullbackForm [ContMDiffVectorBundle n F E IB]
    (φ : F →L[ℝ] F →L[ℝ] ℝ) (x : B) :
    ContMDiffOn IB (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) b
        ((ContinuousLinearMap.precomp ℝ ((trivializationAt F E x).continuousLinearMapAt ℝ b)).comp
          (φ.comp ((trivializationAt F E x).continuousLinearMapAt ℝ b))))
      (trivializationAt F E x).baseSet := by
  -- Recording this instance locally keeps the instance search for the vector bundle structure on
  -- the bundle of bilinear forms within the default budget.
  have : ∀ b, ContinuousAdd (E b →L[ℝ] ℝ) := fun b ↦ inferInstance
  rw [Trivialization.contMDiffOn_section_iff (F := F →L[ℝ] F →L[ℝ] ℝ)
    (E := fun b ↦ E b →L[ℝ] E b →L[ℝ] ℝ) (trivializationAt _ _ x)
    (trivializationAt F E x).open_baseSet (by simp [hom_trivializationAt_baseSet])]
  -- Read in the corresponding trivialization of the bundle of bilinear forms, the field is the
  -- constant `φ`.
  refine (contMDiffOn_const (c := φ)).congr fun b hb ↦ ?_
  ext v w
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, hb]

/-- Conversely, a field `β` of bilinear forms which is `C^n` at `x`, read in the preferred
trivialization `e` at `x` as `b ↦ β b (e.symm b ·) (e.symm b ·)`, is a family of bilinear forms on
the model fibre which is `C^n` at `x`. -/
theorem exists_contMDiffAt_apply_eq_apply_symm {β : (b : B) → E b →L[ℝ] E b →L[ℝ] ℝ} {x : B}
    (hβ : ContMDiffAt IB (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) (E := fun b ↦ E b →L[ℝ] E b →L[ℝ] ℝ) b (β b))
      x) :
    ∃ φ : B → F →L[ℝ] F →L[ℝ] ℝ, ContMDiffAt IB 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) n φ x ∧
      ∀ b ∈ (trivializationAt F E x).baseSet, ∀ u v,
        φ b u v = β b ((trivializationAt F E x).symm b u) ((trivializationAt F E x).symm b v) := by
  refine ⟨fun b ↦ ContinuousLinearMap.inCoordinates F E (F →L[ℝ] ℝ)
    (fun b ↦ E b →L[ℝ] Trivial B ℝ b) x b x b (β b),
    ((contMDiffAt_hom_bundle _).1 hβ).2, fun b hb u v ↦ ?_⟩
  rw [inCoordinates_apply_eq₂ (𝕜 := ℝ) (F₃ := ℝ) (E₃ := Trivial B ℝ) hb hb (Set.mem_univ _)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq]

end PullbackForm

section TrivializationForm

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {n : WithTop ℕ∞} [ContMDiffVectorBundle n F V IB]

/-- **A `C^n` field of bilinear forms read in a trivialization.** Over the base set of a
trivialization `e` in the atlas of `V`, a field `β` of bilinear forms on the fibres which is `C^n`
there reads as the `C^n` family `y ↦ β y (e.symm y ·) (e.symm y ·)` of bilinear forms on the model
fibre. Unlike `TauCeti.Manifold.exists_contMDiffAt_apply_eq_apply_symm`, which reads `β` only at
the centre of the preferred trivialization and needs no smoothness of `V`, this holds on the whole
base set, which requires `V` to be a `C^n` vector bundle. -/
theorem _root_.Bundle.Trivialization.contMDiffOn_compl₁₂_symmₗ
    {β : ∀ x, V x →L[𝕜] V x →L[𝕜] G}
    (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
    (hβ : ContMDiffOn IB (IB.prod 𝓘(𝕜, F →L[𝕜] F →L[𝕜] G)) n (fun x ↦
      TotalSpace.mk' (F →L[𝕜] F →L[𝕜] G) (E := fun y ↦ V y →L[𝕜] V y →L[𝕜] G) x (β x))
      e.baseSet) :
    ContMDiffOn IB 𝓘(𝕜, F →L[𝕜] F →L[𝕜] G) n
      (fun y ↦ ((β y).toLinearMap₁₂.compl₁₂ (e.symmₗ 𝕜 y)
        (e.symmₗ 𝕜 y)).toContinuousBilinearMap) e.baseSet := by
  intro y hy
  -- Each fixed vector of the model fibre reads as a `C^n` section over the base set.
  have hs (u : F) := e.contMDiffOn_section_symm (IB := IB) (n := n) subset_rfl
    (contMDiffOn_const (c := u)) y hy
  refine TauCeti.contMDiffWithinAt_clm_apply.mpr fun v ↦
    TauCeti.contMDiffWithinAt_clm_apply.mpr fun w ↦ ?_
  exact ((hβ y hy).clm_bundle_apply₂_trivial (hs v) (hs w)).congr
    (fun z hz ↦ by simp [e.symmₗ_apply hz]) (by simp [e.symmₗ_apply hy])

end TrivializationForm

end TauCeti.Manifold

namespace TauCeti

section ConstantCoordinates

variable {𝕜 M F₁ F₂ : Type*} [NontriviallyNormedField 𝕜]
  [TopologicalSpace M] {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] [ChartedSpace H M] {I : ModelWithCorners 𝕜 E H}
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {V : M → Type*} {W : M → Type*}
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)] [∀ x, TopologicalSpace (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul 𝕜 (W x)]
  [TopologicalSpace (TotalSpace F₁ V)] [FiberBundle F₁ V] [VectorBundle 𝕜 F₁ V]
  [TopologicalSpace (TotalSpace F₂ W)] [FiberBundle F₂ W] [VectorBundle 𝕜 F₂ W]
  {n : WithTop ℕ∞}

/-- A hom-bundle section is smooth if its expression in the preferred frames at each point
is constant on their common base set. The constant may depend on the centre of the frames;
no smoothness assumption on either vector bundle is needed. -/
theorem contMDiff_hom_bundle_of_inCoordinates_eq_const
    {ϕ : ∀ x, V x →L[𝕜] W x} {c : M → F₁ →L[𝕜] F₂}
    (hϕ : ∀ a x, x ∈ (trivializationAt F₁ V a).baseSet →
      x ∈ (trivializationAt F₂ W a).baseSet →
      ContinuousLinearMap.inCoordinates F₁ V F₂ W a x a x (ϕ x) = c a) :
    ContMDiff I (I.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) x (ϕ x)) := by
  intro a
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, (contMDiffAt_const (c := c a)).congr_of_eventuallyEq ?_⟩
  filter_upwards [(trivializationAt F₁ V a).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt F₁ V a), (trivializationAt F₂ W a).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt F₂ W a)] with x hx₁ hx₂
  exact hϕ a x hx₁ hx₂

/-- The fibrewise identity is a `C^n` endomorphism section of any vector bundle.
No regularity assumption on the bundle's transition functions is needed. -/
theorem contMDiff_id_endomorphism
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)] :
    ContMDiff I (I.prod 𝓘(𝕜, F₁ →L[𝕜] F₁)) n
      (fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₁)
        (E := fun x ↦ V x →L[𝕜] V x) x (ContinuousLinearMap.id 𝕜 (V x))) :=
  contMDiff_hom_bundle_of_inCoordinates_eq_const
    (c := fun _ ↦ ContinuousLinearMap.id 𝕜 F₁)
    fun _ _ hx _ ↦ ContinuousLinearMap.inCoordinates_id hx

/-- A constant linear map between the model fibres is a smooth section of the hom bundle between
the two trivial bundles. -/
theorem contMDiff_const_trivialHom (L : F₁ →L[𝕜] F₂) :
    ContMDiff I (I.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n fun x : M ↦
      TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun x ↦ Trivial M F₁ x →L[𝕜] Trivial M F₂ x) x L :=
  contMDiff_hom_bundle_of_inCoordinates_eq_const (c := fun _ ↦ L) fun _ _ _ _ ↦ by
    simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization, Trivial.symmL_trivialization,
      ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]

/-- A constant fibre map `φ` between two vector bundle cores over `M`, which have the same chart
domains and the same preferred chart at each point, is a `C^n` section of the hom bundle as soon
as it intertwines the coordinate changes: in the preferred trivializations at `x₀` it is `φ` near
`x₀`. -/
theorem _root_.VectorBundleCore.contMDiff_hom_const_of_coordChange {ι : Type*}
    (Z₁ : VectorBundleCore 𝕜 M F₁ ι) (Z₂ : VectorBundleCore 𝕜 M F₂ ι)
    (hidx : Z₂.indexAt = Z₁.indexAt) (hbase : Z₂.baseSet = Z₁.baseSet)
    (φ : F₁ →L[𝕜] F₂) (hφ : ∀ {i j : ι} {y : M} (v : F₁), y ∈ Z₁.baseSet i → y ∈ Z₁.baseSet j →
      Z₂.coordChange i j y (φ v) = φ (Z₁.coordChange i j y v)) :
    ContMDiff I (I.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun x ↦ Z₁.Fiber x →L[𝕜] Z₂.Fiber x) x φ) := by
  refine contMDiff_hom_bundle_of_inCoordinates_eq_const (V := Z₁.Fiber) (W := Z₂.Fiber)
    (c := fun _ ↦ φ) fun x₀ y hy _ ↦ ?_
  -- The preferred trivialization of a core at `x₀` has base set `Z₁.baseSet (Z₁.indexAt x₀)`.
  have hy : y ∈ Z₁.baseSet (Z₁.indexAt x₀) := hy
  refine ContinuousLinearMap.ext fun v ↦ ?_
  refine (congrArg (fun T ↦ T v) (Z₁.inCoordinates_eq Z₂ (x₀ := x₀) (y₀ := x₀) φ hy
    (by rwa [hidx, hbase]))).trans ?_
  simp only [ContinuousLinearMap.comp_apply, hidx]
  -- The coordinate change back to the chart at `x₀` undoes the one to the chart at `y`.
  rw [hφ _ (Z₁.mem_baseSet_at y) hy,
    Z₁.coordChange_comp _ _ _ y ⟨⟨hy, Z₁.mem_baseSet_at y⟩, hy⟩ v, Z₁.coordChange_self _ y hy v]

end ConstantCoordinates

end TauCeti

section Composition

variable {𝕜 B M F₁ F₂ F₃ EB HB EM HM : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] [TopologicalSpace HM]
  {IM : ModelWithCorners 𝕜 EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [NormedAddCommGroup F₃] [NormedSpace 𝕜 F₃] {V₁ V₂ V₃ : B → Type*}
  [∀ b, AddCommGroup (V₁ b)] [∀ b, Module 𝕜 (V₁ b)] [∀ b, TopologicalSpace (V₁ b)]
  [∀ b, AddCommGroup (V₂ b)] [∀ b, Module 𝕜 (V₂ b)] [∀ b, TopologicalSpace (V₂ b)]
  [∀ b, AddCommGroup (V₃ b)] [∀ b, Module 𝕜 (V₃ b)] [∀ b, TopologicalSpace (V₃ b)]
  [∀ b, IsTopologicalAddGroup (V₂ b)] [∀ b, ContinuousSMul 𝕜 (V₂ b)]
  [∀ b, IsTopologicalAddGroup (V₃ b)] [∀ b, ContinuousSMul 𝕜 (V₃ b)]
  [TopologicalSpace (TotalSpace F₁ V₁)] [FiberBundle F₁ V₁] [VectorBundle 𝕜 F₁ V₁]
  [TopologicalSpace (TotalSpace F₂ V₂)] [FiberBundle F₂ V₂] [VectorBundle 𝕜 F₂ V₂]
  [TopologicalSpace (TotalSpace F₃ V₃)] [FiberBundle F₃ V₃] [VectorBundle 𝕜 F₃ V₃]
  {n : WithTop ℕ∞} {b : M → B}
  {A : ∀ y, V₂ (b y) →L[𝕜] V₃ (b y)} {C : ∀ y, V₁ (b y) →L[𝕜] V₂ (b y)}

/-- Composing two hom-bundle fields along the same base map preserves their regularity within a
set at a point. -/
theorem ContMDiffWithinAt.clm_bundle_comp {s : Set M} {x : M}
    (hA : ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F₂ →L[𝕜] F₃)) n
      (fun y ↦ TotalSpace.mk' (F₂ →L[𝕜] F₃) (E := fun z ↦ V₂ z →L[𝕜] V₃ z) (b y) (A y)) s x)
    (hC : ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun z ↦ V₁ z →L[𝕜] V₂ z) (b y) (C y)) s x) :
    ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₃)) n
      (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₃)
        (E := fun z ↦ V₁ z →L[𝕜] V₃ z) (b y) ((A y).comp (C y))) s x := by
  have hAx := (contMDiffWithinAt_hom_bundle _).mp hA
  have hCx := (contMDiffWithinAt_hom_bundle _).mp hC
  rw [contMDiffWithinAt_hom_bundle]
  refine ⟨hAx.1, (hAx.2.clm_comp hCx.2).congr_of_eventuallyEq ?_
    (ContinuousLinearMap.inCoordinates_comp (A x) (C x)
      (mem_baseSet_trivializationAt F₂ V₂ (b x)))⟩
  filter_upwards [hAx.1.continuousWithinAt.preimage_mem_nhdsWithin
    ((trivializationAt F₂ V₂ (b x)).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F₂ V₂ (b x)))] with y hy
  exact ContinuousLinearMap.inCoordinates_comp (A y) (C y) hy

/-- Composing two hom-bundle fields along the same base map preserves their regularity at a
point. -/
theorem ContMDiffAt.clm_bundle_comp {x : M}
    (hA : ContMDiffAt IM (IB.prod 𝓘(𝕜, F₂ →L[𝕜] F₃)) n
      (fun y ↦ TotalSpace.mk' (F₂ →L[𝕜] F₃) (E := fun z ↦ V₂ z →L[𝕜] V₃ z) (b y) (A y)) x)
    (hC : ContMDiffAt IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun z ↦ V₁ z →L[𝕜] V₂ z) (b y) (C y)) x) :
    ContMDiffAt IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₃)) n
      (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₃)
        (E := fun z ↦ V₁ z →L[𝕜] V₃ z) (b y) ((A y).comp (C y))) x :=
  contMDiffWithinAt_univ.1 <|
    (contMDiffWithinAt_univ.2 hA).clm_bundle_comp (contMDiffWithinAt_univ.2 hC)

/-- Composing two hom-bundle fields along the same base map preserves their regularity. -/
theorem ContMDiff.clm_bundle_comp
    (hA : ContMDiff IM (IB.prod 𝓘(𝕜, F₂ →L[𝕜] F₃)) n
      (fun y ↦ TotalSpace.mk' (F₂ →L[𝕜] F₃) (E := fun z ↦ V₂ z →L[𝕜] V₃ z) (b y) (A y)))
    (hC : ContMDiff IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun z ↦ V₁ z →L[𝕜] V₂ z) (b y) (C y))) :
    ContMDiff IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₃)) n
      (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₃)
        (E := fun z ↦ V₁ z →L[𝕜] V₃ z) (b y) ((A y).comp (C y))) :=
  fun x ↦ (hA x).clm_bundle_comp (hC x)

/-- Composition of native `Cⁿ` hom-bundle sections. -/
def ContMDiffSection.clmComp
    (A : Cₛ^n⟮IB; F₂ →L[𝕜] F₃, fun x ↦ V₂ x →L[𝕜] V₃ x⟯)
    (C : Cₛ^n⟮IB; F₁ →L[𝕜] F₂, fun x ↦ V₁ x →L[𝕜] V₂ x⟯) :
    Cₛ^n⟮IB; F₁ →L[𝕜] F₃, fun x ↦ V₁ x →L[𝕜] V₃ x⟯ :=
  ⟨fun x ↦ (A x).comp (C x), A.contMDiff.clm_bundle_comp C.contMDiff⟩

@[simp]
theorem ContMDiffSection.clmComp_apply
    (A : Cₛ^n⟮IB; F₂ →L[𝕜] F₃, fun x ↦ V₂ x →L[𝕜] V₃ x⟯)
    (C : Cₛ^n⟮IB; F₁ →L[𝕜] F₂, fun x ↦ V₁ x →L[𝕜] V₂ x⟯) (x : B) :
    A.clmComp C x = (A x).comp (C x) := (rfl)

end Composition

namespace ContMDiffSection

/-! ### Identity bundle maps and bundle maps acting on sections -/

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  {F₁ F₂ F₃ F₄ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [NormedAddCommGroup F₃] [NormedSpace 𝕜 F₃]
  [NormedAddCommGroup F₄] [NormedSpace 𝕜 F₄] {n : WithTop ℕ∞}
  {V₁ V₂ V₃ V₄ : M → Type*}
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module 𝕜 (V₁ x)] [∀ x, TopologicalSpace (V₁ x)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module 𝕜 (V₂ x)] [∀ x, TopologicalSpace (V₂ x)]
  [∀ x, AddCommGroup (V₃ x)] [∀ x, Module 𝕜 (V₃ x)] [∀ x, TopologicalSpace (V₃ x)]
  [∀ x, AddCommGroup (V₄ x)] [∀ x, Module 𝕜 (V₄ x)] [∀ x, TopologicalSpace (V₄ x)]
  [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul 𝕜 (V₂ x)]
  [∀ x, IsTopologicalAddGroup (V₃ x)] [∀ x, ContinuousSMul 𝕜 (V₃ x)]
  [∀ x, IsTopologicalAddGroup (V₄ x)] [∀ x, ContinuousSMul 𝕜 (V₄ x)]
  [TopologicalSpace (TotalSpace F₁ V₁)] [FiberBundle F₁ V₁] [VectorBundle 𝕜 F₁ V₁]
  [TopologicalSpace (TotalSpace F₂ V₂)] [FiberBundle F₂ V₂] [VectorBundle 𝕜 F₂ V₂]
  [TopologicalSpace (TotalSpace F₃ V₃)] [FiberBundle F₃ V₃] [VectorBundle 𝕜 F₃ V₃]
  [TopologicalSpace (TotalSpace F₄ V₄)] [FiberBundle F₄ V₄] [VectorBundle 𝕜 F₄ V₄]

variable (I F₁ n V₁) in
/-- The identity bundle map `x ↦ ContinuousLinearMap.id 𝕜 (V₁ x)`, as a `C^n` section of the
endomorphism bundle of `V₁`. -/
def clmId [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul 𝕜 (V₁ x)] :
    Cₛ^n⟮I; F₁ →L[𝕜] F₁, fun x ↦ V₁ x →L[𝕜] V₁ x⟯ :=
  ⟨fun x ↦ ContinuousLinearMap.id 𝕜 (V₁ x), TauCeti.contMDiff_id_endomorphism⟩

@[simp]
theorem clmId_apply [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul 𝕜 (V₁ x)] (x : M) :
    clmId I F₁ n V₁ x = ContinuousLinearMap.id 𝕜 (V₁ x) := (rfl)

/-- Composing with the identity bundle map on the right does nothing. -/
@[simp]
theorem clmComp_clmId [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul 𝕜 (V₁ x)]
    (φ : Cₛ^n⟮I; F₁ →L[𝕜] F₂, fun x ↦ V₁ x →L[𝕜] V₂ x⟯) : φ.clmComp (clmId I F₁ n V₁) = φ := by
  ext x v
  simp

/-- Composing with the identity bundle map on the left does nothing. -/
@[simp]
theorem clmId_clmComp (φ : Cₛ^n⟮I; F₁ →L[𝕜] F₂, fun x ↦ V₁ x →L[𝕜] V₂ x⟯) :
    (clmId I F₂ n V₂).clmComp φ = φ := by
  ext x v
  simp

/-- Composition of bundle maps is associative. -/
theorem clmComp_assoc (χ : Cₛ^n⟮I; F₃ →L[𝕜] F₄, fun x ↦ V₃ x →L[𝕜] V₄ x⟯)
    (ψ : Cₛ^n⟮I; F₂ →L[𝕜] F₃, fun x ↦ V₂ x →L[𝕜] V₃ x⟯)
    (φ : Cₛ^n⟮I; F₁ →L[𝕜] F₂, fun x ↦ V₁ x →L[𝕜] V₂ x⟯) :
    (χ.clmComp ψ).clmComp φ = χ.clmComp (ψ.clmComp φ) := by
  ext x v
  simp

/-- The image `x ↦ φ x (s x)` of a `C^n` section `s` of `V₁` under a `C^n` bundle map
`φ : V₁ → V₂` over the identity. -/
def clmApply (φ : Cₛ^n⟮I; F₁ →L[𝕜] F₂, fun x ↦ V₁ x →L[𝕜] V₂ x⟯) (s : Cₛ^n⟮I; F₁, V₁⟯) :
    Cₛ^n⟮I; F₂, V₂⟯ :=
  ⟨fun x ↦ φ x (s x), φ.contMDiff.clm_bundle_apply s.contMDiff⟩

@[simp]
theorem clmApply_apply (φ : Cₛ^n⟮I; F₁ →L[𝕜] F₂, fun x ↦ V₁ x →L[𝕜] V₂ x⟯)
    (s : Cₛ^n⟮I; F₁, V₁⟯) (x : M) : φ.clmApply s x = φ x (s x) := (rfl)

@[simp]
theorem clmApply_add (φ : Cₛ^n⟮I; F₁ →L[𝕜] F₂, fun x ↦ V₁ x →L[𝕜] V₂ x⟯) (s t : Cₛ^n⟮I; F₁, V₁⟯) :
    φ.clmApply (s + t) = φ.clmApply s + φ.clmApply t := by
  ext x
  simp

@[simp]
theorem clmApply_zero (φ : Cₛ^n⟮I; F₁ →L[𝕜] F₂, fun x ↦ V₁ x →L[𝕜] V₂ x⟯) :
    φ.clmApply (0 : Cₛ^n⟮I; F₁, V₁⟯) = 0 := by
  ext x
  simp

/-- The identity bundle map fixes every section. -/
@[simp]
theorem clmId_clmApply [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul 𝕜 (V₁ x)]
    (s : Cₛ^n⟮I; F₁, V₁⟯) : (clmId I F₁ n V₁).clmApply s = s := by
  ext x
  simp

/-- Applying a composite of bundle maps to a section applies the two maps in turn. -/
@[simp]
theorem clmComp_clmApply (ψ : Cₛ^n⟮I; F₂ →L[𝕜] F₃, fun x ↦ V₂ x →L[𝕜] V₃ x⟯)
    (φ : Cₛ^n⟮I; F₁ →L[𝕜] F₂, fun x ↦ V₁ x →L[𝕜] V₂ x⟯) (s : Cₛ^n⟮I; F₁, V₁⟯) :
    (ψ.clmComp φ).clmApply s = ψ.clmApply (φ.clmApply s) := by
  ext x
  simp

end ContMDiffSection

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W]

/-- Multiplying a `C^n` hom-bundle section by a constant of a normed field extension `𝕜` of `ℝ`
acting on the target fibres gives a `C^n` section. No finiteness of the source fibres and no
regularity of the bundles is needed. -/
theorem contMDiffOn_hom_const_smul {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 G] [IsScalarTower ℝ 𝕜 G] [∀ x, Module 𝕜 (W x)]
    [∀ x, IsScalarTower ℝ 𝕜 (W x)] [∀ x, ContinuousConstSMul 𝕜 (W x)] [VectorBundle 𝕜 G W]
    {n : ℕ∞ω} {u : Set M}
    {A : Π x : M, V x →L[ℝ] W x} (c : 𝕜)
    (hA : ContMDiffOn I (I.prod 𝓘(ℝ, F →L[ℝ] G)) n
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] G) y (A y)) u) :
    ContMDiffOn I (I.prod 𝓘(ℝ, F →L[ℝ] G)) n
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] G) y ((c • A) y)) u := by
  have hS : ContMDiff I (I.prod 𝓘(ℝ, G →L[ℝ] G)) n fun y : M ↦
      TotalSpace.mk' (G →L[ℝ] G) (E := fun z ↦ W z →L[ℝ] W z) y
        (c • ContinuousLinearMap.id ℝ (W y)) :=
    TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
      (c := fun _ ↦ c • ContinuousLinearMap.id ℝ G) fun a y hy _ ↦ by
      rw [ContinuousLinearMap.inCoordinates_smul, ContinuousLinearMap.inCoordinates_id hy]
  intro x hx
  exact (hS x).contMDiffWithinAt.clm_bundle_comp (hA x hx) |>.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ congrArg (TotalSpace.mk y) (by ext; simp))
    (congrArg (TotalSpace.mk x) (by ext; simp))

end TauCeti.Manifold

section Neg

variable {𝕜 B M F₁ F₂ : Type*} [NontriviallyNormedField 𝕜]
  {EB HB EM HM : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B]
  [ChartedSpace HB B] [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
  [TopologicalSpace HM] {IM : ModelWithCorners 𝕜 EM HM} [TopologicalSpace M]
  [ChartedSpace HM M] [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] {V : B → Type*} {W : B → Type*}
  [∀ b, AddCommGroup (V b)] [∀ b, Module 𝕜 (V b)] [∀ b, TopologicalSpace (V b)]
  [∀ b, AddCommGroup (W b)] [∀ b, Module 𝕜 (W b)] [∀ b, TopologicalSpace (W b)]
  [∀ b, IsTopologicalAddGroup (W b)] [∀ b, ContinuousSMul 𝕜 (W b)]
  [TopologicalSpace (TotalSpace F₁ V)] [FiberBundle F₁ V] [VectorBundle 𝕜 F₁ V]
  [TopologicalSpace (TotalSpace F₂ W)] [FiberBundle F₂ W] [VectorBundle 𝕜 F₂ W]
  {n : WithTop ℕ∞} {b : M → B} {A : ∀ y, V (b y) →L[𝕜] W (b y)}

/-- Negating a hom-bundle section along any base map preserves its regularity. -/
theorem ContMDiff.clm_bundle_neg
    (hA : ContMDiff IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂)
        (E := fun x ↦ V x →L[𝕜] W x) (b y) (A y))) :
    ContMDiff IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂)
        (E := fun x ↦ V x →L[𝕜] W x) (b y) (-A y)) := by
  intro x
  have h := hA x
  rw [contMDiffAt_hom_bundle] at h ⊢
  refine ⟨h.1, ?_⟩
  simpa only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_neg,
    ContinuousLinearMap.neg_comp] using h.2.neg

end Neg

section Inverse

/-- For linear maps between fibres over two possibly different base maps, taking inverses
preserves `C^n` regularity in bundle coordinates at a point of invertibility. -/
theorem ContMDiffWithinAt.inCoordinates_clm_inverse
    {𝕜 B₁ B₂ F₁ F₂ M EM HM : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] [TopologicalSpace HM]
    {IM : ModelWithCorners 𝕜 EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    [TopologicalSpace B₁] [TopologicalSpace B₂] {E₁ : B₁ → Type*} {E₂ : B₂ → Type*}
    [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [CompleteSpace F₁]
    [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
    [∀ x, AddCommMonoid (E₁ x)] [∀ x, Module 𝕜 (E₁ x)] [∀ x, TopologicalSpace (E₁ x)]
    [∀ x, AddCommMonoid (E₂ x)] [∀ x, Module 𝕜 (E₂ x)] [∀ x, TopologicalSpace (E₂ x)]
    [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
    [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
    {n : ℕ∞ω} {b₁ : M → B₁} {b₂ : M → B₂} {s : Set M} {x : M}
    {ϕ : ∀ m, E₁ (b₁ m) →L[𝕜] E₂ (b₂ m)}
    (hϕ : ContMDiffWithinAt IM 𝓘(𝕜, F₁ →L[𝕜] F₂) n (fun m ↦
      ContinuousLinearMap.inCoordinates F₁ E₁ F₂ E₂ (b₁ x) (b₁ m) (b₂ x) (b₂ m) (ϕ m)) s x)
    (hx : (ϕ x).IsInvertible) :
    ContMDiffWithinAt IM 𝓘(𝕜, F₂ →L[𝕜] F₁) n (fun m ↦
      ContinuousLinearMap.inCoordinates F₂ E₂ F₁ E₁ (b₂ x) (b₂ m) (b₁ x) (b₁ m)
        (ϕ m).inverse) s x := by
  have hinv := (ContinuousLinearMap.isInvertible_inCoordinates_iff
    (mem_baseSet_trivializationAt F₁ E₁ (b₁ x))
    (mem_baseSet_trivializationAt F₂ E₂ (b₂ x))).2 hx
  simp only [ContinuousLinearMap.inCoordinates_inverse]
  exact (hinv.contDiffAt_map_inverse (n := n)).contMDiffAt.comp_contMDiffWithinAt x hϕ

variable {𝕜 B F₁ F₂ M : Type*} {n : WithTop ℕ∞}
  {E₁ : B → Type*} {E₂ : B → Type*} [NontriviallyNormedField 𝕜]
  [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)] [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [CompleteSpace F₁]
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, TopologicalSpace (E₁ x)] [∀ x, AddCommGroup (E₂ x)]
  [∀ x, Module 𝕜 (E₂ x)] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, TopologicalSpace (E₂ x)]
  [∀ x, IsTopologicalAddGroup (E₁ x)] [∀ x, ContinuousSMul 𝕜 (E₁ x)]
  [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B] {EM : Type*}
  [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners 𝕜 EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  {b : M → B} {ϕ : ∀ m, E₁ (b m) →L[𝕜] E₂ (b m)} {s : Set M} {x : M}

/-- Consider linear maps `ϕ m : E₁ (b m) → E₂ (b m)` depending `C^n` on `m`, over a base map
`b : M → B`, with `ϕ x` invertible. Then the fibrewise inverses `(ϕ m).inverse` depend `C^n` on
`m` at `x`.

We give here a version of this statement within a set at a point. -/
theorem ContMDiffWithinAt.clm_bundle_inverse
    (hϕ : CMDiffAt[s] n
      (fun m ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun (x : B) ↦ (E₁ x →L[𝕜] E₂ x)) (b m) (ϕ m)) x)
    (hx : (ϕ x).IsInvertible) :
    CMDiffAt[s] n
      (fun m ↦ TotalSpace.mk' (F₂ →L[𝕜] F₁) (E := fun (x : B) ↦ (E₂ x →L[𝕜] E₁ x)) (b m)
        (ϕ m).inverse) x := by
  simp only [contMDiffWithinAt_hom_bundle] at hϕ ⊢
  exact ⟨hϕ.1, ContMDiffWithinAt.inCoordinates_clm_inverse
    (b₁ := b) (b₂ := b) (ϕ := ϕ) hϕ.2 hx⟩

/-- Consider linear maps `ϕ m : E₁ (b m) → E₂ (b m)` depending `C^n` on `m`, over a base map
`b : M → B`, with `ϕ x` invertible. Then the fibrewise inverses `(ϕ m).inverse` depend `C^n` on
`m` at `x`.

We give here a version of this statement at a point. -/
theorem ContMDiffAt.clm_bundle_inverse
    (hϕ : CMDiffAt n
      (fun m ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun (x : B) ↦ (E₁ x →L[𝕜] E₂ x)) (b m) (ϕ m)) x)
    (hx : (ϕ x).IsInvertible) :
    CMDiffAt n
      (fun m ↦ TotalSpace.mk' (F₂ →L[𝕜] F₁) (E := fun (x : B) ↦ (E₂ x →L[𝕜] E₁ x)) (b m)
        (ϕ m).inverse) x :=
  ContMDiffWithinAt.clm_bundle_inverse hϕ hx

/-- Consider linear maps `ϕ m : E₁ (b m) → E₂ (b m)` depending `C^n` on `m`, over a base map
`b : M → B`, and invertible on `s`. Then the fibrewise inverses `(ϕ m).inverse` depend `C^n` on
`m` on `s`. -/
theorem ContMDiffOn.clm_bundle_inverse
    (hϕ : CMDiff[s] n
      (fun m ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun (x : B) ↦ (E₁ x →L[𝕜] E₂ x)) (b m) (ϕ m)))
    (hs : ∀ x ∈ s, (ϕ x).IsInvertible) :
    CMDiff[s] n
      (fun m ↦ TotalSpace.mk' (F₂ →L[𝕜] F₁) (E := fun (x : B) ↦ (E₂ x →L[𝕜] E₁ x)) (b m)
        (ϕ m).inverse) :=
  fun x hx ↦ (hϕ x hx).clm_bundle_inverse (hs x hx)

/-- Consider linear maps `ϕ m : E₁ (b m) → E₂ (b m)` depending `C^n` on `m`, over a base map
`b : M → B`, and all invertible. Then the fibrewise inverses `(ϕ m).inverse` depend `C^n` on
`m`. -/
theorem ContMDiff.clm_bundle_inverse
    (hϕ : CMDiff n
      (fun m ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun (x : B) ↦ (E₁ x →L[𝕜] E₂ x)) (b m) (ϕ m)))
    (hinv : ∀ x, (ϕ x).IsInvertible) :
    CMDiff n
      (fun m ↦ TotalSpace.mk' (F₂ →L[𝕜] F₁) (E := fun (x : B) ↦ (E₂ x →L[𝕜] E₁ x)) (b m)
        (ϕ m).inverse) :=
  fun x ↦ (hϕ x).clm_bundle_inverse (hinv x)

/-- Consider continuous linear equivalences `Φ m : E₁ (b m) ≃L[𝕜] E₂ (b m)` depending `C^n` on
`m`, over a base map `b : M → B`. Then their inverses depend `C^n` on `m`. -/
theorem ContMDiff.clm_bundle_equiv_symm {Φ : ∀ m, E₁ (b m) ≃L[𝕜] E₂ (b m)}
    (hΦ : CMDiff n (fun m ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun (x : B) ↦ (E₁ x →L[𝕜] E₂ x))
      (b m) (Φ m : E₁ (b m) →L[𝕜] E₂ (b m)))) :
    CMDiff n (fun m ↦ TotalSpace.mk' (F₂ →L[𝕜] F₁) (E := fun (x : B) ↦ (E₂ x →L[𝕜] E₁ x))
      (b m) ((Φ m).symm : E₂ (b m) →L[𝕜] E₁ (b m))) := by
  simpa only [ContinuousLinearMap.inverse_equiv] using
    hΦ.clm_bundle_inverse fun _ ↦ ContinuousLinearMap.isInvertible_equiv

end Inverse

namespace TauCeti

section BundleMap

variable {𝕜 B F₁ F₂ : Type*} [NontriviallyNormedField 𝕜] {n : WithTop ℕ∞}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {E₁ : B → Type*} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
  [∀ x, TopologicalSpace (E₁ x)] [TopologicalSpace (TotalSpace F₁ E₁)]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  {E₂ : B → Type*} [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
  [∀ x, TopologicalSpace (E₂ x)] [TopologicalSpace (TotalSpace F₂ E₂)]
  [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP] {HP : Type*} [TopologicalSpace HP]
  {IP : ModelWithCorners 𝕜 EP HP} {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]

/-- For a finite-dimensional model source, a family of fibrewise linear maps depending on a
parameter in a manifold `P`, that is a Hom-bundle section along the projection `P × B → B`, is
`C^n` at `(p, x)` exactly when the induced map `P × TotalSpace F₁ E₁ → TotalSpace F₂ E₂` is `C^n`
at every point `(p, v)` with `v` in the fibre over `x`. The target need not have finite rank. -/
theorem contMDiffAt_hom_bundle_prod_iff [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F₁]
    (ϕ : ∀ q : P × B, E₁ q.2 →L[𝕜] E₂ q.2) (q : P × B) :
    ContMDiffAt (IP.prod IB) (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
        (fun y : P × B ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun y ↦ E₁ y →L[𝕜] E₂ y) y.2
          (ϕ y)) q ↔
      ∀ v : E₁ q.2, ContMDiffAt (IP.prod (IB.prod 𝓘(𝕜, F₁))) (IB.prod 𝓘(𝕜, F₂)) n
        (fun p : P × TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ p.2.proj (ϕ (p.1, p.2.proj) p.2.snd))
        (q.1, ⟨q.2, v⟩) := by
  constructor
  · intro hϕ v
    have h : ContMDiffAt (IP.prod (IB.prod 𝓘(𝕜, F₁))) (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
        (fun p : P × TotalSpace F₁ E₁ ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂)
          (E := fun y ↦ E₁ y →L[𝕜] E₂ y) p.2.proj (ϕ (p.1, p.2.proj))) (q.1, ⟨q.2, v⟩) :=
      hϕ.comp (x := (q.1, (⟨q.2, v⟩ : TotalSpace F₁ E₁)))
        (contMDiffAt_fst.prodMk ((contMDiffAt_proj E₁).comp _ contMDiffAt_snd))
    exact h.clm_bundle_apply contMDiffAt_snd
  · intro hϕ
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_snd, contMDiffAt_clm_apply.2 fun w ↦ ?_⟩
    let e₁ := trivializationAt F₁ E₁ q.2
    let e₂ := trivializationAt F₂ E₂ q.2
    have h₁ : q.2 ∈ e₁.baseSet := mem_baseSet_trivializationAt F₁ E₁ q.2
    have h₂ : q.2 ∈ e₂.baseSet := mem_baseSet_trivializationAt F₂ E₂ q.2
    -- The section `y ↦ e₁.symm y w` is `C^n` near `q.2`: read in `e₁`, it is constant.
    have hs : ContMDiffAt IB (IB.prod 𝓘(𝕜, F₁)) n
        (fun y ↦ TotalSpace.mk' F₁ y (e₁.symm y w)) q.2 := by
      rw [contMDiffAt_section_iff]
      refine (contMDiffAt_const (c := w)).congr_of_eventuallyEq ?_
      filter_upwards [e₁.open_baseSet.mem_nhds h₁] with y hy
      exact congr(Prod.snd $(e₁.apply_mk_symm hy w))
    -- Applying the total-space map to this section, with the parameter, and reading the result
    -- in `e₂` gives the coordinate expression of `ϕ` applied to `w`.
    have ht := (contMDiffAt_totalSpace_iff.1 ((hϕ (e₁.symm q.2 w)).comp q
      (contMDiffAt_fst.prodMk (hs.comp q contMDiffAt_snd)))).2
    refine ht.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (e₁.open_baseSet.mem_nhds h₁), continuous_snd.continuousAt.preimage_mem_nhds
      (e₂.open_baseSet.mem_nhds h₂)] with y hy₁ hy₂
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
    rw [e₁.symmL_apply hy₁, Trivialization.continuousLinearMapAt_apply_of_mem 𝕜 _ hy₂]
    -- `TotalSpace.mk'` is the total-space constructor; the second component of
    -- `e₂` applied to this point is precisely its fibre coordinate.
    rfl

/-- For a finite-dimensional model source, a family of fibrewise linear maps depending on a
parameter in a manifold `P` is a `C^n` Hom-bundle section along the projection `P × B → B`
exactly when the induced map `P × TotalSpace F₁ E₁ → TotalSpace F₂ E₂` is `C^n`. -/
theorem contMDiff_hom_bundle_prod_iff [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F₁]
    (ϕ : ∀ q : P × B, E₁ q.2 →L[𝕜] E₂ q.2) :
    ContMDiff (IP.prod IB) (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
        (fun y : P × B ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun y ↦ E₁ y →L[𝕜] E₂ y) y.2
          (ϕ y)) ↔
      ContMDiff (IP.prod (IB.prod 𝓘(𝕜, F₁))) (IB.prod 𝓘(𝕜, F₂)) n
        (fun p : P × TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ p.2.proj (ϕ (p.1, p.2.proj) p.2.snd)) :=
  ⟨fun hϕ p ↦ (contMDiffAt_hom_bundle_prod_iff ϕ (p.1, p.2.proj)).1 (hϕ _) p.2.snd,
    fun hϕ q ↦ (contMDiffAt_hom_bundle_prod_iff ϕ q).2 fun v ↦ hϕ (q.1, ⟨q.2, v⟩)⟩

/-- For a finite-dimensional model source, a family of fibrewise linear maps is a Hom-bundle
section which is `C^n` at `x` exactly when the induced map of total spaces is `C^n` at every
point of the fibre over `x`. The target need not have finite rank. -/
theorem contMDiffAt_hom_bundle_iff [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F₁]
    (ϕ : ∀ x, E₁ x →L[𝕜] E₂ x) (x : B) :
    ContMDiffAt IB (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
        (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun y ↦ E₁ y →L[𝕜] E₂ y) y (ϕ y)) x ↔
      ∀ v : E₁ x, ContMDiffAt (IB.prod 𝓘(𝕜, F₁)) (IB.prod 𝓘(𝕜, F₂)) n
        (fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ p.proj (ϕ p.proj p.snd)) ⟨x, v⟩ := by
  -- This is the case of a family that does not depend on its parameter, taken in `B` itself.
  have h := contMDiffAt_hom_bundle_prod_iff (IB := IB) (IP := IB) (n := n) (F₁ := F₁) (F₂ := F₂)
    (fun q : B × B ↦ ϕ q.2) (x, x)
  refine ⟨fun hϕ v ↦ ?_, fun hϕ ↦ ?_⟩
  · exact (h.1 (hϕ.comp (x, x) contMDiffAt_snd) v).comp (x := (⟨x, v⟩ : TotalSpace F₁ E₁))
      (contMDiffAt_const.prodMk contMDiffAt_id)
  · exact (h.2 fun v ↦ (hϕ v).comp (x := ((x, ⟨x, v⟩) : B × TotalSpace F₁ E₁)) contMDiffAt_snd).comp
      x (contMDiffAt_const.prodMk contMDiffAt_id)

/-- For a finite-dimensional model source, a family of fibrewise linear maps is a `C^n` section
of the Hom bundle exactly when the induced map of total spaces is `C^n`. This is the `C^n`
counterpart of `TauCeti.continuous_hom_bundle_iff`; the target need not have finite rank. -/
theorem contMDiff_hom_bundle_iff [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F₁]
    (ϕ : ∀ x, E₁ x →L[𝕜] E₂ x) :
    ContMDiff IB (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
        (fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun y ↦ E₁ y →L[𝕜] E₂ y) x (ϕ x)) ↔
      ContMDiff (IB.prod 𝓘(𝕜, F₁)) (IB.prod 𝓘(𝕜, F₂)) n
        (fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ p.proj (ϕ p.proj p.snd)) :=
  ⟨fun hϕ p ↦ (contMDiffAt_hom_bundle_iff ϕ p.proj).1 (hϕ p.proj) p.snd,
    fun hϕ x ↦ (contMDiffAt_hom_bundle_iff ϕ x).2 fun v ↦ hϕ ⟨x, v⟩⟩

omit [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)] in
/-- For a finite-dimensional model source, post-composition with a `C^n` family of fibrewise
linear maps `ϕ x : E₁ x →L E₂ x` is `C^n` on the total spaces of the Hom bundles out of any
vector bundle `W`. -/
theorem contMDiff_clm_bundle_postcomp [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F₁]
    [∀ x, IsTopologicalAddGroup (E₁ x)] [∀ x, ContinuousSMul 𝕜 (E₁ x)]
    [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {W : B → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)]
    [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace G W)]
    [FiberBundle G W] [VectorBundle 𝕜 G W]
    (ϕ : ∀ x, E₁ x →L[𝕜] E₂ x)
    (hϕ : ContMDiff (IB.prod 𝓘(𝕜, F₁)) (IB.prod 𝓘(𝕜, F₂)) n
      (fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ p.proj (ϕ p.proj p.snd))) :
    ContMDiff (IB.prod 𝓘(𝕜, G →L[𝕜] F₁)) (IB.prod 𝓘(𝕜, G →L[𝕜] F₂)) n
      (fun p : TotalSpace (G →L[𝕜] F₁) (fun x ↦ W x →L[𝕜] E₁ x) ↦
        TotalSpace.mk' (G →L[𝕜] F₂) (E := fun x ↦ W x →L[𝕜] E₂ x)
          p.proj ((ϕ p.proj).comp p.snd)) := by
  have hA : ContMDiff (IB.prod 𝓘(𝕜, G →L[𝕜] F₁)) (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun p : TotalSpace (G →L[𝕜] F₁) (fun x ↦ W x →L[𝕜] E₁ x) ↦
        TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun x ↦ E₁ x →L[𝕜] E₂ x) p.proj (ϕ p.proj)) :=
    -- The Hom field of `ϕ`, read along the projection.
    ((contMDiff_hom_bundle_iff ϕ).2 hϕ).comp (contMDiff_proj _)
  have hC : ContMDiff (IB.prod 𝓘(𝕜, G →L[𝕜] F₁)) (IB.prod 𝓘(𝕜, G →L[𝕜] F₁)) n
      (fun p : TotalSpace (G →L[𝕜] F₁) (fun x ↦ W x →L[𝕜] E₁ x) ↦
        TotalSpace.mk' (G →L[𝕜] F₁) (E := fun x ↦ W x →L[𝕜] E₁ x) p.proj p.snd) :=
    contMDiff_id
  exact hA.clm_bundle_comp (V₃ := E₂) hC

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F₁]

section

omit [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)]

/-- A `C^n` fibrewise linear equivalence with finite-dimensional model source has a `C^n`
inverse on total spaces. -/
theorem contMDiff_bundle_symm (e : ∀ x, E₁ x ≃L[𝕜] E₂ x)
    (he : ContMDiff (IB.prod 𝓘(𝕜, F₁)) (IB.prod 𝓘(𝕜, F₂)) n
      (fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ p.proj (e p.proj p.snd))) :
    ContMDiff (IB.prod 𝓘(𝕜, F₂)) (IB.prod 𝓘(𝕜, F₁)) n
      (fun p : TotalSpace F₂ E₂ ↦ TotalSpace.mk' F₁ p.proj ((e p.proj).symm p.snd)) := by
  let := FiniteDimensional.completeSpace 𝕜 F₁
  have : ∀ x, IsTopologicalAddGroup (E₁ x) := VectorBundle.isTopologicalAddGroup 𝕜 F₁ E₁
  have : ∀ x, ContinuousSMul 𝕜 (E₁ x) := VectorBundle.continuousSMul 𝕜 F₁ E₁
  have : ∀ x, IsTopologicalAddGroup (E₂ x) := VectorBundle.isTopologicalAddGroup 𝕜 F₂ E₂
  have : ∀ x, ContinuousSMul 𝕜 (E₂ x) := VectorBundle.continuousSMul 𝕜 F₂ E₂
  have h := (contMDiff_hom_bundle_iff (fun x ↦ (e x).toContinuousLinearMap)).2 he
  have hi := h.clm_bundle_inverse fun x ↦ ContinuousLinearMap.isInvertible_equiv
  have ha := (hi.comp (contMDiff_proj E₂)).clm_bundle_apply contMDiff_id
  simpa only [ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe] using ha

/-- The `C^n` diffeomorphism of total spaces induced by a `C^n` family of fibrewise linear
equivalences, with finite-dimensional model source. Smoothness of the inverse is automatic. -/
def bundleDiffeomorph (e : ∀ x, E₁ x ≃L[𝕜] E₂ x)
    (he : ContMDiff (IB.prod 𝓘(𝕜, F₁)) (IB.prod 𝓘(𝕜, F₂)) n
      (fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ p.proj (e p.proj p.snd))) :
    TotalSpace F₁ E₁ ≃ₘ^n⟮IB.prod 𝓘(𝕜, F₁), IB.prod 𝓘(𝕜, F₂)⟯ TotalSpace F₂ E₂ where
  toFun p := ⟨p.proj, e p.proj p.snd⟩
  invFun p := ⟨p.proj, (e p.proj).symm p.snd⟩
  left_inv p := by simp
  right_inv p := by simp
  contMDiff_toFun := he
  contMDiff_invFun := contMDiff_bundle_symm e he

section

variable (e : ∀ x, E₁ x ≃L[𝕜] E₂ x)
  (he : ContMDiff (IB.prod 𝓘(𝕜, F₁)) (IB.prod 𝓘(𝕜, F₂)) n
    (fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ p.proj (e p.proj p.snd)))

@[simp]
theorem bundleDiffeomorph_apply (p : TotalSpace F₁ E₁) :
    bundleDiffeomorph e he p = ⟨p.proj, e p.proj p.snd⟩ :=
  (rfl)

@[simp]
theorem bundleDiffeomorph_symm_apply (p : TotalSpace F₂ E₂) :
    (bundleDiffeomorph e he).symm p = ⟨p.proj, (e p.proj).symm p.snd⟩ :=
  (rfl)

/-- The underlying homeomorphism of `bundleDiffeomorph` is `bundleHomeomorph`. -/
@[simp]
theorem toHomeomorph_bundleDiffeomorph :
    (bundleDiffeomorph e he).toHomeomorph = bundleHomeomorph e he.continuous :=
  Homeomorph.ext fun p ↦ by simp

end

end

section

variable (e : ∀ x, E₁ x ≃L[𝕜] E₂ x)
  (he : ContMDiff IB (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n (fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂)
    (E := fun y ↦ E₁ y →L[𝕜] E₂ y) x (e x).toContinuousLinearMap))

/-- The `C^n` diffeomorphism of total spaces induced by a family of fibrewise continuous linear
equivalences whose underlying continuous linear maps form a `C^n` Hom-bundle section. -/
def bundleDiffeomorphOfHom :
    TotalSpace F₁ E₁ ≃ₘ^n⟮IB.prod 𝓘(𝕜, F₁), IB.prod 𝓘(𝕜, F₂)⟯ TotalSpace F₂ E₂ :=
  bundleDiffeomorph e
    (((contMDiff_hom_bundle_iff (IB := IB) (fun x ↦ (e x).toContinuousLinearMap)).1 he).congr
      fun _ ↦ rfl)

@[simp] theorem bundleDiffeomorphOfHom_apply (p : TotalSpace F₁ E₁) :
    bundleDiffeomorphOfHom e he p = ⟨p.proj, e p.proj p.snd⟩ := (rfl)

@[simp] theorem bundleDiffeomorphOfHom_symm_apply (p : TotalSpace F₂ E₂) :
    (bundleDiffeomorphOfHom e he).symm p = ⟨p.proj, (e p.proj).symm p.snd⟩ := (rfl)

/-- The underlying homeomorphism of `bundleDiffeomorphOfHom` is `bundleHomeomorphOfHom`. -/
@[simp] theorem toHomeomorph_bundleDiffeomorphOfHom :
    (bundleDiffeomorphOfHom e he).toHomeomorph = bundleHomeomorphOfHom e he.continuous :=
  Homeomorph.ext fun p ↦ by simp

end

omit [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)] in
/-- For a finite-dimensional model source, a family of fibrewise linear maps is realized by a
`C^n` diffeomorphism of total spaces exactly when the induced map of total spaces is `C^n` and
every fibre map is bijective. -/
theorem exists_bundleDiffeomorph_iff (ϕ : ∀ x, E₁ x →L[𝕜] E₂ x) :
    (∃ Φ : TotalSpace F₁ E₁ ≃ₘ^n⟮IB.prod 𝓘(𝕜, F₁), IB.prod 𝓘(𝕜, F₂)⟯ TotalSpace F₂ E₂,
        ⇑Φ = fun p ↦ TotalSpace.mk' F₂ p.proj (ϕ p.proj p.snd)) ↔
      ContMDiff (IB.prod 𝓘(𝕜, F₁)) (IB.prod 𝓘(𝕜, F₂)) n
          (fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ p.proj (ϕ p.proj p.snd)) ∧
        ∀ x, Function.Bijective (ϕ x) := by
  refine ⟨fun ⟨Φ, hΦ⟩ ↦ ⟨hΦ ▸ Φ.contMDiff, bijective_totalSpace_map_iff.1 (hΦ ▸ Φ.bijective)⟩,
    fun ⟨hϕ, hbij⟩ ↦ ?_⟩
  -- A bijective fibre map is an isomorphism, since the fibres are finite-dimensional.
  have h (x : B) : ∃ e : E₁ x ≃L[𝕜] E₂ x, ⇑e = ϕ x := by
    have := VectorBundle.isTopologicalAddGroup 𝕜 F₁ E₁ x
    have := VectorBundle.continuousSMul 𝕜 F₁ E₁ x
    have := VectorBundle.isTopologicalAddGroup 𝕜 F₂ E₂ x
    have := VectorBundle.continuousSMul 𝕜 F₂ E₂ x
    let := FiberBundle.t2Space F₁ E₁ x
    let := FiberBundle.t2Space F₂ E₂ x
    let := VectorBundle.finiteDimensional 𝕜 F₁ E₁ x
    exact ⟨(LinearEquiv.ofBijective (ϕ x).toLinearMap (hbij x)).toContinuousLinearEquiv, rfl⟩
  choose e he using h
  exact ⟨bundleDiffeomorph e (hϕ.congr fun p ↦ by simp [he]), funext fun p ↦ by simp [he]⟩

end BundleMap

section TangentEndomorphism

variable {𝕜 E H M EP HP P EN HN N : Type*} [NontriviallyNormedField 𝕜] {n : WithTop ℕ∞}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup EP] [NormedSpace 𝕜 EP] [TopologicalSpace HP]
  {IP : ModelWithCorners 𝕜 EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  [NormedAddCommGroup EN] [NormedSpace 𝕜 EN] [TopologicalSpace HN]
  {IN : ModelWithCorners 𝕜 EN HN} [TopologicalSpace N] [ChartedSpace HN N]

/-- **A family of tangent endomorphisms read at a fixed base point.** Let `A` be a family of
endomorphisms of the tangent spaces of `M`, depending on a parameter in a manifold `P`, which is a
`C^n` section of the endomorphism bundle of `T M` along the projection `P × M → M`. Then for a
`C^n` map `c : N → P` and a fixed base point `x`, the endomorphisms `A (c u, x)` of `T_x M`, which
is the model space `E` by definition, depend `C^n` on `u`. -/
theorem contMDiff_apply_prodMk_const_of_contMDiff_hom_bundle
    (A : ∀ q : P × M, TangentSpace I q.2 →L[𝕜] TangentSpace I q.2)
    (hA : ContMDiff (IP.prod I) (I.prod 𝓘(𝕜, E →L[𝕜] E)) n
      (fun q ↦ TotalSpace.mk' (E →L[𝕜] E)
        (E := fun x : M ↦ TangentSpace I x →L[𝕜] TangentSpace I x) q.2 (A q)))
    {c : N → P} (hc : ContMDiff IN IP n c) (x : M) :
    -- `T_x M` is `E` by definition, which `show` exposes to the model `𝓘(𝕜, E →L[𝕜] E)`.
    ContMDiff IN 𝓘(𝕜, E →L[𝕜] E) n fun u ↦ show E →L[𝕜] E from A (c u, x) := by
  intro u₀
  have h := (contMDiffAt_hom_bundle _).1
    ((hA.comp (f := fun u ↦ (c u, x)) (hc.prodMk contMDiff_const)) u₀)
  -- Read in the chart at `x`, the section over the constant base point `x` is `A` itself.
  exact h.2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦
    (Manifold.inTangentCoordinates_eq_self_of_eq (I := I) (I' := I) (fun _ ↦ x) (fun _ ↦ x)
      (fun u ↦ A (c u, x)) (x₀ := u₀) (x := u) rfl rfl).symm)

end TangentEndomorphism

end TauCeti

section Composition

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EB EM : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
  {HB HM : Type*} [TopologicalSpace HB] [TopologicalSpace HM]
  {IB : ModelWithCorners 𝕜 EB HB} {IM : ModelWithCorners 𝕜 EM HM}
  {B M : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  [TopologicalSpace M] [ChartedSpace HM M]
  {F₁ F₂ F₃ : Type*}
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [NormedAddCommGroup F₃] [NormedSpace 𝕜 F₃]
  {V₁ V₂ V₃ : B → Type*}
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module 𝕜 (V₁ x)] [∀ x, TopologicalSpace (V₁ x)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module 𝕜 (V₂ x)] [∀ x, TopologicalSpace (V₂ x)]
  [∀ x, AddCommGroup (V₃ x)] [∀ x, Module 𝕜 (V₃ x)] [∀ x, TopologicalSpace (V₃ x)]
  [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul 𝕜 (V₂ x)]
  [∀ x, IsTopologicalAddGroup (V₃ x)] [∀ x, ContinuousSMul 𝕜 (V₃ x)]
  [TopologicalSpace (TotalSpace F₁ V₁)] [TopologicalSpace (TotalSpace F₂ V₂)]
  [TopologicalSpace (TotalSpace F₃ V₃)]
  [FiberBundle F₁ V₁] [VectorBundle 𝕜 F₁ V₁]
  [FiberBundle F₂ V₂] [VectorBundle 𝕜 F₂ V₂]
  [FiberBundle F₃ V₃] [VectorBundle 𝕜 F₃ V₃]
  {b : M → B} {s : Set M} {x : M}
  {A : ∀ y, V₁ (b y) →L[𝕜] V₂ (b y)}
  {C : ∀ y, V₂ (b y) →L[𝕜] V₃ (b y)}

/-- Composition of differentiable Hom-bundle sections is differentiable within a set.
The families may lie over a varying base map, and no finite-rank assumption is needed. -/
theorem MDifferentiableWithinAt.clm_bundle_comp
    (hC : MDifferentiableWithinAt IM (IB.prod 𝓘(𝕜, F₂ →L[𝕜] F₃))
      (fun y ↦ TotalSpace.mk' (F₂ →L[𝕜] F₃)
        (E := fun z ↦ V₂ z →L[𝕜] V₃ z) (b y) (C y)) s x)
    (hA : MDifferentiableWithinAt IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂))
      (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂)
        (E := fun z ↦ V₁ z →L[𝕜] V₂ z) (b y) (A y)) s x) :
    MDifferentiableWithinAt IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₃))
      (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₃)
        (E := fun z ↦ V₁ z →L[𝕜] V₃ z) (b y) ((C y).comp (A y))) s x := by
  simp only [mdifferentiableWithinAt_hom_bundle] at hC hA ⊢
  have h₂ := mem_baseSet_trivializationAt F₂ V₂ (b x)
  refine ⟨hA.1, (hC.2.clm_comp hA.2).congr_of_eventuallyEq ?_
    (ContinuousLinearMap.inCoordinates_comp _ _ h₂)⟩
  filter_upwards [hA.1.continuousWithinAt.preimage_mem_nhdsWithin
    ((trivializationAt F₂ V₂ (b x)).open_baseSet.mem_nhds h₂)] with y hy
  exact ContinuousLinearMap.inCoordinates_comp _ _ hy

/-- Composition of Hom-bundle sections differentiable at a point is differentiable there. -/
theorem MDifferentiableAt.clm_bundle_comp
    (hC : MDifferentiableAt IM (IB.prod 𝓘(𝕜, F₂ →L[𝕜] F₃))
      (fun y ↦ TotalSpace.mk' (F₂ →L[𝕜] F₃)
        (E := fun z ↦ V₂ z →L[𝕜] V₃ z) (b y) (C y)) x)
    (hA : MDifferentiableAt IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂))
      (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂)
        (E := fun z ↦ V₁ z →L[𝕜] V₂ z) (b y) (A y)) x) :
    MDifferentiableAt IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₃))
      (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₃)
        (E := fun z ↦ V₁ z →L[𝕜] V₃ z) (b y) ((C y).comp (A y))) x :=
  MDifferentiableWithinAt.clm_bundle_comp hC hA

end Composition

namespace TauCeti

section ConstantCoordinates

variable {𝕜 B EB HB F₁ F₂ : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [ChartedSpace HB B]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {E₁ E₂ : B → Type*} [∀ x, TopologicalSpace (E₁ x)] [∀ x, TopologicalSpace (E₂ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [TopologicalSpace (TotalSpace F₂ E₂)]
  [FiberBundle F₁ E₁] [FiberBundle F₂ E₂] {n : ℕ∞ω}

/-- A fibrewise map whose expression in the preferred trivializations at every point `a` is a
family of continuous linear maps of the model fibres, `C^n` at `a`, is `C^n` on total spaces. -/
theorem contMDiff_bundleMap_of_contMDiffAt_coordinates (φ : ∀ x, E₁ x → E₂ x)
    (hφ : ∀ a, ∃ Ψ : B → F₁ →L[𝕜] F₂, ContMDiffAt IB 𝓘(𝕜, F₁ →L[𝕜] F₂) n Ψ a ∧
      ∀ x ∈ (trivializationAt F₁ E₁ a).baseSet ∩ (trivializationAt F₂ E₂ a).baseSet, ∀ v,
        (trivializationAt F₂ E₂ a ⟨x, φ x v⟩).2 = Ψ x (trivializationAt F₁ E₁ a ⟨x, v⟩).2) :
    ContMDiff (IB.prod 𝓘(𝕜, F₁)) (IB.prod 𝓘(𝕜, F₂)) n
      (fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ (E := E₂) p.proj (φ p.proj p.snd)) := by
  intro p
  obtain ⟨Ψ, hΨ, hΨφ⟩ := hφ p.proj
  have hU : (trivializationAt F₁ E₁ p.proj).baseSet ∩ (trivializationAt F₂ E₂ p.proj).baseSet ∈
      𝓝 p.proj :=
    ((trivializationAt F₁ E₁ p.proj).open_baseSet.inter
      (trivializationAt F₂ E₂ p.proj).open_baseSet).mem_nhds
        ⟨mem_baseSet_trivializationAt F₁ E₁ p.proj, mem_baseSet_trivializationAt F₂ E₂ p.proj⟩
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_proj _, ?_⟩
  have hc := (Bundle.contMDiffAt_totalSpace_iff.mp
    (contMDiffAt_id (I := IB.prod 𝓘(𝕜, F₁)) (x := p) (n := n))).2
  refine ((hΨ.comp p (contMDiffAt_proj _)).clm_apply hc).congr_of_eventuallyEq ?_
  filter_upwards [(FiberBundle.continuous_proj F₁ E₁).continuousAt.preimage_mem_nhds hU] with q hq
  exact hΨφ q.proj hq q.snd

/-- A fibrewise map whose expression in the preferred trivializations at every point `a` is a
family of continuous linear maps of the model fibres, `C^n` on the common base set at `a`, is
`C^n` on total spaces. -/
theorem contMDiff_bundleMap_of_contMDiffOn_coordinates (φ : ∀ x, E₁ x → E₂ x)
    (hφ : ∀ a, ∃ Ψ : B → F₁ →L[𝕜] F₂, ContMDiffOn IB 𝓘(𝕜, F₁ →L[𝕜] F₂) n Ψ
        ((trivializationAt F₁ E₁ a).baseSet ∩ (trivializationAt F₂ E₂ a).baseSet) ∧
      ∀ x ∈ (trivializationAt F₁ E₁ a).baseSet ∩ (trivializationAt F₂ E₂ a).baseSet, ∀ v,
        (trivializationAt F₂ E₂ a ⟨x, φ x v⟩).2 = Ψ x (trivializationAt F₁ E₁ a ⟨x, v⟩).2) :
    ContMDiff (IB.prod 𝓘(𝕜, F₁)) (IB.prod 𝓘(𝕜, F₂)) n
      (fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ (E := E₂) p.proj (φ p.proj p.snd)) :=
  contMDiff_bundleMap_of_contMDiffAt_coordinates φ fun a ↦ by
    obtain ⟨Ψ, hΨ, hΨφ⟩ := hφ a
    exact ⟨Ψ, hΨ.contMDiffAt (((trivializationAt F₁ E₁ a).open_baseSet.inter
      (trivializationAt F₂ E₂ a).open_baseSet).mem_nhds
        ⟨mem_baseSet_trivializationAt F₁ E₁ a, mem_baseSet_trivializationAt F₂ E₂ a⟩), hΨφ⟩

/-- A fibrewise map with a fixed continuous-linear expression in preferred native frames
is smooth on total spaces. -/
theorem contMDiff_bundleMap_of_constant_coordinates
    (φ : ∀ x, E₁ x → E₂ x) (A : F₁ →L[𝕜] F₂)
    (hφ : ∀ a x, x ∈ (trivializationAt F₁ E₁ a).baseSet ∩
        (trivializationAt F₂ E₂ a).baseSet → ∀ v,
      (trivializationAt F₂ E₂ a ⟨x, φ x v⟩).2 =
        A (trivializationAt F₁ E₁ a ⟨x, v⟩).2) :
    ContMDiff (IB.prod 𝓘(𝕜, F₁)) (IB.prod 𝓘(𝕜, F₂)) n
      (fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ (E := E₂) p.proj (φ p.proj p.snd)) :=
  contMDiff_bundleMap_of_contMDiffOn_coordinates φ fun a ↦ ⟨fun _ ↦ A, contMDiffOn_const, hφ a⟩

/-- A fibrewise map which, in the preferred trivializations at every point `a`, reads as
`e₂.symm x (Ψ x u) = φ x (e₁.symm x u)` for a family `Ψ` of continuous linear maps of the model
fibres which is `C^n` on the common base set at `a`, is `C^n` on total spaces. This is
`contMDiff_bundleMap_of_contMDiffOn_coordinates` with the expression read through the inverses of
the trivializations. -/
theorem contMDiff_bundleMap_of_contMDiffOn_symm [∀ x, Zero (E₁ x)] [∀ x, Zero (E₂ x)]
    (φ : ∀ x, E₁ x → E₂ x)
    (hφ : ∀ a, ∃ Ψ : B → F₁ →L[𝕜] F₂, ContMDiffOn IB 𝓘(𝕜, F₁ →L[𝕜] F₂) n Ψ
        ((trivializationAt F₁ E₁ a).baseSet ∩ (trivializationAt F₂ E₂ a).baseSet) ∧
      ∀ x ∈ (trivializationAt F₁ E₁ a).baseSet ∩ (trivializationAt F₂ E₂ a).baseSet, ∀ u,
        (trivializationAt F₂ E₂ a).symm x (Ψ x u) = φ x ((trivializationAt F₁ E₁ a).symm x u)) :
    ContMDiff (IB.prod 𝓘(𝕜, F₁)) (IB.prod 𝓘(𝕜, F₂)) n
      (fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ (E := E₂) p.proj (φ p.proj p.snd)) := by
  refine contMDiff_bundleMap_of_contMDiffOn_coordinates φ fun a ↦ ?_
  obtain ⟨Ψ, hΨ, hΨφ⟩ := hφ a
  refine ⟨Ψ, hΨ, fun x hx v ↦ ?_⟩
  have hv := hΨφ x hx (trivializationAt F₁ E₁ a ⟨x, v⟩).2
  rw [Trivialization.symm_apply_apply_mk _ hx.1] at hv
  rw [← hv, Trivialization.apply_mk_symm _ hx.2]

end ConstantCoordinates

/-- **The bundle map defined by finitely many sections.** `C^n` sections `t j` of a vector bundle
`W` over a complete field `𝕜` define a `C^n` bundle map `(x, c) ↦ ∑ j, c j • t j x` from the trivial
bundle with fibre `𝕜ᵐ` to `W`. For `𝕜 = ℂ` the bundle map of finitely many holomorphic sections is
holomorphic. -/
theorem contMDiff_hom_sum_smulRight {𝕜 Y K N G : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [TopologicalSpace K]
    {J : ModelWithCorners 𝕜 Y K} [TopologicalSpace N] [ChartedSpace K N] {n : ℕ∞ω}
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {W : N → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
    [∀ x, Module 𝕜 (W x)] [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
    [∀ x, ContinuousSMul 𝕜 (W x)] [FiberBundle G W] [VectorBundle 𝕜 G W] {m : ℕ}
    {t : Fin m → ∀ x, W x}
    (ht : ∀ j, ContMDiff J (J.prod 𝓘(𝕜, G)) n fun x ↦ TotalSpace.mk' G x (t j x)) :
    ContMDiff J (J.prod 𝓘(𝕜, (Fin m → 𝕜) →L[𝕜] G)) n fun x ↦
      TotalSpace.mk' ((Fin m → 𝕜) →L[𝕜] G) (E := fun x ↦ Trivial N (Fin m → 𝕜) x →L[𝕜] W x) x
        (∑ j,
          (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin m ↦ 𝕜) j).smulRight (t j x)) := by
  refine ContMDiff.sum_section
    (V := fun x ↦ Trivial N (Fin m → 𝕜) x →L[𝕜] W x) fun j _ ↦ (contMDiff_hom_bundle_iff _).2 ?_
  have hj : ContMDiff (J.prod 𝓘(𝕜, Fin m → 𝕜)) 𝓘(𝕜, 𝕜) n
      fun p : TotalSpace (Fin m → 𝕜) (Trivial N (Fin m → 𝕜)) ↦ p.snd j :=
    (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin m ↦ 𝕜) j).contMDiff.comp
      Bundle.Trivial.contMDiff_snd
  exact ContMDiff.smul_totalSpace hj ((ht j).comp (contMDiff_proj _))

section FibreMapFamily

variable {𝕜 : Type*} [RCLike 𝕜]
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {J : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  {EB₁ HB₁ : Type*} [NormedAddCommGroup EB₁] [NormedSpace ℝ EB₁] [TopologicalSpace HB₁]
  {IB₁ : ModelWithCorners ℝ EB₁ HB₁} {B₁ : Type*} [TopologicalSpace B₁] [ChartedSpace HB₁ B₁]
  {EB₂ HB₂ : Type*} [NormedAddCommGroup EB₂] [NormedSpace ℝ EB₂] [TopologicalSpace HB₂]
  {IB₂ : ModelWithCorners ℝ EB₂ HB₂} {B₂ : Type*} [TopologicalSpace B₂] [ChartedSpace HB₂ B₂]
  {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [NormedSpace ℝ F₁]
  [IsScalarTower ℝ 𝕜 F₁] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [NormedSpace ℝ F₂]
  [IsScalarTower ℝ 𝕜 F₂]
  {E₁ : B₁ → Type*} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
  [∀ x, TopologicalSpace (E₁ x)] [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁]
  [VectorBundle 𝕜 F₁ E₁]
  {E₂ : B₂ → Type*} [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
  [∀ x, TopologicalSpace (E₂ x)] [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂]
  [VectorBundle 𝕜 F₂ E₂] {n : ℕ∞ω}

/-- Let `A q : E₁ (a q) → E₂ (c q)` be `𝕜`-linear maps between fibres of two vector bundles over
real manifolds, parametrized by a real manifold `N`, whose expressions in the preferred
trivializations at `a q₀` and `c q₀` are `C^n` at `q₀` for each fixed vector of the
finite-dimensional source model fibre. If `c` and the family of vectors `v q ∈ E₁ (a q)` are
`C^n` at `q₀`, then so is `q ↦ A q (v q)`, as a map to the total space of `E₂`. -/
theorem contMDiffAt_mk_apply_of_symmL [FiniteDimensional 𝕜 F₁] {a : N → B₁} {c : N → B₂}
    {A : ∀ q, E₁ (a q) →L[𝕜] E₂ (c q)} {v : ∀ q, E₁ (a q)} {q₀ : N}
    (hA : ∀ w : F₁, ContMDiffAt J 𝓘(ℝ, F₂) n
      (fun q ↦ (trivializationAt F₂ E₂ (c q₀)).continuousLinearMapAt 𝕜 (c q)
        (A q ((trivializationAt F₁ E₁ (a q₀)).symmL 𝕜 (a q) w))) q₀)
    (hc : ContMDiffAt J IB₂ n c q₀)
    (hv : ContMDiffAt J (IB₁.prod 𝓘(ℝ, F₁)) n (fun q ↦ TotalSpace.mk' F₁ (a q) (v q)) q₀) :
    ContMDiffAt J (IB₂.prod 𝓘(ℝ, F₂)) n (fun q ↦ TotalSpace.mk' F₂ (c q) (A q (v q))) q₀ := by
  obtain ⟨ha, hw⟩ := Bundle.contMDiffAt_totalSpace_iff.1 hv
  refine Bundle.contMDiffAt_totalSpace_iff.2 ⟨hc, ?_⟩
  set t := trivializationAt F₁ E₁ (a q₀)
  set t' := trivializationAt F₂ E₂ (c q₀)
  have : FiniteDimensional ℝ F₁ := FiniteDimensional.trans ℝ 𝕜 F₁
  -- The chart expressions of the fibre maps, as real-linear maps, depend smoothly on `q` because
  -- their values at each fixed vector do.
  let X : N → F₁ →L[ℝ] F₂ := fun q ↦
    (t'.continuousLinearMapAt 𝕜 (c q) ∘L A q ∘L t.symmL 𝕜 (a q)).restrictScalars ℝ
  have hXv (q : N) (w : F₁) :
      X q w = t'.continuousLinearMapAt 𝕜 (c q) (A q (t.symmL 𝕜 (a q) w)) := by
    simp only [X, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.comp_apply]
  have hX : ContMDiffAt J 𝓘(ℝ, F₁ →L[ℝ] F₂) n X q₀ :=
    contMDiffAt_clm_apply.2 fun w ↦ by simpa only [hXv] using hA w
  refine (hX.clm_apply hw).congr_of_eventuallyEq ?_
  filter_upwards [ha.continuousAt.preimage_mem_nhds
      (t.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F₁ E₁ _)),
    hc.continuousAt.preimage_mem_nhds
      (t'.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F₂ E₂ _))] with q hq hq'
  -- In the chart `t'`, the image vector is the chart expression applied to the coordinates in `t`.
  have hvq : v q = t.symmL 𝕜 (a q) (t (TotalSpace.mk' F₁ (a q) (v q))).2 := by
    rw [t.symmL_apply hq]
    exact (t.symm_apply_apply_mk hq _).symm
  rw [← t'.continuousLinearMapAt_apply_of_mem 𝕜 hq', hXv, ← hvq]

end FibreMapFamily

end TauCeti

section Trace

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E H M EB HB B : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {n : ℕ∞ω} {s : Set M} {x : M} {b : M → B}
  {A : ∀ y, V (b y) →L[𝕜] V (b y)}

/-- Taking the ordinary trace preserves the regularity of an endomorphism family within a
set, along a base map. No differentiability of the bundle transition maps is needed, and the model
fibre need not be finite-dimensional: if it is not, every fibre trace is `0` by convention. -/
theorem ContMDiffWithinAt.trace_clm_bundle
    (hA : ContMDiffWithinAt I (IB.prod 𝓘(𝕜, F →L[𝕜] F)) n
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] F) (E := fun z ↦ V z →L[𝕜] V z)
        (b y) (A y)) s x) :
    ContMDiffWithinAt I 𝓘(𝕜) n (fun y ↦ LinearMap.trace 𝕜 (V (b y)) (A y).toLinearMap) s x := by
  by_cases hF : FiniteDimensional 𝕜 F
  · obtain ⟨hb, hcoord⟩ := (contMDiffWithinAt_hom_bundle _).mp hA
    let e := trivializationAt F V (b x)
    have htrace {y : M} (hy : b y ∈ e.baseSet) :
        TauCeti.traceCLM 𝕜 F
          (ContinuousLinearMap.inCoordinates F V F V (b x) (b y) (b x) (b y) (A y)) =
          LinearMap.trace 𝕜 (V (b y)) (A y).toLinearMap := by
      rw [ContinuousLinearMap.inCoordinates_eq_conjContinuousAlgEquiv hy, TauCeti.traceCLM_apply]
      exact LinearMap.trace_conj' (A y).toLinearMap
        (e.continuousLinearEquivAt 𝕜 (b y) hy).toLinearEquiv
    have ht := (contMDiffWithinAt_const (c := TauCeti.traceCLM 𝕜 F)).clm_apply hcoord
    refine ht.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hb.continuousWithinAt.preimage_mem_nhdsWithin
        (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V (b x)))] with y hy
      exact (htrace hy).symm
    · exact (htrace (mem_baseSet_trivializationAt F V (b x))).symm
  · have hfin : ∀ y, ¬Module.Finite 𝕜 (V (b y)) := fun y h ↦ hF (Module.Finite.equiv
      ((trivializationAt F V (b y)).continuousLinearEquivAt 𝕜 (b y)
        (mem_baseSet_trivializationAt F V (b y))).toLinearEquiv)
    simpa only [TauCeti.LinearMap.trace_eq_zero_of_not_finite (hfin _), LinearMap.zero_apply]
      using contMDiffWithinAt_const

/-- Taking the ordinary trace preserves regularity at a point along a base map. -/
theorem ContMDiffAt.trace_clm_bundle
    (hA : ContMDiffAt I (IB.prod 𝓘(𝕜, F →L[𝕜] F)) n
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] F) (E := fun z ↦ V z →L[𝕜] V z) (b y) (A y)) x) :
    ContMDiffAt I 𝓘(𝕜) n (fun y ↦ LinearMap.trace 𝕜 (V (b y)) (A y).toLinearMap) x := by
  rw [← contMDiffWithinAt_univ] at hA ⊢
  exact hA.trace_clm_bundle

/-- Taking the ordinary trace preserves regularity on a set along a base map. -/
theorem ContMDiffOn.trace_clm_bundle
    (hA : ContMDiffOn I (IB.prod 𝓘(𝕜, F →L[𝕜] F)) n
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] F) (E := fun z ↦ V z →L[𝕜] V z) (b y) (A y)) s) :
    ContMDiffOn I 𝓘(𝕜) n (fun y ↦ LinearMap.trace 𝕜 (V (b y)) (A y).toLinearMap) s :=
  fun x hx ↦ (hA x hx).trace_clm_bundle

/-- Taking the ordinary trace preserves regularity along a base map. -/
theorem ContMDiff.trace_clm_bundle
    (hA : ContMDiff I (IB.prod 𝓘(𝕜, F →L[𝕜] F)) n
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] F) (E := fun z ↦ V z →L[𝕜] V z) (b y) (A y))) :
    ContMDiff I 𝓘(𝕜) n (fun y ↦ LinearMap.trace 𝕜 (V (b y)) (A y).toLinearMap) :=
  fun x ↦ (hA x).trace_clm_bundle

/-- Taking the ordinary trace preserves differentiability of an endomorphism family along
a base map within a set. -/
theorem MDifferentiableWithinAt.trace_clm_bundle
    (hA : MDifferentiableWithinAt I (IB.prod 𝓘(𝕜, F →L[𝕜] F))
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] F)
        (E := fun z ↦ V z →L[𝕜] V z) (b y) (A y)) s x) :
    MDifferentiableWithinAt I 𝓘(𝕜)
      (fun y ↦ LinearMap.trace 𝕜 (V (b y)) (A y).toLinearMap) s x := by
  have ht : ContMDiff (IB.prod 𝓘(𝕜, F →L[𝕜] F)) 𝓘(𝕜) 1
      (fun p : TotalSpace (F →L[𝕜] F) (fun z ↦ V z →L[𝕜] V z) ↦
        LinearMap.trace 𝕜 (V p.proj) p.snd.toLinearMap) :=
    (contMDiff_id (I := IB.prod 𝓘(𝕜, F →L[𝕜] F))).trace_clm_bundle
  exact (ht.mdifferentiableAt one_ne_zero).comp_mdifferentiableWithinAt x hA

/-- Taking the ordinary trace preserves differentiability of an endomorphism family along
a base map at a point. -/
theorem MDifferentiableAt.trace_clm_bundle
    (hA : MDifferentiableAt I (IB.prod 𝓘(𝕜, F →L[𝕜] F))
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] F)
        (E := fun z ↦ V z →L[𝕜] V z) (b y) (A y)) x) :
    MDifferentiableAt I 𝓘(𝕜)
      (fun y ↦ LinearMap.trace 𝕜 (V (b y)) (A y).toLinearMap) x := by
  rw [← mdifferentiableWithinAt_univ] at hA ⊢
  exact hA.trace_clm_bundle

end Trace
