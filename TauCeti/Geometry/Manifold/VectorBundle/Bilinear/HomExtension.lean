/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
import TauCeti.Topology.VectorBundle.Hom
import TauCeti.Topology.VectorBundle.IsNormableSpace

/-!
# Extending a bilinear bundle map to homomorphisms in the first variable

Over a complete nontrivially normed field, a `C^n` fibrewise bilinear map `b : U × V → W` of vector
bundles over `M`, with `U` of finite rank, extends, for every vector bundle `T` of finite rank over
`M`, to the fibrewise bilinear map

`Hom(T, U) × V → Hom(T, W)`,  `(a, v) ↦ (X ↦ b(a X, v))`.

For `T = TM` this is the product of a `U`-valued one-form and a section of `V`, a `W`-valued
one-form. For the action `End V × V → V`, or for the infinitesimal action of the adjoint bundle on
an associated bundle, it is the zeroth-order term by which the covariant derivatives of two
connections differ.

## Main definitions

* `ContMDiffSection.homExtension`: the extension, as a `C^n` section of
  `Hom(Hom(T, U), Hom(V, Hom(T, W)))`.

## Main results

* `ContMDiffSection.homExtension_apply`: its value `b(a X, v)`.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace ContMDiffSection

/-- The operator norm on continuous linear maps of normed spaces. This is the instance that is found
by unification; without the shortcut, instance search exceeds its limits on the fourfold spaces of
continuous linear maps below. -/
local instance (priority := 10000) instNormedAddCommGroupCLM {𝕜 X Y : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] : NormedAddCommGroup (X →L[𝕜] Y) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- The companion of `ContMDiffSection.instNormedAddCommGroupCLM` for scalar multiplication. -/
local instance (priority := 10000) instNormedSpaceCLM {𝕜 X Y : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] : NormedSpace 𝕜 (X →L[𝕜] Y) :=
  ContinuousLinearMap.toNormedSpace

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  {K : Type*} [NormedAddCommGroup K] [NormedSpace 𝕜 K] [FiniteDimensional 𝕜 K]
  {U : M → Type*} [TopologicalSpace (TotalSpace K U)] [∀ x, AddCommGroup (U x)]
  [∀ x, Module 𝕜 (U x)] [∀ x, TopologicalSpace (U x)] [∀ x, IsTopologicalAddGroup (U x)]
  [∀ x, ContinuousSMul 𝕜 (U x)] [FiberBundle K U] [VectorBundle 𝕜 K U]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module 𝕜 (W x)] [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul 𝕜 (W x)] [FiberBundle G W] [VectorBundle 𝕜 G W]
  {N : Type*} [NormedAddCommGroup N] [NormedSpace 𝕜 N] [FiniteDimensional 𝕜 N]
  {T : M → Type*} [TopologicalSpace (TotalSpace N T)] [∀ x, AddCommGroup (T x)]
  [∀ x, Module 𝕜 (T x)] [∀ x, TopologicalSpace (T x)] [∀ x, IsTopologicalAddGroup (T x)]
  [∀ x, ContinuousSMul 𝕜 (T x)] [FiberBundle N T] [VectorBundle 𝕜 N T]

variable (N T) in
/-- The extension on a fibre. -/
private def homExtensionAux (b : Cₛ^n⟮I; K →L[𝕜] F →L[𝕜] G, fun x ↦ U x →L[𝕜] V x →L[𝕜] W x⟯)
    (x : M) : (T x →L[𝕜] U x) →L[𝕜] V x →L[𝕜] T x →L[𝕜] W x :=
  have := VectorBundle.isNormableSpace 𝕜 N T x
  have := VectorBundle.isNormableSpace 𝕜 F V x
  have := VectorBundle.isNormableSpace 𝕜 G W x
  have := VectorBundle.finiteDimensional 𝕜 N T x
  have := VectorBundle.finiteDimensional 𝕜 K U x
  have := FiberBundle.t2Space K U x
  LinearMap.toContinuousLinearMap
    { toFun a := (b x ∘L a).flip
      map_add' a a' := by ext; simp
      map_smul' c a := by ext; simp }

omit [∀ x, IsTopologicalAddGroup (T x)] in
private theorem homExtensionAux_apply_apply
    (b : Cₛ^n⟮I; K →L[𝕜] F →L[𝕜] G, fun x ↦ U x →L[𝕜] V x →L[𝕜] W x⟯) (x : M)
    (a : T x →L[𝕜] U x) (v : V x) (X : T x) : homExtensionAux N T b x a v X = b x (a X) v :=
  (rfl)

variable (N T) in
omit [∀ x, IsTopologicalAddGroup (T x)] in
private theorem contMDiff_homExtensionAux
    (b : Cₛ^n⟮I; K →L[𝕜] F →L[𝕜] G, fun x ↦ U x →L[𝕜] V x →L[𝕜] W x⟯) :
    ContMDiff I (I.prod 𝓘(𝕜, (N →L[𝕜] K) →L[𝕜] F →L[𝕜] N →L[𝕜] G)) n
      (fun x ↦ TotalSpace.mk' ((N →L[𝕜] K) →L[𝕜] F →L[𝕜] N →L[𝕜] G)
        (E := fun x ↦ (T x →L[𝕜] U x) →L[𝕜] V x →L[𝕜] T x →L[𝕜] W x) x
        (homExtensionAux N T b x)) := by
  have := VectorBundle.isNormableSpace 𝕜 N T
  have := VectorBundle.isNormableSpace 𝕜 F V
  have := VectorBundle.isNormableSpace 𝕜 G W
  -- On total spaces the extension is the flip of the postcomposition `a ↦ b ∘ a`.
  exact (TauCeti.contMDiff_hom_bundle_iff (E₁ := fun x ↦ T x →L[𝕜] U x)
    (E₂ := fun x ↦ V x →L[𝕜] T x →L[𝕜] W x) (homExtensionAux N T b)).2
      ((TauCeti.contMDiff_clm_bundle_postcomp (E₂ := fun x ↦ V x →L[𝕜] W x) (W := T) b
        ((TauCeti.contMDiff_hom_bundle_iff (E₂ := fun x ↦ V x →L[𝕜] W x) b).1
          b.contMDiff)).clm_bundle_flip)

variable (N T) in
/-- **The extension of a bilinear bundle map to homomorphisms in its first variable.** Over a
complete field, for a `C^n` fibrewise bilinear map `b : U × V → W` with `U` of finite rank and a
vector bundle `T` of finite rank, the `C^n` fibrewise bilinear map `Hom(T, U) × V → Hom(T, W)`,
`(a, v) ↦ (X ↦ b(a X, v))`. -/
def homExtension (b : Cₛ^n⟮I; K →L[𝕜] F →L[𝕜] G, fun x ↦ U x →L[𝕜] V x →L[𝕜] W x⟯) :
    Cₛ^n⟮I; (N →L[𝕜] K) →L[𝕜] F →L[𝕜] N →L[𝕜] G,
      fun x ↦ (T x →L[𝕜] U x) →L[𝕜] V x →L[𝕜] T x →L[𝕜] W x⟯ :=
  ⟨homExtensionAux N T b, contMDiff_homExtensionAux N T b⟩

omit [∀ x, IsTopologicalAddGroup (T x)] in
@[simp]
theorem homExtension_apply
    (b : Cₛ^n⟮I; K →L[𝕜] F →L[𝕜] G, fun x ↦ U x →L[𝕜] V x →L[𝕜] W x⟯) (x : M)
    (a : T x →L[𝕜] U x) (v : V x) (X : T x) : b.homExtension N T x a v X = b x (a X) v :=
  homExtensionAux_apply_apply (N := N) (T := T) b x a v X

end ContMDiffSection
