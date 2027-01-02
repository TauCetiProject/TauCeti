/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Topology.VectorBundle.Hom
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Extending a bilinear bundle map to homomorphisms in one variable

Over a complete nontrivially normed field, a `C^n` fibrewise bilinear map `b : U × V → W` of vector
bundles over `M`, with `U` of finite rank, extends, for every vector bundle `T` of finite rank over
`M`, to the fibrewise bilinear map

`Hom(T, U) × V → Hom(T, W)`,  `(a, v) ↦ (X ↦ b(a X, v))`.

For `T = TM` this is the product of a `U`-valued one-form and a section of `V`, a `W`-valued
one-form. For the action `End V × V → V`, or for the infinitesimal action of the adjoint bundle on
an associated bundle, it is the zeroth-order term by which the covariant derivatives of two
connections differ.

Interchanging the variables before and after (`ContMDiffSection.flip`) gives the extension in the
second variable, for `V` of finite rank,

`U × Hom(T, V) → Hom(T, W)`,  `(u, a) ↦ (X ↦ b(u, a X))`.

For the evaluation `Hom(V, W) × V → W` it is the composition of bundle maps
`Hom(V, W) × Hom(T, V) → Hom(T, W)`.

## Main definitions

* `ContMDiffSection.homExtension`: the extension, as a `C^n` section of
  `Hom(Hom(T, U), Hom(V, Hom(T, W)))`.
* `ContMDiffSection.homExtensionRight`: the extension in the second variable.
* `ContMDiffSection.compSection`: composition of bundle maps, as a `C^n` bilinear map.
* `ContMDiffSection.compBilin`: the composite of a `C^n` bilinear map with `C^n` bundle maps in
  both arguments and in the values.

## Main results

* `ContMDiffSection.homExtension_apply`: its value `b(a X, v)`.
* `ContMDiffSection.homExtensionRight_apply`: the value `b(u, a X)`.
* `ContMDiffSection.compSection_apply`: the value `ψ ∘ φ`.
* `ContMDiffSection.compBilin_apply`: the value `r (b (p₁ v) (p₂ w))`.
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

/-! ### The second variable -/

variable [FiniteDimensional 𝕜 F] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]

variable (N T) in
/-- **The extension of a bilinear bundle map to homomorphisms in its second variable.** Over a
complete field, for a `C^n` fibrewise bilinear map `b : U × V → W` with `V` of finite rank and a
vector bundle `T` of finite rank, the `C^n` fibrewise bilinear map `U × Hom(T, V) → Hom(T, W)`,
`(u, a) ↦ (X ↦ b(u, a X))`. -/
def homExtensionRight (b : Cₛ^n⟮I; K →L[𝕜] F →L[𝕜] G, fun x ↦ U x →L[𝕜] V x →L[𝕜] W x⟯) :
    Cₛ^n⟮I; K →L[𝕜] (N →L[𝕜] F) →L[𝕜] N →L[𝕜] G,
      fun x ↦ U x →L[𝕜] (T x →L[𝕜] V x) →L[𝕜] T x →L[𝕜] W x⟯ :=
  (b.flip.homExtension N T).flip

omit [FiniteDimensional 𝕜 K] [∀ x, IsTopologicalAddGroup (U x)] [∀ x, ContinuousSMul 𝕜 (U x)]
  [∀ x, IsTopologicalAddGroup (T x)] in
@[simp]
theorem homExtensionRight_apply
    (b : Cₛ^n⟮I; K →L[𝕜] F →L[𝕜] G, fun x ↦ U x →L[𝕜] V x →L[𝕜] W x⟯) (x : M)
    (u : U x) (a : T x →L[𝕜] V x) (X : T x) : b.homExtensionRight N T x u a X = b x u (a X) := by
  rw [homExtensionRight, flip_apply, homExtension_apply, flip_apply]

variable (I n N T F V G W) in
/-- **Composition of bundle maps**, as a `C^n` fibrewise bilinear map
`Hom(V, W) × Hom(T, V) → Hom(T, W)`, `(ψ, φ) ↦ ψ ∘ φ`, for `T` and `V` of finite rank. -/
def compSection : Cₛ^n⟮I; (F →L[𝕜] G) →L[𝕜] (N →L[𝕜] F) →L[𝕜] N →L[𝕜] G,
    fun x ↦ (V x →L[𝕜] W x) →L[𝕜] (T x →L[𝕜] V x) →L[𝕜] T x →L[𝕜] W x⟯ :=
  (clmId I (F →L[𝕜] G) n fun x ↦ V x →L[𝕜] W x).homExtensionRight N T

omit [∀ x, IsTopologicalAddGroup (T x)] in
@[simp]
theorem compSection_apply (x : M) (ψ : V x →L[𝕜] W x) (φ : T x →L[𝕜] V x) :
    compSection I n F V G W N T x ψ φ = ψ ∘L φ := by
  ext X
  rw [compSection, homExtensionRight_apply, clmId_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply]

/-! ### Composition with bundle maps -/

variable {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, AddCommGroup (V₁ x)]
  [∀ x, Module 𝕜 (V₁ x)] [∀ x, TopologicalSpace (V₁ x)] [FiberBundle F₁ V₁]
  [VectorBundle 𝕜 F₁ V₁]
  {K₁ : Type*} [NormedAddCommGroup K₁] [NormedSpace 𝕜 K₁]
  {U₁ : M → Type*} [TopologicalSpace (TotalSpace K₁ U₁)] [∀ x, AddCommGroup (U₁ x)]
  [∀ x, Module 𝕜 (U₁ x)] [∀ x, TopologicalSpace (U₁ x)] [∀ x, IsTopologicalAddGroup (U₁ x)]
  [∀ x, ContinuousSMul 𝕜 (U₁ x)] [FiberBundle K₁ U₁] [VectorBundle 𝕜 K₁ U₁]
  {G₁ : Type*} [NormedAddCommGroup G₁] [NormedSpace 𝕜 G₁]
  {W₁ : M → Type*} [TopologicalSpace (TotalSpace G₁ W₁)] [∀ x, AddCommGroup (W₁ x)]
  [∀ x, Module 𝕜 (W₁ x)] [∀ x, TopologicalSpace (W₁ x)] [∀ x, IsTopologicalAddGroup (W₁ x)]
  [∀ x, ContinuousSMul 𝕜 (W₁ x)] [FiberBundle G₁ W₁] [VectorBundle 𝕜 G₁ W₁]
  [FiniteDimensional 𝕜 G]

/-- **The composite of a fibrewise bilinear map with bundle maps.** For a `C^n` fibrewise bilinear
map `b : U₁ × V → W` and `C^n` bundle maps `p₁ : V₁ → U₁`, `p₂ : T → V` and `r : W → W₁`, the `C^n`
fibrewise bilinear map `V₁ × T → W₁`, `(v, w) ↦ r (b (p₁ v) (p₂ w))`. The bundles `T`, `V` and `W`
have finite rank. -/
def compBilin (r : Cₛ^n⟮I; G →L[𝕜] G₁, fun x ↦ W x →L[𝕜] W₁ x⟯)
    (b : Cₛ^n⟮I; K₁ →L[𝕜] F →L[𝕜] G, fun x ↦ U₁ x →L[𝕜] V x →L[𝕜] W x⟯)
    (p₁ : Cₛ^n⟮I; F₁ →L[𝕜] K₁, fun x ↦ V₁ x →L[𝕜] U₁ x⟯)
    (p₂ : Cₛ^n⟮I; N →L[𝕜] F, fun x ↦ T x →L[𝕜] V x⟯) :
    Cₛ^n⟮I; F₁ →L[𝕜] N →L[𝕜] G₁, fun x ↦ V₁ x →L[𝕜] T x →L[𝕜] W₁ x⟯ :=
  ((compSection I n G W G₁ W₁ N T).clmApply r).clmComp
    (((compSection I n F V G W N T).flip.clmApply p₂).clmComp (b.clmComp p₁))

omit [∀ x, IsTopologicalAddGroup (T x)] in
@[simp]
theorem compBilin_apply (r : Cₛ^n⟮I; G →L[𝕜] G₁, fun x ↦ W x →L[𝕜] W₁ x⟯)
    (b : Cₛ^n⟮I; K₁ →L[𝕜] F →L[𝕜] G, fun x ↦ U₁ x →L[𝕜] V x →L[𝕜] W x⟯)
    (p₁ : Cₛ^n⟮I; F₁ →L[𝕜] K₁, fun x ↦ V₁ x →L[𝕜] U₁ x⟯)
    (p₂ : Cₛ^n⟮I; N →L[𝕜] F, fun x ↦ T x →L[𝕜] V x⟯) (x : M) (v : V₁ x) (w : T x) :
    compBilin r b p₁ p₂ x v w = r x (b x (p₁ x v) (p₂ x w)) := by
  simp [compBilin]

end ContMDiffSection
