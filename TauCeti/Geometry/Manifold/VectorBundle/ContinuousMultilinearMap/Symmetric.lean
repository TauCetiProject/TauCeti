/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.ContinuousMultilinearMap
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Subbundle
public import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# The subbundle of symmetric multilinear maps

Let `E₁` and `E₂` be `C^n` vector bundles over a manifold `B`, over `ℝ` or `ℂ`, with
finite-dimensional model fibres `F₁` and `F₂`, and let `ι` be a finite index type. In the `C^n`
vector bundle of continuous multilinear maps `E₁ x × ⋯ × E₁ x → E₂ x`
(`ContMDiffVectorBundle.continuousMultilinearMap`), the symmetric maps
(`ContinuousMultilinearMap.symmetric`) form a `C^n` subbundle. For finite-rank bundles this is the
bundle `Sym^ι E₁* ⊗ E₂`; for the tangent bundle `E₁ = TM` its sections are the symmetric
`E₂`-valued covariant tensor fields, and it is the bundle in which the top-order jets of sections
of `E₂` take their values.

The fibrewise symmetrization `ContinuousMultilinearMap.symmetrize` is a `C^n` map of total spaces
(`TauCeti.contMDiff_totalSpace_symmetrize`): in the preferred trivializations it reads as the
constant symmetrization of the model fibre, since a trivialization acts by the same linear map in
every variable (`ContinuousMultilinearMap.inCoordinates_symmetrize`). In characteristic zero its
range in each fibre is the space of symmetric maps (`ContinuousMultilinearMap.range_symmetrize`),
whose dimension is that of the symmetric maps of the model fibres. So the symmetric maps have
`C^n` local frames of that size (`TauCeti.hasLocalContMDiffSubbundleFrames_symmetric`), which
make them a `C^n` subbundle (`TauCeti.HasLocalContMDiffSubbundleFrames.contMDiffVectorBundle`).
-/

public section

open Bundle Module
open scoped ContDiff Manifold

namespace TauCeti

variable {𝕜 B EB HB F₁ F₂ ι : Type*} [RCLike 𝕜] [Fintype ι]
  [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {E₁ E₂ : B → Type*}
  [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)] [∀ x, TopologicalSpace (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)] [∀ x, TopologicalSpace (E₂ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)] {n : ℕ∞ω}

/-- **The fibrewise symmetrization of multilinear maps is smooth**: it is a `C^n` map of the total
space of the bundle of continuous multilinear maps `E₁ × ⋯ × E₁ → E₂` to itself, for every `n`. -/
theorem contMDiff_totalSpace_symmetrize [DecidableEq ι] :
    ContMDiff (IB.prod 𝓘(𝕜, ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F₁) F₂))
      (IB.prod 𝓘(𝕜, ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F₁) F₂)) n
      (fun p : TotalSpace (ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F₁) F₂)
          (fun x ↦ ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E₁ x) (E₂ x)) ↦
        TotalSpace.mk' (ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F₁) F₂)
          (E := fun x ↦ ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E₁ x) (E₂ x)) p.proj
          (ContinuousMultilinearMap.symmetrize 𝕜 ι (E₁ p.proj) (E₂ p.proj) p.snd)) :=
  contMDiff_bundleMap_of_constant_coordinates
    (fun x ↦ ContinuousMultilinearMap.symmetrize 𝕜 ι (E₁ x) (E₂ x))
    (ContinuousMultilinearMap.symmetrize 𝕜 ι F₁ F₂) fun _ x _ ϕ ↦
      ContinuousMultilinearMap.inCoordinates_symmetrize F₁ F₂ _ x _ x ϕ

omit [Fintype ι] in
/-- The symmetric maps `E₁ x × ⋯ × E₁ x → E₂ x` have the dimension of the symmetric maps of the
model fibres: reading in the trivialization at `x` carries one onto the other. -/
theorem finrank_symmetric_fiber [Finite ι] (x : B) :
    finrank 𝕜 (ContinuousMultilinearMap.symmetric 𝕜 (E₁ x) (E₂ x) ι) =
      finrank 𝕜 (ContinuousMultilinearMap.symmetric 𝕜 F₁ F₂ ι) := by
  have := Fintype.ofFinite ι
  classical
  let e := trivializationAt (ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F₁) F₂)
    (fun x ↦ ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E₁ x) (E₂ x)) x
  let Φ := e.linearEquivAt 𝕜 x (FiberBundle.mem_baseSet_trivializationAt' x)
  -- The reading `Φ` intertwines the two symmetrizations, so it maps one range onto the other.
  have hΦ : (ContinuousMultilinearMap.symmetrize 𝕜 ι F₁ F₂).toLinearMap ∘ₗ Φ.toLinearMap =
      Φ.toLinearMap ∘ₗ (ContinuousMultilinearMap.symmetrize 𝕜 ι (E₁ x) (E₂ x)).toLinearMap := by
    ext ϕ : 1
    exact (ContinuousMultilinearMap.inCoordinates_symmetrize F₁ F₂ x x x x ϕ).symm
  rw [← ContinuousMultilinearMap.range_symmetrize, ← ContinuousMultilinearMap.range_symmetrize,
    ← LinearEquiv.finrank_map_eq Φ, ← LinearMap.range_comp, ← hΦ,
    LinearMap.range_comp_of_range_eq_top _ Φ.range]

variable [FiniteDimensional 𝕜 F₁] [FiniteDimensional 𝕜 F₂]
  [ContMDiffVectorBundle n F₁ E₁ IB] [ContMDiffVectorBundle n F₂ E₂ IB]

/-- **The symmetric multilinear maps form a smooth subbundle.** In the `C^n` vector bundle of
continuous multilinear maps `E₁ × ⋯ × E₁ → E₂`, the symmetric maps have `C^n` local frames with
as many members as the dimension of the symmetric maps of the model fibres. Hence they form a
`C^n` subbundle (`TauCeti.HasLocalContMDiffSubbundleFrames.contMDiffVectorBundle`), the bundle
`Sym^ι E₁* ⊗ E₂`. -/
theorem hasLocalContMDiffSubbundleFrames_symmetric :
    HasLocalContMDiffSubbundleFrames IB n (ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F₁) F₂)
      (Fin (finrank 𝕜 (ContinuousMultilinearMap.symmetric 𝕜 F₁ F₂ ι)))
      fun x ↦ ContinuousMultilinearMap.symmetric 𝕜 (E₁ x) (E₂ x) ι := by
  classical
  exact hasLocalContMDiffSubbundleFrames_of_contMDiff_totalSpace_range
    (fun x ↦ (ContinuousMultilinearMap.symmetrize 𝕜 ι (E₁ x) (E₂ x)).toLinearMap)
    contMDiff_totalSpace_symmetrize (fun _ ↦ ContinuousMultilinearMap.range_symmetrize)
    finrank_symmetric_fiber

end TauCeti
