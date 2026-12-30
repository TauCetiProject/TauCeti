/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.NormalBundle
public import TauCeti.Topology.VectorBundle.Complex.Hermitian
import Mathlib.Topology.VectorBundle.FiniteDimensional

/-!
# Lengths in the complex normal bundle

Let `f : M → N` be an embedding into a Riemannian manifold with an almost complex structure `J`
which preserves the tangent spaces of `f`. The length of a normal class is that of its
representative orthogonal to `f` (`TauCeti.SmoothEmbedding.normalRepresentative`). This file
compares it with the complex normal bundle `(N, J_N)`
(`TauCeti.SmoothEmbedding.normalComplexStructure`), at the points where `J` is orthogonal: there it
is the norm of the Hermitian fibre metric, and it is homogeneous for the complex scalar
multiplication.

## Main results

* `TauCeti.SmoothEmbedding.norm_normalComplexStructure_fiber`: the norm of the complex normal bundle
  is the length of the orthogonal representative.
* `TauCeti.SmoothEmbedding.norm_normalRepresentative_smul`: this length is homogeneous for complex
  scalars.
* `TauCeti.SmoothEmbedding.exists_norm_normalRepresentative_eq_one`: a normal bundle of positive
  rank has a unit normal class at every point.
-/

public section

noncomputable section

open Bundle Module Set
open scoped Manifold ContDiff

namespace TauCeti.SmoothEmbedding

variable {E V P H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ V G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold I' ∞ N] {n : ℕ∞ω}
  [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]
  {f : SmoothEmbedding I I' n M N} {J : SmoothAlmostComplexStructure I' N}
  {hn : n ≠ 0} {hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E}
  {hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn) (f.isImmersion.tangentRange x hn)}
  {x : M}

/-- The complex structure `J_N` induced by `J` on the normal bundle of `f`. -/
local notation "JN" => (f.normalComplexStructure hn J hdim hJ)

/-- For `J` orthogonal at `f x`, the norm of the complex normal bundle, for the normal metric, is
the length of the orthogonal representative. -/
theorem norm_normalComplexStructure_fiber
    (hJg : ∀ u v : TangentSpace I' (f x), inner ℝ (J (f x) u) (J (f x) v) = inner ℝ u v) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    let N : M → Type _ := fun x ↦ f.isImmersion.NormalSpace x hn
    letI : RiemannianBundle N := ⟨f.normalRiemannianMetric hn⟩
    letI : ∀ x, NormedAddCommGroup (N x) := fun _ ↦ inferInstance
    letI : ∀ x, InnerProductSpace ℝ (N x) := fun _ ↦ inferInstance
    ∀ v : (JN).Fiber x, ‖v‖ = ‖f.normalRepresentative x hn ((JN).fiberEquiv x v)‖ := by
  let N : M → Type _ := fun x ↦ f.isImmersion.NormalSpace x hn
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let : RiemannianBundle N := ⟨f.normalRiemannianMetric hn⟩
  let : ∀ x, NormedAddCommGroup (N x) := fun _ ↦ inferInstance
  let : ∀ x, InnerProductSpace ℝ (N x) := fun _ ↦ inferInstance
  intro _ v
  -- `J_N` is orthogonal for the normal metric, which is the inner product of `N x` by definition.
  have hJN (u w : N x) : inner ℝ (JN x u) (JN x w) = inner ℝ u w := by
    rw [normalComplexStructure_apply, normalComplexStructure_apply]
    exact inner_normalComplexStructureAt_normalComplexStructureAt (hJ x) hJg u w
  rw [← (JN).norm_fiberEquiv (b := x) hJN v]
  exact f.norm_eq_norm_normalRepresentative hn x _

/-- If `J` is orthogonal at `f x`, the length of the orthogonal representative is homogeneous for
the complex scalar multiplication of the normal bundle. -/
theorem norm_normalRepresentative_smul
    (hJg : ∀ u v : TangentSpace I' (f x), inner ℝ (J (f x) u) (J (f x) v) = inner ℝ u v) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∀ (a : ℂ) (s : (JN).Fiber x), ‖f.normalRepresentative x hn ((JN).fiberEquiv x (a • s))‖ =
      ‖a‖ * ‖f.normalRepresentative x hn ((JN).fiberEquiv x s)‖ := by
  let N : M → Type _ := fun x ↦ f.isImmersion.NormalSpace x hn
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let : RiemannianBundle N := ⟨f.normalRiemannianMetric hn⟩
  let : ∀ x, NormedAddCommGroup (N x) := fun _ ↦ inferInstance
  let : ∀ x, InnerProductSpace ℝ (N x) := fun _ ↦ inferInstance
  intro a s
  rw [← norm_normalComplexStructure_fiber hJg s, ← norm_normalComplexStructure_fiber hJg (a • s)]
  exact norm_smul a s

/-- A unit normal class is nonzero. -/
theorem ne_zero_of_norm_normalRepresentative_eq_one :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∀ {s : (JN).Fiber x}, ‖f.normalRepresentative x hn ((JN).fiberEquiv x s)‖ = 1 → s ≠ 0 := by
  rintro _ hs rfl
  simp at hs

/-- Every fibre of a complex normal bundle of positive rank contains a class whose orthogonal
representative has length one. -/
theorem exists_norm_normalRepresentative_eq_one [Nontrivial P] :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∃ s : (JN).Fiber x, ‖f.normalRepresentative x hn ((JN).fiberEquiv x s)‖ = 1 := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  have : Nontrivial (f.isImmersion.NormalSpace x hn) := nontrivial_of_finrank_pos (R := ℝ) (by
    rw [VectorBundle.finrank_eq ℝ P (fun x ↦ f.isImmersion.NormalSpace x hn) x]
    exact finrank_pos)
  obtain ⟨w, hw⟩ := exists_ne (0 : f.isImmersion.NormalSpace x hn)
  have hr : f.normalRepresentative x hn w ≠ 0 := fun h ↦
    hw (by simpa using congrArg (f.isImmersion.normalClass x hn) h)
  refine ⟨((JN).fiberEquiv x).symm (‖f.normalRepresentative x hn w‖⁻¹ • w), ?_⟩
  rw [ContinuousLinearEquiv.apply_symm_apply, map_smul]
  exact norm_smul_inv_norm (𝕜 := ℝ) hr

end TauCeti.SmoothEmbedding
