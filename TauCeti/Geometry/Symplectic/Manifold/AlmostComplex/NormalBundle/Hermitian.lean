/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.NormalBundle
public import TauCeti.Topology.VectorBundle.Complex.Hermitian
public import TauCeti.Topology.VectorBundle.FiberNorm
import Mathlib.Topology.VectorBundle.FiniteDimensional
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Topology.VectorBundle.DiscSphere

/-!
# Lengths in the complex normal bundle

Let `f : M → N` be an embedding into a Riemannian manifold with an almost complex structure `J`
which preserves the tangent spaces of `f`. The length of a normal class is that of its
representative orthogonal to `f` (`TauCeti.SmoothEmbedding.normalRepresentative`). This file
compares it with the complex normal bundle `(N, J_N)`
(`TauCeti.SmoothEmbedding.normalComplexStructure`), at the points where `J` is orthogonal: there it
is the norm of the Hermitian fibre metric, and it is homogeneous for the complex scalar
multiplication.

As a function on the fibres of the complex normal bundle this length is the seminorm
`TauCeti.SmoothEmbedding.normalLengthSeminorm`. If the metric is continuous, these seminorms are a
continuous fibre norm (`TauCeti.IsContinuousFiberNorm`), whether or not `J` is orthogonal.

## Main definitions

* `TauCeti.SmoothEmbedding.normalLengthSeminorm`: the length of the orthogonal representative, as a
  seminorm on a fibre of the complex normal bundle.

## Main results

* `TauCeti.SmoothEmbedding.norm_eq_norm_normalRepresentative_fiberEquiv`: the norm of the complex
  normal bundle is the length of the orthogonal representative.
* `TauCeti.SmoothEmbedding.norm_normalRepresentative_fiberEquiv_smul`: this length is homogeneous
  for complex scalars.
* `TauCeti.SmoothEmbedding.exists_norm_normalRepresentative_fiberEquiv_eq_one`: a normal bundle of
  positive rank has a unit normal class at every point, also as a vector of the complex bundle.
* `TauCeti.SmoothEmbedding.isContinuousFiberNorm_normalLengthSeminorm`: the lengths of the
  orthogonal representatives are a continuous fibre norm on the complex normal bundle.
* `TauCeti.SmoothEmbedding.isCompact_setOf_norm_normalRepresentative_fiberEquiv_eq_one`: over a
  compact manifold, the unit normal classes form a compact subset of the complex normal bundle.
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
theorem norm_eq_norm_normalRepresentative_fiberEquiv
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
theorem norm_normalRepresentative_fiberEquiv_smul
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
  rw [← norm_eq_norm_normalRepresentative_fiberEquiv hJg s,
    ← norm_eq_norm_normalRepresentative_fiberEquiv hJg (a • s)]
  exact norm_smul a s

/-- A unit normal class is nonzero. -/
theorem ne_zero_of_norm_normalRepresentative_fiberEquiv_eq_one :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∀ {s : (JN).Fiber x}, ‖f.normalRepresentative x hn ((JN).fiberEquiv x s)‖ = 1 → s ≠ 0 := by
  rintro _ hs rfl
  simp at hs

/-- Every fibre of a complex normal bundle of positive rank contains a class whose orthogonal
representative has length one. -/
theorem exists_norm_normalRepresentative_fiberEquiv_eq_one [Nontrivial P] :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∃ s : (JN).Fiber x, ‖f.normalRepresentative x hn ((JN).fiberEquiv x s)‖ = 1 := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  have : Nontrivial (f.isImmersion.NormalSpace x hn) := nontrivial_of_finrank_pos (R := ℝ) (by
    rw [VectorBundle.finrank_eq ℝ P (fun x ↦ f.isImmersion.NormalSpace x hn) x]
    exact finrank_pos)
  obtain ⟨v, hv⟩ := f.exists_norm_normalRepresentative_eq_one hn x
  exact ⟨((JN).fiberEquiv x).symm v, by rwa [ContinuousLinearEquiv.apply_symm_apply]⟩

variable (f J hn hdim hJ x) in
/-- The length of normal classes, as a seminorm on the fibre at `x` of the complex normal bundle:
the length of a class is that of its representative orthogonal to `f`. -/
def normalLengthSeminorm :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    Seminorm ℝ ((JN).Fiber x) :=
  letI := f.normalSpaceFiberBundle hn hdim
  letI := f.normalSpaceVectorBundle hn hdim
  (normSeminorm ℝ (TangentSpace I' (f x))).comp
    ((f.normalRepresentative x hn).toLinearMap ∘ₗ ((JN).fiberEquiv x).toLinearEquiv.toLinearMap)

/-- The normal length of a class is the length of its orthogonal representative. -/
@[simp]
theorem normalLengthSeminorm_apply :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∀ v : (JN).Fiber x, f.normalLengthSeminorm J hn hdim hJ x v =
      ‖f.normalRepresentative x hn ((JN).fiberEquiv x v)‖ :=
  fun _ ↦ (rfl)

/-- If the Riemannian metric is continuous, the lengths of the orthogonal representatives of normal
classes are a continuous fibre norm on the complex normal bundle. -/
theorem isContinuousFiberNorm_normalLengthSeminorm (W : Type*) [NormedAddCommGroup W]
    [NormedSpace ℂ W] [FiniteDimensional ℂ W] [Fact (finrank ℝ P = 2 * finrank ℂ W)]
    [IsContMDiffRiemannianBundle I' 0 V (fun y : N ↦ TangentSpace I' y)] :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ W (JN).Fiber
    IsContinuousFiberNorm W (JN).Fiber (f.normalLengthSeminorm J hn hdim hJ) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ W (JN).Fiber
  have : FiniteDimensional ℝ W := .complexToReal W
  have : IsManifold I (0 + 1) M := by rwa [zero_add]
  have : IsManifold I' (0 + 1) N := .of_le (n := ∞) (by simp)
  have : IsContinuousRiemannianBundle V (fun y : N ↦ TangentSpace I' y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I') (n := 0) (F := V)
      (V := fun y : N ↦ TangentSpace I' y)
  refine .of_continuous_totalSpace ?_ fun x v hv ↦ ?_
  · simp only [normalLengthSeminorm_apply]
    exact (continuous_norm_bundle V (fun y : N ↦ TangentSpace I' y)).comp
      ((f.contMDiff_normalRepresentative (P := P) hn (m := 0)
        (by simpa using ENat.one_le_iff_ne_zero_withTop.2 hn) hdim).continuous.comp
        ((JN).continuous_totalSpaceMk_fiberEquiv W (g := TotalSpace.proj)
          (w := fun v : TotalSpace W (JN).Fiber ↦ v.snd) continuous_id))
  · rw [normalLengthSeminorm_apply, norm_eq_zero] at hv
    refine ((JN).fiberEquiv x).map_eq_zero_iff.1 ?_
    rw [← f.normalClass_normalRepresentative x hn ((JN).fiberEquiv x v), hv, map_zero]

/-- **The unit normal classes form a compact set.** Let `f` be a `C¹` embedding of a compact
manifold, with `J`-invariant tangent spaces, into an almost complex manifold with a continuous
Riemannian metric, which need not be compatible with `J`. Then, for any complex model fibre `G'` of
the complex normal bundle, the normal classes whose representative orthogonal to `f` has length one
form a compact subset of the complex normal bundle. -/
theorem isCompact_setOf_norm_normalRepresentative_fiberEquiv_eq_one [CompactSpace M]
    (G' : Type*) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
    [Fact (finrank ℝ P = 2 * finrank ℂ G')]
    [IsContMDiffRiemannianBundle I' 0 V (fun y : N ↦ TangentSpace I' y)] :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    IsCompact {v : TotalSpace G' (JN).Fiber |
      ‖f.normalRepresentative v.proj hn ((JN).fiberEquiv v.proj v.snd)‖ = 1} := by
  let ν : M → Type _ := fun x ↦ f.isImmersion.NormalSpace x hn
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let : RiemannianBundle ν := ⟨f.normalRiemannianMetric hn⟩
  let : ∀ x, NormedAddCommGroup (ν x) := fun _ ↦ inferInstance
  let : ∀ x, InnerProductSpace ℝ (ν x) := fun _ ↦ inferInstance
  have : IsManifold I (0 + 1) M := .of_le (n := 1) (by simp)
  have : IsManifold I' (0 + 1) N := .of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I 0 P ν :=
    f.isContMDiffRiemannianBundle_normalRiemannianMetric hn
      (by simpa using ENat.one_le_iff_ne_zero_withTop.2 hn) hdim
  have : IsContinuousRiemannianBundle P ν :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 0) (F := P) (V := ν)
  -- The unit sphere bundle of the real normal bundle is compact; transport it to `(N, J_N)`.
  have h := ((JN).totalSpaceHomeomorph G').isCompact_preimage.2
    (isCompact_setOf_norm_eq_bundle (F := P) (V := ν) (continuous_const (y := (1 : ℝ))))
  have hnorm (x : M) (v : ν x) : ‖v‖ = ‖f.normalRepresentative x hn v‖ :=
    f.norm_eq_norm_normalRepresentative hn x v
  convert h using 1
  ext v
  rw [mem_preimage, Bundle.ContinuousComplexStructure.totalSpaceHomeomorph_apply]
  exact (congrArg (· = 1) (hnorm v.proj _)).symm.to_iff

end TauCeti.SmoothEmbedding
