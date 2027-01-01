/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Representative
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Normal.Bundle

/-!
# Orthogonal representatives of normal classes

For a smooth embedding into a manifold whose tangent spaces carry a Riemannian metric, every
intrinsic normal class has a unique representative orthogonal to the tangent space of the
embedded submanifold. This identifies the intrinsic normal space with the orthogonal complement
of the embedded tangent space, as the complement representatives
(`TauCeti.SmoothEmbedding.complementRepresentative`) of the orthogonal complement. Together with the
differential it splits the ambient tangent space orthogonally as `T_x M × (N_f)_x ≃ T_(f x) N`,
`(v, ν) ↦ df_x v + r(ν)` (`TauCeti.SmoothEmbedding.tangentProdNormalEquiv`).

The metric also induces a quotient norm on each normal space
(`TauCeti.SmoothEmbedding.normalSpaceNormedAddCommGroup`), whose topology is the quotient topology.
It is not an instance, since it depends on the metric; it serves to differentiate functions on a
normal space.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Theorem 6.24.
-/

public section

noncomputable section

open Bundle Manifold
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti.SmoothEmbedding

variable {E V H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω}

variable [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

private theorem isTopCompl_tangentRange_orthogonal
    (f : SmoothEmbedding I J n M N) (x : M) (hn : n ≠ 0) :
    Submodule.IsTopCompl (f.isImmersion.tangentRange x hn)
      (Submodule.orthogonal (f.isImmersion.tangentRange x hn)) := by
  have hclosed : IsClosed
      (f.isImmersion.tangentRange x hn : Set (TangentSpace J (f x))) :=
    f.isImmersion.isClosed_tangentRange x hn
  let : CompleteSpace (f.isImmersion.tangentRange x hn) := hclosed.completeSpace_coe
  exact (f.isImmersion.tangentRange x hn).isTopCompl_orthogonal

/-- Orthogonal representatives identify an intrinsic normal space with the orthogonal complement
of the embedded tangent space in the ambient tangent space. -/
def normalSpaceOrthogonalComplementEquiv
    (f : SmoothEmbedding I J n M N) (x : M) (hn : n ≠ 0) :
    f.isImmersion.NormalSpace x hn ≃L[ℝ] Submodule.orthogonal (f.isImmersion.tangentRange x hn) :=
  f.normalSpaceComplementEquiv x hn (isTopCompl_tangentRange_orthogonal f x hn)

/-- The inverse orthogonal-representative equivalence takes the normal class of the given
orthogonal vector. -/
@[simp]
theorem normalSpaceOrthogonalComplementEquiv_symm_apply
    (f : SmoothEmbedding I J n M N) (x : M) (hn : n ≠ 0)
    (v : Submodule.orthogonal (f.isImmersion.tangentRange x hn)) :
    (f.normalSpaceOrthogonalComplementEquiv x hn).symm v =
      f.isImmersion.normalClass x hn v :=
  f.normalSpaceComplementEquiv_symm_apply x hn _ v

/-- The orthogonal representative of the class of an ambient tangent vector is its projection
onto the orthogonal complement of the embedded tangent space. -/
@[simp]
theorem normalSpaceOrthogonalComplementEquiv_normalClass
    (f : SmoothEmbedding I J n M N) (x : M) (hn : n ≠ 0)
    (v : TangentSpace J (f x)) :
    f.normalSpaceOrthogonalComplementEquiv x hn (f.isImmersion.normalClass x hn v) =
      (Submodule.orthogonal (f.isImmersion.tangentRange x hn)).orthogonalProjectionOnto v := by
  apply (f.normalSpaceOrthogonalComplementEquiv x hn).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply,
    normalSpaceOrthogonalComplementEquiv_symm_apply]
  apply (f.isImmersion.normalClass_eq_iff x hn _ _).mpr
  rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_orthogonal_val,
    sub_sub_cancel]
  exact (f.isImmersion.tangentRange x hn).starProjection_apply_mem v

/-- The unique tangent vector orthogonal to the embedded tangent space which represents an
intrinsic normal class. -/
def normalRepresentative (f : SmoothEmbedding I J n M N) (x : M) (hn : n ≠ 0) :
    f.isImmersion.NormalSpace x hn →L[ℝ] TangentSpace J (f x) :=
  f.complementRepresentative x hn (isTopCompl_tangentRange_orthogonal f x hn)

/-- The normal representative is the orthogonal vector given by the orthogonal-representative
equivalence. -/
theorem normalRepresentative_apply
    (f : SmoothEmbedding I J n M N) (x : M) (hn : n ≠ 0) (v : f.isImmersion.NormalSpace x hn) :
    f.normalRepresentative x hn v = f.normalSpaceOrthogonalComplementEquiv x hn v :=
  f.complementRepresentative_apply x hn _ v

/-- The representative of an ambient tangent class is its orthogonal projection to the normal
directions. -/
@[simp]
theorem normalRepresentative_normalClass
    (f : SmoothEmbedding I J n M N) (x : M) (hn : n ≠ 0)
    (v : TangentSpace J (f x)) :
    f.normalRepresentative x hn (f.isImmersion.normalClass x hn v) =
      (Submodule.orthogonal (f.isImmersion.tangentRange x hn)).starProjection v := by
  rw [normalRepresentative_apply, normalSpaceOrthogonalComplementEquiv_normalClass,
    Submodule.coe_orthogonalProjectionOnto_apply]

/-- Taking the normal class of its orthogonal representative recovers the original class. -/
@[simp]
theorem normalClass_normalRepresentative
    (f : SmoothEmbedding I J n M N) (x : M) (hn : n ≠ 0)
    (v : f.isImmersion.NormalSpace x hn) :
    f.isImmersion.normalClass x hn (f.normalRepresentative x hn v) = v :=
  f.normalClass_complementRepresentative x hn _ v

/-- Normal representatives are orthogonal to every tangent vector of the embedded
submanifold. -/
theorem normalRepresentative_mem_orthogonal
    (f : SmoothEmbedding I J n M N) (x : M) (hn : n ≠ 0)
    (v : f.isImmersion.NormalSpace x hn) :
    f.normalRepresentative x hn v ∈ Submodule.orthogonal (f.isImmersion.tangentRange x hn) :=
  f.complementRepresentative_mem x hn _ v

/-- The normal representative is the unique orthogonal ambient tangent vector in its normal
class. -/
theorem normalRepresentative_eq_iff
    (f : SmoothEmbedding I J n M N) (x : M) (hn : n ≠ 0)
    (v : f.isImmersion.NormalSpace x hn) (w : TangentSpace J (f x)) :
    f.normalRepresentative x hn v = w ↔
      w ∈ Submodule.orthogonal (f.isImmersion.tangentRange x hn) ∧
          f.isImmersion.normalClass x hn w = v :=
  f.complementRepresentative_eq_iff x hn _ v w

/-- The normal representative is perpendicular to the differential of every tangent vector. -/
theorem inner_normalRepresentative_mfderiv
    (f : SmoothEmbedding I J n M N) (x : M) (hn : n ≠ 0)
    (v : f.isImmersion.NormalSpace x hn) (w : TangentSpace I x) :
    inner ℝ (f.normalRepresentative x hn v) (mfderiv I J f x w) = 0 := by
  exact Submodule.inner_left_of_mem_orthogonal
    ((f.isImmersion.mem_tangentRange_iff x hn _).2 ⟨w, rfl⟩)
    (f.normalRepresentative_mem_orthogonal x hn v)

/-- **The orthogonal splitting of the ambient tangent space along an embedding**: the isomorphism
`T_x M × (N_f)_x ≃ T_(f x) N`, `(v, ν) ↦ df_x v + r(ν)`, where `r(ν)` is the representative of the
normal class `ν` orthogonal to the tangent range `df_x(T_x M)`. -/
def tangentProdNormalEquiv (f : SmoothEmbedding I J n M N) (hn : n ≠ 0) (x : M) :
    (TangentSpace I x × f.isImmersion.NormalSpace x hn) ≃L[ℝ] TangentSpace J (f x) :=
  ((f.isImmersion.tangentSpaceEquivTangentRange x hn).prodCongr
    (f.normalSpaceOrthogonalComplementEquiv x hn)).trans
    (Submodule.prodEquivOfIsTopCompl _ _ (isTopCompl_tangentRange_orthogonal f x hn))

/-- The orthogonal splitting takes `(v, ν)` to `df_x v + r(ν)`. -/
@[simp]
theorem tangentProdNormalEquiv_apply (f : SmoothEmbedding I J n M N) (hn : n ≠ 0) (x : M)
    (p : TangentSpace I x × f.isImmersion.NormalSpace x hn) :
    f.tangentProdNormalEquiv hn x p = mfderiv I J f x p.1 + f.normalRepresentative x hn p.2 := by
  simp [tangentProdNormalEquiv, Submodule.prodEquivOfIsTopCompl_apply, normalRepresentative_apply]

/-- A normal class vanishes if its orthogonal representative is tangent to the submanifold. -/
theorem eq_zero_of_mfderiv_eq_normalRepresentative {f : SmoothEmbedding I J n M N} {hn : n ≠ 0}
    {x : M} {u : TangentSpace I x} {v : f.isImmersion.NormalSpace x hn}
    (h : mfderiv I J f x u = f.normalRepresentative x hn v) : v = 0 :=
  (Prod.ext_iff.1 ((f.tangentProdNormalEquiv hn x).injective (a₁ := (u, 0)) (a₂ := (0, v))
    (by simpa using h))).2.symm

/-- The normal component of the inverse splitting of an ambient tangent vector is its normal
class. -/
@[simp]
theorem snd_tangentProdNormalEquiv_symm_apply (f : SmoothEmbedding I J n M N) (hn : n ≠ 0)
    (x : M) (w : TangentSpace J (f x)) :
    ((f.tangentProdNormalEquiv hn x).symm w).2 = f.isImmersion.normalClass x hn w := by
  obtain ⟨p, rfl⟩ := (f.tangentProdNormalEquiv hn x).surjective w
  rw [ContinuousLinearEquiv.symm_apply_apply]
  simp

/-- The differential of the tangent component of the inverse splitting of an ambient tangent
vector `w` is `w` minus the orthogonal representative of its normal class. -/
@[simp]
theorem mfderiv_fst_tangentProdNormalEquiv_symm_apply (f : SmoothEmbedding I J n M N)
    (hn : n ≠ 0) (x : M) (w : TangentSpace J (f x)) :
    mfderiv I J f x ((f.tangentProdNormalEquiv hn x).symm w).1 =
      w - f.normalRepresentative x hn (f.isImmersion.normalClass x hn w) := by
  rw [eq_sub_iff_add_eq, ← snd_tangentProdNormalEquiv_symm_apply, ← tangentProdNormalEquiv_apply,
    ContinuousLinearEquiv.apply_symm_apply]

omit [FiniteDimensional ℝ V] in
/-- The orthogonal complement of the tangent range of an embedding is its normal space
`TauCeti.orthogonalNormalSpace` as an immersion. -/
theorem orthogonal_tangentRange_eq_orthogonalNormalSpace (f : SmoothEmbedding I J n M N) (x : M)
    (hn : n ≠ 0) : (f.isImmersion.tangentRange x hn)ᗮ = orthogonalNormalSpace I J f x := by
  rw [orthogonalNormalSpace_def]
  refine congrArg _ (Submodule.ext fun v ↦ ?_)
  simp only [Manifold.IsImmersion.mem_tangentRange_iff, LinearMap.mem_range,
      ContinuousLinearMap.coe_coe]

omit [FiniteDimensional ℝ V] in
/-- A nonzero ambient tangent vector orthogonal to the differential of every tangent vector has
nonzero normal class. -/
theorem normalClass_ne_zero_of_orthogonal (f : SmoothEmbedding I J n M N) (x : M) (hn : n ≠ 0)
    {v : TangentSpace J (f x)} (hv : v ≠ 0)
    (horth : ∀ u : TangentSpace I x, inner ℝ v (mfderiv I J f x u) = 0) :
    f.isImmersion.normalClass x hn v ≠ 0 := by
  have hmem : v ∈ (f.isImmersion.tangentRange x hn)ᗮ := by
    rw [orthogonal_tangentRange_eq_orthogonalNormalSpace, mem_orthogonalNormalSpace_iff]
    exact fun u ↦ (real_inner_comm _ _).trans (horth u)
  rw [ne_eq, f.isImmersion.normalClass_eq_zero_iff]
  exact fun h ↦ hv (Submodule.disjoint_def.mp (Submodule.orthogonal_disjoint _) v h hmem)

/-- The orthogonal representative of the normal class of an ambient vector is its orthogonal
projection onto the normal space `TauCeti.orthogonalNormalSpace`. -/
theorem normalRepresentative_normalClass_eq_starProjection_orthogonalNormalSpace
    (f : SmoothEmbedding I J n M N) (x : M) (hn : n ≠ 0) (v : TangentSpace J (f x)) :
    f.normalRepresentative x hn (f.isImmersion.normalClass x hn v) =
      (orthogonalNormalSpace I J f x).starProjection v := by
  simp only [normalRepresentative_normalClass, orthogonal_tangentRange_eq_orthogonalNormalSpace]

section QuotientComparison

/-! The target `T_{f x} N ⧸ LinearMap.range (mfderiv I J f x).toLinearMap` of
`TauCeti.orthogonalNormalSpaceEquivQuotient` is the normal space `f.isImmersion.NormalSpace x hn`
of an embedding by definition: `NormalSpace` is the quotient by `tangentRange`, and `tangentRange`
is the range of the differential, both exposed definitions. The statements below use this
definitional equality to pass between the two types, and the proofs then rewrite `normalClass` to
the quotient map by `Manifold.IsImmersion.normalClass_def`. -/

omit [FiniteDimensional ℝ V] in
/-- The quotient comparison `TauCeti.orthogonalNormalSpaceEquivQuotient` takes a normal vector to
its normal class. -/
theorem orthogonalNormalSpaceEquivQuotient_eq_normalClass (f : SmoothEmbedding I J n M N)
    (x : M) (hn : n ≠ 0)
    [(LinearMap.range (mfderiv I J (f : M → N) x).toLinearMap).HasOrthogonalProjection]
    (w : orthogonalNormalSpace I J f x) :
    (orthogonalNormalSpaceEquivQuotient (f : M → N) x w : f.isImmersion.NormalSpace x hn) =
      f.isImmersion.normalClass x hn w := by
  rw [IsImmersion.normalClass_def]
  -- `(f.isImmersion.tangentRange x hn).mkQ w` is `Submodule.Quotient.mk w` by definition.
  exact orthogonalNormalSpaceEquivQuotient_apply (I := I) (f : M → N) x w

/-- The inverse quotient comparison `TauCeti.orthogonalNormalSpaceEquivQuotient` takes a normal
class to its normal representative. -/
@[simp]
theorem coe_orthogonalNormalSpaceEquivQuotient_symm (f : SmoothEmbedding I J n M N)
    (x : M) (hn : n ≠ 0) (v : f.isImmersion.NormalSpace x hn) :
    ((orthogonalNormalSpaceEquivQuotient (f : M → N) x).symm v : TangentSpace J (f x)) =
      f.normalRepresentative x hn v := by
  symm
  rw [normalRepresentative_eq_iff, orthogonal_tangentRange_eq_orthogonalNormalSpace]
  refine ⟨Subtype.coe_prop _, ?_⟩
  rw [← orthogonalNormalSpaceEquivQuotient_eq_normalClass]
  exact (orthogonalNormalSpaceEquivQuotient (f : M → N) x).apply_symm_apply v

end QuotientComparison

omit [FiniteDimensional ℝ V] in
/-- The quotient norm on the normal space at `x`, induced by the Riemannian norm of the ambient
tangent space. Its topology is by definition the quotient topology of the normal space, and its
group structure that of the normal space. It is not an instance, since it depends on the
metric. -/
abbrev normalSpaceNormedAddCommGroup (f : SmoothEmbedding I J n M N) (x : M) (hn : n ≠ 0) :
    NormedAddCommGroup (f.isImmersion.NormalSpace x hn) :=
  haveI : IsClosed (f.isImmersion.tangentRange x hn : Set (TangentSpace J (f x))) :=
    f.isImmersion.isClosed_tangentRange x hn
  let Q := Submodule.Quotient.normedAddCommGroup (f.isImmersion.tangentRange x hn)
  -- Restate the group and the uniform structure with the quotient group and the quotient topology
  -- of the normal space as literal fields, so that instances built on them are found for the
  -- normed structure.
  { Q with
    toAddCommGroup := inferInstance
    toUniformSpace := { Q.toUniformSpace with toTopologicalSpace := inferInstance } }

omit [FiniteDimensional ℝ V] in
/-- The normed space structure of the quotient norm `normalSpaceNormedAddCommGroup` on the normal
space at `x`. -/
abbrev normalSpaceNormedSpace (f : SmoothEmbedding I J n M N) (x : M) (hn : n ≠ 0) :
    letI := f.normalSpaceNormedAddCommGroup x hn
    NormedSpace ℝ (f.isImmersion.NormalSpace x hn) :=
  letI := f.normalSpaceNormedAddCommGroup x hn
  { Submodule.Quotient.normedSpace (f.isImmersion.tangentRange x hn) ℝ with toModule :=
      inferInstance }

end TauCeti.SmoothEmbedding
