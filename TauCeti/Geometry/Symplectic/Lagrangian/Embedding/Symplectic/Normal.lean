/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Representative
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Representative
public import TauCeti.Geometry.Symplectic.Lagrangian.SymplecticTangent
public import TauCeti.Geometry.Symplectic.Manifold.Flat
public import TauCeti.Geometry.Symplectic.Restrict
public import TauCeti.Geometry.Symplectic.SymplecticTransport
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# The symplectic normal bundle of a symplectic submanifold

Let `σ` be a nondegenerate two-form on a finite-dimensional manifold `N`, and let
`f : M → N` be a smooth embedding whose tangent images `df_x(T_x M)` are symplectic subspaces of
`(T_(f x) N, σ_(f x))` (`TauCeti.SmoothTwoForm.IsNondegenerate.HasSymplecticTangentImages`), so
that `f` parametrizes a symplectic submanifold. Each ambient tangent space then splits as

`T_(f x) N = df_x(T_x M) ⊕ df_x(T_x M)^σ`,

and the second summand, the *symplectic normal space* `(T M)^σ`
(`TauCeti.SmoothEmbedding.symplecticNormalSpace`), is a canonical complement of the
tangent space. This file identifies the intrinsic normal space `T_(f x) N / df_x(T_x M)` of the
embedding with it: every normal class contains exactly one vector of the symplectic complement,
its **symplectic representative** (`TauCeti.SmoothEmbedding.symplecticNormalRepresentative`). This
is the complement representative (`TauCeti.SmoothEmbedding.complementRepresentative`) of the
symplectic complement.

The symplectic complement is itself a symplectic subspace, so `σ` restricts to a linear symplectic
form on it. Transported to the normal space, this is the **normal symplectic form**
(`TauCeti.SmoothEmbedding.symplecticNormalForm`): two normal classes pair as their symplectic
representatives under `σ`. With this fibrewise form the normal bundle is the symplectic normal
bundle of the submanifold, the data on which the symplectic neighbourhood theorem is stated: two
symplectic submanifolds have symplectomorphic neighbourhood germs when their normal bundles are
isomorphic as symplectic vector bundles, compatibly with a symplectomorphism of the submanifolds.

Concretely, the symplectic representative of the class of `v` is `v - df_x u`, where `u` is the
tangent vector of `M` with `(f^* σ)(u, ·) = σ(v, df_x ·)`; it exists and is unique because
`f^* σ` is nondegenerate
(`TauCeti.SmoothEmbedding.symplecticNormalRepresentative_normalClass_eq_sub_mfderiv_inverse`).
This `u` is the **tangential part** of `v` (`TauCeti.SmoothEmbedding.symplecticTangentialPart`),
smooth along a smooth embedding (`TauCeti.SmoothEmbedding.contMDiff_symplecticTangentialPart`).
Inverting the flat map of the pulled-back form `f^* σ` along `M` therefore makes the
representatives depend smoothly on the base point and the normal vector: for a `C^n` embedding
the map from the normal bundle to the ambient tangent bundle is `C^m` when `m + 1 ≤ n` and
`m + 1 ≤ ∞` (so `m` is finite or `∞`, not analytic)
(`TauCeti.SmoothEmbedding.contMDiff_symplecticNormalRepresentative`). As for the orthogonal
representatives of a Riemannian metric
(`TauCeti.SmoothEmbedding.contMDiff_normalRepresentative`), this is an instance of
`TauCeti.SmoothEmbedding.contMDiff_of_eq_sub_mfderiv_inverse`, with the flat maps of `σ` and of
`f^* σ` in place of the ambient and induced metrics. No compactness of `M` and no closedness of `σ`
is used.

## Main definitions

* `TauCeti.SmoothEmbedding.symplecticNormalSpace`: the symplectic complement of the tangent space.
* `TauCeti.SmoothEmbedding.normalSpaceSymplecticComplementEquiv`: the normal space at `x` is
  isomorphic to the symplectic complement of the tangent space.
* `TauCeti.SmoothEmbedding.symplecticNormalRepresentative`: the symplectic representative of a
  normal class, as a continuous linear map into the ambient tangent space.
* `TauCeti.SmoothEmbedding.symplecticNormalSpaceForm`: the restriction of `σ` to the symplectic
  complement, a linear symplectic form there.
* `TauCeti.SmoothEmbedding.symplecticNormalForm`: the linear symplectic form on each normal space.
* `TauCeti.SmoothEmbedding.symplecticTangentialPart`: the tangential part of an ambient tangent
  vector, the component in `T_x M` of the splitting `T_(f x) N = df_x(T_x M) ⊕ df_x(T_x M)^σ`.

## Main results

* `TauCeti.SmoothEmbedding.symplecticNormalRepresentative_eq_iff`: the symplectic representative is
  the unique vector of the symplectic complement in its normal class.
* `TauCeti.SmoothEmbedding.range_symplecticNormalRepresentative`: the representatives fill the
  symplectic complement.
* `TauCeti.SmoothEmbedding.symplecticNormalForm_apply`,
  `TauCeti.SmoothEmbedding.symplecticNormalForm_normalClass`: the normal symplectic form pairs
  normal classes as their representatives, equivalently as any representative of the first class
  against the symplectic representative of the second.
* `TauCeti.SmoothEmbedding.contMDiff_symplecticNormalRepresentative_normalClass`: for a `C^n`
  embedding with `m + 1 ≤ n` and `m + 1 ≤ ∞` (so `m` is not analytic), the symplectic
  projection, the symplectic representative of the normal class of an ambient tangent vector, is
  `C^m` on the pulled-back ambient tangent bundle.
* `TauCeti.SmoothEmbedding.contMDiff_symplecticNormalRepresentative`: for a `C^n` embedding with
  `m + 1 ≤ n` and `m + 1 ≤ ∞` (so `m` is not analytic), the symplectic representatives are `C^m`
  on the normal bundle.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 3.4 (the symplectic normal bundle and the symplectic
  neighbourhood theorem, Theorem 3.4.10).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 7.
-/

public section

noncomputable section

open Bundle Manifold Function
open scoped ContDiff Manifold

namespace TauCeti.SmoothEmbedding

open SmoothTwoForm

variable {E V H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {n : ℕ∞ω} {σ : SmoothTwoForm J N} {hσ : σ.IsNondegenerate}

/-! ### Symplectic representatives of normal classes -/

section Pointwise

omit [FiniteDimensional ℝ V] in
/-- The tangent space of the embedding at `x` is a symplectic subspace. -/
private theorem isSymplectic_tangentRange (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0) :
    (hσ.symplecticFormAt (f x)).IsSymplectic (f.isImmersion.tangentRange x hn) :=
  IsNondegenerate.hasSymplecticTangentImages_iff_forall.1 h x

/-- The **symplectic normal space** of an embedding `f` at `x` for a nondegenerate two-form `σ`:
the symplectic complement `df_x(T_x M)^σ` of the tangent space in `T_(f x) N`. -/
def symplecticNormalSpace (f : SmoothEmbedding I J n M N) (hσ : σ.IsNondegenerate) (x : M)
    (hn : n ≠ 0) : Submodule ℝ (TangentSpace J (f x)) :=
  (hσ.symplecticFormAt (f x)).orthogonal (f.isImmersion.tangentRange x hn)

omit [FiniteDimensional ℝ V] in
/-- The symplectic normal space is the symplectic complement of the tangent range. -/
theorem symplecticNormalSpace_def (f : SmoothEmbedding I J n M N) (hσ : σ.IsNondegenerate)
    (x : M) (hn : n ≠ 0) :
    f.symplecticNormalSpace hσ x hn =
      (hσ.symplecticFormAt (f x)).orthogonal (f.isImmersion.tangentRange x hn) :=
  (rfl)

omit [FiniteDimensional ℝ V] in
/-- An ambient tangent vector lies in the symplectic normal space exactly when `σ` pairs every
tangent vector of the embedded submanifold with it to zero. -/
@[simp]
theorem mem_symplecticNormalSpace_iff {f : SmoothEmbedding I J n M N} {x : M} {hn : n ≠ 0}
    {w : TangentSpace J (f x)} :
    w ∈ f.symplecticNormalSpace hσ x hn ↔
      ∀ u : TangentSpace I x, SmoothBundleForm.eval₂ σ (f x) (mfderiv I J f x u) w = 0 := by
  simp [symplecticNormalSpace_def]

/-- At a point of a symplectic submanifold embedding the symplectic normal space is a symplectic
subspace. -/
theorem isSymplectic_symplecticNormalSpace (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0) :
    (hσ.symplecticFormAt (f x)).IsSymplectic (f.symplecticNormalSpace hσ x hn) :=
  (isSymplectic_tangentRange f h x hn).orthogonal

/-- The **fibre form of the symplectic normal space** of a symplectic submanifold embedding at
`x`: the restriction of `σ_(f x)` to the symplectic complement of the tangent space, a linear
symplectic form there. -/
def symplecticNormalSpaceForm (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0) :
    SymplecticForm (f.symplecticNormalSpace hσ x hn) :=
  (hσ.symplecticFormAt (f x)).restrict _
    (f.isSymplectic_symplecticNormalSpace h x hn).nondegenerate_restrict

/-- The fibre form of the symplectic normal space evaluates as `σ`. -/
@[simp]
theorem symplecticNormalSpaceForm_apply (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0)
    (v w : f.symplecticNormalSpace hσ x hn) :
    f.symplecticNormalSpaceForm h x hn v w = SmoothBundleForm.eval₂ σ (f x) v w := by
  rw [symplecticNormalSpaceForm, SymplecticForm.restrict_apply,
    IsNondegenerate.symplecticFormAt_apply]

/-- In a finite-dimensional manifold, a symplectic tangent space and its symplectic complement,
the symplectic normal space, are topological complements. -/
theorem isTopCompl_tangentRange_symplecticNormalSpace (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0) :
    Submodule.IsTopCompl (f.isImmersion.tangentRange x hn) (f.symplecticNormalSpace hσ x hn) := by
  have : FiniteDimensional ℝ (TangentSpace J (f x)) := inferInstanceAs (FiniteDimensional ℝ V)
  exact ⟨(isSymplectic_tangentRange f h x hn).isCompl,
    LinearMap.continuous_of_finiteDimensional _⟩

/-- Symplectic representatives identify the intrinsic normal space of a symplectic submanifold
embedding with the symplectic complement of its tangent space. -/
def normalSpaceSymplecticComplementEquiv (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0) :
    f.isImmersion.NormalSpace x hn ≃L[ℝ] f.symplecticNormalSpace hσ x hn :=
  f.normalSpaceComplementEquiv x hn (f.isTopCompl_tangentRange_symplecticNormalSpace h x hn)

/-- The inverse of the symplectic-representative equivalence takes the normal class of a vector of
the symplectic complement. -/
@[simp]
theorem normalSpaceSymplecticComplementEquiv_symm_apply (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0)
    (v : f.symplecticNormalSpace hσ x hn) :
    (f.normalSpaceSymplecticComplementEquiv h x hn).symm v = f.isImmersion.normalClass x hn v :=
  f.normalSpaceComplementEquiv_symm_apply x hn _ v

/-- The **symplectic representative** of a normal class of a symplectic submanifold embedding:
the unique vector of the class lying in the symplectic complement of the tangent space. -/
def symplecticNormalRepresentative (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0) :
    f.isImmersion.NormalSpace x hn →L[ℝ] TangentSpace J (f x) :=
  f.complementRepresentative x hn (f.isTopCompl_tangentRange_symplecticNormalSpace h x hn)

/-- The symplectic representative is the vector given by the symplectic-representative
equivalence. -/
theorem symplecticNormalRepresentative_apply (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0)
        (v : f.isImmersion.NormalSpace x hn) :
    f.symplecticNormalRepresentative h x hn v = f.normalSpaceSymplecticComplementEquiv h x hn v :=
  f.complementRepresentative_apply x hn _ v

/-- Taking the normal class of the symplectic representative recovers the original class. -/
@[simp]
theorem normalClass_symplecticNormalRepresentative (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0)
        (v : f.isImmersion.NormalSpace x hn) :
    f.isImmersion.normalClass x hn (f.symplecticNormalRepresentative h x hn v) = v :=
  f.normalClass_complementRepresentative x hn _ v

/-- Symplectic representatives lie in the symplectic normal space. -/
theorem symplecticNormalRepresentative_mem_symplecticNormalSpace (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0)
        (v : f.isImmersion.NormalSpace x hn) :
    f.symplecticNormalRepresentative h x hn v ∈ f.symplecticNormalSpace hσ x hn :=
  f.complementRepresentative_mem x hn _ v

/-- The symplectic representative is the unique vector of the symplectic complement of the tangent
space in its normal class. -/
theorem symplecticNormalRepresentative_eq_iff (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0)
        (v : f.isImmersion.NormalSpace x hn)
    (w : TangentSpace J (f x)) :
    f.symplecticNormalRepresentative h x hn v = w ↔
      w ∈ f.symplecticNormalSpace hσ x hn ∧ f.isImmersion.normalClass x hn w = v :=
  f.complementRepresentative_eq_iff x hn _ v w

/-- A vector of the symplectic complement is the symplectic representative of its own normal
class. -/
@[simp]
theorem symplecticNormalRepresentative_normalClass_of_mem (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0) {w : TangentSpace J (f x)}
    (hw : w ∈ f.symplecticNormalSpace hσ x hn) :
    f.symplecticNormalRepresentative h x hn (f.isImmersion.normalClass x hn w) = w :=
  f.complementRepresentative_normalClass_of_mem x hn _ hw

/-- The symplectic representatives fill the symplectic complement of the tangent space. -/
theorem range_symplecticNormalRepresentative (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0) :
    LinearMap.range (f.symplecticNormalRepresentative h x hn).toLinearMap =
      f.symplecticNormalSpace hσ x hn :=
  f.range_complementRepresentative x hn _

/-- Taking symplectic representatives is injective. -/
theorem symplecticNormalRepresentative_injective (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0) :
    Injective (f.symplecticNormalRepresentative h x hn) :=
  f.complementRepresentative_injective x hn _

/-- A symplectic representative pairs to zero under `σ` with every tangent vector of the
embedded submanifold. -/
theorem eval₂_symplecticNormalRepresentative_mfderiv (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0)
        (v : f.isImmersion.NormalSpace x hn)
    (w : TangentSpace I x) :
    SmoothBundleForm.eval₂ σ (f x) (f.symplecticNormalRepresentative h x hn v)
      (mfderiv I J f x w) = 0 := by
  rw [← IsNondegenerate.symplecticFormAt_apply hσ]
  exact SymplecticForm.mem_orthogonal_iff'.1
    (f.symplecticNormalRepresentative_mem_symplecticNormalSpace h x hn v) _ ⟨w, rfl⟩

/-- Every tangent vector of the embedded submanifold pairs to zero under `σ` with a symplectic
representative. -/
theorem eval₂_mfderiv_symplecticNormalRepresentative (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0)
        (v : f.isImmersion.NormalSpace x hn)
    (w : TangentSpace I x) :
    SmoothBundleForm.eval₂ σ (f x) (mfderiv I J f x w)
      (f.symplecticNormalRepresentative h x hn v) = 0 := by
  rw [← IsNondegenerate.symplecticFormAt_apply hσ]
  exact SymplecticForm.mem_orthogonal_iff.1
    (f.symplecticNormalRepresentative_mem_symplecticNormalSpace h x hn v) _ ⟨w, rfl⟩

/-- The pairings `v ↦ σ(v, df_x ·)` of an ambient tangent vector with the tangent space of the
embedded manifold, as covectors on `T_x M`. -/
def tangentPairing (f : SmoothEmbedding I J n M N) (σ : SmoothTwoForm J N) (x : M) :
    TangentSpace J (f x) →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ E V ℝ).flip (mfderiv I J f x)).comp (flat σ (f x))

omit [FiniteDimensional ℝ V] in
/-- The pairing of `v` with the tangent space is the covector `σ(v, ·)` composed with `df_x`. -/
theorem tangentPairing_apply (f : SmoothEmbedding I J n M N) (σ : SmoothTwoForm J N) (x : M)
    (v : TangentSpace J (f x)) :
    f.tangentPairing σ x v = (flat σ (f x) v).comp (mfderiv I J f x) := by
  rw [tangentPairing]
  -- `comp_apply`, `flip_apply` and `compL_apply` hold by `rfl` but cannot be applied here: the
  -- tangent-space instances do not unify with the model-space instances they expect.
  rfl

omit [FiniteDimensional ℝ V] in
/-- The composite of `tangentPairing` with `df_x` is the flat map of the pulled-back form
`f^* σ` at `x`. -/
theorem tangentPairing_comp_apply (f : SmoothEmbedding I J n M N) (σ : SmoothTwoForm J N)
    (x : M) (u w : TangentSpace I x) :
    (f.tangentPairing σ x).comp (mfderiv I J f x) u w =
      SmoothBundleForm.eval₂ σ (f x) (mfderiv I J f x u) (mfderiv I J f x w) := by
  rw [ContinuousLinearMap.comp_apply, tangentPairing_apply, ContinuousLinearMap.comp_apply,
    flat_apply]

omit [FiniteDimensional ℝ V] in
/-- For an embedding whose tangent images are symplectic subspaces, a bilinear form `a` on `T_x M`
with `a u w = σ(df_x u, df_x w)`, the flat map of the pulled-back form `f^* σ` at `x`, is
invertible. -/
theorem isInvertible_of_eval₂_mfderiv [FiniteDimensional ℝ E]
    (f : SmoothEmbedding I J n M N) (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0)
    (a : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (ha : ∀ u w, a u w = SmoothBundleForm.eval₂ σ (f x) (mfderiv I J f x u) (mfderiv I J f x w)) :
    a.IsInvertible := by
  -- A tangent vector `u` with `σ(df_x u, df_x ·) = 0` has `df_x u` in the tangent space and in
  -- its symplectic complement, so `df_x u = 0`, and `df_x` is injective.
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  refine ContinuousLinearMap.isInvertible_of_separatingLeft fun u hu ↦ ?_
  have hdu := IsNondegenerate.hasSymplecticTangentImages_iff.1 h x u
    fun w ↦ (ha u w).symm.trans (hu w)
  exact (injective_iff_map_eq_zero _).1 (f.isImmersion.mfderiv_injective hn x) u hdu

/-- **The symplectic representative as a tangential correction.** Let `a` be the flat map of the
pulled-back form at `x`, `a u w = σ(df_x u, df_x w)`, which is invertible because `f^* σ` is
nondegenerate. The symplectic representative of the class of `v` is `v - df_x u`, where
`u = a⁻¹ (σ(v, df_x ·))` is the tangent vector whose image carries the pairings of `v` with the
tangent space. -/
theorem symplecticNormalRepresentative_normalClass_eq_sub_mfderiv_inverse
    [FiniteDimensional ℝ E] (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0)
    (a : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (ha : ∀ u w, a u w = SmoothBundleForm.eval₂ σ (f x) (mfderiv I J f x u) (mfderiv I J f x w))
    (v : TangentSpace J (f x)) :
    f.symplecticNormalRepresentative h x hn (f.isImmersion.normalClass x hn v) =
      v - mfderiv I J f x (a.inverse ((flat σ (f x) v).comp (mfderiv I J f x))) := by
  set d := mfderiv I J f x
  have hinv := isInvertible_of_eval₂_mfderiv f h x hn a ha
  apply (f.symplecticNormalRepresentative_eq_iff h x hn _ _).2
  refine ⟨SymplecticForm.mem_orthogonal_iff'.2 ?_, ?_⟩
  · rintro _ ⟨w, rfl⟩
    rw [ContinuousLinearMap.coe_coe]
    have hpair := DFunLike.congr_fun (hinv.self_apply_inverse ((flat σ (f x) v).comp d)) w
    rw [ContinuousLinearMap.comp_apply, flat_apply, ha] at hpair
    rw [IsNondegenerate.symplecticFormAt_apply, SmoothBundleForm.eval₂_sub_left]
    exact sub_eq_zero.2 hpair.symm
  · rw [map_sub, Manifold.IsImmersion.normalClass_mfderiv, sub_zero]

/-- The **tangential part** of an ambient tangent vector `v` along a symplectic submanifold
`f : M → N`: the tangent vector `u` of `M` with `df_x u = v - r`, where `r` is the symplectic
representative of the normal class of `v` (`SmoothEmbedding.mfderiv_symplecticTangentialPart`).
With the symplectic projection, it splits `T_(f x) N` as `T_x M × (T_x M)^σ`. -/
def symplecticTangentialPart (σ : SmoothTwoForm J N) (f : SmoothEmbedding I J n M N) (x : M) :
    TangentSpace J (f x) →L[ℝ] TangentSpace I x :=
  ((f.tangentPairing σ x).comp (mfderiv I J f x)).inverse.comp (f.tangentPairing σ x)

omit [FiniteDimensional ℝ V] in
/-- The tangential part of `v` inverts the induced form on the pairings `σ(v, df_x ·)`. -/
private theorem symplecticTangentialPart_apply (σ : SmoothTwoForm J N)
    (f : SmoothEmbedding I J n M N) (x : M) (v : TangentSpace J (f x)) :
    symplecticTangentialPart σ f x v = ((f.tangentPairing σ x).comp (mfderiv I J f x)).inverse
      ((flat σ (f x) v).comp (mfderiv I J f x)) := by
  rw [symplecticTangentialPart, ContinuousLinearMap.comp_apply, tangentPairing_apply]

/-- The tangential part of `v` is sent by `df_x` to `v` minus the symplectic representative of the
normal class of `v`. -/
theorem mfderiv_symplecticTangentialPart [FiniteDimensional ℝ E] (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0) (v : TangentSpace J (f x)) :
    mfderiv I J f x (symplecticTangentialPart σ f x v) =
      v - f.symplecticNormalRepresentative h x hn (f.isImmersion.normalClass x hn v) := by
  rw [f.symplecticNormalRepresentative_normalClass_eq_sub_mfderiv_inverse h x hn _
    (f.tangentPairing_comp_apply σ x) v, sub_sub_cancel, symplecticTangentialPart_apply]

/-- The tangential part of the tangent vector `df_x u` of the submanifold is `u`. -/
@[simp]
theorem symplecticTangentialPart_mfderiv [FiniteDimensional ℝ E] (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0) (u : TangentSpace I x) :
    symplecticTangentialPart σ f x (mfderiv I J f x u) = u := by
  apply f.isImmersion.mfderiv_injective hn x
  simp [mfderiv_symplecticTangentialPart f h x hn]

/-- The tangential part of a symplectic representative is zero. -/
@[simp]
theorem symplecticTangentialPart_symplecticNormalRepresentative [FiniteDimensional ℝ E]
    (f : SmoothEmbedding I J n M N) (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0)
    (ν : f.isImmersion.NormalSpace x hn) :
    symplecticTangentialPart σ f x (f.symplecticNormalRepresentative h x hn ν) = 0 := by
  apply f.isImmersion.mfderiv_injective hn x
  simp [mfderiv_symplecticTangentialPart f h x hn]

omit [FiniteDimensional ℝ V] in
/-- The tangential part of a vector `σ`-orthogonal to the tangent space of the submanifold is
zero. -/
theorem symplecticTangentialPart_eq_zero (f : SmoothEmbedding I J n M N) {x : M}
    {v : TangentSpace J (f x)}
    (hv : ∀ u, SmoothBundleForm.eval₂ σ (f x) (mfderiv I J f x u) v = 0) :
    symplecticTangentialPart σ f x v = 0 := by
  -- The pairings `σ(v, df_x ·)`, which the tangential part inverts, vanish.
  have h : (flat σ (f x) v).comp (mfderiv I J f x) = 0 := ContinuousLinearMap.ext fun u ↦ by
    simp only [ContinuousLinearMap.comp_apply, flat_apply, SmoothBundleForm.eval₂_swap σ (f x) v,
      hv, neg_zero, zero_apply]
  rw [symplecticTangentialPart_apply, h, map_zero]

end Pointwise

/-! ### The normal symplectic form -/

section NormalForm

/-- The **normal symplectic form** of a symplectic submanifold embedding at `x`: the linear
symplectic form on the normal space under which two normal classes pair as their symplectic
representatives under `σ`. It is the restriction of `σ` to the symplectic complement of the
tangent space (`TauCeti.SmoothEmbedding.symplecticNormalSpaceForm`), transported to the normal
space. -/
def symplecticNormalForm (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0) :
    SymplecticForm (f.isImmersion.NormalSpace x hn) :=
  (f.symplecticNormalSpaceForm h x hn).transport
    (f.normalSpaceSymplecticComplementEquiv h x hn).symm.toLinearEquiv

/-- The normal symplectic form pairs two normal classes as their symplectic representatives. -/
@[simp]
theorem symplecticNormalForm_apply (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0)
        (v w : f.isImmersion.NormalSpace x hn) :
    f.symplecticNormalForm h x hn v w =
      SmoothBundleForm.eval₂ σ (f x) (f.symplecticNormalRepresentative h x hn v)
        (f.symplecticNormalRepresentative h x hn w) := by
  rw [symplecticNormalForm, SymplecticForm.transport_apply, symplecticNormalSpaceForm_apply,
    ContinuousLinearEquiv.coe_symm_toLinearEquiv,
    ContinuousLinearEquiv.symm_symm, ← symplecticNormalRepresentative_apply,
    ← symplecticNormalRepresentative_apply]

/-- The normal symplectic form evaluates on the class of any ambient tangent vector `v` as `σ` on
`v` and the symplectic representative of the second class: the tangential part of `v` pairs to
zero with the symplectic complement. -/
theorem symplecticNormalForm_normalClass (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0) (v : TangentSpace J (f x))
    (w : f.isImmersion.NormalSpace x hn) :
    f.symplecticNormalForm h x hn (f.isImmersion.normalClass x hn v) w =
      SmoothBundleForm.eval₂ σ (f x) v (f.symplecticNormalRepresentative h x hn w) := by
  rw [symplecticNormalForm_apply]
  -- The two representatives of the class of `v` differ by a tangent vector `d u`.
  obtain ⟨u, hu⟩ := (f.isImmersion.normalClass_eq_iff x hn _ _).1
    (f.normalClass_symplecticNormalRepresentative h x hn (f.isImmersion.normalClass x hn v))
  rw
      [← sub_add_cancel
          (f.symplecticNormalRepresentative h x hn (f.isImmersion.normalClass x hn v)) v,
    ← hu, ContinuousLinearMap.coe_coe]
  rw [SmoothBundleForm.eval₂_add_left, eval₂_mfderiv_symplecticNormalRepresentative, zero_add]

/-- On classes of vectors of the symplectic complement, the normal symplectic form is `σ`. -/
theorem symplecticNormalForm_normalClass_normalClass (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (x : M) (hn : n ≠ 0) (v : TangentSpace J (f x))
    {w : TangentSpace J (f x)}
    (hw : w ∈ f.symplecticNormalSpace hσ x hn) :
    f.symplecticNormalForm h x hn (f.isImmersion.normalClass x hn v)
        (f.isImmersion.normalClass x hn w) =
      SmoothBundleForm.eval₂ σ (f x) v w := by
  rw [symplecticNormalForm_normalClass,
    symplecticNormalRepresentative_normalClass_of_mem _ h x hn hw]

end NormalForm

/-! ### Smoothness of the symplectic representatives -/

section Smooth

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] {m : ℕ∞ω}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- **Smooth flat map of the pulled-back form.** A family `a` of bilinear forms on the tangent
spaces of `M` with `a x u w = σ(df_x u, df_x w)`, the flat maps of the pulled-back form `f^* σ`,
is a `C^m` section for a `C^n` embedding with `m + 1 ≤ n` and `m + 1 ≤ ∞`. -/
theorem contMDiff_of_eval₂_mfderiv (f : SmoothEmbedding I J n M N) (hm : m + 1 ≤ n)
    (hm' : m + 1 ≤ ∞) {a : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (ha : ∀ x u w,
      a x u w = SmoothBundleForm.eval₂ σ (f x) (mfderiv I J f x u) (mfderiv I J f x w)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) m
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x (a x)) := by
  have hmtop : m ≤ ∞ := le_self_add.trans hm'
  have : IsManifold I (m + 1) M := .of_le hm'
  have : IsManifold J (m + 1) N := .of_le hm'
  let τ := TauCeti.mpullback I J f σ.val
  have hτ : IsSmoothForm I m τ :=
    IsSmoothForm.mpullback ((isSmoothForm_def m σ.val).2 ((SmoothForm.contMDiff σ).of_le hmtop))
      (f.contMDiff.of_le hm)
  -- `a` is the currying of `τ`.
  obtain rfl : a = fun x ↦ ContinuousAlternatingMap.flatL ℝ E ℝ (τ x) := by
    refine funext fun x ↦ ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun w ↦ ?_
    refine (ha x u w).trans (((ContinuousAlternatingMap.flatL_apply_apply (E := E) (τ x) u w).trans
      (mpullback_apply_pair f σ.val x u w)).trans ?_).symm
    rw [SmoothBundleForm.eval₂_apply]
  exact fun x₀ ↦ contMDiffAt_sectionAlong_flatL (b := fun x ↦ x) (σ := τ) (hτ.contMDiff x₀)

/-- **Smooth symplectic projection.** The symplectic representative of the normal class of an
ambient tangent vector, the projection onto the symplectic complement of the tangent space along
it, is `C^m` on the pulled-back ambient tangent bundle for a `C^n` symplectic submanifold
embedding with `m + 1 ≤ n` and `m + 1 ≤ ∞` (so `m` is finite or `∞`, not analytic). Both the
base point and the ambient tangent vector may vary. -/
theorem contMDiff_symplecticNormalRepresentative_normalClass (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (hn : n ≠ 0) (hm : m + 1 ≤ n) (hm' : m + 1 ≤ ∞) :
    ContMDiff (I.prod 𝓘(ℝ, V)) (J.prod 𝓘(ℝ, V)) m
      (fun p : TotalSpace V ((f : M → N) *ᵖ (TangentSpace J)) ↦
        (⟨f p.proj, f.symplecticNormalRepresentative h p.proj hn
            (f.isImmersion.normalClass p.proj hn p.snd)⟩ :
          TangentBundle J N)) := by
  have hmtop : m ≤ ∞ := le_self_add.trans hm'
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  have : IsManifold I (m + 1) M := .of_le hm'
  have : IsManifold J (m + 1) N := .of_le hm'
  -- The flat map of the pulled-back form `f^* σ` is a `C^m` section, invertible at every point.
  let a (x : M) := (f.tangentPairing σ x).comp (mfderiv I J f x)
  have ha := f.tangentPairing_comp_apply σ
  have hacont := f.contMDiff_of_eval₂_mfderiv hm hm' ha
  exact f.contMDiff_of_eq_sub_mfderiv_inverse hm hacont
    (fun x ↦ isInvertible_of_eval₂_mfderiv f h x hn (a x) (ha x)) ((contMDiff_flat σ).of_le hmtop)
    _ fun x v ↦
      f.symplecticNormalRepresentative_normalClass_eq_sub_mfderiv_inverse h x hn (a x) (ha x) v

omit [FiniteDimensional ℝ V] in
/-- **Smoothness of the tangential part.** Along a `C^n` symplectic submanifold embedding, the
tangential part of an ambient tangent vector is a `C^m` map from the pulled-back ambient tangent
bundle to the tangent bundle of the submanifold, for `m + 1 ≤ n` and `m + 1 ≤ ∞` (so `m` is
finite or `∞`, not analytic). -/
theorem contMDiff_symplecticTangentialPart (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (hm : m + 1 ≤ n) (hm' : m + 1 ≤ ∞) :
    ContMDiff (I.prod 𝓘(ℝ, V)) (I.prod 𝓘(ℝ, E)) m
      (fun p : TotalSpace V ((f : M → N) *ᵖ (TangentSpace J)) ↦
        (⟨p.proj, symplecticTangentialPart σ f p.proj p.snd⟩ : TangentBundle I M)) := by
  have hn : n ≠ 0 := by rintro rfl; simp at hm
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  have : IsManifold I (m + 1) M := .of_le hm'
  have : IsManifold J (m + 1) N := .of_le hm'
  exact (f.contMDiff_inverse_comp_mfderiv hm
    (f.contMDiff_of_eval₂_mfderiv hm hm' (f.tangentPairing_comp_apply σ))
    (fun x ↦ f.isInvertible_of_eval₂_mfderiv h x hn _ (f.tangentPairing_comp_apply σ x))
    ((contMDiff_flat σ).of_le (le_self_add.trans hm'))).congr fun p ↦
    congrArg (TotalSpace.mk p.proj) (symplecticTangentialPart_apply σ f p.proj p.snd)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **Smooth symplectic representatives.** The map taking an intrinsic normal vector of a
symplectic submanifold embedding to its symplectic representative in the ambient tangent bundle
is `C^m` for a `C^n` embedding with `m + 1 ≤ n` and `m + 1 ≤ ∞` (so `m` is finite or `∞`, not
analytic). -/
theorem contMDiff_symplecticNormalRepresentative (f : SmoothEmbedding I J n M N)
    (h : hσ.HasSymplecticTangentImages I f) (hn : n ≠ 0) (hm : m + 1 ≤ n) (hm' : m + 1 ≤ ∞)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E) :
    haveI : IsManifold I 1 M := .of_le (n := ∞) (by simp)
    letI := f.normalSpaceFiberBundle hn hdim
    ContMDiff (I.prod 𝓘(ℝ, P)) (J.prod 𝓘(ℝ, V)) m
      (fun p : TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn) ↦
        (⟨f p.proj, f.symplecticNormalRepresentative h p.proj hn p.snd⟩ : TangentBundle J N)) := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  have : IsManifold I (m + 1) M := .of_le hm'
  have : IsManifold J (m + 1) N := .of_le hm'
  exact f.contMDiff_normalBundle_of_contMDiff_normalClass hn hm hdim
    (fun x v ↦ f.symplecticNormalRepresentative h x hn v)
    (f.contMDiff_symplecticNormalRepresentative_normalClass h hn hm hm')

end Smooth

end TauCeti.SmoothEmbedding
