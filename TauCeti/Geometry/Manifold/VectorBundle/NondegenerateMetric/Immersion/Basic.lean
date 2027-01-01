/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.InducedMetric
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Signature
public import TauCeti.Topology.Algebra.Module.BilinearForm.Pullback
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# The tangent and normal splitting along a nondegenerate immersion

Let `f : M → N` be a map into a manifold with a nondegenerate metric `g`, of any signature. The
*induced form* at `x` is the symmetric form `(v, w) ↦ g (df_x v, df_x w)` on `T_x M`. It can be
degenerate even when `df_x` is injective, for instance along a null hypersurface. Where the induced
form is *strong*, that is, invertible as a map into the continuous dual, the ambient tangent space
splits `g`-orthogonally as

`T_{f x} N = range df_x ⊕ (range df_x)^⊥`,

and this file gives the two projections: the *tangential part* `T w ∈ T_x M`, determined by
`g (df_x (T w), df_x v) = g (w, df_x v)`, and the *normal part* `N w = w - df_x (T w)`. When the
model space of `M` has finite dimension, strong means nondegenerate; the splitting itself needs no
finiteness, and `g` need not be strong.

The metric `g` is nondegenerate on the normal space. For a finite-dimensional ambient space, the
signatures of the induced form and of the normal space add up to that of `g`. If the induced forms
are nondegenerate at every point and `f` is at least `C¹`, they are the metric
`TauCeti.Manifold.ContMDiffNondegenerateMetric.inducedMetric`.

## Main definitions

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `tangentialPart`, `normalPart`: the two parts of an ambient tangent vector.
* `orthogonalNormalSpace`: the `g`-orthogonal complement of the range of the differential.

## Main results

* `eq_tangentialPart_iff`: the characterization of the tangential part.
* `isCompl_range_orthogonalNormalSpace`: the splitting.
* `nondegenerate_restrict_orthogonalNormalSpace`: the normal space is nondegenerate.
* `contMDiffAt_tangentialPart_apply`, `contMDiffAt_normalPart_apply`: regularity of the two parts of
  a field along `f`.
* `exists_contMDiffAt_eventually_mem_orthogonalNormalSpace`: every normal vector extends to a field
  along `f` that is normal near its point and `C^n` at it.
* `finrank_orthogonalNormalSpace_add_finrank`: the dimension of the normal space.
* `signature_eq_add`: additivity of signatures.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Chapter 4 (semi-Riemannian submanifolds).
-/

public section

noncomputable section

open Bundle Filter Module
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {k : ℕ∞ω} (g : ContMDiffNondegenerateMetric (I := J) (M := N) k) (f : M → N)

/-! ### The two parts of an ambient tangent vector -/

/-- The **tangential part** of an ambient tangent vector `w` at `f x`: the vector `T w` of `T_x M`
with `g (df_x (T w), df_x v) = g (w, df_x v)` for all `v`, if the induced form at `x` is invertible
as a map into the continuous dual, and `0` otherwise. -/
def tangentialPart (x : M) : TangentSpace J (f x) →L[ℝ] TangentSpace I x :=
  (g (f x)).rangeCoord (mfderiv I J f x)

theorem tangentialPart_def (x : M) :
    g.tangentialPart I f x = (g (f x)).rangeCoord (mfderiv I J f x) := (rfl)

/-- The tangential part is the sharp, for the induced form, of the covector `v ↦ g (w, df_x v)`. -/
theorem tangentialPart_apply (x : M) (w : TangentSpace J (f x)) :
    g.tangentialPart I f x w =
      (g.inducedFormL I f x).inverse ((g (f x) w).comp (mfderiv I J f x)) := by
  rw [tangentialPart, ContinuousLinearMap.rangeCoord_apply, inducedFormL_def]

/-- The **normal part** `w - df_x (T w)` of an ambient tangent vector `w` at `f x`, where `T w` is
its tangential part. -/
def normalPart (x : M) : TangentSpace J (f x) →L[ℝ] TangentSpace J (f x) :=
  (g (f x)).orthogonalComplementProjection (mfderiv I J f x)

theorem normalPart_def (x : M) :
    g.normalPart I f x = (g (f x)).orthogonalComplementProjection (mfderiv I J f x) := (rfl)

theorem normalPart_apply (x : M) (w : TangentSpace J (f x)) :
    g.normalPart I f x w = w - mfderiv I J f x (g.tangentialPart I f x w) :=
  ContinuousLinearMap.orthogonalComplementProjection_apply w

/-- The **normal space** of `f` at `x`: the `g`-orthogonal complement of the range of `df_x` in the
ambient tangent space at `f x`. It is attached to the source point, so that a self-intersection of
the image causes no trouble. -/
def orthogonalNormalSpace (x : M) : Submodule ℝ (TangentSpace J (f x)) :=
  (g (f x)).toBilinForm.orthogonal (mfderiv I J f x).range

theorem orthogonalNormalSpace_def (x : M) :
    g.orthogonalNormalSpace I f x = (g (f x)).toBilinForm.orthogonal (mfderiv I J f x).range :=
  (rfl)

variable {I g f} {x : M}

/-- A vector is normal when it is orthogonal to the image of every tangent vector. -/
theorem mem_orthogonalNormalSpace_iff {w : TangentSpace J (f x)} :
    w ∈ g.orthogonalNormalSpace I f x ↔ ∀ v, g (f x) w (mfderiv I J f x v) = 0 := by
  rw [orthogonalNormalSpace_def, ContinuousLinearMap.mem_orthogonal_range_iff (g.symm (f x)).isRefl]

variable (I g f) in
/-- An ambient tangent vector is the sum of its tangential and normal parts. -/
@[simp]
theorem mfderiv_tangentialPart_add_normalPart (x : M) (w : TangentSpace J (f x)) :
    mfderiv I J f x (g.tangentialPart I f x w) + g.normalPart I f x w = w :=
  ContinuousLinearMap.apply_rangeCoord_add_orthogonalComplementProjection _ _ w

/-- The tangential part of a normal vector vanishes. -/
theorem tangentialPart_eq_zero_of_mem {w : TangentSpace J (f x)}
    (hw : w ∈ g.orthogonalNormalSpace I f x) :
    g.tangentialPart I f x w = 0 :=
  ContinuousLinearMap.rangeCoord_eq_zero (mem_orthogonalNormalSpace_iff.1 hw)

/-- A normal vector is its own normal part. -/
theorem normalPart_eq_self_of_mem {w : TangentSpace J (f x)}
    (hw : w ∈ g.orthogonalNormalSpace I f x) : g.normalPart I f x w = w :=
  ContinuousLinearMap.orthogonalComplementProjection_eq_self (mem_orthogonalNormalSpace_iff.1 hw)

section Strong

variable (hx : (g.inducedFormL I f x).IsInvertible)
include hx

/-- An ambient tangent vector and the image of its tangential part have the same pairings with the
images of tangent vectors. -/
theorem apply_mfderiv_tangentialPart_left (w : TangentSpace J (f x)) (v : TangentSpace I x) :
    g (f x) (mfderiv I J f x (g.tangentialPart I f x w)) (mfderiv I J f x v) =
      g (f x) w (mfderiv I J f x v) :=
  ContinuousLinearMap.apply_rangeCoord_left (inducedFormL_def I g f x ▸ hx) w v

/-- A vector `u` is the tangential part of `w` if `g (df_x u, df_x v) = g (w, df_x v)` for all
`v`. -/
theorem eq_tangentialPart_iff {w : TangentSpace J (f x)} {u : TangentSpace I x} :
    u = g.tangentialPart I f x w ↔
      ∀ v, g (f x) (mfderiv I J f x u) (mfderiv I J f x v) = g (f x) w (mfderiv I J f x v) :=
  ContinuousLinearMap.eq_rangeCoord_iff (inducedFormL_def I g f x ▸ hx)

/-- The tangential part of the image of a tangent vector is that vector. -/
@[simp]
theorem tangentialPart_mfderiv (v : TangentSpace I x) :
    g.tangentialPart I f x (mfderiv I J f x v) = v :=
  ContinuousLinearMap.rangeCoord_apply_self (inducedFormL_def I g f x ▸ hx) v

/-- The normal part of the image of a tangent vector vanishes. -/
@[simp]
theorem normalPart_mfderiv (v : TangentSpace I x) :
    g.normalPart I f x (mfderiv I J f x v) = 0 :=
  ContinuousLinearMap.orthogonalComplementProjection_apply_self (inducedFormL_def I g f x ▸ hx) v

/-- The normal part is normal. -/
theorem normalPart_mem (w : TangentSpace J (f x)) :
    g.normalPart I f x w ∈ g.orthogonalNormalSpace I f x :=
  mem_orthogonalNormalSpace_iff.2 <|
    ContinuousLinearMap.apply_orthogonalComplementProjection_left_eq_zero
      (inducedFormL_def I g f x ▸ hx) w

/-- A vector is normal exactly when its tangential part vanishes. -/
theorem tangentialPart_eq_zero_iff {w : TangentSpace J (f x)} :
    g.tangentialPart I f x w = 0 ↔ w ∈ g.orthogonalNormalSpace I f x :=
  (ContinuousLinearMap.rangeCoord_eq_zero_iff (inducedFormL_def I g f x ▸ hx)).trans
    mem_orthogonalNormalSpace_iff.symm

/-- **The tangent and normal splitting.** Where the induced form is strong, the range of the
differential and the normal space are complementary. -/
theorem isCompl_range_orthogonalNormalSpace :
    IsCompl (mfderiv I J f x).range (g.orthogonalNormalSpace I f x) :=
  ContinuousLinearMap.isCompl_range_orthogonal (g.symm (f x)).isRefl
    (inducedFormL_def I g f x ▸ hx)

/-- Where the induced form is strong, the metric is nondegenerate on the normal space. -/
theorem nondegenerate_restrict_orthogonalNormalSpace :
    ((g (f x)).toBilinForm.restrict (g.orthogonalNormalSpace I f x)).Nondegenerate :=
  LinearMap.BilinForm.nondegenerate_restrict_orthogonal_of_sup_eq_top (g.symm (f x)).isRefl
    (g.nondegenerate (f x)).2 (isCompl_range_orthogonalNormalSpace hx).sup_eq_top

/-- The metric splits along the tangent and normal decomposition. -/
theorem apply_eq_inducedFormL_add_apply_normalPart (w w' : TangentSpace J (f x)) :
    g (f x) w w' =
      g.inducedFormL I f x (g.tangentialPart I f x w) (g.tangentialPart I f x w') +
        g (f x) (g.normalPart I f x w) (g.normalPart I f x w') := by
  rw [inducedFormL_apply]
  exact ContinuousLinearMap.apply_eq_apply_rangeCoord_add_apply_orthogonalComplementProjection
    (g.symm (f x)).isRefl (inducedFormL_def I g f x ▸ hx) w w'

end Strong

/-- Taking the normal part does not change pairings with normal vectors. -/
theorem apply_normalPart_of_mem {u : TangentSpace J (f x)}
    (hu : u ∈ g.orthogonalNormalSpace I f x) (w : TangentSpace J (f x)) :
    g (f x) (g.normalPart I f x w) u = g (f x) w u :=
  ContinuousLinearMap.apply_orthogonalComplementProjection_of_orthogonal (g.symm (f x)).isRefl
    (mem_orthogonalNormalSpace_iff.1 hu) w

/-- Where the differential is injective, the dimension of the normal space is `dim N - dim M`. The
induced form may be degenerate there. -/
theorem finrank_orthogonalNormalSpace_add_finrank [FiniteDimensional ℝ F]
    (hinj : Function.Injective (mfderiv I J f x)) :
    finrank ℝ (g.orthogonalNormalSpace I f x) + finrank ℝ E = finrank ℝ F := by
  have : FiniteDimensional ℝ (TangentSpace J (f x)) := inferInstanceAs (FiniteDimensional ℝ F)
  have h := (mfderiv I J f x).range.finrank_le
  rw [LinearMap.finrank_range_of_inj hinj] at h
  rw [orthogonalNormalSpace_def, LinearMap.BilinForm.finrank_orthogonal (g.nondegenerate (f x)),
    LinearMap.finrank_range_of_inj hinj]
  exact Nat.sub_add_cancel h

/-! ### Regularity -/

section Regularity

variable [IsManifold I 1 M] {m n : ℕ∞ω}

variable {W : (y : M) → TangentSpace J (f y)}

/-- The tangential part of a `C^n` field along a `C^m` map is a `C^n` vector field at a point where
the induced form is strong, for a metric of class `C^k`, `n ≤ k` and `n + 1 ≤ m`. -/
theorem contMDiffAt_tangentialPart_apply (hf : ContMDiffAt I J m f x) (hnk : n ≤ k)
    (hnm : n + 1 ≤ m) (hx : (g.inducedFormL I f x).IsInvertible)
    (hW : ContMDiffAt I (J.prod 𝓘(ℝ, F)) n (fun y ↦ TotalSpace.mk' F (f y) (W y)) x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E)) n
      (fun y ↦ TotalSpace.mk' E y (g.tangentialPart I f y (W y))) x := by
  have : CompleteSpace E := completeSpace_of_isInvertible_inducedFormL hx
  have hfn : ContMDiffAt I J n f x := hf.of_le (le_self_add.trans hnm)
  -- The covector `g (W y, ·)` at `f y`, pulled back to `y`.
  have hΨ : ContMDiffAt I (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) n
      (fun y ↦ (TotalSpace.mk' (F →L[ℝ] ℝ) (f y) (g (f y) (W y)) : CotangentBundle J N)) x :=
    ContMDiffAt.clm_bundle_apply (((g.contMDiff.of_le hnk) (f x)).comp x hfn) hW
  have hΦ := CotangentBundle.contMDiffAt_mk_comp_mfderiv (f := f) (g := id) (fun _ ↦ rfl) hΨ
    contMDiffAt_id hf hnm
  refine (ContMDiffAt.clm_bundle_apply
    ((contMDiffAt_inducedFormL hf hnk hnm).clm_bundle_inverse hx) hΦ).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun y ↦ by simp only [tangentialPart_apply, id_eq]

/-- The normal part of a `C^n` field along a `C^m` map is a `C^n` field along it at a point where
the induced form is strong, for a metric of class `C^k`, `n ≤ k` and `n + 1 ≤ m`. -/
theorem contMDiffAt_normalPart_apply (hf : ContMDiffAt I J m f x) (hnk : n ≤ k)
    (hnm : n + 1 ≤ m) (hx : (g.inducedFormL I f x).IsInvertible)
    (hW : ContMDiffAt I (J.prod 𝓘(ℝ, F)) n (fun y ↦ TotalSpace.mk' F (f y) (W y)) x) :
    ContMDiffAt I (J.prod 𝓘(ℝ, F)) n
      (fun y ↦ TotalSpace.mk' F (f y) (g.normalPart I f y (W y))) x := by
  refine (hW.sub_sectionAlong (hf.mfderiv_apply_sectionAlong (b := id)
    (contMDiffAt_tangentialPart_apply hf hnk hnm hx hW) hnm)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun y ↦ by simp only [normalPart_apply, id_eq]

variable (I g f) in
/-- **Every normal vector extends to a normal field near the point.** At a point `x` where the
induced form is strong, a normal vector `w` of a `C^m` map is the value at `x` of a field along the
map that is `C^n` at `x` and normal near `x`, for a metric of class `C^k`, `n ≤ k` and
`n + 1 ≤ m`. -/
theorem exists_contMDiffAt_eventually_mem_orthogonalNormalSpace (hf : ContMDiffAt I J m f x)
    (hnk : n ≤ k) (hnm : n + 1 ≤ m) (hx : (g.inducedFormL I f x).IsInvertible)
    {w : TangentSpace J (f x)} (hw : w ∈ g.orthogonalNormalSpace I f x) :
    ∃ ν : (y : M) → TangentSpace J (f y), ν x = w ∧
      ContMDiffAt I (J.prod 𝓘(ℝ, F)) n (fun y ↦ TotalSpace.mk' F (f y) (ν y)) x ∧
      ∀ᶠ y in 𝓝 x, ν y ∈ g.orthogonalNormalSpace I f y := by
  -- The normal part of the field that is constant in the trivialization at `f x`.
  have hW : ContMDiffAt I (J.prod 𝓘(ℝ, F)) n (fun y ↦ TotalSpace.mk' F (f y)
      (FiberBundle.extend F w (f y) : TangentSpace J (f y))) x :=
    (FiberBundle.contMDiffAt_extend (k := n) J F w).comp x (hf.of_le (le_self_add.trans hnm))
  refine ⟨fun y ↦ g.normalPart I f y (FiberBundle.extend F w (f y)), ?_,
    contMDiffAt_normalPart_apply hf hnk hnm hx hW, ?_⟩
  · simpa only [FiberBundle.extend_apply_self] using normalPart_eq_self_of_mem hw
  · filter_upwards [eventually_isInvertible_inducedFormL (hf.of_le (le_add_self.trans hnm)) hx]
      with y hy using normalPart_mem hy _

end Regularity

/-! ### Signatures -/

section Signature

open QuadraticForm

variable [FiniteDimensional ℝ F]

/-- **Signatures add.** Where the induced form is strong, the signature of the ambient metric is the
sum of those of the induced form and of the metric on the normal space. -/
theorem signature_eq_add (hx : (g.inducedFormL I f x).IsInvertible) :
    g.signature (f x) =
      (sigPos (g.inducedForm I f x).toQuadraticMap, sigNeg (g.inducedForm I f x).toQuadraticMap) +
      (sigPos ((g (f x)).toBilinForm.restrict (g.orthogonalNormalSpace I f x)).toQuadraticMap,
        sigNeg ((g (f x)).toBilinForm.restrict
          (g.orthogonalNormalSpace I f x)).toQuadraticMap) := by
  have : FiniteDimensional ℝ (TangentSpace J (f x)) := inferInstanceAs (FiniteDimensional ℝ F)
  have hrefl : (g (f x)).toBilinForm.IsRefl := (g.symm (f x)).isRefl
  have hr := (LinearMap.BilinForm.restrict_nondegenerate_iff_isCompl_orthogonal hrefl).2
    (isCompl_range_orthogonalNormalSpace hx)
  have : FiniteDimensional ℝ (TangentSpace I x) := FiniteDimensional.of_injective
    (mfderiv I J f x).toLinearMap (injective_mfderiv_of_isInvertible_inducedFormL hx)
  have hs := (mfderiv I J f x).toLinearMap.surjective_rangeRestrict
  have hind : g.inducedForm I f x =
      ((g (f x)).toBilinForm.restrict (mfderiv I J f x).range).compl₁₂
        (mfderiv I J f x).toLinearMap.rangeRestrict
        (mfderiv I J f x).toLinearMap.rangeRestrict := by
    ext v w
    simp
  rw [hind, LinearMap.BilinMap.toQuadraticMap_comp_same,
    sigPos_comp_of_surjective _ hs, sigNeg_comp_of_surjective _ hs]
  rw [orthogonalNormalSpace_def]
  exact Prod.ext ((g.signature_fst _).trans <|
    LinearMap.BilinForm.sigPos_toQuadraticMap_eq_add_restrict_orthogonal hrefl hr)
    ((g.signature_snd _).trans <|
      LinearMap.BilinForm.sigNeg_toQuadraticMap_eq_add_restrict_orthogonal hrefl hr)

/-- The signature of the ambient metric is the sum of those of the induced metric and of the metric
on the normal space. -/
theorem signature_eq_signature_inducedMetric_add [IsManifold I ∞ M]
    {m n : ℕ∞ω} (hf : ContMDiff I J m f) (hnk : n ≤ k) (hnm : n + 1 ≤ m)
    (hnd : ∀ x, (g.inducedForm I f x).Nondegenerate) (x : M) :
    g.signature (f x) = (g.inducedMetric I f hf hnk hnm hnd).signature x +
      (sigPos ((g (f x)).toBilinForm.restrict (g.orthogonalNormalSpace I f x)).toQuadraticMap,
        sigNeg ((g (f x)).toBilinForm.restrict
          (g.orthogonalNormalSpace I f x)).toQuadraticMap) := by
  rw [signature_eq_add (isInvertible_inducedFormL_of_nondegenerate (hnd x))]
  exact congrArg (· + _) (Prod.ext (by simp) (by simp))

end Signature

end TauCeti.Manifold.ContMDiffNondegenerateMetric
