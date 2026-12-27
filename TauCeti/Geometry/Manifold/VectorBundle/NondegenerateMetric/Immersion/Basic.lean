/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.InducedForm
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Signature
public import TauCeti.Topology.Algebra.Module.BilinearForm.Pullback
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.QuadraticForm.Signature
import TauCeti.Topology.Algebra.Module.BilinearForm
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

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

If the induced form is nondegenerate at every point, then every differential `df_x` is injective and
the induced forms are a nondegenerate metric on `M`. For `f` of class `C^m` and `g` of class `C^k`
it has class `C^{min(k, m-1)}`.

For a finite-dimensional ambient space, the normal space is nondegenerate and the signatures of the
induced metric and of the normal space add up to that of `g`.

## Main definitions

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `inducedFormL`: the induced bilinear form `inducedForm` on `T_x M`, as a continuous form.
* `tangentialPart`, `normalPart`: the two parts of an ambient tangent vector.
* `orthogonalNormalSpace`: the `g`-orthogonal complement of the range of the differential.
* `inducedMetric`: the metric induced by a map whose induced forms are nondegenerate.

## Main results

* `eq_tangentialPart_iff`: the characterization of the tangential part.
* `isCompl_range_orthogonalNormalSpace`: the splitting.
* `contMDiffAt_inducedFormL`, `contMDiffAt_tangentialPart_apply`, `contMDiffAt_normalPart_apply`:
  regularity of the induced form and of the two parts of a field along `f`.
* `signature_eq_add`: additivity of signatures.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Chapter 4 (semi-Riemannian submanifolds).
-/

public section

noncomputable section

open Bundle Filter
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

/-- The bilinear form `(v, w) ↦ g (df_x v, df_x w)` on `T_x M` induced by a map `f : M → N` from a
nondegenerate metric `g` on `N`, as a continuous bilinear form. It is `inducedForm` with its
continuity, and it may be degenerate. -/
def inducedFormL (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ (mfderiv I J f x)).comp ((g (f x)).comp (mfderiv I J f x))

theorem inducedFormL_def (x : M) :
    g.inducedFormL I f x =
      (ContinuousLinearMap.precomp ℝ (mfderiv I J f x)).comp
        ((g (f x)).comp (mfderiv I J f x)) := (rfl)

@[simp]
theorem inducedFormL_apply (x : M) (v w : TangentSpace I x) :
    g.inducedFormL I f x v w = g (f x) (mfderiv I J f x v) (mfderiv I J f x w) := (rfl)

/-- Forgetting continuity gives `inducedForm`. -/
@[simp]
theorem toBilinForm_inducedFormL (x : M) :
    (g.inducedFormL I f x).toBilinForm = g.inducedForm I f x := by
  ext v w
  simp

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

/-- If the model space of the source has finite dimension, the induced form is strong exactly when
it is nondegenerate. -/
theorem isInvertible_inducedFormL_iff [FiniteDimensional ℝ E] :
    (g.inducedFormL I f x).IsInvertible ↔ (g.inducedForm I f x).Nondegenerate := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  rw [ContinuousLinearMap.isInvertible_iff_nondegenerate_toBilinForm, toBilinForm_inducedFormL]

/-- A vector is normal when it is orthogonal to the image of every tangent vector. -/
theorem mem_orthogonalNormalSpace_iff {w : TangentSpace J (f x)} :
    w ∈ g.orthogonalNormalSpace I f x ↔ ∀ v, g (f x) w (mfderiv I J f x v) = 0 := by
  rw [orthogonalNormalSpace_def, ContinuousLinearMap.mem_orthogonal_range_iff (g.apply_comm (f x))]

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

/-- A map with strong induced form at `x` has injective differential there. -/
theorem injective_mfderiv_of_isInvertible_inducedFormL :
    Function.Injective (mfderiv I J f x) :=
  ContinuousLinearMap.injective_of_isInvertible_pullback (inducedFormL_def I g f x ▸ hx)

/-- **The tangent and normal splitting.** Where the induced form is strong, the range of the
differential and the normal space are complementary. -/
theorem isCompl_range_orthogonalNormalSpace :
    IsCompl (mfderiv I J f x).range (g.orthogonalNormalSpace I f x) :=
  ContinuousLinearMap.isCompl_range_orthogonal (g.apply_comm (f x)) (inducedFormL_def I g f x ▸ hx)

/-- The metric splits along the tangent and normal decomposition. -/
theorem apply_eq_inducedFormL_add_apply_normalPart (w w' : TangentSpace J (f x)) :
    g (f x) w w' =
      g.inducedFormL I f x (g.tangentialPart I f x w) (g.tangentialPart I f x w') +
        g (f x) (g.normalPart I f x w) (g.normalPart I f x w') := by
  rw [inducedFormL_apply]
  exact ContinuousLinearMap.apply_eq_apply_rangeCoord_add_apply_orthogonalComplementProjection
    (g.apply_comm (f x)) (inducedFormL_def I g f x ▸ hx) w w'

end Strong

/-- Taking the normal part does not change pairings with normal vectors. -/
theorem apply_normalPart_of_mem {u : TangentSpace J (f x)}
    (hu : u ∈ g.orthogonalNormalSpace I f x) (w : TangentSpace J (f x)) :
    g (f x) (g.normalPart I f x w) u = g (f x) w u :=
  ContinuousLinearMap.apply_orthogonalComplementProjection_of_orthogonal (g.apply_comm (f x))
    (mem_orthogonalNormalSpace_iff.1 hu) w

/-! ### The induced metric -/

section Regularity

variable [IsManifold I 1 M] {m n : ℕ∞ω}

/-- The forms induced by a `C^m` map from a metric of class `C^k` are of class `C^n` for `n ≤ k` and
`n + 1 ≤ m`. -/
theorem contMDiffAt_inducedFormL (hf : ContMDiffAt I J m f x) (hnk : n ≤ k) (hnm : n + 1 ≤ m) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        y (g.inducedFormL I f y)) x := by
  simpa only [inducedFormL_def] using
    Bundle.contMDiffAt_bilinearForm_pullback ((g.contMDiff.of_le hnk) (f x)) (hf.of_le hnm)

omit [IsManifold I 1 M] in
/-- A strong induced form makes the model space of the source complete, since it identifies that
space with its dual. -/
theorem completeSpace_of_isInvertible_inducedFormL (hx : (g.inducedFormL I f x).IsInvertible) :
    CompleteSpace E :=
  -- The tangent space at `x` is the model space `E` by definition.
  ContinuousLinearMap.completeSpace_of_isInvertible (E := E) (F := E →L[ℝ] ℝ) hx

/-- An induced form which is strong at `x` is strong at all nearby points, for a `C¹` map and a
continuous metric. -/
theorem eventually_isInvertible_inducedFormL (hf : ContMDiffAt I J 1 f x)
    (hx : (g.inducedFormL I f x).IsInvertible) :
    ∀ᶠ y in 𝓝 x, (g.inducedFormL I f y).IsInvertible :=
  have : CompleteSpace E := completeSpace_of_isInvertible_inducedFormL hx
  ContinuousAt.eventually_clm_bundle_isInvertible (𝕜 := ℝ) (F₁ := E) (F₂ := E →L[ℝ] ℝ)
    (E₁ := TangentSpace I) (E₂ := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) (b := id)
    (ϕ := fun x : M ↦ g.inducedFormL I f x)
    (contMDiffAt_inducedFormL (n := 0) hf bot_le (by simp)).continuousAt hx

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

end Regularity

section InducedMetric

variable [IsManifold I ∞ M] {m n : ℕ∞ω}

variable (I g f) in
/-- **The induced metric.** A `C^m` map whose induced forms are all nondegenerate induces from a
nondegenerate metric of class `C^k` a nondegenerate metric of class `C^n`, for `n ≤ k` and
`n + 1 ≤ m`. In finite dimension the largest such `n` is `min k (m - 1)`. -/
def inducedMetric (hf : ContMDiff I J m f) (hnk : n ≤ k) (hnm : n + 1 ≤ m)
    (hnd : ∀ x, (g.inducedForm I f x).Nondegenerate) :
    ContMDiffNondegenerateMetric (I := I) (M := M) n where
  toContMDiffSection := ⟨g.inducedFormL I f, fun x ↦ contMDiffAt_inducedFormL (hf x) hnk hnm⟩
  -- The section above coerces to `inducedFormL` by definition.
  symm x := (g.toBilinForm_inducedFormL I f x).symm ▸ g.isSymm_inducedForm f x
  nondegenerate x := (g.toBilinForm_inducedFormL I f x).symm ▸ hnd x

@[simp]
theorem inducedMetric_eq_inducedFormL (hf : ContMDiff I J m f) (hnk : n ≤ k) (hnm : n + 1 ≤ m)
    (hnd : ∀ x, (g.inducedForm I f x).Nondegenerate) (x : M) :
    g.inducedMetric I f hf hnk hnm hnd x = g.inducedFormL I f x := (rfl)

end InducedMetric

/-! ### Signatures -/

section Signature

open QuadraticForm

variable [FiniteDimensional ℝ F]

/-- Where the induced form is strong, the metric is nondegenerate on the normal space. -/
theorem nondegenerate_restrict_orthogonalNormalSpace
    (hx : (g.inducedFormL I f x).IsInvertible) :
    ((g (f x)).toBilinForm.restrict (g.orthogonalNormalSpace I f x)).Nondegenerate := by
  have : FiniteDimensional ℝ (TangentSpace J (f x)) := inferInstanceAs (FiniteDimensional ℝ F)
  have hrefl : (g (f x)).toBilinForm.IsRefl := (g.symm (f x)).isRefl
  exact (LinearMap.BilinForm.restrict_orthogonal_nondegenerate_iff
    (g.nondegenerate (f x)) hrefl).2
    ((LinearMap.BilinForm.restrict_nondegenerate_iff_isCompl_orthogonal hrefl).2
      (isCompl_range_orthogonalNormalSpace hx))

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
  have hind : g.inducedForm I f x = (g (f x)).toBilinForm.comp (mfderiv I J f x).toLinearMap
      (mfderiv I J f x).toLinearMap := by
    ext v w
    simp
  rw [hind, ← LinearMap.BilinForm.toQuadraticMap_restrict_range_comp_rangeRestrict,
    sigPos_comp_of_surjective _ hs, sigNeg_comp_of_surjective _ hs]
  rw [orthogonalNormalSpace_def]
  exact Prod.ext ((g.signature_fst _).trans <|
    LinearMap.BilinForm.sigPos_toQuadraticMap_eq_add_restrict_orthogonal hrefl hr)
    ((g.signature_snd _).trans <|
      LinearMap.BilinForm.sigNeg_toQuadraticMap_eq_add_restrict_orthogonal hrefl hr)

/-- The signature of the ambient metric is the sum of those of the induced metric and of the metric
on the normal space. -/
theorem signature_eq_signature_inducedMetric_add [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    {m n : ℕ∞ω} (hf : ContMDiff I J m f) (hnk : n ≤ k) (hnm : n + 1 ≤ m)
    (hnd : ∀ x, (g.inducedForm I f x).Nondegenerate) (x : M) :
    g.signature (f x) = (g.inducedMetric I f hf hnk hnm hnd).signature x +
      (sigPos ((g (f x)).toBilinForm.restrict (g.orthogonalNormalSpace I f x)).toQuadraticMap,
        sigNeg ((g (f x)).toBilinForm.restrict
          (g.orthogonalNormalSpace I f x)).toQuadraticMap) := by
  rw [signature_eq_add (isInvertible_inducedFormL_iff.2 (hnd x))]
  exact congrArg (· + _) (Prod.ext (by simp) (by simp))

end Signature

end TauCeti.Manifold.ContMDiffNondegenerateMetric
