/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Model.Minkowski
public import TauCeti.Geometry.Manifold.Lorentzian.Null.Trapped.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Lorentzian.Model.Minkowski.LeviCivita
import TauCeti.Geometry.Manifold.Morse.Hessian
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.NondegenerateMetric
import TauCeti.Geometry.Manifold.VectorField.Constant
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Trapped surfaces in Minkowski space

Let `E` be a Euclidean space of dimension `n + 1`. The round sphere `{t} × {‖x‖ = r}` of Minkowski
space `ℝ × E`, parametrized from the unit sphere, is spacelike of codimension two. Its
future-directed null normals at `(t, r x)` are spanned by `ℓ₊ = (1, x)` and `ℓ₋ = (1, -x)`, with
`g(ℓ₊, ℓ₋) = -2`, and its null expansions are `θ(ℓ₊) = n / r` and `θ(ℓ₋) = -n / r`. So for `n ≥ 1`
it is untrapped. For `n = 2`, in `ℝ^{1,3}`, the expansions are `±2 / r`.

A surface in Minkowski space is neither trapped nor marginally trapped at an interior point where
the time coordinate has a local minimum. So Minkowski space has no closed trapped surface.

## Main definitions

* `TauCeti.Manifold.minkowskiRoundSphere`: the parametrized round sphere.

## Main results

* `TauCeti.Manifold.mfderiv_minkowskiRoundSphere` and
  `TauCeti.Manifold.inducedForm_minkowskiRoundSphere`: its differential and its induced form, which
  is `r²` times the round inner product.
* `TauCeti.Manifold.isSpacelikeCodimTwo_minkowskiRoundSphere`: it is spacelike of codimension two.
* `TauCeti.Manifold.isNullNormalPair_minkowskiRoundSphere`: the null normals `ℓ₊` and `ℓ₋`.
* `TauCeti.Manifold.normalExpansion_minkowskiRoundSphere`: the expansion.
* `TauCeti.Manifold.isUntrappedAt_minkowskiRoundSphere`: round spheres are untrapped.
* `TauCeti.Manifold.not_isTrappedAt_and_not_isMarginallyTrappedAt_minkowskiMetric_of_isLocalMin`: a
  surface is not trapped at a lowest point.
* `TauCeti.Manifold.exists_not_isTrappedAt_and_not_isMarginallyTrappedAt_minkowskiMetric`: there is
  no closed trapped surface.

## References

* G. J. Galloway, *Null geometry and the Einstein equations*, 2004, §3.
-/

public section

noncomputable section

open Bundle FiberBundle Metric Module Topology
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti.Manifold

open ContMDiffNondegenerateMetric LorentzianMetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Round spheres -/

section Sphere

/-- The **round sphere** of Minkowski space `ℝ × E` at time `t` with centre `0` and radius `r`,
parametrized by `x ↦ (t, r x)` from the unit sphere of `E`. -/
def minkowskiRoundSphere (t r : ℝ) (x : sphere (0 : E) 1) : ℝ × E := (t, r • (x : E))

@[simp]
theorem minkowskiRoundSphere_apply (t r : ℝ) (x : sphere (0 : E) 1) :
    minkowskiRoundSphere t r x = (t, r • (x : E)) := (rfl)

variable {n : ℕ} [Fact (finrank ℝ E = n + 1)] {t r : ℝ}

/-- The parametrized round sphere is analytic. -/
theorem contMDiff_minkowskiRoundSphere {m : ℕ∞ω} :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ × E) m (minkowskiRoundSphere (E := E) t r) :=
  (contDiff_const.prodMk (contDiff_const.smul contDiff_id) :
    ContDiff ℝ m fun z : E ↦ ((t, r • z) : ℝ × E)).contMDiff.comp contMDiff_coe_sphere

/-- The differential of the parametrized round sphere. -/
theorem mfderiv_minkowskiRoundSphere (x : sphere (0 : E) 1) (v : TangentSpace (𝓡 n) x) :
    mfderiv (𝓡 n) 𝓘(ℝ, ℝ × E) (minkowskiRoundSphere t r) x v =
      ((0, r • mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) x v) : ℝ × E) := by
  have h1 := ((contMDiff_coe_sphere (E := E) (n := n) (m := 1) x).mdifferentiableAt
    one_ne_zero).hasMFDerivAt
  have h2 : HasFDerivAt (fun z : E ↦ ((t, r • z) : ℝ × E))
      ((0 : E →L[ℝ] ℝ).prod (r • ContinuousLinearMap.id ℝ E)) (x : E) :=
    (hasFDerivAt_const t _).prodMk ((hasFDerivAt_id _).const_smul r)
  have hcomp : minkowskiRoundSphere t r = (fun z : E ↦ ((t, r • z) : ℝ × E)) ∘ (↑) :=
    funext fun z ↦ minkowskiRoundSphere_apply t r z
  rw [hcomp, (h2.hasMFDerivAt.comp x h1).mfderiv]
  -- Both sides are the pair `(0, r dx(v))`. It is read at `TangentSpace 𝓘(ℝ, ℝ × E) _` on the left
  -- and at `ℝ × E` on the right, and `mvfderiv` is `mfderiv` up to the same identification of `E`
  -- with its tangent space, so `rw` and `simp` do not apply.
  rfl

variable [FiniteDimensional ℝ E] {k : ℕ∞ω}

/-- The form induced on a round sphere of radius `r` is `r²` times the inner product of the unit
sphere. -/
theorem inducedForm_minkowskiRoundSphere (x : sphere (0 : E) 1)
    (v w : TangentSpace (𝓡 n) x) :
    (minkowskiMetric E k).val.inducedForm (𝓡 n) (minkowskiRoundSphere t r) x v w =
      r ^ 2 * ⟪mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) x v,
        mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) x w⟫_ℝ := by
  rw [inducedForm_apply, mfderiv_minkowskiRoundSphere, mfderiv_minkowskiRoundSphere, val_apply,
    minkowskiMetric_apply_eq_inner, real_inner_smul_left, real_inner_smul_right]
  ring

/-- The form induced on a round sphere of nonzero radius is positive definite. -/
theorem posDef_inducedForm_minkowskiRoundSphere (hr : r ≠ 0) (x : sphere (0 : E) 1) :
    ((minkowskiMetric E k).val.inducedForm (𝓡 n)
      (minkowskiRoundSphere t r) x).toQuadraticMap.PosDef := by
  intro v hv
  rw [LinearMap.BilinMap.toQuadraticMap_apply, inducedForm_minkowskiRoundSphere]
  exact mul_pos (pow_two_pos_of_ne_zero hr) (inner_mvfderiv_subtypeVal_sphere_self_pos x hv)

omit [FiniteDimensional ℝ E] in
private theorem finrank_euclideanSpace_add_two :
    finrank ℝ (EuclideanSpace ℝ (Fin n)) + 2 = finrank ℝ (ℝ × E) := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin, Fact.out (p := finrank ℝ E = n + 1)]
  ring

/-- A round sphere of nonzero radius in Minkowski space is a spacelike immersion of codimension
two. -/
theorem isSpacelikeCodimTwo_minkowskiRoundSphere (hr : r ≠ 0) :
    (minkowskiMetric E k).IsSpacelikeCodimTwo (𝓡 n) (minkowskiRoundSphere (E := E) t r) where
  isImmersion := contMDiff_minkowskiRoundSphere.isImmersion_of_injective_mfderiv le_rfl fun x ↦
    injective_mfderiv_of_nondegenerate_inducedForm (g := (minkowskiMetric E k).val)
      (nondegenerate_inducedForm_of_posDef (posDef_inducedForm_minkowskiRoundSphere hr x))
  finrank_add_two := finrank_euclideanSpace_add_two
  posDef := posDef_inducedForm_minkowskiRoundSphere hr

/-- The vectors `(a, b x)` are normal to a round sphere at `(t, r x)`. -/
theorem mem_orthogonalNormalSpace_minkowskiRoundSphere (a b : ℝ) (x : sphere (0 : E) 1) :
    ((a, b • (x : E)) : ℝ × E) ∈
      (minkowskiMetric E k).val.orthogonalNormalSpace (𝓡 n) (minkowskiRoundSphere t r) x := by
  refine mem_orthogonalNormalSpace_iff.2 fun v ↦ ?_
  rw [mfderiv_minkowskiRoundSphere, val_apply, minkowskiMetric_apply_eq_inner,
    real_inner_smul_left, real_inner_smul_right, inner_coe_mvfderiv_subtypeVal_sphere]
  simp

/-- At `(t, r x)` the vectors `(1, x)` and `(1, -x)` are a normalized pair of future-directed null
normals of the round sphere. -/
theorem isNullNormalPair_minkowskiRoundSphere (x : sphere (0 : E) 1) :
    (minkowskiTimeOrientation E k).IsNullNormalPair (𝓡 n) (minkowskiRoundSphere t r) x
      ((1, (x : E)) : ℝ × E) ((1, -(x : E)) : ℝ × E) := by
  have hx : ⟪(x : E), (x : E)⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere,
    one_pow]
  have hnormal (b : ℝ) := mem_orthogonalNormalSpace_minkowskiRoundSphere (n := n) (t := t) (r := r)
    (k := k) 1 b x
  have hne (w : E) : ((1, w) : ℝ × E) ≠ 0 := fun h ↦ one_ne_zero (congrArg Prod.fst h)
  refine ⟨TimeOrientation.isFutureNullNormal_iff.2 ⟨?_, ?_, ?_⟩,
    TimeOrientation.isFutureNullNormal_iff.2 ⟨?_, ?_, ?_⟩, ?_⟩
  · have h := hnormal 1
    rwa [one_smul] at h
  · rw [minkowskiMetric_apply_eq_inner, hx]
    norm_num
  · exact (isFutureCausal_minkowskiTimeOrientation_iff _).2
      ⟨(norm_eq_of_mem_sphere x).le, hne _⟩
  · have h := hnormal (-1)
    rwa [neg_smul, one_smul] at h
  · rw [minkowskiMetric_apply_eq_inner, inner_neg_neg, hx]
    norm_num
  · exact (isFutureCausal_minkowskiTimeOrientation_iff _).2
      ⟨((norm_neg _).trans (norm_eq_of_mem_sphere x)).le, hne _⟩
  · rw [minkowskiMetric_apply_eq_inner, inner_neg_right, hx]
    norm_num

variable {cov : CovariantDerivative 𝓘(ℝ, ℝ × E) (ℝ × E)
    (fun p : ℝ × E ↦ TangentSpace 𝓘(ℝ, ℝ × E) p)}

/-- For radius zero, where the induced form vanishes, the trace of the second fundamental form is
zero. -/
private theorem traceSecondFundamentalForm_minkowskiRoundSphere_zero (x : sphere (0 : E) 1) :
    (minkowskiMetric E k).val.traceSecondFundamentalForm (𝓡 n) cov
      (minkowskiRoundSphere t 0) x = 0 := by
  have h0 (v w : TangentSpace (𝓡 n) x) :
      (minkowskiMetric E k).val.inducedForm (𝓡 n) (minkowskiRoundSphere t 0) x v w = 0 := by
    rw [inducedForm_minkowskiRoundSphere, zero_pow two_ne_zero, zero_mul]
  by_cases h : ((minkowskiMetric E k).val.inducedForm (𝓡 n)
      (minkowskiRoundSphere t 0) x).Nondegenerate
  · rw [traceSecondFundamentalForm_eq_sum_inv_smul h (finBasis ℝ (TangentSpace (𝓡 n) x))
      fun _ _ _ ↦ h0 _ _]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [h0, inv_zero, zero_smul]
  · exact traceSecondFundamentalForm_of_not_nondegenerate h

variable (hcov : (minkowskiMetric E k).val.IsLeviCivitaConnection cov) (hk : k ≠ 0)
include hcov hk

/-- **The expansion of a round sphere** of Minkowski space at `(t, r x)` in the direction of the
normal vector `(a, b x)` is `n b / r`, for spheres of dimension `n`. For `r = 0` both sides are
zero. -/
theorem normalExpansion_minkowskiRoundSphere (a b : ℝ) (x : sphere (0 : E) 1) :
    (minkowskiMetric E k).val.normalExpansion (𝓡 n) cov (minkowskiRoundSphere t r) x
      ((a, b • (x : E)) : ℝ × E) = n * b / r := by
  rcases eq_or_ne r 0 with rfl | hr
  · have h0 (v : TangentSpace 𝓘(ℝ, ℝ × E) (minkowskiRoundSphere t 0 x)) :
        (minkowskiMetric E k).val.normalExpansion (𝓡 n) cov (minkowskiRoundSphere t 0) x v = 0 := by
      rw [normalExpansion_apply, traceSecondFundamentalForm_minkowskiRoundSphere_zero, map_zero,
        zero_apply, neg_zero]
    rw [div_zero]
    -- The pair `(a, b x)` is read at the tangent space here, so `rw [h0]` does not find it.
    exact h0 _
  -- The normal field `(a, b x)` is the restriction of the affine field `V(s, z) = (a, (b / r) z)`.
  let V : Π p : ℝ × E, TangentSpace 𝓘(ℝ, ℝ × E) p := fun p ↦ ((a, (b / r) • p.2) : ℝ × E)
  have hV (p : ℝ × E) : HasFDerivAt (fun p : ℝ × E ↦ ((a, (b / r) • p.2) : ℝ × E))
      ((0 : ℝ × E →L[ℝ] ℝ).prod ((b / r) • ContinuousLinearMap.snd ℝ ℝ E)) p :=
    (hasFDerivAt_const a p).prodMk (hasFDerivAt_snd.const_smul (b / r))
  have hVF (z : sphere (0 : E) 1) :
      V (minkowskiRoundSphere t r z) = ((a, b • (z : E)) : ℝ × E) := by
    have h : (b / r) • (minkowskiRoundSphere t r z).2 = b • (z : E) := by
      rw [minkowskiRoundSphere_apply, smul_smul, div_mul_cancel₀ b hr]
    -- By definition `V p` is the pair `(a, (b / r) • p.2)`, read at the tangent space at `p`.
    exact congrArg (Prod.mk a) h
  have hV' : MDifferentiableAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × E).tangent
      (fun p ↦ TotalSpace.mk' (ℝ × E) p (V p)) (minkowskiRoundSphere t r x) :=
    mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (hV _).differentiableAt
  have hF := contMDiff_minkowskiRoundSphere (E := E) (n := n) (t := t) (r := r) (m := 2) x
  have h := normalExpansion_eq_mul_finrank (c := b / r) hcov.isMetricCompatible hk hF
    (nondegenerate_inducedForm_of_posDef (posDef_inducedForm_minkowskiRoundSphere hr x))
    (ν := fun z ↦ V (minkowskiRoundSphere t r z))
    (hV'.comp x (hF.mdifferentiableAt two_ne_zero))
    (.of_forall fun z ↦ by
      rw [hVF]
      exact mem_orthogonalNormalSpace_minkowskiRoundSphere a b z) fun v w ↦ by
      -- Here `u` and the values of `V` are pairs, while `cov` is stated for tangent vectors. The
      -- identification is definitional, so the two formulas are chained as terms.
      have h1 (u : ℝ × E) : cov V (minkowskiRoundSphere t r x) u = ((0, (b / r) • u.2) : ℝ × E) :=
        (leviCivita_minkowskiMetric_eq_fderiv hcov (hV _).differentiableAt u).trans
          (DFunLike.congr_fun (hV _).fderiv u)
      rw [cov.alongMap_pullback _ (hF.mdifferentiableAt two_ne_zero) hV',
        ContinuousLinearMap.comp_apply, inducedForm_minkowskiRoundSphere,
        mfderiv_minkowskiRoundSphere, mfderiv_minkowskiRoundSphere, h1, val_apply,
        minkowskiMetric_apply_eq_inner]
      simp only [real_inner_smul_left, real_inner_smul_right]
      ring
  rw [hVF, finrank_euclideanSpace_fin] at h
  rw [h]
  ring

/-- **Round spheres in Minkowski space are untrapped**, if their dimension is positive. -/
theorem isUntrappedAt_minkowskiRoundSphere (hn : n ≠ 0) (hr : r ≠ 0) (x : sphere (0 : E) 1) :
    (minkowskiTimeOrientation E k).IsUntrappedAt (𝓡 n) cov (minkowskiRoundSphere t r) x := by
  have h1 := normalExpansion_minkowskiRoundSphere (n := n) (t := t) (r := r) hcov hk 1 1 x
  have h2 := normalExpansion_minkowskiRoundSphere (n := n) (t := t) (r := r) hcov hk 1 (-1) x
  rw [one_smul] at h1
  rw [neg_smul, one_smul] at h2
  rw [(isNullNormalPair_minkowskiRoundSphere x).isUntrappedAt_iff finrank_euclideanSpace_add_two
    (posDef_inducedForm_minkowskiRoundSphere hr x), h1, h2]
  have : 0 < (n * 1 / r : ℝ) ^ 2 :=
    pow_two_pos_of_ne_zero (div_ne_zero (by simpa using hn) hr)
  linear_combination this

end Sphere

/-! ### Closed surfaces -/

section Closed

variable [FiniteDimensional ℝ E] {k : ℕ∞ω}
  {cov : CovariantDerivative 𝓘(ℝ, ℝ × E) (ℝ × E) (fun p : ℝ × E ↦ TangentSpace 𝓘(ℝ, ℝ × E) p)}
  (hcov : (minkowskiMetric E k).val.IsLeviCivitaConnection cov) (hk : k ≠ 0)
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H' S] [IsManifold J 2 S] {F : S → ℝ × E} {y : S}
include hcov hk

omit [FiniteDimensional ℝ E'] [IsManifold J 2 S] hcov hk in
/-- The pairing of `dF w` with `∂_t` is minus the differential of the time coordinate along `F`. -/
private theorem apply_mfderiv_partial (hF : MDifferentiableAt J 𝓘(ℝ, ℝ × E) F y)
    (w : TangentSpace J y) :
    minkowskiMetric E k (F y) (mfderiv J 𝓘(ℝ, ℝ × E) F y w)
        (constVectorField ((1, 0) : ℝ × E) (F y)) = -mvfderiv J (fun z ↦ (F z).1) y w := by
  have h := mvfderiv_comp_apply y (g := (Prod.fst : ℝ × E → ℝ))
    differentiableAt_fst.mdifferentiableAt hF w
  rw [mvfderiv_eq_fderiv, fderiv_fst] at h
  simp only [constVectorField_eq]
  rw [minkowskiMetric_apply_one_zero]
  -- In `h` the vector `dF w` is moved from the tangent space at `F y` to `ℝ × E` by
  -- `NormedSpace.fromTangentSpace`, which is the identity; the goal has the components of `dF w`.
  exact congrArg Neg.neg h.symm

omit [FiniteDimensional ℝ E'] in
/-- Where the time coordinate has a local minimum along a surface with positive definite induced
form, the vectors `B(v, v)` of its second fundamental form do not point to the past:
`g(B(v, v), ∂_t) ≤ 0`. -/
private theorem apply_secondFundamentalForm_partial_nonpos (hF : ContMDiffAt J 𝓘(ℝ, ℝ × E) 2 F y)
    (hy : J.IsInteriorPoint y)
    (hpos : ((minkowskiMetric E k).val.inducedForm J F y).toQuadraticMap.PosDef)
    (hmin : IsLocalMin (fun z ↦ (F z).1) y) (v : TangentSpace J y) :
    minkowskiMetric E k (F y) ((minkowskiMetric E k).val.secondFundamentalForm J cov F y v v)
      (constVectorField ((1, 0) : ℝ × E) (F y)) ≤ 0 := by
  have : IsManifold J 1 S := .of_le one_le_two
  let T : Π p : ℝ × E, TangentSpace 𝓘(ℝ, ℝ × E) p := constVectorField ((1, 0) : ℝ × E)
  have hu : ContMDiffAt J 𝓘(ℝ) 2 (fun z ↦ (F z).1) y :=
    contDiff_fst.contMDiff.contMDiffAt.comp y hF
  have hFd := hF.mdifferentiableAt two_ne_zero
  have hT : T (F y) ∈ (minkowskiMetric E k).val.orthogonalNormalSpace J F y := by
    refine mem_orthogonalNormalSpace_iff.2 fun w ↦ ?_
    rw [val_apply, LorentzianMetric.apply_comm, apply_mfderiv_partial hFd,
      mem_criticalPoints.1 (hmin.mem_criticalPoints hy), zero_apply, neg_zero]
  have hTd (p : ℝ × E) : MDifferentiableAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × E).tangent
      (fun p ↦ TotalSpace.mk' (ℝ × E) p (T p)) p := mdifferentiable_constVectorField _ p
  have hTcov : cov.alongMap J F (fun z ↦ T (F z)) y v = 0 := by
    rw [cov.alongMap_pullback F hFd (hTd _), ContinuousLinearMap.comp_apply,
      leviCivita_minkowskiMetric_eq_fderiv hcov
        ((contDiff_constVectorField (n := 1) _).differentiable one_ne_zero _)]
    have h0 : fderiv ℝ (constVectorField ((1, 0) : ℝ × E)) (F y) = 0 := by
      rw [constVectorField_eq]
      exact fderiv_const_apply _
    -- `h0` is an equality of linear maps on `ℝ × E`, applied here to the tangent vector `dF v`.
    exact DFunLike.congr_fun h0 _
  have hW := mdifferentiableAt_extend J E' v
  have hB := apply_secondFundamentalForm_of_mem (cov := cov) hF
    (isInvertible_inducedFormL_of_nondegenerate (nondegenerate_inducedForm_of_posDef hpos)) hW v hT
  have hprod := hcov.isMetricCompatible.mvfderiv_apply_alongMap hk hFd
    (hF.mdifferentiableAt_sectionCoord_mfderiv_of_mdifferentiableAt le_rfl hW)
    (mdifferentiableAt_sectionCoord F (fun z ↦ T (F z)) ((hTd _).comp y hFd)
      (mem_baseSet_trivializationAt (ℝ × E) (TangentSpace 𝓘(ℝ, ℝ × E)) (F y))) v
  have hev : (fun z ↦ minkowskiMetric E k (F z)
      (mfderiv J 𝓘(ℝ, ℝ × E) F z (extend E' v z)) (T (F z))) =ᶠ[𝓝 y]
        fun z ↦ -mvfderiv J (fun z ↦ (F z).1) z (extend E' v z) := by
    filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hF] with z hz
    exact apply_mfderiv_partial (hz.mdifferentiableAt two_ne_zero) _
  rw [hTcov, map_zero, add_zero] at hprod
  simp only [val_apply] at hprod
  rw [hev.mvfderiv_eq] at hprod
  rw [extend_apply_self, val_apply, ← hprod] at hB
  refine hB.trans_le ?_
  have hH := mvfderiv_mvfderiv_extend_eq_criticalHessian hu hy v v
  have hH0 := (hu.of_le one_le_two).criticalHessian_self_nonneg_of_isLocalMin hy hmin v
  rw [mvfderiv_fun_neg, neg_apply, hH, neg_nonpos]
  exact hH0

/-- **A surface is not trapped at a lowest point.** Let `F` be a map to Minkowski space that is `C²`
at an interior point `y` of its source. If the time coordinate has a local minimum along `F` at `y`,
then `F` is neither trapped nor marginally trapped at `y`. -/
theorem not_isTrappedAt_and_not_isMarginallyTrappedAt_minkowskiMetric_of_isLocalMin
    (hF : ContMDiffAt J 𝓘(ℝ, ℝ × E) 2 F y) (hy : J.IsInteriorPoint y)
    (hmin : IsLocalMin (fun z ↦ (F z).1) y) :
    ¬(minkowskiTimeOrientation E k).IsTrappedAt J cov F y ∧
      ¬(minkowskiTimeOrientation E k).IsMarginallyTrappedAt J cov F y := by
  have hT : (minkowskiTimeOrientation E k).IsFutureTimelike
      (constVectorField ((1, 0) : ℝ × E) (F y)) :=
    (isFutureTimelike_minkowskiTimeOrientation_iff _).2 (by rw [constVectorField_eq]; simp)
  have hnot (hpos : ((minkowskiMetric E k).val.inducedForm J F y).toQuadraticMap.PosDef) :
      ¬(minkowskiTimeOrientation E k).IsFutureCausal
        (-(minkowskiMetric E k).val.traceSecondFundamentalForm J cov F y) := fun h ↦ by
    have hle : minkowskiMetric E k (F y)
        ((minkowskiMetric E k).val.traceSecondFundamentalForm J cov F y)
          (constVectorField ((1, 0) : ℝ × E) (F y)) ≤ 0 := by
      obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis
        (LinearMap.BilinForm.isSymm_iff.1
          ((minkowskiMetric E k).val.isSymm_inducedForm (J := J) F y))
      rw [traceSecondFundamentalForm_eq_sum_inv_smul (nondegenerate_inducedForm_of_posDef hpos) b
        hb, map_sum, sum_apply]
      refine Finset.sum_nonpos fun i _ ↦ ?_
      rw [map_smul, smul_apply, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (hpos _ (b.ne_zero i)).le)
        (apply_secondFundamentalForm_partial_nonpos hcov hk hF hy hpos hmin (b i))
    have := h.apply_neg hT
    rw [map_neg, neg_apply] at this
    linarith
  exact ⟨fun h ↦ hnot h.posDef ((TimeOrientation.isTrappedAt_iff_isFutureTimelike
      h.finrank_add_two h.posDef).1 h).isFutureCausal,
    fun h ↦ hnot h.posDef ((TimeOrientation.isMarginallyTrappedAt_iff_isFutureNullNormal
      h.finrank_add_two h.posDef).1 h).isFutureCausal⟩

/-- **Minkowski space has no closed trapped surface**, and no closed marginally trapped surface: a
`C²` map from a nonempty compact manifold without boundary has a point at which it is neither
trapped nor marginally trapped. -/
theorem exists_not_isTrappedAt_and_not_isMarginallyTrappedAt_minkowskiMetric [J.Boundaryless]
    [CompactSpace S] [Nonempty S] (hF : ContMDiff J 𝓘(ℝ, ℝ × E) 2 F) :
    ∃ y, ¬(minkowskiTimeOrientation E k).IsTrappedAt J cov F y ∧
      ¬(minkowskiTimeOrientation E k).IsMarginallyTrappedAt J cov F y := by
  obtain ⟨y, hy⟩ := Continuous.exists_forall_le' (continuous_fst.comp hF.continuous)
    (Classical.arbitrary S) (by simp)
  exact ⟨y, not_isTrappedAt_and_not_isMarginallyTrappedAt_minkowskiMetric_of_isLocalMin hcov hk
    (hF y) BoundarylessManifold.isInteriorPoint (.of_forall hy)⟩

end Closed

end TauCeti.Manifold
