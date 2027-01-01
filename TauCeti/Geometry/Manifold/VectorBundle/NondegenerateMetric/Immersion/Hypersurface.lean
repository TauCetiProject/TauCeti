/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Immersion.Gauss
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.NondegenerateMetric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Normal

/-!
# Hypersurfaces with a unit normal, at every signature

Let `f : M → N` be an immersion of codimension one into a manifold with a nondegenerate metric `g`,
and let `ν` be a unit normal: a field along `f`, orthogonal to the hypersurface, with
`g (ν, ν) = ε` and `ε ^ 2 = 1`. The sign `ε` is `1` for a hypersurface of a Riemannian manifold or a
timelike hypersurface of a spacetime, and `-1` for a spacelike one. The *scalar second fundamental
form* is

`k (v, w) = g (∇_v ν, df w)`.

Both signs occur in the literature: Gourgoulhon's extrinsic curvature, for instance, is `-k`. The
vector-valued form is `B (v, w) = - ε k (v, w) ν`, and the Gauss equation reads

`gM (R^M(u, v) w, z) = g (R(df u, df v) df w, df z) + ε (k(u, z) k(v, w) - k(u, w) k(v, z))`.

In particular `k ↦ -k`, that is, a change of the side of the normal, does not affect it, while the
sign `ε` does. More generally a normal field with `g (ν, ν) = c ≠ 0` at the point gives both
formulas with `c⁻¹` in place of `ε`. The Codazzi equation is

`g (R(df X, df Y) df Z, ν) = -((∇_X k) (Y, Z) - (∇_Y k) (X, Z))`.

## Main definitions

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.scalarSecondFundamentalForm`: the form `k` of a
  field along a map.

## Main results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `orthogonalNormalSpace_eq_span_singleton`: in codimension one the normal space is spanned by any
  nonzero normal vector.
* `isInvertible_inducedFormL_of_normal`: a hypersurface with a normal that is not null is
  nondegenerate.
* `scalarSecondFundamentalForm_add`, `scalarSecondFundamentalForm_smul`: dependence on the normal
  field.
* `apply_mfderiv_shapeOperator_eq_neg_scalarSecondFundamentalForm`:
  `g (df (S_ν v), df w) = -k (v, w)`.
* `contMDiffAt_scalarSecondFundamentalForm_apply`,
  `mdifferentiableAt_scalarSecondFundamentalForm_apply`: regularity of `k (Y, Z)`.
* `scalarSecondFundamentalForm_apply_eq_neg`, `scalarSecondFundamentalForm_comm`:
  `k (v, w) = - g (B (v, w), ν)`, and symmetry.
* `secondFundamentalForm_eq_smul_normal`: `B (v, w) = - c⁻¹ k (v, w) ν` if `g (ν, ν) = c ≠ 0`.
* `normalConnection_eq_zero_of_codimOne`: a normal with `g (ν, ν)` constant and nonzero is parallel
  for the normal connection.
* `IsLeviCivitaConnection.apply_curvatureTensor_eq_add_inv_mul_scalarSecondFundamentalForm`: the
  Gauss equation for a normal with `g (ν, ν) = c ≠ 0`.
* `IsLeviCivitaConnection.apply_curvatureTensor_eq_add_scalarSecondFundamentalForm`,
  `IsLeviCivitaConnection.apply_curvatureTensor_self_eq_add_scalarSecondFundamentalForm`: the Gauss
  equation with the sign `ε`, and its form for a pair of tangent vectors.
* `IsLeviCivitaConnection.apply_curvatureTensor_mfderiv_normal_eq_neg`: the Codazzi equation for the
  form `k` of a normal field which is parallel for the normal connection at the point.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Chapter 4 (semi-Riemannian hypersurfaces and their sign).
* É. Gourgoulhon, *3+1 Formalism and Bases of Numerical Relativity*, arXiv:gr-qc/0703035, whose
  extrinsic curvature is `-k`.
-/

public section

noncomputable section

open Bundle Filter CovariantDerivative Module
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {k l : ℕ∞ω} (g : ContMDiffNondegenerateMetric (I := J) (M := N) k)
  (cov : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)) (f : M → N)
  (ν : Π y : M, TangentSpace J (f y))

/-- The **scalar second fundamental form** `k (v, w) = g (∇_v ν, df w)` of a map `f` at `x` with
respect to a field `ν` along `f`, for which one takes a unit normal of a hypersurface. -/
def scalarSecondFundamentalForm (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ (mfderiv I J f x)).comp ((g (f x)).comp (cov.alongMap I f ν x))

@[simp]
theorem scalarSecondFundamentalForm_apply (x : M) (v w : TangentSpace I x) :
    g.scalarSecondFundamentalForm I cov f ν x v w =
      g (f x) (cov.alongMap I f ν x v) (mfderiv I J f x w) := (rfl)

/-- The opposite normal field has the opposite scalar second fundamental form. -/
@[simp]
theorem scalarSecondFundamentalForm_neg (x : M) :
    g.scalarSecondFundamentalForm I cov f (-ν) x = -g.scalarSecondFundamentalForm I cov f ν x := by
  ext v w
  simp only [scalarSecondFundamentalForm_apply, alongMap_neg, neg_apply, map_neg]

variable {I g cov f ν} {x : M}

/-- The scalar second fundamental form is additive in differentiable fields along `f`. -/
theorem scalarSecondFundamentalForm_add {ν' : Π y : M, TangentSpace J (f y)}
    (hν : MDifferentiableAt I J.tangent (fun y ↦ TotalSpace.mk' F (f y) (ν y)) x)
    (hν' : MDifferentiableAt I J.tangent (fun y ↦ TotalSpace.mk' F (f y) (ν' y)) x) :
    g.scalarSecondFundamentalForm I cov f (ν + ν') x =
      g.scalarSecondFundamentalForm I cov f ν x + g.scalarSecondFundamentalForm I cov f ν' x := by
  have hb := FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (f x)
  ext v w
  simp only [scalarSecondFundamentalForm_apply,
    cov.alongMap_add f _ _ (mdifferentiableAt_sectionCoord f ν hν hb)
      (mdifferentiableAt_sectionCoord f ν' hν' hb), add_apply, map_add]

/-- The scalar second fundamental form is linear over functions in fields `ν` along `f` that are
normal at `x`: the form of `φ ν` is `φ k`. -/
theorem scalarSecondFundamentalForm_smul {φ : M → ℝ} (hφ : MDifferentiableAt I 𝓘(ℝ, ℝ) φ x)
    (hν : MDifferentiableAt I J.tangent (fun y ↦ TotalSpace.mk' F (f y) (ν y)) x)
    (hνx : ν x ∈ g.orthogonalNormalSpace I f x) :
    g.scalarSecondFundamentalForm I cov f (φ • ν) x =
      φ x • g.scalarSecondFundamentalForm I cov f ν x := by
  have hb := FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (f x)
  ext v w
  simp only [scalarSecondFundamentalForm_apply,
    cov.alongMap_smul f ν φ hφ (mdifferentiableAt_sectionCoord f ν hν hb), add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul,
    mem_orthogonalNormalSpace_iff.1 hνx w, smul_zero, add_zero]

/-- The shape operator is minus the scalar second fundamental form, with an index raised by the
induced form: `g (df (S_ν v), df w) = -k (v, w)` where the induced form is strong. -/
theorem apply_mfderiv_shapeOperator_eq_neg_scalarSecondFundamentalForm
    (hx : (g.inducedFormL I f x).IsInvertible) (v w : TangentSpace I x) :
    g (f x) (mfderiv I J f x (g.shapeOperator I cov f ν x v)) (mfderiv I J f x w) =
      -g.scalarSecondFundamentalForm I cov f ν x v w := by
  rw [shapeOperator_apply, map_neg, map_neg, neg_apply, apply_mfderiv_tangentialPart_left hx,
    scalarSecondFundamentalForm_apply]

/-- **Regularity of the scalar second fundamental form.** For a `C^{n+1}` field `ν` along `f` and
`C^n` vector fields `Y`, `Z`, the function `k (Y, Z)` is `C^n`, for a metric and a covariant
derivative of class `C^n`. -/
theorem contMDiffAt_scalarSecondFundamentalForm_apply [T2Space N] [IsManifold I 1 M] {n : ℕ∞ω}
    [ENat.LEInfty n] [ContMDiffCovariantDerivative cov n] (hnk : n ≤ k)
    (hν : ContMDiffAt I J.tangent (n + 1) (fun y ↦ TotalSpace.mk' F (f y) (ν y)) x)
    {Y Z : Π y : M, TangentSpace I y} (hY : CMDiffAt n (T% Y) x) (hZ : CMDiffAt n (T% Z) x) :
    CMDiffAt n (fun y ↦ g.scalarSecondFundamentalForm I cov f ν y (Y y) (Z y)) x := by
  have hf : ContMDiffAt I J (n + 1) f x := (contMDiffAt_proj (TangentSpace J)).comp x hν
  have h := ContMDiffAt.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial N ℝ) (b := f)
    ((g.contMDiff.of_le hnk (f x)).comp x (hf.of_le le_self_add))
    (cov.contMDiffAt_alongMap_apply hν hY) (hf.mfderiv_apply_sectionAlong (b := id) hZ le_rfl)
  exact ((contMDiffAt_totalSpace_iff ..).1 h).2.congr_of_eventuallyEq
    (.of_forall fun y ↦ scalarSecondFundamentalForm_apply ..)

/-- The scalar second fundamental form of a normal field is symmetric, for a Levi-Civita connection.
The induced form may be degenerate. -/
theorem scalarSecondFundamentalForm_comm [CompleteSpace E] [IsManifold I 2 M]
    (hcov : g.IsLeviCivitaConnection cov) (hk : k ≠ 0) (hf : ContMDiffAt I J 2 f x)
    (hν : MDifferentiableAt I J.tangent (fun y ↦ TotalSpace.mk' F (f y) (ν y)) x)
    (hνn : ∀ᶠ y in 𝓝 x, ν y ∈ g.orthogonalNormalSpace I f y) (v w : TangentSpace I x) :
    g.scalarSecondFundamentalForm I cov f ν x v w =
      g.scalarSecondFundamentalForm I cov f ν x w v :=
  hcov.apply_alongMap_mfderiv_comm hk hf
    (mdifferentiableAt_sectionCoord f ν hν
      (FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (f x)))
    (hνn.mono fun _ ↦ mem_orthogonalNormalSpace_iff.1) v w

/-! ### The normal line -/

/-- In codimension one, at a point where the differential is injective, the normal space is the line
spanned by any nonzero normal vector. -/
theorem orthogonalNormalSpace_eq_span_singleton (hdim : finrank ℝ E + 1 = finrank ℝ F)
    (hinj : Function.Injective (mfderiv I J f x)) {n : TangentSpace J (f x)}
    (hn : n ∈ g.orthogonalNormalSpace I f x) (hn0 : n ≠ 0) :
    g.orthogonalNormalSpace I f x = Submodule.span ℝ {n} := by
  rw [orthogonalNormalSpace_def] at hn ⊢
  exact orthogonal_range_mfderiv_eq_span_singleton hinj hdim hn hn0

/-- In codimension one, at a point where `df_x` is injective, let `n` be a normal vector with
`g (n, n) = c ≠ 0`. Then every normal vector `w` is `c⁻¹ g (w, n) n`. -/
theorem eq_smul_of_mem_orthogonalNormalSpace (hdim : finrank ℝ E + 1 = finrank ℝ F)
    (hinj : Function.Injective (mfderiv I J f x)) {n w : TangentSpace J (f x)} {c : ℝ}
    (hc : c ≠ 0) (hn : n ∈ g.orthogonalNormalSpace I f x) (hnn : g (f x) n n = c)
    (hw : w ∈ g.orthogonalNormalSpace I f x) : w = (c⁻¹ * g (f x) w n) • n := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hc (hnn.symm.trans (map_zero _))
  rw [orthogonalNormalSpace_eq_span_singleton hdim hinj hn hn0] at hw
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
  rw [map_smul, smul_apply, hnn, smul_eq_mul, mul_left_comm, inv_mul_cancel₀ hc, mul_one]

/-- **Hypersurfaces with a normal that is not null are nondegenerate.** In codimension one, if
`df_x` is injective and some normal vector `n` at `x` has `g (n, n) ≠ 0`, then the induced form at
`x` is strong. -/
theorem isInvertible_inducedFormL_of_normal (hdim : finrank ℝ E + 1 = finrank ℝ F)
    (hinj : Function.Injective (mfderiv I J f x)) {n : TangentSpace J (f x)}
    (hn : n ∈ g.orthogonalNormalSpace I f x) (hnn : g (f x) n n ≠ 0) :
    (g.inducedFormL I f x).IsInvertible := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hnn
  refine isInvertible_inducedFormL_of_nondegenerate
    ((isSymm_inducedForm ..).isRefl.nondegenerate_iff_separatingLeft.2 fun v hv ↦ hinj ?_)
  -- A vector `df v` orthogonal to the range is a multiple of `n`, and is orthogonal to `n`.
  have hmem : mfderiv I J f x v ∈ g.orthogonalNormalSpace I f x :=
    mem_orthogonalNormalSpace_iff.2 fun w ↦ (inducedForm_apply ..).symm.trans (hv w)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
    (orthogonalNormalSpace_eq_span_singleton hdim hinj hn hn0 ▸ hmem)
  have h0 := mem_orthogonalNormalSpace_iff.1 hn v
  rw [← hc, map_smul, smul_eq_mul] at h0
  rw [← hc, (mul_eq_zero.1 h0).resolve_right hnn, zero_smul, map_zero]

section Compatible

variable [IsManifold I 2 M]

/-- The scalar second fundamental form is minus the normal component of the vector-valued one:
`k (v, w) = - g (B (v, w), ν)`, for a field `ν` along `f` normal near `x`. -/
theorem scalarSecondFundamentalForm_apply_eq_neg (hcov : g.IsMetricCompatible cov) (hk : k ≠ 0)
    (hf : ContMDiffAt I J 2 f x) (hx : (g.inducedFormL I f x).IsInvertible)
    (hν : MDifferentiableAt I J.tangent (fun y ↦ TotalSpace.mk' F (f y) (ν y)) x)
    (hνn : ∀ᶠ y in 𝓝 x, ν y ∈ g.orthogonalNormalSpace I f y) (v w : TangentSpace I x) :
    g.scalarSecondFundamentalForm I cov f ν x v w =
      -g (f x) (g.secondFundamentalForm I cov f x v w) (ν x) :=
  apply_alongMap_mfderiv_of_eventually_mem hcov hk hf hx hν hνn v w

/-- **The second fundamental form of a hypersurface** with a normal field `ν`, `g (ν, ν) = c ≠ 0` at
`x`, is `B (v, w) = - c⁻¹ k (v, w) ν`. For a unit normal `c⁻¹` is the sign `c`. -/
theorem secondFundamentalForm_eq_smul_normal (hdim : finrank ℝ E + 1 = finrank ℝ F)
    (hcov : g.IsMetricCompatible cov) (hk : k ≠ 0)
    (hf : ContMDiffAt I J 2 f x) (hx : (g.inducedFormL I f x).IsInvertible)
    (hν : MDifferentiableAt I J.tangent (fun y ↦ TotalSpace.mk' F (f y) (ν y)) x)
    (hνn : ∀ᶠ y in 𝓝 x, ν y ∈ g.orthogonalNormalSpace I f y) {c : ℝ} (hc : c ≠ 0)
    (hνc : g (f x) (ν x) (ν x) = c) (v w : TangentSpace I x) :
    g.secondFundamentalForm I cov f x v w =
      -(c⁻¹ * g.scalarSecondFundamentalForm I cov f ν x v w) • ν x := by
  rw [scalarSecondFundamentalForm_apply_eq_neg hcov hk hf hx hν hνn, mul_neg, neg_neg]
  exact eq_smul_of_mem_orthogonalNormalSpace hdim
    (injective_mfderiv_of_isInvertible_inducedFormL hx) hc
    hνn.self_of_nhds hνc (secondFundamentalForm_mem v w)

omit [IsManifold I 2 M] in
/-- **A unit normal is parallel** for the normal connection of a hypersurface, and so is every
normal of constant nonzero square: if `g (ν, ν) = c` near `x` and `c ≠ 0`, then `∇_v ν` is tangent
to the hypersurface. -/
theorem normalConnection_eq_zero_of_codimOne (hdim : finrank ℝ E + 1 = finrank ℝ F)
    (hcov : g.IsMetricCompatible cov) (hk : k ≠ 0)
    (hx : (g.inducedFormL I f x).IsInvertible)
    (hν : MDifferentiableAt I J.tangent (fun y ↦ TotalSpace.mk' F (f y) (ν y)) x)
    (hνx : ν x ∈ g.orthogonalNormalSpace I f x) {c : ℝ} (hc : c ≠ 0)
    (hνc : ∀ᶠ y in 𝓝 x, g (f y) (ν y) (ν y) = c) :
    g.normalConnection I cov f ν x = 0 := by
  have hf : MDifferentiableAt I J f x := (mdifferentiableAt_proj (TangentSpace J)).comp x hν
  ext v
  have h := hcov.apply_alongMap_self_eq_zero hk hf (mdifferentiableAt_sectionCoord f ν hν
    (FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (f x))) hνc v
  rw [← apply_normalPart_of_mem hνx, ← normalConnection_apply] at h
  rw [eq_smul_of_mem_orthogonalNormalSpace hdim
    (injective_mfderiv_of_isInvertible_inducedFormL hx) hc hνx
    hνc.self_of_nhds (normalConnection_mem hx ν v), h, mul_zero, zero_smul, zero_apply]

end Compatible

/-! ### The Gauss equation -/

section Gauss

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [T2Space N]
  {gM : ContMDiffNondegenerateMetric (I := I) (M := M) l}
  [ContMDiffCovariantDerivative cov ∞]
  {covM : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative covM ∞]

/-- **The Gauss equation of a hypersurface**, for a normal field of any nonzero square. Let
`f : M → N` be `C³` at `x`, of codimension one, with a normal field `ν` such that
`g (ν, ν) = c ≠ 0` at `x`, let `gM` be a metric on `M` induced from `g` near `x`, and let `∇^M` and
`∇` be smooth Levi-Civita connections of `gM` and `g`. Then
`gM (R^M(u, v) w, z) =`
`  g (R(df u, df v) df w, df z) + c⁻¹ (k(u, z) k(v, w) - k(u, w) k(v, z))`. -/
theorem IsLeviCivitaConnection.apply_curvatureTensor_eq_add_inv_mul_scalarSecondFundamentalForm
    (hdim : finrank ℝ E + 1 = finrank ℝ F)
    (hM : gM.IsLeviCivitaConnection covM) (hcov : g.IsLeviCivitaConnection cov)
    (hk : k ≠ 0) (hf : ContMDiffAt I J 3 f x)
    (hgM : ∀ᶠ y in 𝓝 x, gM y = g.inducedFormL I f y)
    (hν : MDifferentiableAt I J.tangent (fun y ↦ TotalSpace.mk' F (f y) (ν y)) x)
    (hνn : ∀ᶠ y in 𝓝 x, ν y ∈ g.orthogonalNormalSpace I f y) {c : ℝ} (hc : c ≠ 0)
    (hνc : g (f x) (ν x) (ν x) = c) (u v w z : TangentSpace I x) :
    gM x (covM.curvatureTensor x u v w) z =
      g (f x) (cov.curvatureTensor (f x) (mfderiv I J f x u) (mfderiv I J f x v)
          (mfderiv I J f x w)) (mfderiv I J f x z) +
        c⁻¹ * (g.scalarSecondFundamentalForm I cov f ν x u z *
            g.scalarSecondFundamentalForm I cov f ν x v w -
          g.scalarSecondFundamentalForm I cov f ν x u w *
            g.scalarSecondFundamentalForm I cov f ν x v z) := by
  have : IsManifold I 2 M := .of_le (n := ∞) (by norm_cast)
  have hx : (g.inducedFormL I f x).IsInvertible :=
    isInvertible_inducedFormL_of_apply_eq hgM.self_of_nhds
  have hB := secondFundamentalForm_eq_smul_normal hdim hcov.isMetricCompatible hk
    (hf.of_le (by norm_num)) hx hν hνn hc hνc
  rw [hM.apply_curvatureTensor_eq_apply_curvatureTensor_mfderiv_add hcov hk hf hgM]
  simp only [hB, map_smul, smul_apply, smul_eq_mul, hνc]
  field_simp
  ring

/-- **The Gauss equation of a hypersurface.** Let `f : M → N` be `C³` at `x`, of codimension one,
with unit normal `ν` of sign `ε`, let `gM` be a metric on `M` induced from `g` near `x`, and let
`∇^M` and `∇` be smooth Levi-Civita connections of `gM` and `g`. Then
`gM (R^M(u, v) w, z) =`
`  g (R(df u, df v) df w, df z) + ε (k(u, z) k(v, w) - k(u, w) k(v, z))`. -/
theorem IsLeviCivitaConnection.apply_curvatureTensor_eq_add_scalarSecondFundamentalForm
    (hdim : finrank ℝ E + 1 = finrank ℝ F)
    (hM : gM.IsLeviCivitaConnection covM) (hcov : g.IsLeviCivitaConnection cov)
    (hk : k ≠ 0) (hf : ContMDiffAt I J 3 f x)
    (hgM : ∀ᶠ y in 𝓝 x, gM y = g.inducedFormL I f y)
    (hν : MDifferentiableAt I J.tangent (fun y ↦ TotalSpace.mk' F (f y) (ν y)) x)
    (hνn : ∀ᶠ y in 𝓝 x, ν y ∈ g.orthogonalNormalSpace I f y) {ε : ℝ} (hε : ε ^ 2 = 1)
    (hνε : g (f x) (ν x) (ν x) = ε) (u v w z : TangentSpace I x) :
    gM x (covM.curvatureTensor x u v w) z =
      g (f x) (cov.curvatureTensor (f x) (mfderiv I J f x u) (mfderiv I J f x v)
          (mfderiv I J f x w)) (mfderiv I J f x z) +
        ε * (g.scalarSecondFundamentalForm I cov f ν x u z *
            g.scalarSecondFundamentalForm I cov f ν x v w -
          g.scalarSecondFundamentalForm I cov f ν x u w *
            g.scalarSecondFundamentalForm I cov f ν x v z) := by
  have hε0 : ε ≠ 0 := by rintro rfl; simp at hε
  have hεi : ε⁻¹ = ε := inv_eq_of_mul_eq_one_left ((sq ε).symm.trans hε)
  simpa only [hεi] using hM.apply_curvatureTensor_eq_add_inv_mul_scalarSecondFundamentalForm hdim
    hcov hk hf hgM hν hνn hε0 hνε u v w z

/-- **The Gauss equation of a hypersurface on a pair of vectors**: under the hypotheses of
`IsLeviCivitaConnection.apply_curvatureTensor_eq_add_scalarSecondFundamentalForm`,
`gM (R^M(u, v) v, u) = g (R(df u, df v) df v, df u) + ε (k(u, u) k(v, v) - k(u, v) ^ 2)`. -/
theorem IsLeviCivitaConnection.apply_curvatureTensor_self_eq_add_scalarSecondFundamentalForm
    (hdim : finrank ℝ E + 1 = finrank ℝ F)
    (hM : gM.IsLeviCivitaConnection covM) (hcov : g.IsLeviCivitaConnection cov)
    (hk : k ≠ 0) (hf : ContMDiffAt I J 3 f x)
    (hgM : ∀ᶠ y in 𝓝 x, gM y = g.inducedFormL I f y)
    (hν : MDifferentiableAt I J.tangent (fun y ↦ TotalSpace.mk' F (f y) (ν y)) x)
    (hνn : ∀ᶠ y in 𝓝 x, ν y ∈ g.orthogonalNormalSpace I f y) {ε : ℝ} (hε : ε ^ 2 = 1)
    (hνε : g (f x) (ν x) (ν x) = ε) (u v : TangentSpace I x) :
    gM x (covM.curvatureTensor x u v v) u =
      g (f x) (cov.curvatureTensor (f x) (mfderiv I J f x u) (mfderiv I J f x v)
          (mfderiv I J f x v)) (mfderiv I J f x u) +
        ε * (g.scalarSecondFundamentalForm I cov f ν x u u *
            g.scalarSecondFundamentalForm I cov f ν x v v -
          g.scalarSecondFundamentalForm I cov f ν x u v ^ 2) := by
  have : IsManifold I 2 M := .of_le (n := ∞) (by norm_cast)
  rw [hM.apply_curvatureTensor_eq_add_scalarSecondFundamentalForm hdim hcov hk hf hgM hν hνn
    hε hνε, scalarSecondFundamentalForm_comm hcov hk (hf.of_le (by norm_num)) hν hνn v u,
    sq]

end Gauss

/-! ### The Codazzi equation -/

section Codazzi

variable [IsManifold I ∞ M] [T2Space N]
  {gM : ContMDiffNondegenerateMetric (I := I) (M := M) l}
  {covM : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}

omit [IsManifold I ∞ M] [T2Space N] in
/-- Near `x`, `k (Y, Z) = - g (B (Y, Z), ν)` for a normal field `ν`. -/
private theorem scalarSecondFundamentalForm_apply_eventuallyEq [IsManifold I 2 M]
    (hcov : g.IsMetricCompatible cov) (hk : k ≠ 0) (hf : ContMDiffAt I J 2 f x)
    (hx : (g.inducedFormL I f x).IsInvertible)
    (hν : ContMDiffAt I J.tangent 1 (fun y ↦ TotalSpace.mk' F (f y) (ν y)) x)
    (hνn : ∀ᶠ y in 𝓝 x, ν y ∈ g.orthogonalNormalSpace I f y) (Y Z : Π y : M, TangentSpace I y) :
    (fun y ↦ g.scalarSecondFundamentalForm I cov f ν y (Y y) (Z y)) =ᶠ[𝓝 x]
      -fun y ↦ g (f y) (g.secondFundamentalForm I cov f y (Y y) (Z y)) (ν y) := by
  have : IsManifold J 2 N := .of_le (n := ∞) (by norm_cast)
  have : IsManifold J (1 + 1) N := .of_le (n := ∞) (by norm_cast)
  filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by simp)).1 hf,
    eventually_isInvertible_inducedFormL (hf.of_le (by norm_num)) hx,
    (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 hν,
    eventually_eventually_nhds.2 hνn] with y hfy hxy hνy hny
  exact scalarSecondFundamentalForm_apply_eq_neg hcov hk hfy hxy
    (hνy.mdifferentiableAt one_ne_zero) hny (Y y) (Z y)

omit [IsManifold I ∞ M] in
/-- **Differentiability of `k (Y, Z)`** for a normal field `ν` which is only of class `C¹` at `x`:
the function differentiated in the Codazzi equation is differentiable at `x`, for `f` of class `C³`
and vector fields `Y` of class `C¹` and `Z` of class `C²` at `x`. -/
theorem mdifferentiableAt_scalarSecondFundamentalForm_apply [IsManifold I 2 M]
    [ContMDiffCovariantDerivative cov 1]
    (hcov : g.IsMetricCompatible cov) (hk : k ≠ 0) (hf : ContMDiffAt I J 3 f x)
    (hx : (g.inducedFormL I f x).IsInvertible)
    (hν : ContMDiffAt I J.tangent 1 (fun y ↦ TotalSpace.mk' F (f y) (ν y)) x)
    (hνn : ∀ᶠ y in 𝓝 x, ν y ∈ g.orthogonalNormalSpace I f y) {Y Z : Π y : M, TangentSpace I y}
    (hY : CMDiffAt 1 (T% Y) x) (hZ : CMDiffAt 2 (T% Z) x) :
    MDiffAt (fun y ↦ g.scalarSecondFundamentalForm I cov f ν y (Y y) (Z y)) x := by
  have h := MDifferentiableAt.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial N ℝ) (b := f)
    ((g.contMDiff.mdifferentiable hk (f x)).comp x (hf.mdifferentiableAt (by norm_num)))
    (mdifferentiableAt_secondFundamentalForm_apply (cov := cov) hk hf hx hY hZ)
    (hν.mdifferentiableAt one_ne_zero)
  exact ((mdifferentiableAt_totalSpace_iff ..).1 h).2.neg.congr_of_eventuallyEq
    (scalarSecondFundamentalForm_apply_eventuallyEq hcov hk (hf.of_le (by norm_num)) hx hν hνn Y Z)

omit [IsManifold I ∞ M] in
/-- If the normal field `ν` is parallel at `x` for the normal connection, then
`v (k (Y, Z)) = - g (∇^⊥_v (B (Y, Z)), ν)`. -/
private theorem mvfderiv_scalarSecondFundamentalForm_apply [IsManifold I 2 M]
    [ContMDiffCovariantDerivative cov 1]
    (hcov : g.IsMetricCompatible cov) (hk : k ≠ 0) (hf : ContMDiffAt I J 3 f x)
    (hx : (g.inducedFormL I f x).IsInvertible)
    (hν : ContMDiffAt I J.tangent 1 (fun y ↦ TotalSpace.mk' F (f y) (ν y)) x)
    (hνn : ∀ᶠ y in 𝓝 x, ν y ∈ g.orthogonalNormalSpace I f y)
    (hνp : g.normalConnection I cov f ν x = 0) {Y Z : Π y : M, TangentSpace I y}
    (hY : CMDiffAt 1 (T% Y) x) (hZ : CMDiffAt 2 (T% Z) x) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ g.scalarSecondFundamentalForm I cov f ν y (Y y) (Z y)) x v =
      -g (f x) (g.normalConnection I cov f
        (fun y ↦ g.secondFundamentalForm I cov f y (Y y) (Z y)) x v) (ν x) := by
  rw [(scalarSecondFundamentalForm_apply_eventuallyEq hcov hk (hf.of_le (by norm_num)) hx hν hνn
      Y Z).mvfderiv_eq, mvfderiv_neg, neg_apply,
    hcov.mvfderiv_apply_normalConnection hk
      (mdifferentiableAt_secondFundamentalForm_apply (cov := cov) hk hf hx hY hZ)
      (hν.mdifferentiableAt one_ne_zero) (secondFundamentalForm_mem _ _) hνn.self_of_nhds, hνp,
    zero_apply, map_zero, add_zero]

/-- **The Codazzi equation for the scalar second fundamental form.** Let `f : M → N` be `C³` at `x`,
let `gM` be a metric on `M` induced from `g` near `x`, and let `∇^M` and `∇` be Levi-Civita
connections of `gM` and `g`, with `∇` smooth. Let `ν` be a normal field along `f` with
`∇^⊥ ν = 0` at `x`, for instance the unit normal of a hypersurface, by
`normalConnection_eq_zero_of_codimOne`. Then
`g (R(df X, df Y) df Z, ν) = -((∇_X k) (Y, Z) - (∇_Y k) (X, Z))`, where
`(∇_X k) (Y, Z) = X (k (Y, Z)) - k (∇^M_X Y, Z) - k (Y, ∇^M_X Z)`. -/
theorem IsLeviCivitaConnection.apply_curvatureTensor_mfderiv_normal_eq_neg [FiniteDimensional ℝ E]
    [ContMDiffCovariantDerivative cov ∞]
    (hM : gM.IsLeviCivitaConnection covM) (hcov : g.IsLeviCivitaConnection cov)
    (hk : k ≠ 0) (hf : ContMDiffAt I J 3 f x)
    (hgM : ∀ᶠ y in 𝓝 x, gM y = g.inducedFormL I f y)
    (hν : ContMDiffAt I J.tangent 1 (fun y ↦ TotalSpace.mk' F (f y) (ν y)) x)
    (hνn : ∀ᶠ y in 𝓝 x, ν y ∈ g.orthogonalNormalSpace I f y)
    (hνp : g.normalConnection I cov f ν x = 0) {X Y Z : Π y : M, TangentSpace I y}
    (hX : CMDiffAt 1 (T% X) x) (hY : CMDiffAt 1 (T% Y) x) (hZ : CMDiffAt 2 (T% Z) x) :
    g (f x) (cov.curvatureTensor (f x) (mfderiv I J f x (X x)) (mfderiv I J f x (Y x))
        (mfderiv I J f x (Z x))) (ν x) =
      -((mvfderiv I (fun y ↦ g.scalarSecondFundamentalForm I cov f ν y (Y y) (Z y)) x (X x) -
            g.scalarSecondFundamentalForm I cov f ν x (covM Y x (X x)) (Z x) -
            g.scalarSecondFundamentalForm I cov f ν x (Y x) (covM Z x (X x))) -
          (mvfderiv I (fun y ↦ g.scalarSecondFundamentalForm I cov f ν y (X y) (Z y)) x (Y x) -
            g.scalarSecondFundamentalForm I cov f ν x (covM X x (Y x)) (Z x) -
            g.scalarSecondFundamentalForm I cov f ν x (X x) (covM Z x (Y x)))) := by
  have : IsManifold I 2 M := .of_le (n := ∞) (by norm_cast)
  have hx : (g.inducedFormL I f x).IsInvertible :=
    isInvertible_inducedFormL_of_apply_eq hgM.self_of_nhds
  have : ContMDiffCovariantDerivative cov 1 :=
    (inferInstance : ContMDiffCovariantDerivative cov ∞).one_of_contMDiff
  have hc := hcov.isMetricCompatible
  have hkB := scalarSecondFundamentalForm_apply_eq_neg hc hk (hf.of_le (by norm_num)) hx
    (hν.mdifferentiableAt one_ne_zero) hνn
  rw [← apply_normalPart_of_mem hνn.self_of_nhds,
    hM.normalPart_curvatureTensor_mfderiv hcov hk hf hgM hX hY hZ,
    mvfderiv_scalarSecondFundamentalForm_apply hc hk hf hx hν hνn hνp hY hZ,
    mvfderiv_scalarSecondFundamentalForm_apply hc hk hf hx hν hνn hνp hX hZ]
  simp only [hkB, map_sub, sub_apply]
  ring

end Codazzi

end TauCeti.Manifold.ContMDiffNondegenerateMetric
