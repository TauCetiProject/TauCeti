/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Immersion.Gauss
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.NondegenerateMetric

/-!
# Hypersurfaces with a unit normal, at every signature

Let `f : M → N` be an immersion of codimension one into a manifold with a nondegenerate metric `g`,
and let `ν` be a unit normal: a field along `f`, orthogonal to the hypersurface, with
`g (ν, ν) = ε` and `ε ^ 2 = 1`. The sign `ε` is `1` for a hypersurface of a Riemannian manifold or a
timelike hypersurface of a spacetime, and `-1` for a spacelike one. The *scalar second fundamental
form* is

`k (v, w) = g (∇_v ν, df w)`.

This is the convention of general relativity; many Riemannian texts use `-k`. The vector-valued form
is `B (v, w) = - ε k (v, w) ν`, and the Gauss equation reads

`gM (R^M(u, v) w, z) = g (R(df u, df v) df w, df z) + ε (k(u, z) k(v, w) - k(u, w) k(v, z))`.

In particular `k ↦ -k`, that is, a change of the side of the normal, does not affect it, while the
sign `ε` does. The Codazzi equation is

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
* `scalarSecondFundamentalForm_apply_eq_neg`, `scalarSecondFundamentalForm_comm`:
  `k (v, w) = - g (B (v, w), ν)`, and symmetry.
* `secondFundamentalForm_eq_smul_normal`: `B (v, w) = - ε k (v, w) ν`.
* `normalConnection_eq_zero_of_codimOne`: a unit normal is parallel for the normal connection.
* `IsLeviCivitaConnection.apply_curvatureTensor_eq_add_scalarSecondFundamentalForm`: the Gauss
  equation with the sign `ε`, and its form for a pair of tangent vectors.
* `IsLeviCivitaConnection.apply_curvatureTensor_mfderiv_normal_eq_neg`: the Codazzi equation for the
  form `k` of a normal field which is parallel for the normal connection at the point.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Chapter 4 (semi-Riemannian hypersurfaces and their sign).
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
  have : FiniteDimensional ℝ (TangentSpace J (f x)) := inferInstanceAs (FiniteDimensional ℝ F)
  refine eq_span_singleton_of_mem_of_finrank_eq_one ?_ hn hn0
  rw [orthogonalNormalSpace_def, LinearMap.BilinForm.finrank_orthogonal (g.nondegenerate (f x)),
    LinearMap.finrank_range_of_inj hinj, finrank_tangentSpace, finrank_tangentSpace, ← hdim,
    Nat.add_sub_cancel_left]

/-- In codimension one, a normal vector is `ε g (w, n) n` for a normal vector `n` with
`g (n, n) = ε` and `ε ^ 2 = 1`. -/
theorem eq_smul_of_mem_orthogonalNormalSpace (hdim : finrank ℝ E + 1 = finrank ℝ F)
    (hinj : Function.Injective (mfderiv I J f x)) {n w : TangentSpace J (f x)} {ε : ℝ}
    (hε : ε ^ 2 = 1) (hn : n ∈ g.orthogonalNormalSpace I f x) (hnn : g (f x) n n = ε)
    (hw : w ∈ g.orthogonalNormalSpace I f x) : w = (ε * g (f x) w n) • n := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [map_zero] at hnn
    simp [← hnn] at hε
  rw [orthogonalNormalSpace_eq_span_singleton hdim hinj hn hn0] at hw
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  rw [map_smul, smul_apply, hnn, smul_eq_mul, mul_left_comm, ← sq, hε, mul_one]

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

/-- **The second fundamental form of a hypersurface** with unit normal `ν` of sign `ε` is
`B (v, w) = - ε k (v, w) ν`. -/
theorem secondFundamentalForm_eq_smul_normal (hdim : finrank ℝ E + 1 = finrank ℝ F)
    (hcov : g.IsMetricCompatible cov) (hk : k ≠ 0)
    (hf : ContMDiffAt I J 2 f x) (hx : (g.inducedFormL I f x).IsInvertible)
    (hν : MDifferentiableAt I J.tangent (fun y ↦ TotalSpace.mk' F (f y) (ν y)) x)
    (hνn : ∀ᶠ y in 𝓝 x, ν y ∈ g.orthogonalNormalSpace I f y) {ε : ℝ} (hε : ε ^ 2 = 1)
    (hνε : g (f x) (ν x) (ν x) = ε) (v w : TangentSpace I x) :
    g.secondFundamentalForm I cov f x v w =
      -(ε * g.scalarSecondFundamentalForm I cov f ν x v w) • ν x := by
  rw [scalarSecondFundamentalForm_apply_eq_neg hcov hk hf hx hν hνn, mul_neg, neg_neg]
  exact eq_smul_of_mem_orthogonalNormalSpace hdim
    (injective_mfderiv_of_isInvertible_inducedFormL hx) hε
    hνn.self_of_nhds hνε (secondFundamentalForm_mem v w)

omit [IsManifold I 2 M] in
/-- **A unit normal is parallel** for the normal connection of a hypersurface: if `g (ν, ν)` is
constant near `x`, with value `ε` and `ε ^ 2 = 1`, then `∇_v ν` is tangent to the hypersurface. -/
theorem normalConnection_eq_zero_of_codimOne (hdim : finrank ℝ E + 1 = finrank ℝ F)
    (hcov : g.IsMetricCompatible cov) (hk : k ≠ 0)
    (hf : MDifferentiableAt I J f x) (hx : (g.inducedFormL I f x).IsInvertible)
    (hν : MDifferentiableAt I J.tangent (fun y ↦ TotalSpace.mk' F (f y) (ν y)) x)
    (hνx : ν x ∈ g.orthogonalNormalSpace I f x) {ε : ℝ} (hε : ε ^ 2 = 1)
    (hνε : ∀ᶠ y in 𝓝 x, g (f y) (ν y) (ν y) = ε) :
    g.normalConnection I cov f ν x = 0 := by
  ext v
  have h := hcov.apply_alongMap_self_eq_zero hk hf (mdifferentiableAt_sectionCoord f ν hν
    (FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (f x))) hνε v
  rw [← apply_normalPart_of_mem hνx, ← normalConnection_apply] at h
  rw [eq_smul_of_mem_orthogonalNormalSpace hdim
    (injective_mfderiv_of_isInvertible_inducedFormL hx) hε hνx
    hνε.self_of_nhds (normalConnection_mem hx ν v), h, mul_zero, zero_smul, zero_apply]

end Compatible

/-! ### The Gauss equation -/

section Gauss

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [T2Space N]
  {gM : ContMDiffNondegenerateMetric (I := I) (M := M) l}
  [ContMDiffCovariantDerivative cov ∞]
  {covM : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative covM ∞]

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
  have : IsManifold I 2 M := .of_le (n := ∞) (by norm_cast)
  have hx : (g.inducedFormL I f x).IsInvertible :=
    isInvertible_inducedFormL_of_apply_eq hgM.self_of_nhds
  have hB := secondFundamentalForm_eq_smul_normal hdim hcov.isMetricCompatible hk
    (hf.of_le (by norm_num)) hx hν hνn hε hνε
  rw [hM.apply_curvatureTensor_eq_apply_curvatureTensor_mfderiv_add hcov hk hf hgM]
  simp only [hB, map_smul, smul_apply, smul_eq_mul, hνε]
  linear_combination ε * (g.scalarSecondFundamentalForm I cov f ν x u z *
    g.scalarSecondFundamentalForm I cov f ν x v w - g.scalarSecondFundamentalForm I cov f ν x u w *
      g.scalarSecondFundamentalForm I cov f ν x v z) * hε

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
  [ContMDiffCovariantDerivative cov ∞]
  {covM : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}

/-- If the normal field `ν` is parallel at `x` for the normal connection, then
`v (k (Y, Z)) = - g (∇^⊥_v (B (Y, Z)), ν)`. -/
private theorem mvfderiv_scalarSecondFundamentalForm_apply
    (hcov : g.IsMetricCompatible cov) (hk : k ≠ 0) (hf : ContMDiffAt I J 3 f x)
    (hx : (g.inducedFormL I f x).IsInvertible)
    (hν : ContMDiffAt I J.tangent 1 (fun y ↦ TotalSpace.mk' F (f y) (ν y)) x)
    (hνn : ∀ᶠ y in 𝓝 x, ν y ∈ g.orthogonalNormalSpace I f y)
    (hνp : g.normalConnection I cov f ν x = 0) {Y Z : Π y : M, TangentSpace I y}
    (hY : CMDiffAt 1 (T% Y) x) (hZ : CMDiffAt 2 (T% Z) x) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ g.scalarSecondFundamentalForm I cov f ν y (Y y) (Z y)) x v =
      -g (f x) (g.normalConnection I cov f
        (fun y ↦ g.secondFundamentalForm I cov f y (Y y) (Z y)) x v) (ν x) := by
  have : IsManifold I 2 M := .of_le (n := ∞) (by norm_cast)
  have : IsManifold J 2 N := .of_le (n := ∞) (by norm_cast)
  have : IsManifold J (1 + 1) N := .of_le (n := ∞) (by norm_cast)
  have : IsManifold J (∞ + 1 + 1) N := .of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle (∞ + 1) F (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffCovariantDerivative cov 1 :=
    (inferInstance : ContMDiffCovariantDerivative cov ∞).of_le (by simp)
  have hf2 : ContMDiffAt I J 2 f x := hf.of_le (by norm_num)
  have hB := mdifferentiableAt_secondFundamentalForm_apply (cov := cov) hk hf hx hY hZ
  have h : (fun y ↦ g.scalarSecondFundamentalForm I cov f ν y (Y y) (Z y)) =ᶠ[𝓝 x]
      -fun y ↦ g (f y) (g.secondFundamentalForm I cov f y (Y y) (Z y)) (ν y) := by
    filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by simp)).1 hf2,
      eventually_isInvertible_inducedFormL (hf2.of_le (by norm_num)) hx,
      (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 hν,
      eventually_eventually_nhds.2 hνn] with y hfy hxy hνy hny
    exact scalarSecondFundamentalForm_apply_eq_neg hcov hk hfy hxy
      (hνy.mdifferentiableAt one_ne_zero) hny (Y y) (Z y)
  rw [h.mvfderiv_eq, mvfderiv_neg, neg_apply,
    hcov.mvfderiv_apply_normalConnection hk hB (hν.mdifferentiableAt one_ne_zero)
      (secondFundamentalForm_mem _ _) hνn.self_of_nhds, hνp, zero_apply, map_zero, add_zero]

/-- **The Codazzi equation for the scalar second fundamental form.** Let `f : M → N` be `C³` at `x`,
let `gM` be a metric on `M` induced from `g` near `x`, and let `∇^M` and `∇` be Levi-Civita
connections of `gM` and `g`, with `∇` smooth. Let `ν` be a normal field along `f` with
`∇^⊥ ν = 0` at `x`, for instance the unit normal of a hypersurface, by
`normalConnection_eq_zero_of_codimOne`. Then
`g (R(df X, df Y) df Z, ν) = -((∇_X k) (Y, Z) - (∇_Y k) (X, Z))`, where
`(∇_X k) (Y, Z) = X (k (Y, Z)) - k (∇^M_X Y, Z) - k (Y, ∇^M_X Z)`. -/
theorem IsLeviCivitaConnection.apply_curvatureTensor_mfderiv_normal_eq_neg [FiniteDimensional ℝ E]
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
