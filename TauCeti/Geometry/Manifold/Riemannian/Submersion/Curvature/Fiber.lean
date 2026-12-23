/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Gauss.Manifold
public import TauCeti.Geometry.Manifold.Riemannian.Submersion.Curvature.Scalar
import TauCeti.Geometry.Manifold.RegularValue
import TauCeti.Geometry.Manifold.Riemannian.Immersion.Weingarten
import TauCeti.Geometry.Manifold.Riemannian.Submersion.Integrability
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# The fibres of a Riemannian submersion: totally geodesic fibres and O'Neill's formula

Let `f : M → N` be a Riemannian submersion and `j : P → M` a map which sends a neighbourhood of
`z ∈ P` into the fibre `f⁻¹(f (j z))` and whose differential at `z` is onto the vertical space
`ker (df_(j z))`; for instance a local parametrization of a fibre, or the inclusion
`p ↦ [e, p]` of the typical fibre of an associated bundle. The second fundamental form of `j`
(`TauCeti.immersionSecondFundamentalFormAt` for the Levi-Civita connection of `M`) is O'Neill's
vertical tensor `T` on the images of tangent vectors:

`B_z(v, w) = T_(dj v) (dj w)`

(`TauCeti.IsRiemannianSubmersion.immersionSecondFundamentalFormAt_eq_oneillT`). The proof pairs
both sides with a horizontal vector `ζ`. Extending `ζ` to a horizontal field `Z`, the field
`Z ∘ j` is normal along `j`, so the pointwise Weingarten equation gives
`⟪∇_(dj v) Z, dj w⟫ = -⟪B_z(v, w), ζ⟫`, while `T_(dj v) ζ` is the vertical part of
`∇_(dj v) Z` and `T_(dj v)` is skew-adjoint. Hence the fibre is totally geodesic at `z` exactly
when `T` vanishes at `j z`
(`IsRiemannianSubmersion.immersionSecondFundamentalFormAt_eq_zero_iff_oneillT_eq_zero`).

When in addition `j` preserves inner products near `z`, the Gauss equation for `j` becomes
O'Neill's vertical curvature equation `{0}`: for tangent vectors `u, v, w, x` at `z`,

`⟪R^P(u, v) w, x⟫ = ⟪R^M(dj u, dj v) dj w, dj x⟫ + ⟪T_(dj u) dj x, T_(dj v) dj w⟫
  - ⟪T_(dj u) dj w, T_(dj v) dj x⟫`

(`IsRiemannianSubmersion.inner_curvatureTensor_eq_inner_curvatureTensor_add_inner_oneillT`).
If `T` vanishes near `j z`, the images `dj e_a` of an orthonormal basis of `T_z P` form an
orthonormal basis of the vertical space, the vertical trace of the curvature of `M` is the scalar
curvature of `P`, and O'Neill's scalar-curvature formula for totally geodesic fibres becomes

`Scal_M(j z) = Scal_N(f (j z)) + Scal_P(z) - |A|²(j z)`

(`TauCeti.IsRiemannianSubmersion.scalarCurvature_eq_add_scalarCurvature_sub_oneillANormSq`).
This is the formula behind the scalar curvature `Scal_N + ε⁻² Scal_F - ε² |A|²` of a
connection metric on a fibre bundle whose fibres are totally geodesic and scaled by `ε²`.

## Main results

* `TauCeti.IsRiemannianSubmersion.immersionSecondFundamentalFormAt_eq_oneillT`: the second
  fundamental form of a fibre is `T`.
* `TauCeti.IsRiemannianSubmersion.immersionSecondFundamentalFormAt_eq_zero_iff_oneillT_eq_zero`:
  a fibre is totally geodesic at a point exactly when `T` vanishes there.
* `IsRiemannianSubmersion.inner_curvatureTensor_eq_inner_curvatureTensor_add_inner_oneillT`:
  O'Neill's vertical curvature equation `{0}`.
* `TauCeti.IsRiemannianSubmersion.scalarCurvature_eq_add_scalarCurvature_sub_oneillANormSq`:
  O'Neill's scalar-curvature formula `Scal_M = Scal_N ∘ f + Scal_F - |A|²` for totally geodesic
  fibres.

## References

* B. O'Neill, *The fundamental equations of a submersion*, Michigan Math. J. 13 (1966),
  459–469, §2 (`T` is the second fundamental form of the fibres) and Theorem 2, equation `{0}`.
* A. L. Besse, *Einstein Manifolds*, Springer, 1987, Chapter 9, §C–D (9.17, 9.28 and
  Corollary 9.37).
-/

public section

open Bundle CovariantDerivative Filter Manifold Module
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace TauCeti.IsRiemannianSubmersion

open TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
  {f : M → N} (h : IsRiemannianSubmersion I J f)
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]
  {j : P → M} {z : P}

include h

/-! ### The second fundamental form of a fibre -/

section SecondFundamentalForm

variable [IsManifold I' 2 P]

/-- The second fundamental form of a map into a fibre and O'Neill's tensor `T` pair in the same way
with every horizontal vector `ζ`: extend `ζ` to a horizontal field `Z`; then `Z ∘ j` is normal
along `j`, and both pairings are `-⟪∇_(dj v) Z, dj w⟫`. -/
private theorem inner_immersionSecondFundamentalFormAt_eq_inner_oneillT
    (hj : ContMDiffAt I' I 2 j z) (hfj : ∀ᶠ w in 𝓝 z, f (j w) = f (j z))
    (v w : TangentSpace I' z) {ζ : TangentSpace I (j z)} (hζ : ζ ∈ (mfderiv I J f (j z)).kerᗮ) :
    ⟪immersionSecondFundamentalFormAt (I := I') (leviCivitaConnection I M) j z v w, ζ⟫_ℝ =
      ⟪h.oneillT (j z) (mfderiv I' I j z v) (mfderiv I' I j z w), ζ⟫_ℝ := by
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)
  -- The smoothness of the horizontal projection is stated at order `n` on a `C^(n+1)` manifold.
  let : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  -- Near `z`, the tangent images of `j` are vertical.
  have hrange : ∀ᶠ y in 𝓝 z, (mfderiv I' I j y).range ≤ (mfderiv I J f (j y)).ker :=
    (eventually_eventually_nhds.2 hfj).mono fun _ hy ↦
      range_mfderiv_le_ker_mfderiv_of_eventually_eq hy
  have hvert (a : TangentSpace I' z) : mfderiv I' I j z a ∈ (mfderiv I J f (j z)).ker :=
    hrange.self_of_nhds ⟨a, rfl⟩
  set Z : Π y : M, TangentSpace I y := fun y ↦
    (mfderiv I J f y).kerᗮ.starProjection (FiberBundle.extend E ζ y)
  have hZ : MDiffAt (T% Z) (j z) :=
    ((h.contMDiff_starProjection_orthogonal_ker (n := ∞) (by simp)).mdifferentiableAt
      (by simp)).clm_bundle_apply (FiberBundle.mdifferentiableAt_extend I E ζ)
  have hZh (y : M) : Z y ∈ (mfderiv I J f y).kerᗮ := Submodule.starProjection_apply_mem _ _
  have hZζ : Z (j z) = ζ := by
    simp only [Z, FiberBundle.extend_apply_self]
    exact Submodule.starProjection_eq_self_iff.mpr hζ
  have hj1 : MDifferentiableAt I' I j z := hj.mdifferentiableAt (by norm_num)
  -- The field `Z ∘ j` along `j` is normal near `z`.
  have hν :
      MDifferentiableAt I' 𝓘(ℝ, E) (sectionCoord ℝ (F := E) j (fun y ↦ Z (j y)) (j z)) z :=
    mdifferentiableAt_sectionCoord j _ (hZ.comp z hj1)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (j z))
  have hνn : ∀ᶠ y in 𝓝 z, Z (j y) ∈ orthogonalNormalSpace I' I j y :=
    hrange.mono fun y hy ↦ by
      rw [orthogonalNormalSpace_def]
      exact Submodule.orthogonal_le hy (hZh (j y))
  -- The pointwise Weingarten equation: `⟪∇_(dj v) Z, dj w⟫ = -⟪B_z(v, w), ζ⟫`.
  have hW := inner_alongMap_mfderiv_of_eventually_mem
    (isMetricCompatible_leviCivitaConnection I (M := M)) hj hν hνn v w
  rw [alongMap_pullback (leviCivitaConnection I M) j hj1 hZ, ContinuousLinearMap.comp_apply,
    hZζ] at hW
  -- `T_(dj v) ζ` is the vertical part of `∇_(dj v) Z`, and `T_(dj v)` is skew-adjoint.
  have hTζ := h.oneillT_apply_of_eventually_mem_orthogonal_ker hZ (.of_forall hZh)
    (mfderiv I' I j z v)
  rw [hZζ, Submodule.starProjection_eq_self_iff.mpr (hvert v)] at hTζ
  have hskew := h.inner_oneillT (j z) (mfderiv I' I j z v) ζ (mfderiv I' I j z w)
  rw [hTζ, Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (hvert w)] at hskew
  rw [real_inner_comm _ ζ] at hskew
  linarith

/-- **The second fundamental form of a fibre is O'Neill's tensor `T`.** Let `j : P → M` be `C²`
at `z`, map a neighbourhood of `z` into the fibre of `f` through `j z`, and have differential at
`z` whose range contains the vertical space. Then for the Levi-Civita connection of `M`, the
second fundamental form of `j` at `z` is `B_z(v, w) = T_(dj v) (dj w)`. -/
theorem immersionSecondFundamentalFormAt_eq_oneillT (hj : ContMDiffAt I' I 2 j z)
    (hfj : ∀ᶠ w in 𝓝 z, f (j w) = f (j z))
    (hker : (mfderiv I J f (j z)).ker ≤ (mfderiv I' I j z).range) (v w : TangentSpace I' z) :
    immersionSecondFundamentalFormAt (I := I') (leviCivitaConnection I M) j z v w =
      h.oneillT (j z) (mfderiv I' I j z v) (mfderiv I' I j z w) := by
  set K := (mfderiv I J f (j z)).ker
  set B := immersionSecondFundamentalFormAt (I := I') (leviCivitaConnection I M) j z v w
  set T := h.oneillT (j z) (mfderiv I' I j z v) (mfderiv I' I j z w)
  -- Both sides are horizontal.
  have hBh : B ∈ Kᗮ := by
    have hB :=
      immersionSecondFundamentalFormAt_mem (cov := leviCivitaConnection I M) (f := j) v w
    rw [orthogonalNormalSpace_def] at hB
    exact Submodule.orthogonal_le hker hB
  have hTh : T ∈ Kᗮ :=
    h.oneillT_apply_mem_orthogonal_ker _ (range_mfderiv_le_ker_mfderiv_of_eventually_eq hfj
      ⟨w, rfl⟩)
  -- A horizontal vector orthogonal to every horizontal vector vanishes.
  have hd : B - T ∈ Kᗮ := Submodule.sub_mem _ hBh hTh
  have h0 : ⟪B - T, B - T⟫_ℝ = 0 := by
    rw [inner_sub_left, h.inner_immersionSecondFundamentalFormAt_eq_inner_oneillT hj hfj v w hd,
      sub_self]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)

/-- **A fibre is totally geodesic exactly where `T` vanishes.** Under the hypotheses of
`TauCeti.IsRiemannianSubmersion.immersionSecondFundamentalFormAt_eq_oneillT`, the second
fundamental form of `j` vanishes at `z` if and only if O'Neill's tensor `T` vanishes at `j z`. -/
theorem immersionSecondFundamentalFormAt_eq_zero_iff_oneillT_eq_zero
    (hj : ContMDiffAt I' I 2 j z) (hfj : ∀ᶠ w in 𝓝 z, f (j w) = f (j z))
    (hker : (mfderiv I J f (j z)).ker ≤ (mfderiv I' I j z).range) :
    immersionSecondFundamentalFormAt (I := I') (leviCivitaConnection I M) j z = 0 ↔
      h.oneillT (j z) = 0 := by
  rw [h.oneillT_eq_zero_iff]
  refine ⟨fun hB u v hu hv ↦ ?_, fun hT ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := hker hu
    obtain ⟨b, rfl⟩ := hker hv
    simp only [ContinuousLinearMap.coe_coe]
    rw [← h.immersionSecondFundamentalFormAt_eq_oneillT hj hfj hker, hB, zero_apply,
      zero_apply]
  · have hrange : (mfderiv I' I j z).range ≤ (mfderiv I J f (j z)).ker :=
      range_mfderiv_le_ker_mfderiv_of_eventually_eq hfj
    ext v w
    have hv : mfderiv I' I j z v ∈ (mfderiv I J f (j z)).ker := hrange ⟨v, rfl⟩
    have hw : mfderiv I' I j z w ∈ (mfderiv I J f (j z)).ker := hrange ⟨w, rfl⟩
    rw [h.immersionSecondFundamentalFormAt_eq_oneillT hj hfj hker, hT _ _ hv hw, zero_apply,
      zero_apply]

end SecondFundamentalForm

/-! ### The curvature of a fibre -/

section Curvature

variable [T2Space M] [IsManifold I' ∞ P] [T2Space P]
  [RiemannianBundle (fun y : P ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' 1 E' (fun y : P ↦ TangentSpace I' y)]
  {covP : CovariantDerivative I' E' (fun y : P ↦ TangentSpace I' y)}
  [ContMDiffCovariantDerivative covP ∞] {U : Set P}

/-- **O'Neill's vertical curvature equation `{0}`.** Let `j : P → M` be `C³` and preserve inner
products on an open set `U ∋ z`, map a neighbourhood of `z` into the fibre of `f` through `j z`,
and have differential at `z` whose range contains the vertical space. For the Levi-Civita
connection `∇^P` of `P` and tangent vectors `u, v, w, x` at `z`,
`⟪R^P(u, v) w, x⟫ = ⟪R^M(dj u, dj v) dj w, dj x⟫ + ⟪T_(dj u) dj x, T_(dj v) dj w⟫
  - ⟪T_(dj u) dj w, T_(dj v) dj x⟫`. -/
theorem inner_curvatureTensor_eq_inner_curvatureTensor_add_inner_oneillT
    (hP : covP.IsLeviCivitaConnection) (hU : IsOpen U) (hzU : z ∈ U)
    (hj : ContMDiffOn I' I 3 j U)
    (hg : ∀ y ∈ U, ∀ v w : TangentSpace I' y,
      ⟪v, w⟫_ℝ = ⟪mfderiv I' I j y v, mfderiv I' I j y w⟫_ℝ)
    (hfj : ∀ᶠ w in 𝓝 z, f (j w) = f (j z))
    (hker : (mfderiv I J f (j z)).ker ≤ (mfderiv I' I j z).range)
    (u v w x : TangentSpace I' z) :
    ⟪covP.curvatureTensor z u v w, x⟫_ℝ =
      ⟪(leviCivitaConnection I M).curvatureTensor (j z) (mfderiv I' I j z u)
          (mfderiv I' I j z v) (mfderiv I' I j z w), mfderiv I' I j z x⟫_ℝ +
        ⟪h.oneillT (j z) (mfderiv I' I j z u) (mfderiv I' I j z x),
          h.oneillT (j z) (mfderiv I' I j z v) (mfderiv I' I j z w)⟫_ℝ -
        ⟪h.oneillT (j z) (mfderiv I' I j z u) (mfderiv I' I j z w),
          h.oneillT (j z) (mfderiv I' I j z v) (mfderiv I' I j z x)⟫_ℝ := by
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)
  have hj2 : ContMDiffAt I' I 2 j z :=
    ((hj z hzU).contMDiffAt (hU.mem_nhds hzU)).of_le (by norm_num)
  have ht : (leviCivitaConnection I M).IsTorsionFree :=
    (isTorsionFree_iff_torsion_eq_zero _).2 (torsion_leviCivitaConnection_eq_zero I)
  rw [TauCeti.inner_curvatureTensor_eq_inner_curvatureTensor_add hP
    (isMetricCompatible_leviCivitaConnection I) ht hU hzU hj hg]
  simp only [h.immersionSecondFundamentalFormAt_eq_oneillT hj2 hfj hker]

/-- **O'Neill's scalar-curvature formula for totally geodesic fibres.** Let `j : P → M` be `C³`
and preserve inner products on an open set `U ∋ z`, map a neighbourhood of `z` into the fibre of
`f` through `j z`, and have differential at `z` whose range contains the vertical space. If
O'Neill's tensor `T` vanishes near `j z`, then for the Levi-Civita connection `∇^P` of `P`,
`Scal_M(j z) = Scal_N(f (j z)) + Scal_P(z) - |A|²(j z)`. -/
theorem scalarCurvature_eq_add_scalarCurvature_sub_oneillANormSq [T2Space N]
    (hP : covP.IsLeviCivitaConnection) (hU : IsOpen U) (hzU : z ∈ U)
    (hj : ContMDiffOn I' I 3 j U)
    (hg : ∀ y ∈ U, ∀ v w : TangentSpace I' y,
      ⟪v, w⟫_ℝ = ⟪mfderiv I' I j y v, mfderiv I' I j y w⟫_ℝ)
    (hfj : ∀ᶠ w in 𝓝 z, f (j w) = f (j z))
    (hker : (mfderiv I J f (j z)).ker ≤ (mfderiv I' I j z).range)
    (hT : ∀ᶠ y in 𝓝 (j z), h.oneillT y = 0) :
    (leviCivitaConnection I M).scalarCurvature (j z) =
      (leviCivitaConnection J N).scalarCurvature (f (j z)) + covP.scalarCurvature z -
        h.oneillANormSq (j z) := by
  set K := (mfderiv I J f (j z)).ker
  -- The differential `dj_z` is a linear isometry of `T_z P` onto the vertical space `K`.
  let L : TangentSpace I' z →ₗᵢ[ℝ] TangentSpace I (j z) :=
    (mfderiv I' I j z).toLinearMap.isometryOfInner fun v w ↦ (hg z hzU v w).symm
  have hL : LinearMap.range L.toLinearMap = K :=
    le_antisymm (range_mfderiv_le_ker_mfderiv_of_eventually_eq hfj) hker
  let c : OrthonormalBasis (Fin (finrank ℝ (TangentSpace I' z))) ℝ K :=
    (stdOrthonormalBasis ℝ (TangentSpace I' z)).map
      (L.equivRange.trans (LinearIsometryEquiv.ofEq _ _ hL))
  have hc (a) : (c a : TangentSpace I (j z)) =
      mfderiv I' I j z (stdOrthonormalBasis ℝ (TangentSpace I' z) a) := by
    simp only [c, L, OrthonormalBasis.map_apply, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.coe_ofEq_apply, LinearIsometry.equivRange_apply_coe,
      LinearMap.coe_isometryOfInner, ContinuousLinearMap.coe_coe]
  have hT0 : h.oneillT (j z) = 0 := hT.self_of_nhds
  rw [h.scalarCurvature_eq_of_eventually_oneillT_eq_zero hT c,
    covP.scalarCurvature_eq_sum_riemannCurvatureTensor z
      (stdOrthonormalBasis ℝ (TangentSpace I' z))]
  simp only [riemannCurvatureTensor_apply, hc,
    h.inner_curvatureTensor_eq_inner_curvatureTensor_add_inner_oneillT hP hU hzU hj hg hfj hker,
    hT0, zero_apply, inner_zero_left, add_zero, sub_zero]

end Curvature

end TauCeti.IsRiemannianSubmersion
