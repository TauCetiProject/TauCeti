/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.LevelSet
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Boundary
public import TauCeti.Geometry.Manifold.Riemannian.Boundary.Weingarten.Basic

/-!
# The boundary of a regular domain as an immersed hypersurface

Let `j : M → N` be a local Riemannian isometry from a Riemannian manifold with boundary `M`,
modelled on `𝓡∂ (n + 1)`, into a Riemannian manifold `N` (which then has dimension `n + 1`), and
let `ρ : N → ℝ` be such that `ρ ∘ j` is a boundary defining function of `M` near `q ∈ ∂M`. Write
`ι : ∂M → M` for the inclusion of the boundary, `g = j ∘ ι : ∂M → N`, `ν_in` for the inward unit
normal of `M`, `II` for the second fundamental form of the boundary, `S_q` for its Weingarten map
and `H` for its mean curvature. The immersion geometry of `g`, for the Levi-Civita connection of
`N`, is the boundary geometry of `M`:

* `B_q(u, w) = II_q(u, w) dj(ν_in)` for the second fundamental form `B` of `g`
  (`TauCeti.IsBoundaryDefiningFunctionOn.immersionSecondFundamentalFormAt_comp_subtypeVal`), so
  that `⟪B_q(u, w), dj(ν_in)⟫ = II_q(u, w)`
  (`TauCeti.IsBoundaryDefiningFunctionOn.inner_immersionSecondFundamentalFormAt_comp_subtypeVal`);
* `⟪S_{dj(ν_in)} u, w⟫ = II_q(u, w)` for the shape operator of `g`, for any metric on `∂M`
  (`TauCeti.IsBoundaryDefiningFunctionOn.inner_immersionShapeOperatorAt_comp_subtypeVal`), so
  that `S_{dj(ν_in)} = S_q` when the metric of `∂M` at `q` is the induced one
  (`TauCeti.IsBoundaryDefiningFunctionOn.immersionShapeOperatorAt_comp_subtypeVal`);
* the mean curvature vector of `g` is `H(q) dj(ν_in)` for the induced metric
  (`TauCeti.IsBoundaryDefiningFunctionOn.immersionMeanCurvatureVector_comp_subtypeVal`).

The proof applies the level-set formula `B = -(Hess ρ / |grad ρ|²) grad ρ`
(`TauCeti.immersionSecondFundamentalFormAt_eq_smul_mgradient`), since `g` takes values in the level
`{ρ = 0}` near `q` and has codimension one, together with `dj(ν_in) = grad ρ / |grad ρ|` and
`II = -Hess ρ / |grad ρ|` (`TauCeti.IsBoundaryDefiningFunctionOn.mfderiv_inwardUnitNormal_of_comp`,
`TauCeti.IsBoundaryDefiningFunctionOn.boundarySecondFundamentalForm_apply_of_comp`).

For the regular sublevel `D = {f ≤ a}` of a smooth function on a boundaryless Riemannian manifold
`N` with the pulled-back metric, `B = II • (-grad f / |grad f|)` for the inclusion `∂D → N`
(`TauCeti.immersionSecondFundamentalFormAt_scalarRegularSublevel`), and `⟪B, dj(ν_in)⟫ = II`
(`TauCeti.inner_immersionSecondFundamentalFormAt_scalarRegularSublevel`).

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 8.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Manifold Module Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti

open TauCeti.Manifold

section Isometry

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
  {j : M → N} {ρ : N → ℝ} {U : Set M} {q : (𝓡∂ (n + 1)).boundary M}

/-- **The second fundamental form of the boundary as an immersed hypersurface.** If `j : M → N`
is a local Riemannian isometry, `ρ` is `C²` at `j q` and `ρ ∘ j` is a boundary defining function
of `M` near `q ∈ ∂M`, then the second fundamental form of `j ∘ ι : ∂M → N` for the Levi-Civita
connection of `N` is `B_q(u, w) = II_q(u, w) dj(ν_in)`. -/
theorem IsBoundaryDefiningFunctionOn.immersionSecondFundamentalFormAt_comp_subtypeVal
    (hρU : IsBoundaryDefiningFunctionOn n (ρ ∘ j) U)
    (hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) J j) (hqU : (q : M) ∈ U)
    (hρ : ContMDiffAt J 𝓘(ℝ) 2 ρ (j q))
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    haveI := isManifold_boundary (n := n) (k := 2) M
    immersionSecondFundamentalFormAt (leviCivitaConnection J N)
        (j ∘ (Subtype.val : (𝓡∂ (n + 1)).boundary M → M)) q u w =
      boundarySecondFundamentalForm q u w • mfderiv (𝓡∂ (n + 1)) J j q (inwardUnitNormal q) := by
  have := isManifold_boundary (n := n) (k := 2) M
  have : IsManifold (𝓡∂ (n + 1)) 1 M := IsManifold.of_le (n := 2) (by norm_num)
  have hj1 : MDifferentiableAt (𝓡∂ (n + 1)) J j q := hj.mdifferentiableAt q
  have hι : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
      (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q :=
    ((isImmersion_subtypeVal_boundary (n := n) (k := 1) M).contMDiff q).mdifferentiableAt
      one_ne_zero
  have hg : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) J 2
      (j ∘ (Subtype.val : (𝓡∂ (n + 1)).boundary M → M)) q :=
    (hj.contMDiff.of_le (by simp)).comp_subtypeVal_boundary q
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) J
      (j ∘ (Subtype.val : (𝓡∂ (n + 1)).boundary M → M)) q) := by
    intro u₁ u₂ h
    rw [mfderiv_comp_apply q hj1 hι, mfderiv_comp_apply q hj1 hι] at h
    exact injective_mfderiv_subtypeVal_boundary q
      ((hj.isInvertible_mfderiv q).injective h)
  have hF : finrank ℝ F = n + 1 := by
    rw [← finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n + 1)]
    exact (hj.isInvertible_mfderiv q).choose.toLinearEquiv.finrank_eq.symm
  have hline := finrank_orthogonalNormalSpace_eq_one hinj (by simp [hF])
  have hlevel : ∀ᶠ y in 𝓝 q, ρ ((j ∘ Subtype.val) y) = ρ ((j ∘ Subtype.val) q) := by
    have hU : ∀ᶠ y : (𝓡∂ (n + 1)).boundary M in 𝓝 q, (y : M) ∈ U :=
      continuous_subtypeVal.continuousAt.preimage_mem_nhds (hρU.isOpen.mem_nhds hqU)
    filter_upwards [hU] with y hy
    exact (hρU.eq_zero _ hy y.property).trans (hρU.eq_zero _ hqU q.property).symm
  have hpos := hρU.norm_mvfderiv_pos hqU q.property
  rw [hj.norm_mvfderiv_comp_eq_norm_mgradient (hρ.mdifferentiableAt (by norm_num))] at hpos
  have hne : Manifold.mgradient J ρ (j q) ≠ 0 := norm_pos_iff.1 hpos
  rw [immersionSecondFundamentalFormAt_eq_smul_mgradient hg hline hρ hlevel hne,
    hρU.mfderiv_inwardUnitNormal_of_comp hj hqU (hρ.mdifferentiableAt (by norm_num)),
    hρU.boundarySecondFundamentalForm_apply_of_comp hj hqU hρ, smul_smul,
    mfderiv_comp_apply q hj1 hι, mfderiv_comp_apply q hj1 hι, Function.comp_apply]
  congr 1
  field_simp

/-- **`⟪B, dj(ν_in)⟫ = II` for the boundary as an immersed hypersurface.** In the setting of
`TauCeti.IsBoundaryDefiningFunctionOn.immersionSecondFundamentalFormAt_comp_subtypeVal`, the second
fundamental form of `j ∘ ι : ∂M → N` paired with the unit normal `dj(ν_in)` is the second
fundamental form of the boundary: `⟪B_q(u, w), dj(ν_in)⟫ = II_q(u, w)`. -/
theorem IsBoundaryDefiningFunctionOn.inner_immersionSecondFundamentalFormAt_comp_subtypeVal
    (hρU : IsBoundaryDefiningFunctionOn n (ρ ∘ j) U)
    (hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) J j) (hqU : (q : M) ∈ U)
    (hρ : ContMDiffAt J 𝓘(ℝ) 2 ρ (j q))
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    haveI := isManifold_boundary (n := n) (k := 2) M
    ⟪immersionSecondFundamentalFormAt (leviCivitaConnection J N)
        (j ∘ (Subtype.val : (𝓡∂ (n + 1)).boundary M → M)) q u w,
      mfderiv (𝓡∂ (n + 1)) J j q (inwardUnitNormal q)⟫_ℝ =
      boundarySecondFundamentalForm q u w := by
  have := isManifold_boundary (n := n) (k := 2) M
  rw [hρU.immersionSecondFundamentalFormAt_comp_subtypeVal hj hqU hρ, real_inner_smul_left,
    hj.inner_mfderiv, real_inner_self_eq_norm_sq, norm_inwardUnitNormal, one_pow, mul_one]

/-- **The shape operator of the boundary as an immersed hypersurface.** In the setting of
`TauCeti.IsBoundaryDefiningFunctionOn.immersionSecondFundamentalFormAt_comp_subtypeVal`, the shape
operator of `j ∘ ι` in the direction `dj(ν_in)` satisfies `⟪S_{dj(ν_in)} u, w⟫ = II_q(u, w)`, the
inner product on `T_q∂M` being that of any metric on `∂M`. -/
theorem IsBoundaryDefiningFunctionOn.inner_immersionShapeOperatorAt_comp_subtypeVal
    [RiemannianBundle (fun y : (𝓡∂ (n + 1)).boundary M ↦
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y)]
    (hρU : IsBoundaryDefiningFunctionOn n (ρ ∘ j) U)
    (hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) J j) (hqU : (q : M) ∈ U)
    (hρ : ContMDiffAt J 𝓘(ℝ) 2 ρ (j q))
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    haveI := isManifold_boundary (n := n) (k := 2) M
    ⟪immersionShapeOperatorAt (leviCivitaConnection J N)
        (j ∘ (Subtype.val : (𝓡∂ (n + 1)).boundary M → M)) q
        (mfderiv (𝓡∂ (n + 1)) J j q (inwardUnitNormal q)) u, w⟫_ℝ =
      boundarySecondFundamentalForm q u w := by
  have := isManifold_boundary (n := n) (k := 2) M
  rw [inner_immersionShapeOperatorAt,
    hρU.inner_immersionSecondFundamentalFormAt_comp_subtypeVal hj hqU hρ]

/-- **The shape operator of the boundary is its Weingarten map.** In the setting of
`TauCeti.IsBoundaryDefiningFunctionOn.immersionSecondFundamentalFormAt_comp_subtypeVal`, if the
metric of `∂M` at `q` is the induced metric `h_q`, then the shape operator of `j ∘ ι` in the
direction `dj(ν_in)` is the Weingarten map `S_q` of the boundary. -/
theorem IsBoundaryDefiningFunctionOn.immersionShapeOperatorAt_comp_subtypeVal
    [RiemannianBundle (fun y : (𝓡∂ (n + 1)).boundary M ↦
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y)]
    (hρU : IsBoundaryDefiningFunctionOn n (ρ ∘ j) U)
    (hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) J j) (hqU : (q : M) ∈ U)
    (hρ : ContMDiffAt J 𝓘(ℝ) 2 ρ (j q))
    (hh : ∀ u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q,
      ⟪u, w⟫_ℝ = boundaryInducedForm q u w) :
    haveI := isManifold_boundary (n := n) (k := 2) M
    immersionShapeOperatorAt (leviCivitaConnection J N)
        (j ∘ (Subtype.val : (𝓡∂ (n + 1)).boundary M → M)) q
        (mfderiv (𝓡∂ (n + 1)) J j q (inwardUnitNormal q)) =
      boundaryWeingarten q := by
  have := isManifold_boundary (n := n) (k := 2) M
  refine (eq_boundaryWeingarten_iff q _).2 fun u w ↦ ?_
  rw [← hh, hρU.inner_immersionShapeOperatorAt_comp_subtypeVal hj hqU hρ]

/-- **The mean curvature vector of the boundary as an immersed hypersurface.** In the setting of
`TauCeti.IsBoundaryDefiningFunctionOn.immersionSecondFundamentalFormAt_comp_subtypeVal`, if the
metric of `∂M` at `q` is the induced metric `h_q`, then the mean curvature vector of `j ∘ ι` at
`q` is `H(q) dj(ν_in)`. -/
theorem IsBoundaryDefiningFunctionOn.immersionMeanCurvatureVector_comp_subtypeVal
    [RiemannianBundle (fun y : (𝓡∂ (n + 1)).boundary M ↦
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y)]
    (hρU : IsBoundaryDefiningFunctionOn n (ρ ∘ j) U)
    (hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) J j) (hqU : (q : M) ∈ U)
    (hρ : ContMDiffAt J 𝓘(ℝ) 2 ρ (j q))
    (hh : ∀ u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q,
      ⟪u, w⟫_ℝ = boundaryInducedForm q u w) :
    haveI := isManifold_boundary (n := n) (k := 2) M
    immersionMeanCurvatureVector (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
        (leviCivitaConnection J N)
        (j ∘ (Subtype.val : (𝓡∂ (n + 1)).boundary M → M)) q =
      boundaryMeanCurvature q • mfderiv (𝓡∂ (n + 1)) J j q (inwardUnitNormal q) := by
  have := isManifold_boundary (n := n) (k := 2) M
  have hfin : finrank ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) = n :=
    finrank_euclideanSpace_fin
  let b := (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q)).reindex
    (finCongr hfin)
  have hb : ∀ i k, boundaryInducedForm q (b i) (b k) = if i = k then 1 else 0 := fun i k ↦ by
    rw [← hh]
    exact orthonormal_iff_ite.1 b.orthonormal i k
  rw [immersionMeanCurvatureVector_eq_sum b]
  simp_rw [hρU.immersionSecondFundamentalFormAt_comp_subtypeVal hj hqU hρ]
  rw [← Finset.sum_smul, sum_boundarySecondFundamentalForm_eq_mul_boundaryMeanCurvature q b hb,
    smul_smul, finrank_euclideanSpace_fin]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [boundaryMeanCurvature_def]
  · rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hn)]

end Isometry

section Sublevel

variable {n : ℕ} {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : N ↦ TangentSpace I y)]
  {f : N → ℝ} {a : ℝ}

variable (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hreg : IsRegularValue I 𝓘(ℝ) f a)
  (hn : finrank ℝ E = n + 1)

/-- **The second fundamental form of the boundary of a regular sublevel.** For the regular
sublevel `D = {f ≤ a}` with the pulled-back metric, the second fundamental form of the inclusion
`j ∘ ι : ∂D → N` of the level `f⁻¹(a)`, for the Levi-Civita connection of `N`, is
`B_q(u, w) = II_q(u, w) • (-grad f / |grad f|)`: the boundary second fundamental form of `D` times
the image of its inward unit normal. -/
theorem immersionSecondFundamentalFormAt_scalarRegularSublevel
    (q : letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
      (𝓡∂ (n + 1)).boundary {x | f x ≤ a})
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
    haveI := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
    letI : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
    haveI := isContMDiffRiemannianBundle_scalarRegularSublevel hf hreg hn
    haveI := isManifold_boundary (n := n) (k := 2) {x | f x ≤ a}
    immersionSecondFundamentalFormAt (leviCivitaConnection I N)
        ((Subtype.val : {x | f x ≤ a} → N) ∘
          (Subtype.val : (𝓡∂ (n + 1)).boundary {x | f x ≤ a} → {x | f x ≤ a})) q u w =
      boundarySecondFundamentalForm q u w •
        -(‖Manifold.mgradient I f ((q : {x | f x ≤ a}) : N)‖⁻¹ •
          Manifold.mgradient I f ((q : {x | f x ≤ a}) : N)) := by
  let := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
  let : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
  have := isContMDiffRiemannianBundle_scalarRegularSublevel hf hreg hn
  have hfx : ContMDiffAt I 𝓘(ℝ) 2 f ((q : {x | f x ≤ a}) : N) := (hf.of_le (by simp)) _
  rw [IsBoundaryDefiningFunctionOn.immersionSecondFundamentalFormAt_comp_subtypeVal
    (ρ := fun y ↦ a - f y) (isBoundaryDefiningFunctionOn_scalarRegularSublevel hf hreg hn)
    (isLocalRiemannianIsometry_subtypeVal_scalarRegularSublevel hf hreg hn) (mem_univ _)
    (contMDiffAt_const.sub hfx), mfderiv_inwardUnitNormal_scalarRegularSublevel hf hreg hn]

/-- **`⟪B, dj(ν_in)⟫ = II` for the boundary of a regular sublevel.** For the regular sublevel
`D = {f ≤ a}` with the pulled-back metric, the second fundamental form of the inclusion
`j ∘ ι : ∂D → N`, for the Levi-Civita connection of `N`, paired with the image `dj(ν_in)` of the
inward unit normal of `D`, is the boundary second fundamental form:
`⟪B_q(u, w), dj(ν_in)⟫ = II_q(u, w)`. -/
theorem inner_immersionSecondFundamentalFormAt_scalarRegularSublevel
    (q : letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
      (𝓡∂ (n + 1)).boundary {x | f x ≤ a})
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
    haveI := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
    letI : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
    haveI := isContMDiffRiemannianBundle_scalarRegularSublevel hf hreg hn
    haveI := isManifold_boundary (n := n) (k := 2) {x | f x ≤ a}
    ⟪immersionSecondFundamentalFormAt (leviCivitaConnection I N)
        ((Subtype.val : {x | f x ≤ a} → N) ∘
          (Subtype.val : (𝓡∂ (n + 1)).boundary {x | f x ≤ a} → {x | f x ≤ a})) q u w,
      mfderiv (𝓡∂ (n + 1)) I (Subtype.val : {x | f x ≤ a} → N) q (inwardUnitNormal q)⟫_ℝ =
      boundarySecondFundamentalForm q u w := by
  let := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
  let : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
  have := isContMDiffRiemannianBundle_scalarRegularSublevel hf hreg hn
  exact IsBoundaryDefiningFunctionOn.inner_immersionSecondFundamentalFormAt_comp_subtypeVal
    (ρ := fun y ↦ a - f y) (isBoundaryDefiningFunctionOn_scalarRegularSublevel hf hreg hn)
    (isLocalRiemannianIsometry_subtypeVal_scalarRegularSublevel hf hreg hn) (mem_univ _)
    (contMDiffAt_const.sub ((hf.of_le (by simp)) _)) u w

end Sublevel

end TauCeti
