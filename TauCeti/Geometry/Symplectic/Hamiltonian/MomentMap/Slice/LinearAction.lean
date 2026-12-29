/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Slice.MomentMap
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Slice.Module
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Linear
import TauCeti.Geometry.Lie.Functor
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Linear.Compact

/-!
# The slice moment map as the moment map of a linear action

Let a Lie group `G` act on a symplectic manifold `(M, σ)` preserving `σ`, let `x` be a point with
stabilizer `G_x`, and let `V` be the symplectic slice at `x`. Two quadratic moment maps are attached
to `V`. The slice moment map `μ_V`
(`TauCeti.SmoothTwoForm.IsNondegenerate.symplecticSliceMomentMap`) takes values in the dual of the
isotropy algebra `𝔤_x ⊆ 𝔤` and is defined without a smooth structure on `G_x`. For a smooth
structure on `G_x`, the linear action of `G_x` on the module `V`
(`TauCeti.SmoothTwoForm.IsNondegenerate.SymplecticSliceModule`) has the moment map
`TauCeti.SymplecticForm.linearActionMomentMap`, with values in the dual of the Lie algebra of `G_x`.
This file identifies the two along the differential of the inclusion `G_x → G`, and for compact
`G_x` transfers to `μ_V` the estimate for quadratic moment maps of compact groups
(`TauCeti.SymplecticForm.exists_forall_exists_linearActionMomentMap_eq_norm_sq_le`).

## Main results

All in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate.SymplecticSliceModule`.

* `linearEquiv_fundamentalLinearMap`: the infinitesimal action of `G_x` on `V` is the action of the
  isotropy algebra by linearization.
* `linearActionMomentMap_apply_eq_symplecticSliceMomentMap_apply`: the two moment maps agree.
* `exists_forall_exists_symplecticSliceMomentMap_eq_norm_sq_le`: for compact `G_x`, a value of `μ_V`
  which is the restriction of a covector `l` on `𝔤` is attained at some `w` with `‖w‖² ≤ C ‖l‖`.
* `eventually_forall_exists_mem_symplecticSliceMomentMap_eq`: hence small values of `μ_V` are
  attained near the origin.
* `isClosed_setOf_exists_eq_symplecticSliceMomentMap`: the covectors on `𝔤` which restrict to values
  of `μ_V` form a closed set.

## References

* R. Sjamaar, *Convexity properties of the moment mapping re-examined*, Adv. Math. 138 (1998),
  46–91.
-/

public section

noncomputable section

open MulAction Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace SmoothTwoForm.IsNondegenerate.SymplecticSliceModule

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] {σ : SmoothTwoForm I' M} {x : M}
  (hσ : σ.IsNondegenerate)
  [hσG : Fact (∀ g ∈ stabilizer G x, SmoothForm.mpullback (fun y : M ↦ g • y)
    (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F (stabilizer G x)] [LieGroup 𝓘(ℝ, F) ∞ (stabilizer G x)]
  [ContMDiffSMul 𝓘(ℝ, F) I ∞ (stabilizer G x) G]

attribute [local instance] contMDiffSMulOneOfInfty

/-- **The infinitesimal action on the symplectic slice.** Let `κ` be an element of the Lie algebra
of `G_x`, for a smooth structure on `G_x`, whose image in `𝔤` is `ξ ∈ 𝔤_x`. Then `κ` acts on the
symplectic slice module, as an infinitesimal generator of the linear action of `G_x`, in the way in
which `ξ` acts on the symplectic slice by linearization. -/
theorem linearEquiv_fundamentalLinearMap (κ : GroupLieAlgebra 𝓘(ℝ, F) (stabilizer G x))
    (ξ : (InfinitesimalAction.fundamental I G I' M).isotropy x)
    (hξ : (ξ : GroupLieAlgebra I G) = (stabilizer G x).subtype.groupLieAlgebraMap 𝓘(ℝ, F) I κ)
    (v : SymplecticSliceModule I G hσ x) :
    linearEquiv hσ
        (fundamentalLinearMap 𝓘(ℝ, F) (stabilizer G x) (SymplecticSliceModule I G hσ x) κ v) =
      (hσ.symplecticSliceIsotropyAction hσG.out ξ : Module.End ℝ
        (hσ.SymplecticSlice (InfinitesimalAction.fundamental I G I' M) x)) (linearEquiv hσ v) := by
  have : FiniteDimensional ℝ (TangentSpace I' x) := inferInstanceAs (FiniteDimensional ℝ E')
  set U := (hσ.symplecticFormAt x).orthogonal
    ((InfinitesimalAction.fundamental I G I' M).orbitTangent x)
  -- Write `v = [u]`, and extend the quotient map `u ↦ [u]` to a linear map `r` on `T_x M`.
  obtain ⟨u, rfl⟩ : ∃ u : U,
      (linearEquiv (I := I) (G := G) hσ).symm (Submodule.Quotient.mk u) = v :=
    (Submodule.Quotient.mk_surjective _ (linearEquiv hσ v)).imp fun u hu ↦ by
      rw [hu, LinearEquiv.symm_apply_apply]
  obtain ⟨r, hr⟩ := LinearMap.exists_extend (K := ℝ) (V := TangentSpace I' x)
    ((linearEquiv (I := I) (G := G) hσ).symm.toLinearMap ∘ₗ Submodule.mkQ
      (LinearMap.ker ((hσ.symplecticFormAt x).toBilinForm.restrict U)))
  let r' : E' →L[ℝ] SymplecticSliceModule I G hσ x := LinearMap.toContinuousLinearMap r
  have hr' (w : U) : r' (w : TangentSpace I' x) =
      (linearEquiv (I := I) (G := G) hσ).symm (Submodule.Quotient.mk w) := DFunLike.congr_fun hr w
  -- Both sides are the velocity at `0` of `t ↦ exp (t κ) • [u] = [d(exp (t ξ))_x u]`.
  have h1 := hasDerivAt_mulInvariantExp_smul_smul (I := 𝓘(ℝ, F)) κ
    ((linearEquiv (I := I) (G := G) hσ).symm (Submodule.Quotient.mk u)) 0
  have h2 := r'.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_mfderiv_mulInvariantExp_smul_smul_apply ξ (u : TangentSpace I' x))
  have hexp (s : ℝ) : ((mulInvariantExp (I := 𝓘(ℝ, F)) (s • κ) : stabilizer G x) : G) =
      mulInvariantExp (I := I) (s • (ξ : GroupLieAlgebra I G)) := by
    rw [hξ, ← map_smul]
    exact ContMDiffMonoidMorphism.map_mulInvariantExp (I := 𝓘(ℝ, F)) (I' := I)
      ⟨(stabilizer G x).subtype, SetLike.contMDiff_subtypeVal_of_contMDiffSMul (I' := 𝓘(ℝ, F)) _⟩
        (s • κ)
  rw [zero_smul, mulInvariantExp_zero, one_smul] at h1
  have h3 := h1.unique (h2.congr_of_eventuallyEq (.of_forall fun s ↦ ?_))
  · rw [h3, LinearEquiv.apply_symm_apply, symplecticSliceIsotropyAction_mk]
    exact (congrArg _ (hr' ⟨_,
      hσ.isotropyLinearization_apply_mem_orthogonal hσG.out ξ u.property⟩)).trans
      (LinearEquiv.apply_symm_apply _ _)
  · beta_reduce
    refine (smul_mk hσ _ u).trans ((hr' _).symm.trans ?_)
    refine congrArg r' ((DFunLike.congr_fun (tangentRepresentation_apply _ _) _).trans ?_)
    exact congrArg (fun g : G ↦ (mfderiv I' I' (fun y : M ↦ g • y) x : E' →L[ℝ] E') u) (hexp s)

/-- **The moment map of the linear action on the symplectic slice is the slice moment map.** Let `κ`
be an element of the Lie algebra of `G_x`, for a smooth structure on `G_x`, whose image in `𝔤` is
`ξ ∈ 𝔤_x`. Then `μ(v)(κ) = μ_V(v)(ξ)`, for `μ` the quadratic moment map of the linear action of
`G_x` on the symplectic slice module. -/
theorem linearActionMomentMap_apply_eq_symplecticSliceMomentMap_apply
    (κ : GroupLieAlgebra 𝓘(ℝ, F) (stabilizer G x))
    (ξ : (InfinitesimalAction.fundamental I G I' M).isotropy x)
    (hξ : (ξ : GroupLieAlgebra I G) = (stabilizer G x).subtype.groupLieAlgebraMap 𝓘(ℝ, F) I κ)
    (v : SymplecticSliceModule I G hσ x) :
    (symplecticForm hσ).linearActionMomentMap 𝓘(ℝ, F) (stabilizer G x) v κ =
      hσ.symplecticSliceMomentMap hσG.out (linearEquiv hσ v) ξ := by
  rw [SymplecticForm.linearActionMomentMap_apply, symplecticSliceMomentMap_apply,
    symplecticForm_apply, linearEquiv_fundamentalLinearMap hσ κ ξ hξ]

omit [FiniteDimensional ℝ F] [LieGroup 𝓘(ℝ, F) ∞ (stabilizer G x)]
  [ContMDiffSMul 𝓘(ℝ, F) I ∞ (stabilizer G x) G] [ChartedSpace F (stabilizer G x)] in
/-- **Values of the slice moment map are attained at vectors of controlled size.** For a compact
stabilizer there is a constant `C` such that, if a covector `l` on `𝔤` restricts on `𝔤_x` to a value
`μ_V(v)` of the slice moment map, then `μ_V(v) = μ_V(w)` for some `w` with `‖w‖² ≤ C ‖l‖`. -/
theorem exists_forall_exists_symplecticSliceMomentMap_eq_norm_sq_le
    (hc : IsCompact (stabilizer G x : Set G)) :
    ∃ C > (0 : ℝ), ∀ (l : StrongDual ℝ E) (v : SymplecticSliceModule I G hσ x),
      (∀ ξ : (InfinitesimalAction.fundamental I G I' M).isotropy x,
        l (ξ : GroupLieAlgebra I G) =
          hσ.symplecticSliceMomentMap hσG.out (linearEquiv hσ v) ξ) →
      ∃ w, hσ.symplecticSliceMomentMap hσG.out (linearEquiv hσ w) =
        hσ.symplecticSliceMomentMap hσG.out (linearEquiv hσ v) ∧ ‖w‖ ^ 2 ≤ C * ‖l‖ := by
  have : CompactSpace (stabilizer G x) := isCompact_iff_compactSpace.1 hc
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hc.isClosed
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.finiteDimensional
  have := d.contMDiffSMul (I'' := I) (M := G)
  have hrange := Lie.range_groupLieAlgebraMap_subtype_stabilizer (I' := I') (M := M) d
  let K := (Lie.lieSubalgebraOfSubgroup (I := I) (stabilizer G x)).toSubmodule
  have : FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, K) (stabilizer G x)) :=
    inferInstanceAs (FiniteDimensional ℝ K)
  let ι := (stabilizer G x).subtype.groupLieAlgebraMap 𝓘(ℝ, K) I
  let b := Module.finBasis ℝ (GroupLieAlgebra 𝓘(ℝ, K) (stabilizer G x))
  have hμ (v) (κ) : (symplecticForm hσ).linearActionMomentMap 𝓘(ℝ, K) (stabilizer G x) v κ =
      hσ.symplecticSliceMomentMap hσG.out (linearEquiv hσ v)
        ⟨ι κ, hrange.le (LinearMap.mem_range_self _ κ)⟩ :=
    linearActionMomentMap_apply_eq_symplecticSliceMomentMap_apply hσ κ _ rfl v
  obtain ⟨C, hC0, hC⟩ := SymplecticForm.exists_forall_exists_linearActionMomentMap_eq_norm_sq_le
    𝓘(ℝ, K) (stabilizer G x) (symplecticForm_smul_smul (I := I) (G := G) hσ) b
  -- The coordinates of a covector `l` on `𝔤_x` are bounded by its norm.
  let T : StrongDual ℝ E →L[ℝ] (Fin _ → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.apply ℝ ℝ (show E from ι (b i))
  refine ⟨C * (‖T‖ + 1), by positivity, fun l v hv ↦ ?_⟩
  obtain ⟨w, hw, hwC⟩ := hC v
  refine ⟨w, LinearMap.ext fun ξ ↦ ?_, hwC.trans ?_⟩
  · obtain ⟨κ, hκ⟩ := hrange.ge ξ.property
    obtain rfl : ⟨_, hrange.le (LinearMap.mem_range_self _ κ)⟩ = ξ := Subtype.ext hκ
    exact (hμ w κ).symm.trans ((DFunLike.congr_fun hw κ).trans (hμ v κ))
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC0.le
    have hT : (fun i ↦ (symplecticForm hσ).linearActionMomentMap 𝓘(ℝ, K) (stabilizer G x) v (b i)) =
        T l := funext fun i ↦ (hμ v (b i)).trans (hv _).symm
    rw [hT]
    exact (T.le_opNorm l).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg l))

omit [FiniteDimensional ℝ F] [LieGroup 𝓘(ℝ, F) ∞ (stabilizer G x)]
  [ContMDiffSMul 𝓘(ℝ, F) I ∞ (stabilizer G x) G] [ChartedSpace F (stabilizer G x)] in
/-- **Small values of the slice moment map are attained near the origin.** Let the stabilizer be
compact and let `W` be a neighbourhood of zero in the symplectic slice. If a small covector `l` on
`𝔤` restricts on `𝔤_x` to a value of the slice moment map, this value is attained on `W`. -/
theorem eventually_forall_exists_mem_symplecticSliceMomentMap_eq
    (hc : IsCompact (stabilizer G x : Set G)) {W : Set (SymplecticSliceModule I G hσ x)}
    (hW : W ∈ 𝓝 0) :
    ∀ᶠ l in 𝓝 (0 : StrongDual ℝ E), ∀ v,
      (∀ ξ : (InfinitesimalAction.fundamental I G I' M).isotropy x,
        l (ξ : GroupLieAlgebra I G) =
          hσ.symplecticSliceMomentMap hσG.out (linearEquiv hσ v) ξ) →
      ∃ w ∈ W, hσ.symplecticSliceMomentMap hσG.out (linearEquiv hσ w) =
        hσ.symplecticSliceMomentMap hσG.out (linearEquiv hσ v) := by
  obtain ⟨C, -, hC⟩ := exists_forall_exists_symplecticSliceMomentMap_eq_norm_sq_le
    (I := I) (G := G) hσ hc
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 hW
  have hlim : Tendsto (fun l : StrongDual ℝ E ↦ C * ‖l‖) (𝓝 0) (𝓝 0) :=
    (continuous_const.mul continuous_norm).tendsto' _ _ (by simp)
  filter_upwards [hlim.eventually_lt_const (sq_pos_of_pos hε)] with l hl v hv
  obtain ⟨w, hw, hwC⟩ := hC l v hv
  exact ⟨w, hεW (mem_ball_zero_iff.2 (lt_of_pow_lt_pow_left₀ 2 hε.le (hwC.trans_lt hl))), hw⟩

omit [FiniteDimensional ℝ F] [LieGroup 𝓘(ℝ, F) ∞ (stabilizer G x)]
  [ContMDiffSMul 𝓘(ℝ, F) I ∞ (stabilizer G x) G] [ChartedSpace F (stabilizer G x)] in
/-- **The image of the slice moment map is closed.** For a compact stabilizer, the covectors on `𝔤`
which restrict on `𝔤_x` to a value of the slice moment map form a closed set. -/
theorem isClosed_setOf_exists_eq_symplecticSliceMomentMap
    (hc : IsCompact (stabilizer G x : Set G)) :
    IsClosed {l : StrongDual ℝ E | ∃ v, ∀ ξ : (InfinitesimalAction.fundamental I G I' M).isotropy x,
      l (ξ : GroupLieAlgebra I G) = hσ.symplecticSliceMomentMap hσG.out v ξ} := by
  obtain ⟨C, hC0, hC⟩ := exists_forall_exists_symplecticSliceMomentMap_eq_norm_sq_le
    (I := I) (G := G) hσ hc
  have hcont (ξ : (InfinitesimalAction.fundamental I G I' M).isotropy x) : Continuous
      fun w : SymplecticSliceModule I G hσ x ↦
        hσ.symplecticSliceMomentMap hσG.out (linearEquiv hσ w) ξ := by
    let A : SymplecticSliceModule I G hσ x →ₗ[ℝ] SymplecticSliceModule I G hσ x :=
      (linearEquiv hσ).symm.toLinearMap ∘ₗ
        (hσ.symplecticSliceIsotropyAction hσG.out ξ : Module.End ℝ _) ∘ₗ
          (linearEquiv hσ).toLinearMap
    have h := ((symplecticForm hσ).toBilinForm.toContinuousBilinearMap.continuous.comp
      (LinearMap.toContinuousLinearMap A).continuous).clm_apply continuous_id
    refine (h.div_const 2).congr fun w ↦ ?_
    rw [symplecticSliceMomentMap_apply]
    refine congrArg (· / 2) ((LinearMap.toContinuousBilinearMap_apply _ _ _).trans
      ((symplecticForm_apply hσ (A w) w).trans ?_))
    simp [A]
  refine isClosed_of_closure_subset fun l hl ↦ ?_
  -- Near `l`, the covectors of the set come from the vectors of a fixed closed ball.
  let R := √(C * (‖l‖ + 1))
  let S : Set (Metric.closedBall (0 : SymplecticSliceModule I G hσ x) R × StrongDual ℝ E) :=
    {q | ∀ ξ : (InfinitesimalAction.fundamental I G I' M).isotropy x,
      q.2 (ξ : GroupLieAlgebra I G) =
        hσ.symplecticSliceMomentMap hσG.out (linearEquiv hσ q.1) ξ}
  have hS : IsClosed S := by
    simp only [S, ofPred_forall]
    exact isClosed_iInter fun ξ ↦ isClosed_eq
      ((ContinuousLinearMap.apply ℝ ℝ
        (show E from (ξ : GroupLieAlgebra I G))).continuous.comp continuous_snd)
      ((hcont ξ).comp (continuous_subtypeVal.comp continuous_fst))
  have : CompactSpace (Metric.closedBall (0 : SymplecticSliceModule I G hσ x) R) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 R)
  have hball : Metric.ball l 1 ∈ 𝓝 l := Metric.ball_mem_nhds l one_pos
  have hmem : l ∈ closure (Prod.snd '' S) := by
    refine mem_closure_iff_nhds.2 fun O hO ↦ ?_
    obtain ⟨l', ⟨hO', hl'⟩, v, hv⟩ := mem_closure_iff_nhds.1 hl _ (inter_mem hO hball)
    obtain ⟨v, rfl⟩ := (linearEquiv hσ).surjective v
    obtain ⟨w, hw, hwC⟩ := hC l' v hv
    refine ⟨l', hO', ⟨⟨w, ?_⟩, l'⟩, fun ξ ↦ (hv ξ).trans (DFunLike.congr_fun hw ξ).symm, rfl⟩
    rw [mem_closedBall_zero_iff]
    refine Real.le_sqrt_of_sq_le (hwC.trans (mul_le_mul_of_nonneg_left ?_ hC0.le))
    have := norm_le_norm_add_norm_sub' l' l
    rw [mem_ball_iff_norm] at hl'
    linarith
  rw [(isClosedMap_snd_of_compactSpace S hS).closure_eq] at hmem
  obtain ⟨q, hq, hql⟩ := hmem
  exact ⟨_, fun ξ ↦ hql ▸ hq ξ⟩

end SmoothTwoForm.IsNondegenerate.SymplecticSliceModule

end TauCeti
