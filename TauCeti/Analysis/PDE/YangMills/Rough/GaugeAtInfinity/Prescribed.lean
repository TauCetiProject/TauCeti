/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Rough.Connection.TopologicalClass
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import TauCeti.Analysis.Calculus.IteratedFDeriv.Homogeneous
import TauCeti.Analysis.PDE.YangMills.SobolevGauge.BallExtension
import TauCeti.Analysis.PDE.YangMills.StructureGroup.MatrixInclusion
import TauCeti.Analysis.Sobolev.VectorD1p.Hardy
import TauCeti.Data.ENNReal.Holder
import TauCeti.Data.ENNReal.NatCastDiv

/-!
# Prescribing the gauge at infinity in its homotopy class

Let `S` be a compact matrix structure group with group `G`, and let `E` be a real inner product
space of finite dimension `d ≥ 3`. Let `O` be a gauge at infinity for a global potential `A`
(`TauCeti.CompactMatrixStructureGroup.IsGaugeAtInfinity`), and let `O' : E ∖ {0} → G` be smooth and
homogeneous of degree zero. If `O'` and `O` are homotopic on the unit sphere, then there is a smooth
map `P : E → G` such that `O'` is a gauge at infinity for the gauge transform `A' = P·A`.

The potential changes: in general `O'` is not a gauge at infinity for `A` itself. For example,
the gauges at infinity of the potential `0` are the constant maps.

The map `O' O⁻¹` is null-homotopic on the unit sphere, so there is a smooth `P` on `E` that is equal
to it outside a ball (`ClosedSubgroup.exists_contDiffOn_ball_of_sphereClass_eq_mk_const`). If
`A = B - η O;x`, then outside a ball

`P·A = Ad(P) B - Ad(P) (O;x) - P;x = Ad(P) B - O';x`.

Hence `P·A = B' - η O';x`, where `B' - Ad(P) B` is smooth with compact support. Since `P` is
homogeneous of degree zero outside a ball, its derivative is of size `|x|⁻¹`, and `Ad(P) B` is in
`\dot W^{1,d/2}(E; 𝔤)` by Hardy's inequality (`TauCeti.MemD1p.clm_comp_of_norm_fderiv_le`).

## Main results

In the namespace `TauCeti.CompactMatrixStructureGroup`:

* `IsGoodRepresentative.exists_isGaugeTransformOn_of_forall_eq`: the gauge transform by a smooth
  `P` that is equal to `O' O⁻¹` outside a ball.
* `IsGaugeAtInfinity.exists_isGaugeTransformOn_of_homotopic`: every smooth homogeneous map in the
  homotopy class of `O` is a gauge at infinity for a gauge transform of `A`.
* `IsGaugeAtInfinity.exists_isGaugeTransformOn_of_sphereClass_eq`: the same for the classes
  `[g] [O] [h]` with constants `g, h ∈ G`.
* `RoughConnection.HasTopologicalClass.exists_isGaugeAtInfinity`: the corresponding statement for
  the topological classes of a rough connection.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Proposition 1.6 and
  Remark 1.7.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff ENNReal Matrix.Norms.Frobenius Topology

namespace TauCeti.CompactMatrixStructureGroup

universe w

variable {n E : Type*} [Fintype n] [DecidableEq n] {S : CompactMatrixStructureGroup n}
  [NormedAddCommGroup E] {P O O' : E → Matrix n n ℂ}

/-! ### The adjoint action of a matrix-valued map -/

section Conj

variable (S) in
/-- The map `X ↦ Y X Y⁻¹` followed by the projection of the matrices onto the Lie algebra. For
`Y ∈ G` it is `Ad(Y)`. -/
private def conjCLM (Y : Matrix n n ℂ) : S.NormedLieAlgebra →L[ℝ] S.NormedLieAlgebra :=
  S.ofMatrixCLM ∘L mulLeftRight ℝ (Matrix n n ℂ) Y (Ring.inverse Y) ∘L S.toMatrixCLM

private theorem conjCLM_apply (Y : Matrix n n ℂ) (X : S.NormedLieAlgebra) :
    S.conjCLM Y X = S.ofMatrixCLM (Y * (X : Matrix n n ℂ) * Ring.inverse Y) := by
  simp [conjCLM]

private theorem conjCLM_coe (g : S.group) :
    S.conjCLM ((g : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) =
      (S.Ad g).toContinuousLinearEquiv.toContinuousLinearMap := by
  have hAd (X : S.NormedLieAlgebra) : (S.Ad g X : Matrix n n ℂ) =
      ((g : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) * (X : Matrix n n ℂ) *
        ((g : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ)⁻¹ := by
    simp [Matrix.UnitaryGroup.coe_nonsing_inv]
  ext1 X
  refine Eq.trans ?_ (S.ofMatrixCLM_coe (S.Ad g X))
  rw [hAd, Matrix.nonsing_inv_eq_ringInverse]
  exact conjCLM_apply _ X

private theorem coe_conjCLM_apply {Y : Matrix n n ℂ}
    (hY : Y ∈ ((↑) : Matrix.unitaryGroup n ℂ → Matrix n n ℂ) '' S.group) (X : S.NormedLieAlgebra) :
    (S.conjCLM Y X : Matrix n n ℂ) = Y * (X : Matrix n n ℂ) * Y⁻¹ := by
  obtain ⟨g, hg, rfl⟩ := hY
  rw [conjCLM_coe ⟨g, hg⟩]
  simp [Matrix.UnitaryGroup.coe_nonsing_inv]

private theorem norm_conjCLM_le {Y : Matrix n n ℂ}
    (hY : Y ∈ ((↑) : Matrix.unitaryGroup n ℂ → Matrix n n ℂ) '' S.group) : ‖S.conjCLM Y‖ ≤ 1 := by
  obtain ⟨g, hg, rfl⟩ := hY
  rw [conjCLM_coe ⟨g, hg⟩]
  exact (S.Ad ⟨g, hg⟩).toLinearIsometry.norm_toContinuousLinearMap_le

private theorem isUnit_of_mem {Y : Matrix n n ℂ}
    (hY : Y ∈ ((↑) : Matrix.unitaryGroup n ℂ → Matrix n n ℂ) '' S.group) : IsUnit Y := by
  obtain ⟨g, -, rfl⟩ := hY
  exact Unitary.isUnit_coe

private theorem contDiffOn_conjCLM [NormedSpace ℝ E] {s : Set E} (hP : ContDiffOn ℝ ∞ P s)
    (hG : ∀ x ∈ s, P x ∈ ((↑) : Matrix.unitaryGroup n ℂ → Matrix n n ℂ) '' S.group) :
    ContDiffOn ℝ ∞ (fun x ↦ S.conjCLM (P x)) s := by
  have : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.completeSpace ℝ (Matrix n n ℂ)
  have hinv := hP.inverse fun x hx ↦ isUnit_of_mem (hG x hx)
  refine contDiffOn_clm_apply.2 fun X ↦ ?_
  exact S.ofMatrixCLM.contDiff.comp_contDiffOn
    ((hP.mul (contDiffOn_const (c := (X : Matrix n n ℂ)))).mul hinv) |>.congr fun x _ ↦
      conjCLM_apply (P x) X

/-- If `P` is smooth and equal to a smooth homogeneous map outside a ball, then
`|x| |∂(Ad(P))(x)|` is bounded. -/
private theorem exists_norm_mul_norm_fderiv_conjCLM_le [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {V : E → Matrix n n ℂ} (hP : ContDiff ℝ ∞ P)
    (hG : ∀ x, P x ∈ ((↑) : Matrix.unitaryGroup n ℂ → Matrix n n ℂ) '' S.group)
    (hV : S.group.IsSmoothHomogeneous V) {a : ℝ} (hPV : ∀ x, a < ‖x‖ → P x = V x) :
    ∃ C, ∀ x, ‖x‖ * ‖fderiv ℝ (fun y ↦ S.conjCLM (P y)) x‖ ≤ C := by
  have hT : ContDiff ℝ ∞ (fun y ↦ S.conjCLM (P y)) :=
    contDiffOn_univ.1 (contDiffOn_conjCLM hP.contDiffOn fun x _ ↦ hG x)
  have hTV : ContDiffOn ℝ ∞ (fun y ↦ S.conjCLM (V y)) {0}ᶜ :=
    contDiffOn_conjCLM hV.contDiffOn hV.mem
  obtain ⟨C₁, hC₁⟩ := exists_norm_iteratedFDeriv_le_mul_zpow_of_smul_eq (N := 1) (d := 0)
    (hTV.of_le (by exact_mod_cast le_top)) fun t ht x hx ↦ by
      rw [hV.smul_eq t ht x hx, zpow_zero, one_smul]
  obtain ⟨C₂, hC₂⟩ := (isCompact_closedBall (0 : E) (max a 0)).exists_bound_of_continuousOn
    (continuous_norm.mul (hT.continuous_fderiv (by simp)).norm).continuousOn
  refine ⟨max C₁ C₂, fun x ↦ ?_⟩
  rcases le_or_gt ‖x‖ (max a 0) with hx | hx
  · exact (Real.le_norm_self _).trans
      ((hC₂ x (mem_closedBall_zero_iff.2 hx)).trans (le_max_right _ _))
  have hx0 : 0 < ‖x‖ := (le_max_right _ _).trans_lt hx
  have hnear : (fun y ↦ S.conjCLM (P y)) =ᶠ[𝓝 x] fun y ↦ S.conjCLM (V y) :=
    ((isOpen_lt continuous_const continuous_norm).eventually_mem
      ((le_max_left _ _).trans_lt hx)).mono fun y hy ↦ congrArg _ (hPV y hy)
  have h := hC₁ 1 le_rfl x (norm_pos_iff.1 hx0)
  rw [norm_iteratedFDeriv_one, show ((0 : ℤ) - ((1 : ℕ) : ℤ)) = -1 by norm_num,
    zpow_neg_one] at h
  rw [hnear.fderiv_eq]
  calc _ ≤ ‖x‖ * (C₁ * ‖x‖⁻¹) := by gcongr
    _ = C₁ := by field_simp
    _ ≤ _ := le_max_left _ _

/-- If `P O = O'` near `x`, then `P;x = O';x - Ad(P) (O;x)`. -/
private theorem rightLieMaurerCartan_eq_sub [NormedSpace ℝ E] {x : E}
    (hP : DifferentiableAt ℝ P x) (hO : DifferentiableAt ℝ O x)
    (hPG : ∀ᶠ y in 𝓝 x, P y ∈ ((↑) : Matrix.unitaryGroup n ℂ → Matrix n n ℂ) '' S.group)
    (hOG : ∀ᶠ y in 𝓝 x, O y ∈ ((↑) : Matrix.unitaryGroup n ℂ → Matrix n n ℂ) '' S.group)
    (h : O' =ᶠ[𝓝 x] fun y ↦ P y * O y) :
    S.rightLieMaurerCartan P x = S.rightLieMaurerCartan O' x -
      S.conjCLM (P x) ∘L S.rightLieMaurerCartan O x := by
  have hO'G : ∀ᶠ y in 𝓝 x, O' y ∈ ((↑) : Matrix.unitaryGroup n ℂ → Matrix n n ℂ) '' S.group := by
    filter_upwards [hPG, hOG, h] with y h₁ h₂ h₃
    exact h₃ ▸ ClosedSubgroup.mul_mem_image_coe_matrix h₁ h₂
  refine eq_sub_of_add_eq ?_
  ext1 v
  refine NormedLieAlgebra.coe_injective S ?_
  have hmul := DFunLike.congr_fun
    (rightMaurerCartan_mul hP hO (isUnit_of_mem hOG.self_of_nhds)) v
  simp only [rightMaurerCartan_apply, add_apply, comp_apply, mulLeftRight_apply,
    ← Matrix.nonsing_inv_eq_ringInverse] at hmul
  have h₁ := S.coe_rightLieMaurerCartan_apply hPG v
  have h₂ := S.coe_rightLieMaurerCartan_apply hOG v
  have h₃ := coe_conjCLM_apply hPG.self_of_nhds (S.rightLieMaurerCartan O x v)
  have key : ((S.rightLieMaurerCartan P x v + S.conjCLM (P x) (S.rightLieMaurerCartan O x v) :
      S.NormedLieAlgebra) : Matrix n n ℂ) =
        fderiv ℝ P x v * (P x)⁻¹ + P x * (fderiv ℝ O x v * (O x)⁻¹) * (P x)⁻¹ := by
    rw [← h₁, ← h₂, ← h₃]
    simp
  refine Eq.trans ?_ (S.coe_rightLieMaurerCartan_apply hO'G v).symm
  rw [h.fderiv_eq, h.self_of_nhds]
  -- The products in `hmul` are those of the normed algebra of matrices.
  exact key.trans hmul.symm

end Conj

/-! ### The gauge transform with a prescribed gauge at infinity -/

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {A B : E → E →L[ℝ] S.NormedLieAlgebra}

/-- If `P` is smooth and equal to a smooth homogeneous map outside a ball, then `Ad(P)` preserves
`\dot W^{1,d/2}(E; 𝔤)`, in dimension `d ≥ 3`. -/
private theorem memD1p_conjCLM_comp {V : E → Matrix n n ℂ} (hd : 3 ≤ finrank ℝ E)
    (hP : ContDiff ℝ ∞ P)
    (hG : ∀ x, P x ∈ ((↑) : Matrix.unitaryGroup n ℂ → Matrix n n ℂ) '' S.group)
    (hV : S.group.IsSmoothHomogeneous V) {a : ℝ} (hPV : ∀ x, a < ‖x‖ → P x = V x)
    (hB : MemD1p (finrank ℝ E) (finrank ℝ E / 2) ⊤ B μ) :
    MemD1p (finrank ℝ E) (finrank ℝ E / 2) ⊤ (fun x ↦ S.conjCLM (P x) ∘L B x) μ := by
  obtain ⟨C, hC⟩ := exists_norm_mul_norm_fderiv_conjCLM_le hP hG hV hPV
  have hT : ContDiff ℝ 1 (fun y ↦ S.conjCLM (P y)) :=
    (contDiffOn_univ.1 (contDiffOn_conjCLM hP.contDiffOn fun x _ ↦ hG x)).of_le (by simp)
  have hp : (1 : ℝ≥0∞) < finrank ℝ E / 2 := ENNReal.one_lt_natCast_div_two_iff.2 hd
  have : Fact ((1 : ℝ≥0∞) ≤ finrank ℝ E / 2) := ⟨hp.le⟩
  have : Fact ((1 : ℝ≥0∞) ≤ finrank ℝ E) := ⟨by exact_mod_cast (by omega : 1 ≤ finrank ℝ E)⟩
  have hexp : (finrank ℝ E : ℝ≥0∞)⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (finrank ℝ E / 2 : ℝ≥0∞)⁻¹ :=
    (ENNReal.HolderTriple.div_two _).inv_add_inv_eq_inv
  exact hB.clm_comp_of_norm_fderiv_le (ENNReal.natCast_ne_top _) hp hexp hT
    (fun x ↦ norm_conjCLM_le (hG x)) hC

/-- **Changing the gauge at infinity by a gauge transformation.** In dimension `d ≥ 3`, let `(O, B)`
be a good representative of `A`, let `O'` be smooth and homogeneous of degree zero, and let
`P : E → G` be smooth and equal to `O' O⁻¹` outside a ball. Then `O'` is a gauge at infinity for a
gauge transform `A' = P·A`. -/
theorem IsGoodRepresentative.exists_isGaugeTransformOn_of_forall_eq
    (h : S.IsGoodRepresentative O B A μ) (hd : 3 ≤ finrank ℝ E)
    (hO' : S.group.IsSmoothHomogeneous O') (hP : ContDiff ℝ ∞ P)
    (hG : ∀ x, P x ∈ ((↑) : Matrix.unitaryGroup n ℂ → Matrix n n ℂ) '' S.group) {a : ℝ}
    (hPO : ∀ x, a ≤ ‖x‖ → P x = O' x * (O x)⁻¹) :
    ∃ A', S.IsGaugeTransformOn ⊤ P A A' μ ∧ S.IsGaugeAtInfinity O' A' μ := by
  have hO := h.isSmoothHomogeneous
  obtain ⟨η, hη, hA⟩ := h.exists_ae_eq
  obtain ⟨r, hr, hηr⟩ := hη.hasCompactSupport_one_sub.exists_pos_le_norm
  have hB := memD1p_conjCLM_comp hd hP hG (hO'.mul hO.inv) (fun x hx ↦ hPO x hx.le) h.memD1p
  -- The remainder of `P·A` differs from `Ad(P) B` by a compactly supported smooth form `ψ`.
  let ψ : E → E →L[ℝ] S.NormedLieAlgebra := fun x ↦ η x • S.rightLieMaurerCartan O' x -
    S.conjCLM (P x) ∘L (η x • S.rightLieMaurerCartan O x) - S.rightLieMaurerCartan P x
  have hψ : ContDiff ℝ ∞ ψ :=
    ((hη.contDiff_smul hO'.contDiffOn_rightLieMaurerCartan).sub
      ((contDiffOn_univ.1 (contDiffOn_conjCLM hP.contDiffOn fun x _ ↦ hG x)).clm_comp
        (hη.contDiff_smul hO.contDiffOn_rightLieMaurerCartan))).sub <|
      contDiffOn_univ.1 (S.contDiffOn_rightLieMaurerCartan hP.contDiffOn isOpen_univ
        (fun x _ ↦ isUnit_of_mem (hG x)) le_rfl)
  have hψc : HasCompactSupport ψ := by
    refine HasCompactSupport.intro (isCompact_closedBall 0 (max a r)) fun x hx ↦ ?_
    rw [mem_closedBall_zero_iff, not_le] at hx
    have hx0 : x ≠ 0 := norm_pos_iff.1 (hr.trans_le (le_max_right a r) |>.trans hx)
    have hη1 : η x = 1 := (sub_eq_zero.1 (hηr x ((le_max_right a r).trans hx.le))).symm
    have hnear : O' =ᶠ[𝓝 x] fun y ↦ P y * O y := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).eventually_mem hx,
        hO.eventually_mem hx0] with y hy hOy
      rw [hPO y ((le_max_left a r).trans (le_of_lt hy)), Matrix.nonsing_inv_mul_cancel_right _ _
        (ClosedSubgroup.isUnit_det_of_mem_image_coe_matrix hOy)]
    simp only [ψ]
    rw [rightLieMaurerCartan_eq_sub (hP.differentiable (by simp) x)
      ((hO.contDiffOn.contDiffAt (isOpen_ne.mem_nhds hx0)).differentiableAt (by simp))
      (.of_forall hG) (hO.eventually_mem hx0) hnear, hη1, one_smul, one_smul, sub_self]
  have hgood := isGoodRepresentative_of_isExteriorCutoff hO'
    (hB.add ((hψ.of_le (by simp)).memD1p hψc)) hη
  refine ⟨_, isGaugeTransformOn_iff.2
    ⟨_, (hP.of_le (by simp)).contDiffOn.hasWeakFDerivOn_fderiv, ?_⟩, hgood.isGaugeAtInfinity⟩
  filter_upwards [ae_restrict_of_ae hA] with x hx v
  have h₁ := S.coe_rightLieMaurerCartan_apply (.of_forall hG) v (x := x)
  have h₂ := coe_conjCLM_apply (hG x) (A x v)
  have hform : ((fun x ↦ S.conjCLM (P x) ∘L B x) + ψ) x - η x • S.rightLieMaurerCartan O' x =
      S.conjCLM (P x) ∘L A x - S.rightLieMaurerCartan P x := by
    simp only [ψ, Pi.add_apply, hx, comp_sub]
    abel
  have key : ((S.conjCLM (P x) (A x v) - S.rightLieMaurerCartan P x v : S.NormedLieAlgebra) :
      Matrix n n ℂ) = P x * (A x v : Matrix n n ℂ) * (P x)⁻¹ - fderiv ℝ P x v * (P x)⁻¹ := by
    rw [← h₁, ← h₂]
    simp
  rw [hform]
  exact key

namespace IsGaugeAtInfinity

/-- **Every smooth homogeneous map in the homotopy class of a gauge at infinity is one for a gauge
transform of the potential.** In dimension `d ≥ 3`, let `O` be a gauge at infinity for `A`, and let
`O'` be smooth, homogeneous of degree zero and homotopic to `O` on the unit sphere. Then there is a
smooth `P : E → G` such that `O'` is a gauge at infinity for a gauge transform `A' = P·A`.

The potential changes from `A` to `A'`; in general `O'` is not a gauge at infinity for `A`. For
example, the gauges at infinity of `A = 0` are the constant maps, and there are other null-homotopic
smooth homogeneous maps. -/
theorem exists_isGaugeTransformOn_of_homotopic (h : S.IsGaugeAtInfinity O A μ)
    (hd : 3 ≤ finrank ℝ E) (hO' : S.group.IsSmoothHomogeneous O')
    (hOO' : hO'.sphereRestriction.Homotopic h.isSmoothHomogeneous.sphereRestriction) :
    ∃ P A', ContDiff ℝ ∞ P ∧
      (∀ x, P x ∈ ((↑) : Matrix.unitaryGroup n ℂ → Matrix n n ℂ) '' S.group) ∧
        S.IsGaugeTransformOn ⊤ P A A' μ ∧ S.IsGaugeAtInfinity O' A' μ := by
  obtain ⟨B, hB⟩ := isGaugeAtInfinity_iff.1 h
  have hO := h.isSmoothHomogeneous
  have hV : S.group.IsSmoothHomogeneous (O' * O⁻¹) := hO'.mul hO.inv
  have hc : S.group.sphereClass 0 2 (O' * O⁻¹) μ =
      HomotopyClassGroup.mk _ S.group (ContinuousMap.const _ 1) := by
    refine (((hO'.hasSphereClass le_rfl two_pos).mul
      (hO.hasSphereClass le_rfl two_pos).inv).sphereClass_eq two_pos).trans ?_
    rw [HomotopyClassGroup.mk_eq_mk_iff.2 hOO', mul_inv_cancel]
    exact (map_one _).symm
  have hne {x : E} (hx : x ∈ normShell E 0 2) : x ≠ 0 := norm_pos_iff.1 (mem_normShell.1 hx).1
  -- Extend `O' O⁻¹` from the exterior of the unit ball to `E`.
  obtain ⟨P, hPs, hPG, hPV⟩ := ClosedSubgroup.exists_contDiffOn_ball_of_sphereClass_eq_mk_const
    (m := ⊤) le_rfl one_pos two_pos (hV.contDiffOn.mono fun x hx ↦ hne hx)
    (fun x hx ↦ hV.mem x (hne hx)) hc
  have hP : ContDiff ℝ ∞ P := contDiff_iff_contDiffAt.2 fun x ↦ by
    rcases lt_or_ge ‖x‖ 2 with hx | hx
    · exact hPs.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx))
    · have hx1 : 1 < ‖x‖ := one_lt_two.trans_le hx
      refine (hV.contDiffOn.contDiffAt (isOpen_ne.mem_nhds
        (norm_pos_iff.1 (one_pos.trans hx1)))).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_norm.tendsto x).eventually_const_lt hx1] with y hy
        using hPV y hy.le
  have hG (x : E) : P x ∈ ((↑) : Matrix.unitaryGroup n ℂ → Matrix n n ℂ) '' S.group := by
    rcases lt_or_ge ‖x‖ 2 with hx | hx
    · exact hPG x (mem_ball_zero_iff.2 hx)
    · rw [hPV x (one_le_two.trans hx)]
      exact hV.mem x (norm_pos_iff.1 (two_pos.trans_le hx))
  obtain ⟨A', hA', hOA'⟩ := hB.exists_isGaugeTransformOn_of_forall_eq hd hO' hP hG hPV
  exact ⟨P, A', hP, hG, hA', hOA'⟩

/-- **Prescribing the gauge at infinity up to constants.** In dimension `d ≥ 3`, let `O` be a gauge
at infinity for `A`, and let `O'` be smooth and homogeneous of degree zero with `[O'] = [g] [O] [h]`
for some constants `g, h ∈ G`. Then there is a smooth `P : E → G` such that `O'` is a gauge at
infinity for a gauge transform `A' = P·A`. As in
`TauCeti.CompactMatrixStructureGroup.IsGaugeAtInfinity.exists_isGaugeTransformOn_of_homotopic`, the
potential changes. -/
theorem exists_isGaugeTransformOn_of_sphereClass_eq (h : S.IsGaugeAtInfinity O A μ)
    (hd : 3 ≤ finrank ℝ E) (hO' : S.group.IsSmoothHomogeneous O') {g k : S.group}
    (hOO' : S.group.sphereClass 0 1 O' μ =
      HomotopyClassGroup.mk _ S.group (ContinuousMap.const _ g) * S.group.sphereClass 0 1 O μ *
        HomotopyClassGroup.mk _ S.group (ContinuousMap.const _ k)) :
    ∃ P A', ContDiff ℝ ∞ P ∧
      (∀ x, P x ∈ ((↑) : Matrix.unitaryGroup n ℂ → Matrix n n ℂ) '' S.group) ∧
        S.IsGaugeTransformOn ⊤ P A A' μ ∧ S.IsGaugeAtInfinity O' A' μ := by
  have hgO := h.const_mul_mul_const g k
  have hO := h.isSmoothHomogeneous
  have hhom : hO'.sphereRestriction.Homotopic hgO.isSmoothHomogeneous.sphereRestriction := by
    rw [← HomotopyClassGroup.mk_eq_mk_iff, ← hO'.sphereClass_eq (μ := μ) le_rfl zero_lt_one,
      ← hgO.isSmoothHomogeneous.sphereClass_eq (μ := μ) le_rfl zero_lt_one, hOO', mul_assoc,
      hO.sphereClass_eq le_rfl zero_lt_one]
    exact (((ClosedSubgroup.hasSphereClass_const g).mul
      ((hO.hasSphereClass le_rfl zero_lt_one).mul
        (ClosedSubgroup.hasSphereClass_const k))).sphereClass_eq zero_lt_one).symm
  obtain ⟨P, A', hP, hG, hA', hOA'⟩ := hgO.exists_isGaugeTransformOn_of_homotopic hd hO' hhom
  have hPloc : S.group.MemWkpLoc 1 2 ⊤ P μ :=
    ClosedSubgroup.memWkpLoc_of_contDiffOn (hP.of_le (by simp)).contDiffOn fun x _ ↦ hG x
  exact ⟨_, A', hP.mul contDiff_const,
    fun x ↦ ClosedSubgroup.mul_mem_image_coe_matrix (hG x) (mem_image_of_mem _ g.property),
    hA'.mul (isGaugeTransformOn_const g) hPloc (ClosedSubgroup.memWkpLoc_const g) (by simp), hOA'⟩

end IsGaugeAtInfinity

/-- **Every smooth homogeneous map in a topological class of a connection is a gauge at infinity.**
In dimension `d ≥ 3`, let `O'` be smooth and homogeneous of degree zero. If its class is a
topological class of the rough connection `D`, then `D` is equivalent to the connection of a global
potential for which `O'` is a gauge at infinity. -/
theorem RoughConnection.HasTopologicalClass.exists_isGaugeAtInfinity {D : RoughConnection.{w} S ⊤ μ}
    (hD : D.HasTopologicalClass (S.group.sphereClass 0 1 O' μ))
    (hO' : S.group.IsSmoothHomogeneous O') (hd : 3 ≤ finrank ℝ E) :
    ∃ (A' : E → E →L[ℝ] S.NormedLieAlgebra) (hA' : S.IsRoughPotential ⊤ A' μ),
      D.IsEquivalent (.ofPotential.{0} hA') ∧ S.IsGaugeAtInfinity O' A' μ := by
  obtain ⟨A, hA, O, hDA, hO, hc⟩ := RoughConnection.hasTopologicalClass_iff.1 hD
  rw [hO.isSmoothHomogeneous.sphereClass_eq le_rfl zero_lt_one,
    hO'.sphereClass_eq le_rfl zero_lt_one] at hc
  obtain ⟨P, A', hP, hG, hPA, hOA'⟩ := hO.exists_isGaugeTransformOn_of_homotopic hd hO'
    (HomotopyClassGroup.mk_eq_mk_iff.1 hc.symm)
  have hPloc : S.group.MemWkpLoc 2 (finrank ℝ E / 2) ⊤ P μ :=
    ClosedSubgroup.memWkpLoc_of_contDiffOn (hP.of_le (by simp)).contDiffOn fun x _ ↦ hG x
  exact ⟨A', hOA'.isRoughPotential, hDA.trans ((RoughConnection.isEquivalent_ofPotential_iff hA
    hOA'.isRoughPotential hd).2 ⟨P, hPloc, hPA⟩) hd, hOA'⟩

end TauCeti.CompactMatrixStructureGroup
