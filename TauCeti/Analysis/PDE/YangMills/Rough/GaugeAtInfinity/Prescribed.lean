/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Rough.Connection.TopologicalClass
import TauCeti.Analysis.Calculus.ContDiff.SymbolClass.Infinity
import TauCeti.Analysis.PDE.YangMills.SobolevGauge.BallExtension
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
`\dot W^{1,d/2}(E; 𝔤)` by Hardy's inequality
(`TauCeti.MemD1p.clm_comp_of_norm_mul_norm_fderiv_le`).

## Main results

In the namespace `TauCeti.CompactMatrixStructureGroup`:

* `IsGoodRepresentative.exists_isGaugeTransformOn_isGaugeAtInfinity_of_forall_eq`: the gauge
  transform by a smooth `P` that is equal to `O' O⁻¹` outside a ball.
* `IsGaugeAtInfinity.exists_isGaugeTransformOn_isGaugeAtInfinity_of_homotopic`: every smooth
  homogeneous map in the homotopy class of `O` is a gauge at infinity for a gauge transform of `A`.
* `IsGaugeAtInfinity.exists_isGaugeTransformOn_isGaugeAtInfinity_of_sphereClass_eq`: the same for
  the classes `[g] [O] [h]` with constants `g, h ∈ G`.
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

/-- If `P` is smooth with values in `G`, then `Ad(P)` is smooth. -/
private theorem contDiff_AdMatrixCLM [NormedSpace ℝ E] (hP : ContDiff ℝ ∞ P)
    (hG : ∀ x, P x ∈ ((↑) : Matrix.unitaryGroup n ℂ → Matrix n n ℂ) '' S.group) :
    ContDiff ℝ ∞ (fun x ↦ S.AdMatrixCLM (P x)) :=
  contDiffOn_univ.1 (S.contDiffOn_AdMatrixCLM hP.contDiffOn fun x _ ↦
    ClosedSubgroup.isUnit_of_mem_image_coe_matrix (hG x))

/-- If `P` is smooth and equal to a smooth homogeneous map outside a ball, then
`|x| |∂(Ad(P))(x)|` is bounded. -/
private theorem exists_norm_mul_norm_fderiv_AdMatrixCLM_le [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {V : E → Matrix n n ℂ} (hP : ContDiff ℝ ∞ P)
    (hG : ∀ x, P x ∈ ((↑) : Matrix.unitaryGroup n ℂ → Matrix n n ℂ) '' S.group)
    (hV : S.group.IsSmoothHomogeneous V) {a : ℝ} (hPV : ∀ x, a < ‖x‖ → P x = V x) :
    ∃ C, ∀ x, ‖x‖ * ‖fderiv ℝ (fun y ↦ S.AdMatrixCLM (P y)) x‖ ≤ C :=
  ((isSymbolAtInfinity_of_homogeneous (k := 1) (ℓ := 0)
    ((S.contDiffOn_AdMatrixCLM hV.contDiffOn fun x hx ↦
      ClosedSubgroup.isUnit_of_mem_image_coe_matrix (hV.mem x hx)).of_le (by simp))
    fun t ht x hx ↦ by rw [hV.smul_eq t ht x hx, Real.rpow_zero, one_smul]).congr <|
      (tendsto_norm_cobounded_atTop.eventually_gt_atTop a).mono fun x hx ↦
        congrArg _ (hPV x hx).symm).exists_norm_mul_norm_fderiv_le
    ((contDiff_AdMatrixCLM hP hG).of_le (by simp))

/-- If `P O = O'` near `x`, then `P;x = O';x - Ad(P) (O;x)`. -/
private theorem rightLieMaurerCartan_eq_sub [NormedSpace ℝ E] {x : E}
    (hP : DifferentiableAt ℝ P x) (hO : DifferentiableAt ℝ O x)
    (hPG : ∀ᶠ y in 𝓝 x, P y ∈ ((↑) : Matrix.unitaryGroup n ℂ → Matrix n n ℂ) '' S.group)
    (hOG : ∀ᶠ y in 𝓝 x, O y ∈ ((↑) : Matrix.unitaryGroup n ℂ → Matrix n n ℂ) '' S.group)
    (h : O' =ᶠ[𝓝 x] fun y ↦ P y * O y) :
    S.rightLieMaurerCartan P x = S.rightLieMaurerCartan O' x -
      S.AdMatrixCLM (P x) ∘L S.rightLieMaurerCartan O x := by
  have hO' : S.rightLieMaurerCartan O' x = S.rightLieMaurerCartan (fun y ↦ P y * O y) x := by
    ext1 v
    rw [rightLieMaurerCartan_apply, rightLieMaurerCartan_apply, h.fderiv_eq, h.self_of_nhds]
  rw [hO', S.rightLieMaurerCartan_mul hP hO hPG hOG, add_sub_cancel_right]

/-! ### The gauge transform with a prescribed gauge at infinity -/

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {A B : E → E →L[ℝ] S.NormedLieAlgebra}

/-- If `P` is smooth and equal to a smooth homogeneous map outside a ball, then `Ad(P)` preserves
`\dot W^{1,d/2}(E; 𝔤)`, in dimension `d ≥ 3`. -/
private theorem memD1p_AdMatrixCLM_comp {V : E → Matrix n n ℂ} (hd : 3 ≤ finrank ℝ E)
    (hP : ContDiff ℝ ∞ P)
    (hG : ∀ x, P x ∈ ((↑) : Matrix.unitaryGroup n ℂ → Matrix n n ℂ) '' S.group)
    (hV : S.group.IsSmoothHomogeneous V) {a : ℝ} (hPV : ∀ x, a < ‖x‖ → P x = V x)
    (hB : MemD1p (finrank ℝ E) (finrank ℝ E / 2) ⊤ B μ) :
    MemD1p (finrank ℝ E) (finrank ℝ E / 2) ⊤ (fun x ↦ S.AdMatrixCLM (P x) ∘L B x) μ := by
  obtain ⟨C, hC⟩ := exists_norm_mul_norm_fderiv_AdMatrixCLM_le hP hG hV hPV
  have hT : ContDiff ℝ 1 (fun y ↦ S.AdMatrixCLM (P y)) :=
    (contDiff_AdMatrixCLM hP hG).of_le (by simp)
  have hp : (1 : ℝ≥0∞) < finrank ℝ E / 2 := ENNReal.one_lt_natCast_div_two_iff.2 hd
  have : Fact ((1 : ℝ≥0∞) ≤ finrank ℝ E / 2) := ⟨hp.le⟩
  have : Fact ((1 : ℝ≥0∞) ≤ finrank ℝ E) := ⟨by exact_mod_cast (by omega : 1 ≤ finrank ℝ E)⟩
  have hexp : (finrank ℝ E : ℝ≥0∞)⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (finrank ℝ E / 2 : ℝ≥0∞)⁻¹ :=
    (ENNReal.HolderTriple.div_two _).inv_add_inv_eq_inv
  exact hB.clm_comp_of_norm_mul_norm_fderiv_le (ENNReal.natCast_ne_top _) hp hexp hT
    (fun x ↦ S.norm_AdMatrixCLM_le (hG x)) hC

/-- **Changing the gauge at infinity by a gauge transformation.** In dimension `d ≥ 3`, let `(O, B)`
be a good representative of `A`, let `O'` be smooth and homogeneous of degree zero, and let
`P : E → G` be smooth and equal to `O' O⁻¹` outside a ball. Then `O'` is a gauge at infinity for a
gauge transform `A' = P·A`. -/
theorem IsGoodRepresentative.exists_isGaugeTransformOn_isGaugeAtInfinity_of_forall_eq
    (h : S.IsGoodRepresentative O B A μ) (hd : 3 ≤ finrank ℝ E)
    (hO' : S.group.IsSmoothHomogeneous O') (hP : ContDiff ℝ ∞ P)
    (hG : ∀ x, P x ∈ ((↑) : Matrix.unitaryGroup n ℂ → Matrix n n ℂ) '' S.group) {a : ℝ}
    (hPO : ∀ x, a ≤ ‖x‖ → P x = O' x * (O x)⁻¹) :
    ∃ A', S.IsGaugeTransformOn ⊤ P A A' μ ∧ S.IsGaugeAtInfinity O' A' μ := by
  have hO := h.isSmoothHomogeneous
  obtain ⟨η, hη, hA⟩ := h.exists_ae_eq
  obtain ⟨r, hr, hηr⟩ := hη.hasCompactSupport_one_sub.exists_pos_le_norm
  have hB := memD1p_AdMatrixCLM_comp hd hP hG (hO'.mul hO.inv) (fun x hx ↦ hPO x hx.le) h.memD1p
  -- The remainder of `P·A` differs from `Ad(P) B` by a compactly supported smooth form `ψ`.
  let ψ : E → E →L[ℝ] S.NormedLieAlgebra := fun x ↦ η x • S.rightLieMaurerCartan O' x -
    S.AdMatrixCLM (P x) ∘L (η x • S.rightLieMaurerCartan O x) - S.rightLieMaurerCartan P x
  have hψ : ContDiff ℝ ∞ ψ :=
    ((hη.contDiff_smul hO'.contDiffOn_rightLieMaurerCartan).sub
      ((contDiff_AdMatrixCLM hP hG).clm_comp
        (hη.contDiff_smul hO.contDiffOn_rightLieMaurerCartan))).sub <|
      contDiffOn_univ.1 (S.contDiffOn_rightLieMaurerCartan hP.contDiffOn isOpen_univ
        (fun x _ ↦ ClosedSubgroup.isUnit_of_mem_image_coe_matrix (hG x)) le_rfl)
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
  have h₂ := S.coe_AdMatrixCLM_apply (hG x) (A x v)
  have hform : ((fun x ↦ S.AdMatrixCLM (P x) ∘L B x) + ψ) x - η x • S.rightLieMaurerCartan O' x =
      S.AdMatrixCLM (P x) ∘L A x - S.rightLieMaurerCartan P x := by
    simp only [ψ, Pi.add_apply, hx, comp_sub]
    abel
  have key : ((S.AdMatrixCLM (P x) (A x v) - S.rightLieMaurerCartan P x v : S.NormedLieAlgebra) :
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
theorem exists_isGaugeTransformOn_isGaugeAtInfinity_of_homotopic (h : S.IsGaugeAtInfinity O A μ)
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
  obtain ⟨A', hA', hOA'⟩ :=
    hB.exists_isGaugeTransformOn_isGaugeAtInfinity_of_forall_eq hd hO' hP hG hPV
  exact ⟨P, A', hP, hG, hA', hOA'⟩

/-- **Prescribing the gauge at infinity up to constants.** In dimension `d ≥ 3`, let `O` be a gauge
at infinity for `A`, and let `O'` be smooth and homogeneous of degree zero with `[O'] = [g] [O] [h]`
for some constants `g, h ∈ G`. Then there is a smooth `P : E → G` such that `O'` is a gauge at
infinity for a gauge transform `A' = P·A`. As in
`IsGaugeAtInfinity.exists_isGaugeTransformOn_isGaugeAtInfinity_of_homotopic`, the potential
changes. -/
theorem exists_isGaugeTransformOn_isGaugeAtInfinity_of_sphereClass_eq
    (h : S.IsGaugeAtInfinity O A μ) (hd : 3 ≤ finrank ℝ E)
    (hO' : S.group.IsSmoothHomogeneous O') {g k : S.group}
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
  obtain ⟨P, A', hP, hG, hA', hOA'⟩ :=
    hgO.exists_isGaugeTransformOn_isGaugeAtInfinity_of_homotopic hd hO' hhom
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
  obtain ⟨P, A', hP, hG, hPA, hOA'⟩ :=
    hO.exists_isGaugeTransformOn_isGaugeAtInfinity_of_homotopic hd hO'
    (HomotopyClassGroup.mk_eq_mk_iff.1 hc.symm)
  have hPloc : S.group.MemWkpLoc 2 (finrank ℝ E / 2) ⊤ P μ :=
    ClosedSubgroup.memWkpLoc_of_contDiffOn (hP.of_le (by simp)).contDiffOn fun x _ ↦ hG x
  exact ⟨A', hOA'.isRoughPotential, hDA.trans ((RoughConnection.isEquivalent_ofPotential_iff hA
    hOA'.isRoughPotential hd).2 ⟨P, hPloc, hPA⟩) hd, hOA'⟩

end TauCeti.CompactMatrixStructureGroup
