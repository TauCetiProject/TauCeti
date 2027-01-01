/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.Normed.Operator.Prod
public import TauCeti.Analysis.Sobolev.Conformal
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.IteratedFDeriv.ContinuousLinearMapInverse
import TauCeti.Analysis.Sobolev.Conformal.Compact
import TauCeti.Analysis.Sobolev.Conformal.JetComparison
import TauCeti.Analysis.Sobolev.Conformal.WeakJet
import TauCeti.Analysis.Sobolev.Strip.Frame
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.AbsolutelyContinuous

/-!
# Changes of frame on Sobolev spaces for a conformal metric

Let `ρ` be a conformal weight on an open set `U` of the plane, and let `Φ z : V → W` be a `C¹`
family of invertible linear maps over `U`. Multiplication by `Φ` acts on the conformal jets
`(√ρ ξ, ∂s ξ, ∂t ξ)` of sections through the coefficient field
`TauCeti.ConformalSobolev.frameJetCoeff`, which involves the derivative of `Φ` in the metric
`ρ (ds² + dt²)`. When `Φ`, its inverse and this derivative are bounded, multiplication by `Φ` is an
isomorphism `W^{1,2}_0(U, V) ≃ W^{1,2}_0(U, W)`
(`TauCeti.ConformalSobolev.exists_frameEquiv`).

This compares first-order operators with different principal parts. If an operator `D'` on sections
of `V` and an operator `D` on sections of `W` satisfy `D ∘ Φ = Φ ∘ D' + C` for a zeroth-order
operator `C` whose coefficients vanish at the ideal boundary of `U`, then `C` is compact by
Rellich's theorem, so `D` is Fredholm when `D'` is, with the same index
(`TauCeti.ConformalSobolev.isFredholm_and_index_eq_of_frame`). For two Cauchy–Riemann operators
`∂s + J ∂t` and `∂s + J' ∂t` a family with `J Φ = Φ J'` matches the principal parts. The theorem
applies to it if moreover `Φ`, `Φ⁻¹` and `ρ^(-1/2) dΦ` are bounded and the remaining coefficients
of `C`, which include `ρ^(-1/2) (∂s Φ + J ∂t Φ)`, tend to zero at the ideal boundary. If `Φ` tends
to a multiple of the identity and `ρ^(-1/2) dΦ` to zero, this holds for operators whose coefficients
approach each other (`TauCeti.ConformalSobolev.tendsto_comp_frameJetCoeff_sub`).

The family `Φ` is only `C¹`, so it does not preserve the `C²` test sections that define `W^{1,2}_0`.
The product of `Φ` with a test section is a `C¹` section of compact support, which lies in
`W^{1,2}_0` by mollification (`TauCeti.ConformalSobolev.IsWeakJet.toLp_mem_W1p_of_isCompact`). This
matters for the linearized operator along a map `u` which is only `C¹`, since its principal part
`J(z, u z)` is then only `C¹`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Appendix C, on real Cauchy–Riemann operators and changes of
  trivialization.

## Provenance

The coefficient field of a change of frame and its composition rule are adapted from the
formalization for the strip and the cylinder in `TauCeti.Analysis.Sobolev.Strip.Frame`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti.ConformalSobolev

variable {V W X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {Φ : ℝ × ℝ → V →L[ℝ] W}

/-! ### The action on jets -/

/-- The coefficient field of multiplication by a family `Φ` of linear maps on conformal jets:
`(a, b, c) ↦ (Φ a, Φ b + ρ^(-1/2) (∂s Φ) a, Φ c + ρ^(-1/2) (∂t Φ) a)`. It sends the jet
`(√ρ ξ, ∂s ξ, ∂t ξ)` of a section `ξ` to the jet of `Φ ξ` wherever `ρ > 0`
(`TauCeti.ConformalSobolev.jet_clm_apply_eq_frameJetCoeff`). -/
def frameJetCoeff (ρ : ℝ × ℝ → ℝ) (Φ : ℝ × ℝ → V →L[ℝ] W) (z : ℝ × ℝ) :
    V × V × V →L[ℝ] W × W × W :=
  (Φ z).prodMap ((Φ z).prodMap (Φ z)) +
    (ContinuousLinearMap.inr ℝ W (W × W)).comp
      ((((√(ρ z))⁻¹ • fderiv ℝ Φ z (1, 0)).prod ((√(ρ z))⁻¹ • fderiv ℝ Φ z (0, 1))).comp
        (ContinuousLinearMap.fst ℝ V (V × V)))

/-- The components of `frameJetCoeff ρ Φ z x`. -/
@[simp]
theorem frameJetCoeff_apply (ρ : ℝ × ℝ → ℝ) (Φ : ℝ × ℝ → V →L[ℝ] W) (z : ℝ × ℝ)
    (x : V × V × V) :
    frameJetCoeff ρ Φ z x = (Φ z x.1, Φ z x.2.1 + (√(ρ z))⁻¹ • fderiv ℝ Φ z (1, 0) x.1,
      Φ z x.2.2 + (√(ρ z))⁻¹ • fderiv ℝ Φ z (0, 1) x.1) := by
  obtain ⟨a, b, c⟩ := x
  simp [frameJetCoeff]

/-- **The jet of a section read in a frame.** Where `ρ > 0`, the conformal jet of `w ↦ Φ w (ξ w)` is
the coefficient field of `Φ` applied to the jet of `ξ`. -/
theorem jet_clm_apply_eq_frameJetCoeff {ξ : ℝ × ℝ → V} {z : ℝ × ℝ} (hΦ : DifferentiableAt ℝ Φ z)
    (hξ : DifferentiableAt ℝ ξ z) (hρ : 0 < ρ z) :
    jet ρ (fun w ↦ Φ w (ξ w)) z = frameJetCoeff ρ Φ z (jet ρ ξ z) := by
  have hs : √(ρ z) ≠ 0 := (Real.sqrt_pos.2 hρ).ne'
  simp [jet_apply, fderiv_clm_apply hΦ hξ, smul_smul, inv_mul_cancel₀ hs]

/-- Multiplication by `Φ` and then by `Ψ` is multiplication by the pointwise composite `Ψ Φ`. -/
theorem frameJetCoeff_comp_frameJetCoeff {Ψ : ℝ × ℝ → W →L[ℝ] X} {z : ℝ × ℝ}
    (hΨ : DifferentiableAt ℝ Ψ z) (hΦ : DifferentiableAt ℝ Φ z) :
    (frameJetCoeff ρ Ψ z).comp (frameJetCoeff ρ Φ z) =
      frameJetCoeff ρ (fun w ↦ (Ψ w).comp (Φ w)) z := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, frameJetCoeff_apply, fderiv_clm_comp hΨ hΦ,
    add_apply, ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply, map_add, map_smul,
    smul_add, Prod.mk.injEq, true_and]
  constructor <;> abel

/-- Multiplication by the constant identity frame is the identity. -/
@[simp]
theorem frameJetCoeff_const_id (z : ℝ × ℝ) :
    frameJetCoeff ρ (fun _ ↦ ContinuousLinearMap.id ℝ V) z =
      ContinuousLinearMap.id ℝ (V × V × V) := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  simp

/-- The coefficient field of multiplication by `Φ` at a point only depends on the germ of `Φ`. -/
theorem frameJetCoeff_congr_of_eventuallyEq {Φ' : ℝ × ℝ → V →L[ℝ] W} {z : ℝ × ℝ}
    (h : Φ =ᶠ[nhds z] Φ') : frameJetCoeff ρ Φ z = frameJetCoeff ρ Φ' z := by
  rw [frameJetCoeff, frameJetCoeff, h.fderiv_eq, h.eq_of_nhds]

/-- The coefficient field of multiplication by `Φ` has norm at most `‖Φ z‖` plus the norm of the
derivative of `Φ` in the metric. -/
theorem norm_frameJetCoeff_le (ρ : ℝ × ℝ → ℝ) (Φ : ℝ × ℝ → V →L[ℝ] W) (z : ℝ × ℝ) :
    ‖frameJetCoeff ρ Φ z‖ ≤ ‖Φ z‖ + (√(ρ z))⁻¹ * ‖fderiv ℝ Φ z‖ := by
  -- At `z` it is the coefficient field, for the flat metric, of the affine family with value `Φ z`
  -- and derivative `ρ^(-1/2) dΦ z`.
  let Θ : ℝ × ℝ → V →L[ℝ] W := fun w ↦ Φ z + ((√(ρ z))⁻¹ • fderiv ℝ Φ z) (w - z)
  have hΘ : Θ z = Φ z := by simp [Θ]
  have hdΘ : fderiv ℝ Θ z = (√(ρ z))⁻¹ • fderiv ℝ Φ z :=
    ((((√(ρ z))⁻¹ • fderiv ℝ Φ z).hasFDerivAt.comp z
      ((hasFDerivAt_id z).sub_const z)).const_add (Φ z)).fderiv
  have h : frameJetCoeff ρ Φ z = StripSobolev.frameJetCoeff Θ z :=
    ContinuousLinearMap.ext fun x ↦ by simp [hΘ, hdΘ]
  rw [h]
  refine (StripSobolev.norm_frameJetCoeff_le Θ z).trans ?_
  rw [hΘ, hdΘ]
  refine add_le_add_right
    ((ContinuousLinearMap.opNorm_smul_le (√(ρ z))⁻¹ (fderiv ℝ Φ z)).trans_eq ?_) _
  rw [norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- **Coefficient fields in a frame asymptotic to a multiple of the identity.** If two bounded
coefficient fields `M` and `M'` approach each other along a filter, and `Φ` tends to `c • id` with
derivative tending to zero in the metric, then `M ∘ Φ - Φ ∘ M'` tends to zero. Along the filter of
the ideal boundary this is the decay hypothesis of
`TauCeti.ConformalSobolev.isFredholm_and_index_eq_of_frame`. -/
theorem tendsto_comp_frameJetCoeff_sub {l : Filter (ℝ × ℝ)} {M M' : ℝ × ℝ → V × V × V →L[ℝ] V}
    {Φ : ℝ × ℝ → V →L[ℝ] V} {c C : ℝ} (hM' : ∀ᶠ z in l, ‖M' z‖ ≤ C)
    (hM : Tendsto (fun z ↦ M z - M' z) l (𝓝 0))
    (hΦ : Tendsto Φ l (𝓝 (c • ContinuousLinearMap.id ℝ V)))
    (hdΦ : Tendsto (fun z ↦ (√(ρ z))⁻¹ * ‖fderiv ℝ Φ z‖) l (𝓝 0)) :
    Tendsto (fun z ↦ (M z).comp (frameJetCoeff ρ Φ z) - (Φ z).comp (M' z)) l (𝓝 0) := by
  -- Write `Φ = c + Ψ`. The coefficient field of `Ψ` tends to zero.
  set Ψ : ℝ × ℝ → V →L[ℝ] V := fun z ↦ Φ z - c • ContinuousLinearMap.id ℝ V
  set N := frameJetCoeff ρ Ψ
  have hΨ : Tendsto Ψ l (𝓝 0) := by
    simpa [Ψ] using hΦ.sub_const (c • ContinuousLinearMap.id ℝ V)
  have hdΨ (z : ℝ × ℝ) : fderiv ℝ Ψ z = fderiv ℝ Φ z := fderiv_sub_const _
  have hN : Tendsto N l (𝓝 0) :=
    squeeze_zero_norm (fun z ↦ (norm_frameJetCoeff_le ρ Ψ z).trans_eq (by rw [hdΨ]))
      (by simpa using hΨ.norm.add hdΦ)
  have hΦN (z : ℝ × ℝ) : frameJetCoeff ρ Φ z =
      N z + c • ContinuousLinearMap.id ℝ (V × V × V) := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [N, frameJetCoeff_apply, hdΨ, Ψ, sub_apply, add_apply,
      smul_apply, ContinuousLinearMap.id_apply]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] <;> module
  have hsplit (z : ℝ × ℝ) : (M z).comp (frameJetCoeff ρ Φ z) - (Φ z).comp (M' z) =
      (M z - M' z).comp (N z) + c • (M z - M' z) + (M' z).comp (N z) - (Ψ z).comp (M' z) := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    rw [hΦN]
    simp only [Ψ, sub_apply, add_apply, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul]
    module
  refine squeeze_zero_norm' (a := fun z ↦ ‖M z - M' z‖ * ‖N z‖ + ‖c‖ * ‖M z - M' z‖ +
    C * ‖N z‖ + ‖Ψ z‖ * C) (hM'.mono fun z hz ↦ ?_) ?_
  · rw [hsplit]
    refine (norm_sub_le _ _).trans (add_le_add (norm_add₃_le.trans (add_le_add (add_le_add
      (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_smul_le _ _)) ?_)) ?_)
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
  · simpa using (((hM.norm.mul hN.norm).add (hM.norm.const_mul ‖c‖)).add
      (hN.norm.const_mul C)).add (hΨ.norm.mul_const C)

/-- The coefficient field of multiplication by a `C¹` family with `‖Φ‖ ≤ B` and `‖dΦ‖ ≤ B' √ρ` on
`U` is essentially bounded on `U`. -/
theorem memLp_frameJetCoeff (hρ : IsWeight U ρ) (hΦ : ContDiffOn ℝ 1 Φ U) {B B' : ℝ}
    (hΦB : ∀ z ∈ U, ‖Φ z‖ ≤ B) (hdΦB : ∀ z ∈ U, ‖fderiv ℝ Φ z‖ ≤ B' * √(ρ z)) :
    MemLp (frameJetCoeff ρ Φ) ∞ (volume.restrict U) := by
  have hs : ContinuousOn (fun z ↦ (√(ρ z))⁻¹) U :=
    hρ.continuousOn.sqrt.inv₀ fun z hz ↦ (Real.sqrt_pos.2 (hρ.pos z hz)).ne'
  have hd := hΦ.continuousOn_fderiv_of_isOpen hρ.isOpen le_rfl
  have hde (e : ℝ × ℝ) : ContinuousOn (fun z ↦ (√(ρ z))⁻¹ • fderiv ℝ Φ z e) U :=
    hs.smul (hd.clm_apply continuousOn_const)
  have hprod : ContinuousOn (fun z ↦ ((√(ρ z))⁻¹ • fderiv ℝ Φ z (1, 0)).prod
      ((√(ρ z))⁻¹ • fderiv ℝ Φ z (0, 1))) U :=
    (ContinuousLinearMap.prodL ℝ).continuous.comp_continuousOn ((hde _).prodMk (hde _))
  have hc : ContinuousOn (frameJetCoeff ρ Φ) U :=
    (hΦ.continuousOn.prod_mapL ℝ (hΦ.continuousOn.prod_mapL ℝ hΦ.continuousOn)).add
      (continuousOn_const.clm_comp (hprod.clm_comp continuousOn_const))
  refine memLp_top_of_bound (hc.aestronglyMeasurable hρ.isOpen.measurableSet) (B + B') ?_
  filter_upwards [ae_restrict_mem hρ.isOpen.measurableSet] with z hz
  refine (norm_frameJetCoeff_le ρ Φ z).trans (add_le_add (hΦB z hz) ?_)
  rw [inv_mul_le_iff₀ (Real.sqrt_pos.2 (hρ.pos z hz)), mul_comm]
  exact hdΦB z hz

/-! ### The action on `W^{1,2}_0` -/

/-- **A section read in a `C¹` frame lies in `W^{1,2}_0`.** For a `C¹` family `Φ` on `U`, bounded
together with its derivative in the metric, and a test section `ξ`, the jet obtained by applying the
coefficient field of `Φ` to the jet of `ξ` lies in `W^{1,2}_0(U, W)`. The product `Φ ξ` is only
`C¹`, so it is a limit of test sections by mollification. -/
private theorem jetOperator_frameJetCoeff_mem_H1_of_testSection [CompleteSpace W]
    (hρ : IsWeight U ρ) (hΦ : ContDiffOn ℝ 1 Φ U) {B B' : ℝ}
    (hΦB : ∀ z ∈ U, ‖Φ z‖ ≤ B) (hdΦB : ∀ z ∈ U, ‖fderiv ℝ Φ z‖ ≤ B' * √(ρ z))
    {ξ : ℝ × ℝ → V} (hξ : ξ ∈ testSection V U) {f : Lp (V × V × V) 2 (volume.restrict U)}
    (hf : f =ᵐ[volume.restrict U] jet ρ ξ) :
    jetOperator 2 (volume.restrict U) (frameJetCoeff ρ Φ) f ∈ H1 W U ρ := by
  have hN := memLp_frameJetCoeff hρ hΦ hΦB hdΦB
  have hξ₂ := (mem_testSection_iff.1 hξ).1
  have hU := hρ.isOpen.measurableSet
  have hsupp : tsupport (fun w ↦ Φ w (ξ w)) ⊆ tsupport ξ :=
    closure_mono fun z hz h ↦ hz (by simp [show ξ z = 0 from h])
  have hη : ContDiffOn ℝ 1 (fun w ↦ Φ w (ξ w)) U :=
    hΦ.clm_apply (hξ₂.of_le one_le_two).contDiffOn
  have hjet (z : ℝ × ℝ) (hz : z ∈ U) :
      jet ρ (fun w ↦ Φ w (ξ w)) z = frameJetCoeff ρ Φ z (jet ρ ξ z) :=
    jet_clm_apply_eq_frameJetCoeff
      ((hΦ.contDiffAt (hρ.isOpen.mem_nhds hz)).differentiableAt one_ne_zero)
      (hξ₂.differentiable two_ne_zero z) (hρ.pos z hz)
  have hoL : MemLp (orthonormalJet ρ fun w ↦ Φ w (ξ w)) 2 (areaMeasure U ρ) := by
    have hN' : MemLp (frameJetCoeff ρ Φ) ∞ (areaMeasure U ρ) :=
      hN.mono_ac_top areaMeasure_absolutelyContinuous
    have happ : MemLp (fun z ↦ frameJetCoeff ρ Φ z (orthonormalJet ρ ξ z)) 2 (areaMeasure U ρ) := by
      exact (ContinuousLinearMap.id ℝ (V × V × V →L[ℝ] W × W × W)).memLp_of_bilin 2 hN'
        (memLp_orthonormalJet hρ hξ 2)
    refine (memLp_congr_ae ?_).1 happ
    filter_upwards [ae_areaMeasure_mem hU] with z hz
    rw [orthonormalJet_eq_inv_sqrt_smul_jet (hρ.pos z hz),
      orthonormalJet_eq_inv_sqrt_smul_jet (hρ.pos z hz), map_smul, hjet z hz]
  have hmem := toLp_jet_mem_H1_of_toLp_orthonormalJet_mem_W1p hρ hoL
    ((isWeakJet_orthonormalJet hρ hη).toLp_mem_W1p_of_isCompact hρ (by norm_num) hoL
      (mem_testSection_iff.1 hξ).2.1.isCompact (mem_testSection_iff.1 hξ).2.2
      fun z hz ↦ orthonormalJet_eq_zero_of_notMem_tsupport fun h ↦ hz (hsupp h))
  refine (congrArg (· ∈ H1 W U ρ) (Lp.ext ?_)).mpr hmem
  filter_upwards [coeFn_jetOperator hN f, hf, MemLp.coeFn_toLp
    (memLp_jet_of_memLp_orthonormalJet hρ hoL), ae_restrict_mem hU] with z h₁ h₂ h₃ hz
  rw [h₁, h₂, h₃, hjet z hz]

/-- **Changes of frame preserve `W^{1,2}_0`.** For a `C¹` family `Φ` on `U`, bounded together with
its derivative in the metric, the operator of the coefficient field of `Φ` maps `H1 V U ρ` into
`H1 W U ρ`. -/
theorem jetOperator_frameJetCoeff_mem_H1 [CompleteSpace W] (hρ : IsWeight U ρ)
    (hΦ : ContDiffOn ℝ 1 Φ U) {B B' : ℝ}
    (hΦB : ∀ z ∈ U, ‖Φ z‖ ≤ B) (hdΦB : ∀ z ∈ U, ‖fderiv ℝ Φ z‖ ≤ B' * √(ρ z))
    {f : Lp (V × V × V) 2 (volume.restrict U)} (hf : f ∈ H1 V U ρ) :
    jetOperator 2 (volume.restrict U) (frameJetCoeff ρ Φ) f ∈ H1 W U ρ := by
  refine H1_subset_of_isClosed (S := jetOperator 2 (volume.restrict U) (frameJetCoeff ρ Φ) ⁻¹'
      (H1 W U ρ : Set (Lp (W × W × W) 2 (volume.restrict U))))
    (isClosed_H1.preimage (jetOperator 2 _ _).continuous) (fun g hg ↦ ?_) hf
  obtain ⟨ξ, hξ, hg⟩ := mem_jetSubmodule_iff.1 hg
  exact jetOperator_frameJetCoeff_mem_H1_of_testSection hρ hΦ hΦB hdΦB hξ hg

/-- Multiplication by a `C¹` family and then by its pointwise inverse is the identity of
`L²` jets. -/
private theorem jetOperator_frameJetCoeff_comp_eq_id {Ψ : ℝ × ℝ → W →L[ℝ] V} (hρ : IsWeight U ρ)
    (hΦ : ContDiffOn ℝ 1 Φ U) (hΨ : ContDiffOn ℝ 1 Ψ U)
    (hN : MemLp (frameJetCoeff ρ Φ) ∞ (volume.restrict U))
    (hN' : MemLp (frameJetCoeff ρ Ψ) ∞ (volume.restrict U))
    (h : ∀ z ∈ U, (Ψ z).comp (Φ z) = ContinuousLinearMap.id ℝ V)
    (f : Lp (V × V × V) 2 (volume.restrict U)) :
    jetOperator 2 (volume.restrict U) (frameJetCoeff ρ Ψ)
      (jetOperator 2 (volume.restrict U) (frameJetCoeff ρ Φ) f) = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_jetOperator hN' (jetOperator 2 _ (frameJetCoeff ρ Φ) f),
    coeFn_jetOperator hN f, ae_restrict_mem hρ.isOpen.measurableSet] with z h₁ h₂ hz
  rw [h₁, h₂, ← ContinuousLinearMap.comp_apply, frameJetCoeff_comp_frameJetCoeff
      ((hΨ.contDiffAt (hρ.isOpen.mem_nhds hz)).differentiableAt one_ne_zero)
      ((hΦ.contDiffAt (hρ.isOpen.mem_nhds hz)).differentiableAt one_ne_zero),
    frameJetCoeff_congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hρ.isOpen.mem_nhds hz) h),
    frameJetCoeff_const_id, ContinuousLinearMap.id_apply]

/-- **Reading sections in a `C¹` frame is an isomorphism of Sobolev spaces.** Let `Φ` be a `C¹`
family of invertible linear maps on `U` such that `Φ`, its pointwise inverse, and its derivative in
the metric `ρ (ds² + dt²)` are bounded. Then multiplication by `Φ` is an isomorphism
`W^{1,2}_0(U, V) ≃ W^{1,2}_0(U, W)`, which on jets is the operator of the coefficient field of `Φ`
(`TauCeti.ConformalSobolev.frameJetCoeff`). -/
theorem exists_frameEquiv [CompleteSpace V] [CompleteSpace W] (hρ : IsWeight U ρ)
    (hΦ : ContDiffOn ℝ 1 Φ U) (hΦi : ∀ z ∈ U, (Φ z).IsInvertible)
    {B B' D : ℝ} (hΦB : ∀ z ∈ U, ‖Φ z‖ ≤ B) (hdΦB : ∀ z ∈ U, ‖fderiv ℝ Φ z‖ ≤ B' * √(ρ z))
    (hΨB : ∀ z ∈ U, ‖(Φ z).inverse‖ ≤ D) :
    ∃ e : H1 V U ρ ≃L[ℝ] H1 W U ρ, ∀ x, (e x : Lp (W × W × W) 2 (volume.restrict U)) =
      jetOperator 2 (volume.restrict U) (frameJetCoeff ρ Φ) x := by
  have hΨ : ContDiffOn ℝ 1 (fun z ↦ (Φ z).inverse) U := hΦ.clm_inverse hΦi
  have hdΨB (z : ℝ × ℝ) (hz : z ∈ U) :
      ‖fderiv ℝ (fun w ↦ (Φ w).inverse) z‖ ≤ D * B' * D * √(ρ z) := by
    have hD : 0 ≤ D := (norm_nonneg _).trans (hΨB z hz)
    have hB : 0 ≤ B' * √(ρ z) := (norm_nonneg (fderiv ℝ Φ z)).trans (hdΦB z hz)
    refine (((hΦ.contDiffAt (hρ.isOpen.mem_nhds hz)).differentiableAt
      one_ne_zero).norm_fderiv_clm_inverse_le (hΦi z hz)).trans ?_
    calc _ ≤ D * (B' * √(ρ z)) * D := by
          gcongr
          exacts [hΨB z hz, hdΦB z hz, hΨB z hz]
      _ = D * B' * D * √(ρ z) := by ring
  have hN := memLp_frameJetCoeff hρ hΦ hΦB hdΦB
  have hN' := memLp_frameJetCoeff hρ hΨ hΨB hdΨB
  refine ⟨ContinuousLinearEquiv.ofContinuousLinearMap
    (((jetOperator 2 _ (frameJetCoeff ρ Φ)).comp (H1 V U ρ).subtypeL).codRestrict (H1 W U ρ)
      fun x ↦ jetOperator_frameJetCoeff_mem_H1 hρ hΦ hΦB hdΦB x.property)
    (((jetOperator 2 _ (frameJetCoeff ρ fun z ↦ (Φ z).inverse)).comp
      (H1 W U ρ).subtypeL).codRestrict (H1 V U ρ)
      fun x ↦ jetOperator_frameJetCoeff_mem_H1 hρ hΨ hΨB hdΨB x.property)
    (ContinuousLinearMap.ext fun x ↦ Subtype.ext ?_)
    (ContinuousLinearMap.ext fun x ↦ Subtype.ext ?_), fun x ↦ rfl⟩
  · exact jetOperator_frameJetCoeff_comp_eq_id hρ hΨ hΦ hN' hN
      (fun z hz ↦ (hΦi z hz).self_comp_inverse) _
  · exact jetOperator_frameJetCoeff_comp_eq_id hρ hΦ hΨ hN hN'
      (fun z hz ↦ (hΦi z hz).inverse_comp_self) _

/-! ### First-order operators in a frame -/

/-- **The Fredholm property and the index are carried by a change of frame.** Let `Φ` be a `C¹`
family of invertible linear maps `V → W` on `U` which is bounded together with its inverse and its
derivative in the metric. Let `M` and `M'` be essentially bounded coefficient fields
on conformal jets of sections of `W` and of `V`, whose principal parts correspond under `Φ`, and
suppose that `M ∘ Φ - Φ ∘ M'` tends to zero at the ideal boundary of `U`: for every `ε > 0` it has
norm at most `ε` off some compact subset of `U`. If the operator of `M'` is Fredholm from
`W^{1,2}_0(U, V)` to `L²(U, V)`, then the operator of `M` is Fredholm from `W^{1,2}_0(U, W)` to
`L²(U, W)`, with the same index. -/
theorem isFredholm_and_index_eq_of_frame [FiniteDimensional ℝ V] [CompleteSpace W]
    (hρ : IsWeight U ρ) (hΦ : ContDiffOn ℝ 1 Φ U) (hΦi : ∀ z ∈ U, (Φ z).IsInvertible)
    {B B' D : ℝ} (hΦB : ∀ z ∈ U, ‖Φ z‖ ≤ B) (hdΦB : ∀ z ∈ U, ‖fderiv ℝ Φ z‖ ≤ B' * √(ρ z))
    (hΨB : ∀ z ∈ U, ‖(Φ z).inverse‖ ≤ D)
    {M : ℝ × ℝ → W × W × W →L[ℝ] W} {M' : ℝ × ℝ → V × V × V →L[ℝ] V}
    (hM : MemLp M ∞ (volume.restrict U)) (hM' : MemLp M' ∞ (volume.restrict U))
    (hval : ∀ z ∈ U, ∀ a b : V, M z (0, Φ z a, Φ z b) = Φ z (M' z (0, a, b)))
    (hlim : ∀ ε > 0, ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ z ∈ U, z ∉ K →
      ‖(M z).comp (frameJetCoeff ρ Φ z) - (Φ z).comp (M' z)‖ ≤ ε)
    (hF : ((jetOperator 2 (volume.restrict U) M').comp (H1 V U ρ).subtypeL).IsFredholm) :
    ((jetOperator 2 (volume.restrict U) M).comp (H1 W U ρ).subtypeL).IsFredholm ∧
      ((jetOperator 2 (volume.restrict U) M).comp (H1 W U ρ).subtypeL).index =
        ((jetOperator 2 (volume.restrict U) M').comp (H1 V U ρ).subtypeL).index := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have hU := ae_restrict_mem (μ := volume) hρ.isOpen.measurableSet
  have hN := memLp_frameJetCoeff hρ hΦ hΦB hdΦB
  obtain ⟨e, he⟩ := exists_frameEquiv hρ hΦ hΦi hΦB hdΦB hΨB
  have hΦb : MemLp Φ ∞ (volume.restrict U) :=
    memLp_top_of_bound (hΦ.continuousOn.aestronglyMeasurable hρ.isOpen.measurableSet) B
      (hU.mono hΦB)
  have hΨb : MemLp (fun z ↦ (Φ z).inverse) ∞ (volume.restrict U) :=
    memLp_top_of_bound ((hΦ.clm_inverse hΦi).continuousOn.aestronglyMeasurable
      hρ.isOpen.measurableSet) D (hU.mono hΨB)
  obtain ⟨e', he'⟩ := Lp.isInvertible_operatorMultiplication_of_comp_eq_id (p := 2) hΦb hΨb
    (hU.mono fun z hz ↦ (hΦi z hz).inverse_comp_self)
    (hU.mono fun z hz ↦ (hΦi z hz).self_comp_inverse)
  -- `D ∘ Φ` is the operator of `M ∘ Φ`, and `Φ ∘ D'` that of `Φ ∘ M'`.
  have hleft : ((jetOperator 2 (volume.restrict U) fun z ↦ (M z).comp (frameJetCoeff ρ Φ z)).comp
      (H1 V U ρ).subtypeL) = ((jetOperator 2 (volume.restrict U) M).comp
        (H1 W U ρ).subtypeL).comp (e : H1 V U ρ →L[ℝ] H1 W U ρ) := by
    ext1 x
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      ContinuousLinearEquiv.coe_coe, he, ← jetOperator_comp_jetOperator hM hN]
  have hright : ((jetOperator 2 (volume.restrict U) fun z ↦ (Φ z).comp (M' z)).comp
      (H1 V U ρ).subtypeL) = (e' : Lp V 2 (volume.restrict U) →L[ℝ] Lp W 2 (volume.restrict U)).comp
        ((jetOperator 2 (volume.restrict U) M').comp (H1 V U ρ).subtypeL) := by
    rw [he', ← ContinuousLinearMap.comp_assoc,
      jetOperator_comp_eq_operatorMultiplication_comp hΦb hM']
  have hG : ((jetOperator 2 (volume.restrict U) fun z ↦ (Φ z).comp (M' z)).comp
      (H1 V U ρ).subtypeL).IsFredholm := by
    rwa [hright, ContinuousLinearMap.isFredholm_equiv_comp]
  obtain ⟨h₁, h₂⟩ := isFredholm_and_index_eq_of_tendsto_zero hρ (hΦb.clm_comp ∞ hM')
    (hM.clm_comp ∞ hN) (hU.mono fun z hz a b ↦ by simp [hval z hz])
    (fun ε hε ↦ (hlim ε hε).imp fun K ⟨hK, hKU, h⟩ ↦ ⟨hK, hKU, hU.mono fun z hz hzK ↦ by
      rw [norm_sub_rev]
      exact h z hz hzK⟩) hG
  rw [hleft, ContinuousLinearMap.isFredholm_comp_equiv] at h₁
  rw [hleft, hright, ContinuousLinearMap.index_comp_equiv,
    ContinuousLinearMap.index_equiv_comp] at h₂
  exact ⟨h₁, h₂⟩

end TauCeti.ConformalSobolev
