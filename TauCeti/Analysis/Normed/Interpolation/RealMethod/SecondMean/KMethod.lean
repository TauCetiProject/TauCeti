/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Basic
import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.ExponentialPartition
import TauCeti.MeasureTheory.Integral.Hardy

/-!
# The diagonal second mean is equivalent to the `K`-method norm

Let `(X₀, X₁)` be a compatible couple of Banach spaces in a T₁ ambient space, `0 < θ < 1` and
`1 ≤ p ≤ ∞`. For the common exponent `p` at both endpoints, the Lions–Peetre second mean and the
`K`-method norm of `(X₀, X₁)_{θ,p}` are equivalent:

`‖x‖_{θ,p} ≤ (θ⁻¹ + (1 - θ)⁻¹) secondMean θ p p x`
(`TauCeti.CompatibleCouple.kMethodENorm_le_mul_secondMean`), while
`secondMean θ p p x ≤ (1 + e) ‖x‖_{θ,p}` is
`TauCeti.CompatibleCouple.secondMean_le_one_add_exp_one_mul_kMethodENorm`. Consequently the
elements of finite diagonal second mean are exactly those of `(X₀, X₁)_{θ,p}`
(`TauCeti.CompatibleCouple.secondMeanDomain_eq_kMethod`), and the identity of the sum space is a
continuous linear isomorphism between the second mean space and the real interpolation space
(`TauCeti.CompatibleCouple.MeanSpace.equivKMethodSpace`).

The new inequality comes from splitting a mean representation `x = ∫₀^∞ u(s) ds / s` at `s = t`.
The part over `(0, t]` lies in `X₀` and the part over `(t, ∞)` lies in `X₁`, so

`K(t, x) ≤ ∫_{(0, t]} ‖u(s)‖_{X₀} ds / s + t ∫_{(t, ∞)} ‖u(s)‖_{X₁} ds / s`

(`TauCeti.CompatibleCouple.ofReal_kFunctional_le_of_isMeanRepresentation`). Multiplying by
`t ^ (-θ)`, the prefix and tail Hardy inequalities on `L^p(dt / t)`
(`TauCeti.eLpNorm_rpow_neg_mul_setLIntegral_Ioc_multHaar_le`,
`TauCeti.eLpNorm_rpow_mul_setLIntegral_Ici_multHaar_le`) bound the two terms by `θ⁻¹` and
`(1 - θ)⁻¹` times the two weighted norms of `u`
(`TauCeti.CompatibleCouple.kMethodENorm_le_of_isMeanRepresentation`).

## References

* J.-L. Lions and J. Peetre, *Sur une classe d'espaces d'interpolation*, Publ. Math. IHÉS 19
  (1964), Chapter I.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Appendix C.3 (Theorem C.3.14).
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.CompatibleCouple

variable {𝕜 X₀ X₁ V : Type*} [NormedField 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
  {C : CompatibleCouple 𝕜 X₀ X₁ V} {θ : ℝ} {p : ℝ≥0∞} {u : ℝ → C.inter}

/-- On `(0, ∞)`, the first weighted norm is the `L^p(dt / t)` norm of the extended nonnegative
function `t ↦ t ^ (-θ) ‖u(t)‖_{X₀}`, the form taken by the Hardy inequalities. -/
private theorem eLpNorm_ofReal_rpow_mul_eNorm_interFst (hu : AEStronglyMeasurable u multHaar) :
    eLpNorm (fun s ↦ ENNReal.ofReal (s ^ (-θ)) * ‖C.interFst (u s)‖ₑ) p multHaar =
      C.meanENormFst θ p u := by
  rw [meanENormFst_def, ← eLpNorm_eNorm _ (aestronglyMeasurable_rpow_mul_norm_interFst hu _)]
  refine eLpNorm_congr_ae (ae_pos_multHaar.mono fun s hs ↦ ?_)
  simp only [eNorm_mul, Real.eNorm_of_nonneg (Real.rpow_nonneg hs.le _), eNorm_norm]

/-- On `(0, ∞)`, the second weighted norm is the `L^p(dt / t)` norm of the extended nonnegative
function `t ↦ t ^ (1 - θ) ‖u(t)‖_{X₁}`, the form taken by the Hardy inequalities. -/
private theorem eLpNorm_ofReal_rpow_mul_eNorm_interSnd (hu : AEStronglyMeasurable u multHaar) :
    eLpNorm (fun s ↦ ENNReal.ofReal (s ^ (1 - θ)) * ‖C.interSnd (u s)‖ₑ) p multHaar =
      C.meanENormSnd θ p u := by
  rw [meanENormSnd_def, ← eLpNorm_eNorm _ (aestronglyMeasurable_rpow_mul_norm_interSnd hu _)]
  refine eLpNorm_congr_ae (ae_pos_multHaar.mono fun s hs ↦ ?_)
  simp only [eNorm_mul, Real.eNorm_of_nonneg (Real.rpow_nonneg hs.le _), eNorm_norm]

variable [NormedAlgebra ℝ 𝕜] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀] [NormedSpace ℝ X₁]
  [IsScalarTower ℝ 𝕜 X₁] [CompleteSpace X₀] [CompleteSpace X₁] [ContinuousAdd V] [T1Space V]
  {x : C.SumSpace}

/-- **Splitting a mean representation.** If `u` represents `x`, then for `t > 0`
`K(t, x) ≤ ∫_{(0, t]} ‖u(s)‖_{X₀} ds / s + t ∫_{(t, ∞)} ‖u(s)‖_{X₁} ds / s`: when both integrals
are finite, the integrals of `u` over `(0, t]` in `X₀` and over `(t, ∞)` in `X₁` decompose `x`. -/
theorem ofReal_kFunctional_le_of_isMeanRepresentation (hu : C.IsMeanRepresentation u x)
    {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (C.kFunctional t x) ≤
      (∫⁻ s in Ioc 0 t, ‖C.interFst (u s)‖ₑ ∂multHaar) +
        ENNReal.ofReal t * ∫⁻ s in Ioi t, ‖C.interSnd (u s)‖ₑ ∂multHaar := by
  rcases eq_or_ne (∫⁻ s in Ioc 0 t, ‖C.interFst (u s)‖ₑ ∂multHaar) ⊤ with h₀ | h₀
  · rw [h₀, top_add]
    exact le_top
  rcases eq_or_ne (∫⁻ s in Ioi t, ‖C.interSnd (u s)‖ₑ ∂multHaar) ⊤ with h₁ | h₁
  · rw [h₁, ENNReal.mul_top (ENNReal.ofReal_pos.2 ht).ne', add_top]
    exact le_top
  have hi₀ : IntegrableOn (fun s ↦ C.interFst (u s)) (Ioc 0 t) multHaar :=
    ⟨(C.interFst.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable).restrict,
      lt_top_iff_ne_top.2 h₀⟩
  have hi₁ : IntegrableOn (fun s ↦ C.interSnd (u s)) (Ioi t) multHaar :=
    ⟨(C.interSnd.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable).restrict,
      lt_top_iff_ne_top.2 h₁⟩
  -- the two partial integrals add up to `x` in the sum space
  have hsplit : C.fstToSum (∫ s in Ioc 0 t, C.interFst (u s) ∂multHaar) +
      C.sndToSum (∫ s in Ioi t, C.interSnd (u s) ∂multHaar) = x := by
    have e₀ : C.fstToSum (∫ s in Ioc 0 t, C.interFst (u s) ∂multHaar) =
        ∫ s in Ioc 0 t, C.fstToSum (C.interFst (u s)) ∂multHaar :=
      ((C.fstToSum.restrictScalars ℝ).integral_comp_comm hi₀).symm
    have e₁ : C.sndToSum (∫ s in Ioi t, C.interSnd (u s) ∂multHaar) =
        ∫ s in Ioi t, C.fstToSum (C.interFst (u s)) ∂multHaar := by
      simp only [fstToSum_interFst]
      exact ((C.sndToSum.restrictScalars ℝ).integral_comp_comm hi₁).symm
    rw [e₀, e₁, ← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      hu.integrable.integrableOn hu.integrable.integrableOn, Ioc_union_Ioi_eq_Ioi ht.le,
      multHaar_restrict_Ioi_of_nonpos le_rfl, hu.integral_eq]
  calc ENNReal.ofReal (C.kFunctional t x)
      ≤ ENNReal.ofReal (‖∫ s in Ioc 0 t, C.interFst (u s) ∂multHaar‖ +
          t * ‖∫ s in Ioi t, C.interSnd (u s) ∂multHaar‖) :=
        ENNReal.ofReal_le_ofReal (kFunctional_le ht.le hsplit)
    _ = ‖∫ s in Ioc 0 t, C.interFst (u s) ∂multHaar‖ₑ +
          ENNReal.ofReal t * ‖∫ s in Ioi t, C.interSnd (u s) ∂multHaar‖ₑ := by
        rw [ENNReal.ofReal_add (norm_nonneg _) (by positivity), ENNReal.ofReal_mul ht.le,
          ofReal_norm, ofReal_norm]
    _ ≤ _ := by
        gcongr <;> exact eNorm_integral_le_lintegral_eNorm _

/-- **The `K`-method norm is controlled by any mean representation.** For `0 < θ < 1` and
`1 ≤ p ≤ ∞`, if `u` represents `x`, then
`‖x‖_{θ,p} ≤ θ⁻¹ ‖t ^ (-θ) u‖_{L^p(dt / t; X₀)} + (1 - θ)⁻¹ ‖t ^ (1 - θ) u‖_{L^p(dt / t; X₁)}`. -/
theorem kMethodENorm_le_of_isMeanRepresentation (hθ : θ ∈ Ioo 0 1) (hp : 1 ≤ p)
    (hu : C.IsMeanRepresentation u x) :
    C.kMethodENorm θ p x ≤ ENNReal.ofReal θ⁻¹ * C.meanENormFst θ p u +
      ENNReal.ofReal (1 - θ)⁻¹ * C.meanENormSnd θ p u := by
  set ψ₀ : ℝ → ℝ≥0∞ := fun s ↦ ‖C.interFst (u s)‖ₑ
  set ψ₁ : ℝ → ℝ≥0∞ := fun s ↦ ‖C.interSnd (u s)‖ₑ
  set G₀ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ (-θ)) * ∫⁻ s in Ioc 0 t, ψ₀ s ∂multHaar
  set G₁ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ (1 - θ)) * ∫⁻ s in Ici t, ψ₁ s ∂multHaar
  have hpt : ∀ᵐ t ∂multHaar, ‖t ^ (-θ) * C.kFunctional t x‖ₑ ≤ ‖(G₀ + G₁) t‖ₑ := by
    filter_upwards [ae_pos_multHaar] with t ht
    rw [eNorm_mul, Real.eNorm_of_nonneg (Real.rpow_nonneg ht.le _),
      Real.eNorm_of_nonneg (kFunctional_nonneg ht.le), Pi.add_apply, eNorm_eq_self]
    calc ENNReal.ofReal (t ^ (-θ)) * ENNReal.ofReal (C.kFunctional t x)
        ≤ ENNReal.ofReal (t ^ (-θ)) * ((∫⁻ s in Ioc 0 t, ψ₀ s ∂multHaar) +
            ENNReal.ofReal t * ∫⁻ s in Ici t, ψ₁ s ∂multHaar) := by
          gcongr
          exact (ofReal_kFunctional_le_of_isMeanRepresentation hu ht).trans
            (by gcongr; exact Ioi_subset_Ici_self)
      _ = G₀ t + G₁ t := by
          rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
            ← Real.rpow_add_one ht.ne', neg_add_eq_sub]
  have hψ₀ : AEMeasurable ψ₀ multHaar :=
    (C.interFst.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable).eNorm
  have hψ₁ : AEMeasurable ψ₁ multHaar :=
    (C.interSnd.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable).eNorm
  calc C.kMethodENorm θ p x ≤ eLpNorm (G₀ + G₁) p multHaar := by
        rw [kMethodENorm_def]
        exact eLpNorm_mono_eNorm_ae (aestronglyMeasurable_rpow_neg_mul_kFunctional θ x) hpt
    _ ≤ eLpNorm G₀ p multHaar + eLpNorm G₁ p multHaar := eLpNorm_add_le hp
    _ ≤ _ := by
        gcongr
        · rw [← eLpNorm_ofReal_rpow_mul_eNorm_interFst hu.aestronglyMeasurable]
          exact eLpNorm_rpow_neg_mul_setLIntegral_Ioc_multHaar_le hθ.1 hp hψ₀
        · rw [← eLpNorm_ofReal_rpow_mul_eNorm_interSnd hu.aestronglyMeasurable]
          exact eLpNorm_rpow_mul_setLIntegral_Ici_multHaar_le (sub_pos.2 hθ.2) hp hψ₁

/-- **The `K`-method norm is dominated by the diagonal second mean.** For a compatible couple of
Banach spaces in a T₁ ambient space, `0 < θ < 1` and `1 ≤ p ≤ ∞`,
`‖x‖_{θ,p} ≤ (θ⁻¹ + (1 - θ)⁻¹) secondMean θ p p x` for every element `x` of the sum space. -/
theorem kMethodENorm_le_mul_secondMean (hθ : θ ∈ Ioo 0 1) (hp : 1 ≤ p) (x : C.SumSpace) :
    C.kMethodENorm θ p x ≤ ENNReal.ofReal (θ⁻¹ + (1 - θ)⁻¹) * C.secondMean θ p p x := by
  have hθ₀ : 0 ≤ θ⁻¹ := inv_nonneg.2 hθ.1.le
  have hθ₁ : 0 ≤ (1 - θ)⁻¹ := inv_nonneg.2 (sub_pos.2 hθ.2).le
  have hc₀ : ENNReal.ofReal (θ⁻¹ + (1 - θ)⁻¹) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (add_pos_of_pos_of_nonneg (inv_pos.2 hθ.1) hθ₁)).ne'
  rw [secondMean_def, ENNReal.mul_iInf_of_ne hc₀ ENNReal.ofReal_ne_top]
  refine le_iInf fun u ↦ ?_
  rw [ENNReal.mul_iInf_of_ne hc₀ ENNReal.ofReal_ne_top]
  refine le_iInf fun hu ↦ (kMethodENorm_le_of_isMeanRepresentation hθ hp hu).trans ?_
  rw [ENNReal.ofReal_add hθ₀ hθ₁, add_mul]
  gcongr
  exacts [le_max_left _ _, le_max_right _ _]

/-- For `0 < θ < 1` and `1 ≤ p ≤ ∞`, every element of finite diagonal second mean lies in the
real interpolation space `(X₀, X₁)_{θ,p}`. -/
theorem mem_kMethod_of_secondMean_lt_top (hθ : θ ∈ Ioo 0 1) (hp : 1 ≤ p)
    (hx : C.secondMean θ p p x < ⊤) : x ∈ C.kMethod θ p :=
  mem_kMethod_iff.2 <| (kMethodENorm_le_mul_secondMean hθ hp x).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx)

/-- For `0 < θ < 1` and `1 ≤ p ≤ ∞`, an element of the sum space has finite diagonal second mean
exactly when it lies in the real interpolation space `(X₀, X₁)_{θ,p}`. -/
theorem secondMean_lt_top_iff_mem_kMethod (hθ : θ ∈ Ioo 0 1) (hp : 1 ≤ p) :
    C.secondMean θ p p x < ⊤ ↔ x ∈ C.kMethod θ p :=
  ⟨mem_kMethod_of_secondMean_lt_top hθ hp, secondMean_lt_top_of_mem_kMethod hθ hp⟩

variable (C) in
/-- For `0 < θ < 1` and `1 ≤ p ≤ ∞`, the domain of the diagonal second mean is the real
interpolation space `(X₀, X₁)_{θ,p}`. -/
theorem secondMeanDomain_eq_kMethod (hθ : θ ∈ Ioo 0 1) (hp : 1 ≤ p) :
    C.secondMeanDomain θ p p = C.kMethod θ p :=
  Submodule.ext fun _ ↦ mem_secondMeanDomain_iff.trans (secondMean_lt_top_iff_mem_kMethod hθ hp)

namespace MeanSpace

variable [hp : Fact (1 ≤ p)] [hθ : Fact (θ ∈ Ioo 0 1)]

/-- The bound `‖y‖_{θ,p} ≤ (θ⁻¹ + (1 - θ)⁻¹) ‖y‖` on the diagonal second mean space. -/
private theorem toReal_kMethodENorm_toSumₗ_le (y : C.MeanSpace θ p p) :
    (C.kMethodENorm θ p (toSumₗ y)).toReal ≤ (θ⁻¹ + (1 - θ)⁻¹) * ‖y‖ := by
  have hc : 0 ≤ θ⁻¹ + (1 - θ)⁻¹ :=
    add_nonneg (inv_nonneg.2 hθ.out.1.le) (inv_nonneg.2 (sub_pos.2 hθ.out.2).le)
  rw [norm_def, ← ENNReal.toReal_ofReal hc, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (mem_secondMeanDomain_iff.1 (toSumₗ_mem y)).ne)
    (kMethodENorm_le_mul_secondMean hθ.out hp.out _)

/-- The bound `secondMean θ p p z ≤ (1 + e) ‖z‖_{θ,p}` on the real interpolation space. -/
private theorem toReal_secondMean_toSumₗ_le (z : C.KMethodSpace θ p) :
    (C.secondMean θ p p (KMethodSpace.toSumₗ z)).toReal ≤ (1 + Real.exp 1) * ‖z‖ := by
  rw [KMethodSpace.norm_def, ← ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 + Real.exp 1),
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (mem_kMethod_iff.1 (KMethodSpace.toSumₗ_mem z)).ne)
    (secondMean_le_one_add_exp_one_mul_kMethodENorm hθ.out hp.out _)

variable (C θ p) in
/-- The diagonal second mean space `MeanSpace θ p p` and the real interpolation space
`(X₀, X₁)_{θ,p}` are the same subspace of the sum space, with equivalent norms: the identity of the
sum space is a continuous linear isomorphism between them. -/
def equivKMethodSpace : C.MeanSpace θ p p ≃L[𝕜] C.KMethodSpace θ p :=
  LinearEquiv.toContinuousLinearEquivOfBounds
    { toFun y := KMethodSpace.mk (toSumₗ y)
        (mem_kMethod_of_secondMean_lt_top hθ.out hp.out
          (mem_secondMeanDomain_iff.1 (toSumₗ_mem y)))
      invFun z := mk (KMethodSpace.toSumₗ z)
        (mem_secondMeanDomain_iff.2
          (secondMean_lt_top_of_mem_kMethod hθ.out hp.out (KMethodSpace.toSumₗ_mem z)))
      map_add' y z := KMethodSpace.ext (by simp [KMethodSpace.toSumₗ_mk])
      map_smul' c y := KMethodSpace.ext (by simp [KMethodSpace.toSumₗ_mk])
      left_inv y := ext (by simp [KMethodSpace.toSumₗ_mk])
      right_inv z := KMethodSpace.ext (by simp [toSumₗ_mk]) }
    (θ⁻¹ + (1 - θ)⁻¹) (1 + Real.exp 1)
    (fun y ↦ (KMethodSpace.norm_mk _ _).trans_le (toReal_kMethodENorm_toSumₗ_le y))
    (fun z ↦ (norm_mk _ _).trans_le (toReal_secondMean_toSumₗ_le z))

@[simp]
theorem toSumₗ_equivKMethodSpace (y : C.MeanSpace θ p p) :
    KMethodSpace.toSumₗ (equivKMethodSpace C θ p y) = toSumₗ y :=
  KMethodSpace.toSumₗ_mk (toSumₗ y) _

@[simp]
theorem toSumₗ_equivKMethodSpace_symm (z : C.KMethodSpace θ p) :
    toSumₗ ((equivKMethodSpace C θ p).symm z) = KMethodSpace.toSumₗ z :=
  toSumₗ_mk (KMethodSpace.toSumₗ z) _

/-- The norm of `(X₀, X₁)_{θ,p}` is at most `θ⁻¹ + (1 - θ)⁻¹` times the diagonal second mean. -/
theorem norm_equivKMethodSpace_le (y : C.MeanSpace θ p p) :
    ‖equivKMethodSpace C θ p y‖ ≤ (θ⁻¹ + (1 - θ)⁻¹) * ‖y‖ := by
  rw [KMethodSpace.norm_def, toSumₗ_equivKMethodSpace]
  exact toReal_kMethodENorm_toSumₗ_le y

/-- The diagonal second mean is at most `1 + e` times the norm of `(X₀, X₁)_{θ,p}`. -/
theorem norm_equivKMethodSpace_symm_le (z : C.KMethodSpace θ p) :
    ‖(equivKMethodSpace C θ p).symm z‖ ≤ (1 + Real.exp 1) * ‖z‖ := by
  rw [norm_def, toSumₗ_equivKMethodSpace_symm]
  exact toReal_secondMean_toSumₗ_le z

end MeanSpace

end TauCeti.CompatibleCouple
