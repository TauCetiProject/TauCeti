/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Sphere
import TauCeti.Analysis.Calculus.BumpFunction.LogarithmicCutoff
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The kernel of the linearized operator of constant data on the Riemann sphere

Let `(V, ω)` be a finite-dimensional symplectic vector space and `J₀` an `ω`-compatible complex
structure. On the Riemann sphere, read in the coordinate `w ∈ ℂ ≅ ℝ × ℝ`, the linearized Floer
operator of the constant data `J₀` and the zero perturbation is the Cauchy–Riemann operator
`∂s + J₀ ∂t`, along every map `u`. Its realization `D_u : W^{1,2} → L²` on the Sobolev space of the
round metric (`TauCeti.SymplecticForm.floerConformalSobolevOperator` for the weight
`ρ(w) = (1 + |w|²)⁻²`, `TauCeti.Floer.sphereWeight`) is Fredholm along smooth maps
(`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_sphereWeight_of_eq_base`). This
file identifies its kernel along every map: it consists of the constant sections, so it has
dimension `dim V` (`TauCeti.SymplecticForm.ker_floerConformalSobolevOperator_sphereWeight_const`,
`TauCeti.SymplecticForm.finrank_ker_floerConformalSobolevOperator_sphereWeight_const`). This is
the kernel predicted by Riemann–Roch for the trivial bundle `S² × V`, whose holomorphic sections
are the constants, and with the cokernel it determines the index of the operator on the sphere.

* **The constants lie in `W^{1,2}` of the sphere.** The sphere has finite area
  (`TauCeti.Floer.integrable_sphereWeight`), so the jet `(√ρ v, 0, 0)` of a constant `v` is square
  integrable. A point has capacity zero in the plane: there are cutoffs `χ_n`, equal to `1` on
  discs exhausting the plane, whose Dirichlet energies tend to `0`
  (`TauCeti.exists_seq_contDiff_cutoff_tendsto_integral_sq_norm_fderiv`). So the test sections
  `χ_n v` converge to `(√ρ v, 0, 0)` in `W^{1,2}`
  (`TauCeti.Floer.toLp_jet_sphereWeight_const_mem_H1`), and the constant sections form a copy of
  `V` in `W^{1,2}` (`TauCeti.Floer.sphereConstL`).
* **The kernel consists of constants.** For an element `(√ρ ξ, ξ_s, ξ_t)` of the kernel,
  `ξ_s = -J₀ ξ_t`, so `ω(ξ_s, ξ_t) = ω(ξ_t, J₀ ξ_t)` is the energy density of `ξ_t` for the metric
  `ω(·, J₀ ·)`. The symplectic area `∫ ω(ξ_s, ξ_t)` of every element of `W^{1,2}` vanishes
  (`TauCeti.ConformalSobolev.integral_bilinForm_eq_zero_of_mem_H1`), so `ξ_t = 0` and `ξ_s = 0`,
  and an element of `W^{1,2}` of the plane with vanishing derivatives is a constant
  (`TauCeti.ConformalSobolev.exists_ae_fst_eq_sqrt_smul_of_mem_H1`).

The target is a symplectic vector space.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Appendix C (Riemann–Roch for real Cauchy–Riemann operators on
  closed surfaces).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology Function TauCeti.ConformalSobolev

namespace TauCeti

namespace Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The jet `(√ρ v, 0, 0)` of a constant section `v` of the sphere is square integrable, since the
sphere has finite area. -/
theorem memLp_jet_sphereWeight_const (v : V) :
    MemLp (jet sphereWeight fun _ ↦ v) 2 (volume.restrict univ) := by
  have hρc : Continuous sphereWeight := continuousOn_univ.1 isWeight_sphereWeight.continuousOn
  rw [Measure.restrict_univ, jet_const]
  refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 ?_
  refine (integrable_sphereWeight.mul_const (‖v‖ ^ 2)).congr (Eventually.of_forall fun z ↦ ?_)
  have hρ : 0 ≤ sphereWeight z := (isWeight_sphereWeight.pos z (mem_univ z)).le
  have h : ‖(√(sphereWeight z) • v, (0 : V), (0 : V))‖ = √(sphereWeight z) * ‖v‖ := by
    rw [Prod.norm_def, Prod.norm_def, norm_zero, max_self, norm_smul, Real.norm_of_nonneg
      (Real.sqrt_nonneg _), max_eq_left (by positivity)]
  simp only [h, mul_pow, Real.sq_sqrt hρ]

/-- For continuous cutoffs `χ_n` with values in `[0, 1]`, eventually `1` at every point, the
weighted `L²` distance `∫ ρ (χ_n - 1)²` from `χ_n` to `1` tends to zero. -/
private theorem tendsto_integral_sphereWeight_mul_sq_sub_one {χ : ℕ → ℝ × ℝ → ℝ}
    (hχc : ∀ n, Continuous (χ n)) (hχI : ∀ n z, χ n z ∈ Icc (0 : ℝ) 1)
    (hχ1 : ∀ z, ∀ᶠ n in atTop, χ n z = 1) :
    Tendsto (fun n ↦ ∫ z, sphereWeight z * (χ n z - 1) ^ 2) atTop (𝓝 0) := by
  have hρc : Continuous sphereWeight := continuousOn_univ.1 isWeight_sphereWeight.continuousOn
  rw [show (0 : ℝ) = ∫ _ : ℝ × ℝ, (0 : ℝ) by simp]
  refine tendsto_integral_of_dominated_convergence sphereWeight
    (fun n ↦ (hρc.mul (((hχc n).sub continuous_const).pow 2)).aestronglyMeasurable)
    integrable_sphereWeight (fun n ↦ Eventually.of_forall fun z ↦ ?_)
    (Eventually.of_forall fun z ↦ tendsto_const_nhds.congr' ?_)
  · obtain ⟨h0, h1⟩ := hχI n z
    have hρ : 0 ≤ sphereWeight z := (isWeight_sphereWeight.pos z (mem_univ z)).le
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right hρ (by nlinarith)
  · filter_upwards [hχ1 z] with n hn
    rw [hn, sub_self]
    simp

/-- The jet of a cut-off constant section `χ v` differs from that of `v` by at most
`‖v‖² (ρ (χ - 1)² + 2 ‖dχ‖²)` in squared norm. -/
private theorem sq_norm_jet_smul_sub_jet_const_le {χ : ℝ × ℝ → ℝ} (hd : Differentiable ℝ χ)
    (v : V) (z : ℝ × ℝ) :
    ‖jet sphereWeight (fun z ↦ χ z • v) z - jet sphereWeight (fun _ ↦ v) z‖ ^ 2 ≤
      ‖v‖ ^ 2 * (sphereWeight z * (χ z - 1) ^ 2 + 2 * ‖fderiv ℝ χ z‖ ^ 2) := by
  set η : ℝ × ℝ → V := fun z ↦ (χ z - 1) • v
  have hη : (fun z ↦ χ z • v) = η + fun _ ↦ v := by
    funext z
    simp [η, sub_smul]
  have hηd : Differentiable ℝ η := (hd.sub_const 1).smul_const v
  rw [hη, jet_add hηd (differentiable_const v), Pi.add_apply, add_sub_cancel_right]
  have hρ : 0 ≤ sphereWeight z := (isWeight_sphereWeight.pos z (mem_univ z)).le
  -- The derivative of `η` is `dχ ⊗ v`.
  have hfd (e : ℝ × ℝ) (he : ‖e‖ = 1) : ‖fderiv ℝ η z e‖ ^ 2 ≤ ‖v‖ ^ 2 * ‖fderiv ℝ χ z‖ ^ 2 := by
    rw [fderiv_smul_const ((hd z).sub_const 1), ContinuousLinearMap.smulRight_apply,
      fderiv_sub_const, norm_smul, mul_pow, mul_comm]
    gcongr
    simpa [he] using (fderiv ℝ χ z).le_opNorm e
  refine (sq_norm_jet_le hρ η).trans ?_
  have h₁ := hfd (1, 0) (by simp [Prod.norm_def])
  have h₂ := hfd (0, 1) (by simp [Prod.norm_def])
  have h₀ : ‖η z‖ ^ 2 = (χ z - 1) ^ 2 * ‖v‖ ^ 2 := by
    simp [η, norm_smul, mul_pow]
  rw [h₀]
  nlinarith

/-- **Constant sections lie in `W^{1,2}` of the sphere.** For every `v : V`, the jet `(√ρ v, 0, 0)`
of the constant section `v` lies in `H1 V univ ρ` for the weight `ρ` of the round metric. For
cutoffs `χ_n` equal to `1` on discs exhausting the plane with Dirichlet energies tending to `0`
(`TauCeti.exists_seq_contDiff_cutoff_tendsto_integral_sq_norm_fderiv`: a point has capacity zero
in dimension two), the test sections `χ_n v` converge to it in `W^{1,2}`. -/
theorem toLp_jet_sphereWeight_const_mem_H1 (v : V) :
    (memLp_jet_sphereWeight_const v).toLp _ ∈ H1 V univ sphereWeight := by
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  obtain ⟨χ, hχs, hχc, hχI, hχ1, hχE⟩ := exists_seq_contDiff_cutoff_tendsto_integral_sq_norm_fderiv
  have hξ (n : ℕ) : (fun z ↦ χ n z • v) ∈ testSection V univ :=
    mem_testSection_iff.2 ⟨((hχs n).of_le (by simp)).smul contDiff_const,
      (hχc n).smul_right, subset_univ _⟩
  have hm (n : ℕ) := memLp_jet isWeight_sphereWeight (hξ n)
  refine isClosed_H1.mem_of_tendsto (b := atTop) (f := fun n ↦ (hm n).toLp _) ?_
    (Eventually.of_forall fun n ↦ jetSubmodule_le_H1
      (toLp_jet_mem_jetSubmodule isWeight_sphereWeight (hξ n)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set B : ℕ → ℝ := fun n ↦ ‖v‖ ^ 2 * ((∫ z, sphereWeight z * (χ n z - 1) ^ 2) +
    2 * ∫ z, ‖fderiv ℝ (χ n) z‖ ^ 2)
  have hB : Tendsto B atTop (𝓝 0) := by
    simpa [B] using ((tendsto_integral_sphereWeight_mul_sq_sub_one (fun n ↦ (hχs n).continuous)
      hχI hχ1).add (hχE.const_mul 2)).const_mul (‖v‖ ^ 2)
  -- The squared distance of the jets is at most `B n`.
  have hle (n : ℕ) : ‖(hm n).toLp _ - (memLp_jet_sphereWeight_const v).toLp _‖ ≤ √(B n) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← MemLp.toLp_sub, MemLp.norm_toLp_sq, Measure.restrict_univ]
    have hi₁ : Integrable fun z ↦ sphereWeight z * (χ n z - 1) ^ 2 :=
      integrable_sphereWeight.mono' ((continuousOn_univ.1 isWeight_sphereWeight.continuousOn).mul
        (((hχs n).continuous.sub continuous_const).pow 2)).aestronglyMeasurable
        (Eventually.of_forall fun z ↦ by
          obtain ⟨h0, h1⟩ := hχI n z
          have hρ : 0 ≤ sphereWeight z := (isWeight_sphereWeight.pos z (mem_univ z)).le
          rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_of_le_one_right hρ (by nlinarith))
    have hi₂ : Integrable fun z ↦ ‖fderiv ℝ (χ n) z‖ ^ 2 :=
      Continuous.integrable_of_hasCompactSupport
        (((hχs n).continuous_fderiv (by simp)).norm.pow 2)
        (((hχc n).fderiv ℝ).norm.comp_left (g := fun x : ℝ ↦ x ^ 2) (by norm_num) :)
    calc ∫ z, ‖(jet sphereWeight (fun z ↦ χ n z • v) - jet sphereWeight fun _ ↦ v) z‖ ^ 2
        ≤ ∫ z, ‖v‖ ^ 2 * (sphereWeight z * (χ n z - 1) ^ 2 + 2 * ‖fderiv ℝ (χ n) z‖ ^ 2) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by positivity)
            ((hi₁.add (hi₂.const_mul 2)).const_mul _) (Eventually.of_forall fun z ↦
              sq_norm_jet_smul_sub_jet_const_le ((hχs n).differentiable (by simp)) v z)
      _ = B n := by
          rw [integral_const_mul, integral_add hi₁ (hi₂.const_mul 2), integral_const_mul]
  refine squeeze_zero (fun n ↦ norm_nonneg _) hle ?_
  simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hB

variable [FiniteDimensional ℝ V]

/-- **The constant sections of the Riemann sphere** in `W^{1,2}`: the map `v ↦ (√ρ v, 0, 0)` from
`V` to `H1 V univ ρ`, for the weight `ρ` of the round metric
(`TauCeti.Floer.toLp_jet_sphereWeight_const_mem_H1`). -/
def sphereConstL : V →L[ℝ] H1 V univ sphereWeight :=
  LinearMap.toContinuousLinearMap
    { toFun v := ⟨(memLp_jet_sphereWeight_const v).toLp _, toLp_jet_sphereWeight_const_mem_H1 v⟩
      map_add' v w := Subtype.ext <| ((memLp_jet_sphereWeight_const (v + w)).toLp_congr
        ((memLp_jet_sphereWeight_const v).add (memLp_jet_sphereWeight_const w))
        (Eventually.of_forall fun z ↦ by simp [smul_add])).trans
          (MemLp.toLp_add (memLp_jet_sphereWeight_const v) (memLp_jet_sphereWeight_const w))
      map_smul' c v := Subtype.ext <| ((memLp_jet_sphereWeight_const (c • v)).toLp_congr
        ((memLp_jet_sphereWeight_const v).const_smul c)
        (Eventually.of_forall fun z ↦ by simp [smul_comm c])).trans
          (MemLp.toLp_const_smul c (memLp_jet_sphereWeight_const v)) }

/-- The constant section `v` of the sphere is the `L²` jet `(√ρ v, 0, 0)`. -/
theorem coeFn_sphereConstL (v : V) :
    ((sphereConstL v : H1 V univ sphereWeight) : Lp (V × V × V) 2 (volume.restrict univ))
      =ᵐ[volume.restrict univ] fun z ↦ (√(sphereWeight z) • v, 0, 0) := by
  simpa [sphereConstL] using (memLp_jet_sphereWeight_const v).coeFn_toLp

/-- Distinct vectors give distinct constant sections of the sphere. -/
theorem sphereConstL_injective : Injective (sphereConstL (V := V)) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  have h := coeFn_sphereConstL v
  rw [hv, ZeroMemClass.coe_zero] at h
  have : (ae (volume.restrict (univ : Set (ℝ × ℝ)))).NeBot := by
    rw [Measure.restrict_univ]
    exact ae_neBot.2 (NeZero.ne _)
  obtain ⟨z, hz₁, hz₂⟩ := (h.and (Lp.coeFn_zero (V × V × V) 2 _)).exists
  have h0 := congrArg Prod.fst (hz₁.symm.trans hz₂)
  simp only [Pi.zero_apply, Prod.fst_zero] at h0
  exact (smul_eq_zero.1 h0).resolve_left
    (Real.sqrt_pos.2 (isWeight_sphereWeight.pos z (mem_univ z))).ne'

end Floer

namespace SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- For constant data `J₀`, `0` the realization of the linearized operator on the sphere acts on an
`L²` jet `(a, b, c)` as `b + J₀ c`, along every map `u`. -/
private theorem coeFn_floerConformalSobolevOperator_sphereWeight_const (ω : SymplecticForm V)
    (J₀ : AlmostComplexStructure V) (u : ℝ × ℝ → V) (x : H1 V univ sphereWeight) :
    ω.floerConformalSobolevOperator univ sphereWeight
        (fun _ _ ↦ J₀.toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun _ _ ↦ 0) u x
      =ᵐ[volume.restrict univ] fun z ↦
        ((x : Lp (V × V × V) 2 (volume.restrict univ)) z).2.1 +
          J₀ ((x : Lp (V × V × V) 2 (volume.restrict univ)) z).2.2 := by
  have hM : ω.floerConformalJetCoeff sphereWeight (fun _ _ ↦ J₀.toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) u =
        fun _ ↦ firstOrderJetCoeff J₀.toLinearMap.toContinuousLinearMap 0 := by
    funext z
    rw [floerConformalJetCoeff_def, ω.floerLinearizationCoeff_eq_zero_of_eq_base u
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl), smul_zero]
  have hMl : MemLp (ω.floerConformalJetCoeff sphereWeight
      (fun _ _ ↦ J₀.toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun _ _ ↦ 0) u) ⊤
      (volume.restrict univ) := by
    rw [hM]
    exact memLp_top_const _
  filter_upwards [ω.coeFn_floerConformalSobolevOperator hMl x] with z hz
  rw [hz, hM, firstOrderJetCoeff_apply]
  simp

/-- **The kernel of the linearized operator of constant data on the sphere is the constants.** Let
`J₀` be an `ω`-compatible structure. Along every map `u`, the realization
`D_u : W^{1,2} → L²` on the Riemann sphere of the linearized Floer operator of the data `J₀`, `0`,
which is the Cauchy–Riemann operator `∂s + J₀ ∂t`, has as kernel exactly the constant sections
(`TauCeti.Floer.sphereConstL`). -/
theorem ker_floerConformalSobolevOperator_sphereWeight_const (ω : SymplecticForm V)
    {J₀ : AlmostComplexStructure V} (h₀ : ω.Compatible J₀) (u : ℝ × ℝ → V) :
    (ω.floerConformalSobolevOperator univ sphereWeight
      (fun _ _ ↦ J₀.toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun _ _ ↦ 0) u).ker =
      (sphereConstL (V := V)).range := by
  ext x
  have hD := coeFn_floerConformalSobolevOperator_sphereWeight_const ω J₀ u x
  constructor
  · intro hx
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx
    rw [hx] at hD
    -- `ξ_s + J₀ ξ_t = 0`, so `ξ_s = ξ_t = 0`.
    have hd := ω.ae_snd_eq_zero_of_mem_H1_of_ae_add_eq_zero h₀ x.property (by
      filter_upwards [hD, Lp.coeFn_zero V 2 (volume.restrict univ)] with z h₁ h₂
      rw [← h₁, h₂, Pi.zero_apply])
    -- So `x` is a constant section.
    obtain ⟨v, hv⟩ :=
      ConformalSobolev.exists_ae_fst_eq_sqrt_smul_of_mem_H1 isWeight_sphereWeight x.property hd
    refine ⟨v, Subtype.ext (Lp.ext ?_)⟩
    rw [ContinuousLinearMap.coe_coe]
    filter_upwards [coeFn_sphereConstL v, hv, hd] with z h₁ h₂ h₃
    rw [h₁]
    exact Prod.ext h₂.symm h₃.symm
  · rintro ⟨v, rfl⟩
    rw [ContinuousLinearMap.coe_coe] at hD
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe]
    refine Lp.ext ?_
    filter_upwards [hD, coeFn_sphereConstL v, Lp.coeFn_zero V 2 (volume.restrict univ)]
      with z h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    simp

/-- **The kernel of the linearized operator of constant data on the sphere has dimension
`dim V`.** For an `ω`-compatible `J₀`, along every map `u`, the kernel of the realization on the
Riemann sphere of the linearized Floer operator of the data `J₀`, `0` is the space of constant
sections (`ker_floerConformalSobolevOperator_sphereWeight_const`), a copy of `V`. -/
theorem finrank_ker_floerConformalSobolevOperator_sphereWeight_const (ω : SymplecticForm V)
    {J₀ : AlmostComplexStructure V} (h₀ : ω.Compatible J₀) (u : ℝ × ℝ → V) :
    Module.finrank ℝ (ω.floerConformalSobolevOperator univ sphereWeight
      (fun _ _ ↦ J₀.toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun _ _ ↦ 0) u).ker =
      Module.finrank ℝ V := by
  rw [ker_floerConformalSobolevOperator_sphereWeight_const ω h₀ u]
  exact LinearMap.finrank_range_of_inj sphereConstL_injective

end SymplecticForm

end TauCeti
