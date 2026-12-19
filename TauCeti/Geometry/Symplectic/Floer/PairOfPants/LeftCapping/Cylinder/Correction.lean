/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Cylinder
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.LocalPerturbation
import TauCeti.Geometry.Symplectic.Floer.Linearization.LinearHamiltonian

/-!
# The capped surface read as a cylinder, along maps solving the Floer equation off a compact set

The positive end chart `φ'_1` of the input end at `1` maps the cylinder onto the capped surface
`ℂ ∖ {1}` (`TauCeti.Floer.cappedDomain`). Along a map `u` which solves the Floer equation of data
`(J, K_s, K_t)` on the whole capped surface, the linearized Floer operator
`D_u : W^{1,2}_0(ℂ ∖ {1}, V) → L²(ℂ ∖ {1}, V)` for the cylindrical weight `ρ` of the capped surface
has the Fredholm property and the index of the operator on the cylinder of the data read through
`φ'_1` (in the namespace `TauCeti.SymplecticForm`,
`isFredholm_floerConformalSobolevOperator_cappedCylindricalWeight_iff` and
`index_floerConformalSobolevOperator_cappedCylindricalWeight_eq`). Away from
solutions the two coefficient fields differ, since the linearized operator is not intrinsic there.
This file proves the same comparison along a map `u` which solves the Floer equation only off a
compact set `K ⊆ ℂ ∖ {1}`, when its Floer operator `F(u)` and the target derivative of `J` along `u`
are continuous on `K` (in the namespace `TauCeti.SymplecticForm`,
`isFredholm_floerConformalSobolevOperator_cappedCylindricalWeight_iff_of_isCompact` and
`index_floerConformalSobolevOperator_cappedCylindricalWeight_eq_of_isCompact`; the index statement
assumes the operator on the cylinder Fredholm). Such maps arise when a solution for one datum is
moved by a diffeomorphism that is the identity far out, for instance to compare the members of a
family whose ends move.

**The correction.** The derivative of `φ'_1` at a point sent to `z` is multiplication by the
complex number `a(z) = -2π (z - 1)`. Let `c(z) = (a₁ F(u)(z) - a₂ J F(u)(z)) / |a(z)|²`, so that
`(a₁ + a₂ J) c = F(u)`, and add to `K_s` and `K_t` the Hamiltonians `ω(a₁ c, ·)` and `ω(a₂ c, ·)`,
linear in the target point and supported in `K`. Then:

* `u` solves the Floer equation of the corrected data on the whole capped surface
  (`TauCeti.SymplecticForm.floerOperator_add_apply_left`);
* the corrected data agree with the data off `K`, and change the coefficient field of `D_u` by the
  zeroth-order term `ρ^(-1/2) (dJ(u) ·) (a₂ c)`, which is bounded on `K`
  (`TauCeti.SymplecticForm.floerLinearizationCoeff_add_apply_left`), so `D_u` changes by a compact
  operator (`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_eqOn`);
* read through `φ'_1`, the correction is the Hamiltonian `ω(|a|² c, ·)` added to the component of
  the perturbation along `∂s` alone: its component along `∂t` is
  `-a₂ ω(a₁ c, ·) + a₁ ω(a₂ c, ·) = 0`. A Hamiltonian linear in the target point added to `K_s` does
  not change the linearized operator, so the operators on the cylinder of the corrected data and of
  the data coincide.

## Main results

* `isFredholm_floerConformalSobolevOperator_cappedCylindricalWeight_iff_of_isCompact`, in the
  namespace `TauCeti.SymplecticForm`: along a map solving the Floer equation off a compact set,
  `D_u` is Fredholm exactly when the operator of the data read on the cylinder is.
* `index_floerConformalSobolevOperator_cappedCylindricalWeight_eq_of_isCompact`, in the same
  namespace: and then the two have the same index.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix A, on the linearized operator and the stability of the Fredholm index under compact
  perturbations.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the Fredholm index of `∂s + J ∂t + S(s, t)` on the cylinder.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal Topology

namespace TauCeti

namespace SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (ω : SymplecticForm V) {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
  {u : ℝ × ℝ → V}

/-- The cylindrical weight of the capped surface is a conformal weight on `cappedDomain`. -/
private theorem isWeight_cappedDomain :
    ConformalSobolev.IsWeight cappedDomain cappedCylindricalWeight :=
  cappedDomain_def ▸ isWeight_cappedCylindricalWeight

/-! ### The correction -/

/-- The derivative `-2π (z - 1)` of the chart `φ'_1` at the point it sends to `z`, as a pair of
real numbers. -/
private def chartCoeff (z : ℝ × ℝ) : ℝ × ℝ :=
  (-(2 * Real.pi * (z.1 - 1)), -(2 * Real.pi * z.2))

/-- The vector field `c` with `(a₁ + a₂ J) c = F(u)`, for `a = chartCoeff z` and the Floer
operator `F(u)` of `(J, K_s, K_t)` at `z`: `c = (a₁ F - a₂ J F) / (a₁² + a₂²)`. -/
private def correction (J : ℝ × ℝ → V → AlmostComplexStructure V) (Ks Kt : ℝ × ℝ → V → ℝ)
    (u : ℝ × ℝ → V) (z : ℝ × ℝ) : V :=
  ((chartCoeff z).1 ^ 2 + (chartCoeff z).2 ^ 2)⁻¹ •
    ((chartCoeff z).1 • ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        Ks Kt u z -
      (chartCoeff z).2 • (J z (u z)).toLinearMap.toContinuousLinearMap (ω.floerOperator
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z))

/-- The corrected perturbation `K_s + ω(a₁ c, ·)`. -/
private def correctedKs (J : ℝ × ℝ → V → AlmostComplexStructure V) (Ks Kt : ℝ × ℝ → V → ℝ)
    (u : ℝ × ℝ → V) : ℝ × ℝ → V → ℝ :=
  fun z y ↦ Ks z y + ω ((chartCoeff z).1 • ω.correction J Ks Kt u z) y

/-- The corrected perturbation `K_t + ω(a₂ c, ·)`. -/
private def correctedKt (J : ℝ × ℝ → V → AlmostComplexStructure V) (Ks Kt : ℝ × ℝ → V → ℝ)
    (u : ℝ × ℝ → V) : ℝ × ℝ → V → ℝ :=
  fun z y ↦ Kt z y + ω ((chartCoeff z).2 • ω.correction J Ks Kt u z) y

/-- On the capped surface the derivative of the chart does not vanish. -/
private theorem chartCoeff_sq_add_sq_ne_zero {z : ℝ × ℝ} (hz : z ∈ cappedDomain) :
    (chartCoeff z).1 ^ 2 + (chartCoeff z).2 ^ 2 ≠ 0 := by
  intro h
  have hz' := mem_cappedDomain.1 hz
  have hπ := Real.pi_pos
  have h1 : z.1 - 1 = 0 := by
    have : (2 * Real.pi * (z.1 - 1)) ^ 2 = 0 := by
      simp only [chartCoeff, neg_sq] at h; nlinarith [sq_nonneg (2 * Real.pi * z.2)]
    simpa [hπ.ne'] using this
  have h2 : z.2 = 0 := by
    have : (2 * Real.pi * z.2) ^ 2 = 0 := by
      simp only [chartCoeff, neg_sq] at h; nlinarith [sq_nonneg (2 * Real.pi * (z.1 - 1))]
    simpa [hπ.ne'] using this
  exact hz' (Complex.ext (by simp; linarith) (by simp [h2]))

/-- Where the map solves the Floer equation, the correction vanishes. -/
private theorem correction_eq_zero {z : ℝ × ℝ}
    (h : ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0) :
    ω.correction J Ks Kt u z = 0 := by
  simp [correction, h]

/-- **The correction makes the map a solution.** At a point of the capped surface where `K_s(z)`
and `K_t(z)` are differentiable at `u(z)`, `u` solves the Floer equation of the corrected data. -/
private theorem floerOperator_corrected_eq_zero {z : ℝ × ℝ} (hz : z ∈ cappedDomain)
    (hKs : DifferentiableAt ℝ (Ks z) (u z)) (hKt : DifferentiableAt ℝ (Kt z) (u z)) :
    ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (ω.correctedKs J Ks Kt u) (ω.correctedKt J Ks Kt u) u z = 0 := by
  have h := ω.floerOperator_add_apply_left (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) u
    (fun z ↦ (chartCoeff z).1 • ω.correction J Ks Kt u z)
    (fun z ↦ (chartCoeff z).2 • ω.correction J Ks Kt u z) hKs hKt
  refine h.trans ?_
  simp only [correction, LinearMap.coe_toContinuousLinearMap']
  set F := ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z
  have hr : ((chartCoeff z).1 ^ 2 + (chartCoeff z).2 ^ 2)⁻¹ *
      ((chartCoeff z).1 ^ 2 + (chartCoeff z).2 ^ 2) = 1 :=
    inv_mul_cancel₀ (chartCoeff_sq_add_sq_ne_zero hz)
  have hJJ : (J z (u z)).toLinearMap ((J z (u z)).toLinearMap F) = -F := (J z (u z)).apply_apply F
  simp only [map_smul, map_sub, hJJ]
  -- `(a₁ + a₂ J) (a₁ F - a₂ J F) = (a₁² + a₂²) F`.
  linear_combination (norm := module) (-hr) • F

/-- Off the set where the map fails the Floer equation, the corrected data are the data. -/
private theorem correctedKs_eq {z : ℝ × ℝ}
    (h : ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0) :
    ω.correctedKs J Ks Kt u z = Ks z := by
  funext y
  simp [correctedKs, ω.correction_eq_zero h]

/-- Off the set where the map fails the Floer equation, the corrected data are the data. -/
private theorem correctedKt_eq {z : ℝ × ℝ}
    (h : ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0) :
    ω.correctedKt J Ks Kt u z = Kt z := by
  funext y
  simp [correctedKt, ω.correction_eq_zero h]

private theorem contDiff_correctedKs {z : ℝ × ℝ} (hKs : ContDiff ℝ 2 (Ks z)) :
    ContDiff ℝ 2 (ω.correctedKs J Ks Kt u z) :=
  hKs.add (ω.toBilinForm.toContinuousBilinearMap _).contDiff

private theorem contDiff_correctedKt {z : ℝ × ℝ} (hKt : ContDiff ℝ 2 (Kt z)) :
    ContDiff ℝ 2 (ω.correctedKt J Ks Kt u z) :=
  hKt.add (ω.toBilinForm.toContinuousBilinearMap _).contDiff

/-- The zeroth-order term by which the correction changes the coefficient field on conformal jets:
`(a, b, c) ↦ ρ^(-1/2) (dJ(u) a) (a₂ c)`. -/
private def correctionCoeff (J : ℝ × ℝ → V → AlmostComplexStructure V) (Ks Kt : ℝ × ℝ → V → ℝ)
    (u : ℝ × ℝ → V) (z : ℝ × ℝ) : V × V × V →L[ℝ] V :=
  ((√(cappedCylindricalWeight z))⁻¹ •
    (fderiv ℝ (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (u z)).flip
      ((chartCoeff z).2 • ω.correction J Ks Kt u z)).comp (ContinuousLinearMap.fst ℝ V (V × V))

/-- **The correction changes the coefficient field by a zeroth-order term.** -/
private theorem floerConformalJetCoeff_corrected {z : ℝ × ℝ} (hKs : ContDiff ℝ 2 (Ks z))
    (hKt : ContDiff ℝ 2 (Kt z)) :
    ω.floerConformalJetCoeff cappedCylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (ω.correctedKs J Ks Kt u)
        (ω.correctedKt J Ks Kt u) u z =
      ω.floerConformalJetCoeff cappedCylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z -
        ω.correctionCoeff J Ks Kt u z := by
  have h := ω.floerLinearizationCoeff_add_apply_left
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) u
    (fun z ↦ (chartCoeff z).1 • ω.correction J Ks Kt u z)
    (fun z ↦ (chartCoeff z).2 • ω.correction J Ks Kt u z)
    (.of_forall fun y ↦ (hKs.differentiable (by norm_num)) y)
    (.of_forall fun y ↦ (hKt.differentiable (by norm_num)) y)
  unfold correctedKs correctedKt
  rw [floerConformalJetCoeff_def, floerConformalJetCoeff_def, h]
  ext v <;> simp [firstOrderJetCoeff_apply, correctionCoeff, smul_sub]

private theorem continuous_chartCoeff_fst : Continuous fun z : ℝ × ℝ ↦ (chartCoeff z).1 := by
  unfold chartCoeff; fun_prop

private theorem continuous_chartCoeff_snd : Continuous fun z : ℝ × ℝ ↦ (chartCoeff z).2 := by
  unfold chartCoeff; fun_prop

/-- **The change of the coefficient field is essentially bounded.** If `u` solves the Floer equation
off a compact set `K` of the capped surface, and its Floer operator and the target derivative of
`J` along `u` are continuous on `K`, the zeroth-order term by which the correction changes the
coefficient field vanishes off `K` and is bounded on `K`. -/
private theorem memLp_correctionCoeff
    (hJ : ContinuousOn (fun z ↦ (J z (u z)).toLinearMap.toContinuousLinearMap) cappedDomain)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKU : K ⊆ cappedDomain)
    (hF : ∀ z ∈ cappedDomain \ K,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0)
    (hFK : ContinuousOn
      (ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) K)
    (hJK : ContinuousOn
      (fun z ↦ fderiv ℝ (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (u z)) K) :
    MemLp (ω.correctionCoeff J Ks Kt u) ∞ (volume.restrict cappedDomain) := by
  -- Off `K` the correction, hence the term, vanishes.
  have h0 : ∀ z ∈ cappedDomain \ K, ω.correctionCoeff J Ks Kt u z = 0 := fun z hz ↦ by
    simp [correctionCoeff, ω.correction_eq_zero (hF z hz)]
  -- On `K` the term is continuous.
  have hc : ContinuousOn (ω.correction J Ks Kt u) K := by
    have hr : ContinuousOn (fun z ↦ ((chartCoeff z).1 ^ 2 + (chartCoeff z).2 ^ 2)⁻¹) K :=
      ((continuous_chartCoeff_fst.pow 2).add (continuous_chartCoeff_snd.pow 2)).continuousOn.inv₀
        fun z hz ↦ chartCoeff_sq_add_sq_ne_zero (hKU hz)
    exact hr.smul ((continuous_chartCoeff_fst.continuousOn.smul hFK).sub
      (continuous_chartCoeff_snd.continuousOn.smul ((hJ.mono hKU).clm_apply hFK)))
  have hρ : ContinuousOn (fun z ↦ (√(cappedCylindricalWeight z))⁻¹) K :=
    (isWeight_cappedDomain.continuousOn.mono hKU).sqrt.inv₀ fun z hz ↦
      (Real.sqrt_pos.2 (isWeight_cappedDomain.pos z (hKU hz))).ne'
  have hE : ContinuousOn (ω.correctionCoeff J Ks Kt u) K :=
    (hρ.smul (((ContinuousLinearMap.flipₗᵢ ℝ V V V).continuous.comp_continuousOn hJK).clm_apply
      (continuous_chartCoeff_snd.continuousOn.smul hc))).clm_comp continuousOn_const
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hE
  have hEK : ω.correctionCoeff J Ks Kt u =ᵐ[volume.restrict cappedDomain]
      K.indicator (ω.correctionCoeff J Ks Kt u) := by
    filter_upwards [ae_restrict_mem isOpen_cappedDomain.measurableSet] with z hz
    by_cases hzK : z ∈ K
    · rw [indicator_of_mem hzK]
    · rw [indicator_of_notMem hzK, h0 z ⟨hz, hzK⟩]
  refine (memLp_top_of_bound ((aestronglyMeasurable_indicator_iff hK.measurableSet).2
    (hE.aestronglyMeasurable hK.measurableSet)) (max C 0) (ae_of_all _ fun z ↦ ?_)).ae_eq hEK.symm
  by_cases hzK : z ∈ K
  · rw [indicator_of_mem hzK]
    exact (hC z hzK).trans (le_max_left _ _)
  · simp [indicator_of_notMem hzK]

/-- **The corrected coefficient field is essentially bounded.** -/
private theorem memLp_floerConformalJetCoeff_corrected
    (hM : MemLp (ω.floerConformalJetCoeff cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict cappedDomain))
    (hJ : ContinuousOn (fun z ↦ (J z (u z)).toLinearMap.toContinuousLinearMap) cappedDomain)
    (hKs : ∀ z ∈ cappedDomain, ContDiff ℝ 2 (Ks z)) (hKt : ∀ z ∈ cappedDomain, ContDiff ℝ 2 (Kt z))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKU : K ⊆ cappedDomain)
    (hF : ∀ z ∈ cappedDomain \ K,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0)
    (hFK : ContinuousOn
      (ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) K)
    (hJK : ContinuousOn
      (fun z ↦ fderiv ℝ (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (u z)) K) :
    MemLp (ω.floerConformalJetCoeff cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (ω.correctedKs J Ks Kt u)
        (ω.correctedKt J Ks Kt u) u) ∞ (volume.restrict cappedDomain) := by
  refine (hM.sub (ω.memLp_correctionCoeff hJ hK hKU hF hFK hJK)).ae_eq ?_
  filter_upwards [ae_restrict_mem isOpen_cappedDomain.measurableSet] with z hz
  exact (ω.floerConformalJetCoeff_corrected (hKs z hz) (hKt z hz)).symm

/-! ### The corrected data read through the chart -/

/-- Along the chart `φ'_1`, the derivative of the chart sends `(1, 0)` to `chartCoeff (φ'_1 ζ)`: the
derivative of the end lift `w ↦ 1 - e^(-2πw) / 2` is `-2π` times its displacement from `1`. -/
private theorem fderiv_positiveEndChart_one_apply_stdComplexLineReal_eq_chartCoeff
    (ζ : ℝ × ℝ) :
    fderiv ℝ (positiveEndChart one) ζ stdComplexLineReal = chartCoeff (positiveEndChart one ζ) := by
  rw [positiveEndChart_of_endSign_eq_one endSign_one, fderiv_endChart_apply, endChart_apply,
    deriv_cylindricalEndLift, endCenter_one]
  ext <;> simp [stdComplexLineReal_eq, chartCoeff]

/-- Read through `φ'_1`, the correction does not change the component of the perturbation along
`∂t`. -/
private theorem perturbationPullback_corrected_stdComplexLineImag :
    perturbationPullback (positiveEndChart one) (ω.correctedKs J Ks Kt u) (ω.correctedKt J Ks Kt u)
        stdComplexLineImag =
      perturbationPullback (positiveEndChart one) Ks Kt stdComplexLineImag := by
  funext ζ y
  have h := fderiv_positiveEndChart_apply_zero_one one ζ
  rw [← stdComplexLineReal_eq, ← stdComplexLineImag_eq,
    fderiv_positiveEndChart_one_apply_stdComplexLineReal_eq_chartCoeff] at h
  simp only [perturbationPullback_apply, h, correctedKs, correctedKt, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Read through `φ'_1`, the correction adds to the component of the perturbation along `∂s` the
linear Hamiltonian `ω((a₁² + a₂²) c, ·)`. -/
private theorem perturbationPullback_corrected_stdComplexLineReal :
    perturbationPullback (positiveEndChart one) (ω.correctedKs J Ks Kt u) (ω.correctedKt J Ks Kt u)
        stdComplexLineReal =
      fun ζ y ↦ perturbationPullback (positiveEndChart one) Ks Kt stdComplexLineReal ζ y +
        ω (((chartCoeff (positiveEndChart one ζ)).1 ^ 2 +
          (chartCoeff (positiveEndChart one ζ)).2 ^ 2) •
            ω.correction J Ks Kt u (positiveEndChart one ζ)) y := by
  funext ζ y
  simp only [perturbationPullback_apply,
    fderiv_positiveEndChart_one_apply_stdComplexLineReal_eq_chartCoeff, correctedKs, correctedKt,
    map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- **Read through `φ'_1`, the correction does not change the linearized operator.** -/
private theorem floerSobolevOperator_perturbationPullback_corrected
    (hKs : ∀ z ∈ cappedDomain, ContDiff ℝ 2 (Ks z))
    (hKt : ∀ z ∈ cappedDomain, ContDiff ℝ 2 (Kt z)) :
    ω.floerSobolevOperator 2
        (fun ζ y ↦ (J (positiveEndChart one ζ) y).toLinearMap.toContinuousLinearMap)
        (perturbationPullback (positiveEndChart one) (ω.correctedKs J Ks Kt u)
          (ω.correctedKt J Ks Kt u) stdComplexLineReal)
        (perturbationPullback (positiveEndChart one) (ω.correctedKs J Ks Kt u)
          (ω.correctedKt J Ks Kt u) stdComplexLineImag)
        (u ∘ positiveEndChart one) =
      ω.floerSobolevOperator 2
        (fun ζ y ↦ (J (positiveEndChart one ζ) y).toLinearMap.toContinuousLinearMap)
        (perturbationPullback (positiveEndChart one) Ks Kt stdComplexLineReal)
        (perturbationPullback (positiveEndChart one) Ks Kt stdComplexLineImag)
        (u ∘ positiveEndChart one) := by
  -- The pulled-back components of the data are differentiable in the target point.
  have hd (v : ℝ × ℝ) (ζ : ℝ × ℝ) :
      ∀ᶠ y in 𝓝 ((u ∘ positiveEndChart one) ζ),
        DifferentiableAt ℝ (perturbationPullback (positiveEndChart one) Ks Kt v ζ) y := by
    have hz : positiveEndChart one ζ ∈ cappedDomain := cappedBandChart_chart ▸
      cappedBandChart_chart_mem ζ
    refine .of_forall fun y ↦ ?_
    simp only [funext (perturbationPullback_apply (positiveEndChart one) Ks Kt v ζ)]
    exact (((hKs _ hz).differentiable (by norm_num)) y).const_mul _ |>.add
      ((((hKt _ hz).differentiable (by norm_num)) y).const_mul _)
  -- The `∂t` component is unchanged; it is written as the zero linear Hamiltonian added to it, in
  -- the unreduced form `ω ((fun _ ↦ 0) ζ) y`, so that `floerLinearizationCoeff_add_apply_left`
  -- applies with `b = fun _ ↦ 0`.
  have hImag : perturbationPullback (positiveEndChart one) (ω.correctedKs J Ks Kt u)
      (ω.correctedKt J Ks Kt u) stdComplexLineImag =
        fun ζ y ↦ perturbationPullback (positiveEndChart one) Ks Kt stdComplexLineImag ζ y +
          ω ((fun _ ↦ (0 : V)) ζ) y := by
    rw [ω.perturbationPullback_corrected_stdComplexLineImag]
    funext ζ y
    simp
  rw [floerSobolevOperator_def, floerSobolevOperator_def,
    ω.perturbationPullback_corrected_stdComplexLineReal, hImag]
  congr 2
  funext ζ
  rw [floerJetCoeff_def, floerJetCoeff_def, ω.floerLinearizationCoeff_add_apply_left _ _ _ _
    (hd stdComplexLineReal ζ) (hd stdComplexLineImag ζ), map_zero, sub_zero]

/-! ### Fredholm property and index -/


section Main

variable
  (hM : MemLp (ω.floerConformalJetCoeff cappedCylindricalWeight
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞ (volume.restrict cappedDomain))
  (hJ : ContinuousOn (fun z ↦ (J z (u z)).toLinearMap.toContinuousLinearMap) cappedDomain)
  {B : ℝ} (hJB : ∀ z ∈ cappedDomain, ‖(J z (u z)).toLinearMap.toContinuousLinearMap‖ ≤ B)
  (hKs : ∀ z ∈ cappedDomain, ContDiff ℝ 2 (Ks z)) (hKt : ∀ z ∈ cappedDomain, ContDiff ℝ 2 (Kt z))
  (hu : ∀ z ∈ cappedDomain, DifferentiableAt ℝ u z)
  {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKU : K ⊆ cappedDomain)
  (hF : ∀ z ∈ cappedDomain \ K,
    ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0)
  (hFK : ContinuousOn
    (ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) K)
  (hJK : ContinuousOn
    (fun z ↦ fderiv ℝ (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (u z)) K)

include hM hJ hJB hKs hKt hu hK hKU hF hFK hJK in
/-- The facts about the corrected data used by both theorems: the corrected coefficient field is
essentially bounded, the corrected data agree with the data off `K`, the operators on the capped
surface of the corrected data and of the data read through `φ'_1` have the same Fredholm property
and index, and the latter is the operator of the data read through `φ'_1`. -/
private theorem corrected_package :
    MemLp (ω.floerConformalJetCoeff cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (ω.correctedKs J Ks Kt u)
        (ω.correctedKt J Ks Kt u) u) ∞ (volume.restrict cappedDomain) ∧
    EqOn (ω.correctedKs J Ks Kt u) Ks (cappedDomain \ K) ∧
    EqOn (ω.correctedKt J Ks Kt u) Kt (cappedDomain \ K) ∧
    ((ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (ω.correctedKs J Ks Kt u)
        (ω.correctedKt J Ks Kt u) u).IsFredholm ↔
      (ω.floerSobolevOperator 2
        (fun ζ y ↦ (J (positiveEndChart one ζ) y).toLinearMap.toContinuousLinearMap)
        (perturbationPullback (positiveEndChart one) Ks Kt stdComplexLineReal)
        (perturbationPullback (positiveEndChart one) Ks Kt stdComplexLineImag)
        (u ∘ positiveEndChart one)).IsFredholm) ∧
    (ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (ω.correctedKs J Ks Kt u)
        (ω.correctedKt J Ks Kt u) u).index =
      (ω.floerSobolevOperator 2
        (fun ζ y ↦ (J (positiveEndChart one ζ) y).toLinearMap.toContinuousLinearMap)
        (perturbationPullback (positiveEndChart one) Ks Kt stdComplexLineReal)
        (perturbationPullback (positiveEndChart one) Ks Kt stdComplexLineImag)
        (u ∘ positiveEndChart one)).index := by
  have hM' := ω.memLp_floerConformalJetCoeff_corrected hM hJ hKs hKt hK hKU hF hFK hJK
  have hKs' (z : ℝ × ℝ) (hz : z ∈ cappedDomain) := ω.contDiff_correctedKs (J := J) (Kt := Kt)
    (u := u) (hKs z hz)
  have hKt' (z : ℝ × ℝ) (hz : z ∈ cappedDomain) := ω.contDiff_correctedKt (J := J) (Ks := Ks)
    (u := u) (hKt z hz)
  have hF' (z : ℝ × ℝ) (hz : z ∈ cappedDomain) := ω.floerOperator_corrected_eq_zero (J := J) hz
    ((hKs z hz).differentiable (by norm_num) (u z)) ((hKt z hz).differentiable (by norm_num) (u z))
  have hop := ω.floerSobolevOperator_perturbationPullback_corrected (J := J) (u := u) hKs hKt
  refine ⟨hM', fun z hz ↦ ?_, fun z hz ↦ ?_, ?_, ?_⟩
  · exact ω.correctedKs_eq (hF z hz)
  · exact ω.correctedKt_eq (hF z hz)
  · rw [← hop]
    exact ω.isFredholm_floerConformalSobolevOperator_cappedCylindricalWeight_iff hM' hJ hJB hKs'
      hKt' hu hF'
  · rw [← hop]
    exact ω.index_floerConformalSobolevOperator_cappedCylindricalWeight_eq hM' hJ hJB hKs' hKt' hu
      hF'

include hM hJ hJB hKs hKt hu hK hKU hF hFK hJK in
/-- **The linearized operator on the capped surface is Fredholm exactly when the operator of the
data read on the cylinder is, along maps solving the Floer equation off a compact set.** Let `u`
solve the Floer equation on the capped surface `ℂ ∖ {1}` off a compact subset `K`, for structures
`J` continuous and bounded along `u` on the whole capped surface and Hamiltonians `C²` in the
target point at every point of the capped surface, with an essentially bounded coefficient field
on conformal jets for the cylindrical weight `ρ` of the capped surface; suppose that the Floer
operator of `u` and the target derivative of `J` along `u` are continuous on `K`. Then the
realization `D_u : W^{1,2}_0(ℂ ∖ {1}, V) → L²(ℂ ∖ {1}, V)` is Fredholm exactly when the realization
`W^{1,2}(ℝ × S¹, V) → L²(ℝ × S¹, V)` of the linearized operator along `u ∘ φ'_1` of the data read
through the positive end chart `φ'_1` of the end at `1` is. -/
theorem isFredholm_floerConformalSobolevOperator_cappedCylindricalWeight_iff_of_isCompact :
    (ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm ↔
      (ω.floerSobolevOperator 2
        (fun ζ y ↦ (J (positiveEndChart one ζ) y).toLinearMap.toContinuousLinearMap)
        (perturbationPullback (positiveEndChart one) Ks Kt stdComplexLineReal)
        (perturbationPullback (positiveEndChart one) Ks Kt stdComplexLineImag)
        (u ∘ positiveEndChart one)).IsFredholm := by
  obtain ⟨hM', hKs', hKt', hiff, -⟩ := ω.corrected_package hM hJ hJB hKs hKt hu hK hKU hF hFK hJK
  rw [← hiff]
  exact ω.isFredholm_floerConformalSobolevOperator_iff_of_eqOn isWeight_cappedDomain hM' hM hK hKU
    hKs' hKt'

include hM hJ hJB hKs hKt hu hK hKU hF hFK hJK in
/-- **The index of the linearized operator on the capped surface is the index of the operator of
the data read on the cylinder, along maps solving the Floer equation off a compact set.** Under
the hypotheses of
`isFredholm_floerConformalSobolevOperator_cappedCylindricalWeight_iff_of_isCompact`, if the
realization `W^{1,2}(ℝ × S¹, V) → L²(ℝ × S¹, V)` of the linearized operator along `u ∘ φ'_1` of
the data read through `φ'_1` is Fredholm, then the realization
`D_u : W^{1,2}_0(ℂ ∖ {1}, V) → L²(ℂ ∖ {1}, V)` has the same index. -/
theorem index_floerConformalSobolevOperator_cappedCylindricalWeight_eq_of_isCompact
    (hD : (ω.floerSobolevOperator 2
      (fun ζ y ↦ (J (positiveEndChart one ζ) y).toLinearMap.toContinuousLinearMap)
      (perturbationPullback (positiveEndChart one) Ks Kt stdComplexLineReal)
      (perturbationPullback (positiveEndChart one) Ks Kt stdComplexLineImag)
      (u ∘ positiveEndChart one)).IsFredholm) :
    (ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).index =
      (ω.floerSobolevOperator 2
        (fun ζ y ↦ (J (positiveEndChart one ζ) y).toLinearMap.toContinuousLinearMap)
        (perturbationPullback (positiveEndChart one) Ks Kt stdComplexLineReal)
        (perturbationPullback (positiveEndChart one) Ks Kt stdComplexLineImag)
        (u ∘ positiveEndChart one)).index := by
  obtain ⟨hM', hKs', hKt', hiff, hidx⟩ :=
    ω.corrected_package hM hJ hJB hKs hKt hu hK hKU hF hFK hJK
  rw [← hidx]
  exact ω.index_floerConformalSobolevOperator_eq_of_eqOn isWeight_cappedDomain hM' hM hK hKU hKs'
    hKt' (hiff.2 hD)

end Main

end SymplecticForm

end TauCeti
