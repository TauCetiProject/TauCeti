/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Schwartz
public import TauCeti.Analysis.HeisenbergModel.Fock.SegalBargmann
import TauCeti.Analysis.Fourier.FourierCharDeriv
import TauCeti.Analysis.Fourier.STFT.SchroedingerSchwartz

/-!
# Coefficients of Schwartz functions in the Schrödinger model of the Fock datum

Let `ε` be signs on a finite type `ι`, and `β_ε`, `e` and `μ` the Heisenberg datum, the Gaussian
vacuum and the measure of the Fock model on `ℂ^ι`. Write `E = EuclideanSpace ℝ ι`, `ϱ` for the
Schrödinger representation of `β_ε` on `L²(E)` (`TauCeti.Fock.schroedingerRep`) and `φ_e` for its
vacuum vector (`TauCeti.Fock.schroedingerVacuum`). The *coefficient* of `φ ∈ L²(E)` is the
function `(ℐ φ)(z) = ⟪ϱ(z) φ_e, φ⟫` on `ℂ^ι`.

* *Schwartz coefficients.* `ϱ(z)` is the centered time-frequency shift at the phase point
  `(-Re z, -π⁻¹ ε Im z)` (`TauCeti.Fock.centeredShift_eq_schroedingerRep`), so the coefficient of a
  Schwartz function `φ` is the Schwartz cross-ambiguity function of `φ` and `φ_e` read in these
  real-linear coordinates. It is a Schwartz function on `ℂ^ι`, continuous linear in `φ`, and the
  coefficient of `φ_e` is `e`.
* *Into the Fock space.* The coefficient of a vacuum vector against any vector is reproduced by
  the kernel of `e`
  (`TauCeti.HeisenbergDatum.Representation.integral_inner_apply_mul_kernel`), and a Schwartz
  function is integrable, so the coefficient of a Schwartz function lies in the Fock space
  `𝓕(ε) = M(β_ε, e)`. Its norm there is the `L¹` norm of a Schwartz function, so the map
  `𝓢(E) → 𝓕(ε)` is continuous.
* *The comparison map.* Under the embedding `j : 𝓕(ε) → ℋ` into the completion, `j (ℐ φ)` is
  `S φ`, the image of `φ` under the comparison map `S : L²(E) ≃ ℋ`
  (`TauCeti.Fock.schroedingerEquiv`), since `S` sends every vector with integrable coefficient to
  `j` of its coefficient
  (`TauCeti.HeisenbergDatum.Representation.vacuumEquiv_symm_apply_of_integrable`). So `ℐ` here is
  the restriction of `S` to Schwartz functions.
* *Density.* `ϱ(y) φ_e` is the class of a Schwartz function
  (`TauCeti.TimeFrequencyAnalysis.centeredShift_toLp`), and its coefficient is `ϱ(y) e`. A
  submodule of `𝓕(ε)` whose closure contains these translates of the vacuum is dense
  (`TauCeti.ReproducingModel.dense_of_heisenbergRep_vacuum_mem_topologicalClosure`).
* *Orbits.* More generally `ϱ(y) φ` is the class of a Schwartz function `G y` for every Schwartz
  function `φ`. The derivatives of `G y` are jointly continuous in `y` and the point, and its
  seminorms grow at most polynomially in `y`
  (`TauCeti.TimeFrequencyAnalysis.seminorm_schroedingerSchwartz_le`).

## Main definitions

* `TauCeti.Fock.schwartzCoefficient`: the coefficient map `𝓢(E) → 𝓢(ℂ^ι)`, continuous linear.
* `TauCeti.Fock.schwartzToFockSpace`: the coefficient map `𝓢(E) → 𝓕(ε)`, continuous linear.

## Main results

* `TauCeti.Fock.schwartzCoefficient_apply`: `(ℐ φ)(z) = ⟪ϱ(z) φ_e, φ⟫`.
* `TauCeti.Fock.exists_toLp_eq_schroedingerRep`: `ϱ(y) φ` is the class of a Schwartz function
  `G y`, with jointly continuous derivatives and seminorms `≤ C (1 + ‖y‖) ^ (k + n)`.
* `TauCeti.Fock.schwartzCoefficient_schroedingerVacuum_apply`,
  `TauCeti.Fock.schwartzToFockSpace_schroedingerVacuum`: the coefficient of `φ_e` is the
  vacuum `e`.
* `TauCeti.Fock.schroedingerEquiv_toLp`: the comparison map sends the class of a Schwartz
  function `φ` to `j (ℐ φ)`.
* `TauCeti.Fock.schwartzToFockSpace_injective`: the vacuum coefficient determines a Schwartz
  function uniquely.
* `TauCeti.Fock.denseRange_schwartzToFockSpace`: the coefficients of Schwartz functions are dense
  in `𝓕(ε)`.

## References

* The Schrödinger representation and its vacuum vector are those of
  `TauCeti.Analysis.HeisenbergModel.Fock.Schroedinger`, the comparison map that of
  `TauCeti.Analysis.HeisenbergModel.Fock.SegalBargmann`, the reproducing model and its
  density criterion those of `TauCeti.Analysis.HeisenbergModel.Model`, the Schwartz
  ambiguity function that of `TauCeti.Analysis.Fourier.STFT.Schwartz`, and the centered shifts of
  Schwartz functions those of `TauCeti.Analysis.Fourier.STFT.SchroedingerSchwartz`.
-/

public noncomputable section

open MeasureTheory Complex SchwartzMap
open scoped InnerProductSpace Real SchwartzMap

namespace TauCeti.Fock

open ReproducingModel HeisenbergDatum.Representation TimeFrequencyAnalysis

variable {ι : Type*} [Fintype ι] (ε : ι → ℤˣ)

/-- The real-linear coordinates `z ↦ (-Re z, -π⁻¹ ε Im z)` of `ℂ^ι`, in which `ϱ(z)` is a centered
time-frequency shift; the inverse is `(x, ω) ↦ -x - π i ε ω`. -/
private def phasePoint : (ι → ℂ) ≃L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι where
  toFun z := (WithLp.toLp 2 fun i ↦ -(z i).re,
    WithLp.toLp 2 fun i ↦ -(π⁻¹ * ((ε i : ℤ) : ℝ) * (z i).im))
  map_add' z w := by ext <;> simp [mul_add, add_comm]
  map_smul' c z := by ext <;> simp [mul_left_comm]
  invFun p := fun i ↦ -(p.1.ofLp i : ℂ) - π * ((ε i : ℤ) : ℂ) * p.2.ofLp i * I
  left_inv z := by
    funext i
    -- `π εᵢ (π⁻¹ εᵢ y) = εᵢ² y = y`.
    rcases Int.units_eq_one_or (ε i) with h | h <;> apply Complex.ext <;> simp [h, Real.pi_ne_zero]
  right_inv p := by
    ext i <;> rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h, Real.pi_ne_zero]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

omit [Fintype ι] in
/-- The inverse of `phasePoint ε` sends `(x, ω)` to `-x - π i ε ω`. -/
private theorem phasePoint_symm_apply (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    (phasePoint ε).symm p = fun i ↦ -(p.1.ofLp i : ℂ) - π * ((ε i : ℤ) : ℂ) * p.2.ofLp i * I :=
  rfl

/-! ### The coefficient map on Schwartz functions -/

/-- **Coefficients of Schwartz functions**: the continuous linear map `ℐ : 𝓢(E) → 𝓢(ℂ^ι)`,
`E = EuclideanSpace ℝ ι`, that sends a Schwartz function `φ` to its coefficient
`(ℐ φ)(z) = ⟪ϱ(z) φ_e, φ⟫` (`TauCeti.Fock.schwartzCoefficient_apply`) against the vacuum vector
`φ_e` of the Schrödinger representation `ϱ` of the Fock datum. -/
def schwartzCoefficient : 𝓢(EuclideanSpace ℝ ι, ℂ) →L[ℂ] 𝓢(ι → ℂ, ℂ) :=
  compCLMOfContinuousLinearEquiv ℂ
      ((phasePoint ε).trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm) ∘L
    ambiguitySchwartzRightCLM (schroedingerVacuum ι)

section DecidableEq

variable [DecidableEq ι]

/-- `ϱ(z)` is the centered time-frequency shift at the phase point of `z`. -/
private theorem schroedingerRep_eq_centeredShift (z : ι → ℂ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    schroedingerRep ε z f = centeredShift (phasePoint ε z) f := by
  conv_lhs => rw [← (phasePoint ε).symm_apply_apply z, phasePoint_symm_apply]
  exact (centeredShift_eq_schroedingerRep ε _ _ f).symm

/-- The coefficient map sends `φ` to `z ↦ ⟪ϱ(z) φ_e, φ⟫`. -/
theorem schwartzCoefficient_apply (φ : 𝓢(EuclideanSpace ℝ ι, ℂ)) (z : ι → ℂ) :
    schwartzCoefficient ε φ z =
      ⟪schroedingerRep ε z ((schroedingerVacuum ι).toLp 2), φ.toLp 2⟫_ℂ := by
  -- At `z` the coefficient map is the ambiguity function `⟪centeredShift p φ_e, φ⟫` at the phase
  -- point `p` of `z`.
  rw [schroedingerRep_eq_centeredShift, ← ambiguity_apply, ← ambiguitySchwartz_apply]
  simp [schwartzCoefficient, compCLMOfContinuousLinearEquiv_apply]

/-- **The orbit of a Schwartz function.** For a Schwartz function `φ` on `E` there are Schwartz
functions `G y`, `y ∈ ℂ^ι`, whose classes are `ϱ(y) φ`, whose derivatives `D^n (G y) u` are jointly
continuous in `(y, u)`, and whose seminorms grow at most polynomially:
`p_{k,n}(G y) ≤ C (1 + ‖y‖) ^ (k + n)`. -/
theorem exists_toLp_eq_schroedingerRep (φ : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    ∃ G : (ι → ℂ) → 𝓢(EuclideanSpace ℝ ι, ℂ),
      (∀ y, (G y).toLp 2 = schroedingerRep ε y (φ.toLp 2)) ∧
      (∀ n, Continuous fun p : (ι → ℂ) × EuclideanSpace ℝ ι ↦ iteratedFDeriv ℝ n (G p.1) p.2) ∧
      ∀ k n, ∃ C, ∀ y, SchwartzMap.seminorm ℂ k n (G y) ≤ C * (1 + ‖y‖) ^ (k + n) := by
  -- `G y` is the Schwartz function of `centeredShift_toLp` at the phase point `(x, ω)` of `y`:
  -- `u ↦ 𝐞 (-⟪x, ω⟫ / 2) 𝐞 ⟪u, ω⟫ φ (u - x)`.
  refine ⟨_, fun y ↦ ((schroedingerRep_eq_centeredShift ε y _).trans (centeredShift_toLp _ _)).symm,
    fun n ↦ ?_, fun k n ↦ ?_⟩
  · -- `(y, u) ↦ G y u` is smooth.
    have hK : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : (ι → ℂ) × EuclideanSpace ℝ ι ↦
        (Real.fourierChar (-(⟪(phasePoint ε p.1).1, (phasePoint ε p.1).2⟫_ℝ / 2)) : ℂ) *
          ((Real.fourierChar ⟪p.2, (phasePoint ε p.1).2⟫_ℝ : ℂ) *
            φ (p.2 - (phasePoint ε p.1).1)) := by
      have hP := (phasePoint ε).contDiff (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
      have hx := contDiff_fst.comp (hP.comp (contDiff_fst (E := ι → ℂ)
        (F := EuclideanSpace ℝ ι)))
      have hω := contDiff_snd.comp (hP.comp (contDiff_fst (E := ι → ℂ)
        (F := EuclideanSpace ℝ ι)))
      have h₁ := ContDiff.inner ℝ hx hω
      have h₂ := ContDiff.inner ℝ contDiff_snd hω
      have hφ := (φ.smooth ⊤).comp (contDiff_snd.sub hx)
      simp only [Function.comp_def] at h₁ h₂ hφ
      fun_prop
    refine (hK.continuous_iteratedFDeriv_prod_right n (by exact_mod_cast le_top)).congr
      fun p ↦ ?_
    exact congrArg (fun F ↦ iteratedFDeriv ℝ n F p.2)
      (funext fun u ↦ (schroedingerSchwartz_innerₗ_apply _ φ u).symm)
  · -- The seminorm bound of `seminorm_schroedingerSchwartz_le`, with `‖(x, ω)‖ ≤ c ‖y‖`.
    set c := ‖(phasePoint ε : (ι → ℂ) →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)‖
    refine ⟨2 ^ k * (1 + 2 * π * c) ^ (k + n) *
      (Finset.Iic (k, n)).sup (fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) φ, fun y ↦ ?_⟩
    have hP : ‖phasePoint ε y‖ ≤ c * ‖y‖ :=
      (phasePoint ε : (ι → ℂ) →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι).le_opNorm y
    have hc : 0 ≤ c := norm_nonneg _
    have hcy : 0 ≤ c * ‖y‖ := mul_nonneg hc (norm_nonneg y)
    have h₁ : 1 + ‖(phasePoint ε y).1‖ ≤ (1 + 2 * π * c) * (1 + ‖y‖) := by
      nlinarith [norm_fst_le (phasePoint ε y), Real.two_le_pi, norm_nonneg y]
    have h₂ : 1 + 2 * π * ‖(phasePoint ε y).2‖ ≤ (1 + 2 * π * c) * (1 + ‖y‖) := by
      nlinarith [norm_snd_le (phasePoint ε y), Real.two_le_pi, norm_nonneg y]
    refine (seminorm_schroedingerSchwartz_le _ φ k n).trans ?_
    calc _ ≤ 2 ^ k * ((1 + 2 * π * c) * (1 + ‖y‖)) ^ k * ((1 + 2 * π * c) * (1 + ‖y‖)) ^ n *
          (Finset.Iic (k, n)).sup (fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) φ := by gcongr
      _ = _ := by rw [mul_pow, mul_pow, pow_add, pow_add]; ring

end DecidableEq

/-- The coefficient of the vacuum vector `φ_e` is the Gaussian vacuum `e`. -/
@[simp]
theorem schwartzCoefficient_schroedingerVacuum_apply (z : ι → ℂ) :
    schwartzCoefficient ε (schroedingerVacuum ι) z = gaussian ι z := by
  classical
  rw [schwartzCoefficient_apply, ← inner_conj_symm,
    inner_toLp_schroedingerVacuum_schroedingerRep, ← ofReal_norm_gaussian, conj_ofReal]

/-! ### Schwartz functions in the Fock space -/

variable [DecidableEq ι]

/-- **Schwartz functions in the Fock space**: the continuous linear map `ℐ : 𝓢(E) → 𝓕(ε)`,
`E = EuclideanSpace ℝ ι`, that sends a Schwartz function `φ` to its coefficient
`z ↦ ⟪ϱ(z) φ_e, φ⟫`, for the norm of the Fock space `𝓕(ε) = M(β_ε, e)`. Followed by the
embedding into the completion, it is the comparison map `TauCeti.Fock.schroedingerEquiv` on
Schwartz functions (`TauCeti.Fock.schroedingerEquiv_toLp`). -/
def schwartzToFockSpace : 𝓢(EuclideanSpace ℝ ι, ℂ) →L[ℂ] FockSpace ε where
  toFun φ := mk (schwartzCoefficient ε φ) (schwartzCoefficient ε φ).integrable fun x ↦ by
    simpa only [schwartzCoefficient_apply] using
      (schroedingerRep ε).integral_inner_apply_mul_kernel (μ := measure ι)
        (inner_toLp_schroedingerVacuum_schroedingerRep ε) (φ.toLp 2) x
  map_add' φ ψ := ext fun x ↦ by simp
  map_smul' c φ := ext fun x ↦ by simp
  cont := continuous_iff_continuous_dist.2 <| by
    -- `dist (ℐ φ) (ℐ ψ)` is the `L¹` norm of the Schwartz function `ℐ (φ - ψ)`.
    have h (φ ψ : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
        ∫ x, ‖schwartzCoefficient ε φ x - schwartzCoefficient ε ψ x‖ ∂measure ι =
          ‖toLpCLM ℂ ℂ 1 (measure ι) (schwartzCoefficient ε (φ - ψ))‖ := by
      rw [toLpCLM_apply, norm_toLp_one, map_sub]
      simp only [_root_.sub_apply]
    simp only [dist_eq_norm, norm_eq_integral_norm, ReproducingModel.sub_apply, mk_apply, h]
    exact ((toLpCLM ℂ ℂ 1 (measure ι)).continuous.comp
      ((schwartzCoefficient ε).continuous.comp continuous_sub)).norm

/-- The value of `ℐ φ` at `z` is the coefficient `⟪ϱ(z) φ_e, φ⟫`. -/
@[simp]
theorem schwartzToFockSpace_apply (φ : 𝓢(EuclideanSpace ℝ ι, ℂ)) (z : ι → ℂ) :
    schwartzToFockSpace ε φ z = schwartzCoefficient ε φ z := by
  simp [schwartzToFockSpace]

/-- `ℐ` sends the vacuum vector `φ_e` of the Schrödinger model to the vacuum vector `e` of the Fock
space. -/
@[simp]
theorem schwartzToFockSpace_schroedingerVacuum :
    schwartzToFockSpace ε (schroedingerVacuum ι) = vacuum :=
  ext fun z ↦ by simp

/-- The comparison map `schroedingerEquiv ε : L²(E) ≃ ℋ` sends the class of a Schwartz function
`φ` to the image `j (ℐ φ)` of its coefficient `ℐ φ = schwartzToFockSpace ε φ` under the embedding
`j` of the Fock space into its completion: on Schwartz functions, `ℐ` is the comparison map. -/
theorem schroedingerEquiv_toLp (φ : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    schroedingerEquiv ε (φ.toLp 2) = toHilbertCompletion (schwartzToFockSpace ε φ) := by
  -- `schroedingerEquiv ε` is the inverse `V⁻¹` of the vacuum equivalence of `φ_e`, and `V⁻¹`
  -- sends `φ` to `j` of its coefficient, the integrable function `schwartzCoefficient ε φ`.
  have hϱ (T : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)) →L[ℂ] Lp ℂ 2 volume)
      (hT : ∀ y, Commute T (schroedingerRep ε y)) : ∃ c : ℂ, T = c • 1 :=
    ⟨_, eq_smul_one_of_commute_schroedingerRep ε T hT⟩
  have hφ : Integrable
      (fun y ↦ ⟪schroedingerRep ε y ((schroedingerVacuum ι).toLp 2), φ.toLp 2⟫_ℂ) (measure ι) :=
    (schwartzCoefficient ε φ).integrable.congr (.of_forall (schwartzCoefficient_apply ε φ))
  have h : ((schroedingerRep ε).vacuumEquiv (measure ι)
      (inner_toLp_schroedingerVacuum_schroedingerRep ε) hϱ).symm (φ.toLp 2) =
        toHilbertCompletion (schwartzToFockSpace ε φ) := by
    rw [vacuumEquiv_symm_apply_of_integrable _ _ _ _ hφ]
    exact congrArg toHilbertCompletion (ext fun z ↦ by simp [schwartzCoefficient_apply])
  apply (schroedingerEquiv ε).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply, schroedingerEquiv_symm_apply, ← h,
    vacuumIsometry_vacuumEquiv_symm_apply]

/-- The vacuum coefficient of a Schwartz function determines the function uniquely. -/
theorem schwartzToFockSpace_injective : Function.Injective (schwartzToFockSpace ε) := by
  intro φ ψ h
  apply SchwartzMap.injective_toLp (p := 2) two_ne_zero
  apply (schroedingerEquiv ε).injective
  rw [schroedingerEquiv_toLp, schroedingerEquiv_toLp, h]

/-- **The coefficients of Schwartz functions are dense in the Fock space**. -/
theorem denseRange_schwartzToFockSpace : DenseRange (schwartzToFockSpace ε) := by
  -- `ϱ(y) e` is the coefficient of `ϱ(y) φ_e`, the class of a Schwartz function `G y`.
  obtain ⟨G, hG, -⟩ := exists_toLp_eq_schroedingerRep ε (schroedingerVacuum ι)
  have h_mem (y : ι → ℂ) : heisenbergRep y (vacuum : FockSpace ε) ∈
      LinearMap.range (schwartzToFockSpace ε : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] FockSpace ε) := by
    -- The comparison map `S` sends `ϱ(y) φ_e = ϱ(y) (S⁻¹ (j e))` to `ϱ_ℋ(y) (j e) = j (ϱ(y) e)`, so
    -- the coefficient of `ϱ(y) φ_e` is `ϱ(y) e`.
    refine ⟨G y, ext fun x ↦ ?_⟩
    rw [ContinuousLinearMap.coe_coe, schwartzToFockSpace_apply, schwartzCoefficient_apply, hG y,
      ← inner_schroedingerRep_schroedingerEquiv_symm ε (heisenbergRep y vacuum) x,
      ← hilbertHeisenbergRep_toHilbertCompletion, schroedingerEquiv_symm_hilbertHeisenbergRep,
      schroedingerEquiv_symm_toHilbertCompletion_vacuum]
  simpa only [DenseRange, LinearMap.coe_range, ContinuousLinearMap.coe_coe] using
    dense_of_heisenbergRep_vacuum_mem_topologicalClosure fun y ↦
      Submodule.le_topologicalClosure _ (h_mem y)

end TauCeti.Fock
