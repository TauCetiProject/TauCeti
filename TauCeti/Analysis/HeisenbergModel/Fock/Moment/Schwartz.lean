/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Moment.Seminorm
public import TauCeti.Analysis.HeisenbergModel.Fock.SchwartzCoefficient
import TauCeti.Analysis.Distribution.SchwartzSpace.Lp
import TauCeti.Analysis.Distribution.SchwartzSpace.Superposition
import TauCeti.Analysis.LocallyConvex.WithSeminorms.Pullback
import TauCeti.MeasureTheory.Integral.Bochner.Lp

/-!
# Fock vectors with finite moments are the coefficients of Schwartz functions

Let `ε` be signs on a finite type `ι`, `E = EuclideanSpace ℝ ι`, `ϱ` the Schrödinger
representation of the Fock datum on `L²(E)`, `φ_e` its vacuum vector, and
`ℐ : 𝓢(E) → 𝓕(ε)`, `(ℐ φ)(z) = ⟪ϱ(z) φ_e, φ⟫`, the coefficient map of
`TauCeti.Fock.schwartzToFockSpace`.

`ℐ φ` is a Schwartz function on `ℂ^ι`, so every moment
`M_N(ℐ φ) = ∫ (1 + ‖y‖) ^ N |(ℐ φ)(y)| dμ(y)` is finite, and it is bounded by a finite supremum of
Schwartz seminorms of `ℐ φ` (`SchwartzMap.lintegral_one_add_norm_pow_mul_norm_le`). As `ℐ` is
continuous into `𝓢(ℂ^ι)`, each `M_N ∘ ℐ` is a continuous seminorm on `𝓢(E)`, hence bounded by a
finite supremum of Schwartz seminorms of `φ`: `ℐ` is continuous from `𝓢(E)` to the vectors of
finite moments with the moments as seminorms.

Conversely, a Fock vector `v` with finite moments is `ℐ Φ` for a Schwartz function `Φ`. The
Schwartz functions `G y` with classes `ϱ(y) φ_e` have seminorms of polynomial growth in `y`, so
the moments of `v` dominate every Schwartz seminorm of `v(y) • G y` by an integrable function of
`y`, and the pointwise integral `Φ u = ∫ v(y) G y u dμ(y)` is a Schwartz function
(`SchwartzMap.exists_apply_eq_integral_and_seminorm_le`). Its class in `L²(E)` is the
`L²`-valued integral `∫ v(y) ϱ(y) φ_e dμ(y)` (`MeasureTheory.Integrable.coeFn_integral_Lp`), and
as `φ_e` is a vacuum vector the coefficients of that integral are those of `v`
(`TauCeti.HeisenbergDatum.Representation.inner_apply_integrated`). The same integral bounds
each Schwartz seminorm of the preimage by one moment of `v`, so the pullbacks of the moments
under `ℐ` generate the Schwartz topology.

## Main definitions

* `TauCeti.Fock.schwartzToFiniteMoments`: `ℐ` as a continuous linear map into the subspace of
  vectors with finite moments.
* `TauCeti.Fock.schwartzToFiniteMomentsEquiv`: the linear equivalence given by `ℐ`.
  Its underlying linear map is that of `TauCeti.Fock.schwartzToFiniteMoments`
  (`TauCeti.Fock.toLinearMap_schwartzToFiniteMomentsEquiv`), and
  `TauCeti.Fock.schwartzToFockSpace_schwartzToFiniteMomentsEquiv_symm` characterizes its inverse.

## Main results

* `TauCeti.Fock.hasFiniteMoments_schwartzToFockSpace`: `ℐ φ` has finite moments.
* `TauCeti.Fock.isBounded_schwartzToFiniteMoments`: each moment of `ℐ φ` is at most a constant
  times a finite supremum of Schwartz seminorms of `φ`.
* `TauCeti.Fock.exists_schwartzToFockSpace_eq_of_hasFiniteMoments`: a Fock vector with finite
  moments is `ℐ Φ` for a Schwartz function `Φ`.
* `TauCeti.Fock.hasFiniteMoments_iff_exists_schwartzToFockSpace_eq`: the Fock vectors with finite
  moments are the coefficients of Schwartz functions.
* `TauCeti.Fock.isBounded_schwartzToFiniteMomentsEquiv_symm`: the inverse of `ℐ` is bounded from
  the moments to the Schwartz seminorms.
* `TauCeti.Fock.withSeminorms_momentSeminorm_comp_schwartzToFiniteMoments`: the pulled back
  moments generate the Schwartz topology.

## References

* `ℐ` is the map of `TauCeti.Analysis.HeisenbergModel.Fock.SchwartzCoefficient`, and the moments
  are those of `TauCeti.Analysis.HeisenbergModel.Fock.Moment.Seminorm`.
* The superposition of Schwartz functions is that of
  `TauCeti.Analysis.Distribution.SchwartzSpace.Superposition`, and the `L²`-valued integral of
  the vacuum orbit is `TauCeti.HeisenbergDatum.Representation.integrated` of
  `TauCeti.Analysis.HeisenbergModel.Model`.
-/

public noncomputable section

open MeasureTheory SchwartzMap
open scoped ENNReal NNReal SchwartzMap

namespace TauCeti.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ι → ℤˣ)

/-- Each moment of `ℐ φ` is at most `C` times a finite supremum of Schwartz seminorms of the
Schwartz function `ℐ φ` on `ℂ^ι`, with `C` and the supremum independent of `φ`. -/
private theorem exists_moment_schwartzToFockSpace_le (N : ℕ) :
    ∃ (C : ℝ≥0) (s : Finset (ℕ × ℕ)), ∀ φ : 𝓢(EuclideanSpace ℝ ι, ℂ),
      moment N (schwartzToFockSpace ε φ) ≤ ENNReal.ofReal
        (C * s.sup (schwartzSeminormFamily ℂ (ι → ℂ) ℂ) (schwartzCoefficient ε φ)) := by
  set p := (measure ι).integrablePower
  have hC : 0 ≤ 2 ^ (N + p) * ∫ y, (1 + ‖y‖) ^ (-(p : ℝ)) ∂measure ι :=
    mul_nonneg (by positivity) (integral_nonneg fun y ↦ by positivity)
  refine ⟨(2 ^ (N + p) * ∫ y, (1 + ‖y‖) ^ (-(p : ℝ)) ∂measure ι).toNNReal, Finset.Iic (N + p, 0),
    fun φ ↦ ?_⟩
  have hS : (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) =
      schwartzSeminormFamily ℂ (ι → ℂ) ℂ :=
    funext fun m ↦ (schwartzSeminormFamily_apply ℂ _ ℂ m.1 m.2).symm
  -- The moment bound of the Schwartz function `ℐ φ` for the measure of the Fock space.
  rw [moment_eq_lintegral_ofReal, Real.coe_toNNReal _ hC, ← hS]
  simpa using (schwartzCoefficient ε φ).lintegral_one_add_norm_pow_mul_norm_le (μ := measure ι)
    (𝕜 := ℂ) N

/-- **Coefficients of Schwartz functions have finite moments**: `M_N(ℐ φ) < ∞` for every `N`. -/
theorem hasFiniteMoments_schwartzToFockSpace (φ : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    HasFiniteMoments (schwartzToFockSpace ε φ) := hasFiniteMoments_iff.2 fun N ↦ by
  obtain ⟨C, s, h⟩ := exists_moment_schwartzToFockSpace_le ε N
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h φ)

/-- The coefficient map `ℐ : 𝓢(E) → 𝓕(ε)`, `E = EuclideanSpace ℝ ι`, as a continuous linear map
into the subspace of Fock vectors with finite moments, with the norm of the Fock space. -/
def schwartzToFiniteMoments : 𝓢(EuclideanSpace ℝ ι, ℂ) →L[ℂ] finiteMomentsSubmodule ε :=
  (schwartzToFockSpace ε).codRestrict _ fun φ ↦
    (mem_finiteMomentsSubmodule ε).2 (hasFiniteMoments_schwartzToFockSpace ε φ)

/-- `schwartzToFiniteMoments ε φ` is `ℐ φ`, as a Fock vector. -/
@[simp]
theorem coe_schwartzToFiniteMoments (φ : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    (schwartzToFiniteMoments ε φ : FockSpace ε) = schwartzToFockSpace ε φ := by
  rw [schwartzToFiniteMoments, ContinuousLinearMap.coe_codRestrict_apply]

/-- **The moments of `ℐ φ` are continuous seminorms of `φ`**: for every `N` there are a finite
set `s` of indices of Schwartz seminorms and `C ≥ 0` with
`M_N(ℐ φ) ≤ C · sup_{(k, n) ∈ s} ‖φ‖_{k, n}` for all `φ`. So `ℐ` is continuous from `𝓢(E)` to
the vectors of finite moments with the topology of the moments. -/
theorem isBounded_schwartzToFiniteMoments :
    Seminorm.IsBounded (schwartzSeminormFamily ℂ (EuclideanSpace ℝ ι) ℂ) (momentSeminorm ε)
      (schwartzToFiniteMoments ε : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] finiteMomentsSubmodule ε) := by
  intro N
  obtain ⟨C, s, hC⟩ := exists_moment_schwartzToFockSpace_le ε N
  -- `M_N ∘ ℐ` is at most `C` times the continuous seminorm `φ ↦ (s.sup p) (ℐ φ)` of `𝓢(E)`.
  have h_le : (momentSeminorm ε N).comp
      (schwartzToFiniteMoments ε : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] finiteMomentsSubmodule ε) ≤
      C • (s.sup (schwartzSeminormFamily ℂ (ι → ℂ) ℂ)).comp
        (schwartzCoefficient ε : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] 𝓢(ι → ℂ, ℂ)) := fun φ ↦ by
    -- Evaluate both seminorms at `φ`: this is the bound `hC φ` read through `ENNReal.toReal`.
    rw [Seminorm.comp_apply, _root_.smul_apply, Seminorm.comp_apply, momentSeminorm_apply,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, coe_schwartzToFiniteMoments,
      NNReal.smul_def, smul_eq_mul]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hC φ)
  have h_cont : Continuous (C • (s.sup (schwartzSeminormFamily ℂ (ι → ℂ) ℂ)).comp
      (schwartzCoefficient ε : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] 𝓢(ι → ℂ, ℂ))) := by
    rw [FunLike.coe_smul, Seminorm.coe_comp, ContinuousLinearMap.coe_coe]
    exact (((schwartz_withSeminorms ℂ (ι → ℂ) ℂ).finset_sups.continuous_seminorm s).comp
      (schwartzCoefficient ε).continuous).const_smul C
  obtain ⟨t, D, -, hD⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ _ ℂ) _
    (Seminorm.continuous_of_le h_cont h_le)
  exact ⟨t, D, hD⟩

private theorem exists_schwartzToFockSpace_eq_and_seminorm_le :
    ∃ C : ℕ → ℕ → ℝ, ∀ {v : FockSpace ε}, HasFiniteMoments v →
      ∃ Φ : 𝓢(EuclideanSpace ℝ ι, ℂ), schwartzToFockSpace ε Φ = v ∧
        ∀ k n, SchwartzMap.seminorm ℂ k n Φ ≤ C k n * (moment (k + n) v).toReal := by
  obtain ⟨G, hG, hcont, hbound⟩ := exists_toLp_eq_schroedingerRep ε (schroedingerVacuum ι)
  choose C hC using hbound
  refine ⟨C, fun {v} hv ↦ ?_⟩
  -- The superposition `Φ = ∫ v(y) G(y) dμ(y)` is a Schwartz function: the seminorms of `G y` grow
  -- polynomially in `y`, and `v` has finite moments.
  have hmeas (n : ℕ) (u : EuclideanSpace ℝ ι) : AEStronglyMeasurable
      (fun y ↦ iteratedFDeriv ℝ n (v y • G y) u) (measure ι) := by
    simp_rw [FunLike.coe_smul, iteratedFDeriv_const_smul_apply ((G _).smooth n).contDiffAt]
    exact (v.continuous.smul ((hcont n).comp (.prodMk_left u))).aestronglyMeasurable
  have hle (k n : ℕ) (y : ι → ℂ) : SchwartzMap.seminorm ℂ k n (v y • G y) ≤
      C k n * ((1 + ‖y‖) ^ (k + n) * ‖v y‖) := by
    calc _ = ‖v y‖ * SchwartzMap.seminorm ℂ k n (G y) := map_smul_eq_mul _ _ _
      _ ≤ ‖v y‖ * (C k n * (1 + ‖y‖) ^ (k + n)) := by gcongr; exact hC k n y
      _ = _ := by ring
  have hint (k n : ℕ) : Integrable (fun y ↦ C k n * ((1 + ‖y‖) ^ (k + n) * ‖v y‖)) (measure ι) :=
    (integrable_pow_mul_norm (hasFiniteMoments_iff.1 hv _)).const_mul _
  obtain ⟨Φ, hΦ, hΦle⟩ := exists_apply_eq_integral_and_seminorm_le (𝕜 := ℂ) hmeas
    fun k n ↦ ⟨_, hint k n, .of_forall (hle k n)⟩
  -- The class of `Φ` is the `L²`-valued integral `∫ v(y) ϱ(y) φ_e dμ(y)`: pointwise, both are
  -- `∫ v(y) G y u dμ(y)`.
  have hjoint : Continuous fun p : (ι → ℂ) × EuclideanSpace ℝ ι ↦ G p.1 p.2 :=
    ((continuous_eval_const (fun _ : Fin 0 ↦ (0 : EuclideanSpace ℝ ι))).comp
      (hcont 0)).congr fun p ↦ iteratedFDeriv_zero_apply _
  have hL := ((schroedingerRep ε).integrable_smul_apply v
    ((schroedingerVacuum ι).toLp 2)).coeFn_integral_Lp (X := fun y u ↦ (v y • G y) u)
    ((v.continuous.comp continuous_fst).smul hjoint).aestronglyMeasurable
    (.of_forall fun y ↦ by rw [← hG y, ← toLp_smul]; exact coeFn_toLp _ two_ne_zero volume)
  have hΦL : Φ.toLp 2 = (schroedingerRep ε).integrated (measure ι) (gaussian ι) v
      ((schroedingerVacuum ι).toLp 2) := by
    refine Lp.ext ?_
    rw [HeisenbergDatum.Representation.integrated_apply]
    filter_upwards [Φ.coeFn_toLp two_ne_zero, hL] with u h₁ h₂
    rw [h₁, hΦ]
    exact h₂.symm
  -- The coefficients of `∫ v(y) ϱ(y) φ_e dμ(y)` are those of `v`, as `φ_e` is a vacuum vector.
  refine ⟨Φ, ReproducingModel.ext fun x ↦ ?_, fun k n ↦ ?_⟩
  · rw [schwartzToFockSpace_apply, schwartzCoefficient_apply, hΦL]
    exact HeisenbergDatum.Representation.inner_apply_integrated _
      (inner_toLp_schroedingerVacuum_schroedingerRep ε) v x
  · have hmeasMoment := (integrable_pow_mul_norm (hv.moment_ne_top (k + n))).aestronglyMeasurable
    rw [moment_eq_lintegral_ofReal,
      ← integral_eq_lintegral_of_nonneg_ae (.of_forall fun y ↦ by positivity) hmeasMoment,
      ← integral_const_mul]
    exact hΦle k n _ (hint k n) (.of_forall (hle k n))

/-- **Fock vectors with finite moments are coefficients of Schwartz functions**: if `v` has
finite moments, then `v = ℐ Φ` for a Schwartz function `Φ`. -/
theorem exists_schwartzToFockSpace_eq_of_hasFiniteMoments {v : FockSpace ε}
    (hv : HasFiniteMoments v) : ∃ Φ : 𝓢(EuclideanSpace ℝ ι, ℂ), schwartzToFockSpace ε Φ = v := by
  obtain ⟨_, h⟩ := exists_schwartzToFockSpace_eq_and_seminorm_le ε
  obtain ⟨Φ, hΦ, _⟩ := h hv
  exact ⟨Φ, hΦ⟩

/-- **The Fock vectors with finite moments are the coefficients of Schwartz functions**: `v` has
finite moments if and only if `v = ℐ φ` for a Schwartz function `φ`. -/
theorem hasFiniteMoments_iff_exists_schwartzToFockSpace_eq {v : FockSpace ε} :
    HasFiniteMoments v ↔ ∃ φ : 𝓢(EuclideanSpace ℝ ι, ℂ), schwartzToFockSpace ε φ = v :=
  ⟨exists_schwartzToFockSpace_eq_of_hasFiniteMoments ε, fun ⟨φ, hφ⟩ ↦
    hφ ▸ hasFiniteMoments_schwartzToFockSpace ε φ⟩

/-- The vacuum coefficient map is a linear equivalence between Schwartz functions and Fock
vectors with finite moments. -/
def schwartzToFiniteMomentsEquiv : 𝓢(EuclideanSpace ℝ ι, ℂ) ≃ₗ[ℂ] finiteMomentsSubmodule ε :=
  LinearEquiv.ofBijective (schwartzToFiniteMoments ε).toLinearMap
    ⟨fun φ ψ h ↦ schwartzToFockSpace_injective ε (by
      simpa only [ContinuousLinearMap.coe_coe, coe_schwartzToFiniteMoments] using
        congrArg Subtype.val h),
    fun v ↦ by
      have hv := (mem_finiteMomentsSubmodule ε).mp v.property
      obtain ⟨φ, hφ⟩ := exists_schwartzToFockSpace_eq_of_hasFiniteMoments ε hv
      refine ⟨φ, ?_⟩
      simpa only [ContinuousLinearMap.coe_coe, Subtype.ext_iff, coe_schwartzToFiniteMoments] using
        hφ⟩

/-- The forward map is the vacuum coefficient map with codomain restricted to finite moments. -/
@[simp] theorem schwartzToFiniteMomentsEquiv_apply (φ : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    schwartzToFiniteMomentsEquiv ε φ = schwartzToFiniteMoments ε φ := by
  exact LinearEquiv.ofBijective_apply _ _

/-- The inverse of the equivalence sends the vacuum coefficient of `φ` back to `φ`. -/
@[simp] theorem schwartzToFiniteMomentsEquiv_symm_schwartzToFiniteMoments
    (φ : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    (schwartzToFiniteMomentsEquiv ε).symm (schwartzToFiniteMoments ε φ) = φ := by
  rw [← schwartzToFiniteMomentsEquiv_apply, LinearEquiv.symm_apply_apply]

/-- The restricted vacuum coefficient map sends the inverse image of `v` back to `v`. -/
@[simp] theorem schwartzToFiniteMoments_schwartzToFiniteMomentsEquiv_symm
    (v : finiteMomentsSubmodule ε) :
    schwartzToFiniteMoments ε ((schwartzToFiniteMomentsEquiv ε).symm v) = v := by
  rw [← schwartzToFiniteMomentsEquiv_apply, LinearEquiv.apply_symm_apply]

/-- The equivalence induces the original vacuum coefficient linear map into finite moments. -/
@[simp] theorem toLinearMap_schwartzToFiniteMomentsEquiv :
    (schwartzToFiniteMomentsEquiv ε).toLinearMap = (schwartzToFiniteMoments ε).toLinearMap :=
  LinearMap.ext (schwartzToFiniteMomentsEquiv_apply ε)

/-- The vacuum coefficient of the inverse image of a finite-moment vector is the given vector. -/
@[simp] theorem schwartzToFockSpace_schwartzToFiniteMomentsEquiv_symm
    (v : finiteMomentsSubmodule ε) :
    schwartzToFockSpace ε ((schwartzToFiniteMomentsEquiv ε).symm v) = (v : FockSpace ε) := by
  rw [← coe_schwartzToFiniteMoments, schwartzToFiniteMoments_schwartzToFiniteMomentsEquiv_symm]

/-- The inverse vacuum coefficient map is bounded from the Fock moments to the Schwartz
seminorms. -/
theorem isBounded_schwartzToFiniteMomentsEquiv_symm :
    Seminorm.IsBounded (momentSeminorm ε) (schwartzSeminormFamily ℂ (EuclideanSpace ℝ ι) ℂ)
      (schwartzToFiniteMomentsEquiv ε).symm.toLinearMap := by
  obtain ⟨C, hC⟩ := exists_schwartzToFockSpace_eq_and_seminorm_le ε
  refine Seminorm.IsBounded.of_real fun ⟨k, n⟩ ↦ ⟨{k + n}, C k n, fun v ↦ ?_⟩
  obtain ⟨Φ, hΦ, hbound⟩ := hC ((mem_finiteMomentsSubmodule ε).mp v.property)
  have hsymm : (schwartzToFiniteMomentsEquiv ε).symm v = Φ :=
    schwartzToFockSpace_injective ε
      ((schwartzToFockSpace_schwartzToFiniteMomentsEquiv_symm ε v).trans hΦ.symm)
  simp only [LinearEquiv.coe_toLinearMap, hsymm, Finset.sup_singleton, momentSeminorm_apply,
    schwartzSeminormFamily_apply]
  exact hbound k n

/-- Pulling back the Fock moments along the vacuum coefficient map gives the Schwartz
space topology. -/
theorem withSeminorms_momentSeminorm_comp_schwartzToFiniteMoments :
    WithSeminorms (SeminormFamily.comp (momentSeminorm ε)
      (schwartzToFiniteMoments ε).toLinearMap) := by
  have hforward : Seminorm.IsBounded (schwartzSeminormFamily ℂ (EuclideanSpace ℝ ι) ℂ)
      (momentSeminorm ε) (schwartzToFiniteMomentsEquiv ε).toLinearMap := by
    simpa only [toLinearMap_schwartzToFiniteMomentsEquiv] using
      isBounded_schwartzToFiniteMoments ε
  simpa only [toLinearMap_schwartzToFiniteMomentsEquiv] using
    (schwartz_withSeminorms ℂ (EuclideanSpace ℝ ι) ℂ).comp_linearEquiv
      (schwartzToFiniteMomentsEquiv ε) hforward (isBounded_schwartzToFiniteMomentsEquiv_symm ε)

end TauCeti.Fock
