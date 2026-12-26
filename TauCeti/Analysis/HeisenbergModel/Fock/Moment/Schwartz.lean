/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Moment.Seminorm
public import TauCeti.Analysis.HeisenbergModel.Fock.SchwartzCoefficient
import TauCeti.Analysis.Distribution.SchwartzSpace.Superposition

/-!
# Coefficients of Schwartz functions have finite moments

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
the moments of `v` make `∫ v(y) G y dμ(y)` converge in every Schwartz seminorm
(`SchwartzMap.exists_apply_eq_integral_and_seminorm_le`). Its coefficient at `x` is
`∫ v(y) ⟪ϱ(x) φ_e, ϱ(y) φ_e⟫ dμ(y) = ∫ v(y) (ϱ(y) e)(x) dμ(y)`, which is `v(x)` by the
superposition formula of the Fock space (`TauCeti.ReproducingModel.map_eq_integral`).

## Main definitions

* `TauCeti.Fock.schwartzToFiniteMoments`: `ℐ` as a continuous linear map into the subspace of
  vectors with finite moments.

## Main results

* `TauCeti.Fock.hasFiniteMoments_schwartzToFockSpace`: `ℐ φ` has finite moments.
* `TauCeti.Fock.isBounded_schwartzToFiniteMoments`: each moment of `ℐ φ` is at most a constant
  times a finite supremum of Schwartz seminorms of `φ`.
* `TauCeti.Fock.exists_schwartzToFockSpace_eq_of_hasFiniteMoments`: a Fock vector with finite
  moments is `ℐ Φ` for a Schwartz function `Φ`.
* `TauCeti.Fock.hasFiniteMoments_iff_exists_schwartzToFockSpace_eq`: the Fock vectors with finite
  moments are the coefficients of Schwartz functions.

## References

* `ℐ` is the map of `TauCeti.Analysis.HeisenbergModel.Fock.SchwartzCoefficient`, and the moments
  are those of `TauCeti.Analysis.HeisenbergModel.Fock.Moment.Seminorm`.
* The superposition of Schwartz functions is that of
  `TauCeti.Analysis.Distribution.SchwartzSpace.Superposition`.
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

/-- **Fock vectors with finite moments are coefficients of Schwartz functions**: if `v` has
finite moments, then `v = ℐ Φ` for a Schwartz function `Φ`. -/
theorem exists_schwartzToFockSpace_eq_of_hasFiniteMoments {v : FockSpace ε}
    (hv : HasFiniteMoments v) : ∃ Φ : 𝓢(EuclideanSpace ℝ ι, ℂ), schwartzToFockSpace ε Φ = v := by
  obtain ⟨G, hG, hcont, hbound⟩ := exists_toLp_eq_schroedingerRep ε (schroedingerVacuum ι)
  choose C hC using hbound
  -- The superposition `Φ = ∫ v(y) G(y) dμ(y)` is a Schwartz function: the seminorms of `G y` grow
  -- polynomially in `y`, and `v` has finite moments.
  have hcoe (y : ι → ℂ) : ⇑(v y • G y) = v y • ⇑(G y) := funext fun u ↦ smul_apply (G y) (v y) u
  have hmeas (n : ℕ) (u : EuclideanSpace ℝ ι) : AEStronglyMeasurable
      (fun y ↦ iteratedFDeriv ℝ n (v y • G y) u) (measure ι) := by
    simp_rw [hcoe, iteratedFDeriv_const_smul_apply ((G _).smooth n).contDiffAt]
    exact (v.continuous.smul ((hcont n).comp (.prodMk_left u))).aestronglyMeasurable
  have hle (k n : ℕ) (y : ι → ℂ) : SchwartzMap.seminorm ℂ k n (v y • G y) ≤
      C k n * ((1 + ‖y‖) ^ (k + n) * ‖v y‖) := by
    calc _ = ‖v y‖ * SchwartzMap.seminorm ℂ k n (G y) := map_smul_eq_mul _ _ _
      _ ≤ ‖v y‖ * (C k n * (1 + ‖y‖) ^ (k + n)) := by gcongr; exact hC k n y
      _ = _ := by ring
  have hint (k n : ℕ) : Integrable (fun y ↦ C k n * ((1 + ‖y‖) ^ (k + n) * ‖v y‖)) (measure ι) :=
    (integrable_pow_mul_norm (hasFiniteMoments_iff.1 hv _)).const_mul _
  obtain ⟨Φ, hΦ, -⟩ := exists_apply_eq_integral_and_seminorm_le (𝕜 := ℂ) hmeas
    fun k n ↦ ⟨_, hint k n, .of_forall (hle k n)⟩
  -- `(ℐ Φ)(x) = ∫ v(y) ⟪ϱ(x) φ_e, ϱ(y) φ_e⟫ dμ(y) = ∫ v(y) (ϱ(y) e)(x) dμ(y)`, which is `v(x)`.
  refine ⟨Φ, ReproducingModel.ext fun x ↦ ?_⟩
  have hjoint : Continuous fun p : (ι → ℂ) × EuclideanSpace ℝ ι ↦ G p.1 p.2 :=
    ((continuous_eval_const (fun _ : Fin 0 ↦ (0 : EuclideanSpace ℝ ι))).comp
      (hcont 0)).congr fun p ↦ iteratedFDeriv_zero_apply _
  have hgx : Integrable fun u ↦ starRingEnd ℂ (G x u) :=
    (G x).integrable.norm.mono' (Complex.continuous_conj.comp (G x).continuous).aestronglyMeasurable
      (.of_forall fun u ↦ by simp)
  have hswap := integral_smul_integral_swap (𝕜 := ℂ) (μ := measure ι) (ν := volume)
    (H := fun y ↦ v y • G y) ((v.continuous.comp continuous_fst).smul hjoint).aestronglyMeasurable
    (hint 0 0) (.of_forall (hle 0 0)) hgx
  have hv := ReproducingModel.map_eq_integral v (ReproducingModel.evalCLM x)
  rw [ReproducingModel.evalCLM_apply] at hv
  rw [hv, schwartzToFockSpace_apply, schwartzCoefficient_apply, ← hG x,
    inner_toL2_toL2_eq (G x) Φ volume]
  simp_rw [RCLike.inner_apply, hΦ, mul_comm _ (starRingEnd ℂ _), ← smul_eq_mul]
  rw [hswap]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [ReproducingModel.evalCLM_apply, ← inner_schroedingerRep_schroedingerRep_schroedingerVacuum,
    ← hG x, ← hG y, inner_toL2_toL2_eq (G x) (G y) volume, ← integral_smul]
  exact integral_congr_ae (.of_forall fun u ↦ by
    simp only [smul_apply, RCLike.inner_apply, smul_eq_mul]; ring)

/-- **The Fock vectors with finite moments are the coefficients of Schwartz functions**: `v` has
finite moments if and only if `v = ℐ φ` for a Schwartz function `φ`. -/
theorem hasFiniteMoments_iff_exists_schwartzToFockSpace_eq {v : FockSpace ε} :
    HasFiniteMoments v ↔ ∃ φ : 𝓢(EuclideanSpace ℝ ι, ℂ), schwartzToFockSpace ε φ = v :=
  ⟨exists_schwartzToFockSpace_eq_of_hasFiniteMoments ε, fun ⟨φ, hφ⟩ ↦
    hφ ▸ hasFiniteMoments_schwartzToFockSpace ε φ⟩

end TauCeti.Fock
