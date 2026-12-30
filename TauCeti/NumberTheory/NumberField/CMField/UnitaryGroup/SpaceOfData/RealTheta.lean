/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ThetaFunctional
public import TauCeti.Analysis.HeisenbergModel.ThetaFunctional
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.HeisenbergModel.Fock.PolynomialVector

/-!
# Theta values at real points and the entire theta function

Let `𝒮(V)` be the space of data `W.spaceOfData s` of signs `s` on `n`, with Heisenberg operators
`ϱ` and real vectors `realVec y = (κ y, 0)`, `y ∈ ℂ^{Φ × n}`. A vector `f` is read through its
values `θ(ϱ(x) f)` under a bounded linear form `θ`, typically a theta functional of the rational
vectors `Λ_V` of a hermitian space `V` with an adelic frame.

* A vector whose theta values vanish at every real point vanishes: the zero set of
  `x ↦ θ(ϱ(x) f)` is closed, invariant under `Λ_V` by quasi-periodicity, and contains the real
  points, so it contains the dense set `Λ_V + (real points)`; and a theta functional determines
  the vector.
* For signs all `+1` and `pr_∞ f = f`, the function `Θ(y) = θ(ϱ(realVec y) f) · exp(|y|² / 2)` is
  `∫ exp(Σ_p y_p conj w_p) e(w) θ(ϱ(realVec w) f) dμ_∞(w)`, for the Gaussian `e` and the measure
  `μ_∞` of the Fock model: write `f = e ⊗ f`, move `ϱ(realVec y)` onto the Gaussian, and expand
  the translated Gaussian. The integrand is entire in `y`, so `Θ` is entire. This holds for every
  bounded form `θ`.
* The map `f ↦ Θ_f` is linear. For a theta functional `θ` of `Λ_V` it is injective by the first
  point, since the exponential factor does not vanish; the vacuum is nonzero, so `Θ_vac ≠ 0`.
* For every `f` and every polynomial `P` in the Fock coordinates `ζ`, the theta value of the real
  insertion of the polynomial vector `v_P(y) = P(ζ(y)) e(y)` is
  `θ(v_P ⊗ f) = ∫ P(ζ(y)) Θ(y) exp(-|y|²) dμ_∞(y)`: insert `θ` into the integral of `v_P ⊗ f` and
  split `e(y) = exp(|y|² / 2) exp(-|y|²)`.

## Main definitions

* `TauCeti.WeilData.entireTheta`: `Θ(y) = θ(ϱ(realVec y) f) · exp(|y|² / 2)`.
* `TauCeti.WeilData.entireThetaHom`: the linear map `f ↦ Θ_f`.

## Main results

* `TauCeti.WeilData.eq_zero_of_apply_dataHeisenbergRep_realVec_eq_zero`: if
  `θ(ϱ(realVec y) f) = 0` for every `y`, for a theta functional `θ` of `Λ_V`, then `f = 0`.
* `TauCeti.WeilData.entireTheta_zero`: `Θ(0) = θ(f)`.
* `TauCeti.WeilData.entireTheta_eq_integral`: the integral formula for `Θ`.
* `TauCeti.WeilData.differentiable_entireTheta`: `Θ` is entire.
* `TauCeti.WeilData.entireThetaHom_injective`: `f ↦ Θ_f` is injective for a theta functional.
* `TauCeti.WeilData.entireThetaHom_injective_of_ne_zero`: `f ↦ Θ_f` is injective for every
  nonzero lattice-invariant bounded linear form.
* `TauCeti.WeilData.entireTheta_dataVacuum_ne_zero`: `Θ_vac ≠ 0` for a theta functional.
* `TauCeti.WeilData.map_realIntegrated_polyVector_eq_integral_entireTheta`: the theta value of
  the real insertion of a polynomial vector, `θ(v_P ⊗ f) = ∫ P(ζ(y)) Θ(y) exp(-|y|²) dμ_∞(y)`.

## Attribution

The statements adapt `New.Space.eq_zero_of_apply_realVec_eq_zero`, `New.Space.entireTheta`,
`New.Space.entireTheta_eq_integral`, `New.Space.differentiable_entireTheta` and
`New.Space.theta_integrated_polyVector_eq_integral_entireTheta` in
`grh/src/Lib/Weil/MixedModel/RealTheta.lean` of grh-lean (https://github.com/lsernau/grh-lean,
revision 72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC).
There the vectors are read through a fixed theta functional; here the theta functional, or any
bounded form, is a parameter, and the formula for polynomial vectors is stated for every sign
vector, with `ζ` in place of the conjugate coordinates. The proofs were written independently.
`TauCeti.WeilData.entireTheta_zero` and `TauCeti.WeilData.apply_eq_prod_of_entireTheta_smul`
are adapted from `New.Space.entireTheta_zero` and `New.Space.theta_eq_prod_of_entireTheta_smul` in
`grh/src/New/Derivatives/Vacuum/TightFrames.lean` at the same revision.

The statements `TauCeti.WeilData.entireThetaHom`, `TauCeti.WeilData.entireThetaHom_injective`
and `TauCeti.WeilData.entireTheta_dataVacuum_ne_zero` adapt `New.Space.entireThetaHom`,
`New.Space.injective_entireThetaHom` and `New.Space.entireTheta_vacElem_ne_zero` in
`grh/src/Lib/Weil/Construction/ThetaDictionary.lean` of grh-lean
(https://github.com/lsernau/grh-lean, revision 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache 2.0, Copyright 2026 Anthropic, PBC), with the theta functional as a parameter. There the
vacuum is shown nonzero through its norm; here through its value `1` at `0`.

## References

* V. Bargmann, *On a Hilbert space of analytic functions and an associated integral transform,
  part I*, Comm. Pure Appl. Math. 14 (1961), 187–214.
* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), 143–211.
-/

public section

noncomputable section

open IsDedekindDomain NumberField MeasureTheory Matrix Complex
open scoped NumberField NumberField.AdeleRing ComplexConjugate

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Vanishing at the real points -/

/-- **A vector with vanishing real theta values vanishes**: for a theta functional `θ` of the
rational vectors `Λ_V`, if `θ(ϱ(realVec y) f) = 0` for every `y ∈ ℂ^{Φ × n}`, then `f = 0`. -/
theorem eq_zero_of_apply_dataHeisenbergRep_realVec_eq_zero {s : n → ℤˣ}
    (V : FramedHermitianSpace E s)
    {ν : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range)}
    [MeasurableAdd (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range)]
    [IsFiniteMeasure ν] [ν.IsAddRightInvariant] {θ : W.spaceOfData s →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsThetaFunctional V.rationalVectors ν θ) {f : W.spaceOfData s}
    (hf : ∀ y, θ (W.dataHeisenbergRep s (W.realVec y) f) = 0) : f = 0 := by
  rw [dataHeisenbergRep_eq] at hf
  refine hθ.injective_apply_heisenbergRep (funext fun x ↦ ?_)
  beta_reduce
  rw [map_zero, map_zero]
  obtain ⟨a, b⟩ := x
  -- The theta value vanishes at `(a, x_f⁻¹ γ) = realVec(κ⁻¹(a - x_∞⁻¹ γ)) + x⁻¹ γ`.
  refine V.denseRange_snd_rationalVectors.induction_on b
    (isClosed_eq (by fun_prop) continuous_const) fun γ ↦ ?_
  have hx : ((a, (V.rationalVectors γ).2) : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) =
      W.realVec (W.realCoord.symm (a - (V.rationalVectors γ).1)) + V.rationalVectors γ :=
    Prod.ext (by simp [realVec_apply]) (by simp [realVec_apply])
  rw [hx, hθ.isLatticeInvariant.apply_heisenbergRep_add]
  exact mul_eq_zero_of_right _ (hf _)

/-! ### The entire theta function -/

variable {s : n → ℤˣ}

/-- The **entire theta function** `Θ(y) = θ(ϱ(realVec y) f) · exp(|y|² / 2)` of a vector `f` of
the space of data, read through a bounded form `θ`. It is entire for signs all `+1` and
`pr_∞ f = f` (`TauCeti.WeilData.differentiable_entireTheta`). -/
def entireTheta (θ : W.spaceOfData s →L[ℂ] ℂ) (f : W.spaceOfData s)
    (y : InfinitePlace E × n → ℂ) : ℂ :=
  θ (W.dataHeisenbergRep s (W.realVec y) f) * cexp ((∑ p, (‖y p‖ : ℂ) ^ 2) / 2)

theorem entireTheta_apply (θ : W.spaceOfData s →L[ℂ] ℂ) (f : W.spaceOfData s)
    (y : InfinitePlace E × n → ℂ) :
    W.entireTheta θ f y =
      θ (W.dataHeisenbergRep s (W.realVec y) f) * cexp ((∑ p, (‖y p‖ : ℂ) ^ 2) / 2) :=
  (rfl)

/-- **The theta function at `0`** is the value of `θ`: `Θ_f(0) = θ(f)`. -/
@[simp]
theorem entireTheta_zero (θ : W.spaceOfData s →L[ℂ] ℂ) (f : W.spaceOfData s) :
    W.entireTheta θ f 0 = θ f := by
  simp [entireTheta_apply, realVec_zero, HeisenbergDatum.Representation.zero_apply]

/-- If `Θ_f(c z) = ∏ᵢ Gᵢ(μᵢ ⬝ᵥ z)` for all `z`, then `θ(f) = ∏ᵢ Gᵢ(0)`. -/
theorem apply_eq_prod_of_entireTheta_smul (θ : W.spaceOfData s →L[ℂ] ℂ)
    {f : W.spaceOfData s} {ι : Type*} [Fintype ι] {G : ι → ℂ → ℂ} {c : ℂ}
    {μ : ι → InfinitePlace E × n → ℂ}
    (h : ∀ z, W.entireTheta θ f (c • z) = ∏ i, G i (μ i ⬝ᵥ z)) :
    θ f = ∏ i, G i 0 := by
  simpa using h 0

omit [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n] in
/-- For signs all `+1`, the holomorphic coordinates are the complex conjugates. -/
private theorem holomorphicCoord_one (x : InfinitePlace E × n → ℂ) (p : InfinitePlace E × n) :
    Fock.holomorphicCoord (Fock.blockSign (InfinitePlace E) (1 : n → ℤˣ)) x p = conj (x p) :=
  Fock.holomorphicCoord_apply_of_eq_one rfl

/-- **The integral formula for the entire theta function**: for signs all `+1` and
`pr_∞ f = f`, `Θ(y) = ∫ exp(Σ_p y_p conj w_p) e(w) θ(ϱ(realVec w) f) dμ_∞(w)`. -/
theorem entireTheta_eq_integral (θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ)
    {f : W.spaceOfData 1} (hf : W.projReal 1 f = f) (y : InfinitePlace E × n → ℂ) :
    W.entireTheta θ f y = ∫ w, cexp (∑ p, y p * conj (w p)) *
      Fock.gaussian (InfinitePlace E × n) w * θ (W.dataHeisenbergRep 1 (W.realVec w) f)
        ∂Fock.measure (InfinitePlace E × n) := by
  classical
  have h : θ (W.dataHeisenbergRep 1 (W.realVec y) f) =
      θ (W.dataHeisenbergRep 1 (W.realVec y) (W.projReal 1 f)) := by
    rw [hf]
  rw [entireTheta_apply, h, projReal_apply, ← realIntegrated_heisenbergRep,
    map_realIntegrated_eq_integral_realVec, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  simp only [ReproducingModel.heisenbergRep_apply, ReproducingModel.vacuum_apply, smul_eq_mul,
    Fock.heisenbergDatum_mul_gaussian, holomorphicCoord_one, conj_conj]
  linear_combination (cexp (∑ p, y p * conj (w p)) * Fock.gaussian (InfinitePlace E × n) w *
    θ (W.dataHeisenbergRep 1 (W.realVec w) f)) * Fock.cexp_mul_gaussian y

/-- The integrand of `TauCeti.WeilData.entireTheta_eq_integral`, for `y` within distance `1` of
`y₀`, is bounded by `‖θ‖ ‖f‖ exp(|Φ × n| (‖y₀‖ + 1) ‖w‖) |e(w)|`. -/
private theorem norm_entireTheta_integrand_le (θ : W.spaceOfData s →L[ℂ] ℂ)
    (f : W.spaceOfData s) {y₀ y : InfinitePlace E × n → ℂ} (hy : y ∈ Metric.ball y₀ 1)
    (w : InfinitePlace E × n → ℂ) :
    ‖cexp (∑ p, y p * conj (w p)) * Fock.gaussian (InfinitePlace E × n) w *
        θ (W.dataHeisenbergRep s (W.realVec w) f)‖ ≤
      ‖θ‖ * ‖f‖ * (Real.exp (Fintype.card (InfinitePlace E × n) * (‖y₀‖ + 1) * ‖w‖) *
        ‖Fock.gaussian (InfinitePlace E × n) w‖) := by
  have hy' : ‖y‖ ≤ ‖y₀‖ + 1 := (norm_lt_of_mem_ball hy).le
  have hsum := Fock.norm_phase_le (ε := Fock.blockSign (InfinitePlace E) (1 : n → ℤˣ)) y w
  simp only [holomorphicCoord_one, conj_conj] at hsum
  have hθf : ‖θ (W.dataHeisenbergRep s (W.realVec w) f)‖ ≤ ‖θ‖ * ‖f‖ :=
    (θ.le_opNorm _).trans_eq (by rw [HeisenbergDatum.Representation.norm_apply])
  rw [norm_mul, norm_mul, Complex.norm_exp, mul_comm]
  gcongr
  refine (re_le_norm _).trans (hsum.trans ?_)
  gcongr

/-- **The entire theta function is entire**: for signs all `+1` and `pr_∞ f = f`, the function
`Θ(y) = θ(ϱ(realVec y) f) · exp(|y|² / 2)` is holomorphic on `ℂ^{Φ × n}`. -/
theorem differentiable_entireTheta (θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ)
    {f : W.spaceOfData 1} (hf : W.projReal 1 f = f) :
    Differentiable ℂ (W.entireTheta θ f) := by
  have h := analyticOnNhd_integral_of_dominated (μ := Fock.measure (InfinitePlace E × n))
    isOpen_univ (F := fun y w ↦ cexp (∑ p, y p * conj (w p)) *
      Fock.gaussian (InfinitePlace E × n) w * θ (W.dataHeisenbergRep 1 (W.realVec w) f))
    (fun y _ ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
    (fun y₀ _ ↦ ⟨_, Metric.ball_mem_nhds y₀ one_pos, _,
      (Fock.integrable_exp_mul_norm_gaussian _).const_mul (‖θ‖ * ‖f‖),
      .of_forall fun w y hy ↦ W.norm_entireTheta_integrand_le θ f hy w⟩)
    (.of_forall fun w ↦ (by fun_prop : Differentiable ℂ _).differentiableOn)
  rw [funext (W.entireTheta_eq_integral θ hf)]
  exact fun y ↦ (h y (Set.mem_univ y)).differentiableAt

/-! ### Injectivity of the entire theta map -/

/-- The **entire theta map** `f ↦ Θ_f` on the space of data, for a bounded form `θ`, as a linear
map to functions on `ℂ^{Φ × n}`. -/
def entireThetaHom (θ : W.spaceOfData s →L[ℂ] ℂ) :
    W.spaceOfData s →ₗ[ℂ] (InfinitePlace E × n → ℂ) → ℂ where
  toFun := W.entireTheta θ
  map_add' f g := funext fun y ↦ by
    simp only [entireTheta_apply, map_add, add_mul, Pi.add_apply]
  map_smul' c f := funext fun y ↦ by
    simp only [entireTheta_apply, map_smul, smul_eq_mul, mul_assoc, Pi.smul_apply,
      RingHom.id_apply]

/-- The entire theta map sends `f` to its entire theta function `Θ_f`. -/
@[simp]
theorem entireThetaHom_apply (θ : W.spaceOfData s →L[ℂ] ℂ) (f : W.spaceOfData s) :
    W.entireThetaHom θ f = W.entireTheta θ f :=
  (rfl)

/-- **The entire theta map is injective**: for a theta functional `θ` of the rational vectors
`Λ_V` of a hermitian space `V` with an adelic frame, a vector `f` of the space of data is
determined by its entire theta function `Θ_f`. -/
theorem entireThetaHom_injective (V : FramedHermitianSpace E s)
    {ν : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range)}
    [MeasurableAdd (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range)]
    [IsFiniteMeasure ν] [ν.IsAddRightInvariant] {θ : W.spaceOfData s →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsThetaFunctional V.rationalVectors ν θ) :
    Function.Injective (W.entireThetaHom θ) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf ↦
    W.eq_zero_of_apply_dataHeisenbergRep_realVec_eq_zero V hθ fun y ↦ ?_
  have hy := congrFun hf y
  rw [entireThetaHom_apply, entireTheta_apply, Pi.zero_apply] at hy
  exact (mul_eq_zero.1 hy).resolve_right (Complex.exp_ne_zero _)

/-- **The entire theta map is injective for any nonzero lattice-invariant form**: every nonzero
bounded linear form `θ` invariant under the rational vectors `Λ_V` of a framed hermitian space `V`
is a nonzero scalar multiple of a theta functional, so `f ↦ Θ_f` is injective. -/
theorem entireThetaHom_injective_of_ne_zero (V : FramedHermitianSpace E s)
    {θ : W.spaceOfData s →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant V.rationalVectors θ) (hθ0 : θ ≠ 0) :
    Function.Injective (W.entireThetaHom θ) := by
  obtain ⟨ν, θ₀, _, _, hθ₀⟩ := W.exists_isProbabilityMeasure_isThetaFunctional V
  obtain ⟨k, hk, rfl⟩ := hθ₀.exists_ne_zero_eq_smul (W.isSelfDualLattice_rationalVectors V) hθ hθ0
  intro f₁ f₂ hf
  refine W.entireThetaHom_injective V hθ₀ (funext fun y ↦ ?_)
  have hy := congrFun hf y
  simp only [entireThetaHom_apply, entireTheta_apply, _root_.smul_apply, smul_eq_mul,
    mul_assoc] at hy ⊢
  exact mul_left_cancel₀ hk hy

/-- **The entire theta function of the vacuum is nonzero**: for a theta functional `θ` of the
rational vectors `Λ_V` of a hermitian space `V` with an adelic frame, `Θ_vac ≠ 0`. -/
theorem entireTheta_dataVacuum_ne_zero (V : FramedHermitianSpace E s)
    {ν : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range)}
    [MeasurableAdd (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range)]
    [IsFiniteMeasure ν] [ν.IsAddRightInvariant] {θ : W.spaceOfData s →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsThetaFunctional V.rationalVectors ν θ) :
    W.entireTheta θ (W.dataVacuum s) ≠ 0 := fun h ↦
  W.dataVacuum_ne_zero s <| W.entireThetaHom_injective V hθ <| by
    rw [map_zero, entireThetaHom_apply, h]

/-! ### Theta values of polynomial vectors -/

/-- **Theta values of polynomial vectors through the entire theta function**: for a polynomial
`P` in the Fock coordinates `ζ` of the real places, the theta value of the real insertion
`v_P ⊗ f` of the polynomial vector `v_P(y) = P(ζ(y)) e(y)` is
`θ(v_P ⊗ f) = ∫ P(ζ(y)) Θ(y) exp(-|y|²) dμ_∞(y)`. For signs all `+1`, `ζ(y) = conj y`
(`TauCeti.Fock.holomorphicCoord_apply_of_eq_one`). -/
theorem map_realIntegrated_polyVector_eq_integral_entireTheta [DecidableEq (InfinitePlace E)]
    (θ : W.spaceOfData s →L[ℂ] ℂ) (P : MvPolynomial (InfinitePlace E × n) ℂ)
    (f : W.spaceOfData s) :
    θ (W.realIntegrated s (Fock.polyVector (Fock.blockSign (InfinitePlace E) s) P) f) =
      ∫ y, MvPolynomial.eval (Fock.holomorphicCoord (Fock.blockSign (InfinitePlace E) s) y) P *
        W.entireTheta θ f y * cexp (-∑ p, (‖y p‖ : ℂ) ^ 2)
          ∂Fock.measure (InfinitePlace E × n) := by
  rw [map_realIntegrated_eq_integral_realVec]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  -- `e(y) = exp(|y|² / 2) exp(-|y|²)`.
  have h : Fock.gaussian (InfinitePlace E × n) y =
      cexp ((∑ p, (‖y p‖ : ℂ) ^ 2) / 2) * cexp (-∑ p, (‖y p‖ : ℂ) ^ 2) := by
    rw [Fock.gaussian_apply, ← Complex.exp_add]
    congr 1
    ring
  simp only [Fock.polyVector_apply, entireTheta_apply, smul_eq_mul, h]
  ring

end TauCeti.WeilData
