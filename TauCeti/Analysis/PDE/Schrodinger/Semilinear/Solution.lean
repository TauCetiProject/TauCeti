/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Schrodinger.Basic
public import TauCeti.Analysis.PDE.Semilinear.PowerNonlinearity.Basic
import TauCeti.Analysis.PDE.Schrodinger.MixedNorm
import TauCeti.Analysis.PDE.Schrodinger.WeakSolution
import TauCeti.MeasureTheory.Function.Lp.Integral.Functional
import TauCeti.MeasureTheory.Function.Lp.MixedNorm

/-!
# Solutions of the nonlinear Schrödinger equation

On a finite-dimensional real inner product space `E` of dimension `d`, consider the nonlinear
Schrödinger equation with a power nonlinearity

`i∂ₜu + Δu = μ|u|^α u`,

for complex-valued `u`, with `α > 0` and `μ > 0` (defocusing) or `μ < 0` (focusing). Its solutions
forward in time are curves `u` in `L²(E, ℂ)` on a time interval `[0, T)`
(`TauCeti.IsNLSSolution`):

* `u` is continuous with values in `L²`;
* `u` lies in `L^q(0, T'; L^{α+2})` for every `T' < T`, where `q = 4(α + 2)/(dα)`
  (`TauCeti.NLS.strichartzExponent`) is the time exponent that makes `(q, α + 2)` a Strichartz
  pair, `2/q + d/(α + 2) = d/2`;
* `u` satisfies the equation against Schwartz functions: for every `φ ∈ 𝓢(E, ℂ)` and
  `t ∈ [0, T)`,

  `⟪φ, u(t)⟫ = ⟪φ, u(0)⟫ + i (∫₀ᵗ ⟪Δφ, u(s)⟫ ds - ∫₀ᵗ ∫ ⟪φ(x), g(u(s, x))⟫ dx ds)`,

  where `g(z) = μ|z|^α z` is the power nonlinearity
  `TauCeti.Semilinear.powerNonlinearity μ (α + 1)`.

For smooth `u` the last identity differentiates to `∂ₜu = iΔu - ig(u)`, which is the equation;
with `-i` in place of `i` it would be the conjugate equation `i∂ₜu - Δu = -g(u)`.

The free equation, `μ = 0`, tests the notion: its solutions on `[0, T)` are exactly the free
evolutions `S(t) u(0)` of the Schrödinger group `S(t) = exp(itΔ)`
(`TauCeti.isNLSSolution_zero_left_iff`), in the range `(d - 2)α ≤ 4` of powers where `(q, α + 2)`
is admissible and the Strichartz estimate puts `S(t) f` in `L^q(ℝ; L^{α+2})`
(`TauCeti.NLS.exists_eLpNorm_eLpNorm_schrodingerPropagator_strichartzExponent_le`).

## Main declarations

* `TauCeti.NLS.strichartzExponent E α`: the exponent `q = 4(α + 2)/(dα)`, with
  `2/q + d/(α + 2) = d/2` (`TauCeti.NLS.two_div_strichartzExponent_add`); `q ≥ 2` exactly when
  `(d - 2)α ≤ 4` (`TauCeti.NLS.two_le_strichartzExponent_iff`), `q > α + 2` exactly when `dα < 4`
  (`TauCeti.NLS.add_two_lt_strichartzExponent_iff`), and `q = α + 2` at the mass-critical power
  `dα = 4` (`TauCeti.NLS.strichartzExponent_eq_add_two`). For `(d - 2)α ≤ 4` the pair
  `(q, α + 2)` satisfies all the hypotheses of the Strichartz estimates
  (`TauCeti.NLS.admissible_ofReal_strichartzExponent`).
* `TauCeti.IsNLSSolution μ α T u`: `u` is a solution on `[0, T)`. It restricts to every shorter
  interval (`TauCeti.IsNLSSolution.mono`) and depends only on the values of `u` on `[0, T)`
  (`TauCeti.IsNLSSolution.congr`).
* `TauCeti.isNLSSolution_zero`: the zero curve is a solution, for every `μ` and `α`.
* `TauCeti.isNLSSolution_schrodingerPropagator`: for `(d - 2)α ≤ 4`, the free evolution `S(t) f`
  is a solution of the free equation on every `[0, T)`.
* `TauCeti.IsNLSSolution.eqOn_schrodingerPropagator`: every solution of the free equation is the
  free evolution of its initial value.

## References

* T. Cazenave, *Semilinear Schrödinger Equations*, Courant Lecture Notes in Mathematics 10, AMS,
  2003: Definition 3.1.1 (weak `H¹` solutions) and Theorem 4.6.1 (solutions in
  `C([0, T); L²) ∩ L^q_loc L^{α+2}`).
* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Section 3.2 (strong and weak solutions).
-/

public section

noncomputable section

open MeasureTheory Set Module
open scoped ENNReal NNReal InnerProductSpace Laplacian SchwartzMap

namespace TauCeti

namespace NLS

/-! ### The time exponent of the solution class -/

section Exponent

variable (E : Type*) [AddCommGroup E] [Module ℝ E]

/-- The **Strichartz time exponent** `q = 4(α + 2)/(dα)` of the nonlinear Schrödinger equation
with the power `α`, in dimension `d = finrank ℝ E`: the exponent for which `(q, α + 2)` satisfies
the scaling relation `2/q + d/(α + 2) = d/2` of the Strichartz estimates for the Schrödinger
group (`TauCeti.NLS.two_div_strichartzExponent_add`). It is `0` when `α = 0` or `d = 0`. -/
def strichartzExponent (α : ℝ) : ℝ :=
  4 * (α + 2) / (finrank ℝ E * α)

/-- The defining formula `q = 4(α + 2)/(dα)`. -/
theorem strichartzExponent_def (α : ℝ) :
    strichartzExponent E α = 4 * (α + 2) / (finrank ℝ E * α) :=
  (rfl)

variable {E} {α : ℝ}

/-- The scaling relation `2/q + d/(α + 2) = d/2` of the pair `(q, α + 2)`. -/
theorem two_div_strichartzExponent_add (hα : α + 2 ≠ 0) :
    2 / strichartzExponent E α + finrank ℝ E / (α + 2) = finrank ℝ E / 2 := by
  rw [strichartzExponent_def]
  field_simp
  ring

/-- The exponent is nonnegative for every power `α ≥ 0`. -/
theorem strichartzExponent_nonneg (hα : 0 ≤ α) : 0 ≤ strichartzExponent E α := by
  rw [strichartzExponent_def]
  positivity

/-- The exponent is positive for every power `α > 0`, in positive dimension. -/
theorem strichartzExponent_pos (hα : 0 < α) (hE : 0 < finrank ℝ E) :
    0 < strichartzExponent E α := by
  rw [strichartzExponent_def]
  positivity

/-- `q ≥ 2` exactly when `(d - 2)α ≤ 4`: the pair `(q, α + 2)` is admissible exactly for the
`H¹`-subcritical and `H¹`-critical powers. -/
theorem two_le_strichartzExponent_iff (hα : 0 < α) (hE : 0 < finrank ℝ E) :
    2 ≤ strichartzExponent E α ↔ ((finrank ℝ E : ℝ) - 2) * α ≤ 4 := by
  rw [strichartzExponent_def, le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- `q = 2`, the endpoint, exactly at the `H¹`-critical power `(d - 2)α = 4`. -/
theorem strichartzExponent_eq_two_iff (hE : 0 < finrank ℝ E) :
    strichartzExponent E α = 2 ↔ ((finrank ℝ E : ℝ) - 2) * α = 4 := by
  rw [strichartzExponent_def]
  rcases eq_or_ne α 0 with rfl | hα
  · simp
  · have hd : (finrank ℝ E : ℝ) ≠ 0 := by positivity
    rw [div_eq_iff (mul_ne_zero hd hα)]
    constructor <;> intro h <;> linarith

/-- `q > α + 2` exactly when `dα < 4`, the `L²`-subcritical powers. -/
theorem add_two_lt_strichartzExponent_iff (hα : 0 < α) (hE : 0 < finrank ℝ E) :
    α + 2 < strichartzExponent E α ↔ finrank ℝ E * α < 4 := by
  rw [strichartzExponent_def, lt_div_iff₀ (by positivity),
    mul_comm (4 : ℝ), mul_lt_mul_iff_right₀ (by positivity)]

/-- `q ≥ α + 2` exactly when `dα ≤ 4`, the `L²`-subcritical and critical powers. -/
theorem add_two_le_strichartzExponent_iff (hα : 0 < α) (hE : 0 < finrank ℝ E) :
    α + 2 ≤ strichartzExponent E α ↔ finrank ℝ E * α ≤ 4 := by
  rw [strichartzExponent_def, le_div_iff₀ (by positivity),
    mul_comm (4 : ℝ), mul_le_mul_iff_right₀ (by positivity)]

/-- At the `L²`-critical power `dα = 4` the two exponents agree: `q = α + 2`. -/
theorem strichartzExponent_eq_add_two (h : finrank ℝ E * α = 4) :
    strichartzExponent E α = α + 2 := by
  rw [strichartzExponent_def, h]
  ring

/-- The scaling relation of the pair `(q, α + 2)` for extended exponents, in the form of the
hypothesis of the Strichartz estimates for the Schrödinger group. -/
theorem two_mul_toReal_inv_ofReal_strichartzExponent_add (hα : 0 ≤ α) :
    2 * ((ENNReal.ofReal (strichartzExponent E α))⁻¹).toReal +
      finrank ℝ E * ((ENNReal.ofReal (α + 2))⁻¹).toReal = finrank ℝ E / 2 := by
  rw [ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_ofReal (strichartzExponent_nonneg hα),
    ENNReal.toReal_ofReal (by positivity),
    ← two_div_strichartzExponent_add (E := E) (α := α) (by positivity)]
  ring

/-- The exponent `α + 2` exceeds `2` for every power `α > 0`. -/
theorem two_lt_ofReal_add_two (hα : 0 < α) : 2 < ENNReal.ofReal (α + 2) := by
  rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  linarith

/-- For `α > 0`, `d ≥ 1` and `(d - 2)α ≤ 4`, the extended exponent `q` is at least `2`. -/
theorem two_le_ofReal_strichartzExponent (hα : 0 < α) (hE : 0 < finrank ℝ E)
    (hαd : ((finrank ℝ E : ℝ) - 2) * α ≤ 4) : 2 ≤ ENNReal.ofReal (strichartzExponent E α) := by
  rw [← ENNReal.ofReal_ofNat 2]
  exact ENNReal.ofReal_le_ofReal ((two_le_strichartzExponent_iff hα hE).2 hαd)

/-- At the endpoint `q = 2` the power is `H¹`-critical, `(d - 2)α = 4`, so `d ≥ 3`. -/
theorem two_lt_finrank_of_ofReal_strichartzExponent_eq_two (hα : 0 < α)
    (hq : ENNReal.ofReal (strichartzExponent E α) = 2) : 2 < finrank ℝ E := by
  -- For `d = 0` the exponent is `0`, not `2`.
  have hE : 0 < finrank ℝ E := Nat.pos_of_ne_zero fun h ↦ by
    simp [strichartzExponent_def, h] at hq
  rw [← ENNReal.ofReal_ofNat 2,
    ENNReal.ofReal_eq_ofReal_iff (strichartzExponent_nonneg hα.le) zero_le_two,
    strichartzExponent_eq_two_iff hE] at hq
  have hd : 0 < (finrank ℝ E : ℝ) - 2 :=
    (mul_pos_iff_of_pos_right hα).1 (hq.symm ▸ (four_pos : (0 : ℝ) < 4))
  exact_mod_cast sub_pos.1 hd

/-- **The pair `(q, α + 2)` is admissible.** For `α > 0`, `d ≥ 1` and `(d - 2)α ≤ 4` the extended
exponents `q = 4(α + 2)/(dα)` and `α + 2` satisfy the hypotheses of the Strichartz estimates:
`q ≥ 2`, `d ≥ 3` at the endpoint `q = 2`, and the scaling relation. Both are Hölder conjugate to
their conjugate exponents, which are the exponents of the dual Strichartz space. -/
theorem admissible_ofReal_strichartzExponent (hα : 0 < α) (hE : 0 < finrank ℝ E)
    (hαd : ((finrank ℝ E : ℝ) - 2) * α ≤ 4) :
    2 ≤ ENNReal.ofReal (strichartzExponent E α) ∧
      (ENNReal.ofReal (strichartzExponent E α) = 2 → 2 < finrank ℝ E) ∧
      2 * ((ENNReal.ofReal (strichartzExponent E α))⁻¹).toReal +
        finrank ℝ E * ((ENNReal.ofReal (α + 2))⁻¹).toReal = finrank ℝ E / 2 ∧
      (ENNReal.ofReal (strichartzExponent E α)).conjExponent.HolderConjugate
        (ENNReal.ofReal (strichartzExponent E α)) ∧
      (ENNReal.ofReal (α + 2)).conjExponent.HolderConjugate (ENNReal.ofReal (α + 2)) :=
  have hq := two_le_ofReal_strichartzExponent hα hE hαd
  ⟨hq, two_lt_finrank_of_ofReal_strichartzExponent_eq_two hα,
    two_mul_toReal_inv_ofReal_strichartzExponent_add hα.le,
    (ENNReal.HolderConjugate.conjExponent (one_le_two.trans hq)).symm,
    (ENNReal.HolderConjugate.conjExponent (one_le_two.trans (two_lt_ofReal_add_two hα).le)).symm⟩

/-- Outside the range `α > 0`, `d > 0`, one of the exponents `q` and `α + 2` is not positive. -/
theorem ofReal_strichartzExponent_eq_zero_or (h : ¬(0 < α ∧ 0 < finrank ℝ E)) :
    ENNReal.ofReal (strichartzExponent E α) = 0 ∨ ENNReal.ofReal (α + 2) = 0 := by
  simp only [ENNReal.ofReal_eq_zero]
  rcases le_or_gt (α + 2) 0 with h2 | h2
  · exact .inr h2
  refine .inl ?_
  rw [strichartzExponent_def]
  refine div_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with hE | hE
  · simp [hE]
  · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 fun hα ↦ h ⟨hα, hE⟩)

end Exponent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {α : ℝ}

/-- **The Strichartz estimate in the exponents of the nonlinear Schrödinger equation.** For
`(d - 2)α ≤ 4` there is `C` such that for every `f ∈ L²(E)`,

`‖S(t) f‖_{L^q(ℝ; L^{α+2})} ≤ C ‖f‖₂`, with `q = 4(α + 2)/(dα)`.

For `α > 0` and `d ≥ 1` this is the Strichartz estimate at the admissible pair `(q, α + 2)`;
otherwise one of the exponents is `0` and the left-hand side vanishes. -/
theorem exists_eLpNorm_eLpNorm_schrodingerPropagator_strichartzExponent_le
    (hαd : ((finrank ℝ E : ℝ) - 2) * α ≤ 4) :
    ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 (volume : Measure E),
      eLpNorm (fun t ↦ eLpNorm (schrodingerPropagator ℂ t f) (ENNReal.ofReal (α + 2)) volume)
        (ENNReal.ofReal (strichartzExponent E α)) volume ≤ C * ‖f‖ₑ := by
  by_cases h : 0 < α ∧ 0 < finrank ℝ E
  · obtain ⟨hα, hE⟩ := h
    exact TauCeti.exists_eLpNorm_eLpNorm_schrodingerPropagator_le hE
      (two_le_ofReal_strichartzExponent hα hE hαd)
      (two_lt_finrank_of_ofReal_strichartzExponent_eq_two hα)
      (two_mul_toReal_inv_ofReal_strichartzExponent_add hα.le)
  · refine ⟨0, fun f ↦ le_of_eq_of_le ?_ zero_le⟩
    rcases ofReal_strichartzExponent_eq_zero_or h with hq | hr
    · rw [hq]
      exact eLpNorm_exponent_zero (((continuous_phasePropagator_apply laplacianSymbol
        f).aestronglyMeasurable.aemeasurable_eLpNorm_Lp .rfl _).aestronglyMeasurable)
    · simp [hr, eLpNorm_exponent_zero (Lp.aestronglyMeasurable _)]

end NLS

open NLS

/-! ### Solutions -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `u` is a **solution** of the nonlinear Schrödinger equation `i∂ₜu + Δu = μ|u|^α u` on the time
interval `[0, T)`:

* `u` is continuous on `[0, T)` with values in `L²`;
* `u ∈ L^q(0, T'; L^{α+2})` for every `T' < T`, with `q = 4(α + 2)/(dα)`
  (`TauCeti.NLS.strichartzExponent`): the mixed norm `‖t ↦ ‖u(t)‖_{L^{α+2}}‖_{L^q(0, T')}` is
  finite;
* for every Schwartz function `φ` and `t ∈ [0, T)`,
  `⟪φ, u(t)⟫ = ⟪φ, u(0)⟫ + i (∫₀ᵗ ⟪Δφ, u(s)⟫ ds - ∫₀ᵗ ∫ ⟪φ(x), g(u(s, x))⟫ dx ds)`,
  where `g(z) = μ|z|^α z` is `TauCeti.Semilinear.powerNonlinearity μ (α + 1)`.

The condition constrains `u` on `[0, T)` only (`TauCeti.IsNLSSolution.congr`), and it holds for
every `u` when `T ≤ 0` (`TauCeti.isNLSSolution_of_nonpos`). The two integrals of the nonlinear term
are Bochner integrals, which are `0` where their integrand is not integrable. -/
@[mk_iff]
structure IsNLSSolution (μ α T : ℝ) (u : ℝ → Lp ℂ 2 (volume : Measure E)) : Prop where
  continuousOn : ContinuousOn u (Ico 0 T)
  eLpNorm_eLpNorm_lt_top : ∀ T' < T,
    eLpNorm (fun t ↦ eLpNorm (u t) (ENNReal.ofReal (α + 2)) volume)
      (ENNReal.ofReal (strichartzExponent E α)) (volume.restrict (Ico 0 T')) < ∞
  inner_toLp_eq : ∀ φ : 𝓢(E, ℂ), ∀ t ∈ Ico 0 T,
    ⟪φ.toLp 2, u t⟫_ℂ = ⟪φ.toLp 2, u 0⟫_ℂ + Complex.I *
      ((∫ s in Ioc 0 t, ⟪(Δ φ).toLp 2, u s⟫_ℂ) -
        ∫ s in Ioc 0 t, ∫ x, ⟪φ x, Semilinear.powerNonlinearity μ (α + 1) ((u s : E → ℂ) x)⟫_ℂ)

variable {μ α T : ℝ} {u v : ℝ → Lp ℂ 2 (volume : Measure E)}

/-- A solution on `[0, T)` is one on `[0, T')` for every `T' ≤ T`. -/
theorem IsNLSSolution.mono (hu : IsNLSSolution μ α T u) {T' : ℝ} (hT : T' ≤ T) :
    IsNLSSolution μ α T' u :=
  have hsub : Ico 0 T' ⊆ Ico 0 T := Ico_subset_Ico_right hT
  ⟨hu.continuousOn.mono hsub, fun T'' hT'' ↦ hu.eLpNorm_eLpNorm_lt_top T'' (hT''.trans_le hT),
    fun φ t ht ↦ hu.inner_toLp_eq φ t (hsub ht)⟩

/-- Being a solution on `[0, T)` depends only on the values of the curve on `[0, T)`. -/
theorem IsNLSSolution.congr (hu : IsNLSSolution μ α T u) (huv : EqOn u v (Ico 0 T)) :
    IsNLSSolution μ α T v := by
  refine ⟨hu.continuousOn.congr huv.symm, fun T' hT' ↦ ?_, fun φ t ht ↦ ?_⟩
  · refine (eLpNorm_congr_ae ?_).trans_lt (hu.eLpNorm_eLpNorm_lt_top T' hT')
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    rw [huv (Ico_subset_Ico_right hT'.le ht)]
  · have hs (s : ℝ) (hs : s ∈ Ioc 0 t) : v s = u s := (huv ⟨hs.1.le, hs.2.trans_lt ht.2⟩).symm
    have h₁ : ∫ s in Ioc 0 t, ⟪(Δ φ).toLp 2, v s⟫_ℂ = ∫ s in Ioc 0 t, ⟪(Δ φ).toLp 2, u s⟫_ℂ :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs' ↦ by simp only [hs s hs']
    have h₂ : ∫ s in Ioc 0 t,
          ∫ x, ⟪φ x, Semilinear.powerNonlinearity μ (α + 1) ((v s : E → ℂ) x)⟫_ℂ =
        ∫ s in Ioc 0 t,
          ∫ x, ⟪φ x, Semilinear.powerNonlinearity μ (α + 1) ((u s : E → ℂ) x)⟫_ℂ :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs' ↦ by simp only [hs s hs']
    rw [h₁, h₂, ← huv ht, ← huv ⟨le_rfl, ht.1.trans_lt ht.2⟩]
    exact hu.inner_toLp_eq φ t ht

/-- On an empty time interval, `T ≤ 0`, every curve is a solution. -/
theorem isNLSSolution_of_nonpos (hT : T ≤ 0) : IsNLSSolution μ α T u := by
  have hI : Ico 0 T = ∅ := Ico_eq_empty (not_lt.2 hT)
  refine ⟨hI ▸ continuousOn_empty u, fun T' hT' ↦ ?_, fun φ t ht ↦ by simp [hI] at ht⟩
  rw [Ico_eq_empty (not_lt.2 (hT'.le.trans hT)), Measure.restrict_empty, eLpNorm_measure_zero]
  exact ENNReal.zero_lt_top

/-- The zero curve is a solution of the nonlinear Schrödinger equation, for every coupling `μ`
and power `α`. -/
@[simp]
theorem isNLSSolution_zero (μ α T : ℝ) :
    IsNLSSolution μ α T (0 : ℝ → Lp ℂ 2 (volume : Measure E)) := by
  refine ⟨continuousOn_const, fun T' _ ↦ ?_, fun φ t _ ↦ ?_⟩
  · exact (eLpNorm_eLpNorm_eq_zero_of_ae_eq_zero (.of_forall fun _ ↦ rfl)).trans_lt
      ENNReal.zero_lt_top
  · have hg : ∫ x, ⟪φ x, Semilinear.powerNonlinearity μ (α + 1)
        (((0 : Lp ℂ 2 (volume : Measure E)) : E → ℂ) x)⟫_ℂ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure E)] with x hx
      rw [hx, Pi.zero_apply, Semilinear.powerNonlinearity_zero, inner_zero_right]
    simp only [Pi.zero_apply, hg, inner_zero_right, integral_zero, sub_zero, mul_zero, add_zero]

/-- **Free evolutions are solutions of the free equation.** For `(d - 2)α ≤ 4`, the free evolution
`S(t) f` of `f ∈ L²` is a solution of `i∂ₜu + Δu = 0` on every `[0, T)`: it lies in
`L^q(ℝ; L^{α+2})` by the Strichartz estimate. -/
theorem isNLSSolution_schrodingerPropagator (hαd : ((finrank ℝ E : ℝ) - 2) * α ≤ 4)
    (f : Lp ℂ 2 (volume : Measure E)) (T : ℝ) :
    IsNLSSolution 0 α T fun t ↦ schrodingerPropagator ℂ t f := by
  refine ⟨(continuous_phasePropagator_apply laplacianSymbol f).continuousOn, fun T' _ ↦ ?_,
    fun φ t ht ↦ ?_⟩
  · obtain ⟨C, hC⟩ := NLS.exists_eLpNorm_eLpNorm_schrodingerPropagator_strichartzExponent_le hαd
    exact ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hC f)).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top)
  · simp only [Semilinear.powerNonlinearity_zero_left, inner_zero_right, integral_zero, sub_zero,
      phasePropagator_zero]
    exact inner_toLp_schrodingerPropagator f φ ht.1

/-- **Solutions of the free equation are free evolutions.** A solution of `i∂ₜu + Δu = 0` on
`[0, T)` is `u(t) = S(t) u(0)` there. -/
theorem IsNLSSolution.eqOn_schrodingerPropagator (hu : IsNLSSolution 0 α T u) :
    EqOn u (fun t ↦ schrodingerPropagator ℂ t (u 0)) (Ico 0 T) := by
  intro t₀ ht₀
  have hsub : Icc 0 t₀ ⊆ Ico 0 T := fun t ht ↦ ⟨ht.1, ht.2.trans_lt ht₀.2⟩
  refine eqOn_of_forall_inner_toLp_sub_I_mul_setIntegral_inner_toLp_laplacian_eq
    (hu.continuousOn.mono hsub)
    (continuous_phasePropagator_apply laplacianSymbol (u 0)).continuousOn
    (fun φ t ht ↦ ?_) ⟨ht₀.1, le_rfl⟩
  rw [hu.inner_toLp_eq φ t (hsub ht), inner_toLp_schrodingerPropagator (u 0) φ ht.1]
  simp only [Semilinear.powerNonlinearity_zero_left, inner_zero_right, integral_zero, sub_zero]
  ring

/-- **The solutions of the free equation are the free evolutions.** For `(d - 2)α ≤ 4`, a curve
`u` is a solution of `i∂ₜu + Δu = 0` on `[0, T)` exactly when `u(t) = S(t) u(0)` there. -/
theorem isNLSSolution_zero_left_iff (hαd : ((finrank ℝ E : ℝ) - 2) * α ≤ 4) :
    IsNLSSolution 0 α T u ↔ EqOn u (fun t ↦ schrodingerPropagator ℂ t (u 0)) (Ico 0 T) :=
  ⟨fun hu ↦ hu.eqOn_schrodingerPropagator,
    fun h ↦ (isNLSSolution_schrodingerPropagator hαd (u 0) T).congr h.symm⟩

end TauCeti
