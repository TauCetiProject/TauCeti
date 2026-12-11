/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.WeakSolution
public import TauCeti.Analysis.Sobolev.BesselPotential.Energy.Basic
import TauCeti.Analysis.PDE.Incompressible.LinearStokes.SobolevEnergy
import TauCeti.Analysis.PDE.Incompressible.Planar.StrongSolution
import TauCeti.Analysis.PDE.Incompressible.Tensor
import TauCeti.Analysis.Sobolev.BesselPotential.Energy.Bounds
import TauCeti.MeasureTheory.Function.Lp.Basic
import Mathlib.MeasureTheory.Function.Holder

/-!
# Persistence of `Hˢ` regularity for the Navier–Stokes equations in the plane

Let `E` have dimension two, `ν > 0`, `a < b`, and let `u` be a weak solution of the Navier–Stokes
equations on `(a, b)` with no force and initial value `u₀ ∈ H¹_σ(E)`. If `u₀ ∈ Hˢ` for some
`s ≥ 1`, then the solution stays in `Hˢ` on `[a, b]`: its continuous representative `w` satisfies

`sup_{t ∈ [a, b]} ‖w(t)‖_{Hˢ} < ∞` and `∫ₐᵇ ‖u(t)‖²_{H^{s+1}} dt < ∞`

(`TauCeti.IsNavierStokesWeakSolution.exists_besselEnergy_le_of_finrank_eq_two`, with the `Hˢ`
energies `TauCeti.besselEnergy`; in terms of Mathlib's Bessel-potential spaces,
`TauCeti.IsNavierStokesWeakSolution.exists_memSobolev_of_finrank_eq_two`). Since `b` is
arbitrary, the solution stays in `Hˢ` for all time. For `s = 0` this is the energy inequality.

## The argument

The solution solves the linear Stokes system with the matrix force `F = -u ⊗ u`
(`TauCeti.IsNavierStokesWeakSolution.isLinearStokesSolution`), so the linear `Hˢ` estimate
`TauCeti.IsLinearStokesSolution.besselEnergy_add_mul_lintegral_le` bounds `sup_t ‖w(t)‖²_{Hˢ}`
and `∫ ‖u‖²_{H^{s+1}}` as soon as the columns `F bᵢ = -uᵢ u` lie in `L²(a, b; Hˢ)`. By the tame
product estimate and `H^σ ⊆ L^∞` for `σ > 1` (`TauCeti.exists_besselEnergy_le_mul`),

`‖uᵢ u‖²_{Hˢ} ≤ K ‖u‖²_{H^σ} ‖u‖²_{Hˢ}`.

* For `1 ≤ s ≤ 3/2`, take `σ = 3/2`: by interpolation
  `‖u‖²_{H^{3/2}} ‖u‖²_{Hˢ} ≤ ‖u‖⁴_{H^{3/2}} ≤ ‖u‖²_{H¹} ‖u‖²_{H²}`, and planar weak solutions are
  strong (`TauCeti.IsNavierStokesWeakSolution.isNavierStokesStrongSolution_of_finrank_eq_two`):
  `‖u‖_{H¹}` is bounded and `‖u‖²_{H²} ≤ 2 ‖u‖² + 2 (2π)⁻⁴ ‖Δu‖²` is integrable
  (`TauCeti.besselEnergy_two_le`).
* For `s > 3/2`, take `σ = max (3/2) (s - 1)`, at which the bounds are known by induction:
  `‖u‖_{H^σ}` is bounded and `‖u‖²_{Hˢ} ≤ ‖u‖²_{H^{σ+1}}` is integrable.

## References

* J. Bedrossian and V. Vicol, *The Mathematical Analysis of the Incompressible Euler and
  Navier–Stokes Equations: An Introduction*, Graduate Studies in Mathematics 225, American
  Mathematical Society, 2022, Theorem 4.5 for planar weak solutions with no force, and
  Theorems 2.1 and 3.2 for the `Hˢ` energy estimates.
* T. Kato and G. Ponce, *Commutator estimates and the Euler and Navier–Stokes equations*, Comm.
  Pure Appl. Math. **41** (1988), 891–907, for the product estimate in `Hˢ`.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set Module ContinuousLinearMap Real Filter
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
open SolenoidalW1p

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {ν a b : ℝ} {u : ℝ → SolenoidalW1p E 2 (volume : Measure E)}
  {w : ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule}

/-- The `Hˢ` bounds on `[a, b]`: `‖w(t)‖²_{Hˢ}` is bounded and `‖u‖²_{H^{s+1}}` is integrable. -/
private def HsBound (u : ℝ → SolenoidalW1p E 2 (volume : Measure E))
    (w : ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule) (a b s : ℝ) : Prop :=
  ∃ C : ℝ≥0, (∀ t ∈ Icc a b, besselEnergy s (w t : Lp E 2 (volume : Measure E)) ≤ C) ∧
    ∫⁻ r in Ioo a b, besselEnergy (s + 1) (toLpL E 2 volume (u r) : Lp E 2 (volume : Measure E))
      ≤ C

/-- A property of the continuous representative `w` on `[a, b]` holds for `u` almost everywhere on
`(a, b)`. -/
private theorem ae_of_forall_mem_Icc
    (hae : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    {P : (solenoidalLp E 2 (volume : Measure E)).toSubmodule → Prop} (hP : ∀ t ∈ Icc a b, P (w t)) :
    ∀ᵐ r ∂volume.restrict (Ioo a b), P (toLpL E 2 volume (u r)) := by
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with r hr hr'
  rw [hr]
  exact hP r (Ioo_subset_Icc_self hr')

/-- The `Hˢ` bounds for the linear Stokes system with no force `f`, when the columns of the matrix
force `F` lie in `L²(a, b; Hˢ)`. -/
private theorem hsBound_of_lintegral_ne_top {F : ℝ → Lp (E →L[ℝ] E) 2 (volume : Measure E)}
    (h : IsLinearStokesSolution ν 0 F a b u) (hν : 0 < ν) (hab : a ≤ b)
    (hF : MemLp F 2 (volume.restrict (Ioo a b))) (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w) {s : ℝ}
    (h₀ : besselEnergy s (w a : Lp E 2 (volume : Measure E)) ≠ ∞)
    (hFs : ∫⁻ r in Ioo a b, ∑ i, besselEnergy s
      ((apply ℝ E (stdOrthonormalBasis ℝ E i)).compLp (F r)) ≠ ∞) :
    HsBound u w a b s := by
  set bE := stdOrthonormalBasis ℝ E
  set A := besselEnergy s (w a : Lp E 2 (volume : Measure E)) + ENNReal.ofReal ν⁻¹ *
    ∫⁻ r in Ioo a b, ∑ i, besselEnergy s ((apply ℝ E (bE i)).compLp (F r))
  have hA : A ≠ ∞ := ENNReal.add_ne_top.2 ⟨h₀, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFs⟩
  have hest (t : ℝ) (ht : t ∈ Icc a b) :=
    (h.besselEnergy_add_mul_lintegral_le hν hF hw hae bE s ht).trans
    (add_le_add le_rfl (mul_le_mul_right (lintegral_mono_set (Ioo_subset_Ioo_right ht.2)) _) :
      _ ≤ A)
  have hsup (t : ℝ) (ht : t ∈ Icc a b) : besselEnergy s (w t : Lp E 2 (volume : Measure E)) ≤ A :=
    le_self_add.trans (hest t ht)
  set G := ∫⁻ r in Ioo a b, ∑ i, besselEnergy s
    ((apply ℝ E (bE i)).compLp (weakFDerivL E 2 volume (u r)))
  have hG : G ≤ A / ENNReal.ofReal ν := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hν).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact le_add_self.trans (hest b (right_mem_Icc.2 hab))
  have hu : ∀ᵐ r ∂volume.restrict (Ioo a b),
      besselEnergy s (toLpL E 2 volume (u r) : Lp E 2 (volume : Measure E)) ≤ A :=
    ae_of_forall_mem_Icc hae (P := fun v ↦ besselEnergy s (v : Lp E 2 (volume : Measure E)) ≤ A)
      hsup
  set c := ENNReal.ofReal ((2 * π) ^ 2)⁻¹
  set B := A + A * volume (Ioo a b) + c * (A / ENNReal.ofReal ν)
  have hB : B ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hA, ENNReal.mul_ne_top hA
    measure_Ioo_lt_top.ne⟩, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.div_ne_top hA (ENNReal.ofReal_pos.2 hν).ne')⟩
  refine ⟨B.toNNReal, fun t ht ↦ ?_, ?_⟩ <;> rw [ENNReal.coe_toNNReal hB]
  · exact (hsup t ht).trans (le_self_add.trans le_self_add)
  calc ∫⁻ r in Ioo a b, besselEnergy (s + 1) (toLpL E 2 volume (u r) : Lp E 2 (volume : Measure E))
      = ∫⁻ r in Ioo a b, (besselEnergy s (toLpL E 2 volume (u r) : Lp E 2 (volume : Measure E)) +
          c * ∑ i, besselEnergy s ((apply ℝ E (bE i)).compLp (weakFDerivL E 2 volume (u r)))) :=
        lintegral_congr fun r ↦ besselEnergy_add_one bE s (SolenoidalW1p.hasWeakFDerivOn (u r))
    _ ≤ ∫⁻ r in Ioo a b, (A + c * ∑ i, besselEnergy s
          ((apply ℝ E (bE i)).compLp (weakFDerivL E 2 volume (u r)))) :=
        lintegral_mono_ae (hu.mono fun r hr ↦ by gcongr)
    _ = A * volume (Ioo a b) + c * G := by
        rw [lintegral_add_left measurable_const, setLIntegral_const,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ B := add_le_add le_add_self (mul_le_mul_right hG c)

/-- **The force in the plane.** For `0 < s` and `1 < σ` there is a constant `K` such that the
columns of `-V ⊗ V` have `∑ᵢ ‖(V ⊗ V) bᵢ‖²_{Hˢ} ≤ K ‖f‖²_{H^σ} ‖f‖²_{Hˢ}` whenever the `L⁴` field
`V` agrees with the `L²` field `f` of finite `H^σ` energy. -/
private theorem exists_sum_besselEnergy_le (hE : finrank ℝ E = 2) {s σ : ℝ} (hs : 0 < s)
    (hσ : 1 < σ) : ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ {f : Lp E 2 (volume : Measure E)}
      {V : Lp E 4 (volume : Measure E)}, ⇑f =ᵐ[volume] V → besselEnergy σ f ≠ ∞ →
        ∑ i, besselEnergy s ((apply ℝ E (stdOrthonormalBasis ℝ E i)).compLp
          (-tensorLpL 2 V V)) ≤ K * besselEnergy σ f * besselEnergy s f := by
  obtain ⟨C, -, hC⟩ := exists_besselEnergy_le_mul (X := E) (σ := σ) hs
    (by rw [hE]; push_cast; linarith)
  refine ⟨Fintype.card (Fin (finrank ℝ E)) * ENNReal.ofReal C,
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top, fun {f V} hfV hσf ↦ ?_⟩
  set bE := stdOrthonormalBasis ℝ E
  have hcol (i : Fin (finrank ℝ E)) : ⇑((apply ℝ E (bE i)).compLp (-tensorLpL 2 V V) :
      Lp E 2 (volume : Measure E)) =ᵐ[volume] fun x ↦ ⟪-bE i, f x⟫ • f x := by
    filter_upwards [(apply ℝ E (bE i)).coeFn_compLp (-tensorLpL 2 V V),
      Lp.coeFn_neg (tensorLpL 2 V V), coeFn_tensorLpL (p := 2) V V, hfV] with x h₁ h₂ h₃ h₄
    rw [h₁, apply_apply, h₂, Pi.neg_apply, h₃, neg_apply, InnerProductSpace.rankOne_apply, ← h₄]
    simp [inner_neg_left, real_inner_comm]
  calc ∑ i, besselEnergy s ((apply ℝ E (bE i)).compLp (-tensorLpL 2 V V))
      ≤ ∑ _i : Fin (finrank ℝ E), ENNReal.ofReal C * besselEnergy σ f * besselEnergy s f :=
        Finset.sum_le_sum fun i _ ↦ hC (-bE i) (by rw [norm_neg]; exact (bE.orthonormal.1 i).le)
          (hcol i) hσf
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- The `Hˢ` bounds from a bound `‖u‖²_{H^σ} ‖u‖²_{Hˢ} ≤ C g` with `∫ g` finite, `1 < σ`, in the
plane. -/
private theorem hsBound_of_ae_le (hE : finrank ℝ E = 2) {U : ℝ → Lp E 4 (volume : Measure E)}
    (h : IsLinearStokesSolution ν 0 (fun t ↦ -tensorLpL 2 (U t) (U t)) a b u) (hν : 0 < ν)
    (hab : a ≤ b) (hF : MemLp (fun t ↦ -tensorLpL 2 (U t) (U t)) 2 (volume.restrict (Ioo a b)))
    (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    (huU : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ⇑(toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) =ᵐ[volume] U t)
    {s σ : ℝ} (hs : 0 < s) (hσ : 1 < σ)
    (h₀ : besselEnergy s (w a : Lp E 2 (volume : Measure E)) ≠ ∞) {C D : ℝ≥0} {g : ℝ → ℝ≥0∞}
    (hG : ∀ᵐ r ∂volume.restrict (Ioo a b),
      besselEnergy σ (toLpL E 2 volume (u r) : Lp E 2 (volume : Measure E)) *
          besselEnergy s (toLpL E 2 volume (u r) : Lp E 2 (volume : Measure E)) ≤ C * g r ∧
        besselEnergy σ (toLpL E 2 volume (u r) : Lp E 2 (volume : Measure E)) ≠ ∞)
    (hg : ∫⁻ r in Ioo a b, g r ≤ D) : HsBound u w a b s := by
  have hGi : ∫⁻ r in Ioo a b, C * g r ≠ ∞ := by
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ne_top_of_le_ne_top ENNReal.coe_ne_top hg)
  obtain ⟨K, hK, hKb⟩ := exists_sum_besselEnergy_le hE hs hσ
  refine hsBound_of_lintegral_ne_top h hν hab hF hw hae h₀
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top hK hGi) ?_)
  rw [← lintegral_const_mul' _ _ hK]
  refine lintegral_mono_ae ?_
  filter_upwards [huU, hG] with r h₁ h₂
  exact (hKb h₁ h₂.2).trans (by rw [mul_assoc]; exact mul_le_mul_right h₂.1 K)

/-- The `H¹` energy of a strong solution is bounded, and its `H²` energy is integrable. -/
private theorem exists_bound_one_two {u₀ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
    (hS : IsNavierStokesStrongSolution ν 0 u₀ a b u) (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w) :
    ∃ C : ℝ≥0, (∀ᵐ r ∂volume.restrict (Ioo a b),
      besselEnergy 1 (toLpL E 2 volume (u r) : Lp E 2 (volume : Measure E)) ≤ C ∧
        besselEnergy 2 (toLpL E 2 volume (u r) : Lp E 2 (volume : Measure E)) ≠ ∞) ∧
      ∫⁻ r in Ioo a b, besselEnergy 2 (toLpL E 2 volume (u r) : Lp E 2 (volume : Measure E)) ≤ C
      := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  obtain ⟨L, hLm, hLg⟩ := hS.exists_memLp_laplacian
  set bE := stdOrthonormalBasis ℝ E
  set K := eLpNormEssSup (fun t ↦ weakFDerivL E 2 volume (u t)) (volume.restrict (Ioo a b))
  have hK : K ≠ ∞ := by
    have := hS.memLp_weakFDerivL_top.eLpNorm_lt_top
    rw [eLpNorm_exponent_top] at this
    · exact this.ne
    · exact hS.memLp_weakFDerivL_top.aestronglyMeasurable
  have hu : ∀ᵐ r ∂volume.restrict (Ioo a b),
      ‖(toLpL E 2 volume (u r) : Lp E 2 (volume : Measure E))‖ₑ ≤ ENNReal.ofReal M :=
    ae_of_forall_mem_Icc hae (P := fun v ↦ ‖(v : Lp E 2 (volume : Measure E))‖ₑ ≤ ENNReal.ofReal M)
      fun t ht ↦ by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hM t ht)
  set I := ∫⁻ r in Ioo a b, ‖L r‖ₑ ^ 2
  have hI : I ≠ ∞ := by
    refine (lt_of_eq_of_lt (lintegral_congr fun r ↦ ?_) hLm.norm.integrable_sq.lintegral_lt_top).ne
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hvol : volume (Ioo a b) ≠ ∞ := measure_Ioo_lt_top.ne
  set B₁ := ENNReal.ofReal M ^ 2 +
    ENNReal.ofReal ((2 * π) ^ 2)⁻¹ * (Fintype.card (Fin (finrank ℝ E)) * K ^ 2)
  set B₂ := 2 * ENNReal.ofReal M ^ 2 * volume (Ioo a b) + ENNReal.ofReal (2 / (2 * π) ^ 4) * I
  have hB : B₁ + B₂ ≠ ∞ := by finiteness
  refine ⟨(B₁ + B₂).toNNReal, ?_, ?_⟩ <;> rw [ENNReal.coe_toNNReal hB]
  · filter_upwards [hu, ae_le_eLpNormEssSup (μ := volume.restrict (Ioo a b))
      (f := fun t ↦ weakFDerivL E 2 volume (u t)), hLg] with r h₁ h₂ h₃
    have h₁' := besselEnergy_add_one bE 0 (SolenoidalW1p.hasWeakFDerivOn (u r))
    rw [zero_add] at h₁'
    refine ⟨le_trans ?_ le_self_add, ne_top_of_le_ne_top (by finiteness)
      (besselEnergy_two_le (SolenoidalW1p.hasWeakFDerivOn (u r)) h₃)⟩
    rw [h₁', Lp.besselEnergy_zero_left]
    simp only [Lp.besselEnergy_zero_left, B₁]
    gcongr
    refine (Finset.sum_le_card_nsmul _ _ (K ^ 2) fun i _ ↦ ?_).trans_eq (by
      rw [Finset.card_univ, nsmul_eq_mul])
    gcongr
    exact (enorm_compLp_apply_le (bE.orthonormal.1 i).le _).trans h₂
  · calc ∫⁻ r in Ioo a b,
          besselEnergy 2 (toLpL E 2 volume (u r) : Lp E 2 (volume : Measure E))
        ≤ ∫⁻ r in Ioo a b, (2 * ENNReal.ofReal M ^ 2 +
            ENNReal.ofReal (2 / (2 * π) ^ 4) * ‖L r‖ₑ ^ 2) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hu, hLg] with r h₁ h₃
          exact (besselEnergy_two_le (SolenoidalW1p.hasWeakFDerivOn (u r)) h₃).trans
            (by gcongr)
      _ = B₂ := by
          rw [lintegral_add_left measurable_const, setLIntegral_const,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ B₁ + B₂ := le_add_self

/-- The `Hˢ` bounds for every `s ∈ [1, 3/2 + n]`, by induction on `n`. -/
private theorem hsBound_of_le (hE : finrank ℝ E = 2) {U : ℝ → Lp E 4 (volume : Measure E)}
    (h : IsLinearStokesSolution ν 0 (fun t ↦ -tensorLpL 2 (U t) (U t)) a b u) (hν : 0 < ν)
    (hab : a ≤ b) (hF : MemLp (fun t ↦ -tensorLpL 2 (U t) (U t)) 2 (volume.restrict (Ioo a b)))
    (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    (huU : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ⇑(toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) =ᵐ[volume] U t) {C₁ : ℝ≥0}
    (h₁ : ∀ᵐ r ∂volume.restrict (Ioo a b),
      besselEnergy 1 (toLpL E 2 volume (u r) : Lp E 2 (volume : Measure E)) ≤ C₁ ∧
        besselEnergy 2 (toLpL E 2 volume (u r) : Lp E 2 (volume : Measure E)) ≠ ∞)
    (h₂ : ∫⁻ r in Ioo a b, besselEnergy 2 (toLpL E 2 volume (u r) : Lp E 2 (volume : Measure E))
      ≤ C₁) (n : ℕ) :
    ∀ s : ℝ, 1 ≤ s → s ≤ 3 / 2 + n → besselEnergy s (w a : Lp E 2 (volume : Measure E)) ≠ ∞ →
      HsBound u w a b s := by
  induction n with
  | zero =>
    intro s hs1 hs2 h₀
    have hs2' : s ≤ 3 / 2 := by simpa using hs2
    refine hsBound_of_ae_le hE h hν hab hF hw hae huU (s := s) (by linarith) (σ := 3 / 2)
      (by norm_num) h₀ (C := C₁)
      (g := fun r ↦ besselEnergy 2 (toLpL E 2 volume (u r) : Lp E 2 (volume : Measure E))) ?_ h₂
    filter_upwards [h₁] with r hr
    refine ⟨?_, ne_top_of_le_ne_top hr.2 (besselEnergy_mono (by norm_num) _)⟩
    set f := (toLpL E 2 volume (u r) : Lp E 2 (volume : Measure E))
    calc besselEnergy (3 / 2) f * besselEnergy s f
        ≤ besselEnergy (3 / 2) f * besselEnergy (3 / 2) f :=
          mul_le_mul_right (besselEnergy_mono hs2' f) _
      _ = besselEnergy ((1 + 2) / 2) f ^ 2 := by norm_num [sq]
      _ ≤ besselEnergy 1 f * besselEnergy 2 f := besselEnergy_midpoint_sq_le 1 2 f
      _ ≤ C₁ * besselEnergy 2 f := mul_le_mul_left hr.1 _
  | succ n ih =>
    intro s hs1 hs2 h₀
    by_cases hsn : s ≤ 3 / 2 + n
    · exact ih s hs1 hsn h₀
    push_cast at hs2
    set σ := max (3 / 2) (s - 1)
    have hσs : σ ≤ s := max_le (by linarith [not_le.1 hsn]) (by linarith)
    have hsσ : s ≤ σ + 1 := by linarith [le_max_right (3 / 2 : ℝ) (s - 1)]
    obtain ⟨C, hC, hCI⟩ := ih σ (le_max_of_le_left (by norm_num))
      (max_le (by linarith) (by linarith)) (ne_top_of_le_ne_top h₀ (besselEnergy_mono hσs _))
    refine hsBound_of_ae_le hE h hν hab hF hw hae huU (s := s) (by linarith) (σ := σ)
      (lt_max_of_lt_left (by norm_num)) h₀ (C := C)
      (g := fun r ↦ besselEnergy (σ + 1) (toLpL E 2 volume (u r) : Lp E 2 (volume : Measure E)))
      ?_ hCI
    filter_upwards [ae_of_forall_mem_Icc hae
      (P := fun v ↦ besselEnergy σ (v : Lp E 2 (volume : Measure E)) ≤ C) hC] with r hσr
    exact ⟨mul_le_mul' hσr (besselEnergy_mono hsσ _), ne_top_of_le_ne_top ENNReal.coe_ne_top hσr⟩

/-- **Persistence of `Hˢ` regularity in the plane.** In dimension two, let `ν > 0`, `a < b`, and
let `u` be a weak solution of the Navier–Stokes equations on `(a, b)` with no force and initial
value `v₀ ∈ H¹_σ(E)`. If `‖v₀‖_{Hˢ} < ∞` for some `s ≥ 1`, then the continuous representative `w`
of `u` on `[a, b]`, with `w a = v₀`, has `‖w(t)‖²_{Hˢ} ≤ C` for all `t ∈ [a, b]`, and
`∫ₐᵇ ‖u(t)‖²_{H^{s+1}} dt ≤ C`, for a constant `C`. The squared `Hˢ` norms are the energies
`TauCeti.besselEnergy`, as extended nonnegative reals. -/
theorem IsNavierStokesWeakSolution.exists_besselEnergy_le_of_finrank_eq_two
    (hE : finrank ℝ E = 2) (hν : 0 < ν) (hab : a < b)
    {v₀ : SolenoidalW1p E 2 (volume : Measure E)}
    (h : IsNavierStokesWeakSolution ν 0 (toLpL E 2 volume v₀) a b u) {s : ℝ} (hs : 1 ≤ s)
    (h₀ : besselEnergy s (toLpL E 2 volume v₀ : Lp E 2 (volume : Measure E)) ≠ ∞) :
    ∃ w : ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule, ContinuousOn w (Icc a b) ∧
      (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w ∧
        w a = toLpL E 2 volume v₀ ∧ ∃ C : ℝ≥0,
          (∀ t ∈ Icc a b, besselEnergy s (w t : Lp E 2 (volume : Measure E)) ≤ C) ∧
            ∫⁻ t in Ioo a b, besselEnergy (s + 1)
              (toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) ≤ C := by
  have hd : finrank ℝ E ∈ Icc 2 4 := by
    rw [hE]
    exact ⟨le_rfl, by norm_num⟩
  obtain ⟨w, hw, hae, hw₀⟩ := h.exists_continuousOn_ae_eq_of_finrank_eq_two hE integrableOn_zero
  refine ⟨w, hw, hae, hw₀, ?_⟩
  set U := fun t ↦ WeakDerivStep.toLpFourL hd (subtypeₗᵢ E 2 volume (u t))
  have huU : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ⇑(toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) =ᵐ[volume] U t :=
    .of_forall fun t ↦ coeFn_toLpL_ae_eq_toLpFourL hd (u t)
  have hU := h.memLp_four_of_finrank_eq_two hE huU
  obtain ⟨C₁, h₁, h₂⟩ := exists_bound_one_two
    (h.isNavierStokesStrongSolution_of_finrank_eq_two hE hν hab MemLp.zero) hw hae
  exact hsBound_of_le hE (h.isLinearStokesSolution hd integrableOn_zero huU) hν hab.le
    ((-tensorLpL (E := E) 2).memLp_of_bilin 2 hU hU) hw hae huU h₁ h₂ ⌈s⌉₊ s hs
    (by linarith [Nat.le_ceil s]) (by rw [hw₀]; exact h₀)

/-- **Planar solutions stay in `Hˢ`**, in terms of Mathlib's Bessel-potential spaces. In dimension
two, let `ν > 0`, `a < b`, and let `u` be a weak solution of the Navier–Stokes equations on
`(a, b)` with no force and initial value `v₀ ∈ H¹_σ(E)`. If `v₀ ∈ Hˢ` for some `s ≥ 1`, then the
continuous representative `w` of `u` on `[a, b]`, with `w a = v₀`, has `w(t) ∈ Hˢ` for every
`t ∈ [a, b]`. -/
theorem IsNavierStokesWeakSolution.exists_memSobolev_of_finrank_eq_two
    (hE : finrank ℝ E = 2) (hν : 0 < ν) (hab : a < b)
    {v₀ : SolenoidalW1p E 2 (volume : Measure E)}
    (h : IsNavierStokesWeakSolution ν 0 (toLpL E 2 volume v₀) a b u) {s : ℝ} (hs : 1 ≤ s)
    (h₀ : TemperedDistribution.MemSobolev s 2 (Lp.toTemperedDistribution
      ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume
        (toLpL E 2 volume v₀ : Lp E 2 (volume : Measure E))))) :
    ∃ w : ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule, ContinuousOn w (Icc a b) ∧
      (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w ∧
        w a = toLpL E 2 volume v₀ ∧ ∀ t ∈ Icc a b,
          TemperedDistribution.MemSobolev s 2 (Lp.toTemperedDistribution
            ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume
              (w t : Lp E 2 (volume : Measure E)))) := by
  have hs0 : 0 ≤ s := by linarith
  obtain ⟨w, hw, hae, hw₀, C, hC, -⟩ := h.exists_besselEnergy_le_of_finrank_eq_two hE hν hab hs
    ((besselEnergy_ne_top_iff_memSobolev hs0 _).2 h₀)
  exact ⟨w, hw, hae, hw₀, fun t ht ↦ (besselEnergy_ne_top_iff_memSobolev hs0 _).1
    (ne_top_of_le_ne_top ENNReal.coe_ne_top (hC t ht))⟩

end TauCeti
