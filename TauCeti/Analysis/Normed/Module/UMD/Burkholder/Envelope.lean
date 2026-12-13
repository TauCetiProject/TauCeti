/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Basic
public import TauCeti.Analysis.Convex.Zigzag
import TauCeti.Analysis.Convex.Midpoint.Continuity
import TauCeti.Probability.Martingale.PaleyWalsh.Splice
import TauCeti.Probability.Martingale.PaleyWalsh.FiniteFiltration
import TauCeti.Probability.Martingale.Burkholder.PaleyWalsh
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Algebra.BigOperators.Expect

/-!
# The finite-tree Burkholder envelope

The supremum of terminal expected power differences over finite Paley–Walsh trees
is a finite zigzag-concave majorant whenever the corresponding cube bound holds.
It vanishes at the origin. Conversely, any zigzag-concave majorant nonpositive at
the origin yields the cube bound, so existence of such a majorant characterizes
admissibility with no loss in the constant.

Two branches with different deterministic phases are spliced in successive time
blocks. Attaching an arbitrary starting pair to a two-step tree from the origin
bounds every terminal payoff above; finiteness is not an extra assumption. The
construction uses `paleyWalshProcess_splice` and its finite-law and payoff identities;
`TauCeti.concaveOn_univ_of_midpoint_of_locally_boundedBelow` supplies concavity from
the midpoint inequality. The envelope is homogeneous and invariant under separate
scalar phases, yielding `burkholder_certificate`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Theorem 4.5.6, pp. 332–336.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Pointwise

namespace TauCeti.UMD

variable {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private def payoffs (V : E → E → ℝ) (x y : E) : Set ℝ :=
  {a | ∃ (n : ℕ) (v : (k : ℕ) → (Fin k → Bool) → E) (c : ℕ → 𝕜),
    (∀ k, ‖c k‖ = 1) ∧ a = ∫ e, V (paleyWalshCube x v n e)
      (paleyWalshCube y (fun k a ↦ c k • v k a) n e) ∂uniformOn univ}

private theorem obstacle_mem_payoffs (V : E → E → ℝ) (x y : E) :
    V x y ∈ payoffs (𝕜 := 𝕜) V x y := by
  refine ⟨0, fun _ _ ↦ 0, fun _ ↦ 1, fun _ ↦ norm_one, ?_⟩
  simp

private theorem integral_payoff_eq_cube {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {r : ℕ → Ω → Bool} (hr : ∀ i, Measurable (r i))
    (n : ℕ) (hlaw : μ.map (bitPrefix r n) = uniformOn univ)
    (V : E → E → ℝ) (x y : E) (v w : (k : ℕ) → (Fin k → Bool) → E) :
    (∫ ω, V (paleyWalshProcess r x v n ω) (paleyWalshProcess r y w n ω) ∂μ) =
      ∫ e, V (paleyWalshCube x v n e) (paleyWalshCube y w n e) ∂uniformOn univ := by
  simp only [paleyWalshProcess_eq_comp_bitPrefix, Int.toNat_natCast, Function.comp_apply]
  rw [← hlaw, integral_map (measurable_bitPrefix (fun i ↦ hr i)).aemeasurable
    (StronglyMeasurable.of_discrete.aestronglyMeasurable)]

private theorem payoff_splice {V : E → E → ℝ} (x y z : E) {c : 𝕜} (hc : ‖c‖ = 1)
    {a b : ℝ} (ha : a ∈ payoffs (𝕜 := 𝕜) V (x + z) (y + c • z))
    (hb : b ∈ payoffs (𝕜 := 𝕜) V (x - z) (y - c • z)) :
    (a + b) / 2 ∈ payoffs (𝕜 := 𝕜) V x y := by
  obtain ⟨n, v, α, hα, rfl⟩ := ha
  obtain ⟨m, w, β, hβ, rfl⟩ := hb
  let r := finiteWordBits n
  let s := finiteWordBits m
  let μ : Measure (Fin n → Bool) := uniformOn univ
  let ν : Measure (Fin m → Bool) := uniformOn univ
  let ρ := (uniformOn univ : Measure Bool).prod (μ.prod ν)
  let t := paleyWalshSpliceBits n r s
  let u := paleyWalshSpliceAmplitudes n z v w
  let d := paleyWalshSpliceCoefficients n c α β
  have hd (k : ℕ) : ‖d k‖ = 1 := by
    cases k with
    | zero => simpa [d] using hc
    | succ k =>
      simp only [d, paleyWalshSpliceCoefficients_succ]
      split_ifs <;> first | exact hα _ | exact hβ _
  have ht (k : ℕ) : Measurable (t k) :=
    measurable_paleyWalshSpliceBits n (fun _ ↦ .of_discrete) (fun _ ↦ .of_discrete) k
  have hlaw : ρ.map (bitPrefix t (n + m + 1)) = uniformOn univ := by
    apply map_bitPrefix_paleyWalshSpliceBits_eq_uniformOn n m
      (fun _ ↦ .of_discrete) (fun _ ↦ .of_discrete) μ ν
    all_goals
      intro e
      simp only [r, s, μ, ν]
      have hprefix (j : ℕ) : bitPrefix (finiteWordBits j) j = id :=
        funext (bitPrefix_finiteWordBits j)
      simp [hprefix, uniformOn_univ, Fintype.card_pi, div_eq_mul_inv, ENNReal.inv_pow]
  refine ⟨n + m + 1, u, d, hd, ?_⟩
  rw [← integral_payoff_eq_cube ht _ hlaw V x y u (fun k e ↦ d k • u k e)]
  dsimp only [ρ, μ, ν]
  rw [integral_prod _ Integrable.of_finite]
  simp_rw [integral_prod _ Integrable.of_finite, Probability.integral_uniformOn_univ_eq_expect]
  have hsplice := expect_paleyWalshProcess_splice n m r s x y z v w c α β V
  simp_rw [expect_prod_type] at hsplice
  rw [hsplice]
  simp_rw [paleyWalshProcess_eq_comp_bitPrefix, Int.toNat_natCast, Function.comp_apply,
    r, s, bitPrefix_finiteWordBits]

private theorem payoff_bddAbove [NormedSpace ℝ E] {V : E → E → ℝ}
    (hzero : ∀ a ∈ payoffs (𝕜 := 𝕜) V 0 0, a ≤ 0) (x y : E) :
    BddAbove (payoffs (𝕜 := 𝕜) V x y) := by
  let u : E := (1 / 2 : ℝ) • (x + y)
  let z : E := (1 / 2 : ℝ) • (x - y)
  have hu : u + z = x := by dsimp [u, z]; module
  have hz : u - z = y := by dsimp [u, z]; module
  refine ⟨-V y x - 2 * V (-u) (-u), fun a ha ↦ ?_⟩
  have h₁ := payoff_splice (V := V) u u z (c := (-1 : 𝕜)) (by simp)
    (by simpa [hu, hz, ← sub_eq_add_neg] using ha)
    (by simpa [hu, hz, ← sub_eq_add_neg] using obstacle_mem_payoffs (𝕜 := 𝕜) V y x)
  have h₂ := payoff_splice (V := V) 0 0 u (c := (1 : 𝕜)) norm_one
    (by simpa using h₁) (by simpa using obstacle_mem_payoffs (𝕜 := 𝕜) V (-u) (-u))
  have h := hzero _ h₂
  linarith

/-- The supremum of expected terminal power differences over all finite binary trees
with deterministic unimodular phases. Its finiteness and majorant properties are
asserted under `CubeBound` below. -/
def burkholderEnvelope (p : ℝ) (C : ℝ≥0) (x y : E) : ℝ :=
  sSup (payoffs (𝕜 := 𝕜) (fun x y ↦ ‖y‖ ^ p - (C : ℝ) ^ p * ‖x‖ ^ p) x y)

/-- The finite-tree supremum defining the envelope. -/
theorem burkholderEnvelope_def (p : ℝ) (C : ℝ≥0) (x y : E) :
    burkholderEnvelope (𝕜 := 𝕜) p C x y =
      sSup {a : ℝ | ∃ (n : ℕ) (v : (k : ℕ) → (Fin k → Bool) → E) (c : ℕ → 𝕜),
        (∀ k, ‖c k‖ = 1) ∧ a = ∫ e,
          (‖paleyWalshCube y (fun k a ↦ c k • v k a) n e‖ ^ p -
            (C : ℝ) ^ p * ‖paleyWalshCube x v n e‖ ^ p) ∂uniformOn univ} := (rfl)

private theorem payoff_nonpos_at_zero {p : ℝ} (hp : 0 < p) {C : ℝ≥0}
    (hC : CubeBound 𝕜 E (.ofReal p) C) :
    ∀ a ∈ payoffs (𝕜 := 𝕜) (fun x y : E ↦ ‖y‖ ^ p - (C : ℝ) ^ p * ‖x‖ ^ p) 0 0,
      a ≤ 0 := by
  rintro a ⟨n, v, c, hc, rfl⟩
  let f := paleyWalshCube (0 : E) v n
  let μ : Measure (Fin n → Bool) := uniformOn univ
  have hf : MemLp f (.ofReal p) μ := .of_discrete
  have hB : (C : ℝ≥0∞) * eLpNorm f (.ofReal p) μ ≠ ∞ := by finiteness
  have h := integral_norm_rpow_le_toReal_rpow_of_eLpNorm_le hp hB ((cubeBound_iff.mp hC) n v c hc)
  have hmoment : (eLpNorm f (.ofReal p) μ).toReal ^ p = ∫ e, ‖f e‖ ^ p ∂μ := by
    rw [hf.eLpNorm_eq_integral_rpow_norm (by simpa using hp) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal (by positivity),
      Real.rpow_inv_rpow (integral_nonneg fun _ ↦ by positivity) hp.ne']
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, Real.mul_rpow C.coe_nonneg
    ENNReal.toReal_nonneg, hmoment] at h
  rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul]
  exact sub_nonpos.mpr h

variable [Module ℝ E] in
/-- Every zigzag-concave power majorant dominates the finite-tree envelope. Thus, for
an admissible bound, the envelope is the least such majorant. -/
theorem burkholderEnvelope_le_of_zigzagConcave {p : ℝ} (C : ℝ≥0) {U : E → E → ℝ}
    (hU : ZigzagConcave 𝕜 U)
    (hmajorant : ∀ x y, ‖y‖ ^ p - (C : ℝ) ^ p * ‖x‖ ^ p ≤ U x y) (x y : E) :
    burkholderEnvelope (𝕜 := 𝕜) p C x y ≤ U x y := by
  apply csSup_le ⟨_, obstacle_mem_payoffs _ x y⟩
  rintro a ⟨n, v, c, hc, rfl⟩
  have h := hU.integral_paleyWalshProcess_le
    (r := finiteWordBits n) (fun _ ↦ .of_discrete) (iIndepFun_finiteWordBits n)
    (fun i ↦ uniformOn_finiteWordBits_preimage_singleton i.isLt)
    x y v (fun k _ ↦ c k) (fun k _ _ ↦ hc k)
  simp only [paleyWalshProcess_eq_comp_bitPrefix, Int.toNat_natCast,
    Function.comp_apply, bitPrefix_finiteWordBits] at h
  exact (integral_mono Integrable.of_finite Integrable.of_finite (fun e ↦ hmajorant _ _)).trans h

variable [Module ℝ E] in
/-- A zigzag-concave power majorant nonpositive at the origin gives a cube bound.
The exponent is any finite extended nonnegative real, including zero; no regularity
of the majorant or completeness of the fibre is needed. -/
theorem _root_.TauCeti.ZigzagConcave.cubeBound {U : E → E → ℝ} (hU : ZigzagConcave 𝕜 U)
    {p : ℝ≥0∞} (hp : p ≠ ∞) (C : ℝ≥0)
    (hmajorant : ∀ x y, ‖y‖ ^ p.toReal - (C : ℝ) ^ p.toReal * ‖x‖ ^ p.toReal ≤ U x y)
    (hzero : U 0 0 ≤ 0) : CubeBound 𝕜 E p C := by
  rw [cubeBound_iff]
  intro n v c hc
  have h := hU.eLpNorm_paleyWalshProcess_le hp C hmajorant hzero
    (r := finiteWordBits n) (fun _ ↦ .of_discrete) (iIndepFun_finiteWordBits n)
    (fun i ↦ uniformOn_finiteWordBits_preimage_singleton i.isLt)
    v (fun k _ ↦ c k) (fun k _ _ ↦ hc k)
  have hprefix : bitPrefix (finiteWordBits n) n = id := funext (bitPrefix_finiteWordBits n)
  simpa only [paleyWalshProcess_eq_comp_bitPrefix, Int.toNat_natCast,
    hprefix, Function.comp_id] using h

variable [NormedSpace ℝ E]

/-- Every expected terminal payoff is bounded by the finite-tree envelope when the cube
bound holds. This is the elimination rule for individual finite-tree tests. -/
theorem CubeBound.integral_le_burkholderEnvelope {p : ℝ} (hp : 0 < p) {C : ℝ≥0}
    (hC : CubeBound 𝕜 E (.ofReal p) C) (x y : E)
    (n : ℕ) (v : (k : ℕ) → (Fin k → Bool) → E) (c : ℕ → 𝕜)
    (hc : ∀ k, ‖c k‖ = 1) :
    (∫ e, (‖paleyWalshCube y (fun k a ↦ c k • v k a) n e‖ ^ p -
      (C : ℝ) ^ p * ‖paleyWalshCube x v n e‖ ^ p) ∂uniformOn univ) ≤
        burkholderEnvelope (𝕜 := 𝕜) p C x y := by
  exact le_csSup (payoff_bddAbove (payoff_nonpos_at_zero hp hC) x y)
    ⟨n, v, c, hc, rfl⟩

/-- The envelope majorizes the power difference, by the depth-zero tree. -/
theorem CubeBound.le_burkholderEnvelope {p : ℝ} (hp : 0 < p) {C : ℝ≥0}
    (hC : CubeBound 𝕜 E (.ofReal p) C) (x y : E) :
    ‖y‖ ^ p - (C : ℝ) ^ p * ‖x‖ ^ p ≤ burkholderEnvelope (𝕜 := 𝕜) p C x y :=
  le_csSup (payoff_bddAbove (payoff_nonpos_at_zero hp hC) x y)
    (obstacle_mem_payoffs _ x y)

/-- The finite-tree envelope of an admissible cube bound is zero at the origin. -/
@[simp]
theorem CubeBound.burkholderEnvelope_zero {p : ℝ} (hp : 0 < p) {C : ℝ≥0}
    (hC : CubeBound 𝕜 E (.ofReal p) C) : burkholderEnvelope (𝕜 := 𝕜) p C (0 : E) 0 = 0 := by
  apply le_antisymm
  · exact csSup_le ⟨_, obstacle_mem_payoffs _ 0 0⟩ (payoff_nonpos_at_zero hp hC)
  · simpa [Real.zero_rpow hp.ne'] using hC.le_burkholderEnvelope hp 0 0

private theorem envelope_midpoint {p : ℝ} (hp : 0 < p) {C : ℝ≥0}
    (hC : CubeBound 𝕜 E (.ofReal p) C) (x y z : E) {c : 𝕜} (hc : ‖c‖ = 1) :
    (burkholderEnvelope (𝕜 := 𝕜) p C (x + z) (y + c • z) +
      burkholderEnvelope (𝕜 := 𝕜) p C (x - z) (y - c • z)) / 2 ≤
        burkholderEnvelope (𝕜 := 𝕜) p C x y := by
  let V : E → E → ℝ := fun x y ↦ ‖y‖ ^ p - (C : ℝ) ^ p * ‖x‖ ^ p
  have hbd := payoff_bddAbove (payoff_nonpos_at_zero hp hC)
  have hne (x y : E) : (payoffs (𝕜 := 𝕜) V x y).Nonempty :=
    ⟨_, obstacle_mem_payoffs V x y⟩
  have h : sSup (payoffs (𝕜 := 𝕜) V (x + z) (y + c • z) +
      payoffs (𝕜 := 𝕜) V (x - z) (y - c • z)) ≤
        2 * burkholderEnvelope (𝕜 := 𝕜) p C x y := by
    apply csSup_le ((hne _ _).add (hne _ _))
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have h : (a + b) / 2 ≤ burkholderEnvelope (𝕜 := 𝕜) p C x y :=
      le_csSup (hbd x y) (payoff_splice x y z hc ha hb)
    linarith
  rw [csSup_add (hne _ _) (hbd _ _) (hne _ _) (hbd _ _)] at h
  have hsum : burkholderEnvelope (𝕜 := 𝕜) p C (x + z) (y + c • z) +
      burkholderEnvelope (𝕜 := 𝕜) p C (x - z) (y - c • z) ≤
        2 * burkholderEnvelope (𝕜 := 𝕜) p C x y := h
  linarith

/-- The finite-tree envelope of a cube bound is zigzag-concave. The local lower obstacle
provides the regularity needed to pass from midpoint concavity to full concavity. -/
theorem CubeBound.zigzagConcave_burkholderEnvelope {p : ℝ} (hp : 0 < p) {C : ℝ≥0}
    (hC : CubeBound 𝕜 E (.ofReal p) C) :
    ZigzagConcave 𝕜 (burkholderEnvelope (𝕜 := 𝕜) p C : E → E → ℝ) := by
  rw [zigzagConcave_iff]
  intro x y c hc
  apply concaveOn_univ_of_midpoint_of_locally_boundedBelow
  · intro a b
    let m := midpoint ℝ a b
    let z := a - m
    have ha : m + z = a := by dsimp [z]; abel
    have hb : m - z = b := by
      dsimp [m, z]
      rw [midpoint_eq_smul_add]
      simp only [invOf_eq_inv]
      module
    have h := envelope_midpoint hp hC (x + m) (y + c • m) z hc
    simpa only [add_assoc, ← smul_add, ← sub_eq_add_neg, ← smul_sub,
      add_sub_assoc, ha, hb] using h
  · have hcont : Continuous (fun z : E ↦ ‖y + c • z‖ ^ p - (C : ℝ) ^ p * ‖x + z‖ ^ p) := by
      fun_prop (disch := positivity)
    let b := ‖y‖ ^ p - (C : ℝ) ^ p * ‖x‖ ^ p - 1
    have hb : b < ‖y + c • (0 : E)‖ ^ p - (C : ℝ) ^ p * ‖x + 0‖ ^ p := by
      simp only [smul_zero, add_zero]
      dsimp [b]
      linarith
    refine ⟨0, b, ?_⟩
    filter_upwards [hcont.continuousAt.eventually (eventually_gt_nhds hb)] with z hz
    exact hz.le.trans (hC.le_burkholderEnvelope hp _ _)

private theorem envelope_smul_le {p : ℝ} (hp : 0 < p) {C : ℝ≥0}
    (hC : CubeBound 𝕜 E (.ofReal p) C) {a b : 𝕜} (ha : a ≠ 0) (hba : ‖b‖ = ‖a‖)
    (x y : E) : burkholderEnvelope (𝕜 := 𝕜) p C (a • x) (b • y) ≤
      ‖a‖ ^ p * burkholderEnvelope (𝕜 := 𝕜) p C x y := by
  have hb : b ≠ 0 := norm_ne_zero_iff.mp (by simpa [hba] using norm_ne_zero_iff.mpr ha)
  apply csSup_le ⟨_, obstacle_mem_payoffs _ (a • x) (b • y)⟩
  rintro t ⟨n, v, c, hc, rfl⟩
  let w : (k : ℕ) → (Fin k → Bool) → E := fun k e ↦ a⁻¹ • v k e
  let d : ℕ → 𝕜 := fun k ↦ b⁻¹ * c k * a
  have hd (k : ℕ) : ‖d k‖ = 1 := by
    simp [d, norm_mul, norm_inv, hc, hba, norm_ne_zero_iff.mpr ha]
  have hleft (e : Fin n → Bool) :
      a • paleyWalshCube x w n e = paleyWalshCube (a • x) v n e := by
    simpa only [LinearMap.lsmul_apply, w, smul_inv_smul₀ ha] using
      map_paleyWalshCube (LinearMap.lsmul 𝕜 E a) x w n e
  have hright (e : Fin n → Bool) :
      b • paleyWalshCube y (fun k e ↦ d k • w k e) n e =
        paleyWalshCube (b • y) (fun k e ↦ c k • v k e) n e := by
    have heq : (fun k e ↦ b • (d k • w k e)) = fun k e ↦ c k • v k e := by
      ext k e
      dsimp only [d, w]
      simp only [smul_smul]
      congr 1
      field_simp
    simpa only [LinearMap.lsmul_apply, heq] using
      map_paleyWalshCube (LinearMap.lsmul 𝕜 E b) y (fun k e ↦ d k • w k e) n e
  have hpay := mul_le_mul_of_nonneg_left
    (hC.integral_le_burkholderEnvelope hp x y n w d hd) (Real.rpow_nonneg (norm_nonneg a) p)
  calc
    _ = ‖a‖ ^ p * ∫ e, (‖paleyWalshCube y (fun k e ↦ d k • w k e) n e‖ ^ p -
        (C : ℝ) ^ p * ‖paleyWalshCube x w n e‖ ^ p) ∂uniformOn univ := by
      simp_rw [← hleft, ← hright, norm_smul, hba,
        Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      rw [← integral_const_mul]
      congr 1
      ext e
      ring
    _ ≤ _ := hpay

/-- Scaling the two initial values by scalars of equal modulus scales the envelope
by their common modulus to the power `p`, including when both scalars vanish. -/
theorem CubeBound.burkholderEnvelope_smul_of_norm_eq {p : ℝ} (hp : 0 < p) {C : ℝ≥0}
    (hC : CubeBound 𝕜 E (.ofReal p) C) {a b : 𝕜} (hba : ‖b‖ = ‖a‖)
    (x y : E) : burkholderEnvelope (𝕜 := 𝕜) p C (a • x) (b • y) =
      ‖a‖ ^ p * burkholderEnvelope (𝕜 := 𝕜) p C x y := by
  by_cases ha : a = 0
  · have hb : b = 0 := norm_eq_zero.mp (by simpa only [ha, norm_zero] using hba)
    simp [ha, hb, hC.burkholderEnvelope_zero hp, Real.zero_rpow hp.ne']
  have hb : b ≠ 0 := norm_ne_zero_iff.mp (by simpa [hba] using norm_ne_zero_iff.mpr ha)
  refine le_antisymm (envelope_smul_le hp hC ha hba x y) ?_
  have h := envelope_smul_le hp hC (b := b⁻¹) (inv_ne_zero ha) (by simp [hba]) (a • x) (b • y)
  rw [inv_smul_smul₀ ha, inv_smul_smul₀ hb, norm_inv, Real.inv_rpow (norm_nonneg _),
    ← div_eq_inv_mul] at h
  have hpos : 0 < ‖a‖ ^ p := Real.rpow_pos_of_pos (norm_pos_iff.mpr ha) p
  simpa only [mul_comm] using (le_div_iff₀ hpos).mp h

/-- The envelope is homogeneous of degree `p` under simultaneous scalar multiplication,
including multiplication by zero. -/
theorem CubeBound.burkholderEnvelope_smul {p : ℝ} (hp : 0 < p) {C : ℝ≥0}
    (hC : CubeBound 𝕜 E (.ofReal p) C) (a : 𝕜) (x y : E) :
    burkholderEnvelope (𝕜 := 𝕜) p C (a • x) (a • y) =
      ‖a‖ ^ p * burkholderEnvelope (𝕜 := 𝕜) p C x y :=
  hC.burkholderEnvelope_smul_of_norm_eq hp rfl x y

/-- Separate unimodular phases in the two variables leave the envelope unchanged. -/
theorem CubeBound.burkholderEnvelope_phase {p : ℝ} (hp : 0 < p) {C : ℝ≥0}
    (hC : CubeBound 𝕜 E (.ofReal p) C) {a b : 𝕜} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (x y : E) : burkholderEnvelope (𝕜 := 𝕜) p C (a • x) (b • y) =
      burkholderEnvelope (𝕜 := 𝕜) p C x y := by
  simpa only [ha, Real.one_rpow, one_mul] using
    hC.burkholderEnvelope_smul_of_norm_eq hp (hb.trans ha.symm) x y

/-- A cube bound is characterized by a normalized, homogeneous, separately phase-invariant
zigzag-concave majorant, with no change in its constant. -/
theorem burkholder_certificate {p : ℝ} (hp : 0 < p) (C : ℝ≥0) :
    CubeBound 𝕜 E (.ofReal p) C ↔ ∃ U : E → E → ℝ, ZigzagConcave 𝕜 U ∧ U 0 0 = 0 ∧
      (∀ x y, ‖y‖ ^ p - (C : ℝ) ^ p * ‖x‖ ^ p ≤ U x y) ∧
      (∀ (a : 𝕜) (x y : E), U (a • x) (a • y) = ‖a‖ ^ p * U x y) ∧
      (∀ (a b : 𝕜), ‖a‖ = 1 → ‖b‖ = 1 → ∀ x y, U (a • x) (b • y) = U x y) := by
  constructor
  · intro hC
    exact ⟨_, hC.zigzagConcave_burkholderEnvelope hp, hC.burkholderEnvelope_zero hp,
      hC.le_burkholderEnvelope hp, hC.burkholderEnvelope_smul hp,
      fun _ _ ha hb ↦ hC.burkholderEnvelope_phase hp ha hb⟩
  · rintro ⟨U, hU, hzero, hmajorant, _⟩
    apply hU.cubeBound ENNReal.ofReal_ne_top C _ hzero.le
    simpa only [ENNReal.toReal_ofReal hp.le] using hmajorant

end TauCeti.UMD
