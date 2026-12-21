/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.LocalFactorization
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Examples: critical points and local factorization of holomorphic discs

The local theory of a `J`-holomorphic curve `u : ℂ → V` describes its critical points (McDuff and
Salamon, Lemma 2.4.1: `TauCeti.setOf_fderiv_ne_zero_mem_codiscreteWithin_of_cauchyRiemann` and
`TauCeti.exists_isTheta_pow_fderiv_of_cauchyRiemann`) and the factorization of a second disc
through a first one along accumulating coincidences (Lemma 2.4.3:
`TauCeti.exists_eqOn_comp_of_cauchyRiemann`). This file works out three examples which mark the
edges of these statements.

* **A critical point that is not a constant branch.** The map `u(z) = z²` is holomorphic for the
  constant structure `i` (`fderiv_sq_apply_I`) and has `du_z = 2 z`, so its only critical point is
  `0` (`TauCeti.Examples.JHolomorphicLocalTheory.setOf_fderiv_sq_eq_zero`).
  There `‖du_z‖ = 2 ‖z‖` (`norm_fderiv_sq`), so `du` vanishes to order exactly `1`
  (`isTheta_fderiv_sq`), the order the general theorem produces. The map is still a branched
  covering of degree `2` near `0`: every value `w ≠ 0` with `‖w‖ < r²` has exactly two preimages
  in the disc of radius `r` (`ncard_setOf_mem_ball_sq_eq`); its local index at `0` is `2`
  (`TauCeti.HomologicalOrientation.localIndex_pow`). A critical point is not a point where the
  curve is locally constant.
* **The second branch of a factorization may be critical.** The discs `u₀(z) = (z, 0)`
  (`TauCeti.Examples.JHolomorphicLocalTheory.lineDisc`) and `u₁(ζ) = (ζ², 0)`
  (`TauCeti.Examples.JHolomorphicLocalTheory.squaredLineDisc`) in `ℂ²` are holomorphic for the
  constant structure `i` (`fderiv_lineDisc_apply_I`, `fderiv_squaredLineDisc_apply_I`), `u₀` is
  immersed (`fderiv_lineDisc_apply`), and `u₀(ζ²) = u₁(ζ)` gives coincidences accumulating at
  `0`. So Lemma 2.4.3 applies: near `0`, `u₁ = u₀ ∘ φ` with `φ` holomorphic, `φ(0) = 0` and
  `φ(ζ) = ζ²` (`exists_eqOn_comp_lineDisc_and_eqOn_sq`), as every factor must be
  (`eqOn_sq_of_eqOn_comp_lineDisc`). Its derivative vanishes at `0`
  (`deriv_eq_zero_of_eqOn_comp_lineDisc`), and the second disc is not immersed there
  (`fderiv_squaredLineDisc_zero`): the lemma does not assume that the second disc is immersed,
  and its conclusion does not make the factor a local diffeomorphism.
* **The constant map.** The zero map solves the Cauchy–Riemann equation for every structure `J`,
  while its zeros and its critical points fill every disc
  (`setOf_ne_zero_notMem_codiscreteWithin_ball`,
  `setOf_fderiv_ne_zero_notMem_codiscreteWithin_ball`).
  So the conclusions of Lemma 2.4.1 fail for it, and the hypothesis that the curve is not constant
  cannot be dropped from `TauCeti.setOf_ne_mem_codiscreteWithin_of_cauchyRiemann` or
  `TauCeti.setOf_fderiv_ne_zero_mem_codiscreteWithin_of_cauchyRiemann`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52, 2012, Section 2.4, Lemmas 2.4.1 and 2.4.3.
-/

public section

noncomputable section

open Set Filter Complex Metric Asymptotics
open scoped Topology

namespace TauCeti.Examples.JHolomorphicLocalTheory

/-! ### The critical point of `z ↦ z²` -/

/-- The real derivative of `z ↦ z²` at `ζ` is multiplication by `2 ζ`. -/
theorem fderiv_sq_apply (ζ v : ℂ) : fderiv ℝ (fun z : ℂ ↦ z ^ 2) ζ v = 2 * ζ * v := by
  have h : HasDerivAt (fun z : ℂ ↦ z ^ 2) (2 * ζ) ζ := by
    simpa using hasDerivAt_pow 2 ζ
  rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp [mul_comm]

/-- `z ↦ z²` solves the Cauchy–Riemann equation `∂ₜu = i ∂ₛu` for the constant structure `i`. -/
theorem fderiv_sq_apply_I (ζ : ℂ) :
    fderiv ℝ (fun z : ℂ ↦ z ^ 2) ζ I = I • fderiv ℝ (fun z : ℂ ↦ z ^ 2) ζ 1 := by
  rw [fderiv_sq_apply, fderiv_sq_apply, smul_eq_mul]
  ring

/-- The operator norm of the real derivative of `z ↦ z²` at `ζ` is `2 ‖ζ‖`. -/
theorem norm_fderiv_sq (ζ : ℂ) : ‖fderiv ℝ (fun z : ℂ ↦ z ^ 2) ζ‖ = 2 * ‖ζ‖ := by
  rw [(differentiableAt_pow (𝕜 := ℂ) 2).fderiv_restrictScalars ℝ,
    ContinuousLinearMap.norm_restrictScalars, ← norm_deriv_eq_norm_fderiv]
  simp

/-- **The only critical point of `z ↦ z²` is `0`.** -/
theorem setOf_fderiv_sq_eq_zero : {ζ : ℂ | fderiv ℝ (fun z : ℂ ↦ z ^ 2) ζ = 0} = {0} := by
  ext ζ
  rw [mem_ofPred_eq, ← norm_eq_zero, norm_fderiv_sq]
  simp

/-- **The differential of `z ↦ z²` vanishes to order exactly one at `0`**: `‖du_z‖ = 2 ‖z‖`. This
is the order `m = 1` of `TauCeti.exists_isTheta_pow_fderiv_of_cauchyRiemann`. -/
theorem isTheta_fderiv_sq :
    (fun ζ ↦ fderiv ℝ (fun z : ℂ ↦ z ^ 2) ζ) =Θ[𝓝 0] fun ζ ↦ (ζ - 0) ^ 1 := by
  have h : (fun ζ ↦ fderiv ℝ (fun z : ℂ ↦ z ^ 2) ζ) =Θ[𝓝 (0 : ℂ)] fun ζ : ℂ ↦ 2 * ζ :=
    IsTheta.of_norm_eventuallyEq_norm (Eventually.of_forall fun ζ ↦ by simp [norm_fderiv_sq])
  simpa using h.trans ((isTheta_const_mul_left two_ne_zero).2 (isTheta_refl _ _))

/-- **`z ↦ z²` covers a punctured disc twice.** A value `w ≠ 0` with `‖w‖ < r²` has exactly two
preimages in the disc of radius `r ≥ 0` around the critical point `0`. -/
theorem ncard_setOf_mem_ball_sq_eq {r : ℝ} {w : ℂ} (hr : 0 ≤ r) (hw : w ≠ 0)
    (hwr : ‖w‖ < r ^ 2) :
    {z ∈ ball (0 : ℂ) r | z ^ 2 = w}.ncard = 2 := by
  set s := w ^ ((2 : ℕ)⁻¹ : ℂ)
  have hs : s ^ 2 = w := cpow_nat_inv_pow w two_ne_zero
  have hs0 : s ≠ 0 := by
    intro h0
    apply hw
    rw [← hs, h0]
    simp
  have hset : {z ∈ ball (0 : ℂ) r | z ^ 2 = w} = {s, -s} := by
    ext z
    simp only [mem_ofPred_eq, mem_ball_zero_iff, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨-, hz⟩
      rw [← hs, sq_eq_sq_iff_eq_or_eq_neg] at hz
      exact hz
    · rintro (rfl | rfl) <;> refine ⟨?_, by simpa using hs⟩ <;>
        · rw [← pow_lt_pow_iff_left₀ (norm_nonneg _) hr two_ne_zero]
          simpa [← norm_pow, hs] using hwr
  rw [hset, ncard_pair]
  intro h
  exact hs0 (by linear_combination h / 2)

/-! ### A factorization through a critical second branch -/

/-- The immersed holomorphic disc `z ↦ (z, 0)` in `ℂ²`. -/
def lineDisc (z : ℂ) : ℂ × ℂ := (z, 0)

/-- The holomorphic disc `ζ ↦ (ζ², 0)` in `ℂ²`, critical at `0`. -/
def squaredLineDisc (ζ : ℂ) : ℂ × ℂ := (ζ ^ 2, 0)

/-- The value of `TauCeti.Examples.JHolomorphicLocalTheory.lineDisc` at `z` is `(z, 0)`. -/
@[simp]
theorem lineDisc_apply (z : ℂ) : lineDisc z = (z, 0) := (rfl)

/-- The value of `TauCeti.Examples.JHolomorphicLocalTheory.squaredLineDisc` at `ζ` is
`(ζ², 0)`. -/
@[simp]
theorem squaredLineDisc_apply (ζ : ℂ) : squaredLineDisc ζ = (ζ ^ 2, 0) := (rfl)

/-- The real derivative of `z ↦ (z, 0)` is `v ↦ (v, 0)`. -/
theorem hasFDerivAt_lineDisc (z : ℂ) :
    HasFDerivAt lineDisc ((ContinuousLinearMap.id ℝ ℂ).prod 0) z := by
  simpa [funext lineDisc_apply] using (hasFDerivAt_id z).prodMk (hasFDerivAt_const 0 z)

/-- **The first disc is immersed**: its real derivative is `v ↦ (v, 0)`. -/
@[simp]
theorem fderiv_lineDisc_apply (z v : ℂ) : fderiv ℝ lineDisc z v = (v, 0) := by
  simp [(hasFDerivAt_lineDisc z).fderiv]

/-- The real derivative of `ζ ↦ (ζ², 0)` at `ζ` is `v ↦ (2 ζ v, 0)`. -/
@[simp]
theorem fderiv_squaredLineDisc_apply (ζ v : ℂ) : fderiv ℝ squaredLineDisc ζ v = (2 * ζ * v, 0) := by
  have h : HasFDerivAt (fun z : ℂ ↦ z ^ 2) (fderiv ℝ (fun z : ℂ ↦ z ^ 2) ζ) ζ :=
    (((hasDerivAt_pow 2 ζ).hasFDerivAt.restrictScalars ℝ).differentiableAt).hasFDerivAt
  rw [funext squaredLineDisc_apply, (h.prodMk (hasFDerivAt_const (0 : ℂ) ζ)).fderiv]
  simp [fderiv_sq_apply]

/-- `z ↦ (z, 0)` solves the Cauchy–Riemann equation `∂ₜu = i ∂ₛu` for the constant structure
`i`. -/
theorem fderiv_lineDisc_apply_I (z : ℂ) : fderiv ℝ lineDisc z I = I • fderiv ℝ lineDisc z 1 := by
  simp

/-- `ζ ↦ (ζ², 0)` solves the Cauchy–Riemann equation `∂ₜu = i ∂ₛu` for the constant structure
`i`. -/
theorem fderiv_squaredLineDisc_apply_I (ζ : ℂ) :
    fderiv ℝ squaredLineDisc ζ I = I • fderiv ℝ squaredLineDisc ζ 1 := by
  rw [fderiv_squaredLineDisc_apply, fderiv_squaredLineDisc_apply, Prod.smul_mk, smul_zero,
    smul_eq_mul, mul_one, mul_comm I]

/-- **The second disc is not immersed at `0`.** -/
theorem fderiv_squaredLineDisc_zero : fderiv ℝ squaredLineDisc 0 = 0 := by
  ext v <;> simp

/-- **Every factor of `ζ ↦ (ζ², 0)` through `z ↦ (z, 0)` is `ζ ↦ ζ²`.** -/
theorem eqOn_sq_of_eqOn_comp_lineDisc {s : Set ℂ} {φ : ℂ → ℂ}
    (h : EqOn squaredLineDisc (lineDisc ∘ φ) s) : EqOn φ (· ^ 2) s := fun _ hζ ↦ by
  simpa using (congrArg Prod.fst (h hζ)).symm

/-- **The factor is critical at `0`.** A factor of `ζ ↦ (ζ², 0)` through `z ↦ (z, 0)` on a disc
around `0` has derivative `0` at `0`. -/
theorem deriv_eq_zero_of_eqOn_comp_lineDisc {ε : ℝ} (hε : 0 < ε) {φ : ℂ → ℂ}
    (h : EqOn squaredLineDisc (lineDisc ∘ φ) (ball 0 ε)) : deriv φ 0 = 0 := by
  have hφ : φ =ᶠ[𝓝 0] fun ζ ↦ ζ ^ 2 :=
    Filter.eventuallyEq_of_mem (ball_mem_nhds 0 hε) (eqOn_sq_of_eqOn_comp_lineDisc h)
  rw [hφ.deriv_eq]
  simp

/-- **A factorization through a critical second branch.** Near `0`, the disc `u₁(ζ) = (ζ², 0)`
factors as `u₀ ∘ φ` through `u₀(z) = (z, 0)`, with `φ` holomorphic, `φ 0 = 0`, `φ(ζ) = ζ²` and
`φ'(0) = 0`. -/
theorem exists_eqOn_comp_lineDisc_and_eqOn_sq :
    ∃ ε > 0, ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball 0 ε) ∧ φ 0 = 0 ∧
      EqOn squaredLineDisc (lineDisc ∘ φ) (ball 0 ε) ∧ EqOn φ (· ^ 2) (ball 0 ε) ∧
        deriv φ 0 = 0 := by
  -- McDuff–Salamon's Lemma 2.4.3 for the constant structure `i` and the coincidences
  -- `u₀(ζ_ν²) = u₁(ζ_ν)` at `ζ_ν = 1 / (ν + 1)`
  set J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ := fun _ ↦ I • ContinuousLinearMap.id ℝ (ℂ × ℂ)
  have hline : ContDiff ℝ 2 lineDisc := contDiff_id.prodMk contDiff_const
  have hsq : ContDiff ℝ 1 squaredLineDisc := (contDiff_id.pow 2).prodMk contDiff_const
  obtain ⟨ε, hε, φ, hφ, hφ0, -, h⟩ := exists_eqOn_comp_of_cauchyRiemann (J := J)
    (U₀ := univ) (U₁ := univ) (u₀ := lineDisc) (u₁ := squaredLineDisc) isOpen_univ isOpen_univ
    isOpen_univ (mem_univ 0) (mem_univ 0) contDiffOn_const hline.contDiffOn (mapsTo_univ _ _)
    hsq.contDiffOn (fun _ _ v ↦ by simp [J, smul_smul])
    (fun z _ ↦ by rw [fderiv_lineDisc_apply_I]; simp [J])
    (fun ζ _ ↦ by rw [fderiv_squaredLineDisc_apply_I]; simp [J, ← mul_assoc])
    (fun h ↦ by simpa using congrArg (· 1) h)
    (z := fun ν ↦ (1 / ((ν : ℂ) + 1)) ^ 2) (ζ := fun ν ↦ 1 / ((ν : ℂ) + 1))
    (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).pow 2)
    tendsto_one_div_add_atTop_nhds_zero_nat
    (fun ν ↦ one_div_ne_zero (Nat.cast_add_one_ne_zero ν))
    (fun ν ↦ by simp)
  exact ⟨ε, hε, φ, hφ, hφ0, h, eqOn_sq_of_eqOn_comp_lineDisc h,
    deriv_eq_zero_of_eqOn_comp_lineDisc hε h⟩

/-! ### The constant map -/

section Constant

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The zero map solves the Cauchy–Riemann equation `∂ₜu = J(u) ∂ₛu` for every structure `J`. -/
theorem fderiv_zero_apply_I (J : V → V →L[ℝ] V) (z : ℂ) :
    fderiv ℝ (fun _ : ℂ ↦ (0 : V)) z I =
      J ((fun _ : ℂ ↦ (0 : V)) z) (fderiv ℝ (fun _ : ℂ ↦ (0 : V)) z 1) := by
  simp

omit [NormedSpace ℝ V] in
/-- **The zeros of the zero map are not isolated.** The zero map solves the Cauchy–Riemann
equation for every `J` (`fderiv_zero_apply_I`), but its zeros fill every disc, so the hypothesis
that the curve is not identically `x₀` cannot be dropped from
`TauCeti.setOf_ne_mem_codiscreteWithin_of_cauchyRiemann`. -/
theorem setOf_ne_zero_notMem_codiscreteWithin_ball {r : ℝ} (hr : 0 < r) :
    {z : ℂ | (fun _ : ℂ ↦ (0 : V)) z ≠ 0} ∉ codiscreteWithin (ball (0 : ℂ) r) := by
  have hne := (isOpen_ball (x := (0 : ℂ))).preperfect.codiscreteWithin_neBot (nonempty_ball.2 hr)
  rw [show {z : ℂ | (fun _ : ℂ ↦ (0 : V)) z ≠ 0} = ∅ by simp]
  exact fun h ↦ hne.ne (empty_mem_iff_bot.1 h)

/-- **The critical points of the zero map are not isolated.** Every point is a critical point of the
zero map, so the hypothesis that the curve is not constant cannot be dropped from
`TauCeti.setOf_fderiv_ne_zero_mem_codiscreteWithin_of_cauchyRiemann`. -/
theorem setOf_fderiv_ne_zero_notMem_codiscreteWithin_ball {r : ℝ} (hr : 0 < r) :
    {z : ℂ | fderiv ℝ (fun _ : ℂ ↦ (0 : V)) z ≠ 0} ∉ codiscreteWithin (ball (0 : ℂ) r) := by
  have hne := (isOpen_ball (x := (0 : ℂ))).preperfect.codiscreteWithin_neBot (nonempty_ball.2 hr)
  rw [show {z : ℂ | fderiv ℝ (fun _ : ℂ ↦ (0 : V)) z ≠ 0} = ∅ by simp]
  exact fun h ↦ hne.ne (empty_mem_iff_bot.1 h)

end Constant

end TauCeti.Examples.JHolomorphicLocalTheory
