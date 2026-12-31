/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Capping
public import TauCeti.Geometry.Symplectic.Floer.Pullback
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart
public import TauCeti.Analysis.Complex.ThricePuncturedSphere.Exchange
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Curvature
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import Mathlib.MeasureTheory.Group.LIntegral

/-!
# The input-exchange family of pair-of-pants perturbation data

Graded commutativity of the pair-of-pants product compares the product of `a` and `b` with the
product of `b` and `a`. Geometrically the comparison is the holomorphic involution
`σ(w) = 1 - w` of the thrice-punctured sphere `S = ℂ ∖ {0, 1}`, which exchanges the two input
punctures and fixes the output puncture `∞`. If `u` solves the Floer equation for the
pair-of-pants datum `K'` whose input Hamiltonians are exchanged, then `u ∘ σ` solves it for the
pulled-back datum `σ^*K'` and the pulled-back almost complex structures. On the input ends this
pullback is the original pair-of-pants datum `K = TauCeti.Floer.pairOfPantsPerturbation H`,
because `σ` exchanges the end lifts of `0` and `1` exactly. On the output end it is not: the end
lift `φ_∞(z) = 2 exp (-2πz)` is centred at `0`, and `σ` carries it to the end lift centred at `1`,
rotated by half a period. Graded commutativity therefore needs a one-parameter family of
perturbation data joining `K` to `σ^*K'` whose output end moves from the centre `0` to the
centre `1`.

This file constructs that family. For `c ∈ ℝ` the datum
`TauCeti.Floer.exchangePerturbation H c` is the input part of the pair-of-pants datum (its
Hamiltonians on the ends at `0` and `1`) plus the negative plane datum of the output
Hamiltonian `H_∞` (`TauCeti.Floer.negativePlanePerturbation`) translated by `c`. Thus its output
end has the end lift `z ↦ c + φ_∞(z)`, whose asymptotic marker points in the same direction for
every `c`. The output Hamiltonian of the exchanged datum is rotated by half a period,
`H'_∞(t) = H_∞(t + 1/2)` (`TauCeti.Floer.exchangeEndData`), which matches the half-period
rotation of the end at `∞` under `σ`. The main results are:

* `TauCeti.Floer.exchangePerturbation_zero`: at `c = 0` the family is the pair-of-pants datum.
* `TauCeti.Floer.exchangePerturbation_one`: at `c = 1` it is the pullback along `σ` of the
  pair-of-pants datum with exchanged inputs, `σ^*K'(w) = -K'(1 - w)`, since `dσ = -1`;
  applied to this identity with the reflection `z ↦ (1, 0) - z`,
  `TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_comp_const_sub_iff` transfers
  solutions of the Floer equation for the exchanged datum to this end.
* `TauCeti.Floer.exchangePerturbation_cylindricalEndLift` and
  `TauCeti.Floer.exchangePerturbation_add_cylindricalEndLift_inf`: for `0 ≤ c ≤ 1` every member
  is `H_q(t) dt` far out on the input end `q`, in the end lift `φ_q`, and `H_∞(t) dt` far out on
  the output end, in the end lift `c + φ_∞`.
* `TauCeti.Floer.exchangePerturbation_of_norm_le`, `TauCeti.Floer.exchangePerturbation_eq_zero`
  and `TauCeti.Floer.exchangePerturbation_add`: for `0 ≤ c ≤ 1` every member is the pair-of-pants
  datum on the disc `|w| ≤ 3`, vanishes on the annulus `2 ≤ |w - c| ≤ 10`, and off the disc
  `|w - c| < 3/2` is the pair-of-pants datum translated by `c`. So far out it is the
  pair-of-pants datum on the input ends and its translate by `c` on the output end
  (`TauCeti.Floer.exchangePerturbation_eq_of_pos_fst_positiveEndCoord`,
  `TauCeti.Floer.exchangePerturbation_add_eq_of_one_lt_fst_positiveEndCoord`). In the end
  coordinates, beyond the height `2` every member is `H_q(t) dt` on the input end `q`, and its
  translate by `c` is `H_∞(t) dt` on the output end
  (`TauCeti.Floer.exchangePerturbation_eq_smul_endAngularForm`,
  `TauCeti.Floer.exchangePerturbation_add_eq_smul_endAngularForm`).
* `TauCeti.Floer.contMDiffAt_exchangePerturbation`: the family is jointly smooth in the parameter
  `c`, the domain point of `S` and the target point; so is each member in the domain point of `S`,
  in real coordinates, and the target point
  (`TauCeti.Floer.contMDiffAt_exchangePerturbation_apply`), and so are its components
  (`TauCeti.Floer.contMDiffOn_uncurry_exchangePerturbation`), also jointly in the parameter
  (`TauCeti.Floer.contMDiffAt_uncurry_exchangePerturbation_apply`).
* `TauCeti.Floer.contDiffAt_exchangePerturbation_apply`: for `C^n` Hamiltonians on a normed
  space, the components of the family are `C^n` jointly in the parameter `c`, the domain point of
  `S`, in real coordinates, and the target point; in particular every member is `C^n` jointly in
  the domain point and the target point (`TauCeti.Floer.contDiffAt_uncurry_exchangePerturbation`,
  and on `S × V`, `TauCeti.Floer.contDiffOn_uncurry_exchangePerturbation`), and so is the
  translated plane datum on all of `ℂ`
  (`TauCeti.Floer.contDiff_uncurry_negativePlanePerturbation_sub`).
* `TauCeti.SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_exchangePerturbation_le`: for
  Hamiltonians on a manifold with a smooth two-form, such as a closed symplectic manifold, the
  integrated curvature `∫ |R_K|` of every member with `0 ≤ c ≤ 1` is at most `B₀ + B₁ + B_∞`
  along any map, where `|H_q| ≤ B_q`; the bound does not depend on `c`. The symplectic vector
  space case (`TauCeti.SymplecticForm.lintegral_enorm_hamiltonianCurvature_exchangePerturbation_le`)
  is the case of the constant form `TauCeti.SymplecticForm.constSmooth`. Hence the integral of
  the curvature over any set has absolute value at most `B₀ + B₁ + B_∞`
  (`TauCeti.SmoothTwoForm.abs_setIntegral_hamiltonianCurvature_exchangePerturbation_le`).
* `TauCeti.SmoothTwoForm.hamiltonianCurvature_exchangePerturbation_eq_zero`: for `0 ≤ c ≤ 1` and
  `R ≥ 2`, the curvature of every member vanishes on `S` outside the truncation with recentred
  output end `TauCeti.ThricePuncturedSphere.exchangeTruncation c R`; the symplectic vector space
  case is `TauCeti.SymplecticForm.hamiltonianCurvature_exchangePerturbation_eq_zero`.
* `TauCeti.Floer.exchangePerturbation_update_zero_eq_zero`: with the input Hamiltonian `H_0`
  replaced by `0`, every member with `0 ≤ c ≤ 1` vanishes near `0`. For `L > 2` and
  `R ≥ L - 1`, outside `exchangeTruncation c R` this datum agrees with the capped family
  `cappedExchangePerturbation H L c` of `TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping`,
  which caps the input at `0`
  (`TauCeti.Floer.cappedExchangePerturbation_of_notMem_exchangeTruncation`), and it is used to
  transfer its energy identity in
  `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.LeftCapping`.

The input part is supported in two small discs about `0` and `1`, and the translated plane datum
vanishes on the disc of radius `2 exp (2π)` about `c`, so for `0 ≤ c ≤ 1` the two parts have
disjoint supports and the curvature splits into the curvatures of the two parts. The smoothness of
the translated plane datum (`TauCeti.Floer.contMDiffAt_negativePlanePerturbation_sub`) and this
splitting for any datum vanishing away from `c`
(`TauCeti.SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_add_negativePlanePerturbation_sub_le`)
are stated separately, for reuse by other data with a translated output end.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the graded commutativity of the pair-of-pants product.
* P. Seidel, *Fukaya categories and Picard–Lefschetz theory*, EMS (2008), Section 9, on
  perturbation data on punctured surfaces whose ends are related by automorphisms.
-/

public noncomputable section

open Set Real Manifold Topology Function
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture

namespace TauCeti.Floer

variable {M : Type*} {H : Puncture → ℝ → M → ℝ}

/-! ### The exchanged end data -/

/-- The time-dependent end data of the pair of pants with exchanged inputs: the datum of the end
at `0` is `H₁`, that of the end at `1` is `H₀`, and the output datum is rotated by half a period,
`t ↦ H_∞(t + 1/2)`, matching the half-period rotation of the end at `∞` under `w ↦ 1 - w`. The
end data are the Hamiltonians `H_q(t)` of the ends or their almost complex structures `J_q(t)`. -/
def exchangeEndData {Y : Type*} (H : Puncture → ℝ → Y) : Puncture → ℝ → Y
  | .zero => H one
  | .one => H zero
  | .inf => fun t => H inf (t + 1 / 2)

@[simp]
theorem exchangeEndData_zero {Y : Type*} (H : Puncture → ℝ → Y) :
    exchangeEndData H zero = H one :=
  (rfl)

@[simp]
theorem exchangeEndData_one {Y : Type*} (H : Puncture → ℝ → Y) :
    exchangeEndData H one = H zero :=
  (rfl)

@[simp]
theorem exchangeEndData_inf {Y : Type*} (H : Puncture → ℝ → Y) :
    exchangeEndData H inf = fun t => H inf (t + 1 / 2) :=
  (rfl)

/-- The exchanged data of period-one end data have period one. -/
theorem periodic_exchangeEndData {Y : Type*} {G : Puncture → ℝ → Y}
    (hG : ∀ q, Periodic (G q) 1) (q : Puncture) : Periodic (exchangeEndData G q) 1 := by
  cases q
  · simpa using hG one
  · simpa using hG zero
  · simpa using (hG inf).add_const (1 / 2)

/-- The exchanged data of jointly `C^n` end data are jointly `C^n`. -/
theorem contDiff_uncurry_exchangeEndData {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞}
    {G : Puncture → ℝ → E → F} (hG : ∀ q, ContDiff ℝ n (uncurry (G q))) (q : Puncture) :
    ContDiff ℝ n (uncurry (exchangeEndData G q)) := by
  cases q
  · simpa using hG one
  · simpa using hG zero
  · rw [exchangeEndData_inf]
    exact (hG inf).comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)

/-! ### The family -/

/-- **The input-exchange family of perturbation data.** For `c ∈ ℝ` this is the input part of the
pair-of-pants datum of `H`, given by its Hamiltonians on the ends at `0` and `1`, plus the
negative plane datum of the output Hamiltonian `H_∞` translated by `c`. Its output end is
therefore the end at `∞` recentred at `c`, with end lift `z ↦ c + 2 exp (-2πz)`. At `c = 0` it
is the pair-of-pants datum (`TauCeti.Floer.exchangePerturbation_zero`), and at `c = 1` it is the
pullback of the pair-of-pants datum with exchanged inputs along `w ↦ 1 - w`
(`TauCeti.Floer.exchangePerturbation_one`). -/
def exchangePerturbation (H : Puncture → ℝ → M → ℝ) (c : ℝ) (w : ℂ) (x : M) : ℂ →L[ℝ] ℝ :=
  pairOfPantsPerturbation (update H inf 0) w x + negativePlanePerturbation (H inf) (w - c) x

theorem exchangePerturbation_def (H : Puncture → ℝ → M → ℝ) (c : ℝ) (w : ℂ) (x : M) :
    exchangePerturbation H c w x =
      pairOfPantsPerturbation (update H inf 0) w x + negativePlanePerturbation (H inf) (w - c) x :=
  (rfl)

/-- **The start of the family is the pair-of-pants datum.** -/
@[simp]
theorem exchangePerturbation_zero (H : Puncture → ℝ → M → ℝ) :
    exchangePerturbation H 0 = pairOfPantsPerturbation H := by
  funext w x
  simp [exchangePerturbation_def,
    ← pairOfPantsPerturbation_eq_update_inf_add_negativePlanePerturbation]

/-- The input part of the pair-of-pants datum is exchanged by `w ↦ 1 - w`: since `dσ = -1`, the
pullback of the input part with exchanged Hamiltonians is the input part. -/
private theorem pairOfPantsPerturbation_update_exchangeEndData_one_sub (w : ℂ) (x : M) :
    pairOfPantsPerturbation (update (exchangeEndData H) inf 0) (1 - w) x =
      -pairOfPantsPerturbation (update H inf 0) w x := by
  simp [pairOfPantsPerturbation_def, Puncture.sum_univ, endCoord_zero_one_sub,
    endCoord_one_one_sub, endAngularForm_zero_one_sub, endAngularForm_one_one_sub, add_comm]

/-- **The end of the family is the exchanged pair-of-pants datum.** At `c = 1` the family is the
pullback of the pair-of-pants datum `K'` with exchanged Hamiltonians
(`TauCeti.Floer.exchangeEndData`) along the exchange `σ(w) = 1 - w` of the two inputs. Since
`dσ = -1`, this pullback is `w ↦ -K'(1 - w)`. -/
theorem exchangePerturbation_one (hH : Periodic (H inf) 1) (w : ℂ) (x : M) :
    exchangePerturbation H 1 w x =
      -pairOfPantsPerturbation (exchangeEndData H) (1 - w) x := by
  have hplane := negativePlanePerturbation_neg hH (w - 1) x
  rw [neg_sub] at hplane
  rw [pairOfPantsPerturbation_eq_update_inf_add_negativePlanePerturbation,
    pairOfPantsPerturbation_update_exchangeEndData_one_sub, exchangeEndData_inf,
    hplane, exchangePerturbation_def, Complex.ofReal_one]
  abel

/-! ### The ends of the family -/

/-- The translated plane datum vanishes within distance `2` of `c`. -/
theorem negativePlanePerturbation_sub_eq_zero {H : ℝ → M → ℝ} {c : ℝ} {w : ℂ}
    (hw : ‖w - c‖ ≤ 2) (x : M) : negativePlanePerturbation H (w - c) x = 0 :=
  negativePlanePerturbation_eq_zero_of_norm_le
    (hw.trans (by nlinarith [Real.one_le_exp (by positivity : 0 ≤ 2 * π)])) x

/-- The input part of the pair-of-pants datum vanishes at distance at least `1/2` from both `0` and
`1`. -/
private theorem pairOfPantsPerturbation_update_inf_eq_zero {w : ℂ} (h₀ : 1 / 2 ≤ ‖w‖)
    (h₁ : 1 / 2 ≤ ‖w - 1‖) (x : M) : pairOfPantsPerturbation (update H inf 0) w x = 0 := by
  -- On each input end the longitudinal coordinate is nonpositive at such points.
  have hre {q : Puncture} (hq : q ≠ inf) : (q.endCoord w).re ≤ 0 := by
    refine re_endCoord_nonpos_of_le_norm_sub_endCenter hq ?_
    rcases q.endCenter_eq_zero_or_eq_one with h | h <;> rw [h]
    · rwa [sub_zero]
    · exact h₁
  have hcut {q : Puncture} (hq : q ≠ inf) :
      smoothTransition ((q.endCoord w).re - 1) = 0 :=
    smoothTransition.zero_of_nonpos (by linarith [hre hq])
  simp [pairOfPantsPerturbation_def, Puncture.sum_univ, hcut (q := zero) (by decide),
    hcut (q := one) (by decide)]

/-- The input part of the pair-of-pants datum vanishes at distance at least `3/2` from a point
`c ∈ [0, 1]`. -/
theorem pairOfPantsPerturbation_update_inf_eq_zero_of_le_norm_sub {c : ℝ} (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {w : ℂ} (hw : 3 / 2 ≤ ‖w - c‖) (x : M) :
    pairOfPantsPerturbation (update H inf 0) w x = 0 := by
  obtain ⟨h₀, h₁⟩ := half_le_norm_of_le_norm_sub (r := 1) (w := w) (abs_le.2 ⟨by linarith, hc₁⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)
  exact pairOfPantsPerturbation_update_inf_eq_zero h₀ h₁ x

/-- **The family near the inputs.** For `0 ≤ c ≤ 1`, on the disc `|w| ≤ 3` every member of the
family is the pair-of-pants datum. -/
theorem exchangePerturbation_of_norm_le {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {w : ℂ}
    (hw : ‖w‖ ≤ 3) (x : M) : exchangePerturbation H c w x = pairOfPantsPerturbation H w x := by
  have hwc : ‖w - c‖ ≤ 4 := by
    have := norm_sub_le w (c : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg hc₀] at this
    linarith
  rw [exchangePerturbation_def,
    pairOfPantsPerturbation_eq_update_inf_add_negativePlanePerturbation H w x,
    negativePlanePerturbation_eq_zero_of_norm_le
      (hwc.trans (by linarith [fourteen_le_two_mul_exp_two_pi])),
    negativePlanePerturbation_eq_zero_of_norm_le
      (hw.trans (by linarith [fourteen_le_two_mul_exp_two_pi]))]

/-- **The family vanishes between its ends.** For `0 ≤ c ≤ 1`, on the annulus
`2 ≤ |w - c| ≤ 10` the member `c` of the family vanishes. -/
theorem exchangePerturbation_eq_zero {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {w : ℂ}
    (hw₁ : 2 ≤ ‖w - c‖) (hw₂ : ‖w - c‖ ≤ 10) (x : M) : exchangePerturbation H c w x = 0 := by
  rw [exchangePerturbation_def,
    pairOfPantsPerturbation_update_inf_eq_zero_of_le_norm_sub hc₀ hc₁ (by linarith),
    negativePlanePerturbation_eq_zero_of_norm_le
      (hw₂.trans (by linarith [fourteen_le_two_mul_exp_two_pi])), add_zero]

/-- Within distance `1/2` of `0`, the input-exchange datum of the Hamiltonians with `H_0` replaced
by `0` vanishes, for `0 ≤ c ≤ 1`. -/
theorem exchangePerturbation_update_zero_eq_zero {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {w : ℂ}
    (hw : ‖w‖ ≤ 1 / 2) (x : M) : exchangePerturbation (update H zero 0) c w x = 0 := by
  have hw₁ : 1 / 2 ≤ ‖w - 1‖ := by
    have h := norm_sub_norm_le (1 : ℂ) w
    rw [norm_one, norm_sub_rev] at h
    linarith
  have hre : (one.endCoord w).re ≤ 0 :=
    re_endCoord_nonpos_of_le_norm_sub_endCenter (by decide) (by rwa [endCenter_one])
  have hcut : smoothTransition ((one.endCoord w).re - 1) = 0 :=
    smoothTransition.zero_of_nonpos (by linarith)
  have hwc : ‖w - c‖ ≤ 2 * Real.exp (2 * π) := by
    have h := norm_sub_le w (c : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg hc₀] at h
    nlinarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ 2 * π)]
  rw [exchangePerturbation_def, negativePlanePerturbation_eq_zero_of_norm_le hwc, add_zero]
  simp [pairOfPantsPerturbation_def, Puncture.sum_univ, hcut]

/-- **The family near the output is a translate.** For `0 ≤ c ≤ 1`, off the disc `|w| < 3/2`,
the member `c` of the family at `w + c` is the pair-of-pants datum at `w`: only the translated
output part remains. -/
theorem exchangePerturbation_add {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {w : ℂ} (hw : 3 / 2 ≤ ‖w‖)
    (x : M) : exchangePerturbation H c (w + c) x = pairOfPantsPerturbation H w x := by
  rw [exchangePerturbation_def, add_sub_cancel_right,
    pairOfPantsPerturbation_update_inf_eq_zero_of_le_norm_sub hc₀ hc₁ (by simpa using hw),
    pairOfPantsPerturbation_eq_update_inf_add_negativePlanePerturbation H w x,
    pairOfPantsPerturbation_update_inf_eq_zero_of_le_norm_sub le_rfl zero_le_one
      (by simpa using hw)]

/-- **The family far out on an input end.** For `0 ≤ c ≤ 1`, on the part `s > 0` of an input end,
every member of the family is the pair-of-pants datum. -/
theorem exchangePerturbation_eq_of_pos_fst_positiveEndCoord {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {q : Puncture} (hq : q ≠ inf) {z : ℝ × ℝ} (hz : 0 < (positiveEndCoord q z).1) (x : M) :
    exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x =
      pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x := by
  rw [fst_positiveEndCoord, endSign_eq_one hq, one_mul] at hz
  exact exchangePerturbation_of_norm_le hc₀ hc₁
    (by linarith [norm_lt_three_halves_of_re_endCoord_pos hq hz]) x

/-- **The family far out on the output end.** For `0 ≤ c ≤ 1`, beyond the height `1` of the
output end, the member `c` of the family at `z + (c, 0)` is the pair-of-pants datum at `z`. -/
theorem exchangePerturbation_add_eq_of_one_lt_fst_positiveEndCoord {c : ℝ} (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {z : ℝ × ℝ} (hz : 1 < (positiveEndCoord inf z).1) (x : M) :
    exchangePerturbation H c (Complex.equivRealProdCLM.symm (z + (c, 0))) x =
      pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x := by
  rw [TauCeti.Complex.equivRealProdCLM_symm_add_prodMk_zero, exchangePerturbation_add hc₀ hc₁
    (by linarith [eight_lt_norm_of_one_lt_fst_positiveEndCoord_inf hz])]

/-- **The family is `H_q(t) dt` far out on an input end.** For `0 ≤ c ≤ 1`, beyond the height `2`
of an input end `q`, every member of the family is `H_q(t) dt` in the end coordinate of `q`. -/
theorem exchangePerturbation_eq_smul_endAngularForm {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {q : Puncture} (hq : q ≠ inf) {w : ℂ} (hw : 2 ≤ q.endSign * (q.endCoord w).re) (x : M) :
    exchangePerturbation H c w x = H q (q.endCoord w).im x • q.endAngularForm w := by
  have h := exchangePerturbation_eq_of_pos_fst_positiveEndCoord (H := H) hc₀ hc₁ hq
    (z := Complex.equivRealProdCLM w) (by
      rw [fst_positiveEndCoord, ContinuousLinearEquiv.symm_apply_apply]
      linarith) x
  rw [ContinuousLinearEquiv.symm_apply_apply] at h
  rw [h, pairOfPantsPerturbation_eq_smul_endAngularForm hw]

/-- **The family is `H_∞(t) dt` far out on the output end recentred at `c`.** For `0 ≤ c ≤ 1`,
beyond the height `2` of the output end, the member `c` of the family at `w + c` is `H_∞(t) dt` in
the end coordinate of `∞` at `w`. -/
theorem exchangePerturbation_add_eq_smul_endAngularForm {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {w : ℂ} (hw : 2 ≤ -(inf.endCoord w).re) (x : M) :
    exchangePerturbation H c (w + c) x = H inf (inf.endCoord w).im x • inf.endAngularForm w := by
  -- The point is far from `0`, so off the disc on which the input data live.
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [← endCenter_inf, re_endCoord_endCenter, neg_zero] at hw
    norm_num at hw
  have hnorm : 3 / 2 ≤ ‖w‖ := by
    have h := (lt_neg_re_endCoord_inf_iff (r := 1) hw0).1 (by linarith)
    linarith [Real.add_one_le_exp (2 * π * 1), Real.pi_pos]
  rw [exchangePerturbation_add hc₀ hc₁ hnorm,
    pairOfPantsPerturbation_eq_smul_endAngularForm (r := inf) (by simpa using hw)]

/-- Far out on the output end recentred at `c`, the member `c` of the family, read through
`w ↦ c + 1 w`, is `H_∞(t) dt`: the form of
`TauCeti.Floer.exchangePerturbation_add_eq_smul_endAngularForm` taken by the results at an end read
through an affine map, for `0 ≤ c ≤ 1`. -/
theorem exchangePerturbation_add_one_mul_comp_eq_smul_endAngularForm {c : ℝ} (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) (w : ℂ) (x : M) (hw : 2 ≤ inf.endSign * (inf.endCoord w).re) :
    (exchangePerturbation H c (c + 1 * w) x).comp (ContinuousLinearMap.mul ℝ ℂ 1) =
      H inf (inf.endCoord w).im x • inf.endAngularForm w := by
  rw [endSign_inf, neg_one_mul] at hw
  rw [one_mul, add_comm, ← exchangePerturbation_add_eq_smul_endAngularForm hc₀ hc₁ hw x]
  ext v
  simp

/-- On the part `s > 0` of an input end `q`, for `0 ≤ c ≤ 1`, the components of the member `c` of
the family are those of the pair-of-pants perturbation. -/
theorem exchangePerturbation_components_eq_of_pos_fst_positiveEndCoord {c : ℝ} (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {q : Puncture} (hq : q ≠ inf) {z : ℝ × ℝ} (hz : 0 < (positiveEndCoord q z).1) :
    (fun x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1) =
        (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
      (fun x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) =
        fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I := by
  have h := exchangePerturbation_eq_of_pos_fst_positiveEndCoord (H := H) hc₀ hc₁ hq hz
  exact ⟨funext fun x ↦ by rw [h], funext fun x ↦ by rw [h]⟩

/-- Beyond the height `1` of the output end, for `0 ≤ c ≤ 1`, the components of the member `c` of
the family at `z + (c, 0)` are those of the pair-of-pants perturbation at `z`. -/
theorem exchangePerturbation_add_components_eq_of_one_lt_fst_positiveEndCoord {c : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {z : ℝ × ℝ} (hz : 1 < (positiveEndCoord inf z).1) :
    (fun x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm (z + (c, 0))) x 1) =
        (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
      (fun x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm (z + (c, 0))) x
          Complex.I) =
        fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I := by
  have h := exchangePerturbation_add_eq_of_one_lt_fst_positiveEndCoord (H := H) hc₀ hc₁ hz
  exact ⟨funext fun x ↦ by rw [h], funext fun x ↦ by rw [h]⟩

/-- **The family on an input end.** For `0 ≤ c ≤ 1`, on the part `s > 0` of an input end `q`, the
pullback of every member of the family along the end lift `φ_q` is the continuation datum
`β(s - 1) H_q(t) dt` of the pair of pants: it sends a tangent vector `v` of the cylinder to
`Im v · β(Re z - 1) H_q(Im z)`. -/
theorem exchangePerturbation_cylindricalEndLift_of_pos {q : Puncture} (hq : q ≠ inf)
    (hH : Periodic (H q) 1) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {z : ℂ} (hz : 0 < z.re) (x : M)
    (v : ℂ) :
    exchangePerturbation H c (q.cylindricalEndLift z) x (deriv q.cylindricalEndLift z * v) =
      v.im * (smoothTransition (z.re - 1) * H q z.im x) := by
  rw [exchangePerturbation_def, negativePlanePerturbation_sub_eq_zero
    (norm_cylindricalEndLift_sub_le hq hc₀ hc₁ hz.le), add_zero,
    pairOfPantsPerturbation_cylindricalEndLift_of_pos (by simpa [update_of_ne hq] using hH)
      (by rwa [endSign_eq_one hq, one_mul])]
  simp [update_of_ne hq, endSign_eq_one hq]

/-- **The family is `H_q(t) dt` far out on an input end.** For `0 ≤ c ≤ 1`, on the part `s ≥ 2`
of an input end `q`, the pullback of every member of the family along the end lift `φ_q` sends a
tangent vector `v` of the cylinder to `Im v · H_q(Im z)`. -/
theorem exchangePerturbation_cylindricalEndLift {q : Puncture} (hq : q ≠ inf)
    (hH : Periodic (H q) 1) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {z : ℂ} (hz : 2 ≤ z.re) (x : M)
    (v : ℂ) :
    exchangePerturbation H c (q.cylindricalEndLift z) x (deriv q.cylindricalEndLift z * v) =
      v.im * H q z.im x := by
  rw [exchangePerturbation_cylindricalEndLift_of_pos hq hH hc₀ hc₁ (by linarith),
    smoothTransition.one_of_one_le (by linarith), one_mul]

/-- **The family on the output end.** For `0 ≤ c ≤ 1`, on the part `s < 0` of the output end
recentred at `c`, with end lift `z ↦ c + φ_∞(z)`, the pullback of the member `c` of the family is
the continuation datum `β(-s - 1) H_∞(t) dt`: it sends a tangent vector `v` of the cylinder to
`Im v · β(-Re z - 1) H_∞(Im z)`. -/
theorem exchangePerturbation_add_cylindricalEndLift_inf_of_neg (hH : Periodic (H inf) 1) {c : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {z : ℂ} (hz : z.re < 0) (x : M) (v : ℂ) :
    exchangePerturbation H c (c + inf.cylindricalEndLift z) x
        (deriv inf.cylindricalEndLift z * v) =
      v.im * (smoothTransition (-z.re - 1) * H inf z.im x) := by
  -- The end lift at `∞` stays at distance more than `2` from `0` on the part `s < 0`.
  have hφ : 2 ≤ ‖inf.cylindricalEndLift z‖ := by
    simpa using two_mul_exp_le_norm_cylindricalEndLift_inf (R := 0) (z := z) (by linarith)
  have hw : 3 / 2 ≤ ‖(c : ℂ) + inf.cylindricalEndLift z - c‖ := by
    rw [add_sub_cancel_left]
    linarith
  rw [exchangePerturbation_def,
    pairOfPantsPerturbation_update_inf_eq_zero_of_le_norm_sub hc₀ hc₁ hw, zero_add,
    add_sub_cancel_left, negativePlanePerturbation_cylindricalEndLift_apply hH]

/-- **The family is `H_∞(t) dt` far out on the output end.** For `0 ≤ c ≤ 1`, on the part
`s ≤ -2` of the output end recentred at `c`, the pullback of the member `c` of the family along the
end lift `z ↦ c + φ_∞(z)` sends a tangent vector `v` of the cylinder to `Im v · H_∞(Im z)`. -/
theorem exchangePerturbation_add_cylindricalEndLift_inf (hH : Periodic (H inf) 1) {c : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {z : ℂ} (hz : z.re ≤ -2) (x : M) (v : ℂ) :
    exchangePerturbation H c (c + inf.cylindricalEndLift z) x
        (deriv inf.cylindricalEndLift z * v) =
      v.im * H inf z.im x := by
  rw [exchangePerturbation_add_cylindricalEndLift_inf_of_neg hH hc₀ hc₁ (by linarith),
    smoothTransition.one_of_one_le (by linarith), one_mul]

/-! ### Smoothness of the family -/

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]

/-- The exchanged data of end data which are jointly `C^n` on `ℝ × M` are jointly `C^n`. -/
theorem contMDiff_uncurry_exchangeEndData {n : WithTop ℕ∞} {G : Puncture → ℝ → M → ℝ}
    (hG : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry (G q))) (q : Puncture) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry (exchangeEndData G q)) := by
  cases q
  · simpa using hG one
  · simpa using hG zero
  · rw [exchangeEndData_inf]
    exact (hG inf).comp
      (((contDiff_id.add contDiff_const).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)

/-- **The translated plane datum is smooth.** For a period-one Hamiltonian of class `C^n` on
`ℝ × M`, the negative plane datum translated by the parameter, `(c, w, x) ↦ K(w - c)(x)`, is `C^n`
jointly in the parameter `c ∈ ℝ`, the domain point `w ∈ ℂ` and the target point. -/
theorem contMDiffAt_negativePlanePerturbation_sub {n : ℕ∞} {Hp : ℝ → M → ℝ} (hH : Periodic Hp 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry Hp)) (p₀ : ℝ × (ℂ × M)) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℂ).prod I)) 𝓘(ℝ, ℂ →L[ℝ] ℝ) n
      (fun p : ℝ × (ℂ × M) => negativePlanePerturbation Hp (p.2.1 - p.1) p.2.2) p₀ := by
  have hsub : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℂ).prod I)) 𝓘(ℝ, ℂ) n
      (fun p : ℝ × (ℂ × M) => p.2.1 - (p.1 : ℂ)) p₀ :=
    (contMDiffAt_fst.comp _ contMDiffAt_snd).sub
      (Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp _ contMDiffAt_fst)
  exact (contMDiff_negativePlanePerturbation hH hHs).contMDiffAt.comp
    (f := fun p : ℝ × (ℂ × M) => (p.2.1 - (p.1 : ℂ), p.2.2)) _
    (hsub.prodMk (contMDiffAt_snd.comp _ contMDiffAt_snd))

/-- **The family is smooth.** For period-one Hamiltonians of class `C^n` on `ℝ × M`, the family
is `C^n` jointly in the parameter `c ∈ ℝ`, the domain point of the thrice-punctured sphere
`S = ℂ ∖ {0, 1}` and the target point. -/
theorem contMDiffAt_exchangePerturbation {n : ℕ∞} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry (H q))) (c : ℝ)
    (w : ThricePuncturedSphere) (x : M) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℂ).prod I)) 𝓘(ℝ, ℂ →L[ℝ] ℝ) n
      (fun p : ℝ × (ℂ × M) => exchangePerturbation H p.1 p.2.1 p.2.2) (c, ((w : ℂ), x)) := by
  -- The input part does not depend on the parameter.
  have hin : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℂ).prod I)) 𝓘(ℝ, ℂ →L[ℝ] ℝ) n
      (fun p : ℝ × (ℂ × M) => pairOfPantsPerturbation (update H inf 0) p.2.1 p.2.2)
      (c, ((w : ℂ), x)) :=
    (contMDiffAt_pairOfPantsPerturbation (forall_update_zero (P := fun f => Periodic f 1)
      (fun _ => rfl) hH inf) (forall_update_zero
        (P := fun f => ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry f)) contMDiff_const hHs inf)
      w x).comp (c, ((w : ℂ), x)) contMDiffAt_snd
  exact hin.add (contMDiffAt_negativePlanePerturbation_sub (hH inf) (hHs inf) _)

/-- **Each member of the family is smooth on `S`.** For period-one Hamiltonians of class `C^n` on
`ℝ × M`, the member `c` of the family is `C^n` jointly in the domain point and the target point at
every point of the thrice-punctured sphere `S = ℂ ∖ {0, 1}`, given in real coordinates. -/
theorem contMDiffAt_exchangePerturbation_apply {n : ℕ∞} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry (H q))) (c : ℝ) :
    ∀ z ∈ thricePuncturedSphereReal, ∀ x, ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) n
      (fun p : ℂ × M ↦ exchangePerturbation H c p.1 p.2) (Complex.equivRealProdCLM.symm z, x) :=
  fun _ hz x ↦
    (contMDiffAt_exchangePerturbation hH hHs c ⟨_, mem_thricePuncturedSphereReal_iff.1 hz⟩ x).comp
      (f := fun p : ℂ × M ↦ (c, p)) _ (contMDiffAt_const.prodMk contMDiffAt_id)

/-- **The components of each member are smooth on `S`.** For period-one Hamiltonians of class
`C^n` on `ℝ × M`, the components of the member `c` of the family are `C^n` jointly in the domain
point of `S = ℂ ∖ {0, 1}`, in real coordinates, and the target point. -/
theorem contMDiffOn_uncurry_exchangePerturbation {n : ℕ∞} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry (H q))) (c : ℝ) (v : ℂ) :
    ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n
      (uncurry fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x v)
      (thricePuncturedSphereReal ×ˢ univ) := by
  rintro ⟨z, x⟩ ⟨hz, -⟩
  exact (((contMDiffAt_exchangePerturbation_apply hH hHs c z hz x).comp (z, x)
    ((Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp contMDiff_fst).contMDiffAt.prodMk
      contMDiffAt_snd)).clm_apply contMDiffAt_const).contMDiffWithinAt

/-- **The components of the family are smooth in the parameter.** For period-one Hamiltonians of
class `C^n` on `ℝ × M`, each component of the family is `C^n` jointly in the parameter `c`, the
domain point of `S = ℂ ∖ {0, 1}`, in real coordinates, and the target point. -/
theorem contMDiffAt_uncurry_exchangePerturbation_apply {n : ℕ∞} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry (H q))) (v : ℂ)
    {p : ℝ × (ℝ × ℝ)} (hp : p.2 ∈ thricePuncturedSphereReal) (x : M) :
    ContMDiffAt (𝓘(ℝ, ℝ × (ℝ × ℝ)).prod I) 𝓘(ℝ) n
      (uncurry fun (p : ℝ × (ℝ × ℝ)) x ↦
        exchangePerturbation H p.1 (Complex.equivRealProdCLM.symm p.2) x v) (p, x) :=
  ((contMDiffAt_exchangePerturbation hH hHs p.1 ⟨_, mem_thricePuncturedSphereReal_iff.1 hp⟩ x).comp
    (p, x) contMDiff_prodMk_equivRealProdCLM_symm.contMDiffAt).clm_apply contMDiffAt_const

end TauCeti.Floer

namespace TauCeti.Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : Puncture → ℝ → V → ℝ}

/-- **The translated plane datum is `C^n` in real coordinates.** For a period-one `C^n`
Hamiltonian on a normed space, the negative plane datum translated by `c ∈ ℝ` is `C^n` jointly in
the domain point, in real coordinates, and the target point. -/
theorem contDiff_uncurry_negativePlanePerturbation_sub {n : ℕ∞} {Hp : ℝ → V → ℝ}
    (hH : Periodic Hp 1) (hHs : ContDiff ℝ n (uncurry Hp)) (c : ℝ) (v : ℂ) :
    ContDiff ℝ n (uncurry fun z x ↦
      negativePlanePerturbation Hp (Complex.equivRealProdCLM.symm z - c) x v) := by
  have h := (contDiff_negativePlanePerturbation_apply hH hHs v).comp
    (f := fun p : (ℝ × ℝ) × V ↦ (p.1 - (c, 0), p.2)) (by fun_prop)
  simp only [Function.comp_def, uncurry,
    TauCeti.Complex.equivRealProdCLM_symm_sub_prodMk_zero] at h
  exact h

/-- **The family is smooth in real coordinates.** For period-one `C^n` Hamiltonians on a normed
space, the components of the family are `C^n` jointly in the parameter `c`, the domain point of
`S = ℂ ∖ {0, 1}`, in real coordinates, and the target point. -/
theorem contDiffAt_exchangePerturbation_apply {n : ℕ∞} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ n (uncurry (H q))) (c : ℝ) {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) (x : V) (v : ℂ) :
    ContDiffAt ℝ n (fun p : ℝ × ((ℝ × ℝ) × V) ↦
      exchangePerturbation H p.1 (Complex.equivRealProdCLM.symm p.2.1) p.2.2 v) (c, (z, x)) := by
  have h := contMDiffAt_exchangePerturbation (I := 𝓘(ℝ, V)) hH
    (fun q ↦ contMDiff_prod_modelWithCornersSelf_iff.2 (hHs q).contMDiff) c ⟨_, hz⟩ x
  exact contMDiffAt_iff_contDiffAt.1 ((h.comp (c, (z, x))
    contMDiff_prodMap_id_prodMap_equivRealProdCLM_symm.contMDiffAt).clm_apply contMDiffAt_const)

/-- **The family is `C^n` in real coordinates.** For period-one `C^n` Hamiltonians on a normed
space, the member `c` of the family is `C^n` jointly in the domain point of
`S = ℂ ∖ {0, 1}`, in real coordinates, and the target point. -/
theorem contDiffAt_uncurry_exchangePerturbation {n : ℕ∞} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ n (uncurry (H q))) (c : ℝ) {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) (x : V) (v : ℂ) :
    ContDiffAt ℝ n
      (uncurry fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x v)
      (z, x) :=
  (contDiffAt_exchangePerturbation_apply hH hHs c hz x v).comp (z, x)
    (f := fun p : (ℝ × ℝ) × V ↦ (c, p)) (by fun_prop)

/-- **The family is `C^n` on `S × V`.** For period-one `C^n` Hamiltonians on a normed space, the
member `c` of the family is `C^n` on `S × V`, jointly in the domain point of `S = ℂ ∖ {0, 1}`, in
real coordinates, and the target point. -/
theorem contDiffOn_uncurry_exchangePerturbation {n : ℕ∞} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ n (uncurry (H q))) (c : ℝ) (v : ℂ) :
    ContDiffOn ℝ n
      (uncurry fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x v)
      (thricePuncturedSphereReal ×ˢ univ) := fun p hp ↦
  (contDiffAt_uncurry_exchangePerturbation hH hHs c hp.1 p.2 v).contDiffWithinAt

end TauCeti.Floer

namespace TauCeti.SmoothTwoForm

open Floer MeasureTheory

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  {H : Puncture → ℝ → M → ℝ}

/-- **Curvature of a datum plus a far-away translated plane datum.** Let `K` be a perturbation
datum on `ℂ` vanishing at distance at least `3` from `c ∈ ℝ`, and let `P` be the negative plane
datum of a period-one `C¹` Hamiltonian `H_p` with `|H_p| ≤ B_p`. The plane datum translated by `c`
vanishes on the disc of radius `2 exp (2π)` about `c`, so the two data have disjoint supports, and
for every map `u` into the target the integrated curvature of `K + P(· - c)` over the plane is at
most that of `K` plus `B_p`. -/
theorem lintegral_enorm_hamiltonianCurvature_add_negativePlanePerturbation_sub_le
    (ω : SmoothTwoForm I M) {K : ℂ → M → ℂ →L[ℝ] ℝ} {Hp : ℝ → M → ℝ} (hH : Periodic Hp 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hp)) {Bp : ℝ}
    (hB : ∀ t x, |Hp t x| ≤ Bp) {c : ℝ} (hK : ∀ w : ℂ, 3 ≤ ‖w - c‖ → ∀ x, K w x = 0)
    (u : ℝ × ℝ → M) :
    ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ (K (Complex.equivRealProdCLM.symm z) x +
          negativePlanePerturbation Hp (Complex.equivRealProdCLM.symm z - c) x) 1)
        (fun z x ↦ (K (Complex.equivRealProdCLM.symm z) x +
          negativePlanePerturbation Hp (Complex.equivRealProdCLM.symm z - c) x) Complex.I)
        z (u z)‖ₑ ≤
      (∫⁻ z, ‖ω.hamiltonianCurvature (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z)‖ₑ) +
        ENNReal.ofReal Bp := by
  set e := Complex.equivRealProdCLM.symm
  -- The two parts of the datum, as components in real coordinates.
  set Ki : ℂ → ℝ × ℝ → M → ℝ := fun v z x ↦ K (e z) x v
  set Kp : ℂ → ℝ × ℝ → M → ℝ := fun v z x ↦ negativePlanePerturbation Hp (e z) x v
  set a : ℝ × ℝ := ((c : ℝ), (0 : ℝ))
  have he (z : ℝ × ℝ) : e z - c = e (z + -a) := by
    simp only [e, a, map_add, map_neg]
    apply Complex.ext <;> simp [sub_eq_add_neg]
  -- Near the disc `‖w - c‖ < 2 exp (2π)` the datum is `K`; outside the disc it is the
  -- translated plane datum.
  set A : Set (ℝ × ℝ) := {z | ‖e z - c‖ < 2 * Real.exp (2 * π)}
  have hcont : Continuous fun z : ℝ × ℝ => ‖e z - c‖ := (e.continuous.sub continuous_const).norm
  have hA : IsOpen A := isOpen_lt hcont continuous_const
  have hexp : 3 < 2 * Real.exp (2 * π) := by linarith [fourteen_le_two_mul_exp_two_pi]
  have hin (v : ℂ) {z : ℝ × ℝ} (hz : z ∈ A) :
      (fun z x ↦ (K (e z) x + negativePlanePerturbation Hp (e z - c) x) v) =ᶠ[𝓝 z] Ki v := by
    filter_upwards [hA.mem_nhds hz] with z' hz'
    funext x
    rw [negativePlanePerturbation_eq_zero_of_norm_le hz'.le, add_zero]
  have hout (v : ℂ) {z : ℝ × ℝ} (hz : z ∉ A) :
      (fun z x ↦ (K (e z) x + negativePlanePerturbation Hp (e z - c) x) v) =ᶠ[𝓝 z]
        fun z ↦ Kp v (z + -a) := by
    have h3 : 3 < ‖e z - c‖ := hexp.trans_le (not_lt.1 hz)
    filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds h3] with z' hz'
    funext x
    simp only [Kp, hK _ hz'.le, zero_add, he]
  -- Hence the curvature is that of one of the two parts at every point.
  have hRin {z : ℝ × ℝ} (hz : z ∈ A) :
      ω.hamiltonianCurvature
        (fun z x ↦ (K (e z) x + negativePlanePerturbation Hp (e z - c) x) 1)
        (fun z x ↦ (K (e z) x + negativePlanePerturbation Hp (e z - c) x) Complex.I) z =
      ω.hamiltonianCurvature (Ki 1) (Ki Complex.I) z :=
    ω.hamiltonianCurvature_congr_of_eventuallyEq (hin 1 hz) (hin Complex.I hz)
  have hRout {z : ℝ × ℝ} (hz : z ∈ Aᶜ) :
      ω.hamiltonianCurvature
        (fun z x ↦ (K (e z) x + negativePlanePerturbation Hp (e z - c) x) 1)
        (fun z x ↦ (K (e z) x + negativePlanePerturbation Hp (e z - c) x) Complex.I) z =
      ω.hamiltonianCurvature (fun w ↦ Kp 1 (w + -a)) (fun w ↦ Kp Complex.I (w + -a)) z :=
    ω.hamiltonianCurvature_congr_of_eventuallyEq (hout 1 hz) (hout Complex.I hz)
  -- The bound for the translated plane datum.
  have hBpl : ∫⁻ z, ‖ω.hamiltonianCurvature (fun w ↦ Kp 1 (w + -a))
      (fun w ↦ Kp Complex.I (w + -a)) z (u z)‖ₑ ≤ ENNReal.ofReal Bp := by
    have h := ω.lintegral_enorm_hamiltonianCurvature_comp_add_right (Kp 1) (Kp Complex.I)
      (fun z ↦ u (z - -a)) (-a)
    simp only [add_sub_cancel_right] at h
    rw [h]
    exact ω.lintegral_enorm_hamiltonianCurvature_negativePlanePerturbation_le hH hHs hB
      (fun z ↦ u (z - -a))
  calc _ = (∫⁻ z in A, ‖ω.hamiltonianCurvature
            (fun z x ↦ (K (e z) x + negativePlanePerturbation Hp (e z - c) x) 1)
            (fun z x ↦ (K (e z) x + negativePlanePerturbation Hp (e z - c) x) Complex.I) z
            (u z)‖ₑ) +
          ∫⁻ z in Aᶜ, ‖ω.hamiltonianCurvature
            (fun z x ↦ (K (e z) x + negativePlanePerturbation Hp (e z - c) x) 1)
            (fun z x ↦ (K (e z) x + negativePlanePerturbation Hp (e z - c) x) Complex.I) z
            (u z)‖ₑ :=
        (lintegral_add_compl _ hA.measurableSet).symm
    _ = (∫⁻ z in A, ‖ω.hamiltonianCurvature (Ki 1) (Ki Complex.I) z (u z)‖ₑ) +
          ∫⁻ z in Aᶜ, ‖ω.hamiltonianCurvature (fun w ↦ Kp 1 (w + -a))
            (fun w ↦ Kp Complex.I (w + -a)) z (u z)‖ₑ := by
        congr 1
        · exact setLIntegral_congr_fun hA.measurableSet fun z hz => by rw [hRin hz]
        · exact setLIntegral_congr_fun hA.measurableSet.compl fun z hz => by rw [hRout hz]
    _ ≤ (∫⁻ z, ‖ω.hamiltonianCurvature (Ki 1) (Ki Complex.I) z (u z)‖ₑ) +
          ∫⁻ z, ‖ω.hamiltonianCurvature (fun w ↦ Kp 1 (w + -a))
            (fun w ↦ Kp Complex.I (w + -a)) z (u z)‖ₑ :=
        add_le_add (setLIntegral_le_lintegral _ _) (setLIntegral_le_lintegral _ _)
    _ ≤ _ := add_le_add le_rfl hBpl

/-- **The integrated curvature of the input-exchange family is bounded uniformly.** Let `K` be the
member `c ∈ [0, 1]` of the input-exchange family of period-one `C¹` Hamiltonians `H_q` on a
manifold `M` with a two-form `ω`, with `|H_q| ≤ B_q`, and write its components in the global
coordinate `z = s + i t` of `ℂ` as `K_s(z) = K(z)(1)` and `K_t(z) = K(z)(i)`. Then for every map
`u` into `M`, the integral of `|R_K(z, u(z))|` over the plane is at most `B₀ + B₁ + B_∞`, which
does not depend on `c`. -/
theorem lintegral_enorm_hamiltonianCurvature_exchangePerturbation_le (ω : SmoothTwoForm I M)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) {B : Puncture → ℝ}
    (hB : ∀ q t x, |H q t x| ≤ B q) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (u : ℝ × ℝ → M) :
    ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z)‖ₑ ≤ ∑ q, ENNReal.ofReal (B q) := by
  -- The input part, with bounds `B₀`, `B₁`, `0`, vanishes away from `c`; the plane part has `B_∞`.
  have hBin := ω.lintegral_enorm_hamiltonianCurvature_pairOfPantsPerturbation_le
    (forall_update_zero (P := fun f => Periodic f 1) (fun _ => rfl) hH inf)
    (forall_update_zero (P := fun f => ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry f))
      contMDiff_const hHs inf)
    (B := update B inf 0) (fun q t x => by
      rcases eq_or_ne q inf with rfl | hq
      · simp
      · simpa [update_of_ne hq] using hB q t x) u
  simp only [exchangePerturbation_def]
  refine (ω.lintegral_enorm_hamiltonianCurvature_add_negativePlanePerturbation_sub_le
    (K := pairOfPantsPerturbation (update H inf 0)) (hH inf) (hHs inf) (hB inf)
    (fun _ hw x => pairOfPantsPerturbation_update_inf_eq_zero_of_le_norm_sub hc₀ hc₁
      (by linarith) x) u).trans ?_
  calc _ ≤ (∑ q, ENNReal.ofReal (update B inf 0 q)) + ENNReal.ofReal (B inf) :=
        add_le_add hBin le_rfl
    _ = ∑ q, ENNReal.ofReal (B q) := by
        simp [Puncture.sum_univ]

/-- The integral of the curvature of the member `c ∈ [0, 1]` of the input-exchange family along
any map into a manifold, over any set, has absolute value at most `B₀ + B₁ + B_∞` when
`|H_q| ≤ B_q`; the bound does not depend on `c`. -/
theorem abs_setIntegral_hamiltonianCurvature_exchangePerturbation_le (ω : SmoothTwoForm I M)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) {B : Puncture → ℝ}
    (hB : ∀ q t x, |H q t x| ≤ B q) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (u : ℝ × ℝ → M)
    (s : Set (ℝ × ℝ)) :
    |∫ z in s, ω.hamiltonianCurvature
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z)| ≤ ∑ q, B q := by
  have hB₀ (q : Puncture) : 0 ≤ B q := (abs_nonneg _).trans (hB q 0 (u 0))
  rw [← ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun q _ => hB₀ q),
    ← Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_sum_of_nonneg fun q _ => hB₀ q]
  exact (eNorm_integral_le_lintegral_eNorm _).trans ((setLIntegral_le_lintegral _ _).trans
    (lintegral_enorm_hamiltonianCurvature_exchangePerturbation_le ω hH hHs hB hc₀ hc₁ u))

/-- **The curvature of the family vanishes outside the truncation.** For period-one `C¹`
Hamiltonians `H_q` on a manifold `M` with a two-form `ω`, `0 ≤ c ≤ 1` and `R ≥ 2`, the curvature
of the member `c` of the input-exchange family vanishes on `S = ℂ ∖ {0, 1}` outside the truncation
with recentred output end `TauCeti.ThricePuncturedSphere.exchangeTruncation c R`. There the member
is the pair-of-pants datum near an input, or its translate by `c` near the output, at a point where
the signed longitudinal coordinate of that end exceeds `2`, so the datum is cylindrical. -/
theorem hamiltonianCurvature_exchangePerturbation_eq_zero (ω : SmoothTwoForm I M)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) {c : ℝ} (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {R : ℝ} (hR : 2 ≤ R) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1)
    (hzT : Complex.equivRealProdCLM.symm z ∉ exchangeTruncation c R) (x : M) :
    ω.hamiltonianCurvature
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
      z x = 0 := by
  set e := Complex.equivRealProdCLM
  have hρ : Real.exp (-(2 * π * R)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  have h₁ : 1 ≤ Real.exp (2 * π * R) := Real.one_le_exp (by nlinarith [Real.pi_pos])
  -- Points near `z` satisfy any strict inequality on a distance that `z` satisfies.
  have hcont (a : ℂ) : Continuous fun y : ℝ × ℝ ↦ ‖e.symm y - a‖ :=
    continuous_norm.comp (e.symm.continuous.sub continuous_const)
  -- Near an input `q`, the member is the pair-of-pants datum, cylindrical on the end at `q`.
  have hin {q : Puncture} (hq : q ≠ inf)
      (hzq : ‖e.symm z - q.endCenter‖ < Real.exp (-(2 * π * R)) / 2) :
      ω.hamiltonianCurvature (fun z x ↦ exchangePerturbation H c (e.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (e.symm z) x Complex.I) z x = 0 := by
    have h3 : ‖e.symm z - 0‖ < 3 := by
      have h := norm_sub_le (e.symm z - q.endCenter) (-q.endCenter)
      rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at h
      have hc : ‖q.endCenter‖ ≤ 1 := by
        rcases q.endCenter_eq_zero_or_eq_one with hc | hc <;> simp [hc]
      rw [sub_zero]
      linarith
    have hK (v : ℂ) : (fun y x ↦ exchangePerturbation H c (e.symm y) x v) =ᶠ[𝓝 z]
        fun y x ↦ pairOfPantsPerturbation H (e.symm y) x v :=
      ((hcont 0).continuousAt.eventually (gt_mem_nhds h3)).mono fun y hy ↦ funext fun x ↦ by
        beta_reduce
        rw [sub_zero] at hy
        rw [exchangePerturbation_of_norm_le hc₀ hc₁ hy.le]
    have hzc : e.symm z ≠ q.endCenter := by
      rcases q.endCenter_eq_zero_or_eq_one with hc | hc <;> rw [hc]
      exacts [hz.1, hz.2]
    have hre : 2 < (positiveEndCoord q z).1 := by
      rw [fst_positiveEndCoord, endSign_eq_one hq, one_mul]
      have h := (re_endCoord_le_iff hq hzc).not.2 (not_le.2 hzq)
      linarith [not_le.1 h]
    rw [ω.hamiltonianCurvature_congr_of_eventuallyEq (hK 1) (hK Complex.I)]
    exact ω.hamiltonianCurvature_pairOfPantsPerturbation_eq_zero_of_two_lt hH hHs hz hre x
  simp only [mem_exchangeTruncation, not_and_or, not_le] at hzT
  rcases hzT with h₀ | h₁' | hc
  · exact hin (q := zero) (by decide) (by rwa [endCenter_zero, sub_zero])
  · exact hin (q := one) (by decide) (by rwa [endCenter_one])
  -- Near the output, the member is the translate by `c` of the pair-of-pants datum, cylindrical
  -- on the end at `∞`.
  · have hK (v : ℂ) : (fun y x ↦ exchangePerturbation H c (e.symm y) x v) =ᶠ[𝓝 z]
        fun y x ↦ pairOfPantsPerturbation H (e.symm (y - (c, 0))) x v :=
      ((hcont c).continuousAt.eventually (lt_mem_nhds (by linarith : 3 / 2 < ‖e.symm z - c‖))).mono
        fun y hy ↦ funext fun x ↦ by
          have h := exchangePerturbation_add (H := H) hc₀ hc₁ hy.le x
          rw [sub_add_cancel] at h
          beta_reduce
          rw [h, TauCeti.Complex.equivRealProdCLM_symm_sub_prodMk_zero]
    have hzc : e.symm z - c ≠ 0 := norm_pos_iff.1 (by linarith)
    have hz' : e.symm (z - (c, 0)) ≠ 0 ∧ e.symm (z - (c, 0)) ≠ 1 := by
      rw [TauCeti.Complex.equivRealProdCLM_symm_sub_prodMk_zero]
      refine ⟨hzc, fun h ↦ ?_⟩
      rw [h, norm_one] at hc
      linarith
    have hre : 2 < (positiveEndCoord inf (z - (c, 0))).1 := by
      rw [lt_fst_positiveEndCoord_inf_iff hz'.1,
        TauCeti.Complex.equivRealProdCLM_symm_sub_prodMk_zero]
      have : Real.exp (2 * π * 2) ≤ Real.exp (2 * π * R) :=
        Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
      linarith
    rw [ω.hamiltonianCurvature_congr_of_eventuallyEq (hK 1) (hK Complex.I),
      ← sub_add_cancel z ((c : ℝ), (0 : ℝ)), ← ω.hamiltonianCurvature_comp_add_right]
    simp only [add_sub_cancel_right]
    exact ω.hamiltonianCurvature_pairOfPantsPerturbation_eq_zero_of_two_lt hH hHs hz' hre x

end TauCeti.SmoothTwoForm

namespace TauCeti.SymplecticForm

open Floer MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {H : Puncture → ℝ → V → ℝ}

/-- **Curvature of a datum plus a far-away translated plane datum.** This is the vector-space
case of
`TauCeti.SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_add_negativePlanePerturbation_sub_le`:
for a perturbation datum `K` on `ℂ` vanishing at distance at least `3` from `c ∈ ℝ` and the negative
plane datum of a period-one `C¹` Hamiltonian `H_p` with `|H_p| ≤ B_p`, the integrated curvature of
`K + P(· - c)` over the plane is at most that of `K` plus `B_p`. -/
theorem lintegral_enorm_hamiltonianCurvature_add_negativePlanePerturbation_sub_le
    (ω : SymplecticForm V) {K : ℂ → V → ℂ →L[ℝ] ℝ} {Hp : ℝ → V → ℝ} (hH : Periodic Hp 1)
    (hHs : ContDiff ℝ 1 (uncurry Hp)) {Bp : ℝ} (hB : ∀ t x, |Hp t x| ≤ Bp) {c : ℝ}
    (hK : ∀ w : ℂ, 3 ≤ ‖w - c‖ → ∀ x, K w x = 0) (u : ℝ × ℝ → V) :
    ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ (K (Complex.equivRealProdCLM.symm z) x +
          negativePlanePerturbation Hp (Complex.equivRealProdCLM.symm z - c) x) 1)
        (fun z x ↦ (K (Complex.equivRealProdCLM.symm z) x +
          negativePlanePerturbation Hp (Complex.equivRealProdCLM.symm z - c) x) Complex.I)
        z (u z)‖ₑ ≤
      (∫⁻ z, ‖ω.hamiltonianCurvature (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z)‖ₑ) +
        ENNReal.ofReal Bp := by
  simpa using
    ω.constSmooth.lintegral_enorm_hamiltonianCurvature_add_negativePlanePerturbation_sub_le hH
      (contMDiff_prod_modelWithCornersSelf_iff.2 hHs.contMDiff) hB hK u

/-- **The integrated curvature of the input-exchange family is bounded uniformly.** This is the
vector-space case of
`TauCeti.SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_exchangePerturbation_le`: for the
member `c ∈ [0, 1]` of the input-exchange family of period-one `C¹` Hamiltonians `H_q` on a
symplectic vector space with `|H_q| ≤ B_q`, and every map `u` into it, the integral of
`|R_K(z, u(z))|` over the plane is at most `B₀ + B₁ + B_∞`. -/
theorem lintegral_enorm_hamiltonianCurvature_exchangePerturbation_le (ω : SymplecticForm V)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q))) {B : Puncture → ℝ}
    (hB : ∀ q t x, |H q t x| ≤ B q) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (u : ℝ × ℝ → V) :
    ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z)‖ₑ ≤ ∑ q, ENNReal.ofReal (B q) := by
  simpa using ω.constSmooth.lintegral_enorm_hamiltonianCurvature_exchangePerturbation_le hH
    (fun q ↦ contMDiff_prod_modelWithCornersSelf_iff.2 (hHs q).contMDiff) hB hc₀ hc₁ u

/-- **The curvature of the family vanishes outside the truncation.** This is the vector-space
case of `TauCeti.SmoothTwoForm.hamiltonianCurvature_exchangePerturbation_eq_zero`: for period-one
`C¹` Hamiltonians `H_q`, `0 ≤ c ≤ 1` and `R ≥ 2`, the curvature of the member `c` of the
input-exchange family vanishes on `S = ℂ ∖ {0, 1}` outside the truncation with recentred output end
`TauCeti.ThricePuncturedSphere.exchangeTruncation c R`. -/
theorem hamiltonianCurvature_exchangePerturbation_eq_zero (ω : SymplecticForm V)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q))) {c : ℝ} (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {R : ℝ} (hR : 2 ≤ R) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1)
    (hzT : Complex.equivRealProdCLM.symm z ∉ exchangeTruncation c R) (x : V) :
    ω.hamiltonianCurvature
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
      z x = 0 := by
  simpa using ω.constSmooth.hamiltonianCurvature_exchangePerturbation_eq_zero hH
    (fun q ↦ contMDiff_prod_modelWithCornersSelf_iff.2 (hHs q).contMDiff) hc₀ hc₁ hR hz hzT x

end TauCeti.SymplecticForm
