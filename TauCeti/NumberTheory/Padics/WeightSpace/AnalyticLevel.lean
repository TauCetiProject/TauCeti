/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Distribution.Amice.Character
public import TauCeti.NumberTheory.Padics.WeightSpace.LocallyAlgebraic
import TauCeti.NumberTheory.Padics.Distribution.Substitution
import TauCeti.NumberTheory.Padics.Exp.IntegralSeries
import TauCeti.NumberTheory.Padics.Exp.Disc
import Mathlib.Analysis.Normed.Algebra.Ultra

/-!
# The analytic level of a weight

Put `q = p ^ k` with `k = TauCeti.padicUnitsDepth p`, let `γ = exp q` be the generator of
`1 + qℤ_p`, and let `r_j = p ^ (-1 / ((p - 1) pʲ))` be the radii `TauCeti.amiceRadius p j`, so that
`r_0 = p ^ (-1 / (p - 1))` is the radius of convergence of the `p`-adic exponential. A weight
`κ : ℤ_pˣ → Kˣ` has coordinate `T_κ = κ(γ) - 1`, and on `1 + qℤ_p` it is the binomial character
`exp (q s) ↦ (1 + T_κ) ^ s` of the logarithmic coordinate `s ∈ ℤ_p`
(`TauCeti.WeightSpace.principalChar`).

For `h = k + j`, analyticity of `κ` on the discs of level `h` of `ℤ_pˣ` is governed by
the condition `‖κ(exp (p ^ h)) - 1‖ < r_0`; this file studies that condition. Here
`exp (p ^ h) = γ ^ (p ^ j)` (`TauCeti.coe_padicUnitsGenerator_pow_prime_pow`). For a
multiplicative ultrametric norm the following are equivalent:

* `‖κ(exp (p ^ h)) - 1‖ < r_0`;
* `‖T_κ‖ < r_j = p ^ (-q / (pʰ (p - 1)))`
  (`TauCeti.WeightSpace.norm_apply_padicUnitsGenerator_pow_sub_one_lt_iff`);
* when the coefficients are complete, the character `s ↦ κ(exp (q s))` is analytic on the discs of
  level `j` of the logarithmic coordinate `s ∈ ℤ_p`
  (`TauCeti.WeightSpace.exists_eval_eq_principalChar_iff`);
* when the coefficients are complete, `κ` itself is analytic on the unit discs of level `h`, the
  cosets of `1 + pʰℤ_p` in `ℤ_pˣ`: it agrees on `ℤ_pˣ` with the evaluation of a vector of the
  analytic stage `LA_h(K)` (`TauCeti.WeightSpace.exists_eval_eq_weight_iff`).

The first equivalence is `TauCeti.norm_one_add_pow_sub_one_lt_iff` applied to `t = T_κ`, since
`κ(γ ^ (p ^ j)) = (1 + T_κ) ^ (p ^ j)`; the second is Amice's criterion
`TauCeti.AnalyticStage.exists_eval_eq_addChar_iff` for additive characters.

The third passes between the unit discs and the logarithmic coordinate. For any complete
ultrametric normed `ℤ_p`-algebra, multiplicative or not, `κ` is analytic on the unit discs of
level `h = k + j` exactly when its principal part at depth `j`, `s ↦ κ(exp (pʰ s))`, is analytic
on all of `ℤ_p` (`TauCeti.WeightSpace.exists_eval_eq_iff_exists_eval_eq_principalChar_mul`). On the
disc of a unit `a`, write `x = a (1 + pʰ v)`; then `κ(x) = κ(a) κ(exp (pʰ σ(v)))` with
`σ(v) = log (1 + pʰ v) / pʰ`, and conversely `κ(exp (pʰ s)) = κ(1 + pʰ τ(s))` with
`τ(s) = (exp (pʰ s) - 1) / pʰ`. Because `h ≥ k`, both changes of variable are restricted series
with coefficients in `ℤ_p` (`TauCeti.exists_isRestricted_pow_mul_evalAt_eq_log`,
`TauCeti.exists_isRestricted_one_add_pow_mul_evalAt_eq_exp`), and substituting such a series into
a restricted series gives a restricted series (`PowerSeries.hasSum_pow_smul_substCoeff`). The
principal part at depth `j` is the binomial character of `κ(γ ^ (p ^ j)) - 1`, so Amice's criterion
at level `0` and the first equivalence finish the proof.

The level must be a unit level `h ≥ k`: at `p = 2`, the sign weight `x ↦ ε(x mod 4)` has
coordinate `0`, but it is not analytic on the single unit disc `1 + 2ℤ_2` of level `1`, since a
restricted series that takes the value `1` at infinitely many points of `ℤ_2` is constant
(Strassmann's theorem).

For field-valued weights, `‖T_κ‖ < 1` and `r_j → 1`, so every weight satisfies these conditions at
all large levels (`TauCeti.WeightSpace.eventually_norm_coord_lt_amiceRadius`). The same holds over
every complete ultrametric normed `ℤ_p`-algebra with multiplicative norm, so such a weight is
analytic on the unit discs of all large levels
(`TauCeti.WeightSpace.eventually_exists_eval_eq_weight`). For locally algebraic weights the level
is controlled by the conductor:

* if `ψ` is trivial on `1 + p ^ (k + j) ℤ_p`, then the weight `x ↦ x ^ m ψ(x)` satisfies the
  condition at level `k + j`, for every `m ∈ ℤ`
  (`TauCeti.WeightSpace.norm_coord_inclusion_zpow_mul_lt_amiceRadius`). This includes the trivial
  finite-order character and the smallest level `h = k`;
* if `κ` has exact conductor `p ^ (k + j + 1)`, then `‖T_κ‖ = r_j`
  (`TauCeti.WeightSpace.norm_coord_eq_rpow`), so the condition holds at level `k + i`
  exactly when `j < i` (`TauCeti.WeightSpace.norm_coord_lt_amiceRadius_iff`): the conductor bound
  is sharp.

## References

* P. Colmez, *Fonctions d'une variable p-adique*, Astérisque 330 (2010), §§I.3–I.4 and §I.6.
* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*, §§3–4.
-/

public section

open Filter Topology

namespace TauCeti.WeightSpace

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### Analyticity on the unit discs and in the logarithmic coordinate -/

section UnitDiscs

/-- A family of null sequences, one for each residue class modulo `pʰ`, as a vector of the analytic
stage of level `h`. -/
private noncomputable def stageOfDiscs {E : Type*} [NormedAddCommGroup E] {h : ℕ}
    (d : ZMod (p ^ h) → ℕ → E) (hd : ∀ a, Tendsto (d a) atTop (𝓝 0)) : AnalyticStage p h E :=
  ZeroAtInftyContinuousMap.uncurry <| ZeroAtInftyContinuousMap.mkOfDiscrete
    (fun a ↦ ZeroAtInftyContinuousMap.mkOfDiscrete (d a) (Nat.cofinite_eq_atTop ▸ hd a))
    (by simp [cofinite_eq_bot])

private theorem stageOfDiscs_apply {E : Type*} [NormedAddCommGroup E] {h : ℕ}
    (d : ZMod (p ^ h) → ℕ → E) (hd : ∀ a, Tendsto (d a) atTop (𝓝 0)) (a : ZMod (p ^ h))
    (n : ℕ) : stageOfDiscs d hd (a, n) = d a n := by
  simp [stageOfDiscs, ZeroAtInftyContinuousMap.coe_mkOfDiscrete]

/-- The principal unit `exp (q pʲ s)` is `exp (p ^ (k + j) s)`, where `q = p ^ k`. -/
private theorem coe_unitsPrincipalLogEquiv_symm_pow_mul (j : ℕ) (s : ℤ_[p]) :
    ((((unitsPrincipalLogEquiv p).symm (.ofAdd ((p : ℤ_[p]) ^ j * s)) : ℤ_[p]ˣ) : ℤ_[p]) :
      ℚ_[p]) = NormedSpace.exp ((p : ℚ_[p]) ^ (padicUnitsDepth p + j) * s) := by
  rw [coe_unitsPrincipalLogEquiv_symm_apply, toAdd_ofAdd, pow_add, mul_assoc]
  simp

/-- The principal part of `κ` at depth `j`, `s ↦ κ(exp (q pʲ s))`, takes the value
`κ(γ ^ (p ^ j)) = (1 + T_κ) ^ (p ^ j)` at `1`. -/
private theorem principalChar_pow_mul_one {R : Type*} [Ring R] [TopologicalSpace R]
    (κ : WeightSpace p R) (j : ℕ) :
    κ.principalChar ((p : ℤ_[p]) ^ j * 1) = κ (padicUnitsGenerator p ^ p ^ j) := by
  rw [mul_one, apply_padicUnitsGenerator_pow, ← principalChar_one_eq_one_add_coord,
    ← AddChar.map_nsmul_eq_pow, nsmul_one, Nat.cast_pow]

/-- For `m ≥ 1`, the natural representative of the residue class modulo `pᵐ` of a unit of `ℤ_p` is
again a unit: it differs from the unit by the non-unit `pᵐ w`. -/
private theorem isUnit_natCast_val_toZModPow {m : ℕ} (hm0 : m ≠ 0) (x : ℤ_[p]ˣ) :
    IsUnit ((PadicInt.toZModPow m (x : ℤ_[p])).val : ℤ_[p]) := by
  set w := ((PadicInt.discHomeomorph p m).symm (x : ℤ_[p])).2
  have hx := PadicInt.natCast_val_toZModPow_add_mul_snd_discHomeomorph_symm m (x : ℤ_[p])
  have hpw : ‖-((p : ℤ_[p]) ^ m * w)‖ < 1 := by
    rw [norm_neg, PadicInt.norm_lt_one_iff_dvd]
    exact (dvd_pow_self _ hm0).mul_right w
  have hxn : ‖(x : ℤ_[p])‖ ≠ ‖-((p : ℤ_[p]) ^ m * w)‖ := by
    rw [PadicInt.norm_units]
    exact hpw.ne'
  rw [PadicInt.isUnit_iff, eq_sub_iff_add_eq.mpr hx, sub_eq_add_neg,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hxn, PadicInt.norm_units,
    max_eq_left hpw.le]

variable {K : Type*} [NormedRing K] [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K]
  [IsUltrametricDist K] [CompleteSpace K]
  (S : Type*) [Semiring S] [Module S K] [ContinuousConstSMul S K] [SMulCommClass ℤ_[p] S K]

/-- On the stage of level `0`, whose only disc is `ℤ_p` itself, the evaluation at `s` is the sum
`∑ₙ sⁿ • g(0, n)`. -/
private theorem hasSum_eval_stage_zero (g : AnalyticStage p 0 K) (s : ℤ_[p]) :
    HasSum (fun n ↦ s ^ n • g (0, n)) (AnalyticStage.eval S g s) := by
  convert AnalyticStage.hasSum_eval_natCast_val_add_mul S g 0 s using 2
  rw [ZMod.val_zero, Nat.cast_zero, pow_zero, one_mul, zero_add]

/-- If `κ` is analytic on the cosets of `1 + pᵐ ℤ_p`, `m = k + j`, then the principal part at depth
`j` is analytic on `ℤ_p`: `κ(exp (pᵐ s)) = κ(1 + pᵐ τ(s))` is the expansion of `κ` on the disc of
`1`, composed with the integral series `τ(s) = (exp (pᵐ s) - 1) / pᵐ`. -/
private theorem exists_eval_eq_principalChar_mul_of_eval_eq {κ : WeightSpace p K} {j m : ℕ}
    (hm_def : padicUnitsDepth p + j = m) (hm0 : m ≠ 0) {τ : PowerSeries ℤ_[p]}
    (hτ : τ.IsRestricted 1)
    (hτev : ∀ s : ℤ_[p],
      1 + (p : ℚ_[p]) ^ m * ((τ.evalAt s : ℤ_[p]) : ℚ_[p]) = NormedSpace.exp ((p : ℚ_[p]) ^ m * s))
    {f : AnalyticStage p m K} (hf : ∀ x : ℤ_[p]ˣ, AnalyticStage.eval S f x = κ x) :
    ∃ g : AnalyticStage p 0 K, ∀ s : ℤ_[p],
      AnalyticStage.eval S g s = κ.principalChar ((p : ℤ_[p]) ^ j * s) := by
  have : Fact (1 < p ^ m) := ⟨Nat.one_lt_pow hm0 hp.out.one_lt⟩
  have hc : Tendsto (fun n ↦ f (1, n)) atTop (𝓝 0) := by
    rw [← Nat.cofinite_eq_atTop]
    exact AnalyticStage.tendsto_apply_mk f 1
  refine ⟨stageOfDiscs (fun _ ↦ τ.substCoeff fun n ↦ f (1, n))
    (fun _ ↦ PowerSeries.tendsto_substCoeff hτ hc), fun s ↦ ?_⟩
  have hg := hasSum_eval_stage_zero S (stageOfDiscs (fun _ ↦ τ.substCoeff fun n ↦ f (1, n))
    (fun _ ↦ PowerSeries.tendsto_substCoeff hτ hc)) s
  simp only [stageOfDiscs_apply] at hg
  rw [hg.unique (PowerSeries.hasSum_pow_smul_substCoeff hτ hc s)]
  -- The principal unit `exp (pᵐ s)` is `1 + pᵐ τ(s)`, a point of the disc of `1`.
  have hX : (((unitsPrincipalLogEquiv p).symm (.ofAdd ((p : ℤ_[p]) ^ j * s)) : ℤ_[p]ˣ) :
      ℤ_[p]) = ((1 : ZMod (p ^ m)).val : ℤ_[p]) + (p : ℤ_[p]) ^ m * τ.evalAt s := by
    refine PadicInt.ext ?_
    rw [ZMod.val_one, coe_unitsPrincipalLogEquiv_symm_pow_mul, hm_def, ← hτev]
    simp
  rw [principalChar_apply, ← hf, hX]
  exact (AnalyticStage.hasSum_eval_natCast_val_add_mul S f 1 _).tsum_eq

/-- A point `U + pᵐ w` of the disc of a unit `U`, `m = k + j`, is `U (1 + pᵐ v)` with
`v = U⁻¹ w`, and `1 + pᵐ v = exp (pᵐ σ(v))` is the principal unit with logarithmic coordinate
`pʲ σ(v)`, where `pᵐ σ(v) = log (1 + pᵐ v)`. -/
private theorem eq_mul_unitsPrincipalLogEquiv_symm {j m : ℕ} (hm_def : padicUnitsDepth p + j = m)
    (hm : 1 < (p - 1) * m) {σ : PowerSeries ℤ_[p]}
    (hσev : ∀ w : ℤ_[p],
      (p : ℚ_[p]) ^ m * ((σ.evalAt w : ℤ_[p]) : ℚ_[p]) = NormedSpace.log (1 + (p : ℚ_[p]) ^ m * w))
    {x U : ℤ_[p]ˣ} {w : ℤ_[p]} (hx : (U : ℤ_[p]) + (p : ℤ_[p]) ^ m * w = x) :
    x = U * ((unitsPrincipalLogEquiv p).symm
      (.ofAdd ((p : ℤ_[p]) ^ j * σ.evalAt ((U⁻¹ : ℤ_[p]ˣ).val * w))) : ℤ_[p]ˣ) := by
  set v := (U⁻¹ : ℤ_[p]ˣ).val * w
  have hY : (((unitsPrincipalLogEquiv p).symm (.ofAdd ((p : ℤ_[p]) ^ j * σ.evalAt v)) :
      ℤ_[p]ˣ) : ℤ_[p]) = 1 + (p : ℤ_[p]) ^ m * v := by
    refine PadicInt.ext ?_
    rw [coe_unitsPrincipalLogEquiv_symm_pow_mul, hm_def, hσev,
      exp_log_of_norm_sub_one_lt (p := p)]
    · simp
    rw [add_sub_cancel_left, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) v.property).trans_lt
      (norm_p_pow_lt_amiceRadius_zero hm)
  refine Units.ext ?_
  rw [Units.val_mul, hY, ← hx]
  linear_combination (-((p : ℤ_[p]) ^ m * w)) * Units.mul_inv U

/-- If the principal part of `κ` at depth `j` is analytic on `ℤ_p`, then `κ` is analytic on the
cosets of `1 + pᵐ ℤ_p`, `m = k + j`: on the disc of a unit `a`,
`κ(a (1 + pᵐ v)) = κ(a) κ(exp (pᵐ σ(v)))`, with the integral series
`σ(v) = log (1 + pᵐ v) / pᵐ` and `v = a⁻¹ w`. -/
private theorem exists_eval_eq_of_eval_eq_principalChar_mul {κ : WeightSpace p K} {j m : ℕ}
    (hm_def : padicUnitsDepth p + j = m) (hm : 1 < (p - 1) * m) {σ : PowerSeries ℤ_[p]}
    (hσ : σ.IsRestricted 1)
    (hσev : ∀ w : ℤ_[p],
      (p : ℚ_[p]) ^ m * ((σ.evalAt w : ℤ_[p]) : ℚ_[p]) = NormedSpace.log (1 + (p : ℚ_[p]) ^ m * w))
    {g : AnalyticStage p 0 K}
    (hg : ∀ s : ℤ_[p], AnalyticStage.eval S g s = κ.principalChar ((p : ℤ_[p]) ^ j * s)) :
    ∃ f : AnalyticStage p m K, ∀ x : ℤ_[p]ˣ, AnalyticStage.eval S f x = κ x := by
  classical
  have hc : Tendsto (fun n ↦ g (0, n)) atTop (𝓝 0) := by
    rw [← Nat.cofinite_eq_atTop]
    exact AnalyticStage.tendsto_apply_mk g 0
  have hres : ∀ u : ℤ_[p]ˣ, (PowerSeries.rescale (u⁻¹ : ℤ_[p]ˣ).val σ).IsRestricted 1 :=
    fun u ↦ hσ.rescale_of_le zero_le_one (by simp)
  -- On the disc of a unit `a`, the coefficients of `w ↦ κ(a) κ(exp (pᵐ σ(a⁻¹ w)))`; on the other
  -- discs, zero.
  let d : ZMod (p ^ m) → ℕ → K := fun a ↦
    if hu : IsUnit (a.val : ℤ_[p]) then fun n ↦ (κ hu.unit : K) *
      (PowerSeries.rescale (hu.unit⁻¹ : ℤ_[p]ˣ).val σ).substCoeff (fun n ↦ g (0, n)) n
    else 0
  have hd : ∀ a, Tendsto (d a) atTop (𝓝 0) := fun a ↦ by
    by_cases hu : IsUnit (a.val : ℤ_[p])
    · have h := (PowerSeries.tendsto_substCoeff (hres hu.unit) hc).const_mul (κ hu.unit : K)
      rw [mul_zero] at h
      have hda : d a = _ := dite_eq_left hu
      rwa [hda]
    · have hda : d a = 0 := dite_eq_right hu
      rw [hda]
      exact tendsto_const_nhds
  refine ⟨stageOfDiscs d hd, fun x ↦ ?_⟩
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  set a := PadicInt.toZModPow m (x : ℤ_[p])
  have hu := isUnit_natCast_val_toZModPow hm0 x
  obtain ⟨w, hw⟩ : ∃ w, ((PadicInt.discHomeomorph p m).symm (x : ℤ_[p])).2 = w := ⟨_, rfl⟩
  have hx : (a.val : ℤ_[p]) + (p : ℤ_[p]) ^ m * w = x := by
    rw [← hw]
    exact PadicInt.natCast_val_toZModPow_add_mul_snd_discHomeomorph_symm m (x : ℤ_[p])
  obtain ⟨U, hU⟩ : ∃ U : ℤ_[p]ˣ, hu.unit = U := ⟨_, rfl⟩
  have hUa : (U : ℤ_[p]) = a.val := by rw [← hU, IsUnit.unit_spec]
  obtain ⟨v, hv⟩ : ∃ v, (U⁻¹ : ℤ_[p]ˣ).val * w = v := ⟨_, rfl⟩
  have hxUY := eq_mul_unitsPrincipalLogEquiv_symm hm_def hm hσev (hUa ▸ hx)
  rw [hv] at hxUY
  -- Compare the two expansions of `κ` on the disc of `a`.
  have hev := (PowerSeries.hasSum_pow_smul_substCoeff (hres U) hc w).mul_left (κ U : K)
  rw [PowerSeries.evalAt_rescale, smul_eq_mul, hv, (hasSum_eval_stage_zero S g _).tsum_eq, hg,
    principalChar_apply] at hev
  have hsum := AnalyticStage.hasSum_eval_apply S (stageOfDiscs d hd) x
  rw [hw] at hsum
  rw [hsum.unique (hev.congr_fun fun n ↦ ?_), hxUY, map_mul κ, Units.val_mul]
  have hda : d a = _ := dite_eq_left hu
  rw [stageOfDiscs_apply, hda, hU, mul_smul_comm]

/-- **Analyticity on the unit discs is analyticity in the logarithmic coordinate.** Let
`q = p ^ k` with `k = padicUnitsDepth p`. A weight `κ` with values in a complete ultrametric
normed `ℤ_p`-algebra agrees on `ℤ_pˣ` with the evaluation of a vector of the analytic stage
`LA_{k+j}(K)`, that is, it is analytic on the cosets of `1 + p ^ (k + j) ℤ_p`, exactly when its
principal part at depth `j`, `s ↦ κ(exp (p ^ (k + j) s))`, is the evaluation of a vector of
`LA_0(K)`, that is, it is analytic on all of `ℤ_p`. The norm need not be multiplicative. -/
theorem exists_eval_eq_iff_exists_eval_eq_principalChar_mul (κ : WeightSpace p K) (j : ℕ) :
    (∃ f : AnalyticStage p (padicUnitsDepth p + j) K,
        ∀ x : ℤ_[p]ˣ, AnalyticStage.eval S f x = κ x) ↔
      ∃ g : AnalyticStage p 0 K, ∀ s : ℤ_[p],
        AnalyticStage.eval S g s = κ.principalChar ((p : ℤ_[p]) ^ j * s) := by
  have hm : 1 < (p - 1) * (padicUnitsDepth p + j) :=
    one_lt_sub_one_mul_padicUnitsDepth.trans_le (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  have hm0 : padicUnitsDepth p + j ≠ 0 := (padicUnitsDepth_pos (p := p)).trans_le
    (Nat.le_add_right _ _) |>.ne'
  -- Name the level `m = k + j`, so that the changes of variable are stated at `pᵐ`.
  generalize hm_def : padicUnitsDepth p + j = m at hm hm0 ⊢
  obtain ⟨σ, hσ, hσev⟩ := exists_isRestricted_pow_mul_evalAt_eq_log hm
  obtain ⟨τ, hτ, hτev⟩ := exists_isRestricted_one_add_pow_mul_evalAt_eq_exp hm
  exact ⟨fun ⟨f, hf⟩ ↦ exists_eval_eq_principalChar_mul_of_eval_eq S hm_def hm0 hτ hτev hf,
    fun ⟨g, hg⟩ ↦ exists_eval_eq_of_eval_eq_principalChar_mul S hm_def hm hσ hσev hg⟩

end UnitDiscs

section NormMulClass

variable {K : Type*} [NormedRing K] [NormMulClass K] [NormOneClass K] [Module ℚ_[p] K]
  [NormSMulClass ℚ_[p] K] [IsUltrametricDist K]

/-- **The analytic level of a weight in terms of its coordinate.** For a multiplicative
ultrametric norm, `‖κ(γ ^ (p ^ j)) - 1‖ < r_0` exactly when `‖T_κ‖ < r_j`. Here
`γ ^ (p ^ j) = exp (p ^ (k + j))`, where `q = p ^ k`, and `r_j = p ^ (-q / (p ^ (k + j) (p - 1)))`.
-/
theorem norm_apply_padicUnitsGenerator_pow_sub_one_lt_iff (κ : WeightSpace p K) (j : ℕ) :
    ‖(κ (padicUnitsGenerator p ^ p ^ j) : K) - 1‖ < amiceRadius p 0 ↔
      ‖κ.coord‖ < amiceRadius p j := by
  rw [apply_padicUnitsGenerator_pow, norm_one_add_pow_sub_one_lt_iff]

variable [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] [CompleteSpace K]
  (S : Type*) [Semiring S] [Module S K] [ContinuousConstSMul S K] [SMulCommClass ℤ_[p] S K]

/-- **Analyticity of the principal part of a weight.** For complete coefficients with a
multiplicative ultrametric norm, the character `s ↦ κ(exp (q s))` of `ℤ_p` is the evaluation of a
coefficient vector in the analytic stage `LA_j(K)` exactly when `‖T_κ‖ < r_j`. -/
theorem exists_eval_eq_principalChar_iff (κ : WeightSpace p K) {j : ℕ} :
    (∃ f : AnalyticStage p j K, ⇑(AnalyticStage.eval S f) = κ.principalChar) ↔
      ‖κ.coord‖ < amiceRadius p j := by
  rw [principalChar_eq_addChar_of_value_at_one]
  exact AnalyticStage.exists_eval_eq_addChar_iff S κ.tendsto_coord_pow

/-- **The analytic level of a weight on the units.** Let `K` be a complete ultrametric normed
`ℤ_p`-algebra with multiplicative norm, such as a complete normed field over `ℚ_p`, let
`q = p ^ k` with `k = padicUnitsDepth p`, and let `κ` be a `K`-valued weight. Then `κ` agrees on
`ℤ_pˣ` with the evaluation of a vector of the analytic stage `LA_{h+k}(K)`, that is, `κ` is
analytic on the cosets of `1 + p ^ (h + k) ℤ_p`, exactly when `‖T_κ‖ < r_h`, equivalently
`‖κ(exp (p ^ (h + k))) - 1‖ < r_0`
(`TauCeti.WeightSpace.norm_apply_padicUnitsGenerator_pow_sub_one_lt_iff`). The stage level is the
unit level `h + k`, while the radius is that of the principal level `h`. -/
theorem exists_eval_eq_weight_iff (h : ℕ) (κ : WeightSpace p K) :
    (∃ f : AnalyticStage p (h + padicUnitsDepth p) K,
        ∀ x : ℤ_[p]ˣ, AnalyticStage.eval S f x = κ x) ↔
      ‖κ.coord‖ < amiceRadius p h := by
  -- The principal part at depth `h` is the binomial character of `κ(γ ^ (p ^ h)) - 1`.
  let ψ : AddChar ℤ_[p] K :=
    κ.principalChar.compAddMonoidHom (AddMonoidHom.mulLeft ((p : ℤ_[p]) ^ h))
  have hψ : Continuous ψ := κ.continuous_principalChar.comp (continuous_const_mul _)
  have hr := AddChar.tendsto_eval_one_sub_pow hψ
  have hψ1 : ψ 1 = κ (padicUnitsGenerator p ^ p ^ h) := by
    simpa only [ψ, AddChar.compAddMonoidHom_apply, AddMonoidHom.coe_mulLeft] using
      principalChar_pow_mul_one κ h
  rw [add_comm, exists_eval_eq_iff_exists_eval_eq_principalChar_mul,
    ← norm_apply_padicUnitsGenerator_pow_sub_one_lt_iff, ← hψ1,
    ← AnalyticStage.exists_eval_eq_addChar_iff S hr,
    ← PadicInt.eq_addChar_of_value_at_one hr hψ (by abel)]
  simp [funext_iff, ψ]

/-- **Every weight is analytic on the cosets of `1 + p ^ (h + k) ℤ_p` for all large `h`**, where
`q = p ^ k`: its coordinate has norm less than one, and the radii `r_h` tend to one. -/
theorem eventually_exists_eval_eq_weight (κ : WeightSpace p K) :
    ∀ᶠ h in atTop, ∃ f : AnalyticStage p (h + padicUnitsDepth p) K,
      ∀ x : ℤ_[p]ˣ, AnalyticStage.eval S f x = κ x := by
  filter_upwards [tendsto_amiceRadius.eventually (lt_mem_nhds (norm_coord_lt_one κ))] with h hh
  exact (exists_eval_eq_weight_iff S h κ).mpr hh

end NormMulClass

/-- **Every field-valued weight has an analytic level.** Over a normed division ring that is a
normed `ℚ_p`-algebra, `‖T_κ‖ < r_j` for all large `j`. -/
theorem eventually_norm_coord_lt_amiceRadius {K : Type*} [NormedDivisionRing K]
    [NormedAlgebra ℚ_[p] K] (κ : WeightSpace p K) :
    ∀ᶠ j in atTop, ‖κ.coord‖ < amiceRadius p j :=
  tendsto_amiceRadius.eventually (lt_mem_nhds (norm_coord_lt_one_of_normedAlgebra κ))

section Field

variable {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]

/-- **The conductor bound for locally algebraic weights.** If `ψ` is trivial on
`1 + p ^ (k + j) ℤ_p`, where `q = p ^ k`, then for every `m ∈ ℤ` the coordinate of the weight
`x ↦ x ^ m ψ(x)` satisfies `‖T‖ < r_j`: the weight satisfies the analyticity condition at every
level `h ≥ k` at which `ψ` is trivial on `1 + pʰℤ_p`. -/
theorem norm_coord_inclusion_zpow_mul_lt_amiceRadius (m : ℤ) {ψ : WeightSpace p K} {j : ℕ}
    (hψ : unitsPrincipal p (padicUnitsDepth p + j) ≤ ψ.toMonoidHom.ker) :
    ‖(inclusion K ^ m * ψ).coord‖ < amiceRadius p j := by
  have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := K)
  have hu : padicUnitsGenerator p ^ p ^ j ∈ unitsPrincipal p (padicUnitsDepth p + j) :=
    pow_pow_mem_unitsPrincipal (padicUnitsDepth_pos p) padicUnitsGenerator_mem_unitsPrincipal j
  have hum := Subgroup.zpow_mem _ hu m
  -- `ψ` is trivial at `γ ^ (p ^ j)`, so the weight takes the value `(γ ^ (p ^ j)) ^ m` there,
  -- which is congruent to `1` modulo `p ^ (k + j)`.
  have hψu : ψ (padicUnitsGenerator p ^ p ^ j) = 1 := hψ hu
  rw [← norm_apply_padicUnitsGenerator_pow_sub_one_lt_iff, ContinuousMonoidHom.mul_apply, hψu,
    mul_one, ContinuousMonoidHom.zpow_apply, ← map_zpow, norm_coe_inclusion_apply_sub_one]
  refine (mem_unitsPrincipal_iff_norm.mp hum).trans_lt
    (lt_of_le_of_lt ?_ (zpow_neg_lt_amiceRadius_zero one_lt_sub_one_mul_padicUnitsDepth))
  exact zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_le) (by omega)

/-- **The analytic level of a weight of exact conductor `p ^ (k + j + 1)`**, where `q = p ^ k`:
`‖T_κ‖ < r_i` exactly when `j < i`, so the weight satisfies the analyticity condition at level
`k + i` exactly when `k + i` is at least the exponent `k + j + 1` of its conductor. -/
theorem norm_coord_lt_amiceRadius_iff (κ : WeightSpace p K) {i j : ℕ}
    (h : unitsPrincipal p (padicUnitsDepth p + j + 1) ≤ κ.toMonoidHom.ker)
    (h' : ¬unitsPrincipal p (padicUnitsDepth p + j) ≤ κ.toMonoidHom.ker) :
    ‖κ.coord‖ < amiceRadius p i ↔ j < i := by
  -- `norm_coord_eq_rpow` in radius notation: `‖T_κ‖ = r_j`.
  have hr : ‖κ.coord‖ = amiceRadius p j := by
    rw [norm_coord_eq_rpow κ h h', amiceRadius_def]
    push_cast [Nat.cast_sub hp.out.one_le]
    ring_nf
  rw [hr, strictMono_amiceRadius.lt_iff_lt]

end Field

end TauCeti.WeightSpace
