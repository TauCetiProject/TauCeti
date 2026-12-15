/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Coupling.SelectedCoefficient
public import TauCeti.NumberTheory.Padics.Coupling.Substitution
public import TauCeti.RingTheory.PowerSeries.Exp.Ultra.Coefficient
import TauCeti.Data.Finsupp.Weight
import TauCeti.RingTheory.MvPowerSeries.Rescale

/-!
# The sharp coefficient of a coupling family

In the distinguished copy add a unit-norm multiple of the source variable to the partner variable.
In each other copy substitute a multiple of the source variable. For multiplicities `j`, the
selected degree has `p ^ e i * j i` at source `i` and counts `j i` at its partner.
The theorem treats a series `F = W exp(κ Ξ)` of the exponential normal form, with `W` a unit, the
exponential scale `κ` of norm greater than one and `Ξ` the coupling series, whose coefficients at
the selected multiplicities are units. When the original product of rescalings of `F` is integral,
it computes the norm of the coefficient at these two degrees, multiplied by the norm of the
partner-degree factorial, as `‖κ‖` to the total multiplicity. In additive valuations the answer is
the total multiplicity times the valuation of `κ`, minus the valuation of the partner-degree
factorial.

The coefficient calculation adapts `New.IsCouplingFamily.norm_coeff_pairExponent` from
[`Couplings.lean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Sharpness/Couplings.lean#L348-L407)
in `grh-lean` (Apache 2.0, copyright 2026 Anthropic, PBC).
-/

public section

open MvPowerSeries Finsupp IsLocalRing Finset Function
namespace TauCeti.IsCouplingFamily
variable {K Φ B I : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]
  [Fintype Φ] [Fintype B] [Fintype I] [DecidableEq I]
  {p : ℕ} {S : Set ℕ} {pr : ℕ → Φ → Φ} {l : ℕ → ℕ → Subring.unitClosedBall K}

/-- For a lowest-exponent family, the norm of the selected coefficient in the distinguished
two-copy substitution, multiplied by the norm of the partner-degree factorial, is the norm
of the exponential scale raised to the total multiplicity. It requires the exponential normal form
`F = W exp(κ Ξ)` with a unit prefactor `W`, `1 < ‖κ‖`, and unit coefficients `l (e i) 0` at the
positive multiplicities `j i`. The distinguished source scale can be any scalar of norm one. -/
theorem norm_factorial_mul_norm_coeff_prod_copySubst_couplingSubst
    (hp : 1 < p) (hpK : ‖(p : K)‖ < 1) (hS : 0 ∉ S) (s : Finset Φ) {e : s → ℕ}
    (he : IsCouplingFamily S (fun k (i : s) ↦ pr k i) e) (b : B) (j : s → ℕ)
    (hl : ∀ i : s, j i ≠ 0 → IsUnit (l (e i) 0)) (κ : K) (hκ : 1 < ‖κ‖)
    (W U : MvPowerSeries (Φ × B) (Subring.unitClosedBall K)) (hW : IsUnit W)
    (F : MvPowerSeries (Φ × B) K)
    (hF : F = W.map (Subring.unitClosedBall K).subtype * (PowerSeries.exp K).subst
      (κ • (couplingSum p S pr l).map (Subring.unitClosedBall K).subtype))
    (δ : I → K) (i₀ : I) (hδ : ‖δ i₀‖ = 1)
    (hU : ∏ i : I, rescale (fun _ : Φ × B ↦ δ i) F = U.map (Subring.unitClosedBall K).subtype) :
    let α := ∑ i : s, j i • single (i.val, b) (p ^ e i)
    let β := ∑ i : s, j i • single (pr (e i) i, b) 1
    ‖β.prod (fun _ n ↦ (n.factorial : K))‖ *
      ‖coeff (α.embDomain (Embedding.sectL (Φ × B) (0 : Fin 2)) +
        β.embDomain (Embedding.sectL (Φ × B) 1)) (∏ i : I, copySubst (couplingSubst δ i₀ i) F)‖ =
        ‖κ‖ ^ ∑ i : s, j i := by
  classical
  intro α β
  let A := Subring.unitClosedBall K
  let f := A.subtype
  let a : A := ⟨δ i₀, Subring.mem_unitClosedBall.mpr hδ.le⟩
  let u := (isUnit_unitClosedBall_iff_norm_eq_one.mpr hδ : IsUnit a).unit
  let Ξ : MvPowerSeries (Φ × B) A := couplingSum p S pr l
  -- The inverse is taken over the valuation ring before substituting or changing coefficients.
  let Wi : MvPowerSeries (Φ × B) A := ↑(hW.unit⁻¹)
  let V := copySubst ![1, (0 : A)] U * copySubst ![a, 1] W * copySubst ![a, 0] Wi
  let H := copySubst ![a, (1 : A)] Ξ - copySubst ![a, 0] Ξ
  have hWI : W * Wi = 1 := by simpa only [Wi, IsUnit.unit_spec] using hW.unit.mul_inv
  have hΞ : constantCoeff Ξ = 0 := constantCoeff_couplingSum (zero_lt_one.trans hp).ne'
  have hΞK : constantCoeff (κ • Ξ.map f) = 0 := by simp [smul_eq_C_mul, hΞ]
  have hz : constantCoeff F = f (constantCoeff W) := by
    rw [hF, map_mul, constantCoeff_map, PowerSeries.constantCoeff_subst_of_constantCoeff_zero hΞK]
    simp [f]
  have hU0 := isUnit_constantCoeff_of_prod_rescale_eq_map f A.subtype_injective U F
    (fun i _ ↦ δ i) (hW.map constantCoeff) hz hU
  have hvec (m n : A) : (fun k ↦ f (![m, n] k)) = ![f m, f n] := by
    funext k
    fin_cases k <;> rfl
  have hfa : f a = δ i₀ := rfl
  have hG : ∏ i : I, copySubst (couplingSubst δ i₀ i) F =
      V.map f * (PowerSeries.exp K).subst (κ • H.map f) := by
    simpa only [V, H, map_mul, map_sub, map_copySubst, hvec, hfa, map_one, map_zero] using
      F.prod_copySubst_couplingSubst_factor (U.map f) (W.map f) (Wi.map f) (Ξ.map f) κ δ i₀
        (by simp [hΞ]) (by rw [← map_mul, hWI, map_one]) hF hU
  -- Setting the entire partner block to zero kills the translated difference.
  let σ₀ : Fin 2 → K := ![1, 0]
  have hmask (m n : K) : (fun k ↦ ![m, n] k * σ₀ k) = ![m, 0] := by
    funext k
    fin_cases k <;> simp [σ₀]
  have hzero : rescale (fun x : (Φ × B) × Fin 2 ↦ σ₀ x.2) (H.map f) = 0 := by
    simp only [H, map_sub, map_copySubst, hvec, rescale_copySubst_copies, hmask, sub_self]
  let S₀ := rescale (fun _ : Φ × B ↦ (↑u⁻¹ : A)) U
  have hunit := (he.isUnit_coeff_mul_prod_pderiv_couplingSum_iff (l := l) hp hpK hS s b j S₀).2
    ⟨by simpa only [S₀, constantCoeff_rescale] using hU0, hl⟩
  have hlead := norm_coeff_mul_prod_pderiv_copySubst u U W Wi Ξ hWI α (fun i : s ↦ (pr (e i) i, b))
    j hunit
  have hnorm := norm_factorial_mul_norm_coeff_mul_subst_exp_copies V H hκ α β hzero hlead
  have hdeg : β.degree = ∑ i : s, j i := by
    simp only [β, map_sum, map_nsmul, degree_single, nsmul_eq_mul, mul_one, Nat.cast_id]
  rwa [← hG, hdeg] at hnorm

end TauCeti.IsCouplingFamily
