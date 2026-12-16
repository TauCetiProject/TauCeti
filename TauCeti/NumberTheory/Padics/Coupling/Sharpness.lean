/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Coupling.SelectedCoefficient
public import TauCeti.NumberTheory.Padics.Coupling.Substitution
public import TauCeti.RingTheory.PowerSeries.Exp.Ultra.Coefficient
import TauCeti.Data.Fin.VecNotation
import TauCeti.Data.Finsupp.Weight
import TauCeti.RingTheory.MvPowerSeries.Rescale

/-!
# The sharp coefficient of a coupling family

Assume `1 < p`, `‖(p : K)‖ < 1` and positive admissible exponents. Each selected coupling
must have the unique lowest admissible exponent among all couplings from the selected source
set into its partner. For multiplicities `j`, the multidegree `couplingPairDegree` assigns
`p ^ e i * j i` to source `i` in the first copy and `j i` to its partner in the second.

Write `F = W exp(κ Ξ)` with an integral unit `W`, `1 < ‖κ‖` and coupling series `Ξ` whose
selected coefficients are units at positive multiplicities. Assume the product of rescalings
of `F` is integral and the distinguished scale has norm one. Add the second copy of the
variables to the rescaled variables in this distinguished factor. The norm of the selected
coefficient of the new product, multiplied by the norm of the product of coordinate
factorials of the partner multidegree, is `‖κ‖` to the total multiplicity. In additive
valuations the answer is the total multiplicity times the valuation of `κ`, minus the
valuation of the product of coordinate factorials.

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

/-- Suppose `1 < p`, `‖(p : K)‖ < 1` and all admissible exponents are positive. For a
lowest-exponent family, the norm of the selected coefficient in the distinguished
two-copy substitution, multiplied by the norm of the product of coordinate factorials
of the partner degree, is the norm of the exponential scale raised to the total multiplicity.
This requires `F = W exp(κ Ξ)` with an integral unit `W`, `1 < ‖κ‖`, unit coefficients
`l (e i) 0` at positive multiplicities `j i`, an integral product of rescalings of `F` and
a distinguished scale of norm one. -/
theorem norm_prod_factorial_mul_norm_coeff_prod_copySubst_couplingSubst
    (hp : 1 < p) (hpK : ‖(p : K)‖ < 1) (hS : 0 ∉ S) (s : Finset Φ) {e : s → ℕ}
    (he : IsCouplingFamily S (fun k (i : s) ↦ pr k i) e) (b : B) (j : s → ℕ)
    (hl : ∀ i : s, j i ≠ 0 → IsUnit (l (e i) 0)) (κ : K) (hκ : 1 < ‖κ‖)
    (W U : MvPowerSeries (Φ × B) (Subring.unitClosedBall K)) (hW : IsUnit W)
    (F : MvPowerSeries (Φ × B) K)
    (hF : F = W.map (Subring.unitClosedBall K).subtype * (PowerSeries.exp K).subst
      (κ • (couplingSum p S pr l).map (Subring.unitClosedBall K).subtype))
    (δ : I → K) (i₀ : I) (hδ : ‖δ i₀‖ = 1)
    (hU : ∏ i : I, rescale (fun _ : Φ × B ↦ δ i) F = U.map (Subring.unitClosedBall K).subtype) :
    ‖(couplingPartnerDegree (fun i : s ↦ (pr (e i) i, b)) j).prod (fun _ n ↦ (n.factorial : K))‖ *
      ‖coeff (couplingPairDegree (fun i : s ↦ (i.val, b)) (fun i ↦ (pr (e i) i, b))
        (fun i ↦ p ^ e i) j) (∏ i : I, copySubst (couplingSubst δ i₀ i) F)‖ =
        ‖κ‖ ^ ∑ i : s, j i := by
  classical
  rw [couplingPairDegree_def, couplingPartnerDegree_def]
  let α := couplingSourceDegree (fun i : s ↦ (i.val, b)) (fun i ↦ p ^ e i) j
  let β := ∑ i : s, j i • single (pr (e i) i, b) 1
  let A := Subring.unitClosedBall K
  let f := A.subtype
  let a : A := ⟨δ i₀, Subring.mem_unitClosedBall.mpr hδ.le⟩
  have ha : IsUnit a := isUnit_unitClosedBall_iff_norm_eq_one.mpr hδ
  let u := ha.unit
  let Ξ : MvPowerSeries (Φ × B) A := couplingSum p S pr l
  -- The inverse is taken over the valuation ring before substituting or changing coefficients.
  let Wi : MvPowerSeries (Φ × B) A := ↑(hW.unit⁻¹)
  let V := copySubst ![1, (0 : A)] U * copySubst ![(u : A), 1] W * copySubst ![(u : A), 0] Wi
  let H := copySubst ![(u : A), (1 : A)] Ξ - copySubst ![(u : A), 0] Ξ
  have hWI : W * Wi = 1 := by simpa only [Wi, IsUnit.unit_spec] using hW.unit.mul_inv
  have hΞ : constantCoeff Ξ = 0 := constantCoeff_couplingSum (zero_lt_one.trans hp).ne'
  have hΞK : constantCoeff (κ • Ξ.map f) = 0 := by simp [smul_eq_C_mul, hΞ]
  have hz : constantCoeff F = f (constantCoeff W) := by
    rw [hF, map_mul, constantCoeff_map, PowerSeries.constantCoeff_subst_of_constantCoeff_zero hΞK]
    simp [f]
  have hU0 := isUnit_constantCoeff_of_prod_rescale_eq_map f A.subtype_injective U F
    (fun i _ ↦ δ i) (hW.map constantCoeff) hz hU
  have hvec (m n : A) : (fun k ↦ f (![m, n] k)) = ![f m, f n] :=
    Matrix.comp_vec2 (fun x : A ↦ f x) m n
  have hfu : f (u : A) = δ i₀ := congrArg f ha.unit_spec
  have hG : ∏ i : I, copySubst (couplingSubst δ i₀ i) F =
      V.map f * (PowerSeries.exp K).subst (κ • H.map f) := by
    simpa only [V, H, map_mul, map_sub, map_copySubst, hvec, hfu, map_one, map_zero] using
      F.prod_copySubst_couplingSubst_factor (U.map f) (W.map f) (Wi.map f) (Ξ.map f) κ δ i₀
        (by simp [hΞ]) (by rw [← map_mul, hWI, map_one]) hF hU
  -- Setting the entire partner block to zero kills the translated difference.
  let σ₀ : Fin 2 → K := ![1, 0]
  have hmask (m n : K) : (fun k ↦ ![m, n] k * σ₀ k) = ![m, 0] := by
    have hs (x : K) : ![x, 0] = Pi.single (0 : Fin 2) x := by
      simpa only [Pi.single, Matrix.vec_single_eq_const, ← Pi.zero_def, Matrix.cons_zero_zero] using
        (Matrix.update_vec2_zero (0 : K) 0 x).symm
    -- View the mask as pointwise multiplication by a singleton to read entry zero.
    change ![m, n] * ![1, (0 : K)] = ![m, 0]
    rw [hs, hs, ← Pi.single_mul_right, mul_one, Matrix.cons_val_zero]
  have hzero : rescale (fun x : (Φ × B) × Fin 2 ↦ σ₀ x.2) (H.map f) = 0 := by
    simp only [H, map_sub, map_copySubst, hvec, rescale_copySubst_copies, hmask, sub_self]
  let S₀ := rescale (fun _ : Φ × B ↦ (↑u⁻¹ : A)) U
  have hunit := (he.isUnit_coeff_mul_prod_pderiv_couplingSum_iff (l := l) hp hpK hS s b j S₀).2
    ⟨by simpa only [S₀, constantCoeff_rescale] using hU0, hl⟩
  have hlead := norm_coeff_mul_prod_pderiv_copySubst u U W Wi Ξ hWI α (fun i : s ↦ (pr (e i) i, b))
    j hunit
  have hnorm := norm_prod_factorial_mul_norm_coeff_mul_subst_exp_copies V H hκ α β hzero hlead
  have hdeg : β.degree = ∑ i : s, j i := by
    simp only [β, map_sum, map_nsmul, degree_single, nsmul_eq_mul, mul_one, Nat.cast_id]
  rwa [← hG, hdeg] at hnorm

end TauCeti.IsCouplingFamily
