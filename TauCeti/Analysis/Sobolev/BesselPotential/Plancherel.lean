/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.NormEquivalence.Basic
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import TauCeti.Analysis.Sobolev.BesselPotential.Distribution
import TauCeti.Analysis.Sobolev.BesselPotential.LineDeriv
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Assembly
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# Plancherel's identity for the `H^{k,2}` and `W^{k,2}` norms

The map `TauCeti.Wkp.toBesselPotentialSpace` identifies Tau Ceti's weak-derivative Sobolev space
`W^{k,2}(E)` on the whole space with the elements of Mathlib's Bessel-potential space
`H^{k,2}(E, ℂ)` given by real functions, with equivalent norms. At the exponent `2` Plancherel's
theorem computes the `H^{k,2}` norm on the Fourier side, which makes the equivalence explicit.
With Mathlib's normalisation of the Fourier transform, `e^{-2πi⟪x, ξ⟫}` in the exponent, the
directional derivative `∂_m` has symbol `2πi⟪ξ, m⟫`, while the Bessel potential `J^k` of
`H^{k,2}` has symbol `(1 + ‖ξ‖²)^{k/2}`. Hence, for `u ∈ H^{k+1,2}(E)` with derivatives `∂ᵢu` along
an orthonormal basis,

`‖u‖²_{H^{k+1,2}} = ‖u‖²_{H^{k,2}} + (2π)⁻² ∑ᵢ ‖∂ᵢu‖²_{H^{k,2}}`

(`BesselPotentialSpace.norm_sq_eq_norm_inclusion_sq_add_mul_sum_norm_lineDerivCLM_sq`). Since the
identification commutes with lowering the order and with weak derivatives, the same identity holds
for `u ∈ W^{k+1,2}(E)`, with `∂ᵢu ∈ W^{k,2}(E)` (`TauCeti.Wkp.norm_toBesselPotentialSpace_succ_sq`),
and at order zero the identification is an isometry of `L²`
(`TauCeti.Wkp.norm_toBesselPotentialSpace_zero`). On the Sobolev side the squared `W^{k+1,2}` norm
is the squared `W^{k,2}` norm of the order-`k` part plus the squared `L²` norm of the highest weak
derivative, which is at most `∑ᵢ ‖∂ᵢu‖²_{W^{k,2}}`. Induction on `k` gives, for `u ∈ W^{k,2}(E)`
and `n` the dimension of `E`,

`‖u‖_{H^{k,2}} ≤ (1 + n / (2π)²)^{k/2} ‖u‖_{W^{k,2}}`,  `‖u‖_{W^{k,2}} ≤ (2π)^k ‖u‖_{H^{k,2}}`

(`TauCeti.Wkp.norm_toBesselPotentialSpace_le_sqrt_pow_mul_norm`,
`TauCeti.Wkp.norm_le_two_mul_pi_pow_mul_norm_toBesselPotentialSpace`). The factor `n` in the
first bound comes from the `W^{k,2}` norm measuring the derivatives of order at least two in
operator norm, which is bounded below only by `n^{-1/2}` times the square sum of the values on an
orthonormal basis.

At `k = 1` the `W^{1,2}` norm is `‖u‖²_{W^{1,2}} = ‖u‖²_{L²} + ‖∇u‖²_{L²}`, the integral of
`1 + 4π²‖ξ‖²` against `‖𝓕u‖²`, and the identity reads
`‖u‖²_{H^{1,2}} = ‖u‖²_{L²} + (2π)⁻² ‖∇u‖²_{L²}`
(`TauCeti.Wkp.norm_toBesselPotentialSpace_sq`), so that
`‖u‖_{H^{1,2}} ≤ ‖u‖_{W^{1,2}} ≤ 2π ‖u‖_{H^{1,2}}` (`TauCeti.Wkp.norm_toBesselPotentialSpace_le` and
the case `k = 1` above). The two norms are not equal: they weigh the gradient differently, by
`(2π)⁻²` and by `1`. The constants `1` and `2π` are the extreme values of the ratio
`((1 + 4π²‖ξ‖²) / (1 + ‖ξ‖²))^{1/2}` of the two symbols, approached at low and at high
frequencies.

## Main declarations

* `TauCeti.Wkp.norm_toBesselPotentialSpace_zero`: the identification is an isometry at order zero.
* `TauCeti.Wkp.norm_toBesselPotentialSpace_succ_sq`: Plancherel's identity across one order.
* `TauCeti.Wkp.norm_toBesselPotentialSpace_le_sqrt_pow_mul_norm`,
  `TauCeti.Wkp.norm_le_two_mul_pi_pow_mul_norm_toBesselPotentialSpace`: the explicit norm
  equivalence at every order.
* `TauCeti.Wkp.norm_toBesselPotentialSpace_sq`, `TauCeti.Wkp.norm_toBesselPotentialSpace_le`:
  Plancherel's identity and the bound `‖u‖_{H^{1,2}} ≤ ‖u‖_{W^{1,2}}` on `W^{1,2}(E)`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.8.4 (characterization of `H^k` by the
  Fourier transform).
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter V, §3.
-/

public section

noncomputable section

open MeasureTheory TemperedDistribution FourierTransform TopologicalSpace
open scoped ENNReal NNReal LineDeriv SchwartzMap BesselPotentialSpace Real

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

namespace TauCeti

namespace Wkp

/-- At order zero the identification `W^{0,2}(E) = L²(E) → H^{0,2}(E, ℂ)` is an isometry. -/
theorem norm_toBesselPotentialSpace_zero (u : Wkp (volume : Measure E) ⊤ 2 0) :
    ‖toBesselPotentialSpace Nat.one_lt_ofNat ENNReal.ofNat_ne_top 0 u‖ = ‖u‖ := by
  have hvol : (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = volume :=
    Measure.restrict_coe_opens_top volume
  set T := toBesselPotentialSpace (E := E) Nat.one_lt_ofNat ENNReal.ofNat_ne_top 0 u
  set g := castLpₗᵢ (𝕜 := ℝ) hvol (value 0 u)
  have hg : (value 0 u : E → ℝ) =ᵐ[volume] g := .of_forall fun x ↦ (coeFn_castLpₗᵢ hvol _ x).symm
  -- Through `H^{0,2} = L²`, the element `T` is the complexification of `u`.
  have hT : BesselPotentialSpace.inclusionLp le_rfl (T.copy 0 (by simp)) =
      Complex.ofRealCLM.compLp g := by
    rw [BesselPotentialSpace.inclusionLp_eq_iff, BesselPotentialSpace.toDistr_copy T (by simp),
      toDistr_toBesselPotentialSpace_of_ae_eq _ _ hg]
  have hn : ‖Complex.ofRealCLM.compLp g‖ = ‖g‖ := by
    have h := (Complex.ofRealLI.compLpₗᵢ 2 (volume : Measure E)).norm_map g
    rwa [← LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometry.toContinuousLinearMap_compLpₗᵢ] at h
  rw [← BesselPotentialSpace.norm_copy (s' := 0) T (by simp), ← BesselPotentialSpace.norm_toLp_eq,
    ← BesselPotentialSpace.inclusionLp_zero, hT, hn, LinearIsometryEquiv.norm_map, value_zero]

/-- **Plancherel's identity across one order.** For `u ∈ W^{k+1,2}(E)` and an orthonormal basis
`(bᵢ)` of `E`, the `H^{k+1,2}` norm of `u` is given by the `H^{k,2}` norms of its order-`k` part
and of its derivatives `∂_{bᵢ} u ∈ W^{k,2}(E)`:
`‖u‖²_{H^{k+1,2}} = ‖u‖²_{H^{k,2}} + (2π)⁻² ∑ᵢ ‖∂_{bᵢ} u‖²_{H^{k,2}}`. -/
theorem norm_toBesselPotentialSpace_succ_sq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (k : ℕ) (u : Wkp (volume : Measure E) ⊤ 2 (k + 1)) :
    ‖toBesselPotentialSpace Nat.one_lt_ofNat ENNReal.ofNat_ne_top (k + 1) u‖ ^ 2 =
      ‖toBesselPotentialSpace Nat.one_lt_ofNat ENNReal.ofNat_ne_top k (lowerOrder k u)‖ ^ 2 +
        (2 * π)⁻¹ ^ 2 * ∑ i, ‖toBesselPotentialSpace Nat.one_lt_ofNat ENNReal.ofNat_ne_top k
          (lineDerivL (b i) k u)‖ ^ 2 := by
  set T := toBesselPotentialSpace (E := E) Nat.one_lt_ofNat ENNReal.ofNat_ne_top (k + 1) u
  have hk : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  -- The identification commutes with lowering the order and with directional derivatives.
  have hincl : BesselPotentialSpace.inclusion (r := (k : ℝ)) (by linarith) (T.copy _ hk) =
      toBesselPotentialSpace Nat.one_lt_ofNat ENNReal.ofNat_ne_top k (lowerOrder k u) := by
    rw [← inclusion_toBesselPotentialSpace]
    exact BesselPotentialSpace.ext (by
      rw [BesselPotentialSpace.toDistr_inclusion, BesselPotentialSpace.toDistr_inclusion,
        BesselPotentialSpace.toDistr_copy T hk])
  have hderiv (i : ι) :
      BesselPotentialSpace.lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top (b i)
        (T.copy _ hk) =
      toBesselPotentialSpace Nat.one_lt_ofNat ENNReal.ofNat_ne_top k (lineDerivL (b i) k u) :=
    BesselPotentialSpace.ext <| by
      rw [BesselPotentialSpace.toDistr_lineDerivCLM, BesselPotentialSpace.toDistr_copy T hk]
      exact lineDerivOp_toDistr_toBesselPotentialSpace_of_hasWeakLineDerivOn _ _ _ _
        (hasWeakLineDerivOn_lineDerivL (b i) k u)
  have key := BesselPotentialSpace.norm_sq_eq_norm_inclusion_sq_add_mul_sum_norm_lineDerivCLM_sq b
    (T.copy _ hk)
  rwa [BesselPotentialSpace.norm_copy, hincl, Finset.sum_congr rfl fun i _ ↦ by rw [hderiv i]]
    at key

/-- **Plancherel's identity for `W^{1,2}`.** For `u ∈ W^{1,2}(E)`, the norm of `u` in Mathlib's
Bessel-potential space `H^{1,2}(E, ℂ)` is given by `‖u‖²_{H^{1,2}} = ‖u‖²_{L²} + (2π)⁻² ‖∇u‖²_{L²}`,
while `‖u‖²_{W^{1,2}} = ‖u‖²_{L²} + ‖∇u‖²_{L²}`. -/
theorem norm_toBesselPotentialSpace_sq (u : Wkp (volume : Measure E) ⊤ 2 1) :
    ‖toBesselPotentialSpace Nat.one_lt_ofNat ENNReal.ofNat_ne_top 1 u‖ ^ 2 =
      ‖value 1 u‖ ^ 2 + (2 * π)⁻¹ ^ 2 * ‖iteratedGradient 0 u‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ E
  rw [norm_toBesselPotentialSpace_succ_sq b 0 u, norm_toBesselPotentialSpace_zero,
    norm_iteratedGradient_zero_sq_eq_sum_norm_lineDerivL_sq b u, value_succ, value_zero]
  refine congrArg (_ + (2 * π)⁻¹ ^ 2 * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [norm_toBesselPotentialSpace_zero]

/-- The `H^{1,2}` norm of `u ∈ W^{1,2}(E)` is at most its `W^{1,2}` norm. At higher orders the
constant depends on the dimension
(`TauCeti.Wkp.norm_toBesselPotentialSpace_le_sqrt_pow_mul_norm`). -/
theorem norm_toBesselPotentialSpace_le (u : Wkp (volume : Measure E) ⊤ 2 1) :
    ‖toBesselPotentialSpace Nat.one_lt_ofNat ENNReal.ofNat_ne_top 1 u‖ ≤ ‖u‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_toBesselPotentialSpace_sq,
    norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0 u, lowerOrder_zero, value_one]
  have : (2 * π)⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by
    linarith [Real.two_le_pi]))
  nlinarith [sq_nonneg ‖iteratedGradient 0 u‖]

/-- Squared form of `TauCeti.Wkp.norm_toBesselPotentialSpace_le_sqrt_pow_mul_norm`. -/
private theorem norm_toBesselPotentialSpace_sq_le_pow_mul_norm_sq :
    ∀ (k : ℕ) (u : Wkp (volume : Measure E) ⊤ 2 k),
      ‖toBesselPotentialSpace Nat.one_lt_ofNat ENNReal.ofNat_ne_top k u‖ ^ 2 ≤
        (1 + Module.finrank ℝ E / (2 * π) ^ 2) ^ k * ‖u‖ ^ 2
  | 0, u => by rw [norm_toBesselPotentialSpace_zero, pow_zero, one_mul]
  | k + 1, u => by
      let b := stdOrthonormalBasis ℝ E
      set c := (1 + Module.finrank ℝ E / (2 * π) ^ 2) ^ k with hc_def
      have : 0 ≤ c := by positivity
      have IH := norm_toBesselPotentialSpace_sq_le_pow_mul_norm_sq k
      -- Each derivative along the basis has `W^{k,2}` norm at most `‖u‖`.
      have hderiv : ∑ i, ‖lineDerivL (b i) k u‖ ^ 2 ≤ Module.finrank ℝ E * ‖u‖ ^ 2 := by
        calc ∑ i, ‖lineDerivL (b i) k u‖ ^ 2 ≤ ∑ _i : Fin (Module.finrank ℝ E), ‖u‖ ^ 2 := by
              gcongr with i
              simpa only [b.orthonormal.1 i, one_mul] using
                norm_lineDerivL_apply_le_of_exponent_two (b i) k u
          _ = Module.finrank ℝ E * ‖u‖ ^ 2 := by simp
      have hlow : ‖lowerOrder k u‖ ^ 2 ≤ ‖u‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_lowerOrder_le k u) 2
      calc _ = _ := norm_toBesselPotentialSpace_succ_sq b k u
        _ ≤ c * ‖lowerOrder k u‖ ^ 2 + (2 * π)⁻¹ ^ 2 * ∑ i, c * ‖lineDerivL (b i) k u‖ ^ 2 := by
            gcongr with i
            · exact IH _
            · exact IH _
        _ ≤ c * ‖u‖ ^ 2 + (2 * π)⁻¹ ^ 2 * (c * (Module.finrank ℝ E * ‖u‖ ^ 2)) := by
            rw [← Finset.mul_sum]
            gcongr
        _ = (1 + Module.finrank ℝ E / (2 * π) ^ 2) ^ (k + 1) * ‖u‖ ^ 2 := by
            rw [pow_succ (1 + (Module.finrank ℝ E : ℝ) / (2 * π) ^ 2) k, ← hc_def]
            ring

/-- **The `H^{k,2}` norm is bounded by the `W^{k,2}` norm, explicitly.** For `u ∈ W^{k,2}(E)`,
`‖u‖_{H^{k,2}} ≤ (1 + n / (2π)²)^{k/2} ‖u‖_{W^{k,2}}`, where `n` is the dimension of `E`. -/
theorem norm_toBesselPotentialSpace_le_sqrt_pow_mul_norm (k : ℕ)
    (u : Wkp (volume : Measure E) ⊤ 2 k) :
    ‖toBesselPotentialSpace Nat.one_lt_ofNat ENNReal.ofNat_ne_top k u‖ ≤
      √(1 + Module.finrank ℝ E / (2 * π) ^ 2) ^ k * ‖u‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (by positivity)]
  exact norm_toBesselPotentialSpace_sq_le_pow_mul_norm_sq k u

/-- **The `W^{k,2}` norm is bounded by the `H^{k,2}` norm, explicitly.** For `u ∈ W^{k,2}(E)`,
`‖u‖_{W^{k,2}} ≤ (2π)^k ‖u‖_{H^{k,2}}`. At `k = 1` the constant `2π` is the supremum of the ratio
`((1 + 4π²‖ξ‖²) / (1 + ‖ξ‖²))^{1/2}` of the two symbols. -/
theorem norm_le_two_mul_pi_pow_mul_norm_toBesselPotentialSpace :
    ∀ (k : ℕ) (u : Wkp (volume : Measure E) ⊤ 2 k),
      ‖u‖ ≤ (2 * π) ^ k * ‖toBesselPotentialSpace Nat.one_lt_ofNat ENNReal.ofNat_ne_top k u‖
  | 0, u => by rw [pow_zero, one_mul, norm_toBesselPotentialSpace_zero]
  | k + 1, u => by
      let b := stdOrthonormalBasis ℝ E
      set c := (2 * π) ^ k with hc_def
      have IH (v : Wkp (volume : Measure E) ⊤ 2 k) : ‖v‖ ^ 2 ≤
          c ^ 2 * ‖toBesselPotentialSpace Nat.one_lt_ofNat ENNReal.ofNat_ne_top k v‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (norm_le_two_mul_pi_pow_mul_norm_toBesselPotentialSpace k v) 2
      have hπ : 1 ≤ (2 * π) ^ 2 := one_le_pow₀ (by linarith [Real.two_le_pi])
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      -- Split `‖u‖²` into the order-`k` part and the derivatives along the basis, as in the
      -- Plancherel identity for `‖u‖²_{H^{k+1,2}}`.
      calc ‖u‖ ^ 2 ≤ ‖lowerOrder k u‖ ^ 2 + ∑ i, ‖lineDerivL (b i) k u‖ ^ 2 := by
            rw [norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq k u]
            gcongr
            exact norm_iteratedGradient_sq_le_sum_norm_lineDerivL_sq b k u
        _ ≤ c ^ 2 * ‖toBesselPotentialSpace Nat.one_lt_ofNat ENNReal.ofNat_ne_top k
              (lowerOrder k u)‖ ^ 2 + ∑ i, c ^ 2 * ‖toBesselPotentialSpace Nat.one_lt_ofNat
                ENNReal.ofNat_ne_top k (lineDerivL (b i) k u)‖ ^ 2 := by
            gcongr with i
            · exact IH _
            · exact IH _
        _ ≤ (2 * π) ^ 2 * (c ^ 2 * ‖toBesselPotentialSpace Nat.one_lt_ofNat ENNReal.ofNat_ne_top k
              (lowerOrder k u)‖ ^ 2) + ∑ i, c ^ 2 * ‖toBesselPotentialSpace Nat.one_lt_ofNat
                ENNReal.ofNat_ne_top k (lineDerivL (b i) k u)‖ ^ 2 :=
            add_le_add_left (le_mul_of_one_le_left (by positivity) hπ) _
        _ = ((2 * π) ^ (k + 1) * ‖toBesselPotentialSpace Nat.one_lt_ofNat ENNReal.ofNat_ne_top
              (k + 1) u‖) ^ 2 := by
            rw [mul_pow ((2 * π) ^ (k + 1)), norm_toBesselPotentialSpace_succ_sq b k u,
              ← Finset.mul_sum, pow_succ (2 * π) k, ← hc_def]
            field_simp

end Wkp

end TauCeti
