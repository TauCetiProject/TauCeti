/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.GagliardoNirenberg.L2
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.HessianEnergy
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# The convective term of a field in `H²` in dimension three

Let `E` be a real inner product space of dimension three with its Lebesgue measure. This file
bounds the convective term `(u · ∇) v = V (u)` of the Navier–Stokes equations in `L²` when `v` has
two derivatives in `L²`, and derives the nonlinear part of the `H¹` energy estimate for strong
solutions.

For `u ∈ L²` with weak derivative `U ∈ L²`, and `V ∈ L²` with weak derivative `W ∈ L²` (for
instance the derivative and the Hessian of a field `v ∈ H²`),

`‖(u · ∇) v‖₂ ≤ 3 C ^ (3 / 2) ‖∇u‖₂ ‖∇v‖₂ ^ (1 / 2) ‖∇²v‖₂ ^ (1 / 2)`,

with the absolute constant `C = TauCeti.sobolevConst 3 2`
(`TauCeti.eLpNorm_apply_le_of_finrank_eq_three`). The proof is Hölder's inequality
`‖(u · ∇) v‖₂ ≤ ‖∇v‖₃ ‖u‖₆`, the Sobolev inequality `‖u‖₆ ≤ C ‖∇u‖₂` and the Gagliardo–Nirenberg
inequality `‖∇v‖₃ ≤ 3 C ^ (1 / 2) ‖∇v‖₂ ^ (1 / 2) ‖∇²v‖₂ ^ (1 / 2)` for the operator-valued field
`∇v` (`TauCeti.HasWeakFDerivOn.eLpNorm_le_finrank_mul_eLpNorm_rpow_mul_eLpNorm_rpow`).

For a strong solution `u` of the Navier–Stokes equations, testing the equation against `-Δu` gives
`d/dt ‖∇u‖₂² + 2ν ‖Δu‖₂² = 2 ∫ ⟪(u · ∇) u, Δu⟫`, since the pressure drops out against the
solenoidal field `Δu`. The nonlinear term is absorbed into the dissipation:

`2 |∫ ⟪(u · ∇) u, Δu⟫| ≤ ν ‖Δu‖₂² + 162 C⁶ ν⁻³ ‖∇u‖₂⁶`

for every `ν > 0` (`TauCeti.two_mul_abs_integral_inner_apply_le_of_finrank_eq_three`). The
absorption itself, the Cauchy–Schwarz inequality followed by Young's inequality twice, holds in
every dimension: `‖f‖₂² ≤ A ‖g‖₂` gives `2 |∫ ⟪f, g⟫| ≤ ν ‖g‖₂² + 2 A² ν⁻³`
(`TauCeti.two_mul_abs_integral_inner_le_of_sq_le_mul`). Here `Δu`
is the trace of the weak Hessian in an orthonormal basis, which controls the whole Hessian in `L²`
(`TauCeti.HasWeakFDerivOn.eLpNorm_le_eLpNorm_sum_apply_apply`). Combined with the energy identity
above, which this file does not prove, the bound gives the differential inequality
`d/dt ‖∇u‖₂² + ν ‖Δu‖₂² ≤ 162 C⁶ ν⁻³ ‖∇u‖₂⁶`. That inequality is behind the existence time
`T = c ν³ / ‖∇u₀‖₂⁴` of strong solutions with `H¹` data and Leray's lower bound
`‖∇u(t)‖₂ ≥ c ν^(3/4) (T* - t)^(-1/4)` on the blow-up rate.

## Main statements

* `TauCeti.eLpNorm_apply_le_of_finrank_eq_three`: the `L²` bound of the convective term.
* `TauCeti.two_mul_abs_integral_inner_le_of_sq_le_mul`: an `L²` pairing absorbed into the
  dissipation, in any dimension.
* `TauCeti.two_mul_abs_integral_inner_apply_le_of_finrank_eq_three`: the convective term against
  the Laplacian, absorbed into the dissipation.

## References

* W. S. Ozanski, B. C. Pooley, *Leray's fundamental work on the Navier–Stokes equations: a modern
  review of Sur le mouvement d'un liquide visqueux emplissant l'espace*, arXiv:1708.09787,
  Section 3.
* J. C. Robinson, J. L. Rodrigo, W. Sadowski, *The Three-Dimensional Navier–Stokes Equations*,
  Cambridge University Press, 2016, Chapter 6.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Module
open scoped ENNReal NNReal InnerProductSpace

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] [Fintype ι]

/-- **The convective term of a field in `H²`**, in dimension three. Let `u ∈ L²` have a weak
derivative `U ∈ L²`, and let `V ∈ L²`, a field of operators `E →L[ℝ] F`, have a weak derivative
`W ∈ L²`. Then the convective term `(u · ∇) v = V (u)` satisfies

`‖V (u)‖₂ ≤ 3 C ^ (3 / 2) ‖U‖₂ ‖V‖₂ ^ (1 / 2) ‖W‖₂ ^ (1 / 2)`

with the absolute constant `C = TauCeti.sobolevConst 3 2` and pointwise operator norms. When `V`
and `W` are the derivative and the Hessian of a field `v ∈ H²`, this is
`‖(u · ∇) v‖₂ ≤ 3 C ^ (3 / 2) ‖∇u‖₂ ‖∇v‖₂ ^ (1 / 2) ‖∇²v‖₂ ^ (1 / 2)`. -/
theorem eLpNorm_apply_le_of_finrank_eq_three (hE : finrank ℝ E = 3) {u : E → E}
    {U : E → E →L[ℝ] E} {V : E → E →L[ℝ] F} {W : E → E →L[ℝ] E →L[ℝ] F}
    (hu : HasWeakFDerivOn volume ⊤ u U) (hu2 : MemLp u 2) (hU2 : MemLp U 2)
    (hV : HasWeakFDerivOn volume ⊤ V W) (hV2 : MemLp V 2) (hW2 : MemLp W 2) :
    eLpNorm (fun x ↦ V x (u x)) 2 volume ≤ 3 * (sobolevConst 3 2 : ℝ≥0∞) ^ (3 / 2 : ℝ) *
      eLpNorm U 2 volume * eLpNorm V 2 volume ^ (1 / 2 : ℝ) *
        eLpNorm W 2 volume ^ (1 / 2 : ℝ) := by
  -- The Sobolev inequality `‖u‖₆ ≤ C ‖U‖₂`.
  have h6 := hu.eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_rpow (q := 6) hE.ge (θ := 1)
    ⟨zero_le_one, le_rfl⟩ (by rw [hE]; norm_num) hu2 hU2
  -- The Gagliardo–Nirenberg inequality `‖V‖₃ ≤ 3 C ^ (1 / 2) ‖V‖₂ ^ (1 / 2) ‖W‖₂ ^ (1 / 2)`.
  have h3 := hV.eLpNorm_le_finrank_mul_eLpNorm_rpow_mul_eLpNorm_rpow (q := 3) hE.ge
    (θ := 1 / 2) ⟨by norm_num, by norm_num⟩ (by rw [hE]; norm_num) hV2 hW2
  rw [hE] at h6 h3
  norm_num at h6 h3
  -- Hölder's inequality with `1 / 3 + 1 / 6 = 1 / 2`.
  have : ENNReal.HolderTriple 3 6 2 := ⟨by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),
      ENNReal.toReal_add (by simp) (by simp)]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num⟩
  have hH := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 3) (q := 6) (r := 2) (μ := volume)
    (fun (A : E →L[ℝ] F) (y : E) ↦ A y) 1 isBoundedBilinearMap_apply.continuous
    hV2.aestronglyMeasurable hu2.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by simpa using (V x).le_opNorm (u x))
  have hC : ((sobolevConst 3 2 : ℝ≥0) : ℝ≥0∞) ^ (3 / 2 : ℝ) =
      ((sobolevConst 3 2 : ℝ≥0) : ℝ≥0∞) ^ (1 / 2 : ℝ) * (sobolevConst 3 2 : ℝ≥0) := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      ENNReal.rpow_add_of_nonneg _ _ (by norm_num) zero_le_one, ENNReal.rpow_one]
  calc eLpNorm (fun x ↦ V x (u x)) 2 volume ≤ 1 * eLpNorm V 3 volume * eLpNorm u 6 volume := by
        exact_mod_cast hH
    _ ≤ 1 * (3 * (sobolevConst 3 2 : ℝ≥0∞) ^ (1 / 2 : ℝ) * eLpNorm V 2 volume ^ (1 / 2 : ℝ) *
          eLpNorm W 2 volume ^ (1 / 2 : ℝ)) *
          ((sobolevConst 3 2 : ℝ≥0∞) * eLpNorm U 2 volume) := by
        gcongr
    _ = _ := by
        rw [hC]
        norm_num
        ring

/-- **Absorbing an `L²` pairing into the dissipation.** Let `f, g ∈ L²(μ)` satisfy
`‖f‖₂² ≤ A ‖g‖₂`. For every `ν > 0`,

`2 |∫ ⟪f, g⟫| ≤ ν ‖g‖₂² + 2 A² ν⁻³`.

This is the Cauchy–Schwarz inequality in `L²` followed by Young's inequality, applied twice. For
the convective term `f = (b · ∇) u` and the Laplacian `g = Δu`, it is the step of the `H¹` energy
estimate of the Navier–Stokes equations that absorbs the nonlinear term into the dissipation; the
dimension enters only through the bound `A`. -/
theorem two_mul_abs_integral_inner_le_of_sq_le_mul {α G : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup G] [InnerProductSpace ℝ G] {f g : α → G} {ν A : ℝ}
    (hν : 0 < ν) (hf : eLpNorm f 2 μ ≠ ∞) (hg : eLpNorm g 2 μ ≠ ∞)
    (hA : (eLpNorm f 2 μ).toReal ^ 2 ≤ A * (eLpNorm g 2 μ).toReal) :
    2 * |∫ x, ⟪f x, g x⟫_ℝ ∂μ| ≤ ν * (eLpNorm g 2 μ).toReal ^ 2 + 2 * A ^ 2 / ν ^ 3 := by
  -- Cauchy–Schwarz in `L²`: `|∫ ⟪f, g⟫| ≤ ‖f‖₂ ‖g‖₂`.
  have hI : |∫ x, ⟪f x, g x⟫_ℝ ∂μ| ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hf hg)
      (enorm_integral_inner_le (𝕜 := ℝ) (p := 2) (q := 2) (μ := μ) (u := f) (v := g))
    rwa [ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs] at h
  set N := (eLpNorm f 2 μ).toReal
  set d := (eLpNorm g 2 μ).toReal
  -- `2 N d ≤ ν d² / 2 + 2 N² / ν`, then `2 N² / ν ≤ 2 A d / ν ≤ ν d² / 2 + 2 A² / ν³`.
  have h₁ : ν / 2 * d ^ 2 + 2 * N ^ 2 / ν - 2 * N * d = (ν * d - 2 * N) ^ 2 / (2 * ν) := by
    field_simp
    ring
  have h₂ : 2 * N ^ 2 / ν ≤ 2 * (A * d) / ν := div_le_div_of_nonneg_right (by linarith) hν.le
  have h₃ : ν / 2 * d ^ 2 + 2 * A ^ 2 / ν ^ 3 - 2 * (A * d) / ν =
      (ν ^ 2 * d - 2 * A) ^ 2 / (2 * ν ^ 3) := by
    field_simp
    ring
  linarith [div_nonneg (sq_nonneg (ν * d - 2 * N)) (by positivity : (0 : ℝ) ≤ 2 * ν),
    div_nonneg (sq_nonneg (ν ^ 2 * d - 2 * A)) (by positivity : (0 : ℝ) ≤ 2 * ν ^ 3)]

/-- Squaring the bound of `eLpNorm_apply_le_of_finrank_eq_three`: if the convective term has
`L²` norm `N ≤ 3 K ^ (3 / 2) a ^ (3 / 2) w ^ (1 / 2)`, where `a` and `w` are the `L²` norms of the
first and second derivatives and `w ≤ d`, the `L²` norm of the Laplacian, then
`N² ≤ 9 K³ a³ d`. -/
private theorem sq_le_of_le {K N a w d : ℝ} (hK : 0 ≤ K) (hN₀ : 0 ≤ N) (ha : 0 ≤ a)
    (hw₀ : 0 ≤ w) (hw : w ≤ d)
    (hN : N ≤ 3 * K ^ (3 / 2 : ℝ) * a * a ^ (1 / 2 : ℝ) * w ^ (1 / 2 : ℝ)) :
    N ^ 2 ≤ 9 * (K ^ 3 * a ^ 3) * d := by
  have hsq {x : ℝ} (hx : 0 ≤ x) (r : ℝ) : (x ^ r) ^ 2 = x ^ (2 * r) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_comm, Nat.cast_ofNat]
  calc N ^ 2 ≤ (3 * K ^ (3 / 2 : ℝ) * a * a ^ (1 / 2 : ℝ) * w ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hN₀ hN 2
    _ = 9 * (K ^ 3 * a ^ 3) * w := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, hsq hK, hsq ha, hsq hw₀,
          show (2 : ℝ) * (3 / 2) = (3 : ℕ) by norm_num,
          show (2 : ℝ) * (1 / 2) = (1 : ℕ) by norm_num,
          Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
        ring
    _ ≤ 9 * (K ^ 3 * a ^ 3) * d := by gcongr

/-- **The convective term against the Laplacian**, in dimension three. Let `u ∈ L²` have a weak
derivative `U ∈ L²` with a weak derivative `V ∈ L²`, and let `Δu = ∑ᵢ V (bᵢ) (bᵢ)` in an
orthonormal basis `(bᵢ)`. For every `ν > 0`,

`2 |∫ ⟪(u · ∇) u, Δu⟫| ≤ ν ‖Δu‖₂² + 162 C⁶ ν⁻³ ‖U‖₂⁶`

with the absolute constant `C = TauCeti.sobolevConst 3 2`. This is the nonlinear part of the
energy estimate `d/dt ‖∇u‖₂² + ν ‖Δu‖₂² ≤ 162 C⁶ ν⁻³ ‖∇u‖₂⁶` for strong solutions of the
Navier–Stokes equations. -/
theorem two_mul_abs_integral_inner_apply_le_of_finrank_eq_three (hE : finrank ℝ E = 3)
    {ν : ℝ} (hν : 0 < ν) {u : E → E} {U : E → E →L[ℝ] E} {V : E → E →L[ℝ] E →L[ℝ] E}
    (hu : HasWeakFDerivOn volume ⊤ u U) (hU : HasWeakFDerivOn volume ⊤ U V) (hu2 : MemLp u 2)
    (hU2 : MemLp U 2) (hV2 : MemLp V 2) (b : OrthonormalBasis ι ℝ E) :
    2 * |∫ x, ⟪U x (u x), ∑ i, V x (b i) (b i)⟫_ℝ| ≤
      ν * (eLpNorm (fun x ↦ ∑ i, V x (b i) (b i)) 2 volume).toReal ^ 2 +
        162 * (sobolevConst 3 2 : ℝ) ^ 6 / ν ^ 3 * (eLpNorm U 2 volume).toReal ^ 6 := by
  set Δ : E → E := fun x ↦ ∑ i, V x (b i) (b i)
  -- The convective term is in `L²`, with the bound of `eLpNorm_apply_le_of_finrank_eq_three`.
  have hB := eLpNorm_apply_le_of_finrank_eq_three hE hu hu2 hU2 hU hU2 hV2
  have hfin : 3 * (sobolevConst 3 2 : ℝ≥0∞) ^ (3 / 2 : ℝ) * eLpNorm U 2 volume *
      eLpNorm U 2 volume ^ (1 / 2 : ℝ) * eLpNorm V 2 volume ^ (1 / 2 : ℝ) ≠ ∞ := by
    have := hU2.eLpNorm_ne_top
    have := hV2.eLpNorm_ne_top
    finiteness
  have hΔ : MemLp Δ 2 volume := hV2.sum_apply_apply b
  -- The Hessian is controlled by the Laplacian: `‖V‖₂ ≤ ‖Δu‖₂`.
  have hw := ENNReal.toReal_mono hΔ.eLpNorm_ne_top
    (hu.eLpNorm_le_eLpNorm_sum_apply_apply hU hU2 hV2 b)
  have hN := ENNReal.toReal_mono hfin hB
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.coe_toReal,
    ENNReal.toReal_ofNat] at hN
  refine (two_mul_abs_integral_inner_le_of_sq_le_mul hν (hB.trans_lt hfin.lt_top).ne
    hΔ.eLpNorm_ne_top (sq_le_of_le (NNReal.coe_nonneg _) ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg hw hN)).trans_eq ?_
  ring

end TauCeti
