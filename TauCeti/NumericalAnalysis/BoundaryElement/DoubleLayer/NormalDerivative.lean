/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Fractional.Boundary
public import TauCeti.Analysis.Sobolev.LipschitzDomain.C2Domain.Basic
public import TauCeti.NumericalAnalysis.BoundaryElement.LayerPotential
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Sobolev.LipschitzDomain.C2Domain.NormalEstimate
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure.Growth
import TauCeti.Analysis.SpecialFunctions.Pow.Holder
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.NumericalAnalysis.BoundaryElement.DoubleLayer.GaussIntegral
import TauCeti.NumericalAnalysis.BoundaryElement.DoubleLayer.Integrable
import TauCeti.Topology.MetricSpace.Bounded

/-!
# The normal derivative of the double-layer potential does not jump

Let `Ω ⊆ ℝ × E` be a bounded `C²` domain with boundary `Γ`, surface measure `σ` and outer unit
normal `ν`, and let `D φ` be the double-layer potential (`TauCeti.doubleLayerPotential`) of a
density `φ` on `Γ`; in ambient dimension two or three its kernel is the normal derivative
`∂Φ(z - y)/∂ν(y)` of the fundamental solution `Φ = TauCeti.laplaceFundamentalSolution`. The
potential itself jumps by `φ` across `Γ`, but its normal derivative does not: for `φ` continuous
on `Γ`,

`⟪ν x, ∇ (D φ) (x + h ν x) - ∇ (D φ) (x - h ν x)⟫ → 0` as `h → 0`, uniformly in `x ∈ Γ`

(Kress, Theorem 6.20). Neither of the two normal derivatives need have a limit by itself; only
their difference converges. In particular the normal derivative of a double-layer potential that
vanishes on one side of `Γ` tends to zero on the other side, from which the null spaces of the
boundary integral operators are computed.

Let `d` be the ambient dimension and `G = TauCeti.divergenceKernel volume`. Off `Γ` the gradient of
`D φ` is `∫ φ y DG(z - y) (ν y) dσ(y)`, whose kernel is of size `‖z - y‖ ^ (-d)`, with an integral
over the `(d - 1)`-dimensional `Γ` that is unbounded as `z` approaches it. At two points
`x ± t ν x` symmetric about the tangent plane, however, the normal components of the kernel differ
only by `O(|t| ‖x + t ν x - y‖ ^ (-d))`, because `⟪ν x, x - y⟫` and `⟪ν y, x - y⟫` are
`O(‖x - y‖²)` on a `C²` boundary. Since `|t|` is at most three times the distance from `x + t ν x`
to `Γ`, these differences are bounded in `L¹(σ)`. By Gauss's integral `D 1` is locally constant
off `Γ`, so `φ` may be replaced by `φ - φ x`, which is small near `x`; the rest of `Γ` contributes
`O(|t|)`.

## Main results

* `Set.IsC2Domain.tendstoUniformlyOn_normalDerivative_doubleLayerPotential_sub`: for a density
  continuous on the boundary, the difference of the normal derivatives at `x ± h ν x` tends to zero
  uniformly on the boundary.
* `Set.IsC2Domain.tendsto_normalDerivative_doubleLayerPotential_sub`: for an integrable density,
  the same difference tends to zero at each boundary point at which the density is continuous along
  the boundary.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014, Theorem 6.20.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Module Set TauCeti
open scoped ENNReal Gradient NNReal Topology

/-! ### The kernel at two points symmetric about the tangent plane -/

section Kernel

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n m u : F} {L t : ℝ}

/-- The numerator of `⟪n, DG(w) m⟫` over `‖w‖ ^ (d + 2)`, for `d` the dimension. -/
private noncomputable def fderivKernelNumerator (n m w : F) : ℝ :=
  ⟪m, n⟫_ℝ * ‖w‖ ^ 2 - finrank ℝ F * (⟪w, m⟫_ℝ * ⟪w, n⟫_ℝ)

/-- The normal derivative of the double-layer kernel as a quotient. It holds at `w = 0` too, where
both sides vanish. -/
private theorem inner_fderiv_divergenceKernel_eq [MeasurableSpace F] (μ : Measure F) (n m w : F) :
    ⟪n, fderiv ℝ (divergenceKernel μ) w m⟫_ℝ = ((finrank ℝ F : ℝ) * μ.real (ball (0 : F) 1))⁻¹ *
      (fderivKernelNumerator n m w / ‖w‖ ^ (finrank ℝ F + 2)) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [μ.fderiv_divergenceKernel_zero]
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h1 : ‖w‖ ^ (-(finrank ℝ F : ℝ)) = ‖w‖ ^ 2 / ‖w‖ ^ (finrank ℝ F + 2) := by
    rw [Real.rpow_neg hw'.le, Real.rpow_natCast, pow_add]
    field_simp
  have h2 : ‖w‖ ^ (-(finrank ℝ F : ℝ) - 2) = 1 / ‖w‖ ^ (finrank ℝ F + 2) := by
    rw [← neg_add', Real.rpow_neg hw'.le, one_div]
    exact_mod_cast rfl
  rw [fderiv_divergenceKernel_apply hw, h1, h2, inner_smul_right, inner_sub_right, inner_smul_right,
    inner_smul_right, fderivKernelNumerator, real_inner_comm n m, real_inner_comm n w]
  ring

/-- The numerator is at most `(1 + d) ‖w‖²` for unit vectors `n` and `m`. -/
private theorem abs_fderivKernelNumerator_le (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (w : F) :
    |fderivKernelNumerator n m w| ≤ (1 + finrank ℝ F) * ‖w‖ ^ 2 := by
  have h1 : |⟪m, n⟫_ℝ| ≤ 1 := by simpa [hn, hm] using abs_real_inner_le_norm m n
  have h2 : |⟪w, m⟫_ℝ| ≤ ‖w‖ := by simpa [hm] using abs_real_inner_le_norm w m
  have h3 : |⟪w, n⟫_ℝ| ≤ ‖w‖ := by simpa [hn] using abs_real_inner_le_norm w n
  calc |fderivKernelNumerator n m w|
      ≤ |⟪m, n⟫_ℝ| * ‖w‖ ^ 2 + finrank ℝ F * (|⟪w, m⟫_ℝ| * |⟪w, n⟫_ℝ|) := by
        refine (abs_sub _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_mul, Nat.abs_cast, abs_of_nonneg (sq_nonneg ‖w‖)]
    _ ≤ 1 * ‖w‖ ^ 2 + finrank ℝ F * (‖w‖ * ‖w‖) := by gcongr
    _ = _ := by ring

/-- The numerators at `u + t n` and `u - t n` differ by `O(|t| ‖u‖²)` when the components of `u` in
the unit directions `n` and `m` are `O(‖u‖²)`. -/
private theorem abs_fderivKernelNumerator_sub_le (hn : ‖n‖ = 1) (hm : ‖m‖ = 1)
    (hun : |⟪n, u⟫_ℝ| ≤ L * ‖u‖ ^ 2) (hum : |⟪m, u⟫_ℝ| ≤ L * ‖u‖ ^ 2) :
    |fderivKernelNumerator n m (u + t • n) - fderivKernelNumerator n m (u - t • n)| ≤
      4 * (1 + finrank ℝ F) * (|t| * (L * ‖u‖ ^ 2)) := by
  have h1 : |⟪m, n⟫_ℝ| ≤ 1 := by simpa [hn, hm] using abs_real_inner_le_norm m n
  have key : fderivKernelNumerator n m (u + t • n) - fderivKernelNumerator n m (u - t • n) =
      4 * (t * (⟪m, n⟫_ℝ * ⟪n, u⟫_ℝ)) -
        finrank ℝ F * (2 * (t * ⟪m, u⟫_ℝ) + 2 * (t * (⟪m, n⟫_ℝ * ⟪n, u⟫_ℝ))) := by
    simp only [fderivKernelNumerator, norm_add_sq_real, norm_sub_sq_real, inner_add_left,
      inner_sub_left, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hn,
      real_inner_comm n u, real_inner_comm m u, real_inner_comm m n]
    ring
  have h2 : |t * (⟪m, n⟫_ℝ * ⟪n, u⟫_ℝ)| ≤ |t| * (L * ‖u‖ ^ 2) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) h1).trans hun)
      (abs_nonneg t)
  have h3 : |t * ⟪m, u⟫_ℝ| ≤ |t| * (L * ‖u‖ ^ 2) := by
    rw [abs_mul]
    gcongr
  have hd : (0 : ℝ) ≤ finrank ℝ F := Nat.cast_nonneg _
  rw [key, abs_le]
  constructor <;> nlinarith [abs_le.1 h2, abs_le.1 h3, mul_le_mul_of_nonneg_left (abs_le.1 h2).1 hd,
    mul_le_mul_of_nonneg_left (abs_le.1 h2).2 hd, mul_le_mul_of_nonneg_left (abs_le.1 h3).1 hd,
    mul_le_mul_of_nonneg_left (abs_le.1 h3).2 hd]

/-- The distances of `u` to `-t n` and to `t n` differ by `O(|t| ‖u + t n‖)`. -/
private theorem abs_norm_add_sub_norm_sub_le (hL : 0 ≤ L) (hun : |⟪n, u⟫_ℝ| ≤ L * ‖u‖ ^ 2)
    (hu : ‖u‖ ≤ 2 * ‖u + t • n‖) :
    |‖u + t • n‖ - ‖u - t • n‖| ≤ 16 * L * |t| * ‖u + t • n‖ := by
  set p := ‖u + t • n‖
  set q := ‖u - t • n‖
  rcases (norm_nonneg (u + t • n)).eq_or_lt' with hp | hp
  · have hu0 : u = 0 := norm_le_zero_iff.1 (by simpa [p, hp] using hu)
    simp only [p, q, hu0, zero_add, zero_sub, norm_neg, sub_self, abs_zero]
    positivity
  have hdiff : (p - q) * (p + q) = 4 * (t * ⟪n, u⟫_ℝ) := by
    have h1 : p ^ 2 = _ := norm_add_sq_real u (t • n)
    have h2 : q ^ 2 = _ := norm_sub_sq_real u (t • n)
    rw [real_inner_smul_right, real_inner_comm n u] at h1 h2
    linear_combination h1 - h2
  refine le_of_mul_le_mul_right ?_ hp
  calc |p - q| * p ≤ |p - q| * (p + q) := by
        gcongr
        exact le_add_of_nonneg_right (norm_nonneg _)
    _ = 4 * (|t| * |⟪n, u⟫_ℝ|) := by
        rw [← abs_of_nonneg (by positivity : 0 ≤ p + q), ← abs_mul, hdiff, abs_mul, abs_mul,
          abs_of_pos four_pos]
    _ ≤ 4 * (|t| * (L * (2 * p) ^ 2)) := by gcongr; exact hun.trans (by gcongr)
    _ = 16 * L * |t| * p * p := by ring

variable [MeasurableSpace F]

/-- **The normal derivative of the double-layer kernel at two points symmetric about the tangent
plane.** For unit vectors `n` and `m` to which `u` is orthogonal up to `L ‖u‖²`, the values
`⟪n, DG(u ± t n) m⟫` differ by `O(|t| ‖u + t n‖ ^ (-d))` for small `t`, one order in `t` better than
the values themselves. -/
private theorem exists_abs_inner_fderiv_divergenceKernel_sub_le (μ : Measure F) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n m u : F) (t : ℝ), ‖n‖ = 1 → ‖m‖ = 1 → |⟪n, u⟫_ℝ| ≤ L * ‖u‖ ^ 2 →
      |⟪m, u⟫_ℝ| ≤ L * ‖u‖ ^ 2 → ‖u‖ ≤ 2 * ‖u + t • n‖ → 32 * L * |t| ≤ 1 →
      |⟪n, fderiv ℝ (divergenceKernel μ) (u + t • n) m⟫_ℝ -
        ⟪n, fderiv ℝ (divergenceKernel μ) (u - t • n) m⟫_ℝ| ≤
          C * (|t| * ‖u + t • n‖ ^ (-(finrank ℝ F : ℝ))) := by
  set d := finrank ℝ F
  set c := ((d : ℝ) * μ.real (ball (0 : F) 1))⁻¹
  refine ⟨c * ((3 + 2 * ((d + 2 : ℕ) : ℝ) * 3 ^ (d + 2)) * (1 + d) * (16 * L) *
    (1 + 2 ^ (d + 1 : ℝ))), by positivity, fun n m u t hn hm hun hum hu ht ↦ ?_⟩
  set p := ‖u + t • n‖
  set q := ‖u - t • n‖
  rcases (norm_nonneg (u + t • n)).eq_or_lt' with hp | hp
  · -- Both points are the origin.
    have hu0 : u = 0 := norm_le_zero_iff.1 (by simpa [p, hp] using hu)
    have htn : t • n = 0 := by simpa [hu0] using hp
    simp only [hu0, htn, add_zero, sub_self, abs_zero]
    positivity
  have hpq := abs_norm_add_sub_norm_sub_le hL hun hu
  -- The two distances are comparable.
  have hq : p / 2 ≤ q := by
    have := mul_le_mul_of_nonneg_right ht hp.le
    linarith [(abs_le.1 hpq).2]
  have hq' : q ^ (-(d + 1 : ℝ)) ≤ 2 ^ (d + 1 : ℝ) * p ^ (-(d + 1 : ℝ)) := by
    refine (Real.rpow_le_rpow_of_nonpos (half_pos hp) hq
      (by linarith [d.cast_nonneg (α := ℝ)])).trans_eq ?_
    rw [Real.div_rpow hp.le two_pos.le, Real.rpow_neg two_pos.le, div_inv_eq_mul, mul_comm]
  have hnum : |fderivKernelNumerator n m (u + t • n) - fderivKernelNumerator n m (u - t • n)| ≤
      (1 + d) * (16 * L * |t| * p) * (p + 16 * L * |t| * p) := by
    refine (abs_fderivKernelNumerator_sub_le hn hm hun hum).trans ?_
    calc 4 * (1 + d) * (|t| * (L * ‖u‖ ^ 2)) ≤ 4 * (1 + d) * (|t| * (L * (2 * p) ^ 2)) := by gcongr
      _ = (1 + d) * (16 * L * |t| * p) * p := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  have key := Real.abs_div_pow_sub_div_pow_le (d + 2) (by positivity : (0 : ℝ) ≤ 1 + d) hp.le
    (norm_nonneg (u - t • n)) hpq (abs_fderivKernelNumerator_le hn hm _)
    (abs_fderivKernelNumerator_le hn hm _) hnum zero_le_one le_rfl
  have hexp : (2 : ℝ) - ((d + 2 : ℕ) : ℝ) - 1 = -(d + 1 : ℝ) := by push_cast; ring
  have hpp : p * p ^ (-(d + 1 : ℝ)) = p ^ (-(d : ℝ)) := by
    rw [mul_comm, ← Real.rpow_add_one hp.ne', neg_add, neg_add_cancel_right]
  rw [hexp, Real.rpow_one] at key
  rw [inner_fderiv_divergenceKernel_eq, inner_fderiv_divergenceKernel_eq, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ c), mul_assoc c]
  refine mul_le_mul_of_nonneg_left (key.trans ?_) (by positivity)
  calc _ ≤ (3 + 2 * ((d + 2 : ℕ) : ℝ) * 3 ^ (d + 2)) * (1 + d) * (16 * L * |t| * p) *
        (p ^ (-(d + 1 : ℝ)) + 2 ^ (d + 1 : ℝ) * p ^ (-(d + 1 : ℝ))) := by gcongr
    _ = (3 + 2 * ((d + 2 : ℕ) : ℝ) * 3 ^ (d + 2)) * (1 + d) * (16 * L) * (1 + 2 ^ (d + 1 : ℝ)) *
        (|t| * (p * p ^ (-(d + 1 : ℝ)))) := by ring
    _ = _ := by rw [hpp]

end Kernel

namespace Set.IsC2Domain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set (WithLp 2 (ℝ × E))}
  {φ : WithLp 2 (ℝ × E) → ℝ} {x z : WithLp 2 (ℝ × E)}

/-- The potential of a constant density is locally constant off the boundary by Gauss's integral,
so its gradient vanishes there. -/
private theorem integral_fderiv_divergenceKernel_sub_outerUnitNormal (hΩ : Ω.IsC2Domain)
    (hb : Bornology.IsBounded Ω) (hz : z ∉ frontier Ω) :
    ∫ y, fderiv ℝ (divergenceKernel volume) (z - y) (Ω.outerUnitNormal y) ∂boundaryMeasure Ω =
      0 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- On the line the kernel is locally constant.
    have hd : finrank ℝ (WithLp 2 (ℝ × E)) = 1 := by
      rw [WithLp.finrank_prod, finrank_self, finrank_zero_of_subsingleton]
    simp [fderiv_divergenceKernel_of_finrank_eq_one hd]
  have := (hΩ.isLipschitzDomainWith one_pos).isFiniteMeasure_boundaryMeasure hb.isCompact_frontier
  have h := hasGradientAt_doubleLayerPotential isClosed_frontier (boundaryMeasure_compl_frontier Ω)
    (hΩ.integrable_smul_outerUnitNormal hb.isCompact_frontier (integrable_const 1)) hz
  obtain ⟨c, hconst⟩ : ∃ c, doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal
      (fun _ ↦ 1) =ᶠ[𝓝 z] fun _ ↦ c := by
    by_cases hzΩ : z ∈ Ω
    · refine ⟨-1, ?_⟩
      filter_upwards [hΩ.isOpen.mem_nhds hzΩ] with w hw
      simp [doubleLayerPotential_def, hΩ.integral_doubleLayerKernel_of_mem hb hw]
    · have hzc : z ∉ closure Ω := fun h ↦ hz (hΩ.isOpen.frontier_eq ▸ ⟨h, hzΩ⟩)
      refine ⟨0, ?_⟩
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hzc] with w hw
      simp [doubleLayerPotential_def, hΩ.integral_doubleLayerKernel_of_notMem_closure hb hw]
  simpa using h.unique ((hasGradientAt_const z c).congr_of_eventuallyEq hconst)

/-- Off the boundary the derivative of the double-layer potential in a direction `n` does not
change when a constant `a` is subtracted from the density. -/
private theorem inner_gradient_doubleLayerPotential (hΩ : Ω.IsC2Domain)
    (hb : Bornology.IsBounded Ω) (hφ : Integrable φ (boundaryMeasure Ω)) (hz : z ∉ frontier Ω)
    (a : ℝ) (n : WithLp 2 (ℝ × E)) :
    Integrable (fun y ↦ (φ y - a) * ⟪n, fderiv ℝ (divergenceKernel volume) (z - y)
      (Ω.outerUnitNormal y)⟫_ℝ) (boundaryMeasure Ω) ∧
    ⟪n, ∇ (doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal φ) z⟫_ℝ =
      ∫ y, (φ y - a) * ⟪n, fderiv ℝ (divergenceKernel volume) (z - y)
        (Ω.outerUnitNormal y)⟫_ℝ ∂boundaryMeasure Ω := by
  have hc := hb.isCompact_frontier
  have := (hΩ.isLipschitzDomainWith one_pos).isFiniteMeasure_boundaryMeasure hc
  have hσ := boundaryMeasure_compl_frontier Ω
  have hint {ψ : WithLp 2 (ℝ × E) → ℝ} (hψ : Integrable ψ (boundaryMeasure Ω)) :=
    integrable_smul_fderiv_divergenceKernel_sub isClosed_frontier hσ
      (hΩ.integrable_smul_outerUnitNormal hc hψ) hz
  have hsub := hint (ψ := fun y ↦ φ y - a) (hφ.sub (integrable_const a))
  simp only [← real_inner_smul_right]
  refine ⟨hsub.const_inner n, ?_⟩
  rw [integral_inner hsub, (hasGradientAt_doubleLayerPotential isClosed_frontier hσ
    (hΩ.integrable_smul_outerUnitNormal hc hφ) hz).gradient]
  simp_rw [sub_smul]
  rw [integral_sub (hint hφ) (hint (integrable_const a)), integral_smul,
    hΩ.integral_fderiv_divergenceKernel_sub_outerUnitNormal hb hz, smul_zero, sub_zero]

omit [MeasurableSpace E] [BorelSpace E] in
/-- On the normal line at a boundary point `x`, the point at a small height `t ≠ 0` is off the
boundary, at distance at least `|t| / 3`. -/
private theorem exists_abs_le_three_mul_infDist (hΩ : Ω.IsC2Domain) (hc : IsCompact (frontier Ω)) :
    ∃ t₀ > 0, ∀ x ∈ frontier Ω, ∀ t : ℝ, |t| ≤ t₀ →
      (∀ y ∈ frontier Ω, ‖x - y‖ ≤ 2 * ‖x + t • Ω.outerUnitNormal x - y‖) ∧
      |t| ≤ 3 * infDist (x + t • Ω.outerUnitNormal x) (frontier Ω) ∧
      (t ≠ 0 → x + t • Ω.outerUnitNormal x ∉ frontier Ω) := by
  obtain ⟨t₀, ht₀, h⟩ := hΩ.exists_norm_sub_le_two_mul_norm_add_smul_sub hc
  refine ⟨t₀, ht₀, fun x hx t ht ↦ ?_⟩
  have hle : |t| ≤ 3 * infDist (x + t • Ω.outerUnitNormal x) (frontier Ω) := by
    rw [← div_le_iff₀' three_pos, le_infDist ⟨x, hx⟩]
    intro y hy
    rw [dist_eq_norm, div_le_iff₀' three_pos]
    calc |t| = ‖(x + t • Ω.outerUnitNormal x - y) - (x - y)‖ := by
          rw [sub_sub_sub_cancel_right, add_sub_cancel_left, norm_smul, hΩ.norm_outerUnitNormal hx,
            mul_one, Real.norm_eq_abs]
      _ ≤ ‖x + t • Ω.outerUnitNormal x - y‖ + ‖x - y‖ := norm_sub_le _ _
      _ ≤ 3 * ‖x + t • Ω.outerUnitNormal x - y‖ := by linarith [h x hx y hy t ht]
  refine ⟨fun y hy ↦ h x hx y hy t ht, hle, fun ht0 hmem ↦ ht0 ?_⟩
  rwa [infDist_zero_of_mem hmem, mul_zero, abs_nonpos_iff] at hle

/-- The kernels of the normal derivatives of the double-layer potential at the points `x ± t ν x`
of the normal line at a boundary point `x` differ by `O(|t| ‖x + t ν x - y‖ ^ (-d))`, uniformly in
the boundary points `x` and `y`, where `d` is the ambient dimension. -/
private theorem exists_abs_inner_fderiv_outerUnitNormal_sub_le (hΩ : Ω.IsC2Domain)
    (hc : IsCompact (frontier Ω)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ t₀ > 0, ∀ x ∈ frontier Ω, ∀ t : ℝ, |t| ≤ t₀ → ∀ y ∈ frontier Ω,
      |⟪Ω.outerUnitNormal x, fderiv ℝ (divergenceKernel volume)
          (x + t • Ω.outerUnitNormal x - y) (Ω.outerUnitNormal y)⟫_ℝ -
        ⟪Ω.outerUnitNormal x, fderiv ℝ (divergenceKernel volume)
          (x - t • Ω.outerUnitNormal x - y) (Ω.outerUnitNormal y)⟫_ℝ| ≤
      C * (|t| * ‖x + t • Ω.outerUnitNormal x - y‖ ^ (-(finrank ℝ (WithLp 2 (ℝ × E)) : ℝ))) := by
  obtain ⟨L, hL⟩ := hΩ.exists_abs_inner_outerUnitNormal_le_of_isCompact_frontier hc
  obtain ⟨C, hC, hker⟩ := exists_abs_inner_fderiv_divergenceKernel_sub_le
    (volume : Measure (WithLp 2 (ℝ × E))) (abs_nonneg L)
  obtain ⟨t₁, ht₁, hdist⟩ := hΩ.exists_norm_sub_le_two_mul_norm_add_smul_sub hc
  refine ⟨C, hC, min t₁ (1 / (32 * (|L| + 1))), by positivity, fun x hx t ht y hy ↦ ?_⟩
  have htL : 32 * |L| * |t| ≤ 1 := by
    have h := ht.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith [abs_nonneg t]
  have hLL : L * ‖x - y‖ ^ 2 ≤ |L| * ‖x - y‖ ^ 2 := by gcongr; exact le_abs_self L
  have hyL : |⟪Ω.outerUnitNormal y, x - y⟫_ℝ| ≤ |L| * ‖x - y‖ ^ 2 := by
    have h := (hL y hy x hx).1
    rw [← neg_sub x y, inner_neg_right, abs_neg, norm_neg] at h
    exact h.trans hLL
  have hfar := hdist x hx y hy t (ht.trans (min_le_left _ _))
  rw [add_sub_right_comm] at hfar ⊢
  rw [sub_right_comm]
  exact hker _ _ (x - y) t (hΩ.norm_outerUnitNormal hx) (hΩ.norm_outerUnitNormal hy)
    ((hL x hx y hy).1.trans hLL) hyL hfar htL

/-- The integrals of `dist(z, Γ) |z - y| ^ (-d)`, `d` the ambient dimension, over the boundary `Γ`
are bounded uniformly in `z`. -/
private theorem exists_integral_infDist_mul_rpow_le (hΩ : Ω.IsC2Domain)
    (hc : IsCompact (frontier Ω)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : WithLp 2 (ℝ × E),
      Integrable (fun y ↦ infDist z (frontier Ω) *
        ‖z - y‖ ^ (-(finrank ℝ (WithLp 2 (ℝ × E)) : ℝ))) (boundaryMeasure Ω) ∧
      ∫ y, infDist z (frontier Ω) * ‖z - y‖ ^ (-(finrank ℝ (WithLp 2 (ℝ × E)) : ℝ))
        ∂boundaryMeasure Ω ≤ C := by
  have hL := hΩ.isLipschitzDomainWith one_pos
  obtain ⟨C, hC⟩ := hL.exists_forall_lintegral_infDist_mul_rpow_le hc
  have hd : (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) = finrank ℝ E + 1 := by
    rw [WithLp.finrank_prod, finrank_self, Nat.cast_add, Nat.cast_one, add_comm]
  refine ⟨C, C.coe_nonneg, fun z ↦ ?_⟩
  rw [hd]
  have hmeas : AEStronglyMeasurable (fun y ↦ infDist z (frontier Ω) *
      ‖z - y‖ ^ (-((finrank ℝ E : ℝ) + 1))) (boundaryMeasure Ω) :=
    Measurable.aestronglyMeasurable (by fun_prop)
  have hnn (y) : 0 ≤ infDist z (frontier Ω) * ‖z - y‖ ^ (-((finrank ℝ E : ℝ) + 1)) :=
    mul_nonneg infDist_nonneg (by positivity)
  refine ⟨⟨hmeas, (hasFiniteIntegral_iff_ofReal (.of_forall hnn)).2
    ((hC z).trans_lt ENNReal.coe_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hnn) hmeas]
  exact ENNReal.toReal_le_coe_of_le_coe (hC z)

/-- The splitting into source points near to and far from `x`, for a single source point: `a` is
the oscillation of the density, `ρ` the distance to `x` and `p` the distance to `x + t ν x`. -/
private theorem mul_mul_rpow_le_add {a C ε r s t p δ ρ : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hr : 0 < r) (hp : 0 ≤ p) (ha : 0 ≤ a) (hs : s ≤ 0) (haε : ρ < r → a ≤ ε)
    (hρ : ρ ≤ 2 * p) (ht : 0 ≤ t) (htδ : t ≤ 3 * δ) :
    a * (C * (t * p ^ s)) ≤ C * (3 * ε) * (δ * p ^ s) + C * (t * (r / 2) ^ s) * a := by
  have hδ : 0 ≤ δ := by linarith
  rcases lt_or_ge ρ r with h | h
  · calc a * (C * (t * p ^ s)) ≤ ε * (C * (3 * δ * p ^ s)) := by gcongr; exact haε h
      _ = C * (3 * ε) * (δ * p ^ s) := by ring
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · calc a * (C * (t * p ^ s)) ≤ a * (C * (t * (r / 2) ^ s)) := by
          gcongr _ * (_ * (_ * ?_))
          exact Real.rpow_le_rpow_of_nonpos (half_pos hr) (by linarith) hs
      _ = C * (t * (r / 2) ^ s) * a := by ring
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- **The jump of the normal derivative at height `t` is controlled by the oscillation of the
density.** If `|φ y - φ x| ≤ ε` for the boundary points `y` at distance less than `r` from `x`, the
normal derivatives of `D φ` at `x ± t ν x` differ by at most
`C (ε + |t| (r / 2) ^ (-d) ∫ |φ y - φ x| dσ(y))`, where `d` is the ambient dimension. -/
private theorem exists_abs_inner_gradient_doubleLayerPotential_sub_le (hΩ : Ω.IsC2Domain)
    (hb : Bornology.IsBounded Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ t₀ > 0, ∀ {φ : WithLp 2 (ℝ × E) → ℝ}, Integrable φ (boundaryMeasure Ω) →
      ∀ x ∈ frontier Ω, ∀ {r ε : ℝ}, 0 < r → 0 ≤ ε →
      (∀ y ∈ frontier Ω, dist y x < r → |φ y - φ x| ≤ ε) → ∀ t : ℝ, |t| ≤ t₀ →
        |⟪Ω.outerUnitNormal x, ∇ (doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal φ)
            (x + t • Ω.outerUnitNormal x) -
          ∇ (doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal φ)
            (x - t • Ω.outerUnitNormal x)⟫_ℝ| ≤
          C * (ε + |t| * (r / 2) ^ (-(finrank ℝ (WithLp 2 (ℝ × E)) : ℝ)) *
            ∫ y, |φ y - φ x| ∂boundaryMeasure Ω) := by
  have hc := hb.isCompact_frontier
  have := (hΩ.isLipschitzDomainWith one_pos).isFiniteMeasure_boundaryMeasure hc
  have hae : ∀ᵐ y ∂boundaryMeasure Ω, y ∈ frontier Ω := by
    simpa using measure_eq_zero_iff_ae_notMem.1 (boundaryMeasure_compl_frontier Ω)
  obtain ⟨C₁, hC₁, t₁, ht₁, hker⟩ := hΩ.exists_abs_inner_fderiv_outerUnitNormal_sub_le hc
  obtain ⟨C₂, hC₂, hint⟩ := hΩ.exists_integral_infDist_mul_rpow_le hc
  obtain ⟨t₂, ht₂, hdist⟩ := hΩ.exists_abs_le_three_mul_infDist hc
  set d := finrank ℝ (WithLp 2 (ℝ × E))
  refine ⟨C₁ * (3 * C₂ + 1), by positivity, min t₁ t₂, lt_min ht₁ ht₂,
    fun {φ} hφ x hx {r ε} hr hε hnear t ht ↦ ?_⟩
  set I := ∫ y, |φ y - φ x| ∂boundaryMeasure Ω
  have hI : 0 ≤ I := integral_nonneg fun _ ↦ abs_nonneg _
  have hiφ : Integrable (fun y ↦ |φ y - φ x|) (boundaryMeasure Ω) :=
    (hφ.sub (integrable_const _)).abs
  set n := Ω.outerUnitNormal x
  rcases eq_or_ne t 0 with rfl | ht0
  · simp only [zero_smul, add_zero, sub_zero, sub_self, inner_zero_right, abs_zero]
    positivity
  obtain ⟨hfar, hδ, hplus⟩ := hdist x hx t (ht.trans (min_le_right _ _))
  have hminus : x - t • n ∉ frontier Ω := by
    simpa [sub_eq_add_neg] using
      (hdist x hx (-t) ((abs_neg t).trans_le (ht.trans (min_le_right _ _)))).2.2 (neg_ne_zero.2 ht0)
  obtain ⟨hi₁, he₁⟩ := hΩ.inner_gradient_doubleLayerPotential hb hφ (hplus ht0) (φ x) n
  obtain ⟨hi₂, he₂⟩ := hΩ.inner_gradient_doubleLayerPotential hb hφ hminus (φ x) n
  rw [inner_sub_right, he₁, he₂, ← integral_sub hi₁ hi₂, ← Real.norm_eq_abs]
  set z := x + t • n
  obtain ⟨hiδ, hδC⟩ := hint z
  set A := |t| * (r / 2) ^ (-(d : ℝ))
  have hA : 0 ≤ A := by positivity
  refine (norm_integral_le_of_norm_le (g := fun y ↦ C₁ * (3 * ε) * (infDist z (frontier Ω) *
    ‖z - y‖ ^ (-(d : ℝ))) + C₁ * A * |φ y - φ x|)
    ((hiδ.const_mul _).add (hiφ.const_mul _)) (hae.mono fun y hy ↦ ?_)).trans ?_
  · rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hker x hx t (ht.trans (min_le_left _ _)) y hy)
      (abs_nonneg _)).trans <| mul_mul_rpow_le_add hC₁ hε hr (norm_nonneg _) (abs_nonneg _)
        (by simp) (hnear y hy) (by rw [dist_comm, dist_eq_norm]; exact hfar y hy) (abs_nonneg t) hδ
  · rw [integral_add (hiδ.const_mul _) (hiφ.const_mul _), integral_const_mul (C₁ * (3 * ε)),
      integral_const_mul (C₁ * A)]
    calc _ ≤ C₁ * (3 * ε) * C₂ + C₁ * A * I := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hC₁ (mul_nonneg hC₂ (mul_nonneg hA hI)),
        mul_nonneg hC₁ hε]

/-- The normal derivatives of `D φ` at `x ± h ν x` approach each other uniformly on a set `s` of
boundary points at which `φ` is equicontinuous along the boundary. -/
private theorem tendstoUniformlyOn_of_forall_exists (hΩ : Ω.IsC2Domain)
    (hb : Bornology.IsBounded Ω) (hφ : Integrable φ (boundaryMeasure Ω))
    {s : Set (WithLp 2 (ℝ × E))} (hs : s ⊆ frontier Ω) {M : ℝ}
    (hM : ∀ x ∈ s, ∫ y, |φ y - φ x| ∂boundaryMeasure Ω ≤ M)
    (hosc : ∀ ε > 0, ∃ r > 0, ∀ x ∈ s, ∀ y ∈ frontier Ω, dist y x < r → |φ y - φ x| ≤ ε) :
    TendstoUniformlyOn (fun (h : ℝ) x ↦ ⟪Ω.outerUnitNormal x,
      ∇ (doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal φ)
          (x + h • Ω.outerUnitNormal x) -
        ∇ (doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal φ)
          (x - h • Ω.outerUnitNormal x)⟫_ℝ) 0 (𝓝 0) s := by
  obtain ⟨C, hC, t₀, ht₀, h⟩ := hΩ.exists_abs_inner_gradient_doubleLayerPotential_sub_le hb
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨r, hr, hosc⟩ := hosc (ε / (2 * (C + 1))) (by positivity)
  set B := (r / 2) ^ (-(finrank ℝ (WithLp 2 (ℝ × E)) : ℝ))
  have hlim : Tendsto (fun t : ℝ ↦ C * (ε / (2 * (C + 1)) + |t| * B * M)) (𝓝 0)
      (𝓝 (C * (ε / (2 * (C + 1))))) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have hlt : C * (ε / (2 * (C + 1))) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  filter_upwards [hlim.eventually_lt_const hlt,
    Metric.closedBall_mem_nhds (0 : ℝ) ht₀] with t ht htt₀ x hx
  rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs]
  refine (h hφ x (hs hx) hr (by positivity) (hosc x hx) t (by simpa using htt₀)).trans_lt
    (lt_of_le_of_lt ?_ ht)
  gcongr
  exact hM x hx

/-- **The normal derivative of the double-layer potential does not jump, uniformly on the
boundary** (Kress, Theorem 6.20). Let `Ω` be a bounded `C²` domain and let `φ` be continuous on its
boundary. The difference of the derivatives of the double-layer potential `D φ` in the direction of
the outer unit normal `ν x`, at the points `x + h ν x` and `x - h ν x`, tends to zero as `h → 0`,
uniformly in the boundary point `x`. A continuous function on the boundary, extended by zero
(`ContinuousMap.extendZero`), is such a density by `ContinuousMap.continuousOn_extendZero`. -/
theorem tendstoUniformlyOn_normalDerivative_doubleLayerPotential_sub (hΩ : Ω.IsC2Domain)
    (hb : Bornology.IsBounded Ω) (hφ : ContinuousOn φ (frontier Ω)) :
    TendstoUniformlyOn (fun (h : ℝ) x ↦ ⟪Ω.outerUnitNormal x,
      ∇ (doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal φ)
          (x + h • Ω.outerUnitNormal x) -
        ∇ (doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal φ)
          (x - h • Ω.outerUnitNormal x)⟫_ℝ) 0 (𝓝 0) (frontier Ω) := by
  have hc := hb.isCompact_frontier
  have hae : ∀ᵐ y ∂boundaryMeasure Ω, y ∈ frontier Ω := by
    simpa using measure_eq_zero_iff_ae_notMem.1 (boundaryMeasure_compl_frontier Ω)
  have := (hΩ.isLipschitzDomainWith one_pos).isFiniteMeasure_boundaryMeasure hc
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hφ
  refine hΩ.tendstoUniformlyOn_of_forall_exists hb
    (integrable_of_continuousOn_of_measure_compl_eq_zero hc (boundaryMeasure_compl_frontier Ω) hφ)
    subset_rfl (M := (M + M) * (boundaryMeasure Ω).real univ) (fun x hx ↦ ?_) fun ε hε ↦ ?_
  · refine (Real.le_norm_self _).trans (norm_integral_le_of_norm_le_const (hae.mono fun y hy ↦ ?_))
    rw [Real.norm_eq_abs, abs_abs]
    exact (norm_sub_le _ _).trans (add_le_add (hM y hy) (hM x hx))
  obtain ⟨r, hr, h⟩ := Metric.uniformContinuousOn_iff_le.1
    (hc.uniformContinuousOn_of_continuous hφ) ε hε
  exact ⟨r, hr, fun x hx y hy hyx ↦ h y hy x hx hyx.le⟩

/-- **The normal derivative of the double-layer potential does not jump** (Kress, Theorem 6.20, for
`φ` continuous on the whole boundary). Let `Ω` be a bounded `C²` domain and let `φ` be integrable
over its boundary. At a boundary point `x` at which `φ` is continuous along the boundary, the
difference of the derivatives of the double-layer potential `D φ` in the direction of the outer
unit normal `ν x`, at the points `x + h ν x` and `x - h ν x`, tends to zero as `h → 0`. At a point
`x` off the boundary, where `D φ` is smooth, the continuity of `φ` is void and the limit holds as
well. -/
theorem tendsto_normalDerivative_doubleLayerPotential_sub (hΩ : Ω.IsC2Domain)
    (hb : Bornology.IsBounded Ω) (hφ : Integrable φ (boundaryMeasure Ω))
    (hφx : ContinuousWithinAt φ (frontier Ω) x) :
    Tendsto (fun h : ℝ ↦ ⟪Ω.outerUnitNormal x,
      ∇ (doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal φ)
          (x + h • Ω.outerUnitNormal x) -
        ∇ (doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal φ)
          (x - h • Ω.outerUnitNormal x)⟫_ℝ) (𝓝 0) (𝓝 0) := by
  by_cases hx : x ∈ frontier Ω
  · refine (hΩ.tendstoUniformlyOn_of_forall_exists hb hφ (singleton_subset_iff.2 hx)
      (M := ∫ y, |φ y - φ x| ∂boundaryMeasure Ω) (by rintro _ rfl; exact le_rfl)
      fun ε hε ↦ ?_).tendsto_at rfl
    obtain ⟨r, hr, h⟩ := Metric.continuousWithinAt_iff.1 hφx ε hε
    exact ⟨r, hr, by rintro _ rfl y hy hyx; exact (h hy hyx).le⟩
  · -- Off the boundary the gradient of the potential is continuous.
    have hc := hb.isCompact_frontier
    have hgrad : ContinuousAt
        (∇ (doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal φ)) x :=
      (toDual ℝ _).symm.continuous.continuousAt.comp
        ((harmonicOnNhd_doubleLayerPotential hc (boundaryMeasure_compl_frontier Ω)
          (hΩ.integrable_smul_outerUnitNormal hc hφ) x hx).1.continuousAt_fderiv two_ne_zero)
    have hlim (c : ℝ) : Tendsto (fun h : ℝ ↦ x + (c * h) • Ω.outerUnitNormal x) (𝓝 0) (𝓝 x) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have h := (tendsto_const_nhds (x := Ω.outerUnitNormal x)).inner
      ((hgrad.tendsto.comp (hlim 1)).sub (hgrad.tendsto.comp (hlim (-1)))) (𝕜 := ℝ)
    simpa only [Function.comp_def, one_mul, neg_one_mul, neg_smul, ← sub_eq_add_neg, sub_self,
      inner_zero_right] using h

end Set.IsC2Domain
