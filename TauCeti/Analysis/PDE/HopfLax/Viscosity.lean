/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Conjugate.Basic
public import TauCeti.Analysis.PDE.HamiltonJacobi.EvolutionEquation
public import TauCeti.Analysis.PDE.HopfLax.Basic
public import TauCeti.Analysis.PDE.Viscosity.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Legendre.Basic
import TauCeti.Analysis.Convex.Superlinear
import TauCeti.Analysis.PDE.HamiltonJacobi.Comparison.Autonomous
import TauCeti.Analysis.PDE.HopfLax.Lipschitz

/-!
# The Hopf–Lax formula gives the viscosity solution

Let `H` be a convex superlinear Hamiltonian on a finite-dimensional real inner product space `E`,
`L = H*` its real Legendre transform and `g` a Lipschitz datum. The Hopf–Lax value

`u (t, x) = min_y (g y + t L ((x - y) / t))`, `t > 0`,

of `TauCeti.hopfLax` is a viscosity solution of `∂ₜu + H(∇u) = 0` in the open half-space
`(0, ∞) × E`, for the evolution operator `TauCeti.evolutionEquation` and the predicates of
`TauCeti.Analysis.PDE.Viscosity.Basic`. When `g` is moreover bounded, the Hopf–Lax value extended by
`g` at time `0` is bounded and uniformly continuous on `[0, T] × E`, so the comparison principle
for Hamiltonians of the gradient alone makes it the only bounded uniformly continuous viscosity
solution with initial datum `g`.

Both viscosity inequalities follow from comparing `u` along straight lines
`h ↦ (t + h, x + h w)` for `h < 0`, as in the proof that `u` solves the equation where it is
differentiable (`TauCeti.Analysis.PDE.HopfLax.Equation`), with the test function `φ` in place of
`u`.

* If `u - φ` has a local maximum at `(t, x)`, the subsolution inequality
  `u (t, x) ≤ u (t + h, x + h w) - h L w` (`TauCeti.hopfLax_add_add_smul_le`) gives
  `φ (t, x) - φ (t + h, x + h w) ≤ -h L w`, so `∂ₜφ + ⟪∇ₓφ, w⟫ ≤ L w` for every velocity `w`, that
  is `∂ₜφ + L* (∇ₓφ) ≤ 0`.
* If `u - φ` has a local minimum at `(t, x)` and `y` attains the minimum in the Hopf–Lax formula,
  then backward along the segment from `(0, y)` to `(t, x)` the value decreases by at least
  `-h L w` for the velocity `w = (x - y) / t`, so `∂ₜφ + ⟪∇ₓφ, w⟫ ≥ L w` and, by the
  Fenchel–Young inequality, `∂ₜφ + L* (∇ₓφ) ≥ 0`.

The subsolution part holds for every convex Lagrangian and every datum for which the infimum in
the Hopf–Lax formula is finite, and the supersolution part for every Lipschitz datum and lower
semicontinuous superlinear Lagrangian on a proper space. Convex duality `L* = H` then turns both
into the Hamilton–Jacobi equation.

## Main results

* `TauCeti.isViscositySubsolution_uncurry_hopfLax`: the Hopf–Lax value is a viscosity
  subsolution of `∂ₜu + L* (∇u) = 0` on `(0, ∞) × E`.
* `LipschitzWith.isViscositySupersolution_uncurry_hopfLax`: it is a viscosity supersolution.
* `LipschitzWith.isViscositySolution_uncurry_hopfLax`: it is a viscosity solution, for a convex
  superlinear Lagrangian in finite dimension.
* `LipschitzWith.isViscositySolution_uncurry_hopfLax_legendreTransformToReal`: for `L = H*` with
  `H` convex and superlinear, the Hopf–Lax value is a viscosity solution of `∂ₜu + H(∇u) = 0`
  (Evans, §10.3.4, Theorem 3, existence).
* `TauCeti.IsViscositySolution.eq_update_hopfLax_legendreTransformToReal`: for a Lipschitz datum
  `g`, every bounded uniformly continuous viscosity solution on `(0, T) × E` with initial datum
  `g` is the Hopf–Lax value extended by `g` at time `0` (Evans, §10.3.4, Theorem 3, uniqueness).
  The datum is then bounded, as the value of a bounded solution at time `0`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society, 2010, §10.3.4, Theorem 3.
-/

public section

open Set Filter Function
open scoped NNReal Topology InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L g : E → ℝ} {K : ℝ≥0}
  {M : ℝ}

/-- The covector `P` on `ℝ × E` at `(1, w)` is its time part plus the inner product of `w` with the
vector representing its spatial part. -/
private lemma apply_one_eq_apply_one_zero_add_inner [CompleteSpace E] (P : ℝ × E →L[ℝ] ℝ)
    (w : E) :
    P (1, w) = P (1, 0) +
      ⟪(InnerProductSpace.toDual ℝ E).symm (P ∘L ContinuousLinearMap.inr ℝ ℝ E), w⟫_ℝ := by
  rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

/-- If `u - φ` has a local maximum at `(t, x)` and `u` rises at least at rate `c` backward along the
line `h ↦ (t + h, x + h w)`, in the sense that `c h ≤ u (t + h, x + h w) - u (t, x)` for small
`h < 0`, then `Dφ(t, x)(1, w) ≤ c`, by comparing left difference quotients of `φ`. -/
private lemma fderiv_apply_le_of_isLocalMax {u φ : ℝ × E → ℝ} {t c : ℝ} {x w : E}
    (hφ : DifferentiableAt ℝ φ (t, x)) (hmax : IsLocalMax (fun z ↦ u z - φ z) (t, x))
    (hu : ∀ᶠ h in 𝓝[<] 0, c * h ≤ u (t + h, x + h • w) - u (t, x)) :
    fderiv ℝ φ (t, x) (1, w) ≤ c := by
  have hline : Tendsto (fun h : ℝ ↦ (t + h, x + h • w)) (𝓝 0) (𝓝 (t, x)) := by
    simpa using (show Continuous fun h : ℝ ↦ (t + h, x + h • w) by fun_prop).tendsto 0
  refine le_of_tendsto
    (by simpa using (hφ.hasFDerivAt.hasLineDerivAt (1, w)).tendsto_slope_zero_left) ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hline.eventually hmax), hu]
    with h (hh : h < 0) hmaxh huh
  calc h⁻¹ * (φ (t + h, x + h • w) - φ (t, x)) ≤ h⁻¹ * (c * h) :=
        mul_le_mul_of_nonpos_left (by linarith) (inv_nonpos.2 hh.le)
    _ = c := by field_simp [hh.ne]

/-- If `u - φ` has a local minimum at `(t, x)` and `u` rises at most at rate `c` backward along the
line `h ↦ (t + h, x + h w)`, in the sense that `u (t + h, x + h w) - u (t, x) ≤ c h` for small
`h < 0`, then `c ≤ Dφ(t, x)(1, w)`. -/
private lemma le_fderiv_apply_of_isLocalMin {u φ : ℝ × E → ℝ} {t c : ℝ} {x w : E}
    (hφ : DifferentiableAt ℝ φ (t, x)) (hmin : IsLocalMin (fun z ↦ u z - φ z) (t, x))
    (hu : ∀ᶠ h in 𝓝[<] 0, u (t + h, x + h • w) - u (t, x) ≤ c * h) :
    c ≤ fderiv ℝ φ (t, x) (1, w) := by
  have h := fderiv_apply_le_of_isLocalMax (u := fun z ↦ -u z) (c := -c) hφ.neg
    (by simpa only [Pi.neg_apply, neg_sub_neg, neg_sub] using hmin.neg)
    (hu.mono fun h hh ↦ by linarith)
  rw [fderiv_neg] at h
  simpa using h

/-- **The Hopf–Lax value is a viscosity subsolution.** For a convex Lagrangian `L` and a datum `g`
whose penalized values `g y + t L ((x - y) / t)` are bounded below at every `(t, x)` with `t > 0`,
the Hopf–Lax value is a viscosity subsolution of `∂ₜu + L* (∇u) = 0` in `(0, ∞) × E`, where `L*` is
the real Legendre transform of `L`. The bound holds for a `K`-Lipschitz datum when
`K ‖w‖ - M ≤ L w` (`LipschitzWith.bddBelow_range_hopfLax_penalty`). -/
theorem isViscositySubsolution_uncurry_hopfLax [CompleteSpace E]
    (hb : ∀ t > 0, ∀ x, BddBelow (range fun y ↦ g y + t * L (t⁻¹ • (x - y))))
    (hLc : ConvexOn ℝ univ L) :
    IsViscositySubsolution (evolutionEquation fun _ ↦ legendreTransformToReal L)
      (Ioi 0 ×ˢ univ) (uncurry (hopfLax L g)) := by
  refine ⟨fun ⟨t, x⟩ hz φ hφ hmax ↦ ?_⟩
  have ht : 0 < t := hz.1
  set P := fderiv ℝ φ (t, x)
  set p := (InnerProductSpace.toDual ℝ E).symm (P ∘L ContinuousLinearMap.inr ℝ ℝ E)
  simp only [evolutionEquation_apply]
  -- Moving into `(t, x)` at velocity `w` costs at most `-h L w` over the time `-h > 0`, and `φ`
  -- lies above `u` up to a constant near `(t, x)`, so `Dφ(t, x)(1, w) ≤ L w`, by comparing left
  -- difference quotients along the line `h ↦ (t + h, x + h w)`.
  have hkey (w : E) : ⟪w, p⟫_ℝ - L w ≤ -P (1, 0) := by
    have hle : P (1, w) ≤ L w := by
      refine fderiv_apply_le_of_isLocalMax (hφ.differentiableAt one_ne_zero) hmax ?_
      filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 ht)] with h ⟨hth, hh⟩
      have hsub := hopfLax_add_add_smul_le (t := t + h) (h := -h) (x := x + h • w) (w := w)
        (hb _ (by linarith) _) hLc (by linarith) (by linarith)
      rw [add_neg_cancel_right, neg_smul, add_neg_cancel_right] at hsub
      simp only [uncurry_apply_pair]
      linarith
    rw [apply_one_eq_apply_one_zero_add_inner] at hle
    linarith [real_inner_comm w p]
  -- The bound makes the conjugate of `L` finite at `p`, with value at most `-∂ₜφ`.
  have hfin : fenchelConjugate (innerₗ E) (fun w ↦ (L w : EReal)) p ≠ ⊤ := by
    refine ne_top_of_le_ne_top (EReal.coe_ne_top (-P (1, 0)))
      (fenchelConjugate_le (innerₗ E) fun w ↦ ?_)
    rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    exact hkey w
  linarith [(legendreTransformToReal_le_iff hfin).2 hkey]

/-- **The Hopf–Lax value is a viscosity supersolution.** For a Lipschitz datum and a lower
semicontinuous superlinear Lagrangian `L` on a proper real inner product space, the Hopf–Lax value
is a viscosity supersolution of `∂ₜu + L* (∇u) = 0` in `(0, ∞) × E`, where `L*` is the real
Legendre transform of `L`. -/
theorem _root_.LipschitzWith.isViscositySupersolution_uncurry_hopfLax [ProperSpace E]
    (hg : LipschitzWith K g) (hLc : LowerSemicontinuous L)
    (hLs : Tendsto (fun w ↦ L w / ‖w‖) (cocompact E) atTop) :
    IsViscositySupersolution (evolutionEquation fun _ ↦ legendreTransformToReal L)
      (Ioi 0 ×ˢ univ) (uncurry (hopfLax L g)) := by
  refine ⟨fun ⟨t, x⟩ hz φ hφ hmin ↦ ?_⟩
  have ht : 0 < t := hz.1
  obtain ⟨M, hM⟩ := hLc.exists_forall_mul_norm_sub_le_of_superlinear hLs K
  obtain ⟨y, -, hy⟩ := hg.exists_isMinOn_hopfLax hLc hLs ht x
  set P := fderiv ℝ φ (t, x)
  set p := (InnerProductSpace.toDual ℝ E).symm (P ∘L ContinuousLinearMap.inr ℝ ℝ E)
  set w := t⁻¹ • (x - y)
  simp only [evolutionEquation_apply]
  -- Backward along the minimizing segment the Hopf–Lax value drops by at least `-h L w`, and `φ`
  -- lies below `u` up to a constant near `(t, x)`, so `L w ≤ Dφ(t, x)(1, w)`, by comparing left
  -- difference quotients along the line `h ↦ (t + h, x + h w)`.
  have hkey : L w ≤ P (1, w) := by
    refine le_fderiv_apply_of_isLocalMin (hφ.differentiableAt one_ne_zero) hmin ?_
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 ht)] with h ⟨hth, _⟩
    have hle := hopfLax_add_add_smul_le_of_eq
      (hg.bddBelow_range_hopfLax_penalty hM (by linarith) _) hy ht.ne' (by linarith)
    simp only [uncurry_apply_pair]
    linarith
  rw [apply_one_eq_apply_one_zero_add_inner] at hkey
  linarith [inner_le_add_legendreTransformToReal (hLc.fenchelConjugate_coe_ne_top_of_superlinear
    hLs p) w, real_inner_comm w p]

variable [FiniteDimensional ℝ E]

/-- **The Hopf–Lax value is a viscosity solution of `∂ₜu + L* (∇u) = 0`.** For a Lipschitz datum
and a convex superlinear Lagrangian `L` on a finite-dimensional real inner product space, the
Hopf–Lax value is a viscosity solution of `∂ₜu + L* (∇u) = 0` in `(0, ∞) × E`, where `L*` is the
real Legendre transform of `L`. -/
theorem _root_.LipschitzWith.isViscositySolution_uncurry_hopfLax (hg : LipschitzWith K g)
    (hLc : ConvexOn ℝ univ L) (hLs : Tendsto (fun w ↦ L w / ‖w‖) (cocompact E) atTop) :
    IsViscositySolution (evolutionEquation fun _ ↦ legendreTransformToReal L)
      (Ioi 0 ×ˢ univ) (uncurry (hopfLax L g)) := by
  have hLlsc : LowerSemicontinuous L :=
    (continuousOn_univ.1 (hLc.continuousOn isOpen_univ)).lowerSemicontinuous
  obtain ⟨M, hM⟩ := hLlsc.exists_forall_mul_norm_sub_le_of_superlinear hLs K
  exact ⟨isViscositySubsolution_uncurry_hopfLax
      (fun _ ht x ↦ hg.bddBelow_range_hopfLax_penalty hM ht x) hLc,
    hg.isViscositySupersolution_uncurry_hopfLax hLlsc hLs⟩

variable {H : E → ℝ}

/-- **The Hopf–Lax formula gives a viscosity solution of the Hamilton–Jacobi equation**
(Evans, §10.3.4, Theorem 3, existence). Let `H` be a convex superlinear Hamiltonian on a
finite-dimensional real inner product space, `L = H*` its real Legendre transform, and `g` a
Lipschitz datum. Then the Hopf–Lax value of `g` for the Lagrangian `L` is a viscosity solution of
`∂ₜu + H(∇u) = 0` in `(0, ∞) × E`. -/
theorem _root_.LipschitzWith.isViscositySolution_uncurry_hopfLax_legendreTransformToReal
    (hg : LipschitzWith K g) (hH : ConvexOn ℝ univ H)
    (hHs : Tendsto (fun p ↦ H p / ‖p‖) (cocompact E) atTop) :
    IsViscositySolution (evolutionEquation fun _ p ↦ H p) (Ioi 0 ×ˢ univ)
      (uncurry (hopfLax (legendreTransformToReal H) g)) := by
  have hHc : Continuous H := continuousOn_univ.1 (hH.continuousOn isOpen_univ)
  have hfin := hHc.lowerSemicontinuous.fenchelConjugate_coe_ne_top_of_superlinear hHs
  have h := hg.isViscositySolution_uncurry_hopfLax (convexOn_legendreTransformToReal hfin)
    (hHc.upperSemicontinuous.tendsto_legendreTransformToReal_div_norm_cocompact_atTop hfin)
  rwa [hH.legendreTransformToReal_legendreTransformToReal hHc.lowerSemicontinuous hfin] at h

/-- **Uniqueness of the viscosity solution of the Cauchy problem** (Evans, §10.3.4, Theorem 3).
Let `H` be a convex superlinear Hamiltonian on a finite-dimensional real inner product space,
`L = H*` its real Legendre transform, and `g` a Lipschitz datum. If `v` is a viscosity
solution of `∂ₜv + H(∇v) = 0` in `(0, T) × E` that is bounded and uniformly continuous on
`[0, T] × E` with `v (0, ·) = g`, then on `[0, T]` it agrees with the Hopf–Lax value of `g` for
`L` extended by `g` at time `0`. The datum `g = v (0, ·)` is then bounded, so this is the
uniqueness of the bounded uniformly continuous solution for bounded Lipschitz data. -/
theorem IsViscositySolution.eq_update_hopfLax_legendreTransformToReal {T : ℝ} {v : ℝ → E → ℝ}
    (hv : IsViscositySolution (evolutionEquation fun _ p ↦ H p) (Ioo 0 T ×ˢ univ) (uncurry v))
    (hvc : UniformContinuousOn (uncurry v) (Icc 0 T ×ˢ univ))
    (hvb : ∃ C, ∀ t ∈ Icc 0 T, ∀ x, |v t x| ≤ C) (hv₀ : v 0 = g) (hg : LipschitzWith K g)
    (hH : ConvexOn ℝ univ H)
    (hHs : Tendsto (fun p ↦ H p / ‖p‖) (cocompact E) atTop) :
    ∀ t ∈ Icc 0 T, v t = update (hopfLax (legendreTransformToReal H) g) 0 g t := by
  rcases lt_or_ge T 0 with hT | hT
  · exact fun t ht ↦ absurd (ht.1.trans ht.2) hT.not_ge
  set u := update (hopfLax (legendreTransformToReal H) g) 0 g
  have hHc : Continuous H := continuousOn_univ.1 (hH.continuousOn isOpen_univ)
  have hfin := hHc.lowerSemicontinuous.fenchelConjugate_coe_ne_top_of_superlinear hHs
  obtain ⟨M, hM⟩ := (continuous_legendreTransformToReal hfin).lowerSemicontinuous
    |>.exists_forall_mul_norm_sub_le_of_superlinear
      (hHc.upperSemicontinuous.tendsto_legendreTransformToReal_div_norm_cocompact_atTop hfin) K
  -- At positive times `u` is the Hopf–Lax value, which is a viscosity solution.
  have husol : IsViscositySolution (evolutionEquation fun _ p ↦ H p) (Ioo 0 T ×ˢ univ)
      (uncurry u) := by
    refine ((hg.isViscositySolution_uncurry_hopfLax_legendreTransformToReal hH hHs).congr
      fun z hz ↦ ?_).mono (prod_mono Ioo_subset_Ioi_self subset_rfl)
    filter_upwards [(isOpen_Ioi.prod isOpen_univ).mem_nhds hz] with q hq
    simp only [u, uncurry_def, update_of_ne hq.1.ne']
  -- `u` is Lipschitz, hence uniformly continuous, up to time `0`.
  have huc : UniformContinuousOn (uncurry u) (Icc 0 T ×ˢ univ) :=
    ((hg.lipschitzOnWith_uncurry_update_hopfLax hM (convexOn_legendreTransformToReal hfin)).mono
      (prod_mono Icc_subset_Ici_self subset_rfl)).uniformContinuousOn
  -- The datum is bounded, as the value of `v` at time `0`, and `u` stays within
  -- `t |max M (L 0)|` of it.
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, |g x| ≤ C :=
    hvb.imp fun C hC x ↦ by simpa [hv₀] using hC 0 ⟨le_rfl, hT⟩ x
  have hub : ∃ C', ∀ t ∈ Icc 0 T, ∀ x, |u t x| ≤ C' := by
    set m := max M (legendreTransformToReal H 0)
    refine ⟨C + T * |m|, fun t ht x ↦ ?_⟩
    have hTm : 0 ≤ T * |m| := mul_nonneg hT (abs_nonneg m)
    rcases ht.1.eq_or_lt with rfl | htpos
    · simpa [u] using (hC x).trans (le_add_of_nonneg_right hTm)
    · simp only [u, update_of_ne htpos.ne']
      have hdiff := hg.abs_hopfLax_sub_le hM htpos x
      have htm : t * m ≤ T * |m| :=
        (mul_le_mul_of_nonneg_left (le_abs_self m) ht.1).trans
          (mul_le_mul_of_nonneg_right ht.2 (abs_nonneg m))
      calc |hopfLax (legendreTransformToReal H) g t x|
          ≤ |hopfLax (legendreTransformToReal H) g t x - g x| + |g x| := by
            simpa using abs_add_le (hopfLax (legendreTransformToReal H) g t x - g x) (g x)
        _ ≤ C + T * |m| := by linarith [hC x]
  exact hv.eqOn_of_isViscositySolution_evolutionEquation_of_uniformContinuousOn husol hHc hvc
    huc hvb hub (hv₀.trans (by simp [u]))

end TauCeti
