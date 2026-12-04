/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Divisor.Kernel.Frame
public import TauCeti.Analysis.PDE.Vortex.ParameterDerivative
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.ContDiff.Compact
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.PDE.Vortex.FramedGauge.UniformDerivativeDecay
import TauCeti.Analysis.PDE.Vortex.ParameterDerivative.Adjoint.IteratedDeriv
import TauCeti.Analysis.PDE.Vortex.ParameterDerivative.Adjoint.Sobolev
import TauCeti.Analysis.PDE.Vortex.ParameterDerivative.IteratedDeriv
import TauCeti.Analysis.Polynomial.Monic.OfCoeff

/-!
# Weighted estimates along curves of divisors

For `c ∈ ℂᵐ`, `m ≥ 1`, let `y_c` be the normalized plane vortex whose zero divisor has the
symmetric coordinates `c` (`TauCeti.Vortex.normalizedVortex`), collisions of zeros included, and
let `L_c : H¹(ℂ)⁴ → L²(ℂ; ℝ⁴)` be the realization of the gauge-fixed operator at its `L∞` class
(`TauCeti.Vortex.normalizedVortexLp`). It is Fredholm and onto, with right inverse `Q_c` with
values `L²`-orthogonal to its kernel and kernel projection `π_c` along that complement. Gluing
plane vortices into solutions of the four-dimensional equations moves the divisor along a curve
`σ` in `ℂᵐ`, and uses the parameter derivatives of every finite order of `t ↦ Q_(σ t)`,
`t ↦ π_(σ t)` and of the adjoint `t ↦ Q_(σ t)†` on errors that decay exponentially away from the
vortex cores, measured with the weight `exp(c ρ)`, `ρ(z) = √(1 + |z|²)`, `|c| < 1/2`.

This file proves these estimates with one constant for every curve through a compact window
`S ⊆ ℂᵐ` of divisors, collisions included. If `σ t₀ ∈ S` and `‖σ⁽ʲ⁾(t₀)‖ ≤ Nʲ` for `1 ≤ j ≤ n`,
then

`‖exp(c ρ) Qₙ f‖₂ ≤ K Nⁿ ‖exp(c ρ) f‖₂`,  `‖exp(c ρ) πₙ e‖₂ ≤ K Nⁿ ‖exp(c ρ) e‖₂`,
`‖exp(c ρ) (Q†)ₙ g‖₂ ≤ K Nⁿ ‖exp(c ρ) g‖₂`,

where `Qₙ`, `πₙ` and `(Q†)ₙ` are the `n`-th derivatives at `t₀`, and `K` depends only on `m`, `S`,
`c` and `n`; and, for every order `k`, with `K` depending also on `k`,

`‖exp(c ρ) Qₙ f‖_(H^(k+1)) ≤ K Nⁿ ‖exp(c ρ) f‖_(H^k)`,
`‖exp(c ρ) πₙ e‖_(H^(k+1)) ≤ K Nⁿ ‖exp(c ρ) e‖₂`,
`‖exp(c ρ) (Q†)ₙ g‖_(H^(k+1)) ≤ K Nⁿ ‖exp(c ρ) g‖_(H^k)`.

For a line `σ t = c₀ + t v` with `‖v‖ ≤ 1` the hypothesis holds with `N = 1`, so these bound the
directional derivatives of every order at every divisor of the window.

These are the estimates of `TauCeti.Analysis.PDE.Vortex.ParameterDerivative.IteratedDeriv`,
`TauCeti.Analysis.PDE.Vortex.ParameterDerivative.Adjoint.Sobolev` and
`TauCeti.Analysis.PDE.Vortex.ParameterDerivative.Adjoint.IteratedDeriv`, stated there for an
abstract curve of `L∞` coefficients `a` through a vortex with zeros in a fixed disc and with
derivatives normalized by `‖aⱼ‖∞ ≤ Mʲ`, and, for the Sobolev estimates, with `aⱼ` the classes of
smooth fields whose derivatives through order `k` are bounded by `Mʲ`. Here they are applied to
the actual family `a t = [y_(σ t)]`:

* every normalized vortex `y_c` is a smooth vortex with the degree-`m` end framing and bounded
  derivatives, whose zeros, the roots of the monic polynomial with lower coefficients `c`, lie in
  the disc of radius `‖c‖ + 1` (`TauCeti.Polynomial.norm_lt_of_isRoot_monicOfCoeff`);
* the `L∞` class of `y_c` is smooth in `c` (`TauCeti.Vortex.contDiff_normalizedVortexLp`), so by
  the Faà di Bruno bound over the compact window
  (`IsCompact.exists_norm_iteratedFDeriv_comp_le_mul_pow`) the normalization `‖σ⁽ʲ⁾(t₀)‖ ≤ Nʲ`
  gives `‖aⱼ‖∞ ≤ (A N)ʲ` with one constant `A` for the whole window;
* for `s > 1`, `y_c` is the reference field plus the field of continuous representatives of its
  real coordinates in `A_m^s`, which are smooth in `c`
  (`TauCeti.Vortex.normalizedVortex_eq_referenceField_add_continuousRepField`,
  `TauCeti.Vortex.contDiff_normalizedVortexRealCoords`). So `aⱼ` is the class of the pointwise
  derivative `∂ₜʲ y_(σ t)`, the field of continuous representatives of the `j`-th derivative of
  the coordinates; it is smooth, since this holds for every `s`, and with `s = k + 2` the Sobolev
  embedding (`TauCeti.Vortex.exists_norm_iteratedFDeriv_continuousRepField_apply_le`) and the
  Faà di Bruno bound for the coordinates bound its derivatives through order `k` by `(A N)ʲ`.

## Main results

* `exists_forall_eLpNorm_exp_mul_smul_iteratedDeriv_orthogonalRightInverse_le_of_isCompact`: the
  weighted `L²` estimate for the derivatives along a curve of divisors of the orthogonal right
  inverses.
* `exists_forall_eLpNorm_exp_mul_smul_iteratedDeriv_orthogonalKerProjection_le_of_isCompact`: the
  same for the orthogonal kernel projections.
* `exists_forall_eLpNorm_exp_mul_smul_iteratedDeriv_adjoint_orthogonalRightInverse_le_of_isCompact`:
  the same for the adjoints of the right inverses.
* `exists_forall_norm_exp_mul_smul_iteratedDeriv_orthogonalRightInverse_le_of_isCompact`: the
  weighted Sobolev estimate for the derivatives along a curve of divisors of the orthogonal right
  inverses.
* `exists_forall_norm_exp_mul_smul_iteratedDeriv_orthogonalKerProjection_le_of_isCompact`: the
  same for the orthogonal kernel projections.
* `exists_forall_norm_exp_mul_smul_iteratedDeriv_adjoint_orthogonalRightInverse_le_of_isCompact`:
  the same for the adjoints of the right inverses.

## References

* C. H. Taubes, *Gr ⇒ SW: from pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

open Complex MeasureTheory Filter TopologicalSpace ContinuousLinearMap BesselPotentialSpace
  TauCeti.Polynomial
open scoped ENNReal NNReal Topology ContDiff BesselPotentialSpace

namespace TauCeti.Vortex

local notation "μ⊤" => Measure.restrict (volume : Measure ℂ) ((⊤ : Opens ℂ) : Set ℂ)

variable {m : ℕ}

/-! ### The normalized vortices as inputs of the weighted estimates -/

/-- The normalized vortex `y_c` satisfies the hypotheses of the weighted estimates at a vortex:
it is a smooth vortex with bounded derivatives and the degree-`m` end framing, whose zero divisor
is the multiset of roots of `P_c`, all of norm at most `‖c‖ + 1`. -/
private theorem normalizedVortex_spec (hm : 0 < m) (c : Fin m → ℂ) :
    ContDiff ℝ ∞ (normalizedVortex c) ∧
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ normalizedVortex c z i) z‖ ≤ C) ∧
      (∀ z, equation (normalizedVortex c) z = 0) ∧
      Tendsto (fun z ↦ sectionValue (normalizedVortex c) z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹)
        (cocompact ℂ) (𝓝 1) ∧
      IsZeroMultiplicity (sectionValue (normalizedVortex c))
        (fun z ↦ (monicOfCoeff c).roots.count z) ∧
      ∀ b ∈ (monicOfCoeff c).roots, ‖b‖ ≤ ‖c‖ + 1 := by
  obtain ⟨hx, hsol, hframe, hD⟩ := gaugeTransform_polynomialGauge_polynomialVortex_spec hm c
  rw [← normalizedVortex_def] at hx hsol hframe hD
  exact ⟨hx, exists_bound_iteratedFDeriv_normalizedVortex hm c, hsol, hframe, hD, fun b hb ↦
    (norm_lt_of_isRoot_monicOfCoeff c (_root_.Polynomial.isRoot_of_mem_roots hb)).le⟩

/-- **The derivatives of the coefficient along a curve of divisors.** Over a compact window `S`
of divisors, there is a constant `A` such that, along every curve `σ` that is `Cⁿ` at `t₀` with
`σ t₀ ∈ S` and `‖σ⁽ʲ⁾(t₀)‖ ≤ Nʲ` for `1 ≤ j ≤ n`, the `L∞` classes of the normalized vortices
satisfy `‖(d/dt)ʲ [y_(σ t)]‖∞ ≤ (A N)ʲ` at `t₀` for `1 ≤ j ≤ n`. -/
private theorem exists_forall_nnnorm_iteratedDeriv_normalizedVortexLp_le (hm : 0 < m)
    {S : Set (Fin m → ℂ)} (hS : IsCompact S) (n : ℕ) :
    ∃ A : ℝ≥0, ∀ (σ : ℝ → Fin m → ℂ) (t₀ : ℝ), σ t₀ ∈ S → ContDiffAt ℝ n σ t₀ →
      ∀ N : ℝ≥0, (∀ j ∈ Finset.Icc 1 n, ‖iteratedDeriv j σ t₀‖₊ ≤ N ^ j) →
      ∀ j ∈ Finset.Icc 1 n,
        ‖iteratedDeriv j (fun t ↦ normalizedVortexLp hm (σ t)) t₀‖₊ ≤ (A * N) ^ j := by
  obtain ⟨A, hA₁, hA⟩ := hS.exists_norm_iteratedFDeriv_comp_le_mul_pow (E := ℝ) isOpen_univ
    (Set.subset_univ S)
    ((contDiff_normalizedVortexLp hm).of_le (m := n) (by exact_mod_cast le_top)).contDiffOn
  refine ⟨A.toNNReal, fun σ t₀ hσS hσ N hN j hj ↦ ?_⟩
  obtain ⟨hj₁, hjn⟩ := Finset.mem_Icc.1 hj
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_pow, NNReal.coe_mul,
    Real.coe_toNNReal _ (zero_le_one.trans hA₁), ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  refine hA σ t₀ hσS hσ N (fun i hi₁ hin ↦ ?_) j hj₁ hjn
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← coe_nnNorm, ← NNReal.coe_pow,
    NNReal.coe_le_coe]
  exact hN i (Finset.mem_Icc.2 ⟨hi₁, hin⟩)

/-- A compact window of divisor coordinates lies in a ball: `‖c‖ + 1 ≤ R₀` on it. -/
private theorem exists_radius_of_isCompact {S : Set (Fin m → ℂ)} (hS : IsCompact S) :
    ∃ R₀ : ℝ, ∀ c ∈ S, ‖c‖ + 1 ≤ R₀ := by
  obtain ⟨r, hr⟩ := hS.isBounded.exists_norm_le
  exact ⟨r + 1, fun c hc ↦ by linarith [hr c hc]⟩

/-! ### The parameter derivatives of the normalized vortices as fields -/

section Fields

variable {s : ℝ}

/-- Along a curve `σ` of divisors, `Cʲ` at `t₀`, `j ≥ 1`, the `j`-th derivative of `y_(σ t)` at
each point is the field of continuous representatives of the `j`-th derivative of the real
coordinates of `y_(σ t)` in `A_m^s`, `s > 1`. -/
private theorem iteratedDeriv_normalizedVortex_apply (hm : 0 < m) (hs : 1 < s) (h : 0 ≤ s)
    {σ : ℝ → Fin m → ℂ} {t₀ : ℝ} {j : ℕ} (hj : 1 ≤ j) (hσ : ContDiffAt ℝ j σ t₀) (z : ℂ) :
    iteratedDeriv j (fun t ↦ normalizedVortex (σ t) z) t₀ = continuousRepField
      (iteratedDeriv j (fun t ↦ normalizedVortexRealCoords hm h (σ t)) t₀) z := by
  set T := (BoundedContinuousFunction.evalCLM ℝ z).comp (continuousRepFieldBCF (h := h) hs)
  have hfun : (fun t ↦ normalizedVortex (σ t) z) =
      fun t ↦ referenceField default m z +
        (T ∘ fun t ↦ normalizedVortexRealCoords hm h (σ t)) t := by
    funext t
    simp [T, continuousRepFieldBCF_apply,
      normalizedVortex_eq_referenceField_add_continuousRepField hm hs h (σ t)]
  have hψ : ContDiffAt ℝ j (fun t ↦ normalizedVortexRealCoords hm h (σ t)) t₀ :=
    ((contDiff_normalizedVortexRealCoords hm h).of_le (by exact_mod_cast le_top)).contDiffAt.comp
      t₀ hσ
  rw [hfun, iteratedDeriv_const_add hj, T.iteratedDeriv_comp_left hψ le_rfl]
  simp [T, continuousRepFieldBCF_apply]

/-- Along a curve `σ` of divisors, `Cʲ` at `t₀`, `j ≥ 1`, the `j`-th derivative of the `L∞`
classes `[y_(σ t)]` at `t₀` is the class of the pointwise `j`-th derivative of `y_(σ t)`. -/
private theorem iteratedDeriv_normalizedVortexLp_ae_eq (hm : 0 < m) {σ : ℝ → Fin m → ℂ}
    {t₀ : ℝ} {j : ℕ} (hj : 1 ≤ j) (hσ : ContDiffAt ℝ j σ t₀) :
    iteratedDeriv j (fun t ↦ normalizedVortexLp hm (σ t)) t₀ =ᵐ[μ⊤]
      fun z ↦ iteratedDeriv j (fun t ↦ normalizedVortex (σ t) z) t₀ := by
  set T := (BoundedContinuousFunction.toLpTop μ⊤ ℝ).comp (continuousRepFieldBCF (h :=
    (zero_le_two : (0 : ℝ) ≤ 2)) one_lt_two)
  -- `[y_(σ t)]` is a constant plus `T` applied to the real coordinates of `y_(σ t)`.
  have hfun : (fun t ↦ normalizedVortexLp hm (σ t)) = fun t ↦
      (normalizedVortexLp hm (σ t₀) - T (normalizedVortexRealCoords hm zero_le_two (σ t₀))) +
        (T ∘ fun t ↦ normalizedVortexRealCoords hm zero_le_two (σ t)) t := by
    funext t
    rw [eq_add_of_sub_eq' (normalizedVortexLp_sub_normalizedVortexLp hm one_lt_two zero_le_two
      (σ t) (σ t₀))]
    simp only [T, Function.comp_apply, ContinuousLinearMap.comp_apply, map_sub]
    abel
  have hψ : ContDiffAt ℝ j (fun t ↦ normalizedVortexRealCoords hm zero_le_two (σ t)) t₀ :=
    ((contDiff_normalizedVortexRealCoords hm _).of_le (by exact_mod_cast le_top)).contDiffAt.comp
      t₀ hσ
  rw [hfun, iteratedDeriv_const_add hj, T.iteratedDeriv_comp_left hψ le_rfl]
  filter_upwards [BoundedContinuousFunction.coeFn_toLpTop μ⊤ (𝕜 := ℝ) (continuousRepFieldBCF
    one_lt_two (iteratedDeriv j (fun t ↦ normalizedVortexRealCoords hm zero_le_two (σ t)) t₀))]
    with z hz
  rw [ContinuousLinearMap.comp_apply, hz, continuousRepFieldBCF_apply,
    iteratedDeriv_normalizedVortex_apply hm one_lt_two zero_le_two hj hσ]

/-- Along a curve `σ` of divisors, `Cʲ` at `t₀`, `j ≥ 1`, the pointwise `j`-th derivative of
`y_(σ t)` at `t₀` is a smooth field. -/
private theorem contDiff_iteratedDeriv_normalizedVortex (hm : 0 < m) {σ : ℝ → Fin m → ℂ}
    {t₀ : ℝ} {j : ℕ} (hj : 1 ≤ j) (hσ : ContDiffAt ℝ j σ t₀) :
    ContDiff ℝ ∞ fun z ↦ iteratedDeriv j (fun t ↦ normalizedVortex (σ t) z) t₀ := by
  -- In `A_m^(k+2)` the derivative is the field of continuous representatives of `H^(k+2)`
  -- coordinates, which is `Cᵏ`.
  refine contDiff_infty.2 fun k ↦ ?_
  have hs : (1 : ℝ) < k + 2 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h : (0 : ℝ) ≤ k + 2 := by positivity
  rw [funext (iteratedDeriv_normalizedVortex_apply hm hs h hj hσ)]
  exact contDiff_continuousRepField (by linarith) _

/-- **Uniform derivative bounds over a window.** Over a compact window `S` of divisors, the
derivatives of order at most `k` of the coordinates of the normalized vortices `y_c`, `c ∈ S`, are
bounded by one constant. -/
private theorem exists_forall_norm_iteratedFDeriv_normalizedVortex_apply_le (hm : 0 < m)
    {S : Set (Fin m → ℂ)} (hS : IsCompact S) (k : ℕ) :
    ∃ B, ∀ c ∈ S, ∀ i, ∀ l ≤ k, ∀ z,
      ‖iteratedFDeriv ℝ l (fun z ↦ normalizedVortex c z i) z‖ ≤ B := by
  have hs : (k : ℝ) + 1 < k + 2 := by linarith
  have h : (0 : ℝ) ≤ k + 2 := by positivity
  obtain ⟨C, hC₀, hC⟩ := exists_norm_iteratedFDeriv_continuousRepField_apply_le hs (h := h)
  obtain ⟨R, hR⟩ := (hS.image (contDiff_normalizedVortexRealCoords hm h).continuous).isBounded
    |>.exists_norm_le
  have href (i : Fin 4) : ∃ D, ∀ l ≤ k, ∀ z,
      ‖iteratedFDeriv ℝ l (fun z ↦ referenceField default m z i) z‖ ≤ D :=
    exists_bound_iteratedFDeriv_of_forall_exists_bound k fun l _ ↦
      exists_norm_iteratedFDeriv_referenceField_apply_le default m i l
  choose D hD using href
  refine ⟨∑ i, |D i| + C * R, fun c hc i l hl z ↦ ?_⟩
  have hsplit : (fun z ↦ normalizedVortex c z i) =
      (fun z ↦ referenceField default m z i) + fun z ↦ continuousRepField
        (normalizedVortexRealCoords hm h c) z i := by
    funext z
    simp [normalizedVortex_eq_referenceField_add_continuousRepField hm (by linarith) h c]
  have hl' : (l : WithTop ℕ∞) ≤ k := by exact_mod_cast hl
  rw [hsplit, iteratedFDeriv_add_apply
    (((contDiff_euclidean.1 (contDiff_referenceField default m) i).of_le
      (by exact_mod_cast le_top)).contDiffAt)
    ((contDiff_euclidean.1 (contDiff_continuousRepField (n := k) (by linarith)
      (normalizedVortexRealCoords hm h c)) i).of_le hl').contDiffAt]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (hD i l hl z).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i ↦ |D i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)))
  · exact (hC _ i l hl z).trans (mul_le_mul_of_nonneg_left (hR _ ⟨c, hc, rfl⟩) hC₀)

/-- **The parameter derivatives along a curve of divisors as fields.** Over a compact window `S`
of divisors, there is `A ≥ 0` such that, along every curve `σ` that is `Cⁿ` at `t₀` with
`σ t₀ ∈ S` and `‖σ⁽ʲ⁾(t₀)‖ ≤ Nʲ` for `1 ≤ j ≤ n`, the derivatives of order at most `k` of the
coordinates of the pointwise `j`-th derivative of `y_(σ t)` at `t₀`, `1 ≤ j ≤ n`, are bounded by
`(A N)ʲ`. -/
private theorem exists_forall_norm_iteratedFDeriv_iteratedDeriv_normalizedVortex_apply_le
    (hm : 0 < m) {S : Set (Fin m → ℂ)} (hS : IsCompact S) (k n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (σ : ℝ → Fin m → ℂ) (t₀ : ℝ), σ t₀ ∈ S → ContDiffAt ℝ n σ t₀ →
      ∀ N : ℝ, (∀ j ∈ Finset.Icc 1 n, ‖iteratedDeriv j σ t₀‖ ≤ N ^ j) →
      ∀ j ∈ Finset.Icc 1 n, ∀ i, ∀ l ≤ k, ∀ z, ‖iteratedFDeriv ℝ l
        (fun z ↦ iteratedDeriv j (fun t ↦ normalizedVortex (σ t) z) t₀ i) z‖ ≤ (A * N) ^ j := by
  have hs : (k : ℝ) + 1 < k + 2 := by linarith
  have h : (0 : ℝ) ≤ k + 2 := by positivity
  obtain ⟨C, -, hC⟩ := exists_norm_iteratedFDeriv_continuousRepField_apply_le hs (h := h)
  obtain ⟨A, hA₁, hA⟩ := hS.exists_norm_iteratedFDeriv_comp_le_mul_pow (E := ℝ) isOpen_univ
    (Set.subset_univ S)
    ((contDiff_normalizedVortexRealCoords hm h).of_le (m := n)
      (by exact_mod_cast le_top)).contDiffOn
  refine ⟨max 1 C * A, by positivity, fun σ t₀ hσS hσ N hN j hj i l hl z ↦ ?_⟩
  obtain ⟨hj₁, hjn⟩ := Finset.mem_Icc.1 hj
  have hσj : ContDiffAt ℝ j σ t₀ := hσ.of_le (by exact_mod_cast hjn)
  -- The derivative is the field of the `j`-th derivative `w` of the coordinates in `A_m^(k+2)`.
  have hw : ‖iteratedDeriv j (fun t ↦ normalizedVortexRealCoords hm h (σ t)) t₀‖ ≤ (A * N) ^ j := by
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    refine hA σ t₀ hσS hσ N (fun i hi₁ hin ↦ ?_) j hj₁ hjn
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hN i (Finset.mem_Icc.2 ⟨hi₁, hin⟩)
  simp only [iteratedDeriv_normalizedVortex_apply hm (by linarith) h hj₁ hσj]
  calc _ ≤ C * ‖iteratedDeriv j (fun t ↦ normalizedVortexRealCoords hm h (σ t)) t₀‖ :=
        hC _ i l hl z
    _ ≤ max 1 C ^ j * (A * N) ^ j := by
        gcongr
        exact (le_max_right 1 C).trans (le_self_pow₀ (le_max_left 1 C) (by omega))
    _ = (max 1 C * A * N) ^ j := by ring

/-- Along a curve `σ` of divisors, `Cⁿ` at `t₀`, the pointwise derivatives of orders `1, …, n` of
`y_(σ t)` at `t₀` are smooth fields representing the derivatives of the `L∞` classes. -/
private theorem iteratedDeriv_normalizedVortex_spec (hm : 0 < m) {σ : ℝ → Fin m → ℂ} {t₀ : ℝ}
    {n : ℕ} (hσ : ContDiffAt ℝ n σ t₀) :
    (∀ j ∈ Finset.Icc 1 n, iteratedDeriv j (fun t ↦ normalizedVortexLp hm (σ t)) t₀ =ᵐ[μ⊤]
      fun z ↦ iteratedDeriv j (fun t ↦ normalizedVortex (σ t) z) t₀) ∧
    ∀ j ∈ Finset.Icc 1 n,
      ContDiff ℝ ∞ fun z ↦ iteratedDeriv j (fun t ↦ normalizedVortex (σ t) z) t₀ :=
  ⟨fun j hj ↦ iteratedDeriv_normalizedVortexLp_ae_eq hm (Finset.mem_Icc.1 hj).1
      (hσ.of_le (by exact_mod_cast (Finset.mem_Icc.1 hj).2)),
    fun j hj ↦ contDiff_iteratedDeriv_normalizedVortex hm (Finset.mem_Icc.1 hj).1
      (hσ.of_le (by exact_mod_cast (Finset.mem_Icc.1 hj).2))⟩

end Fields

/-! ### The weighted `L²` estimates -/

/-- **The weighted estimate for the derivatives of the orthogonal right inverses along a curve of
divisors.** For `m ≥ 1`, a compact window `S ⊆ ℂᵐ` of divisors, a rate `|c| < 1/2` and an order
`n` there is a constant `K` with the following property, where `ρ(z) = √(1 + |z|²)`. Let `σ` be a
curve in `ℂᵐ`, `Cⁿ` at `t₀`, with `σ t₀ ∈ S` and `‖σ⁽ʲ⁾(t₀)‖ ≤ Nʲ` for `1 ≤ j ≤ n`, and let
`Q t` be the right inverse of the realization `L_(σ t)` at the normalized vortex `y_(σ t)` with
values `L²`-orthogonal to its kernel. Then the `n`-th derivative `Qₙ` of `Q` at `t₀` satisfies

`‖exp(c ρ) Qₙ f‖₂ ≤ K Nⁿ ‖exp(c ρ) f‖₂`

for every `f ∈ L²`, where either side may be infinite. -/
theorem exists_forall_eLpNorm_exp_mul_smul_iteratedDeriv_orthogonalRightInverse_le_of_isCompact
    (hm : 0 < m) {S : Set (Fin m → ℂ)} (hS : IsCompact S) {c : ℝ} (hc : |c| < 1 / 2) (n : ℕ) :
    ∃ K : ℝ≥0, ∀ (σ : ℝ → Fin m → ℂ) (t₀ : ℝ), σ t₀ ∈ S → ContDiffAt ℝ n σ t₀ →
      ∀ N : ℝ≥0, (∀ j ∈ Finset.Icc 1 n, ‖iteratedDeriv j σ t₀‖₊ ≤ N ^ j) →
      ∀ f : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤,
        eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues
          (iteratedDeriv n (fun t ↦ orthogonalRightInverse sobolevFieldValues
            (sobolevGaugeFixedOperator (normalizedVortexLp hm (σ t)))) t₀ f) z) 2 volume ≤
          K * N ^ n * eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • f z) 2 volume := by
  obtain ⟨R₀, hR₀⟩ := exists_radius_of_isCompact hS
  obtain ⟨K, hK⟩ := exists_forall_eLpNorm_exp_mul_smul_iteratedDeriv_orthogonalRightInverse_le
    m R₀ hc n
  obtain ⟨A, hA⟩ := exists_forall_nnnorm_iteratedDeriv_normalizedVortexLp_le hm hS n
  refine ⟨K * A ^ n, fun σ t₀ hσS hσ N hN f ↦ ?_⟩
  obtain ⟨hx, hbound, hsol, hframe, hD, hD₀⟩ := normalizedVortex_spec hm (σ t₀)
  have h := hK _ _ hx hbound hsol hframe hD (fun b hb ↦ (hD₀ b hb).trans (hR₀ _ hσS))
    (fun t ↦ normalizedVortexLp hm (σ t)) t₀ (normalizedVortexLp_ae_eq hm (σ t₀))
    (((contDiff_normalizedVortexLp hm).of_le (by exact_mod_cast le_top)).contDiffAt.comp t₀ hσ)
    (A * N) (hA σ t₀ hσS hσ N hN) f
  refine h.trans_eq ?_
  push_cast
  ring

/-- **The weighted estimate for the derivatives of the orthogonal kernel projections along a curve
of divisors.** For `m ≥ 1`, a compact window `S ⊆ ℂᵐ` of divisors, a rate `|c| < 1/2` and an order
`n` there is a constant `K` with the following property, where `ρ(z) = √(1 + |z|²)`. Let `σ` be a
curve in `ℂᵐ`, `Cⁿ` at `t₀`, with `σ t₀ ∈ S` and `‖σ⁽ʲ⁾(t₀)‖ ≤ Nʲ` for `1 ≤ j ≤ n`, and let
`π t` be the projection of `H¹(ℂ)⁴` onto the kernel of the realization `L_(σ t)` at the
normalized vortex `y_(σ t)` along its `L²`-orthogonal complement. Then the `n`-th derivative `πₙ`
of `π` at `t₀` satisfies

`‖exp(c ρ) πₙ e‖₂ ≤ K Nⁿ ‖exp(c ρ) e‖₂`

for every `e ∈ H¹(ℂ)⁴`, where either side may be infinite. -/
theorem exists_forall_eLpNorm_exp_mul_smul_iteratedDeriv_orthogonalKerProjection_le_of_isCompact
    (hm : 0 < m) {S : Set (Fin m → ℂ)} (hS : IsCompact S) {c : ℝ} (hc : |c| < 1 / 2) (n : ℕ) :
    ∃ K : ℝ≥0, ∀ (σ : ℝ → Fin m → ℂ) (t₀ : ℝ), σ t₀ ∈ S → ContDiffAt ℝ n σ t₀ →
      ∀ N : ℝ≥0, (∀ j ∈ Finset.Icc 1 n, ‖iteratedDeriv j σ t₀‖₊ ≤ N ^ j) →
      ∀ e : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2,
        eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues
          (iteratedDeriv n (fun t ↦ orthogonalKerProjection sobolevFieldValues
            (sobolevGaugeFixedOperator (normalizedVortexLp hm (σ t)))) t₀ e) z) 2 volume ≤
          K * N ^ n * eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues e z) 2
            volume := by
  obtain ⟨R₀, hR₀⟩ := exists_radius_of_isCompact hS
  obtain ⟨K, hK⟩ := exists_forall_eLpNorm_exp_mul_smul_iteratedDeriv_orthogonalKerProjection_le
    m R₀ hc n
  obtain ⟨A, hA⟩ := exists_forall_nnnorm_iteratedDeriv_normalizedVortexLp_le hm hS n
  refine ⟨K * A ^ n, fun σ t₀ hσS hσ N hN e ↦ ?_⟩
  obtain ⟨hx, hbound, hsol, hframe, hD, hD₀⟩ := normalizedVortex_spec hm (σ t₀)
  have h := hK _ _ hx hbound hsol hframe hD (fun b hb ↦ (hD₀ b hb).trans (hR₀ _ hσS))
    (fun t ↦ normalizedVortexLp hm (σ t)) t₀ (normalizedVortexLp_ae_eq hm (σ t₀))
    (((contDiff_normalizedVortexLp hm).of_le (by exact_mod_cast le_top)).contDiffAt.comp t₀ hσ)
    (A * N) (hA σ t₀ hσS hσ N hN) e
  refine h.trans_eq ?_
  push_cast
  ring

/-- **The weighted estimate for the derivatives of the adjoint right inverses along a curve of
divisors.** For `m ≥ 1`, a compact window `S ⊆ ℂᵐ` of divisors, a rate `|c| < 1/2` and an order
`n` there is a constant `K` with the following property, where `ρ(z) = √(1 + |z|²)`. Let `σ` be a
curve in `ℂᵐ`, `Cⁿ` at `t₀`, with `σ t₀ ∈ S` and `‖σ⁽ʲ⁾(t₀)‖ ≤ Nʲ` for `1 ≤ j ≤ n`, and let
`Q t† : L²(ℂ; ℝ⁴) → L²(ℂ; ℝ⁴)` be the Hilbert space adjoint of the right inverse of the
realization `L_(σ t)` at the normalized vortex `y_(σ t)` with values `L²`-orthogonal to its
kernel, read through the values of the fields. Then the `n`-th derivative `(Q†)ₙ` of `Q†` at `t₀`
satisfies

`‖exp(c ρ) (Q†)ₙ g‖₂ ≤ K Nⁿ ‖exp(c ρ) g‖₂`

for every `g ∈ L²`, where either side may be infinite. -/
theorem
    exists_forall_eLpNorm_exp_mul_smul_iteratedDeriv_adjoint_orthogonalRightInverse_le_of_isCompact
    (hm : 0 < m) {S : Set (Fin m → ℂ)} (hS : IsCompact S) {c : ℝ} (hc : |c| < 1 / 2) (n : ℕ) :
    ∃ K : ℝ≥0, ∀ (σ : ℝ → Fin m → ℂ) (t₀ : ℝ), σ t₀ ∈ S → ContDiffAt ℝ n σ t₀ →
      ∀ N : ℝ≥0, (∀ j ∈ Finset.Icc 1 n, ‖iteratedDeriv j σ t₀‖₊ ≤ N ^ j) →
      ∀ g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤,
        eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) •
          iteratedDeriv n (fun t ↦ ContinuousLinearMap.adjoint (sobolevFieldValues ∘L
            orthogonalRightInverse sobolevFieldValues
              (sobolevGaugeFixedOperator (normalizedVortexLp hm (σ t))))) t₀ g z) 2 volume ≤
          K * N ^ n * eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • g z) 2 volume := by
  obtain ⟨R₀, hR₀⟩ := exists_radius_of_isCompact hS
  obtain ⟨K, hK⟩ :=
    exists_forall_eLpNorm_exp_mul_smul_iteratedDeriv_adjoint_orthogonalRightInverse_le m R₀ hc n
  obtain ⟨A, hA⟩ := exists_forall_nnnorm_iteratedDeriv_normalizedVortexLp_le hm hS n
  refine ⟨K * A ^ n, fun σ t₀ hσS hσ N hN g ↦ ?_⟩
  obtain ⟨hx, hbound, hsol, hframe, hD, hD₀⟩ := normalizedVortex_spec hm (σ t₀)
  have h := hK _ _ hx hbound hsol hframe hD (fun b hb ↦ (hD₀ b hb).trans (hR₀ _ hσS))
    (fun t ↦ normalizedVortexLp hm (σ t)) t₀ (normalizedVortexLp_ae_eq hm (σ t₀))
    (((contDiff_normalizedVortexLp hm).of_le (by exact_mod_cast le_top)).contDiffAt.comp t₀ hσ)
    (A * N) (hA σ t₀ hσS hσ N hN) g
  refine h.trans_eq ?_
  push_cast
  ring

/-! ### The weighted Sobolev estimates -/

/-- **The weighted Sobolev estimate for the derivatives of the orthogonal right inverses along a
curve of divisors.** For `m ≥ 1`, a compact window `S ⊆ ℂᵐ` of divisors, a rate `|c| < 1/2` and
orders `k` and `n` there is a constant `K` with the following property, where
`ρ(z) = √(1 + |z|²)`. Let `σ` be a curve in `ℂᵐ`, `Cⁿ` at `t₀`, with `σ t₀ ∈ S` and
`‖σ⁽ʲ⁾(t₀)‖ ≤ Nʲ` for `1 ≤ j ≤ n`, and let `Q t` be the right inverse of the realization `L_(σ t)`
at the normalized vortex `y_(σ t)` with values `L²`-orthogonal to its kernel. If the coordinates
of `exp(c ρ) f` are given by `w : Fin 4 → H^k(ℂ)`, then those of `exp(c ρ) Qₙ f`, for the `n`-th
derivative `Qₙ` of `Q` at `t₀`, are given by some `u : Fin 4 → H^(k+1)(ℂ)` with
`‖u‖ ≤ K Nⁿ ‖w‖`. That is,

`‖exp(c ρ) Qₙ f‖_(H^(k+1)) ≤ K Nⁿ ‖exp(c ρ) f‖_(H^k)`. -/
theorem exists_forall_norm_exp_mul_smul_iteratedDeriv_orthogonalRightInverse_le_of_isCompact
    (hm : 0 < m) {S : Set (Fin m → ℂ)} (hS : IsCompact S) {c : ℝ} (hc : |c| < 1 / 2) (k n : ℕ) :
    ∃ K ≥ 0, ∀ (σ : ℝ → Fin m → ℂ) (t₀ : ℝ), σ t₀ ∈ S → ContDiffAt ℝ n σ t₀ →
      ∀ N : ℝ, (∀ j ∈ Finset.Icc 1 n, ‖iteratedDeriv j σ t₀‖ ≤ N ^ j) →
      ∀ (f : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (w : Fin 4 → H^{(k : ℝ)}(ℂ)),
      (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (w i)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * √(1 + ‖z‖ ^ 2)) • f z) i : ℂ)) →
      ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues
            (iteratedDeriv n (fun t ↦ orthogonalRightInverse sobolevFieldValues
              (sobolevGaugeFixedOperator (normalizedVortexLp hm (σ t)))) t₀ f) z) i : ℂ)) ∧
        ‖u‖ ≤ K * N ^ n * ‖w‖ := by
  obtain ⟨R₀, hR₀⟩ := exists_radius_of_isCompact hS
  obtain ⟨B, hB⟩ := exists_forall_norm_iteratedFDeriv_normalizedVortex_apply_le hm hS k
  obtain ⟨K, hK₀, hK⟩ :=
    exists_forall_norm_exp_mul_smul_iteratedDeriv_orthogonalRightInverse_le m R₀ B hc k n
  obtain ⟨A, hA₀, hA⟩ :=
    exists_forall_norm_iteratedFDeriv_iteratedDeriv_normalizedVortex_apply_le hm hS k n
  refine ⟨K * A ^ n, by positivity, fun σ t₀ hσS hσ N hN f w hw ↦ ?_⟩
  obtain ⟨hx, hbound, hsol, hframe, hD, hD₀⟩ := normalizedVortex_spec hm (σ t₀)
  obtain ⟨hβ, hβs⟩ := iteratedDeriv_normalizedVortex_spec hm hσ
  obtain ⟨u, hu, hnorm⟩ := hK _ _ hx hbound (hB _ hσS) hsol hframe hD
    (fun b hb ↦ (hD₀ b hb).trans (hR₀ _ hσS)) (fun t ↦ normalizedVortexLp hm (σ t)) t₀
    (normalizedVortexLp_ae_eq hm (σ t₀))
    (((contDiff_normalizedVortexLp hm).of_le (by exact_mod_cast le_top)).contDiffAt.comp t₀ hσ)
    (fun j z ↦ iteratedDeriv j (fun t ↦ normalizedVortex (σ t) z) t₀) (A * N) hβ hβs
    (hA σ t₀ hσS hσ N hN) f w hw
  exact ⟨u, hu, hnorm.trans_eq (by ring)⟩

/-- **The weighted Sobolev estimate for the derivatives of the orthogonal kernel projections along
a curve of divisors.** For `m ≥ 1`, a compact window `S ⊆ ℂᵐ` of divisors, a rate `|c| < 1/2` and
orders `k` and `n` there is a constant `K` with the following property, where
`ρ(z) = √(1 + |z|²)`. Let `σ` be a curve in `ℂᵐ`, `Cⁿ` at `t₀`, with `σ t₀ ∈ S` and
`‖σ⁽ʲ⁾(t₀)‖ ≤ Nʲ` for `1 ≤ j ≤ n`, and let `π t` be the projection of `H¹(ℂ)⁴` onto the kernel of
the realization `L_(σ t)` at the normalized vortex `y_(σ t)` along its `L²`-orthogonal
complement. If `exp(c ρ) e` is square integrable, then the coordinates of `exp(c ρ) πₙ e`, for the
`n`-th derivative `πₙ` of `π` at `t₀`, are given by some `u : Fin 4 → H^(k+1)(ℂ)` with
`‖u‖ ≤ K Nⁿ ‖exp(c ρ) e‖₂`. That is,

`‖exp(c ρ) πₙ e‖_(H^(k+1)) ≤ K Nⁿ ‖exp(c ρ) e‖₂`. -/
theorem exists_forall_norm_exp_mul_smul_iteratedDeriv_orthogonalKerProjection_le_of_isCompact
    (hm : 0 < m) {S : Set (Fin m → ℂ)} (hS : IsCompact S) {c : ℝ} (hc : |c| < 1 / 2) (k n : ℕ) :
    ∃ K ≥ 0, ∀ (σ : ℝ → Fin m → ℂ) (t₀ : ℝ), σ t₀ ∈ S → ContDiffAt ℝ n σ t₀ →
      ∀ N : ℝ, (∀ j ∈ Finset.Icc 1 n, ‖iteratedDeriv j σ t₀‖ ≤ N ^ j) →
      ∀ e : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2,
      MemLp (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues e z) 2 volume →
      ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues
            (iteratedDeriv n (fun t ↦ orthogonalKerProjection sobolevFieldValues
              (sobolevGaugeFixedOperator (normalizedVortexLp hm (σ t)))) t₀ e) z) i : ℂ)) ∧
        ‖u‖ ≤ K * N ^ n * (eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) •
          sobolevFieldValues e z) 2 volume).toReal := by
  obtain ⟨R₀, hR₀⟩ := exists_radius_of_isCompact hS
  obtain ⟨B, hB⟩ := exists_forall_norm_iteratedFDeriv_normalizedVortex_apply_le hm hS k
  obtain ⟨K, hK₀, hK⟩ :=
    exists_forall_norm_exp_mul_smul_iteratedDeriv_orthogonalKerProjection_le m R₀ B hc k n
  obtain ⟨A, hA₀, hA⟩ :=
    exists_forall_norm_iteratedFDeriv_iteratedDeriv_normalizedVortex_apply_le hm hS k n
  refine ⟨K * A ^ n, by positivity, fun σ t₀ hσS hσ N hN e he ↦ ?_⟩
  obtain ⟨hx, hbound, hsol, hframe, hD, hD₀⟩ := normalizedVortex_spec hm (σ t₀)
  obtain ⟨hβ, hβs⟩ := iteratedDeriv_normalizedVortex_spec hm hσ
  obtain ⟨u, hu, hnorm⟩ := hK _ _ hx hbound (hB _ hσS) hsol hframe hD
    (fun b hb ↦ (hD₀ b hb).trans (hR₀ _ hσS)) (fun t ↦ normalizedVortexLp hm (σ t)) t₀
    (normalizedVortexLp_ae_eq hm (σ t₀))
    (((contDiff_normalizedVortexLp hm).of_le (by exact_mod_cast le_top)).contDiffAt.comp t₀ hσ)
    (fun j z ↦ iteratedDeriv j (fun t ↦ normalizedVortex (σ t) z) t₀) (A * N) hβ hβs
    (hA σ t₀ hσS hσ N hN) e he
  exact ⟨u, hu, hnorm.trans_eq (by ring)⟩

/-- **The weighted Sobolev estimate for the derivatives of the adjoint right inverses along a
curve of divisors.** For `m ≥ 1`, a compact window `S ⊆ ℂᵐ` of divisors, a rate `|c| < 1/2` and
orders `k` and `n` there is a constant `K` with the following property, where
`ρ(z) = √(1 + |z|²)`. Let `σ` be a curve in `ℂᵐ`, `Cⁿ` at `t₀`, with `σ t₀ ∈ S` and
`‖σ⁽ʲ⁾(t₀)‖ ≤ Nʲ` for `1 ≤ j ≤ n`, and let `Q t†` be the Hilbert space adjoint of the right
inverse of the realization `L_(σ t)` at the normalized vortex `y_(σ t)` with values
`L²`-orthogonal to its kernel, read through the values of the fields. If the coordinates of
`exp(c ρ) g` are given by `w : Fin 4 → H^k(ℂ)`, then those of `exp(c ρ) (Q†)ₙ g`, for the `n`-th
derivative `(Q†)ₙ` of `Q†` at `t₀`, are given by some `u : Fin 4 → H^(k+1)(ℂ)` with
`‖u‖ ≤ K Nⁿ ‖w‖`. That is,

`‖exp(c ρ) (Q†)ₙ g‖_(H^(k+1)) ≤ K Nⁿ ‖exp(c ρ) g‖_(H^k)`. -/
theorem
    exists_forall_norm_exp_mul_smul_iteratedDeriv_adjoint_orthogonalRightInverse_le_of_isCompact
    (hm : 0 < m) {S : Set (Fin m → ℂ)} (hS : IsCompact S) {c : ℝ} (hc : |c| < 1 / 2) (k n : ℕ) :
    ∃ K ≥ 0, ∀ (σ : ℝ → Fin m → ℂ) (t₀ : ℝ), σ t₀ ∈ S → ContDiffAt ℝ n σ t₀ →
      ∀ N : ℝ, (∀ j ∈ Finset.Icc 1 n, ‖iteratedDeriv j σ t₀‖ ≤ N ^ j) →
      ∀ (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (w : Fin 4 → H^{(k : ℝ)}(ℂ)),
      (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (w i)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * √(1 + ‖z‖ ^ 2)) • g z) i : ℂ)) →
      ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * √(1 + ‖z‖ ^ 2)) •
            iteratedDeriv n (fun t ↦ ContinuousLinearMap.adjoint (sobolevFieldValues ∘L
              orthogonalRightInverse sobolevFieldValues
                (sobolevGaugeFixedOperator (normalizedVortexLp hm (σ t))))) t₀ g z) i : ℂ)) ∧
        ‖u‖ ≤ K * N ^ n * ‖w‖ := by
  obtain ⟨R₀, hR₀⟩ := exists_radius_of_isCompact hS
  obtain ⟨B, hB⟩ := exists_forall_norm_iteratedFDeriv_normalizedVortex_apply_le hm hS k
  obtain ⟨K, hK₀, hK⟩ :=
    exists_forall_norm_exp_mul_smul_iteratedDeriv_adjoint_orthogonalRightInverse_le m R₀ B hc k n
  obtain ⟨A, hA₀, hA⟩ :=
    exists_forall_norm_iteratedFDeriv_iteratedDeriv_normalizedVortex_apply_le hm hS k n
  refine ⟨K * A ^ n, by positivity, fun σ t₀ hσS hσ N hN g w hw ↦ ?_⟩
  obtain ⟨hx, hbound, hsol, hframe, hD, hD₀⟩ := normalizedVortex_spec hm (σ t₀)
  obtain ⟨hβ, hβs⟩ := iteratedDeriv_normalizedVortex_spec hm hσ
  obtain ⟨u, hu, hnorm⟩ := hK _ _ hx hbound (hB _ hσS) hsol hframe hD
    (fun b hb ↦ (hD₀ b hb).trans (hR₀ _ hσS)) (fun t ↦ normalizedVortexLp hm (σ t)) t₀
    (normalizedVortexLp_ae_eq hm (σ t₀))
    (((contDiff_normalizedVortexLp hm).of_le (by exact_mod_cast le_top)).contDiffAt.comp t₀ hσ)
    (fun j z ↦ iteratedDeriv j (fun t ↦ normalizedVortex (σ t) z) t₀) (A * N) hβ hβs
    (hA σ t₀ hσS hσ N hN) g w hw
  exact ⟨u, hu, hnorm.trans_eq (by ring)⟩

end TauCeti.Vortex
