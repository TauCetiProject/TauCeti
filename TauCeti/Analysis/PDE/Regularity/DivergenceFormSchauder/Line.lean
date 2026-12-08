/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.IntervalDomain
public import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Interval
public import TauCeti.MeasureTheory.Function.PreciseRepresentative
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# The scaled divergence-form Schauder estimate on the line

Let `u ∈ H¹(Ω)` be a weak solution of `-(a u')' = f - G'` in an open set `Ω` of the Euclidean line
`EuclideanSpace ℝ (Fin 1)`, that is `∫_Ω ⟨a ∇u, ∇φ⟩ = ∫_Ω ⟨G, ∇φ⟩ + ∫_Ω f φ` for every test
function `φ`, and let `B(x₀, 2r) ⊆ Ω`. Suppose that `a` is uniformly elliptic with constants `λ`,
`Λ` on `B(x₀, 2r)`, that `a` and `G` are `α`-Hölder there with constants `K_a` and `K_G`, where
`r^α K_a ≤ M`, that `f ∈ L^q(B(x₀, 2r))` with `1 ≤ q ≤ ∞`, and that `|u| ≤ M_u` almost everywhere
on `B(x₀, 2r)`. For every `β ≤ α` with `β ≤ 1 - 1/q` this file proves the interior `C^{1,β}`
estimate on `B(x₀, r)` in its scaled form,

`r^{1+β} [∇u]_{β; B(x₀, r)} + r ‖∇u‖_{∞; B(x₀, r)}`
`  ≤ C (M_u + r^{2-1/q} ‖f‖_{L^q(B(x₀, 2r))} + r^{1+α} K_G)`,

for the precise representative of `∇u`, with `C` depending only on `α`, `λ`, `Λ` and `M`. This
is the case `n = 1` of the divergence-form Schauder estimate with a datum in `L^q` for `q > n`.
The estimate in every dimension,
`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le_of_ae_abs_le`
in `TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Scaled`, assumes `q ≥ 2`, which leaves
out exactly the range `1 < q < 2` on the line; this file covers every `q ≥ 1`.

## The argument

The weak equation on `Ω`, tested against `x ↦ ψ (x 0)` for test functions `ψ` on a real interval
`(c, d)` whose image lies in `Ω`, is the distributional equation `-(a u')' = f + F'` on `(c, d)`
for the transfer of `u` along the isometry `TauCeti.PDE.lineEquiv`, with `F = -G 0`
(`TauCeti.PDE.setIntegral_mul_gradient_mul_deriv_eq_of_energyFormH1_eq`). On the interval
`[x₀ - 3r/2, x₀ + 3r/2]` of length `3r` the divergence-form Schauder estimate on an interval
(`TauCeti.PDE.exists_contDiff_eq_intervalRepresentativeL_and_holderOnWith_deriv`) gives a `C¹`
function `w` agreeing with the continuous representative of `u`, with
`(3r)^{1+β} [w']_β + 3r sup |w'|` bounded by the endpoint values of `u`, which are at most `M_u`,
and the data. The weak gradient of `u` is `w'` along the line, so its precise representative is
`w'` at every point of `B(x₀, 3r/2)`.

## Main declarations

All in the `TauCeti.PDE` namespace.

* `setIntegral_mul_gradient_mul_deriv_eq_of_energyFormH1_eq`: a weak solution on an open set of
  the line solves the distributional equation on every interval inside it.
* `exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le_of_ae_abs_le_of_one_le`:
  the scaled interior `C^{1,β}` estimate on the line, for data in `L^q` with `q ≥ 1`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 8.32 (the interior `C^{1,α}` estimate with `sup |u|` on the right-hand side).
* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, 2nd ed., Chapter 5 (data in `L^q` and the exponent
  `1 - n / q`).
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Metric Set TopologicalSpace TauCeti.MeasureTheory
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal

namespace TauCeti.PDE

/-- **Weak solutions on the line solve the interval equation.** Let `u ∈ H¹(Ω)` solve
`-(a u')' = f - G'` weakly in an open set `Ω` of the Euclidean line, that is
`∫_Ω ⟨a ∇u, ∇φ⟩ = ∫_Ω ⟨G, ∇φ⟩ + ∫_Ω f φ` for every test function `φ` on `Ω`, and let the interval
domain `(c, d)` lie in `Ω`. Then the transfer `U` of the restriction of `u` to the real interval
`(c, d)` (`TauCeti.PDE.intervalDomainEquivL`) satisfies, for every test function `ψ` on `(c, d)`,

`∫_c^d a U' ψ' = ∫_c^d f ψ + ∫_c^d G ψ'`,

with the coefficients read along `TauCeti.PDE.lineEquiv`. No integrability of `a`, `f` or `G`
enters: the test function `x ↦ ψ (x 0)` on `Ω` is supported in `(c, d)`. -/
theorem setIntegral_mul_gradient_mul_deriv_eq_of_energyFormH1_eq
    {Omega : Opens (EuclideanSpace ℝ (Fin 1))} {c d : ℝ} (hI : intervalDomain c d ≤ Omega)
    {a : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ}
    {G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)} {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    {u : W1p volume Omega 2}
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
      (∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ) + ∫ x in Omega, f x * φ x)
    (ψ : 𝓓(⟨Ioo c d, isOpen_Ioo⟩, ℝ)) :
    ∫ t in Ioo c d, a (lineEquiv t) 0 0 *
        W1p.gradient (intervalDomainEquivL c d 2 (W1p.restrictL hI u)) t * deriv ψ t =
      (∫ t in Ioo c d, f (lineEquiv t) * ψ t) + ∫ t in Ioo c d, G (lineEquiv t) 0 * deriv ψ t := by
  have hpre : lineEquiv.symm ⁻¹' ((⟨Ioo c d, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ) ⊆ Omega := by
    rw [Opens.coe_mk, ← coe_intervalDomain_eq_preimage]
    exact hI
  set φ : 𝓓(Omega, ℝ) := ψ.compOfIsProperMap lineEquiv.symm.contDiff.contDiffOn
    lineEquiv.symm.toHomeomorph.isProperMap hpre
  have hφ : (φ : EuclideanSpace ℝ (Fin 1) → ℝ) = ψ ∘ lineEquiv.symm :=
    TestFunction.compOfIsProperMap_apply _ _ _ _
  have hsupp : tsupport (φ : EuclideanSpace ℝ (Fin 1) → ℝ) ⊆ intervalDomain c d := by
    refine (TestFunction.tsupport_compOfIsProperMap_subset _ _ _ _).trans ?_
    rw [coe_intervalDomain_eq_preimage]
    exact preimage_mono ψ.tsupport_subset
  have h := setIntegral_matrixBilinearForm_eq_of_energyFormH1_eq (hu φ)
  -- Each integrand vanishes off the interval domain, which carries the support of `φ`.
  have hred {g : EuclideanSpace ℝ (Fin 1) → ℝ}
      (hg : ∀ x, x ∉ tsupport (φ : EuclideanSpace ℝ (Fin 1) → ℝ) → g x = 0) :
      ∫ x in Omega, g x = ∫ t in Ioo c d, g (lineEquiv t) := by
    rw [← setIntegral_intervalDomain_eq_setIntegral_Ioo]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Omega.isOpen.measurableSet hI
      fun x hx => hg x fun hxs => hx.2 (hsupp hxs)
  rw [hred (g := fun x => matrixBilinearForm (a x) (∇ φ x) (W1p.gradient u x))
      (fun x hx => by simp [gradient_of_notMem_tsupport hx]),
    hred (g := fun x => f x * φ x) (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]),
    hred (g := fun x => ⟪G x, ∇ φ x⟫_ℝ)
      (fun x hx => by simp [gradient_of_notMem_tsupport hx])] at h
  -- On the interval, `φ ∘ lineEquiv = ψ`, and the gradients of `φ` and `u` along the line are
  -- `ψ'` and the derivative of the transfer of `u`.
  have hgrad : ∀ᵐ t ∂volume.restrict (Ioo c d),
      W1p.gradient (intervalDomainEquivL c d 2 (W1p.restrictL hI u)) t =
        W1p.gradient u (lineEquiv t) 0 := by
    filter_upwards [gradient_intervalDomainEquivL_ae (W1p.restrictL hI u),
      measurePreserving_lineEquiv_restrict.quasiMeasurePreserving.ae
        (W1p.gradient_restrictL_ae hI u)] with t h1 h2
    rw [h1, h2]
  have hφt : ∀ t, φ (lineEquiv t) = ψ t := fun t => by simp [hφ]
  have hdφ : ∀ t, ∇ φ (lineEquiv t) 0 = deriv ψ t := fun t => by
    rw [hφ, gradient_comp_lineEquiv_symm, lineEquiv_apply_zero, lineEquiv_apply_zero]
  calc _ = ∫ t in Ioo c d, matrixBilinearForm (a (lineEquiv t)) (∇ φ (lineEquiv t))
        (W1p.gradient u (lineEquiv t)) := integral_congr_ae <| hgrad.mono fun t ht => by
          simp only [matrixBilinearForm_apply, ht, hdφ, Matrix.mulVec, dotProduct,
            Fin.sum_univ_one]
          ring
    _ = _ := h
    _ = _ := by
      congr 1
      · simp only [hφt]
      · refine integral_congr_ae (.of_forall fun t => ?_)
        simp only [PiLp.inner_apply, Fin.sum_univ_one, hdφ, RCLike.inner_apply, conj_trivial]
        ring

/-- The closed interval of radius `s < R` about the coordinate of `x₀` is carried by
`TauCeti.PDE.lineEquiv` into the ball `B(x₀, R)` of the line. -/
private theorem mapsTo_lineEquiv_Icc_ball {x₀ : EuclideanSpace ℝ (Fin 1)} {s R : ℝ} (hsR : s < R) :
    MapsTo lineEquiv (Icc (x₀ 0 - s) (x₀ 0 + s)) (ball x₀ R) := fun t ht => by
  rw [mem_ball, ← PiLp.dist_apply_eq_dist, lineEquiv_apply_zero, Real.dist_eq]
  exact (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans_lt hsR

/-- A uniformly elliptic `α`-Hölder coefficient on `B(x₀, R)` restricts, along the line, to a
scalar coefficient `λ ≤ a ≤ Λ` which is `α`-Hölder with the same constant on every closed interval
of radius `s < R` about the coordinate of `x₀`. -/
private theorem coefficient_lineEquiv {x₀ : EuclideanSpace ℝ (Fin 1)} {s R : ℝ} (hsR : s < R)
    {a : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ} {lam Lam : ℝ}
    (h : UniformlyEllipticOn (ball x₀ R) a lam Lam) {α Ka : ℝ≥0}
    (haK : HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (ball x₀ R)) :
    (∀ t ∈ Icc (x₀ 0 - s) (x₀ 0 + s), lam ≤ a (lineEquiv t) 0 0 ∧ a (lineEquiv t) 0 0 ≤ Lam) ∧
      HolderOnWith Ka α (fun t => a (lineEquiv t) 0 0) (Icc (x₀ 0 - s) (x₀ 0 + s)) := by
  have he : ‖lineEquiv 1‖ = 1 := by rw [LinearIsometryEquiv.norm_map, norm_one]
  have hmaps := mapsTo_lineEquiv_Icc_ball (x₀ := x₀) hsR
  refine ⟨fun t ht => ⟨?_, ?_⟩, HolderOnWith.of_dist_le fun t ht t' ht' => ?_⟩
  · rw [← matrixBilinearForm_lineEquiv_one (a (lineEquiv t))]
    simpa only [he, one_pow, mul_one, matrixBilinearForm_self] using
      h.lower_bound (hmaps ht) (lineEquiv 1)
  · rw [← matrixBilinearForm_lineEquiv_one (a (lineEquiv t))]
    refine (le_abs_self _).trans ?_
    refine (((matrixBilinearForm (a (lineEquiv t))).le_opNorm₂ (lineEquiv 1)
      (lineEquiv 1)).trans_eq ?_).trans (h.opNorm_matrixBilinearForm_le (hmaps ht))
    rw [he, mul_one, mul_one]
  · rw [← matrixBilinearForm_lineEquiv_one (a (lineEquiv t)),
      ← matrixBilinearForm_lineEquiv_one (a (lineEquiv t')), Real.dist_eq]
    calc _ = |(matrixBilinearForm (a (lineEquiv t)) - matrixBilinearForm (a (lineEquiv t')))
          (lineEquiv 1) (lineEquiv 1)| := by simp only [sub_apply]
      _ ≤ ‖matrixBilinearForm (a (lineEquiv t)) - matrixBilinearForm (a (lineEquiv t'))‖ := by
          refine ((matrixBilinearForm (a (lineEquiv t)) - matrixBilinearForm
            (a (lineEquiv t'))).le_opNorm₂ (lineEquiv 1) (lineEquiv 1)).trans_eq ?_
          rw [he, mul_one, mul_one]
      _ ≤ _ := by
          have h := haK.dist_le (hmaps ht) (hmaps ht')
          rwa [dist_eq_norm, lineEquiv.dist_map] at h

/-- An `α`-Hölder field `G` on `B(x₀, R)` gives, along the line, a scalar field `-G 0` which is
`α`-Hölder with the same constant on every closed interval of radius `s < R` about the coordinate
of `x₀`. -/
private theorem field_lineEquiv {x₀ : EuclideanSpace ℝ (Fin 1)} {s R : ℝ} (hsR : s < R)
    {G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)} {α KG : ℝ≥0}
    (hGK : HolderOnWith KG α G (ball x₀ R)) :
    HolderOnWith KG α (fun t => -G (lineEquiv t) 0) (Icc (x₀ 0 - s) (x₀ 0 + s)) := by
  have hmaps := mapsTo_lineEquiv_Icc_ball (x₀ := x₀) hsR
  refine HolderOnWith.of_dist_le fun t ht t' ht' => ?_
  rw [dist_neg_neg, ← lineEquiv.dist_map t t']
  refine le_trans ?_ (hGK.dist_le (hmaps ht) (hmaps ht'))
  rw [dist_eq_norm, dist_eq_norm]
  exact PiLp.norm_apply_le (G (lineEquiv t) - G (lineEquiv t')) 0

/-- A datum in `L^q(S)`, for `S` containing the interval domain `(c, d)`, gives along the line a
datum in `L^q(c, d)` of at most the same norm. -/
private theorem memLp_comp_lineEquiv_and_toReal_eLpNorm_le {c d : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin 1))} (hS : (intervalDomain c d : Set _) ⊆ S)
    {f : EuclideanSpace ℝ (Fin 1) → ℝ} {q : ℝ≥0∞} (hf : MemLp f q (volume.restrict S)) :
    MemLp (fun t => f (lineEquiv t)) q (volume.restrict (Ioo c d)) ∧
      (eLpNorm (fun t => f (lineEquiv t)) q (volume.restrict (Ioo c d))).toReal ≤
        (eLpNorm f q (volume.restrict S)).toReal := by
  have hfI := hf.mono_measure (Measure.restrict_mono hS le_rfl)
  refine ⟨hfI.comp_measurePreserving measurePreserving_lineEquiv_restrict, ?_⟩
  have h := eLpNorm_comp_measurePreserving (p := q) hfI.aestronglyMeasurable
    (measurePreserving_lineEquiv_restrict (a := c) (b := d))
  rw [Function.comp_def] at h
  rw [h]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top
    (eLpNorm_mono_measure _ (Measure.restrict_mono hS le_rfl))

/-- A bound `|u| ≤ M_u` almost everywhere on a set `S` containing the interval domain `(c, d)`
bounds everywhere on `[c, d]` the continuous function `w` agreeing with the continuous
representative of the transfer of `u` to `(c, d)`. -/
private theorem abs_le_of_ae_abs_value_le {Omega : Opens (EuclideanSpace ℝ (Fin 1))} {c d : ℝ}
    (hcd : c < d) (hI : intervalDomain c d ≤ Omega) {u : W1p volume Omega 2}
    {S : Set (EuclideanSpace ℝ (Fin 1))} (hS : (intervalDomain c d : Set _) ⊆ S) {Mu : ℝ}
    (hMu : ∀ᵐ x ∂volume.restrict S, |W1p.value u x| ≤ Mu) {w : ℝ → ℝ} (hw : Continuous w)
    (hwU : ∀ t : Icc c d,
      W1p.intervalRepresentativeL hcd (intervalDomainEquivL c d 2 (W1p.restrictL hI u)) t = w t) :
    ∀ t ∈ Icc c d, |w t| ≤ Mu := by
  have hae : ∀ᵐ t ∂volume.restrict (Ioo c d), |w t| ≤ Mu := by
    filter_upwards [value_intervalDomainEquivL_ae (W1p.restrictL hI u),
      measurePreserving_lineEquiv_restrict.quasiMeasurePreserving.ae
        (W1p.value_restrictL_ae hI u),
      measurePreserving_lineEquiv_restrict.quasiMeasurePreserving.ae
        (ae_restrict_of_ae_restrict_of_subset hS hMu),
      W1p.value_ae_eq_intervalRepresentativeL hcd (intervalDomainEquivL c d 2 (W1p.restrictL hI u)),
      ae_restrict_mem measurableSet_Ioo] with t h1 h2 h3 h4 ht
    rwa [← h2, ← h1, h4, projIcc_of_mem hcd.le (Ioo_subset_Icc_self ht), hwU] at h3
  have hIoo := ContinuousOn.le_of_ae_le isOpen_Ioo (continuous_abs.comp hw).continuousOn
    continuousOn_const hae
  rw [← closure_Ioo hcd.ne]
  exact (isClosed_le (continuous_abs.comp hw) continuous_const).closure_subset_iff.2 hIoo

/-- If the transfer to `(c, d)` of the restriction of `u` has a continuous representative agreeing
on `[c, d]` with a `C¹` function `w`, then the weak gradient of `u` is `w'` along the line, almost
everywhere on the interval domain `(c, d)`. -/
private theorem gradient_ae_eq_lineEquiv_deriv {Omega : Opens (EuclideanSpace ℝ (Fin 1))}
    {c d : ℝ} (hcd : c < d) (hI : intervalDomain c d ≤ Omega) {u : W1p volume Omega 2}
    {w : ℝ → ℝ}
    (hwU : ∀ t : Icc c d,
      W1p.intervalRepresentativeL hcd (intervalDomainEquivL c d 2 (W1p.restrictL hI u)) t = w t) :
    (W1p.gradient u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      =ᵐ[volume.restrict (intervalDomain c d : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x => lineEquiv (deriv w (x 0)) := by
  set U := intervalDomainEquivL c d 2 (W1p.restrictL hI u)
  -- On `(c, d)` the weak derivative of `U` is the classical derivative of `w`.
  have hU : ∀ᵐ t ∂volume.restrict (Ioo c d), W1p.gradient U t = deriv w t := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [W1p.ae_hasDerivAt_intervalRepresentativeL hcd U] with t ht htI
    have hloc : (fun s => W1p.intervalRepresentativeL hcd U (projIcc c d hcd.le s)) =ᶠ[nhds t] w :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds htI) fun s hs => by
        simp only [projIcc_of_mem hcd.le (Ioo_subset_Icc_self hs), hwU]
    exact ((ht (uIoc_of_le hcd.le ▸ Ioo_subset_Ioc_self htI)).congr_of_eventuallyEq
      hloc.symm).deriv.symm
  have hsymm : (intervalDomainEquivL c d 2).symm U = W1p.restrictL hI u :=
    ContinuousLinearEquiv.symm_apply_apply _ _
  filter_upwards [W1p.gradient_restrictL_ae hI u, hsymm ▸ gradient_intervalDomainEquivL_symm_ae U,
    measurePreserving_lineEquiv_symm_restrict.quasiMeasurePreserving.ae hU] with x h1 h2 h3
  rw [← h1, h2]
  simpa using congrArg lineEquiv h3

/-- If the weak gradient of `u` is a continuous `g` along the line, almost everywhere on a ball
`B(x₀, ρ)`, and `g` is `β`-Hölder on `[x₀ - r, x₀ + r]` for some `r < ρ` and bounded there by `S`,
then the precise representative of `∇u` is `β`-Hölder on `B(x₀, r)` with the same constant and
bounded there by `S`. -/
private theorem holderOnWith_preciseRepresentative_and_norm_le_of_ae_eq
    {Omega : Opens (EuclideanSpace ℝ (Fin 1))} {u : W1p volume Omega 2}
    {x₀ : EuclideanSpace ℝ (Fin 1)} {r ρ : ℝ} (hrρ : r < ρ) (hball : ball x₀ ρ ⊆ Omega)
    {g : ℝ → ℝ} (hg : Continuous g)
    (hae : (W1p.gradient u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      =ᵐ[volume.restrict (ball x₀ ρ)] fun x => lineEquiv (g (x 0)))
    {K β : ℝ≥0} (hH : HolderOnWith K β g (Icc (x₀ 0 - r) (x₀ 0 + r))) {S : ℝ}
    (hS : ∀ t ∈ Icc (x₀ 0 - r) (x₀ 0 + r), |g t| ≤ S) :
    HolderOnWith K β (preciseRepresentative volume
        (W1p.gradient u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))) (ball x₀ r) ∧
      ∀ x ∈ ball x₀ r, ‖preciseRepresentative volume
        (W1p.gradient u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x‖ ≤ S := by
  have : IsFiniteMeasure (volume.restrict (ball x₀ ρ)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hmem : MemLp (W1p.gradient u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) 2
      (volume.restrict (ball x₀ ρ)) :=
    (Lp.memLp _).mono_measure (Measure.restrict_mono hball le_rfl)
  have heq := eqOn_preciseRepresentative_of_continuousOn isOpen_ball
    (IntegrableOn.locallyIntegrableOn (hmem.integrable one_le_two)) hae
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 1) => lineEquiv (g (x 0))).continuousOn
  have hx0 : ∀ x ∈ ball x₀ r, x 0 ∈ Icc (x₀ 0 - r) (x₀ 0 + r) := fun x hx => by
    rw [mem_ball, ← PiLp.dist_apply_eq_dist, Real.dist_eq, abs_lt] at hx
    constructor <;> linarith [hx.1, hx.2]
  have hsub : ball x₀ r ⊆ ball x₀ ρ := ball_subset_ball hrρ.le
  refine ⟨?_, fun x hx => ?_⟩
  · refine HolderOnWith.congr (fun x hx y hy => ?_) (fun x hx => (heq (hsub hx)).symm)
    rw [lineEquiv.edist_map, ← lineEquiv.symm.edist_map x y, lineEquiv_symm_apply,
      lineEquiv_symm_apply]
    exact hH.edist_le (hx0 x hx) (hx0 y hy)
  · rw [heq (hsub hx), LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
    exact hS _ (hx0 x hx)

/-- The arithmetic of the constants of the scaled estimate below. On the interval of length `3r`,
the data term of the interval estimate is `Q' = |X₀| + |X₁| + (3r)^γ N' + (3r)^{1+α} K_G`; with
`|Xᵢ| ≤ M_u`, `N' ≤ N` and `γ ≤ 2` it is at most `K₀ Q` for `Q = M_u + r^γ N + r^{1+α} K_G` and
`K₀ = 9 + 3^{1+α}`. Hence the Hölder constant `C₀ (3r)^{-(1+β)} Q'` is at most
`C₀ K₀ r^{-(1+β)} Q`, and `3r y ≤ C₀ Q'` gives `y ≤ C₀ K₀ Q / r`. -/
private theorem mul_rpow_mul_le_and_le_div {r X₀ X₁ Mu N N' KG C₀ γ α β : ℝ} (hr : 0 < r)
    (hC₀ : 0 ≤ C₀) (hγ : γ ≤ 2) (hβ : 0 ≤ β) (hX₀ : |X₀| ≤ Mu) (hX₁ : |X₁| ≤ Mu) (hN' : 0 ≤ N')
    (hNN : N' ≤ N) (hKG : 0 ≤ KG) :
    C₀ * (3 * r) ^ (-(1 + β)) * (|X₀| + |X₁| + (3 * r) ^ γ * N' + (3 * r) ^ (1 + α) * KG) ≤
        C₀ * (9 + 3 ^ (1 + α)) * r ^ (-(1 + β)) * (Mu + r ^ γ * N + r ^ (1 + α) * KG) ∧
      ∀ y : ℝ, 3 * r * y ≤ C₀ * (|X₀| + |X₁| + (3 * r) ^ γ * N' + (3 * r) ^ (1 + α) * KG) →
        y ≤ C₀ * (9 + 3 ^ (1 + α)) * (Mu + r ^ γ * N + r ^ (1 + α) * KG) / r := by
  set Q' := |X₀| + |X₁| + (3 * r) ^ γ * N' + (3 * r) ^ (1 + α) * KG
  set Q := Mu + r ^ γ * N + r ^ (1 + α) * KG
  have h3γ : (3 : ℝ) ^ γ ≤ 9 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ).trans_eq (by norm_num)
  have hMu : 0 ≤ Mu := (abs_nonneg _).trans hX₀
  have h3α : 0 ≤ (3 : ℝ) ^ (1 + α) := by positivity
  have hrγ : 0 ≤ r ^ γ := by positivity
  have hrα : 0 ≤ r ^ (1 + α) := by positivity
  have hN : 0 ≤ N := hN'.trans hNN
  have hQ' : 0 ≤ Q' := by positivity
  have hQ'Q : Q' ≤ (9 + 3 ^ (1 + α)) * Q := by
    have e : 3 ^ γ * r ^ γ * N' ≤ 9 * (r ^ γ * N) := by
      rw [mul_assoc]
      exact mul_le_mul h3γ (mul_le_mul_of_nonneg_left hNN hrγ) (by positivity) (by norm_num)
    simp only [Q', Q, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hr.le]
    nlinarith [mul_nonneg h3α hMu, mul_nonneg h3α (mul_nonneg hrγ hN), mul_nonneg hrα hKG]
  have h3 : (3 * r) ^ (-(1 + β)) ≤ r ^ (-(1 + β)) := by
    rw [Real.mul_rpow (by norm_num) hr.le]
    refine mul_le_of_le_one_left (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos
      (by norm_num) (by linarith))
  refine ⟨?_, fun y hy => ?_⟩
  · calc C₀ * (3 * r) ^ (-(1 + β)) * Q' ≤ C₀ * r ^ (-(1 + β)) * ((9 + 3 ^ (1 + α)) * Q) := by
          gcongr
      _ = _ := by ring
  · rw [le_div_iff₀ hr]
    nlinarith [mul_le_mul_of_nonneg_left hQ'Q hC₀]

/-- **The interior Schauder estimate for divergence-form equations on the line, in scaled form.**
Let `α > 0`. There is a constant `C`, depending only on `α`, `λ`, `Λ` and `M`, such that the
following holds for every `1 ≤ q ≤ ∞` and every `β ≤ α` with `β ≤ 1 - 1/q`, where `1/∞ = 0`.
Let `Ω` be an open subset of the Euclidean line and let `u ∈ H¹(Ω)` be a weak solution of
`-(a u')' = f - G'` in `Ω`, that is `∫_Ω ⟨a ∇u, ∇φ⟩ = ∫_Ω ⟨G, ∇φ⟩ + ∫_Ω f φ` for every test
function `φ`. Let `B(x₀, 2r) ⊆ Ω`, let `a` be uniformly elliptic with constants `λ`, `Λ` on
`B(x₀, 2r)`, let `a` and `G` be `α`-Hölder on `B(x₀, 2r)` with constants `K_a` and `K_G`, the
oscillation of `a` measured in the operator norm of the attached bilinear forms, where
`r^α K_a ≤ M`, let `f ∈ L^q(B(x₀, 2r))`, and let `|u| ≤ M_u` almost everywhere on `B(x₀, 2r)`.
Write

`Q = M_u + r^{2-1/q} ‖f‖_{L^q(B(x₀, 2r))} + r^{1+α} K_G`.

Then the precise representative of `∇u` is `β`-Hölder on `B(x₀, r)` with constant
`C r^{-(1+β)} Q`, and `r ‖∇u(x)‖ ≤ C Q` for every `x ∈ B(x₀, r)`. In other words
`r^{1+β} [∇u]_{β; B(x₀, r)} + r ‖∇u‖_{∞; B(x₀, r)} ≤ 2 C Q`, an estimate invariant under
`u ↦ u(x₀ + r ·)`. The largest admissible exponent is `β = min α (1 - 1/q)`, positive for every
`q > 1`; unlike the estimate in every dimension, which needs `q ≥ 2`, this one covers the whole
range `1 < q < 2` of data in `L^q` with `q > n = 1`. -/
theorem
    exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le_of_ae_abs_le_of_one_le
    {α : ℝ≥0} (hα : 0 < α) {lam Lam M : ℝ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {β : ℝ≥0} {q : ℝ≥0∞}, β ≤ α → 1 ≤ q → (β : ℝ) ≤ 1 - 1 / q.toReal →
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin 1))} {u : W1p volume Omega 2}
      {a : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ}
      {G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
      {f : EuclideanSpace ℝ (Fin 1) → ℝ} {Ka KG : ℝ≥0}
      {x₀ : EuclideanSpace ℝ (Fin 1)} {r Mu : ℝ},
      UniformlyEllipticOn (ball x₀ (2 * r)) a lam Lam →
      HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (ball x₀ (2 * r)) →
      HolderOnWith KG α G (ball x₀ (2 * r)) → (Ka : ℝ) * r ^ (α : ℝ) ≤ M →
      MemLp f q (volume.restrict (ball x₀ (2 * r))) →
      (∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
        (∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ) +
          ∫ x in Omega, f x * φ x) →
      (∀ᵐ x ∂volume.restrict (ball x₀ (2 * r)), |W1p.value u x| ≤ Mu) →
      0 < r → ball x₀ (2 * r) ⊆ Omega →
      HolderOnWith (C * r ^ (-(1 + (β : ℝ))) * (Mu +
          r ^ (2 - 1 / q.toReal) * (eLpNorm f q (volume.restrict (ball x₀ (2 * r)))).toReal +
          r ^ (1 + (α : ℝ)) * KG)).toNNReal β
        (preciseRepresentative volume
          (W1p.gradient u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)))
        (ball x₀ r) ∧
      ∀ x ∈ ball x₀ r, r * ‖preciseRepresentative volume
          (W1p.gradient u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x‖ ≤
        C * (Mu + r ^ (2 - 1 / q.toReal) *
            (eLpNorm f q (volume.restrict (ball x₀ (2 * r)))).toReal +
          r ^ (1 + (α : ℝ)) * KG) := by
  by_cases hlam : 0 < lam
  swap
  · refine ⟨0, le_rfl, ?_⟩
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
    exact absurd h.pos hlam
  obtain ⟨C₀, hC₀, hint⟩ := exists_contDiff_eq_intervalRepresentativeL_and_holderOnWith_deriv
    (Lam := Lam) (M := 3 ^ (α : ℝ) * M) hlam
  refine ⟨C₀ * (9 + 3 ^ (1 + (α : ℝ))), by positivity, ?_⟩
  intro β q hβα hq hβq Omega u a G f Ka KG x₀ r Mu h haK hGK hM hf hu hMu hr hball
  -- Apply the interval estimate on `[c, d] = [x₀ - 3r/2, x₀ + 3r/2]`, of length `3r`.
  have hs : 3 * r / 2 < 2 * r := by linarith
  set c := x₀ 0 - 3 * r / 2 with hc
  set d := x₀ 0 + 3 * r / 2
  have hcd : c < d := by linarith
  have hL : d - c = 3 * r := by ring
  have hIball : (intervalDomain c d : Set (EuclideanSpace ℝ (Fin 1))) = ball x₀ (3 * r / 2) := by
    rw [coe_intervalDomain_eq_ball, show (c + d) / 2 = x₀ 0 by ring,
      show (d - c) / 2 = 3 * r / 2 by ring, lineEquiv_ofLp_zero]
  have hS : (intervalDomain c d : Set (EuclideanSpace ℝ (Fin 1))) ⊆ ball x₀ (2 * r) :=
    hIball ▸ ball_subset_ball hs.le
  have hI : intervalDomain c d ≤ Omega := hS.trans hball
  obtain ⟨ha', haH⟩ := coefficient_lineEquiv hs h haK
  obtain ⟨hf', hN'⟩ := memLp_comp_lineEquiv_and_toReal_eLpNorm_le hS hf
  have hKa : (Ka : ℝ) * (d - c) ^ (α : ℝ) ≤ 3 ^ (α : ℝ) * M := by
    rw [hL, Real.mul_rpow (by norm_num) hr.le, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hM (by positivity)
  obtain ⟨w, hw, hwU, hH, hsup⟩ := hint hcd hα hβα hq hβq ha' haH hKa (field_lineEquiv hs hGK) hf'
    fun ψ => by
      simpa only [neg_mul, integral_neg, sub_neg_eq_add] using
        setIntegral_mul_gradient_mul_deriv_eq_of_energyFormH1_eq hI hu ψ
  rw [hL] at hH hsup
  -- The endpoint values are bounded by `M_u`.
  have habs := abs_le_of_ae_abs_value_le hcd hI hS hMu hw.continuous hwU
  set U := intervalDomainEquivL c d 2 (W1p.restrictL hI u)
  have hX₀ : |(W1p.intervalTraceL hcd U).1| ≤ Mu := by
    simpa only [W1p.intervalTraceL_apply, hwU] using habs c (left_mem_Icc.2 hcd.le)
  have hX₁ : |(W1p.intervalTraceL hcd U).2| ≤ Mu := by
    simpa only [W1p.intervalTraceL_apply, hwU] using habs d (right_mem_Icc.2 hcd.le)
  obtain ⟨hC, hC'⟩ := mul_rpow_mul_le_and_le_div hr hC₀
    (γ := 2 - 1 / q.toReal) (α := α) (sub_le_self _ (by positivity))
    β.coe_nonneg hX₀ hX₁ ENNReal.toReal_nonneg hN' KG.coe_nonneg
  -- Transfer back to the ball `B(x₀, r)` through the precise representative.
  have hsub : Icc (x₀ 0 - r) (x₀ 0 + r) ⊆ Icc c d := Icc_subset_Icc (by linarith) (by linarith)
  obtain ⟨hH', hS'⟩ := holderOnWith_preciseRepresentative_and_norm_le_of_ae_eq (by linarith)
    (hIball ▸ hI) (hw.continuous_deriv le_rfl) (hIball ▸ gradient_ae_eq_lineEquiv_deriv hcd hI hwU)
    ((hH.mono hsub).mono_const (Real.toNNReal_le_toNNReal hC)) fun t ht => hC' _ (hsup t (hsub ht))
  refine ⟨hH', fun x hx => ?_⟩
  have := hS' x hx
  rw [le_div_iff₀ hr] at this
  linarith

end TauCeti.PDE
