/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.DataEstimate
public import TauCeti.MeasureTheory.Function.Morrey
import TauCeti.Analysis.PDE.Ellipticity.Regularity
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.FundamentalSolution.Divergence.Basic
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Scaled
import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.MeasureTheory.Function.EssSup.Basic
import TauCeti.Topology.MetricSpace.Holder

/-!
# Schauder estimates for divergence-form equations with data in a Morrey space

Let `u ∈ H¹(Ω)` be a weak solution of the divergence-form equation

`-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` in an open set `Ω ⊆ ℝ^{n+1}`,

with `a` uniformly elliptic and `a`, `G` `α`-Hölder, `0 < α < 1`, on the `R`-thickening of a set
`S`. The interior Schauder estimate with a datum `f ∈ L^q` gives a `C^{1,β}` gradient only for
`β ≤ 1 - (n + 1) / q`, and needs `q > n + 1`. This file proves the full exponent `β = α` for a
datum in the **Morrey space** `L^{1, n + α}(ℝ^{n+1})`, the functions whose mass on balls of radius
`r` is at most a multiple of `r^(n + α)`: the precise representative of `∇u` is `α`-Hölder on `S`,
with constant

`C (K_G + K_f + R^{-(n+1)/2-α} ‖∇u‖_{L²(Ω)})`,

where `K_G` is the Hölder constant of `G`, `K_f` bounds the Morrey norm of `f`, and `C` depends only
on `n`, `α`, `λ`, `Λ` and a bound `M ≥ R^α K_a`
(`exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_of_morreyNormPow_le`, in the
`TauCeti.PDE` namespace).

It then proves the same gain up to the boundary for zero boundary values. On a bounded open set
`Ω` with `C^{1,α}` boundary, a weak solution `u ∈ H¹₀(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼu) = f + h - div G`, with
`f ∈ L^q(Ω)` and `h` in the Morrey space `L^{1, n + α}(Ω)` of `Ω` itself, has a gradient that
agrees almost everywhere with a function `β`-Hölder on `closure Ω` for
`β ≤ min(α, 1 - (n + 1) / q)`, with Hölder constant and supremum at most
`C (K_G + ‖f‖_{L^q(Ω)} + K_h + ‖u‖_{H¹(Ω)})`, where `K_h` bounds the Morrey norm of `h`. Both the
estimate near a single boundary point, which needs a boundary chart there only, and the global
estimate are proved.

These three estimates also hold in forms normalized by the ellipticity constant `λ`: their
constants depend on `λ` and `Λ` only through a bound `ratio` for `Λ / λ`, with the
Hölder constant of `a` bounded by a multiple of `λ` and the data terms `K_G`, `K_f`,
`‖f‖_{L^q(Ω)}` and `K_h` divided by `λ`.

For the interior there is moreover an estimate all of whose data are local, in scaled form: if
`B(x₀, 2r) ⊆ Ω` and `u ∈ H¹(Ω)` solves `-∂ᵢ(aⁱʲ ∂ⱼu) = f + h - div G` in `Ω`, then, with
`d = n + 1`,

`r^{1+β} [∇u]_{β; B(x₀, r)} + r ‖∇u‖_{∞; B(x₀, r)}`
`  ≤ C (r^{-d/2} ‖u‖_{L²(B(x₀, 2r))} + (r^{2-d/q} ‖f‖_{L^q(B(x₀, 2r))} + r^{1+α} (K_G + K_h)) / λ)`,

where the Hölder constant `K_G` and the Morrey norm `K_h` of `h` are taken on `B(x₀, 2r)`, and `C`
depends on the coefficients only through bounds for `Λ / λ` and `r^α K_a / λ`. The `L²` term may be
replaced by the supremum of `|u|` on `B(x₀, 2r)`.

Finally, on a bounded domain with `C^{1,α}` boundary, the Dirichlet problem
`-∂ᵢ(aⁱʲ ∂ⱼu) + c u = f + h - div G` in `Ω`, `u = g` on `∂Ω`, with bounded `c ≥ 0` and `C^{1,α}`
boundary data `g`, has exactly one weak solution, and `u - g` in `H¹(Ω)` and in `L^∞(Ω)` and the
`C^{0,β}` norm of `∇u` up to the boundary are bounded by the data alone.

These are the forms of Morrey's `C^{1,α}` estimate in which zero-order terms with coefficients in
Morrey spaces enter, such as the term `d u`, `d ∈ L^{1, n + α}`, in Hopf's boundary point lemma for
weak supersolutions: Rosales applies the estimate up to the boundary of an annulus.

## The argument

A measurable, compactly supported `f` in `L^{1, n + α}` is minus the divergence of an `α`-Hölder
field `H`, the gradient of its Newtonian potential, with Hölder constant a multiple of the Morrey
norm of `f` (`TauCeti.exists_holderWith_and_integral_inner_gradient_eq_of_morreyNormPow_le`). So `u`
solves `-∂ᵢ(aⁱʲ ∂ⱼu) = -div (G + H)`, with no scalar datum, and the Schauder estimate for such
equations
(`exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm`, in the
`TauCeti.PDE` namespace) applies. On a bounded domain, the extension of `h` by zero is such a datum,
with Morrey norm at most `2^(n + α)` times that of `h` on `Ω`
(`TauCeti.MeasureTheory.morreyNormPow_univ_indicator_le`), and the estimates with an `L^q` datum
(`exists_holderOnWith_gradient_ball_inter_closure_of_graph` and
`exists_holderOnWith_gradient_closure_of_isBounded`) apply to the field `G + H` and the datum `f`.
The scaled interior estimate uses this reduction on the bounded set `B(x₀, 2r)`, with a constant
that does not depend on `r`, and the well-posedness uses it on `Ω`.

## Main declarations

All in the `TauCeti.PDE` namespace.

* `exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_of_morreyNormPow_le`: the
  interior estimate.
* `exists_holderOnWith_gradient_ball_inter_closure_of_graph_of_morreyNormPow_le`: the estimate near
  a boundary point of a bounded domain, for zero boundary values.
* `exists_holderOnWith_gradient_closure_of_isBounded_of_morreyNormPow_le`: the global estimate on a
  bounded domain with `C^{1,α}` boundary, for zero boundary values.
* `exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_of_morreyNormPow_le_of_le_mul`
  and `exists_holderOnWith_gradient_ball_inter_closure_of_graph_of_morreyNormPow_le_of_le_mul` and
  `exists_holderOnWith_gradient_closure_of_isBounded_of_morreyNormPow_le_of_le_mul`: the interior,
  boundary-point and global estimates normalized by the ellipticity constant.
* `exists_holderOnWith_preciseRepresentative_gradient_ball_of_morreyNormPow_le`: the scaled
  interior estimate on concentric balls, with the `L²` norm of `u`.
* `exists_holderOnWith_preciseRepresentative_gradient_ball_of_morreyNormPow_le_of_ae_abs_le`: the
  same with the supremum of `|u|`.
* `existsUnique_energyFormH1_eq_and_norm_le_and_holderOnWith_gradient_closure_of_morreyNormPow_le`:
  well-posedness of the Dirichlet problem for `c ≥ 0`, with bounds by the data.

## References

* C. B. Morrey, *Multiple Integrals in the Calculus of Variations*, Springer, 1966, §5.5.
* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, 2nd ed., Chapter 5.
* L. Rosales, *Generalizing Hopf's boundary point lemma*, Canad. Math. Bull. (2019),
  arXiv:1806.07003, Lemma 3.1.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 8.32 (the interior `C^{1,α}` estimate), Theorem 8.33 (the global `C^{1,α}` estimate) and
  Theorem 8.34 (solvability of the Dirichlet problem in `C^{1,α}`).
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Metric Module Set TopologicalSpace TauCeti.MeasureTheory
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal

namespace TauCeti

namespace PDE

variable {n : ℕ}

/-- A field `H` with `-div H = h` in the whole space, tested against compactly supported `C¹`
functions, turns the scalar datum `h` of the weak form of a divergence-form equation on an open set
`Ω` into the field datum `H`: for every test function `φ` on `Ω`,
`∫_Ω ⟨G + H, ∇φ⟩ = ∫_Ω ⟨G, ∇φ⟩ + ∫_Ω h φ`. -/
private theorem setIntegral_inner_add_gradient_eq {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {G H : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hG : LocallyIntegrableOn G Omega)
    (hH : Continuous H)
    (hHh : ∀ φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ x, ⟪H x, ∇ φ x⟫_ℝ = ∫ x, h x * φ x) (φ : 𝓓(Omega, ℝ)) :
    ∫ x in Omega, ⟪(G + H) x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ =
      (∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
        ∫ x in Omega, h x * φ x := by
  have hφK : tsupport (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) ⊆ Omega := φ.tsupport_subset
  have hGint : IntegrableOn (fun x => ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ)
      Omega := by
    have hGK := hG.integrableOn_compact_subset hφK φ.hasCompactSupport.isCompact
    refine IntegrableOn.of_forall_sdiff_eq_zero
      (integrable_inner_gradient_testFunction (p := 1) (memLp_one_iff_integrable.2 hGK) φ)
      Omega.isOpen.measurableSet fun x hx => ?_
    rw [gradient_of_notMem_tsupport hx.2, inner_zero_right]
  have hHint : IntegrableOn (fun x => ⟪H x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ)
      Omega :=
    (hH.inner (continuous_gradient_testFunction φ)).integrable_of_hasCompactSupport
      (φ.hasCompactSupport.gradient.mono fun x hx h0 => hx (by
        simp only [h0, inner_zero_right])) |>.integrableOn
  have hh : ∫ x in Omega, h x * φ x =
      ∫ x in Omega, ⟪H x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_,
      hHh φ (φ.contDiff.of_le (by simp)) φ.hasCompactSupport]
    · rw [gradient_of_notMem_tsupport fun h => hx (hφK h), inner_zero_right]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hφK h), mul_zero]
  simp only [Pi.add_apply, inner_add_left]
  rw [integral_add hGint hHint, hh]

/-- **Interior Schauder estimate with a datum in a Morrey space.** Let `0 < α < 1`. There is a
constant `C`, depending only on `n`, `α`, `λ`, `Λ` and `M`, such that the following holds. Let
`Ω ⊆ ℝ^{n+1}` be open and let `u ∈ H¹(Ω)` be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` in `Ω`,
that is `∫_Ω ⟨a ∇u, ∇φ⟩ = ∫_Ω ⟨G, ∇φ⟩ + ∫_Ω f φ` for every test function `φ`, with `G` locally
integrable on `Ω`. Let `S` be a set whose open `R`-thickening lies in `Ω`, let `a` be uniformly
elliptic with constants `λ`, `Λ` at the points of `S`, and let `a` and `G` be `α`-Hölder on the
`R`-thickening of `S` with constants `K_a` and `K_G`, where `K_a R^α ≤ M`. Let `f` be measurable
and compactly supported, with Morrey norm `‖f‖_{L^{1, n + α}(ℝ^{n+1})} ≤ K_f`, that is
`∫_{B(x, r)} |f| ≤ K_f r^(n + α)` on every closed ball. Then the precise representative of `∇u` is
`α`-Hölder on `S`, with constant `C (K_G + K_f + R^{-(n+1)/2-α} ‖∇u‖_{L²(Ω)})`.

The precise representative agrees with `∇u` almost everywhere on `Ω`
(`TauCeti.MeasureTheory.ae_eq_restrict_preciseRepresentative`). A compactly supported
`f ∈ L^q(ℝ^{n+1})`, `q = (n + 1) / (1 - α)`, satisfies the Morrey hypothesis
(`TauCeti.MeasureTheory.morreyNormPow_le_eLpNorm_rpow_mul`). So, for such `f` and a locally
integrable `G`, this recovers up to constants the case `β = α` of
`exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm_of_memLp`,
which needs `f` only in `L^q` of the `R`-thickening of `S` and no integrability of `G`. -/
theorem exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_of_morreyNormPow_le
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {lam Lam M : ℝ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
      {u : W1p volume Omega 2}
      {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Ka KG Kf : ℝ≥0}
      {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} {R : ℝ},
      UniformlyEllipticOn S a lam Lam →
      HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (thickening R S) →
      HolderOnWith KG α G (thickening R S) → (Ka : ℝ) * R ^ (α : ℝ) ≤ M →
      LocallyIntegrableOn G Omega →
      AEStronglyMeasurable f → HasCompactSupport f → morreyNormPow volume univ 1 (n + α) f ≤ Kf →
      (∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
        (∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          ∫ x in Omega, f x * φ x) →
      0 < R → thickening R S ⊆ Omega →
        HolderOnWith (C * (KG + Kf + R ^ (-(((n : ℝ) + 1) / 2 + α)) * ‖W1p.gradient u‖)).toNNReal
          α (preciseRepresentative volume
            (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))))
          S := by
  obtain ⟨C₀, hC₀⟩ := exists_holderWith_and_integral_inner_gradient_eq_of_morreyNormPow_le
    (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) hα hα1
  obtain ⟨C, hC, hS⟩ :=
    exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm
      (n := n) hα hα1 (lam := lam) (Lam := Lam) (M := M)
  refine ⟨C * (1 + C₀), by positivity, fun {Omega u a G f Ka KG Kf S R} hell haK hGK hM hGi hfi hfc
    hfM hu hR hRS => ?_⟩
  obtain ⟨H, hH, hHeq⟩ := hC₀ f Kf hfi hfc (by
    rwa [finrank_euclideanSpace_fin, Nat.cast_add, Nat.cast_one, add_sub_cancel_right])
  -- `u` solves the equation with the field `G + H` and no scalar datum.
  have hu' (φ : 𝓓(Omega, ℝ)) : energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
      ∫ x in Omega, ⟪(G + H) x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ := by
    rw [setIntegral_inner_add_gradient_eq hGi (hH.continuous hα) hHeq, hu φ]
  have h := hS hell haK (hGK.add (hH.holderOnWith _)) hM hu' hR hRS
  refine fun x hx y hy => (h x hx y hy).trans
    (mul_le_mul_left (ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal ?_)) _)
  have hKf : (0 : ℝ) ≤ Kf := Kf.coe_nonneg
  have hKG : (0 : ℝ) ≤ KG := KG.coe_nonneg
  have hgrad : 0 ≤ R ^ (-(((n : ℝ) + 1) / 2 + α)) * ‖W1p.gradient u‖ := by positivity
  push_cast
  nlinarith [mul_nonneg hC (mul_nonneg C₀.coe_nonneg hKG),
    mul_nonneg hC (mul_nonneg C₀.coe_nonneg hgrad)]

/-- A scalar datum `h` in the Morrey space `L^{1, n + α}(Ω)` of a bounded open set
`Ω ⊆ ℝ^{n+1}`, `0 < α < 1`, is minus the divergence in `Ω` of an `α`-Hölder field `H` on the whole
space, with Hölder constant `C K_h` for a bound `K_h` on the Morrey norm of `h` and a constant `C`
depending only on `n` and `α`: tested against `φ ∈ 𝓓(Ω)`, `∫_Ω ⟨G + H, ∇φ⟩ = ∫_Ω ⟨G, ∇φ⟩ + ∫_Ω h φ`
for every locally integrable field `G`. The field is that of the extension of `h` by zero. -/
private theorem exists_holderWith_and_setIntegral_inner_add_gradient_eq {α : ℝ≥0} (hα : 0 < α)
    (hα1 : α < 1) :
    ∃ C : ℝ≥0, ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
      {h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Kh : ℝ≥0},
      Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) →
      AEStronglyMeasurable h (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) →
      morreyNormPow volume Omega 1 (n + α) h ≤ Kh →
      ∃ H : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
        HolderWith (C * Kh) α H ∧
        ∀ {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))},
          LocallyIntegrableOn G Omega → ∀ φ : 𝓓(Omega, ℝ),
            ∫ x in Omega, ⟪(G + H) x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ =
              (∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
                ∫ x in Omega, h x * φ x := by
  obtain ⟨C₀, hC₀⟩ := exists_holderWith_and_integral_inner_gradient_eq_of_morreyNormPow_le
    (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) hα hα1
  refine ⟨C₀ * Real.toNNReal (2 ^ ((n : ℝ) + α)), fun {Omega h Kh} hΩ hh hhM => ?_⟩
  have hΩm := Omega.isOpen.measurableSet
  -- The extension of `h` by zero is a compactly supported Morrey function on the whole space.
  obtain ⟨H, hH, hHeq⟩ := hC₀ ((Omega : Set _).indicator h) (Real.toNNReal (2 ^ ((n : ℝ) + α)) * Kh)
    ((aestronglyMeasurable_indicator_iff hΩm).2 hh)
    (HasCompactSupport.intro' hΩ.isCompact_closure isClosed_closure fun x hx =>
      indicator_of_notMem (fun hx' => hx (subset_closure hx')) h)
    (by
      simp only [finrank_euclideanSpace_fin, Nat.cast_add_one, add_sub_cancel_right,
        ENNReal.coe_mul]
      -- `ENNReal.ofReal r` is by definition the coercion of `r.toNNReal`.
      exact (morreyNormPow_univ_indicator_le one_pos).trans (mul_le_mul' le_rfl hhM))
  refine ⟨H, by rwa [mul_assoc], fun {G} hG φ => ?_⟩
  rw [setIntegral_inner_add_gradient_eq hG (hH.continuous hα) hHeq]
  congr 1
  exact setIntegral_congr_fun hΩm fun x hx => by rw [indicator_of_mem hx]

/-- The bookkeeping of the constants: with the field of the Morrey datum added to `G`, a bound
`κ (K_G + C K_h + F + U)` is at most `κ (1 + C) (K_G + F + K_h + U)`. -/
private theorem mul_add_mul_add_add_le {κ C KG Kh F U : ℝ} (hκ : 0 ≤ κ) (hC : 0 ≤ C)
    (hKG : 0 ≤ KG) (hKh : 0 ≤ Kh) (hF : 0 ≤ F) (hU : 0 ≤ U) :
    κ * (KG + C * Kh + F + U) ≤ κ * (1 + C) * (KG + F + Kh + U) := by
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by
    nlinarith [mul_nonneg hC hKG, mul_nonneg hC hF, mul_nonneg hC hU]) hκ

/-- **The `C^{1,β}` estimate near a boundary point with a datum in a Morrey space.** Let `x` be a
frontier point of a bounded open set `Ω ⊆ ℝ^{n+1}`, near which `Ω` is, in rigid coordinates centred
at `x`, the region above the graph of a `C¹` function with `α`-Hölder derivative, `0 < α < 1`. Let
`0 < β ≤ α`, `0 < q ≤ ∞` and `β ≤ 1 - (n + 1) / q`. Then there is a ball `B(x, ρ)` and a constant
`κ`, depending on the chart, `n`, `α`, `β`, `q`, `λ`, `Λ` and `M`, with the following property. Let
`a` be uniformly elliptic on `closure Ω` with constants `λ, Λ` and `α`-Hölder there with constant
`K_a ≤ M`, let `G` be `α`-Hölder on `closure Ω` with constant `K_G`, let `f ∈ L^q(Ω)`, and let `h`
be a.e.-strongly measurable on `Ω` with Morrey norm `‖h‖_{L^{1, n + α}(Ω)} ≤ K_h`. Then for every
weak solution `u ∈ H¹₀(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼu) = f + h - div G` in `Ω` the gradient `∇u` agrees almost
everywhere on `Ω ∩ B(x, ρ)` with a function that is `β`-Hölder with constant `κ Q` and bounded by
`κ Q` on `B(x, ρ) ∩ closure Ω`, where `Q = K_G + ‖f‖_{L^q(Ω)} + K_h + ‖u‖_{H¹(Ω)}`.

For `h = 0` this is `exists_holderOnWith_gradient_ball_inter_closure_of_graph`. The Morrey datum
reaches the full exponent `β = α`, which an `L^q` datum reaches only for
`q ≥ (n + 1) / (1 - α)`; this is the form in which a zero-order term `d u` with `u` bounded and
`d ∈ L^{1, n + α}(Ω)` enters the estimate. -/
theorem exists_holderOnWith_gradient_ball_inter_closure_of_graph_of_morreyNormPow_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α β : ℝ≥0} (hβ : 0 < β) (hβα : β ≤ α) (hα1 : α < 1) {q : ℝ≥0∞} (hq : q ≠ 0)
    (hβq : (β : ℝ) ≤ 1 - ((n : ℝ) + 1) / q.toReal) {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {x : EuclideanSpace ℝ (Fin (n + 1))}
    {e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)}
    {γ : E → ℝ} {h₀ r₀ : ℝ} {Kγ : ℝ≥0} (hex : e x = 0) (hh₀ : 0 < h₀) (hr₀ : 0 < r₀)
    (hγ0 : γ 0 = 0) (hγ : ContDiff ℝ 1 γ) (hγK : HolderWith Kγ α (fderiv ℝ γ))
    (hgraph : ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Ω ↔ γ z.snd < z.fst)) (lam Lam M : ℝ) :
    ∃ ρ > 0, ∃ κ : ℝ≥0, ∀ {u : W1p0 volume Ω 2}
      {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {f h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Ka KG Kh : ℝ≥0},
      UniformlyEllipticOn (closure (Ω : Set _)) a lam Lam →
      HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (closure (Ω : Set _)) →
      (Ka : ℝ) ≤ M → HolderOnWith KG α G (closure (Ω : Set _)) →
      MemLp f q (volume.restrict (Ω : Set _)) →
      AEStronglyMeasurable h (volume.restrict (Ω : Set _)) →
      morreyNormPow volume Ω 1 (n + α) h ≤ Kh →
      (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 (u : W1p volume Ω 2)
          (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        (∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          (∫ x in Ω, f x * φ x) + ∫ x in Ω, h x * φ x) →
      ∃ g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
        (W1p.gradient (u : W1p volume Ω 2) : EuclideanSpace ℝ (Fin (n + 1)) →
          EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[volume.restrict ((Ω : Set _) ∩ ball x ρ)] g ∧
        HolderOnWith (κ * (KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal + Kh +
          ‖u‖).toNNReal) β g (ball x ρ ∩ closure (Ω : Set _)) ∧
        ∀ y ∈ ball x ρ ∩ closure (Ω : Set _),
          ‖g y‖ ≤ κ * (KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal + Kh + ‖u‖) := by
  have hα : 0 < α := hβ.trans_le hβα
  obtain ⟨C, hC⟩ := exists_holderWith_and_setIntegral_inner_add_gradient_eq (n := n) hα hα1
  obtain ⟨ρ, hρ, κ, H⟩ := exists_holderOnWith_gradient_ball_inter_closure_of_graph hβ
    (hβα.trans_lt hα1) hβα hq hβq hex hh₀ hr₀ hγ0 hγ hγK hgraph lam Lam M
  refine ⟨ρ, hρ, κ * (1 + C), fun {u a G f h Ka KG Kh} hell hKa hKaM hKG hf hh hhM hu => ?_⟩
  obtain ⟨Hf, hHf, hHeq⟩ := hC hΩ hh hhM
  -- `u` solves the equation with the field `G + H_f` and the scalar datum `f` alone.
  obtain ⟨g, hg, hghol, hgb⟩ := H hell hKa hKaM (hKG.add (hHf.holderOnWith _)) hf fun φ => by
    rw [hHeq (((hKG.continuousOn hα).mono subset_closure).locallyIntegrableOn
      Ω.isOpen.measurableSet), hu φ, add_right_comm]
  have hF := ENNReal.toReal_nonneg (a := eLpNorm f q (volume.restrict (Ω : Set _)))
  have hQ := mul_add_mul_add_add_le κ.coe_nonneg C.coe_nonneg KG.coe_nonneg Kh.coe_nonneg hF
    (norm_nonneg u)
  refine ⟨g, hg, hghol.mono_const ?_, fun y hy => (hgb y hy).trans (by push_cast; exact hQ)⟩
  simp (disch := positivity) only [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal]
  push_cast
  exact hQ

/-- **The global Schauder estimate with a datum in a Morrey space.** Let `Ω ⊆ ℝ^{n+1}` be a
bounded open set with `C^{1,α}` boundary, `0 < α < 1`, as in
`exists_holderOnWith_gradient_closure_of_isBounded`. Let `0 < β ≤ α`, `0 < q ≤ ∞` and
`β ≤ 1 - (n + 1) / q`, and fix `λ`, `Λ` and `M`. There is a constant `C` such that for every
`u ∈ H¹₀(Ω)` solving `-∂ᵢ(aⁱʲ ∂ⱼu) = f + h - div G` weakly in `Ω`, where on `closure Ω` the
coefficient `a` is uniformly elliptic with constants `λ, Λ` and `α`-Hölder with constant
`K_a ≤ M`, the field `G` is `α`-Hölder with constant `K_G`, `f ∈ L^q(Ω)`, and `h` is
a.e.-strongly measurable on `Ω` with Morrey norm `‖h‖_{L^{1, n + α}(Ω)} ≤ K_h`, the gradient `∇u`
agrees almost everywhere on `Ω` with a function that is `β`-Hölder on `closure Ω` with constant
`C Q` and bounded there by `C Q`, where `Q = K_G + ‖f‖_{L^q(Ω)} + K_h + ‖u‖_{H¹(Ω)}`. The constant
depends only on `Ω`, its charts, `n`, `α`, `β`, `q`, `λ`, `Λ` and `M`.

For `h = 0` this is `exists_holderOnWith_gradient_closure_of_isBounded`; the Morrey datum reaches
the full exponent `β = α`. -/
theorem exists_holderOnWith_gradient_closure_of_isBounded_of_morreyNormPow_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {α β : ℝ≥0} (hβ : 0 < β) (hβα : β ≤ α)
    (hα1 : α < 1) {q : ℝ≥0∞} (hq : q ≠ 0) (hβq : (β : ℝ) ≤ 1 - ((n : ℝ) + 1) / q.toReal)
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hchart : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∃ (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ)
        (Kγ : ℝ≥0), e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ 1 γ ∧
        HolderWith Kγ α (fderiv ℝ γ) ∧
        ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Ω ↔ γ z.snd < z.fst))
    (lam Lam M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : W1p0 volume Ω 2}
      {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {f h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Ka KG Kh : ℝ≥0},
      UniformlyEllipticOn (closure (Ω : Set _)) a lam Lam →
      HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (closure (Ω : Set _)) →
      (Ka : ℝ) ≤ M → HolderOnWith KG α G (closure (Ω : Set _)) →
      MemLp f q (volume.restrict (Ω : Set _)) →
      AEStronglyMeasurable h (volume.restrict (Ω : Set _)) →
      morreyNormPow volume Ω 1 (n + α) h ≤ Kh →
      (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 (u : W1p volume Ω 2)
          (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        (∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          (∫ x in Ω, f x * φ x) + ∫ x in Ω, h x * φ x) →
      ∃ g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
        (W1p.gradient (u : W1p volume Ω 2) : EuclideanSpace ℝ (Fin (n + 1)) →
          EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[volume.restrict (Ω : Set _)] g ∧
        HolderOnWith (C * (KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal + Kh +
          ‖u‖)).toNNReal β g (closure (Ω : Set _)) ∧
        ∀ y ∈ closure (Ω : Set _),
          ‖g y‖ ≤ C * (KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal + Kh + ‖u‖) := by
  have hα : 0 < α := hβ.trans_le hβα
  obtain ⟨C, hC⟩ := exists_holderWith_and_setIntegral_inner_add_gradient_eq (n := n) hα hα1
  obtain ⟨A, hA, H⟩ := exists_holderOnWith_gradient_closure_of_isBounded hβ (hβα.trans_lt hα1)
    hβα hq hβq hΩ hchart lam Lam M
  refine ⟨A * (1 + C), by positivity,
    fun {u a G f h Ka KG Kh} hell hKa hKaM hKG hf hh hhM hu => ?_⟩
  obtain ⟨Hf, hHf, hHeq⟩ := hC hΩ hh hhM
  -- `u` solves the equation with the field `G + H_f` and the scalar datum `f` alone.
  obtain ⟨g, hg, hghol, hgb⟩ := H hell hKa hKaM (hKG.add (hHf.holderOnWith _)) hf fun φ => by
    rw [hHeq (((hKG.continuousOn hα).mono subset_closure).locallyIntegrableOn
      Ω.isOpen.measurableSet), hu φ, add_right_comm]
  have hQ := mul_add_mul_add_add_le hA C.coe_nonneg KG.coe_nonneg Kh.coe_nonneg
    (ENNReal.toReal_nonneg (a := eLpNorm f q (volume.restrict (Ω : Set _))))
    (norm_nonneg u)
  refine ⟨g, hg, hghol.mono_const (Real.toNNReal_le_toNNReal ?_), fun y hy =>
    (hgb y hy).trans ?_⟩ <;> push_cast <;> exact hQ

/-! ### Normalizing the ellipticity constants

Dividing the coefficients `a` and the data `f`, `h`, `G` of `-∂ᵢ(aⁱʲ ∂ⱼu) = f + h - div G` by
`λ > 0` does not change the weak solutions, and turns the ellipticity constants `λ`, `Λ` into `1`,
`Λ / λ`. The three estimates above therefore hold with constants depending on `λ`
and `Λ` only through a bound `ratio` for `Λ / λ`, once the Hölder constant of `a` and the data are
measured relative to `λ`. The Morrey norm is homogeneous
(`TauCeti.MeasureTheory.morreyNormPow_smul_le`), so the bound on the Morrey norm of the datum is
divided by `λ` as well. -/

/-- The hypotheses of the estimates up to the boundary with a Morrey datum, for `(a, G, f, h)` with
ellipticity constants `λ ≤ Λ ≤ ratio · λ` on `closure Ω` and `K_a ≤ M λ`, give those for
`(λ⁻¹ a, λ⁻¹ G, λ⁻¹ f, λ⁻¹ h)` with constants `1`, `ratio` and `M`, and the data term of the
normalized equation is that of the original one divided by `λ`. -/
private theorem normalized_morrey_hypotheses {α : ℝ≥0} {q : ℝ≥0∞} {ratio M lam Lam : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {u : W1p volume Ω 2}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {f h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Ka KG Kh : ℝ≥0}
    (hell : UniformlyEllipticOn (closure (Ω : Set _)) a lam Lam) (hratio : Lam ≤ ratio * lam)
    (hKa : HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (closure (Ω : Set _)))
    (hKaM : (Ka : ℝ) ≤ M * lam) (hKG : HolderOnWith KG α G (closure (Ω : Set _)))
    (hf : MemLp f q (volume.restrict (Ω : Set _)))
    (hh : AEStronglyMeasurable h (volume.restrict (Ω : Set _)))
    (hhM : morreyNormPow volume Ω 1 (n + α) h ≤ Kh)
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      (∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
        (∫ x in Ω, f x * φ x) + ∫ x in Ω, h x * φ x) :
    UniformlyEllipticOn (closure (Ω : Set _)) (lam⁻¹ • a) 1 ratio ∧
      HolderOnWith (Ka * ‖lam⁻¹‖₊) α (fun x => matrixBilinearForm ((lam⁻¹ • a) x))
        (closure (Ω : Set _)) ∧
      ((Ka * ‖lam⁻¹‖₊ : ℝ≥0) : ℝ) ≤ M ∧
      HolderOnWith (KG * ‖lam⁻¹‖₊) α (lam⁻¹ • G) (closure (Ω : Set _)) ∧
      MemLp (lam⁻¹ • f) q (volume.restrict (Ω : Set _)) ∧
      AEStronglyMeasurable (lam⁻¹ • h) (volume.restrict (Ω : Set _)) ∧
      morreyNormPow volume Ω 1 (n + α) (lam⁻¹ • h) ≤ ↑(Kh * ‖lam⁻¹‖₊) ∧
      (∀ φ : 𝓓(Ω, ℝ), energyFormH1 (lam⁻¹ • a) 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        (∫ x in Ω, ⟪(lam⁻¹ • G) x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          (∫ x in Ω, (lam⁻¹ • f) x * φ x) + ∫ x in Ω, (lam⁻¹ • h) x * φ x) ∧
      ((KG * ‖lam⁻¹‖₊ : ℝ≥0) : ℝ) + (eLpNorm (lam⁻¹ • f) q (volume.restrict (Ω : Set _))).toReal +
          ((Kh * ‖lam⁻¹‖₊ : ℝ≥0) : ℝ) =
        (KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal + Kh) / lam := by
  have hlam := hell.pos
  refine ⟨hell.inv_smul_of_le_mul hratio, hKa.matrixBilinearForm_const_smul lam⁻¹,
    by simpa only [mul_one] using
      coe_mul_nnnorm_inv_mul_le_of_le_mul (s := 1) hlam (by rwa [mul_one]),
    hKG.smul lam⁻¹, hf.const_smul lam⁻¹, hh.const_smul lam⁻¹,
    by simpa only [ENNReal.rpow_one, ENNReal.coe_mul, eNorm_eq_nnNorm] using
      morreyNormPow_smul_le zero_le_one lam⁻¹ hhM,
    fun φ => by
      simpa only [smul_zero] using energyFormH1_smul_coefficients_eq_of_eq_add lam⁻¹ (hu φ), ?_⟩
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm]
  simp only [NNReal.coe_mul, coe_nnNorm, Real.norm_of_nonneg (inv_nonneg.2 hlam.le)]
  ring

/-- **Interior Schauder estimate with a datum in a Morrey space, normalized by the ellipticity
constant.** Let `0 < α < 1`. There is a constant `C`, depending only on `n`, `α`, a bound `ratio`
for the ellipticity ratio `Λ / λ` and a bound `M` for `R^α K_a / λ`, such that the following holds.
Let `Ω ⊆ ℝ^{n+1}` be open and let `u ∈ H¹(Ω)` be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` in
`Ω`, with `G` locally integrable on `Ω`. Let `S` be a set whose open `R`-thickening lies in `Ω`,
let `a` be uniformly elliptic with constants `λ ≤ Λ ≤ ratio · λ` at the points of `S`, and let `a`
and `G` be `α`-Hölder on the `R`-thickening of `S` with constants `K_a` and `K_G`, where
`K_a R^α ≤ M λ`. Let `f` be measurable and compactly supported, with Morrey norm
`‖f‖_{L^{1, n + α}(ℝ^{n+1})} ≤ K_f`. Then the precise representative of `∇u` is `α`-Hölder on `S`,
with constant `C ((K_G + K_f) / λ + R^{-(n+1)/2-α} ‖∇u‖_{L²(Ω)})`.

Compare `exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_of_morreyNormPow_le`,
whose constant depends on `λ`, `Λ` and a bound for `K_a R^α` separately. -/
theorem
    exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_of_morreyNormPow_le_of_le_mul
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {ratio M : ℝ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
      {u : W1p volume Omega 2}
      {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Ka KG Kf : ℝ≥0}
      {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} {R lam Lam : ℝ},
      UniformlyEllipticOn S a lam Lam → Lam ≤ ratio * lam →
      HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (thickening R S) →
      HolderOnWith KG α G (thickening R S) → (Ka : ℝ) * R ^ (α : ℝ) ≤ M * lam →
      LocallyIntegrableOn G Omega →
      AEStronglyMeasurable f → HasCompactSupport f → morreyNormPow volume univ 1 (n + α) f ≤ Kf →
      (∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
        (∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          ∫ x in Omega, f x * φ x) →
      0 < R → thickening R S ⊆ Omega →
        HolderOnWith (C * ((KG + Kf) / lam +
            R ^ (-(((n : ℝ) + 1) / 2 + α)) * ‖W1p.gradient u‖)).toNNReal
          α (preciseRepresentative volume
            (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))))
          S := by
  obtain ⟨C, hC, H⟩ :=
    exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_of_morreyNormPow_le
      (n := n) hα hα1 (lam := 1) (Lam := ratio) (M := M)
  refine ⟨C, hC, fun {Omega u a G f Ka KG Kf S R lam Lam} hell hratio haK hGK hM hGi hfi hfc
    hfM hu hR hRS => ?_⟩
  have hlam := hell.pos
  have hnorm : ‖lam⁻¹‖ = lam⁻¹ := Real.norm_of_nonneg (inv_nonneg.2 hlam.le)
  -- The estimate for `(a / λ, G / λ, f / λ)`, whose ellipticity constants are `1` and `ratio`.
  have h := H (Kf := Kf * ‖lam⁻¹‖₊) (hell.inv_smul_of_le_mul hratio)
    (haK.matrixBilinearForm_const_smul lam⁻¹) (hGK.smul lam⁻¹)
    (coe_mul_nnnorm_inv_mul_le_of_le_mul hlam hM) (hGi.smul lam⁻¹) (hfi.const_smul lam⁻¹)
    (HasCompactSupport.smul_left (f := fun _ => lam⁻¹) hfc)
    (by
      simpa only [ENNReal.rpow_one, ENNReal.coe_mul, eNorm_eq_nnNorm] using
        morreyNormPow_smul_le zero_le_one lam⁻¹ hfM)
    (fun φ => by
      simpa only [smul_zero] using energyFormH1_smul_coefficients_eq_of_eq lam⁻¹ (hu φ)) hR hRS
  have hQ : ((KG * ‖lam⁻¹‖₊ : ℝ≥0) : ℝ) + ((Kf * ‖lam⁻¹‖₊ : ℝ≥0) : ℝ) = (KG + Kf) / lam := by
    simp only [NNReal.coe_mul, coe_nnNorm, hnorm]
    ring
  rwa [hQ] at h

/-- **The `C^{1,β}` estimate near a boundary point with a datum in a Morrey space, normalized by the
ellipticity constant.** Let `x` be a frontier point of a bounded open set `Ω ⊆ ℝ^{n+1}`, near which
`Ω` is, in rigid coordinates centred at `x`, the region above the graph of a `C¹` function with
`α`-Hölder derivative, `0 < α < 1`. Let `0 < β ≤ α`, `0 < q ≤ ∞` and `β ≤ 1 - (n + 1) / q`, and fix
`ratio` and `M`. Then there is a ball `B(x, ρ)` and a constant `κ`, depending only on the chart,
`n`, `α`, `β`, `q`, `ratio` and `M`, with the following property. Let `a` be uniformly elliptic on
`closure Ω` with constants `λ ≤ Λ ≤ ratio · λ` and `α`-Hölder there with constant `K_a ≤ M λ`, let
`G` be `α`-Hölder on `closure Ω` with constant `K_G`, let `f ∈ L^q(Ω)`, and let `h` be a.e.-strongly
measurable on `Ω` with Morrey norm `‖h‖_{L^{1, n + α}(Ω)} ≤ K_h`. Then for every weak solution
`u ∈ H¹₀(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼu) = f + h - div G` in `Ω` the gradient `∇u` agrees almost everywhere on
`Ω ∩ B(x, ρ)` with a function that is `β`-Hölder with constant `κ Q` and bounded by `κ Q` on
`B(x, ρ) ∩ closure Ω`, where `Q = (K_G + ‖f‖_{L^q(Ω)} + K_h) / λ + ‖u‖_{H¹(Ω)}`.

Compare `exists_holderOnWith_gradient_ball_inter_closure_of_graph_of_morreyNormPow_le`, whose
constant depends on `λ`, `Λ` and a bound for `K_a` separately. -/
theorem exists_holderOnWith_gradient_ball_inter_closure_of_graph_of_morreyNormPow_le_of_le_mul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α β : ℝ≥0} (hβ : 0 < β) (hβα : β ≤ α) (hα1 : α < 1) {q : ℝ≥0∞} (hq : q ≠ 0)
    (hβq : (β : ℝ) ≤ 1 - ((n : ℝ) + 1) / q.toReal) {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {x : EuclideanSpace ℝ (Fin (n + 1))}
    {e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)}
    {γ : E → ℝ} {h₀ r₀ : ℝ} {Kγ : ℝ≥0} (hex : e x = 0) (hh₀ : 0 < h₀) (hr₀ : 0 < r₀)
    (hγ0 : γ 0 = 0) (hγ : ContDiff ℝ 1 γ) (hγK : HolderWith Kγ α (fderiv ℝ γ))
    (hgraph : ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Ω ↔ γ z.snd < z.fst)) (ratio M : ℝ) :
    ∃ ρ > 0, ∃ κ : ℝ≥0, ∀ {u : W1p0 volume Ω 2}
      {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {f h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Ka KG Kh : ℝ≥0} {lam Lam : ℝ},
      UniformlyEllipticOn (closure (Ω : Set _)) a lam Lam → Lam ≤ ratio * lam →
      HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (closure (Ω : Set _)) →
      (Ka : ℝ) ≤ M * lam → HolderOnWith KG α G (closure (Ω : Set _)) →
      MemLp f q (volume.restrict (Ω : Set _)) →
      AEStronglyMeasurable h (volume.restrict (Ω : Set _)) →
      morreyNormPow volume Ω 1 (n + α) h ≤ Kh →
      (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 (u : W1p volume Ω 2)
          (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        (∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          (∫ x in Ω, f x * φ x) + ∫ x in Ω, h x * φ x) →
      ∃ g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
        (W1p.gradient (u : W1p volume Ω 2) : EuclideanSpace ℝ (Fin (n + 1)) →
          EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[volume.restrict ((Ω : Set _) ∩ ball x ρ)] g ∧
        HolderOnWith (κ * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal + Kh) / lam +
          ‖u‖).toNNReal) β g (ball x ρ ∩ closure (Ω : Set _)) ∧
        ∀ y ∈ ball x ρ ∩ closure (Ω : Set _), ‖g y‖ ≤
          κ * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal + Kh) / lam + ‖u‖) := by
  obtain ⟨ρ, hρ, κ, H⟩ :=
    exists_holderOnWith_gradient_ball_inter_closure_of_graph_of_morreyNormPow_le hβ hβα hα1 hq
      hβq hΩ hex hh₀ hr₀ hγ0 hγ hγK hgraph 1 ratio M
  refine ⟨ρ, hρ, κ, fun {u a G f h Ka KG Kh lam Lam} hell hratio hKa hKaM hKG hf hh hhM hu => ?_⟩
  -- The estimate for `(a / λ, G / λ, f / λ, h / λ)`, whose ellipticity constants are `1` and
  -- `ratio`.
  obtain ⟨hell', hKa', hKaM', hKG', hf', hh', hhM', hu', hQ⟩ :=
    normalized_morrey_hypotheses hell hratio hKa hKaM hKG hf hh hhM hu
  obtain ⟨g, hg, hK, hM⟩ := H hell' hKa' hKaM' hKG' hf' hh' hhM' hu'
  rw [hQ] at hK hM
  exact ⟨g, hg, hK, hM⟩

/-- **The global Schauder estimate with a datum in a Morrey space, normalized by the ellipticity
constant.** Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,α}` boundary, `0 < α < 1`, as in
`exists_holderOnWith_gradient_closure_of_isBounded`. Let `0 < β ≤ α`, `0 < q ≤ ∞` and
`β ≤ 1 - (n + 1) / q`, and fix `ratio` and `M`. There is a constant `C`, depending only on `Ω`,
its charts, `n`, `α`, `β`, `q`, `ratio` and `M`, with the following property.

Let `u ∈ H¹₀(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = f + h - div G` weakly in `Ω`, where on `closure Ω` the
coefficient `a` is uniformly elliptic with constants `λ ≤ Λ ≤ ratio · λ` and `α`-Hölder with
constant `K_a ≤ M λ`, the field `G` is `α`-Hölder with constant `K_G`, `f ∈ L^q(Ω)`, and `h` is
a.e.-strongly measurable on `Ω` with Morrey norm `‖h‖_{L^{1, n + α}(Ω)} ≤ K_h`. Then `∇u` agrees
almost everywhere on `Ω` with a function that is `β`-Hölder on `closure Ω` with constant `C Q` and
bounded there by `C Q`, where `Q = (K_G + ‖f‖_{L^q(Ω)} + K_h) / λ + ‖u‖_{H¹(Ω)}`.

Compare `exists_holderOnWith_gradient_closure_of_isBounded_of_morreyNormPow_le`, whose constant
depends on `λ`, `Λ` and a bound for `K_a` separately. -/
theorem exists_holderOnWith_gradient_closure_of_isBounded_of_morreyNormPow_le_of_le_mul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {α β : ℝ≥0} (hβ : 0 < β)
    (hβα : β ≤ α) (hα1 : α < 1) {q : ℝ≥0∞} (hq : q ≠ 0)
    (hβq : (β : ℝ) ≤ 1 - ((n : ℝ) + 1) / q.toReal) {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hchart : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∃ (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ)
        (Kγ : ℝ≥0), e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ 1 γ ∧
        HolderWith Kγ α (fderiv ℝ γ) ∧
        ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Ω ↔ γ z.snd < z.fst))
    (ratio M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : W1p0 volume Ω 2}
      {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {f h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Ka KG Kh : ℝ≥0} {lam Lam : ℝ},
      UniformlyEllipticOn (closure (Ω : Set _)) a lam Lam → Lam ≤ ratio * lam →
      HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (closure (Ω : Set _)) →
      (Ka : ℝ) ≤ M * lam → HolderOnWith KG α G (closure (Ω : Set _)) →
      MemLp f q (volume.restrict (Ω : Set _)) →
      AEStronglyMeasurable h (volume.restrict (Ω : Set _)) →
      morreyNormPow volume Ω 1 (n + α) h ≤ Kh →
      (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 (u : W1p volume Ω 2)
          (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        (∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          (∫ x in Ω, f x * φ x) + ∫ x in Ω, h x * φ x) →
      ∃ g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
        (W1p.gradient (u : W1p volume Ω 2) : EuclideanSpace ℝ (Fin (n + 1)) →
          EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[volume.restrict (Ω : Set _)] g ∧
        HolderOnWith (C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal + Kh) / lam +
          ‖u‖)).toNNReal β g (closure (Ω : Set _)) ∧
        ∀ y ∈ closure (Ω : Set _), ‖g y‖ ≤
          C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal + Kh) / lam + ‖u‖) := by
  obtain ⟨C, hC, H⟩ := exists_holderOnWith_gradient_closure_of_isBounded_of_morreyNormPow_le hβ
    hβα hα1 hq hβq hΩ hchart 1 ratio M
  refine ⟨C, hC, fun {u a G f h Ka KG Kh lam Lam} hell hratio hKa hKaM hKG hf hh hhM hu => ?_⟩
  -- The estimate for `(a / λ, G / λ, f / λ, h / λ)`, whose ellipticity constants are `1` and
  -- `ratio`.
  obtain ⟨hell', hKa', hKaM', hKG', hf', hh', hhM', hu', hQ⟩ :=
    normalized_morrey_hypotheses hell hratio hKa hKaM hKG hf hh hhM hu
  obtain ⟨g, hg, hK, hM⟩ := H hell' hKa' hKaM' hKG' hf' hh' hhM' hu'
  rw [hQ] at hK hM
  exact ⟨g, hg, hK, hM⟩

/-! ### The interior estimate in scaled form -/

/-- **A local Morrey datum becomes a field datum on a ball.** Let `u ∈ H¹(Ω)` be a weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼu) = f + h - div G` in `Ω`, and let `B ⊆ Ω` be a bounded open set on which `G` is locally
integrable and `h` has Morrey norm `‖h‖_{L^{1, n + α}(B)} ≤ K_h`, `0 < α < 1`. Then there is a field
`H` on the whole space, `α`-Hölder with constant `C K_h`, such that the restriction of `u` to `B`
solves `-∂ᵢ(aⁱʲ ∂ⱼu) = f - div (G + H)` there. The constant `C` depends only on `n` and `α`, not on
the size of `B`. -/
private theorem exists_holderWith_and_energyFormH1_restrictL_eq {α : ℝ≥0} (hα : 0 < α)
    (hα1 : α < 1) :
    ∃ C : ℝ≥0, ∀ {Omega B : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hB : B ≤ Omega)
      {u : W1p volume Omega 2}
      {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {f h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Kh : ℝ≥0},
      Bornology.IsBounded (B : Set (EuclideanSpace ℝ (Fin (n + 1)))) →
      LocallyIntegrableOn G B →
      AEStronglyMeasurable h (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n + 1))))) →
      morreyNormPow volume B 1 (n + α) h ≤ Kh →
      (∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
        (∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          (∫ x in Omega, f x * φ x) + ∫ x in Omega, h x * φ x) →
      ∃ H : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
        HolderWith (C * Kh) α H ∧
        ∀ φ : 𝓓(B, ℝ), energyFormH1 a 0 0 (W1p.restrictL hB u) (W1p.ofTestFunctionₗ volume B 2 φ) =
          (∫ x in B, ⟪(G + H) x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
            ∫ x in B, f x * φ x := by
  obtain ⟨C, hC⟩ := exists_holderWith_and_setIntegral_inner_add_gradient_eq (n := n) hα hα1
  refine ⟨C, fun {Omega B} hB {u a G f h Kh} hBb hG hh hhM hu => ?_⟩
  obtain ⟨H, hH, hHeq⟩ := hC hBb hh hhM
  refine ⟨H, hH, fun φ => ?_⟩
  -- A test function on an open set `U` vanishes off `U`, so `∫_U k χ = ∫ k χ`.
  have hint {U : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (k : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      (χ : 𝓓(U, ℝ)) : ∫ x in U, k x * χ x = ∫ x, k x * χ x := by
    simpa only [smul_eq_mul, mul_comm] using
      setIntegral_smul_eq_integral_smul (μ := volume) (w := k) χ
  have hψ : ((TestFunction.monoCLM ℝ φ : 𝓓(Omega, ℝ)) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =
      φ := by
    rw [TestFunction.monoCLM_apply]; simp [hB]
  rw [energyFormH1_restrictL_ofTestFunctionₗ, hu, hHeq hG, hint f, hint f φ, hint h, hint h φ, hψ,
    φ.setIntegral_inner_gradient_eq_integral_inner_gradient G (φ.tsupport_subset.trans hB),
    φ.setIntegral_inner_gradient_eq_integral_inner_gradient G φ.tsupport_subset, add_right_comm]

/-- The bookkeeping of the constants for the normalized estimates: adding to `G` the field of the
Morrey datum, with Hölder constant `C K_h`, costs a factor `1 + C`. -/
private theorem add_mul_add_div_add_le {C KG Kh F U lam : ℝ} (hlam : 0 < lam) (hC : 0 ≤ C)
    (hKG : 0 ≤ KG) (hKh : 0 ≤ Kh) (hF : 0 ≤ F) (hU : 0 ≤ U) :
    (KG + C * Kh + F) / lam + U ≤ (1 + C) * ((KG + F + Kh) / lam + U) := by
  have h : 0 ≤ (Kh + C * (KG + F)) / lam + C * U := by positivity
  linear_combination h

/-- The bookkeeping of `add_mul_add_div_add_le` for the scaled estimate, where the Hölder constant
of the field enters with a weight `t`. -/
private theorem add_add_mul_div_le {C KG Kh F U t lam : ℝ} (hlam : 0 < lam) (hC : 0 ≤ C)
    (hKG : 0 ≤ KG) (hKh : 0 ≤ Kh) (hU : 0 ≤ U) (hF : 0 ≤ F) (ht : 0 ≤ t) :
    U + (F + t * (KG + C * Kh)) / lam ≤ (1 + C) * (U + (F + t * (KG + Kh)) / lam) := by
  have h := add_mul_add_div_add_le hlam hC (mul_nonneg ht hKG) (mul_nonneg ht hKh) hF hU
  linear_combination h

/-- **The interior Schauder estimate with a datum in a Morrey space, in scaled form.** Let
`0 < β ≤ α < 1`, let `0 < q ≤ ∞` and `β ≤ 1 - d/q`, where `d = n + 1` and `d/∞ = 0`. There is a
constant `C`, depending only on `n`, `α`, `β`, `q`, a bound `ratio` for the ellipticity ratio
`Λ / λ` and a bound `M` for `r^α K_a / λ`, such that the following holds. Let `Ω ⊆ ℝ^{n+1}` be open
and let `u ∈ H¹(Ω)` be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = f + h - div G` in `Ω`. Let
`B(x₀, 2r) ⊆ Ω`, let `a` be uniformly elliptic with constants `λ ≤ Λ ≤ ratio · λ` on `B(x₀, 2r)`,
let `a` and `G` be `α`-Hölder on `B(x₀, 2r)` with constants `K_a` and `K_G`, where
`r^α K_a ≤ M λ`, let `f ∈ L^q(B(x₀, 2r))`, and let `h` be a.e.-strongly measurable on `B(x₀, 2r)`
with Morrey norm `‖h‖_{L^{1, n + α}(B(x₀, 2r))} ≤ K_h`, that is
`∫_{B(x, s) ∩ B(x₀, 2r)} |h| ≤ K_h s^(n + α)` for `x ∈ B(x₀, 2r)` and `s > 0`. Write

`Q = r^{-d/2} ‖u‖_{L²(B(x₀, 2r))} + (r^{2-d/q} ‖f‖_{L^q(B(x₀, 2r))} + r^{1+α} (K_G + K_h)) / λ`.

Then the precise representative of `∇u` is `β`-Hölder on `B(x₀, r)` with constant
`C r^{-(1+β)} Q`, and `r ‖∇u(x)‖ ≤ C Q` for every `x ∈ B(x₀, r)`.

All data are measured on `B(x₀, 2r)` only, and every term of `Q` scales like `u` under
`u ↦ u(x₀ + r ·)`: the Morrey norm of `h` enters with the same power of `r` as the Hölder constant
of `G`. For `h = 0` this is
`exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le_of_le_mul`. With `f = 0`
and `q = ∞` it gives the full exponent `β = α` for a datum measured in the Morrey norm alone. -/
theorem exists_holderOnWith_preciseRepresentative_gradient_ball_of_morreyNormPow_le
    {α β : ℝ≥0} (hβ : 0 < β) (hβα : β ≤ α) (hα1 : α < 1) {q : ℝ≥0∞} (hq : q ≠ 0)
    (hβq : (β : ℝ) ≤ 1 - ((n : ℝ) + 1) / q.toReal) {ratio M : ℝ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
      {u : W1p volume Omega 2}
      {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {f h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Ka KG Kh : ℝ≥0}
      {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {r lam Lam : ℝ},
      UniformlyEllipticOn (ball x₀ (2 * r)) a lam Lam → Lam ≤ ratio * lam →
      HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (ball x₀ (2 * r)) →
      HolderOnWith KG α G (ball x₀ (2 * r)) → (Ka : ℝ) * r ^ (α : ℝ) ≤ M * lam →
      MemLp f q (volume.restrict (ball x₀ (2 * r))) →
      AEStronglyMeasurable h (volume.restrict (ball x₀ (2 * r))) →
      morreyNormPow volume (ball x₀ (2 * r)) 1 (n + α) h ≤ Kh →
      (∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
        (∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          (∫ x in Omega, f x * φ x) + ∫ x in Omega, h x * φ x) →
      0 < r → ball x₀ (2 * r) ⊆ Omega →
      HolderOnWith (C * r ^ (-(1 + (β : ℝ))) * (r ^ (-(((n : ℝ) + 1) / 2)) *
            √(∫ x in ball x₀ (2 * r), W1p.value u x ^ 2) +
          (r ^ (2 - ((n : ℝ) + 1) / q.toReal) *
            (eLpNorm f q (volume.restrict (ball x₀ (2 * r)))).toReal +
          r ^ (1 + (α : ℝ)) * (KG + Kh)) / lam)).toNNReal β
        (preciseRepresentative volume
          (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))))
        (ball x₀ r) ∧
      ∀ x ∈ ball x₀ r, r * ‖preciseRepresentative volume
          (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x‖ ≤
        C * (r ^ (-(((n : ℝ) + 1) / 2)) * √(∫ x in ball x₀ (2 * r), W1p.value u x ^ 2) +
          (r ^ (2 - ((n : ℝ) + 1) / q.toReal) *
            (eLpNorm f q (volume.restrict (ball x₀ (2 * r)))).toReal +
          r ^ (1 + (α : ℝ)) * (KG + Kh)) / lam) := by
  have hα : 0 < α := hβ.trans_le hβα
  obtain ⟨C, hC⟩ := exists_holderWith_and_energyFormH1_restrictL_eq (n := n) hα hα1
  obtain ⟨A, hA, hS⟩ :=
    exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le_of_le_mul (n := n) hβ
      (hβα.trans_lt hα1) hβα hq hβq (ratio := ratio) (M := M)
  refine ⟨A * (1 + C), by positivity, ?_⟩
  intro Omega u a G f h Ka KG Kh x₀ r lam Lam hell hratio haK hGK hM hf hh hhM hu hr hball
  have hlam := hell.pos
  let B : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball x₀ (2 * r), isOpen_ball⟩
  have hB : B ≤ Omega := hball
  -- The restriction of `u` to `B(x₀, 2r)` solves the equation with the field `G + H` and datum `f`.
  obtain ⟨H, hH, hu'⟩ := hC hB (B := B) isBounded_ball
    ((hGK.continuousOn hα).locallyIntegrableOn measurableSet_ball) hh hhM hu
  obtain ⟨hhol, hsup⟩ := hS (u := W1p.restrictL hB u) hell hratio haK
    (hGK.add (hH.holderOnWith _)) hM hf hu' hr subset_rfl
  -- The restriction has the same gradient on `B(x₀, r)` and the same values on `B(x₀, 2r)`.
  have hpr := W1p.eqOn_preciseRepresentative_gradient_restrictL hB u (s := ball x₀ r)
    (ball_subset_ball (by linarith))
  have hint : ∫ x in ball x₀ (2 * r), W1p.value (W1p.restrictL hB u) x ^ 2 =
      ∫ x in ball x₀ (2 * r), W1p.value u x ^ 2 :=
    integral_congr_ae ((W1p.value_restrictL_ae hB u).mono fun x hx => by simp only [hx])
  rw [hint] at hhol hsup
  have hQ := add_add_mul_div_le hlam C.coe_nonneg KG.coe_nonneg Kh.coe_nonneg
    (U := r ^ (-(((n : ℝ) + 1) / 2)) * √(∫ x in ball x₀ (2 * r), W1p.value u x ^ 2))
    (F := r ^ (2 - ((n : ℝ) + 1) / q.toReal) *
      (eLpNorm f q (volume.restrict (ball x₀ (2 * r)))).toReal)
    (t := r ^ (1 + (α : ℝ))) (by positivity) (by positivity) (by positivity)
  push_cast at hhol hsup
  refine ⟨(hhol.congr hpr).mono_const (Real.toNNReal_le_toNNReal ?_), fun x hx => ?_⟩
  · exact (mul_le_mul_of_nonneg_left hQ (by positivity)).trans_eq (by ring)
  · rw [← hpr hx]
    exact (hsup x hx).trans ((mul_le_mul_of_nonneg_left hQ hA).trans_eq (by ring))

/-- **The interior Schauder estimate with a datum in a Morrey space, in scaled form with the
supremum of `|u|`.** This is
`exists_holderOnWith_preciseRepresentative_gradient_ball_of_morreyNormPow_le` with the
scaled `L²` norm of `u` replaced by a bound `M_u` for `|u|` almost everywhere on `B(x₀, 2r)`: with
`d = n + 1` and the hypotheses there, the precise representative of `∇u` is `β`-Hölder on
`B(x₀, r)` with constant `C r^{-(1+β)} Q`, and `r ‖∇u(x)‖ ≤ C Q` on `B(x₀, r)`, where

`Q = M_u + (r^{2-d/q} ‖f‖_{L^q(B(x₀, 2r))} + r^{1+α} (K_G + K_h)) / λ`,

and `C` depends only on `n`, `α`, `β`, `q`, a bound `ratio` for `Λ / λ` and a bound `M` for
`r^α K_a / λ`. -/
theorem exists_holderOnWith_preciseRepresentative_gradient_ball_of_morreyNormPow_le_of_ae_abs_le
    {α β : ℝ≥0} (hβ : 0 < β) (hβα : β ≤ α) (hα1 : α < 1) {q : ℝ≥0∞} (hq : q ≠ 0)
    (hβq : (β : ℝ) ≤ 1 - ((n : ℝ) + 1) / q.toReal) {ratio M : ℝ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
      {u : W1p volume Omega 2}
      {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {f h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Ka KG Kh : ℝ≥0}
      {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {r Mu lam Lam : ℝ},
      UniformlyEllipticOn (ball x₀ (2 * r)) a lam Lam → Lam ≤ ratio * lam →
      HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (ball x₀ (2 * r)) →
      HolderOnWith KG α G (ball x₀ (2 * r)) → (Ka : ℝ) * r ^ (α : ℝ) ≤ M * lam →
      MemLp f q (volume.restrict (ball x₀ (2 * r))) →
      AEStronglyMeasurable h (volume.restrict (ball x₀ (2 * r))) →
      morreyNormPow volume (ball x₀ (2 * r)) 1 (n + α) h ≤ Kh →
      (∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
        (∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          (∫ x in Omega, f x * φ x) + ∫ x in Omega, h x * φ x) →
      (∀ᵐ x ∂volume.restrict (ball x₀ (2 * r)), |W1p.value u x| ≤ Mu) →
      0 < r → ball x₀ (2 * r) ⊆ Omega →
      HolderOnWith (C * r ^ (-(1 + (β : ℝ))) * (Mu +
          (r ^ (2 - ((n : ℝ) + 1) / q.toReal) *
            (eLpNorm f q (volume.restrict (ball x₀ (2 * r)))).toReal +
          r ^ (1 + (α : ℝ)) * (KG + Kh)) / lam)).toNNReal β
        (preciseRepresentative volume
          (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))))
        (ball x₀ r) ∧
      ∀ x ∈ ball x₀ r, r * ‖preciseRepresentative volume
          (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x‖ ≤
        C * (Mu + (r ^ (2 - ((n : ℝ) + 1) / q.toReal) *
            (eLpNorm f q (volume.restrict (ball x₀ (2 * r)))).toReal +
          r ^ (1 + (α : ℝ)) * (KG + Kh)) / lam) := by
  obtain ⟨C, hC, hmain⟩ :=
    exists_holderOnWith_preciseRepresentative_gradient_ball_of_morreyNormPow_le (n := n)
      hβ hβα hα1 hq hβq (ratio := ratio) (M := M)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 ^ (((n : ℝ) + 1) / 2) *
      √(volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := hc ▸ by positivity
  refine ⟨C * (c + 1), by positivity, ?_⟩
  intro Omega u a G f h Ka KG Kh x₀ r Mu lam Lam hell hratio haK hGK hM hf hh hhM hu hMu hr hball
  have hlam := hell.pos
  obtain ⟨hH, hsup⟩ := hmain hell hratio haK hGK hM hf hh hhM hu hr hball
  have hMu0 : 0 ≤ Mu :=
    nonneg_of_ae_restrict_abs_le (measure_ball_pos volume x₀ (by positivity)).ne' hMu
  -- The scaled `L²` term is at most `c M_u`.
  have hU := rpow_neg_mul_sqrt_setIntegral_le (n := n) hr hball hMu
  rw [← hc] at hU
  simpa only [add_zero] using holderOnWith_and_mul_norm_le_of_le_mul (B := 0) hC
    (t := r ^ (-(1 + (β : ℝ)))) (by positivity) hc0 hMu0 (by positivity) le_rfl hU
    (by simpa only [add_zero] using hH) (by simpa only [add_zero] using hsup)

/-! ### Well-posedness of the Dirichlet problem with a datum in a Morrey space -/

/-- Two functions in `H¹(Ω)` whose energy forms agree on test functions have energy forms that
agree on `H¹₀(Ω)`, for essentially bounded coefficients. -/
private theorem energyFormH1_eq_of_forall_testFunction
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (volume.restrict Ω))
    {u w : W1p volume Ω 2}
    (huw : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a b c u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      energyFormH1 a b c w (W1p.ofTestFunctionₗ volume Ω 2 φ)) (v : W1p0 volume Ω 2) :
    energyFormH1 a b c u (v : W1p volume Ω 2) = energyFormH1 a b c w (v : W1p volume Ω 2) := by
  simp only [← energyFormH1L_apply hcoeff] at huw ⊢
  exact w1p0Submodule_subset_of_isClosed
    (isClosed_eq (energyFormH1L hcoeff u).continuous (energyFormH1L hcoeff w).continuous) huw
    v.property

/-- **The Dirichlet problem for `c ≥ 0` on a `C^{1,α}` domain with a datum in a Morrey space is
well posed in `C^{1,β}`, with bounds by the data.** Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with
`C^{1,α}` boundary, `0 < α < 1`, as in
`existsUnique_energyFormH1_eq_and_norm_le_and_holderOnWith_gradient_closure`. Let `0 < β ≤ α`, let
`0 < q ≤ ∞` with `β ≤ 1 - (n + 1) / q`, and fix `ratio`, `M` and `Γ ≥ 0`. Then there is a constant
`C ≥ 0`, depending only on these data, with the following property.

Let `a` be uniformly elliptic with constants `λ ≤ Λ ≤ ratio · λ` and `α`-Hölder with constant
`K_a ≤ M λ` on `closure Ω`, let `c` be measurable with `0 ≤ c ≤ Γ λ` on `Ω`, let `G` be `α`-Hölder
with constant `K_G` on `closure Ω`, let `f ∈ L^q(Ω)`, and let `h` be a.e.-strongly measurable on
`Ω` with Morrey norm `‖h‖_{L^{1, n + α}(Ω)} ≤ K_h`. Let `g ∈ H¹(Ω)` have a gradient that agrees
almost everywhere on `Ω` with a function `Dg` that is `α`-Hölder with constant `K_g` and bounded by
`M_g` on `closure Ω`. Then there is exactly one `u ∈ H¹(Ω)` with `u - g ∈ H¹₀(Ω)` and

`∫_Ω ⟨a ∇u, ∇φ⟩ + ∫_Ω c u φ = ∫_Ω ⟨G, ∇φ⟩ + ∫_Ω f φ + ∫_Ω h φ` for every test function `φ`,

the weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) + c u = f + h - div G` in `Ω`, `u = g` on `∂Ω`. With

`Q = (K_G + ‖f‖_{L^q(Ω)} + K_h) / λ + K_g + M_g + Γ ‖g‖_{L^∞(Ω)}`

it is essentially bounded, it satisfies `|u - g| ≤ C Q` almost everywhere in `Ω` and
`‖u - g‖_{H¹(Ω)} ≤ C Q`, and `∇u` agrees almost everywhere on `Ω` with a function that is
`β`-Hölder on `closure Ω`, with Hölder constant and supremum at most `C Q`.

For `h = 0` this is `existsUnique_energyFormH1_eq_and_norm_le_and_holderOnWith_gradient_closure`,
with the equation tested against `H¹₀(Ω)`. Here it is tested against test functions, for which
`∫_Ω h φ` converges without further argument. Compare
`exists_holderOnWith_gradient_closure_of_isBounded_of_morreyNormPow_le_of_le_mul`, which assumes
zero boundary values and `c = 0`, and has `‖u‖_{H¹(Ω)}` in the bound. -/
theorem
    existsUnique_energyFormH1_eq_and_norm_le_and_holderOnWith_gradient_closure_of_morreyNormPow_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {α β : ℝ≥0} (hβ : 0 < β)
    (hβα : β ≤ α) (hα1 : α < 1) {q : ℝ≥0∞} (hq : q ≠ 0)
    (hβq : (β : ℝ) ≤ 1 - ((n : ℝ) + 1) / q.toReal)
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hchart : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∃ (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ)
        (Kγ : ℝ≥0), e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ 1 γ ∧
        HolderWith Kγ α (fderiv ℝ γ) ∧
        ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Ω ↔ γ z.snd < z.fst))
    (ratio M : ℝ) (Γ : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g : W1p volume Ω 2}
      {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {c f h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
      {G Dg : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {Ka KG Kh Kg Mg : ℝ≥0} {lam Lam : ℝ},
      UniformlyEllipticOn (closure (Ω : Set _)) a lam Lam → Lam ≤ ratio * lam →
      HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (closure (Ω : Set _)) →
      (Ka : ℝ) ≤ M * lam → AEStronglyMeasurable c (volume.restrict (Ω : Set _)) →
      (∀ x ∈ (Ω : Set _), 0 ≤ c x) → (∀ x ∈ (Ω : Set _), c x ≤ Γ * lam) →
      HolderOnWith KG α G (closure (Ω : Set _)) → MemLp f q (volume.restrict (Ω : Set _)) →
      AEStronglyMeasurable h (volume.restrict (Ω : Set _)) →
      morreyNormPow volume Ω 1 (n + α) h ≤ Kh →
      ⇑(W1p.gradient g) =ᵐ[volume.restrict Ω] Dg →
      HolderOnWith Kg α Dg (closure (Ω : Set _)) → (∀ y ∈ closure (Ω : Set _), ‖Dg y‖ ≤ Mg) →
      (∃! u : W1p volume Ω 2, u - g ∈ w1p0Submodule volume Ω 2 ∧
        ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 c u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
          (∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
            (∫ x in Ω, f x * φ x) + ∫ x in Ω, h x * φ x) ∧
      ∀ u : W1p volume Ω 2, u - g ∈ w1p0Submodule volume Ω 2 →
        (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 c u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
          (∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
            (∫ x in Ω, f x * φ x) + ∫ x in Ω, h x * φ x) →
        MemLp (W1p.value u) ⊤ (volume.restrict (Ω : Set _)) ∧
        (∀ᵐ x ∂volume.restrict (Ω : Set _), |W1p.value u x - W1p.value g x| ≤
          C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal + Kh) / lam + Kg + Mg +
          Γ * (eLpNorm (W1p.value g) ⊤ (volume.restrict (Ω : Set _))).toReal)) ∧
        ‖u - g‖ ≤ C *
          ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal + Kh) / lam + Kg + Mg +
          Γ * (eLpNorm (W1p.value g) ⊤ (volume.restrict (Ω : Set _))).toReal) ∧
        ∃ g' : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
          ⇑(W1p.gradient u) =ᵐ[volume.restrict Ω] g' ∧
          HolderOnWith
            (C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal + Kh) / lam + Kg + Mg +
              Γ * (eLpNorm (W1p.value g) ⊤ (volume.restrict (Ω : Set _))).toReal)).toNNReal
            β g' (closure (Ω : Set _)) ∧
          ∀ y ∈ closure (Ω : Set _), ‖g' y‖ ≤
            C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal + Kh) / lam + Kg + Mg +
          Γ * (eLpNorm (W1p.value g) ⊤ (volume.restrict (Ω : Set _))).toReal) := by
  have hα : 0 < α := hβ.trans_le hβα
  obtain ⟨C, hC⟩ := exists_holderWith_and_setIntegral_inner_add_gradient_eq (n := n) hα hα1
  obtain ⟨A, hA, H⟩ := existsUnique_energyFormH1_eq_and_norm_le_and_holderOnWith_gradient_closure
    hβ (hβα.trans_lt hα1) hβα hq hβq hΩ hchart ratio M Γ
  refine ⟨A * (1 + C), by positivity, fun {g a c f h G Dg Ka KG Kh Kg Mg lam Lam} hell hratio hKa
    hKaM hc hc0 hcΓ hG hf hh hhM hgD hDg hMg => ?_⟩
  have hlam := hell.pos
  obtain ⟨Hf, hHf, hHeq⟩ := hC hΩ hh hhM
  have hGi : LocallyIntegrableOn G Ω :=
    ((hG.continuousOn hα).mono subset_closure).locallyIntegrableOn Ω.isOpen.measurableSet
  have hellΩ := hell.mono_set (subset_closure (s := (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
  have hcoeff := memLp_energyIntegrand_of_bounds (b := 0) (beta := 0) hellΩ.upper_nonneg
    (aestronglyMeasurable_of_holderOnWith_matrixBilinearForm Ω.isOpen.measurableSet subset_closure
      hα hKa) aestronglyMeasurable_const hc (fun _x hx eta xi => hellΩ.upper_bound hx eta xi)
    (fun _ _ => by simp) fun x hx => (Real.norm_of_nonneg (hc0 x hx)).trans_le (hcΓ x hx)
  -- The problem with the field `G + H_f` and the scalar datum `f` alone, tested against `H¹₀(Ω)`.
  obtain ⟨⟨u₀, ⟨hu₀g, hu₀⟩, huniq⟩, hest⟩ :=
    H hell hratio hKa hKaM hc hc0 hcΓ (hG.add (hHf.holderOnWith _)) hf hgD hDg hMg
  have hu₀φ (φ : 𝓓(Ω, ℝ)) := (energyFormH1_ofTestFunctionₗ_eq_add_of_forall_w1p0 hu₀ φ).trans (by
    rw [hHeq hGi, add_right_comm])
  -- A solution tested against test functions has the same energy form as `u₀` on `H¹₀(Ω)`.
  refine ⟨⟨u₀, ⟨hu₀g, hu₀φ⟩, fun u hu => huniq u ⟨hu.1, fun v =>
    (energyFormH1_eq_of_forall_testFunction hcoeff (fun φ => (hu.2 φ).trans (hu₀φ φ).symm) v).trans
      (hu₀ v)⟩⟩, fun u hug hu => ?_⟩
  obtain ⟨hinf, hdiff, hnorm, g', hg', hhol, hsup⟩ := hest u hug fun v =>
    (energyFormH1_eq_of_forall_testFunction hcoeff (fun φ => (hu φ).trans (hu₀φ φ).symm) v).trans
      (hu₀ v)
  have hQ := mul_le_mul_of_nonneg_left (add_mul_add_div_add_le hlam C.coe_nonneg KG.coe_nonneg
    Kh.coe_nonneg (ENNReal.toReal_nonneg (a := eLpNorm f q (volume.restrict (Ω : Set _))))
    (U := Kg + Mg + Γ * (eLpNorm (W1p.value g) ⊤ (volume.restrict (Ω : Set _))).toReal)
    (by positivity)) hA
  rw [← mul_assoc] at hQ
  simp only [← add_assoc] at hQ
  push_cast at hdiff hnorm hhol hsup
  exact ⟨hinf, hdiff.mono fun x hx => hx.trans hQ, hnorm.trans hQ, g', hg',
    hhol.mono_const (Real.toNNReal_le_toNNReal hQ), fun y hy => (hsup y hy).trans hQ⟩

end PDE

end TauCeti
