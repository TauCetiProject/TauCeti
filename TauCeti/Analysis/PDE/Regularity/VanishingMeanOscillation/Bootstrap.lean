/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.Localization
public import TauCeti.MeasureTheory.Function.MemLpLoc
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Matrix.EuclideanLin.BoundedMeanOscillation
import TauCeti.Analysis.Matrix.EuclideanLin.Measurable
import TauCeti.Analysis.PDE.DirichletProblem.WholeSpace
import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.Basic
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Sobolev
import TauCeti.Analysis.Sobolev.W1p.Exponent
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.Ball
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Interior `W^{1,r}` regularity of `W^{1,p}` solutions for VMO coefficients

Let `a` be a measurable coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants
`0 < λ ≤ Λ`, neither symmetric nor continuous in general, whose VMO modulus `η_a(r₀)`
(`TauCeti.vmoModulus`) at a radius `r₀` is at most a threshold `δ`. Let `1 < p < ∞` and let
`u ∈ W^{1,p}(Ω)` be a local weak solution of

`-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` in `Ω`,

that is `∫_Ω ⟨∇φ, a ∇u⟩ = ∫_Ω f φ + ∫_Ω ⟪G, ∇φ⟫` for every test function `φ` on `Ω`. This file
proves that `u` is as regular as the data allow, whatever the exponent `p > 1` it starts from: if
`f, G ∈ Lʳ(B(x₀, R))`, `r < ∞`, on a ball `B(x₀, R) ⊆ Ω` with `R ≤ r₀`, then `u` and `∇u` lie in
`Lʳ(B(x₀, θ R))` for every `θ < 1`, and

`‖∇u‖_{Lʳ(B(x₀, θ R))} ≤ C (‖G‖_{Lʳ(B(x₀, R))} + R ‖f‖_{Lʳ(B(x₀, R))} +
  |B(x₀, R)|^(1/r - 1/p) ‖∇u‖_{Lᵖ(B(x₀, R))})`,

with `C` and `δ` depending only on `n`, `p`, `r`, `θ`, `λ` and `Λ`
(`TauCeti.PDE.exists_memLp_gradient_ball_and_eLpNorm_le_of_vmoModulus_le_of_w1p`). For coefficients
of vanishing mean oscillation the threshold is reached below some radius, so `u` and `∇u` lie in
`Lʳ_loc(Ω)` as soon as `f` and `G` do
(`TauCeti.PDE.memLpLoc_value_and_memLpLoc_gradient_of_memVMO`).

For `p < 2` the solution need not have locally finite energy, and the integrability of `∇u` cannot
be reached by testing the equation with `u`. The case `r = 2` says that such a solution lies in
`H¹_loc(Ω)` when `f, G ∈ L²_loc(Ω)`. This fails for general bounded measurable coefficients:
Serrin's example is a solution in `W^{1,p}`, for some `p < 2`, of an equation without data that is
not in `H¹_loc`. The corresponding results already available are the regularity of solutions in
`H¹(Ω)`, for `2 < r < ∞`
(`TauCeti.PDE.exists_memLp_gradient_ball_and_eLpNorm_le_of_vmoModulus_le`), and the a priori
estimate at the exponent `r = p`
(`TauCeti.PDE.exists_eLpNorm_gradient_ball_le_of_vmoModulus_le_of_w1p`).

## The argument

* **A gain on the whole space.** Let `v ∈ W^{1,p}(ℝ^{n+1})` solve
  `-∂ᵢ(aⁱʲ ∂ⱼv) + κ v = f₁ + f₂ - div G`, where `f₂` lies only in `Lᵖ` and vanishes off a ball of
  radius `R`, and let `1/p - 1/r < 1/(n + 1)`. The norm of `∇v` in `Lʳ` is tested against bounded
  data `(g, H)`. The adjoint solution `w` with these data is a finite-energy solution, so Krylov's
  theorem puts it in `W^{1,r'}` and in `W^{1,p'}`, with an estimate in `W^{1,r'}`. Reciprocity turns
  the pairing of `v` with `(g, H)` into the pairing of `w` with the data of `v`, and the Sobolev
  inequality bounds `w` in `L^{p'}` on the ball, where it is paired with `f₂`
  (`TauCeti.PDE.exists_eLpNorm_gradient_add_sqrt_mul_eLpNorm_value_le_of_add_of_vmoModulus_le`).
* **One step.** For a cutoff `ζ` between `B(x₀, θ R)` and `B(x₀, R)` and the average `m` of `u`, the
  function `ζ (u - m)` solves a shifted equation on the whole space, whose data contain `∇u` only
  in the scalar term `-⟨∇ζ, a ∇u⟩ ∈ Lᵖ`; this is the term `f₂`. The other data are bounded in `Lʳ`,
  by the Sobolev–Poincaré inequality for `u - m`. With the shift `κ = (4 / R)²` every term scales
  as in the estimate above.
* **Iteration.** The gap `1/p - 1/r` is divided into finitely many steps of size less than
  `1/(n + 1)`, on concentric balls whose radii are in a fixed ratio.

## Main declarations

* `TauCeti.PDE.exists_eLpNorm_gradient_add_sqrt_mul_eLpNorm_value_le_of_add_of_vmoModulus_le`: the
  gain of integrability for the shifted equation on the whole space.
* `TauCeti.PDE.exists_memLp_gradient_ball_and_eLpNorm_le_of_vmoModulus_le_of_w1p`: interior
  `W^{1,r}` regularity of `W^{1,p}` solutions, for coefficients of small mean oscillation below a
  radius.
* `TauCeti.PDE.exists_memLp_gradient_ball_and_eLpNorm_le_of_memVMO_of_w1p`: the same for
  coefficients of vanishing mean oscillation, below a radius depending on the coefficients.
* `TauCeti.PDE.memLpLoc_value_and_memLpLoc_gradient_of_memVMO`: the local statement on `Ω`.
* `TauCeti.PDE.exists_memLp_gradient_ball_and_eLpNorm_le_of_vmoModulus_le_of_w1p_of_le_mul` and
  `TauCeti.PDE.exists_memLp_gradient_ball_and_eLpNorm_le_of_memVMO_of_w1p_of_le_mul`: the two
  estimates with constants depending on `λ` and `Λ` only through a bound for `Λ / λ`.

## References

* N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Comm. Partial
  Differential Equations **32** (2007), 453–475, Theorem 2.8.
* G. Di Fazio, *Lᵖ estimates for divergence form elliptic equations with discontinuous
  coefficients*, Boll. Un. Mat. Ital. A (7) **10** (1996), 409–420, Theorem 2.1.
* P. Auscher, M. Qafsaoui, *Observations on `W^{1,p}` estimates for divergence elliptic equations
  with VMO coefficients*, Boll. Un. Mat. Ital. B (8) **5** (2002), 487–509, Theorem 1.1.
* J. Serrin, *Pathological solutions of elliptic differential equations*, Ann. Scuola Norm. Sup.
  Pisa (3) **18** (1964), 385–387.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module Set TopologicalSpace Matrix
open scoped ENNReal NNReal ContDiff Distributions Gradient InnerProductSpace Topology

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

section WholeSpace

/-- **The Sobolev inequality on a ball, in Krylov's norms.** Let `1 ≤ q ≤ s < ∞` with
`d = 1/q - 1/s < 1/(n + 1)`, and let `κ ≥ 16 / R²`. If `w ∈ H¹(ℝ^{n+1})` has value and gradient in
`L^q`, then on `B = B(x₀, R)`

`‖w‖_{Lˢ(B)} ≤ (K + 1) R |B|^(-d) (‖∇w‖_{L^q} + √κ ‖w‖_{L^q})`,

with the Sobolev–Poincaré constant `K`. The bound on `κ` gives `1 ≤ R √κ`, so that the zero-order
term of the Sobolev inequality is absorbed by the shift. -/
private theorem eLpNorm_value_ball_le_of_shift {q s : ℝ≥0∞} [Fact (1 ≤ q)] (hqs : q ≤ s)
    (hs_top : s ≠ ⊤) {d : ℝ} (hd : q.toReal⁻¹ - s.toReal⁻¹ = d) (hdn : d < ((n : ℝ) + 1)⁻¹)
    {w : W1p volume (⊤ : Opens E) 2} (hg : MemLp (W1p.gradient w : E → E) q volume)
    (hv : MemLp (W1p.value w : E → ℝ) q volume) {x₀ : E} {R κ : ℝ} (hR : 0 < R)
    (hκ : 16 / R ^ 2 ≤ κ) :
    eLpNorm (W1p.value w : E → ℝ) s (volume.restrict (ball x₀ R)) ≤
      ((sobolevPoincareConst (n + 1) d).toNNReal + 1 : ℝ≥0) *
        (ENNReal.ofReal R * volume (ball x₀ R) ^ (-d)) *
          (eLpNorm (W1p.gradient w : E → E) q volume +
            ENNReal.ofReal √κ * eLpNorm (W1p.value w : E → ℝ) q volume) := by
  set K := (sobolevPoincareConst (n + 1) d).toNNReal
  -- The Sobolev inequality, for `w` as an element of `W^{1,q}`.
  obtain ⟨w', hv', hg'⟩ := W1p.exists_value_gradient_ae_eq_of_memLp (p := q) w
    (by simpa using hv) (by simpa using hg)
  simp only [Opens.coe_top, Measure.restrict_univ] at hv' hg'
  have hS := W1p.eLpNorm_value_le_of_ball_subset (s := s.toNNReal) (δ := d)
    (ne_top_of_le_ne_top hs_top hqs) le_rfl (by rwa [ENNReal.coe_toNNReal hs_top])
    (by rwa [ENNReal.coe_toNNReal_eq_toReal]) (by simpa using hdn) hR
    (subset_univ (ball x₀ R)) w'
  rw [ENNReal.coe_toNNReal hs_top, eLpNorm_congr_ae (ae_restrict_of_ae hv'),
    eLpNorm_congr_ae (ae_restrict_of_ae hg'), eLpNorm_congr_ae (ae_restrict_of_ae hv'),
    finrank_euclideanSpace_fin, ENNReal.ofReal_mul' hR.le] at hS
  have hone : (1 : ℝ≥0∞) ≤ ENNReal.ofReal R * ENNReal.ofReal √κ := by
    rw [← ENNReal.ofReal_mul hR.le, ENNReal.one_le_ofReal]
    have h4 : 4 / R ≤ √κ := Real.le_sqrt_of_sq_le (by rw [div_pow]; norm_num; exact hκ)
    calc (1 : ℝ) ≤ R * (4 / R) := by field_simp; norm_num
      _ ≤ R * √κ := by gcongr
  set A := eLpNorm (W1p.gradient w : E → E) q volume
  set B := eLpNorm (W1p.value w : E → ℝ) q volume
  set ρ := ENNReal.ofReal R
  set σ := ENNReal.ofReal √κ
  calc _ ≤ volume (ball x₀ R) ^ (-d) * (K * ρ * A + ρ * σ * B) := by
        refine hS.trans ?_
        gcongr
        · exact (ENNReal.ofNNReal_toNNReal _).ge
        · exact eLpNorm_mono_measure _ Measure.restrict_le_self
        · exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
            (le_mul_of_one_le_left zero_le hone)
    _ ≤ volume (ball x₀ R) ^ (-d) * (K * ρ * A + ρ * σ * B + (ρ * A + K * ρ * σ * B)) :=
        mul_le_mul_right le_self_add _
    _ = _ := by
        push_cast
        ring

/-- **The adjoint solutions.** Let `1 < p ≤ r < ∞` with `1/p - 1/r < 1/(n + 1)`, and let `p'` and
`r'` be the conjugate exponents, so `r' ≤ p'`. For bounded data `g`, `H` in every `Lˢ`, the adjoint
problem `-∂ᵢ((aᵀ)ⁱʲ ∂ⱼw) + κ w = g - div H` has a solution `w ∈ H¹(ℝ^{n+1})` whose value and
gradient lie in `L^{p'}`, and which is bounded in Krylov's norms at the exponent `r'`, with
`D = ‖H‖_{L^{r'}} + κ^{-1/2} ‖g‖_{L^{r'}}`, by `C D`. On a ball `B` of radius `R ≤ r₀` with
`κ ≥ 16 / R²` its `L^{p'}` norm is at most `C R |B|^(1/r - 1/p) D`, by the Sobolev inequality. -/
private theorem exists_adjoint_solution {p r : ℝ≥0∞} (hp : 1 < p) (hpr : p ≤ r) (hr_top : r ≠ ⊤)
    (hgap : p.toReal⁻¹ - r.toReal⁻¹ < ((n : ℝ) + 1)⁻¹) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ κ R : ℝ} (x₀ : E), 0 < R → R ≤ r₀ →
        16 / R ^ 2 ≤ κ → AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam →
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤ ENNReal.ofReal δ →
        ∀ (g : E → ℝ) (H : E → E), (∀ s : ℝ≥0∞, MemLp g s volume) →
          (∀ s : ℝ≥0∞, MemLp H s volume) →
          ∃ w : W1p volume (⊤ : Opens E) 2,
            (∀ φ : 𝓓((⊤ : Opens E), ℝ),
              energyFormH1 (fun x => (a x)ᵀ) 0 (fun _ => κ) w (W1p.ofTestFunctionₗ volume ⊤ 2 φ) =
                ∫ x, g x * φ x ∂volume + ∫ x, ⟪H x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume) ∧
            MemLp (W1p.gradient w : E → E) p.conjExponent volume ∧
            MemLp (W1p.value w : E → ℝ) p.conjExponent volume ∧
            eLpNorm (W1p.gradient w : E → E) r.conjExponent volume +
                ENNReal.ofReal √κ * eLpNorm (W1p.value w : E → ℝ) r.conjExponent volume ≤
              C * (eLpNorm H r.conjExponent volume +
                ENNReal.ofReal (√κ)⁻¹ * eLpNorm g r.conjExponent volume) ∧
            eLpNorm (W1p.value w : E → ℝ) p.conjExponent (volume.restrict (ball x₀ R)) ≤
              C * (ENNReal.ofReal R * volume (ball x₀ R) ^ (r.toReal⁻¹ - p.toReal⁻¹)) *
                (eLpNorm H r.conjExponent volume +
                  ENNReal.ofReal (√κ)⁻¹ * eLpNorm g r.conjExponent volume) := by
  have hr : 1 < r := hp.trans_le hpr
  have hp't : p.conjExponent ≠ ⊤ := ENNReal.conjExponent_ne_top hp
  have : Fact (1 ≤ r.conjExponent) := ⟨(ENNReal.one_lt_conjExponent hr_top).le⟩
  have hd : r.conjExponent.toReal⁻¹ - p.conjExponent.toReal⁻¹ = p.toReal⁻¹ - r.toReal⁻¹ := by
    rw [ENNReal.inv_toReal_conjExponent hr.le, ENNReal.inv_toReal_conjExponent hp.le]
    ring
  obtain ⟨C, δ₁, hδ₁, hK₁⟩ :=
    exists_memLp_and_eLpNorm_gradient_add_sqrt_mul_eLpNorm_value_le_of_vmoModulus_le (n := n)
      (ENNReal.one_lt_conjExponent hr_top) (ENNReal.conjExponent_ne_top hr) lam Lam
  obtain ⟨_, δ₂, hδ₂, hK₂⟩ :=
    exists_memLp_and_eLpNorm_gradient_add_sqrt_mul_eLpNorm_value_le_of_vmoModulus_le (n := n)
      (ENNReal.one_lt_conjExponent (ne_top_of_le_ne_top hr_top hpr)) hp't lam Lam
  set K := (sobolevPoincareConst (n + 1) (p.toReal⁻¹ - r.toReal⁻¹)).toNNReal
  refine ⟨(K + 1) * C, min δ₁ δ₂, lt_min hδ₁ hδ₂,
    fun {a r₀ κ R} x₀ hR hRr₀ hκ ham hell hη g H hg hH => ?_⟩
  have hr₀ : 0 < r₀ := hR.trans_le hRr₀
  have hκ0 : 0 < κ := (by positivity : (0 : ℝ) < 16 / R ^ 2).trans_le hκ
  have hκ' : 16 / r₀ ^ 2 ≤ κ := le_trans (by gcongr) hκ
  have haT : AEStronglyMeasurable (fun x => (a x)ᵀ) volume :=
    (continuous_id.matrix_transpose).comp_aestronglyMeasurable ham
  have hηT : vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)ᵀ) volume r₀ ≤
      ENNReal.ofReal (min δ₁ δ₂) := (vmoModulus_toEuclideanCLM_transpose r₀).trans_le hη
  obtain ⟨w, hw, -⟩ :=
    hell.transpose.existsUnique_forall_energyFormH1_eq_of_pos haT hκ0 (hH 2) (hg 2)
  obtain ⟨hgr, hvr, hB⟩ := hK₁ hr₀ hκ' haT hell.transpose
    (hηT.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))) w H g (hH 2) (hg 2) (hH _) (hg _) hw
  obtain ⟨hgp, hvp, -⟩ := hK₂ hr₀ hκ' haT hell.transpose
    (hηT.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))) w H g (hH 2) (hg 2) (hH _) (hg _) hw
  have h1K : (C : ℝ≥0∞) ≤ ((K + 1) * C : ℝ≥0) := by
    exact_mod_cast le_mul_of_one_le_left zero_le le_add_self
  refine ⟨w, hw, hgp, hvp, hB.trans (by gcongr), ?_⟩
  refine (eLpNorm_value_ball_le_of_shift (ENNReal.conjExponent_le_conjExponent hpr) hp't hd hgap
    hgr hvr hR hκ).trans ((mul_le_mul_right hB _).trans_eq ?_)
  rw [neg_sub]
  push_cast
  ring

/-- **Gain of integrability for the shifted equation on the whole space.** Let `1 < p ≤ r < ∞` with
`1/p - 1/r < 1/(n + 1)`, and let `0 < λ ≤ Λ`. There are constants `C` and `δ > 0`, depending only on
`n`, `p`, `r`, `λ` and `Λ`, with the following property. Let `a` be a measurable coefficient matrix
on `ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`, not necessarily symmetric, whose VMO modulus
at the radius `r₀` is at most `δ`, let `0 < R ≤ r₀` and let `κ ≥ 16 / R²`. If
`u ∈ W^{1,p}(ℝ^{n+1})` solves

`-∂ᵢ(aⁱʲ ∂ⱼu) + κ u = f₁ + f₂ - div G`

weakly, with `f₁, f₂, G ∈ Lᵖ` and `f₂ = 0` off `B = B(x₀, R)`, then

`‖∇u‖_{Lʳ} + √κ ‖u‖_{Lʳ} ≤ C (‖G‖_{Lʳ} + κ^{-1/2} ‖f₁‖_{Lʳ} + R |B|^(1/r - 1/p) ‖f₂‖_{Lᵖ})`.

The norm of the datum `f₂` is taken in the space `Lᵖ` of the solution, and the other two in `Lʳ`. In
particular, for `f₂ = 0` a `W^{1,p}` solution with data in `Lᵖ ∩ Lʳ` is one in `W^{1,r}`. -/
theorem exists_eLpNorm_gradient_add_sqrt_mul_eLpNorm_value_le_of_add_of_vmoModulus_le {p r : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hpr : p ≤ r) (hr_top : r ≠ ⊤)
    (hgap : p.toReal⁻¹ - r.toReal⁻¹ < ((n : ℝ) + 1)⁻¹) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ κ R : ℝ} {x₀ : E}, 0 < R → R ≤ r₀ →
        16 / R ^ 2 ≤ κ → AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam →
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤ ENNReal.ofReal δ →
        ∀ (u : W1p volume (⊤ : Opens E) p) (G : E → E) (f₁ f₂ : E → ℝ), MemLp G p volume →
          MemLp f₁ p volume → MemLp f₂ p volume → (∀ x ∉ ball x₀ R, f₂ x = 0) →
          (∀ φ : 𝓓((⊤ : Opens E), ℝ), ∫ x, (matrixBilinearForm (a x) (∇ (φ : E → ℝ) x)
              (W1p.gradient u x) + κ * W1p.value u x * φ x) ∂volume =
            ∫ x, (f₁ x + f₂ x) * φ x ∂volume + ∫ x, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume) →
          eLpNorm (W1p.gradient u : E → E) r volume +
              ENNReal.ofReal √κ * eLpNorm (W1p.value u : E → ℝ) r volume ≤
            C * (eLpNorm G r volume + ENNReal.ofReal (√κ)⁻¹ * eLpNorm f₁ r volume +
              ENNReal.ofReal R * volume (ball x₀ R) ^ (r.toReal⁻¹ - p.toReal⁻¹) *
                eLpNorm f₂ p volume) := by
  obtain ⟨C, δ, hδ, hadj⟩ := exists_adjoint_solution (n := n) hp hpr hr_top hgap lam Lam
  refine ⟨2 * C, δ, hδ,
    fun {a r₀ κ R x₀} hR hRr₀ hκ ham hell hη u G f₁ f₂ hG hf₁ hf₂ hsupp hu => ?_⟩
  have hκ0 : 0 < κ := (by positivity : (0 : ℝ) < 16 / R ^ 2).trans_le hκ
  have : p.HolderConjugate p.conjExponent := .conjExponent hp.le
  have : r.HolderConjugate r.conjExponent := .conjExponent (hp.le.trans hpr)
  set V := ENNReal.ofReal R * volume (ball x₀ R) ^ (r.toReal⁻¹ - p.toReal⁻¹)
  set A := eLpNorm G r volume + ENNReal.ofReal (√κ)⁻¹ * eLpNorm f₁ r volume
  refine (eLpNorm_add_sqrt_mul_eLpNorm_le_of_forall_enorm_integral_le (q := r.conjExponent)
    (N := C * (A + V * eLpNorm f₂ p volume)) hκ0 (W1p.memLp_value u).aestronglyMeasurable
    (W1p.memLp_gradient u).aestronglyMeasurable fun g H hg hH => ?_).trans_eq
      (by push_cast; ring)
  obtain ⟨w, hw, hgw, hvw, hB, hBR⟩ := hadj x₀ hR hRr₀ hκ ham hell hη g H hg hH
  set D := eLpNorm H r.conjExponent volume + ENNReal.ofReal (√κ)⁻¹ *
    eLpNorm g r.conjExponent volume
  -- Reciprocity, and the two parts of the scalar datum.
  rw [integral_mul_add_integral_inner_eq_of_forall_transpose_of_w1p (ne_top_of_le_ne_top hr_top hpr)
    (ENNReal.conjExponent_ne_top hp) hell ham hG (hf₁.add hf₂) (hH _) (hg _) hu hgw hvw hw]
  have hsplit : ∫ x, (f₁ + f₂) x * W1p.value w x =
      (∫ x, f₁ x * W1p.value w x) + ∫ x in ball x₀ R, f₂ x * W1p.value w x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hsupp x hx, zero_mul],
      ← integral_add (f := fun x => f₁ x * W1p.value w x) (hf₁.integrable_mul hvw)
        (g := fun x => f₂ x * W1p.value w x) (hf₂.integrable_mul hvw)]
    simp only [Pi.add_apply, add_mul]
  rw [hsplit, add_right_comm]
  refine (eNorm_add_le _ _).trans ?_
  calc _ ≤ A * (C * D) + eLpNorm f₂ p volume * (C * V * D) := by
        refine add_le_add (enorm_integral_mul_add_integral_inner_le_of_shift hκ0 hB)
          ((enorm_integral_mul_le (p := p) (q := p.conjExponent)).trans ?_)
        gcongr
        exact Measure.restrict_le_self
    _ = _ := by ring

end WholeSpace

section Interior

variable (n) in
/-- **The interior gain of integrability from `p` to `r`** on concentric balls with ratio `θ` of
the radii: the property established by the main theorem of this file, for solutions in `W^{1,p}(Ω)`
with data in `Lʳ`. It is composed over finitely many exponents
(`TauCeti.PDE.InteriorGain.trans`). -/
private def InteriorGain (lam Lam : ℝ) (p r : ℝ≥0∞) [Fact (1 ≤ p)] (θ : ℝ) : Prop :=
  ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
    ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
      AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam →
      vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤ ENNReal.ofReal δ →
      ∀ {Ω : Opens E} {x₀ : E} {R : ℝ}, 0 < R → R ≤ r₀ → ball x₀ R ⊆ (Ω : Set E) →
      ∀ (u : W1p volume Ω p) (G : E → E) (f : E → ℝ),
        MemLp G r (volume.restrict (ball x₀ R)) → MemLp f r (volume.restrict (ball x₀ R)) →
        (∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, matrixBilinearForm (a x) (∇ φ x) (W1p.gradient u x) =
          (∫ x in Ω, f x * φ x) + ∫ x in Ω, ⟪G x, ∇ φ x⟫_ℝ) →
        MemLp (W1p.value u) r (volume.restrict (ball x₀ (θ * R))) ∧
        MemLp (W1p.gradient u) r (volume.restrict (ball x₀ (θ * R))) ∧
        eLpNorm (W1p.gradient u) r (volume.restrict (ball x₀ (θ * R))) ≤
          C * (eLpNorm G r (volume.restrict (ball x₀ R)) +
            ENNReal.ofReal R * eLpNorm f r (volume.restrict (ball x₀ R)) +
            volume (ball x₀ R) ^ (r.toReal⁻¹ - p.toReal⁻¹) *
              eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ R)))

/-- **The arithmetic of one step.** For the shift `κ = (4 / R)²`, the bounds of the data `H`, `f₁`,
`f₂` of the localized problem by the norms `Gn`, `Fn` of the data, `U` of `u - m` and `X` of `∇u`,
with a cutoff of gradient at most `c / R`, and the Sobolev–Poincaré bound `U ≤ K R V X`, combine
to a multiple of `Gn + R Fn + V X` that does not depend on `R`. -/
private theorem data_le {R c Λ : ℝ} (hR : 0 < R) (hc : 0 ≤ c) (hΛ : 0 ≤ Λ) (K : ℝ≥0)
    {Gn Fn U Hn F₁ F₂ V X : ℝ≥0∞} (hU : U ≤ K * ENNReal.ofReal R * (V * X))
    (hH : Hn ≤ Gn + ENNReal.ofReal (Λ * (c / R)) * U)
    (hF₁ : F₁ ≤ (Fn + ENNReal.ofReal ((4 / R) ^ 2) * U) + ENNReal.ofReal (c / R) * Gn)
    (hF₂ : F₂ ≤ ENNReal.ofReal (Λ * (c / R)) * X) :
    Hn + ENNReal.ofReal (√((4 / R) ^ 2))⁻¹ * F₁ + ENNReal.ofReal R * V * F₂ ≤
      (1 + c.toNNReal + (Λ * c).toNNReal * (K + 1) + 4 * K : ℝ≥0) *
        (Gn + ENNReal.ofReal R * Fn + V * X) := by
  rw [Real.sqrt_sq (by positivity), inv_div]
  have e1 : ENNReal.ofReal (Λ * (c / R)) * ENNReal.ofReal R = ENNReal.ofReal (Λ * c) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  have e2 : ENNReal.ofReal (R / 4) * ENNReal.ofReal ((4 / R) ^ 2) * ENNReal.ofReal R = 4 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_ofNat]
    congr 1
    field_simp
  have e3 : ENNReal.ofReal (R / 4) * ENNReal.ofReal (c / R) ≤ ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_mul_div_comm, mul_comm 4 R, mul_div_mul_left _ _ hR.ne']
    linarith
  have e4 : ENNReal.ofReal (R / 4) ≤ ENNReal.ofReal R := ENNReal.ofReal_le_ofReal (by linarith)
  set Y := V * X
  set ρ := ENNReal.ofReal R
  set α := ENNReal.ofReal (Λ * (c / R))
  set β := ENNReal.ofReal (R / 4)
  calc _ ≤ (Gn + α * (K * ρ * Y)) + β * ((Fn + ENNReal.ofReal ((4 / R) ^ 2) * (K * ρ * Y)) +
          ENNReal.ofReal (c / R) * Gn) + ρ * V * (α * X) := by
        gcongr
        · exact hH.trans (by gcongr)
        · exact hF₁.trans (by gcongr)
    _ = Gn + β * ENNReal.ofReal (c / R) * Gn + β * Fn +
          (α * ρ * (K + 1) + β * ENNReal.ofReal ((4 / R) ^ 2) * ρ * K) * Y := by
        simp only [Y]
        ring
    _ ≤ Gn + ENNReal.ofReal c * Gn + ρ * Fn + (ENNReal.ofReal (Λ * c) * (K + 1) + 4 * K) * Y := by
        rw [e1, e2]
        gcongr
    _ ≤ (Gn + ENNReal.ofReal c * Gn + ρ * Fn + (ENNReal.ofReal (Λ * c) * (K + 1) + 4 * K) * Y) +
          (ENNReal.ofReal c * (ρ * Fn + Y) + Y +
            (ENNReal.ofReal (Λ * c) * (K + 1) + 4 * K) * (Gn + ρ * Fn)) := le_self_add
    _ = _ := by
        push_cast
        simp only [ENNReal.ofNNReal_toNNReal]
        ring

/-- **The Sobolev–Poincaré inequality for the localization.** Let `1 ≤ p ≤ r < ∞` with
`1/p - 1/r < 1/(n + 1)`, let `u ∈ W^{1,p}(Ω)` and let `m` be its average over `V = B(x₀, R) ⊆ Ω`.
Then `u - m ∈ Lʳ(V)` and `‖u - m‖_{Lʳ(V)} ≤ K R |V|^(1/r - 1/p) ‖∇u‖_{Lᵖ(V)}`. -/
private theorem memLp_value_sub_and_eLpNorm_le {p r : ℝ≥0∞} [Fact (1 ≤ p)] (hpr : p ≤ r)
    (hr_top : r ≠ ⊤) (hgap : p.toReal⁻¹ - r.toReal⁻¹ < ((n : ℝ) + 1)⁻¹) {Ω : Opens E} {x₀ : E}
    {R : ℝ} (hR : 0 < R) (hball : ball x₀ R ⊆ (Ω : Set E)) (u : W1p volume Ω p) :
    MemLp (fun x => W1p.value u x - ⨍ y in ball x₀ R, W1p.value u y) r
        (volume.restrict (ball x₀ R)) ∧
      eLpNorm (fun x => W1p.value u x - ⨍ y in ball x₀ R, W1p.value u y) r
          (volume.restrict (ball x₀ R)) ≤
        (sobolevPoincareConst (n + 1) (p.toReal⁻¹ - r.toReal⁻¹)).toNNReal * ENNReal.ofReal R *
          (volume (ball x₀ R) ^ (r.toReal⁻¹ - p.toReal⁻¹) *
            eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ R))) := by
  have : IsFiniteMeasure (volume.restrict (ball x₀ R)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hgu := (Lp.memLp (W1p.gradient u)).mono_measure (Measure.restrict_mono hball le_rfl)
  have hVd := volume.addHaar_ball_rpow_ne_top x₀ hR (r.toReal⁻¹ - p.toReal⁻¹)
  have h := W1p.eLpNorm_value_sub_setAverage_le_of_ball_subset (s := r.toNNReal)
    (ne_top_of_le_ne_top hr_top hpr) le_rfl (by rwa [ENNReal.coe_toNNReal hr_top])
    (by rw [ENNReal.coe_toNNReal_eq_toReal]) (by simpa using hgap) hR hball u
  rw [ENNReal.coe_toNNReal hr_top, neg_sub, ENNReal.ofReal_mul' hR.le, mul_assoc,
    finrank_euclideanSpace_fin] at h
  exact ⟨memLp_iff_eLpNorm_of_isFiniteMeasure.2 (h.trans_lt (by finiteness)), h⟩

/-- **The localized problem.** Let `p ≤ r`, let `u ∈ W^{1,p}(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G`
weakly in `Ω`, and let `f`, `G` and `u - m` lie in `Lʳ(V)`, `V = B(x₀, R) ⊆ Ω`. For a cutoff `ζ`
supported in `V`, with `|ζ| ≤ 1`, `‖∇ζ‖ ≤ L` and `ζ = 1` on `B(x₀, s)`, the function `w = ζ (u - m)`
solves `-∂ᵢ(aⁱʲ ∂ⱼw) + κ w = f₁ + f₂ - div H` on the whole space, where

`f₁ = ζ f + κ ζ (u - m) + ⟪G, ∇ζ⟫`, `f₂ = -⟨∇ζ, a ∇u⟩` and `H = ζ G + (u - m) a ∇ζ`.

The data `f₁` and `H` are bounded in `Lʳ`; only `f₂`, which contains `∇u`, is merely in `Lᵖ`. -/
private theorem exists_localized_problem {p r : ℝ≥0∞} [Fact (1 ≤ p)] (hpr : p ≤ r)
    (hp_top : p ≠ ⊤) {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ham : AEStronglyMeasurable a volume) {Λ : ℝ} (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Λ)
    {Ω : Opens E} {x₀ : E} {R s : ℝ} (hsR : s ≤ R) (hball : ball x₀ R ⊆ (Ω : Set E))
    {u : W1p volume Ω p} {G : E → E} {f : E → ℝ} (hG : MemLp G r (volume.restrict (ball x₀ R)))
    (hf : MemLp f r (volume.restrict (ball x₀ R))) {m : ℝ}
    (hv : MemLp (fun x => W1p.value u x - m) r (volume.restrict (ball x₀ R)))
    (hu : ∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, matrixBilinearForm (a x) (∇ φ x) (W1p.gradient u x) =
      (∫ x in Ω, f x * φ x) + ∫ x in Ω, ⟪G x, ∇ φ x⟫_ℝ)
    {ζ : E → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) (hts : tsupport ζ ⊆ ball x₀ R)
    (hζabs : ∀ x, |ζ x| ≤ 1) (hζ1 : EqOn ζ 1 (closedBall x₀ s)) {L : ℝ} (hL : ∀ x, ‖∇ ζ x‖ ≤ L)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ (w : W1p volume (⊤ : Opens E) p) (H : E → E) (f₁ f₂ : E → ℝ),
      MemLp H p volume ∧ MemLp f₁ p volume ∧ MemLp f₂ p volume ∧ (∀ x ∉ ball x₀ R, f₂ x = 0) ∧
      (∀ φ : 𝓓((⊤ : Opens E), ℝ), ∫ x, (matrixBilinearForm (a x) (∇ φ x) (W1p.gradient w x) +
          κ * W1p.value w x * φ x) =
        (∫ x, (f₁ x + f₂ x) * φ x) + ∫ x, ⟪H x, ∇ φ x⟫_ℝ) ∧
      eLpNorm (W1p.gradient u) r (volume.restrict (ball x₀ s)) ≤
        eLpNorm (W1p.gradient w : E → E) r volume ∧
      eLpNorm H r volume ≤ eLpNorm G r (volume.restrict (ball x₀ R)) + ENNReal.ofReal (Λ * L) *
        eLpNorm (fun x => W1p.value u x - m) r (volume.restrict (ball x₀ R)) ∧
      eLpNorm f₁ r volume ≤ (eLpNorm f r (volume.restrict (ball x₀ R)) + ENNReal.ofReal κ *
          eLpNorm (fun x => W1p.value u x - m) r (volume.restrict (ball x₀ R))) +
        ENNReal.ofReal L * eLpNorm G r (volume.restrict (ball x₀ R)) ∧
      eLpNorm f₂ p volume ≤ ENNReal.ofReal (Λ * L) *
        eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ R)) := by
  set V := ball x₀ R
  have hVm : MeasurableSet V := measurableSet_ball
  have : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have : Fact (1 ≤ r) := ⟨hp1.trans hpr⟩
  have hgu : MemLp (W1p.gradient u : E → E) p (volume.restrict V) :=
    (Lp.memLp (W1p.gradient u)).mono_measure (Measure.restrict_mono hball le_rfl)
  have hgζ := ContDiff.continuous_gradient hζ (by simp)
  have hGp := hG.mono_exponent hpr
  have hfp := hf.mono_exponent hpr
  have hvp := hv.mono_exponent hpr
  obtain ⟨w, hwv, hwg⟩ := exists_w1p_top_ae_eq_indicator_cutoff hp_top u hball hζ hζc hts m
  -- The scalar datum of the cutoff equation, without and with only its term in `∇u`.
  set f₁ : E → ℝ := V.indicator fun y => ζ y * f y + κ * (ζ y * (W1p.value u y - m)) +
    (⟪G y, ∇ ζ y⟫_ℝ - matrixBilinearForm (a y) (∇ ζ y) 0)
  set f₂ : E → ℝ := V.indicator fun y =>
    ⟪(0 : E), ∇ ζ y⟫_ℝ - matrixBilinearForm (a y) (∇ ζ y) (W1p.gradient u y)
  have hf₁le {q : ℝ≥0∞} [Fact (1 ≤ q)] (hfq : MemLp f q (volume.restrict V))
      (hvq : MemLp (fun x => W1p.value u x - m) q (volume.restrict V))
      (hGq : MemLp G q (volume.restrict V)) :=
    eLpNorm_indicator_cutoff_scalar_datum_le (p := q) (g := fun _ => 0) ham hbd hVm hζ hζabs hL hκ
      hfq.aestronglyMeasurable hvq.aestronglyMeasurable hGq.aestronglyMeasurable
      aestronglyMeasurable_const
  have hf₂le := eLpNorm_indicator_inner_sub_matrixBilinearForm_le (q := p) (G := fun _ => 0) ham
    hbd hVm hgζ hL aestronglyMeasurable_const hgu.aestronglyMeasurable
  simp only [eLpNorm_fun_zero, mul_zero, add_zero, zero_add] at hf₁le hf₂le
  have hf₁p : MemLp f₁ p volume := (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp1).ne').2
    ((hf₁le hfp hvp hGp).trans_lt (by finiteness))
  have hf₂p : MemLp f₂ p volume :=
    memLp_indicator_inner_sub_matrixBilinearForm ham hbd hVm hgζ hL (memLp_const 0) hgu
  have hHp := memLp_indicator_smul_add_smul_toEuclideanCLM ham hbd hVm hζ.continuous hζabs hgζ hL
    hGp hvp
  have hadd : (V.indicator fun y => ζ y * f y + κ * (ζ y * (W1p.value u y - m)) +
      (⟪G y, ∇ ζ y⟫_ℝ - matrixBilinearForm (a y) (∇ ζ y) (W1p.gradient u y))) =
      fun x => f₁ x + f₂ x := by
    ext x
    by_cases hx : x ∈ V
    · simp only [f₁, f₂, indicator_of_mem hx, map_zero, inner_zero_left]
      ring
    · simp only [f₁, f₂, indicator_of_notMem hx, add_zero]
  have heq := integral_matrixBilinearForm_add_mul_cutoff_eq ham hbd hVm hball hGp hfp hu hζ hζc hts
    m κ (hadd ▸ hf₁p.add hf₂p) hHp hwv hwg
  rw [hadd] at heq
  have hlow := eLpNorm_indicator_le_of_ae_eq_indicator_cutoff (p := r) (S := univ) (V := V)
    (by rw [univ_inter, inter_eq_right.2 (ball_subset_ball hsR)]) u hζ1 m hwg
  rw [indicator_univ] at hlow
  exact ⟨w, _, f₁, f₂, hHp, hf₁p, hf₂p, fun x hx => indicator_of_notMem hx _, heq, hlow,
    eLpNorm_indicator_smul_add_smul_toEuclideanCLM_le ham hbd hVm hζ.continuous hζabs hgζ hL
      hG.aestronglyMeasurable hv.aestronglyMeasurable, hf₁le hf hv hG, hf₂le⟩

/-- **One step of the bootstrap.** If `1 < p ≤ r < ∞` and `1/p - 1/r < 1/(n + 1)`, the gradient of
a `W^{1,p}` solution gains integrability from `p` to `r` on every smaller concentric ball. -/
private theorem interiorGain_of_sub_lt {p r : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpr : p ≤ r)
    (hr_top : r ≠ ⊤) (hgap : p.toReal⁻¹ - r.toReal⁻¹ < ((n : ℝ) + 1)⁻¹) (lam Lam : ℝ) {θ : ℝ}
    (hθ : 0 < θ) (hθ1 : θ < 1) : InteriorGain n lam Lam p r θ := by
  obtain ⟨C, δ, hδ, hW⟩ :=
    exists_eLpNorm_gradient_add_sqrt_mul_eLpNorm_value_le_of_add_of_vmoModulus_le (n := n) hp hpr
      hr_top hgap lam Lam
  obtain ⟨c₀, hc₀, hcut⟩ : ∃ c : ℝ, 0 ≤ c ∧ ∀ (y : E) {s t : ℝ}, 0 ≤ s → s < t →
      ∃ ψ : E → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ range ψ ⊆ Icc 0 1 ∧
        EqOn ψ 1 (closedBall y s) ∧ tsupport ψ ⊆ ball y t ∧ ∀ x, ‖∇ ψ x‖ ≤ c / (t - s) :=
    exists_forall_contDiff_cutoff_ball
  set Λ := max Lam 0
  set c := c₀ / (1 - θ)
  have hc : 0 ≤ c := div_nonneg hc₀ (by linarith)
  set K := (sobolevPoincareConst (n + 1) (p.toReal⁻¹ - r.toReal⁻¹)).toNNReal
  refine ⟨C * (1 + c.toNNReal + (Λ * c).toNNReal * (K + 1) + 4 * K), δ, hδ,
    fun {a r₀} ham hell hη {Ω x₀ R} hR hRr hball u G f hG hf hu => ?_⟩
  have hbd (x : E) : ‖matrixBilinearForm (a x)‖ ≤ Λ :=
    (hell.opNorm_matrixBilinearForm_le (mem_univ x)).trans (le_max_left _ _)
  have hθR : θ * R < R := by nlinarith
  have hθV : volume.restrict (ball x₀ (θ * R)) ≤ volume.restrict (ball x₀ R) :=
    Measure.restrict_mono (ball_subset_ball hθR.le) le_rfl
  have : IsFiniteMeasure (volume.restrict (ball x₀ R)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (ball x₀ (θ * R))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hgu := (Lp.memLp (W1p.gradient u)).mono_measure (Measure.restrict_mono hball le_rfl)
  have hVd := volume.addHaar_ball_rpow_ne_top x₀ hR (r.toReal⁻¹ - p.toReal⁻¹)
  -- The oscillation of `u`, the cutoff, and the whole-space gain for the localized problem.
  obtain ⟨hv, hU⟩ := memLp_value_sub_and_eLpNorm_le hpr hr_top hgap hR hball u
  obtain ⟨ζ, hζ, hζc, hζr, hζ1, hts, hgrad⟩ := hcut x₀ (by positivity) hθR
  obtain ⟨w, H, f₁, f₂, hHp, hf₁p, hf₂p, hsupp, heq, hlow, hH, hf₁, hf₂⟩ :=
    exists_localized_problem hpr (ne_top_of_le_ne_top hr_top hpr) ham hbd hθR.le hball hG hf hv hu
      hζ hζc hts (fun x => abs_le.2 ⟨by linarith [(hζr ⟨x, rfl⟩).1], (hζr ⟨x, rfl⟩).2⟩) hζ1
      (L := c / R) (fun x => (hgrad x).trans_eq (by rw [div_div]; ring_nf)) (sq_nonneg (4 / R))
  have hKw := hW hR hRr (by rw [div_pow]; norm_num) ham hell hη w H f₁ f₂ hHp hf₁p hf₂p hsupp heq
  have hle := (hlow.trans (le_self_add.trans hKw)).trans (mul_le_mul_right
    (data_le hR hc (le_max_right _ _) K hU hH hf₁ hf₂) _)
  rw [← mul_assoc, ← ENNReal.coe_mul] at hle
  have hur : MemLp (W1p.value u : E → ℝ) r (volume.restrict (ball x₀ R)) :=
    (hv.add (memLp_const (⨍ y in ball x₀ R, W1p.value u y))).ae_eq
      (ae_of_all _ fun x => sub_add_cancel _ _)
  exact ⟨hur.mono_measure hθV,
    memLp_iff_eLpNorm_of_isFiniteMeasure.2 (hle.trans_lt (by finiteness)), hle⟩

/-- **Composing two estimates.** Let `s ≤ r` and `θ₁ < 1`, and let `V₁ = B(x₀, θ₁ R)` inside
`V = B(x₀, R)`. An estimate of `‖g‖_{Lˢ(V₁)}` by the data on `V` and `‖g‖_{Lᵖ(V)}`, and an estimate
of a quantity `Z` by the data on `V₁` and `‖g‖_{Lˢ(V₁)}`, combine into an estimate of `Z` by the
data on `V` and `‖g‖_{Lᵖ(V)}`. The data are compared by Hölder's inequality, and the volumes of the
balls by scaling. -/
private theorem le_of_two_steps {p s r : ℝ≥0∞} [Fact (1 ≤ s)] {θ₁ : ℝ} (hθ₁ : 0 < θ₁)
    (hθ₁1 : θ₁ < 1) (hsr : s ≤ r) (hr_top : r ≠ ⊤) {x₀ : E} {R : ℝ} (hR : 0 < R) {G g : E → E}
    {f : E → ℝ} {C₁ C₂ : ℝ≥0} {Z : ℝ≥0∞}
    (h₁ : eLpNorm g s (volume.restrict (ball x₀ (θ₁ * R))) ≤
      C₁ * (eLpNorm G s (volume.restrict (ball x₀ R)) +
        ENNReal.ofReal R * eLpNorm f s (volume.restrict (ball x₀ R)) +
        volume (ball x₀ R) ^ (s.toReal⁻¹ - p.toReal⁻¹) *
          eLpNorm g p (volume.restrict (ball x₀ R))))
    (h₂ : Z ≤ C₂ * (eLpNorm G r (volume.restrict (ball x₀ (θ₁ * R))) +
      ENNReal.ofReal (θ₁ * R) * eLpNorm f r (volume.restrict (ball x₀ (θ₁ * R))) +
      volume (ball x₀ (θ₁ * R)) ^ (r.toReal⁻¹ - s.toReal⁻¹) *
        eLpNorm g s (volume.restrict (ball x₀ (θ₁ * R))))) :
    Z ≤ (C₂ * (1 + θ₁⁻¹.toNNReal ^ (n + 1) * C₁) : ℝ≥0) *
      (eLpNorm G r (volume.restrict (ball x₀ R)) +
        ENNReal.ofReal R * eLpNorm f r (volume.restrict (ball x₀ R)) +
        volume (ball x₀ R) ^ (r.toReal⁻¹ - p.toReal⁻¹) *
          eLpNorm g p (volume.restrict (ball x₀ R))) := by
  have hs1 : (1 : ℝ≥0∞) ≤ s := Fact.out
  have hθR : θ₁ * R ≤ R := by nlinarith
  have hμ : volume.restrict (ball x₀ (θ₁ * R)) ≤ volume.restrict (ball x₀ R) :=
    Measure.restrict_mono (ball_subset_ball hθR) le_rfl
  have hV0 : volume (ball x₀ R) ≠ 0 := (measure_ball_pos volume x₀ hR).ne'
  have hVt : volume (ball x₀ R) ≠ ⊤ := measure_ball_lt_top.ne
  -- The volumes of the two balls.
  have hvol := volume.addHaar_ball_div_rpow_le x₀ x₀ hR (one_le_inv₀ hθ₁ |>.2 hθ₁1.le)
    (e := r.toReal⁻¹ - s.toReal⁻¹) (by
      have : s.toReal⁻¹ ≤ 1 := inv_le_one_of_one_le₀
        (by simpa using ENNReal.toReal_mono (ne_top_of_le_ne_top hr_top hsr) hs1)
      linarith [inv_nonneg.2 (ENNReal.toReal_nonneg (a := r))])
  rw [div_inv_eq_mul, mul_comm R, finrank_euclideanSpace_fin, ← ENNReal.ofNNReal_toNNReal,
    ← ENNReal.coe_pow] at hvol
  set T := θ₁⁻¹.toNNReal ^ (n + 1)
  set V := ball x₀ R
  set e := r.toReal⁻¹ - s.toReal⁻¹
  set X := eLpNorm g p (volume.restrict V)
  set Gn := eLpNorm G r (volume.restrict V)
  set Fn := eLpNorm f r (volume.restrict V)
  set N := Gn + ENNReal.ofReal R * Fn + volume V ^ (r.toReal⁻¹ - p.toReal⁻¹) * X
  set Y := eLpNorm g s (volume.restrict (ball x₀ (θ₁ * R)))
  have hHolder {F : Type} [NormedAddCommGroup F] (h : E → F) :
      volume V ^ e * eLpNorm h s (volume.restrict V) ≤ eLpNorm h r (volume.restrict V) := by
    simpa using volume.measure_ball_rpow_mul_eLpNorm_restrict_ball_le hs1 hsr le_rfl x₀ R h
  have hY : volume V ^ e * Y ≤ C₁ * N := by
    calc _ ≤ volume V ^ e * (C₁ * (eLpNorm G s (volume.restrict V) +
            ENNReal.ofReal R * eLpNorm f s (volume.restrict V) +
            volume V ^ (s.toReal⁻¹ - p.toReal⁻¹) * X)) := by gcongr
      _ = C₁ * (volume V ^ e * eLpNorm G s (volume.restrict V) +
            ENNReal.ofReal R * (volume V ^ e * eLpNorm f s (volume.restrict V)) +
            volume V ^ e * volume V ^ (s.toReal⁻¹ - p.toReal⁻¹) * X) := by ring
      _ ≤ _ := by
          rw [← ENNReal.rpow_add _ _ hV0 hVt, sub_add_sub_cancel]
          simp only [N]
          gcongr
          exacts [hHolder G, hHolder f]
  calc _ ≤ C₂ * (Gn + ENNReal.ofReal R * Fn + T * volume V ^ e * Y) := by
        refine h₂.trans ?_
        gcongr
        exacts [eLpNorm_mono_measure _ hμ, eLpNorm_mono_measure _ hμ]
    _ ≤ C₂ * (N + T * (C₁ * N)) := by
        rw [mul_assoc (T : ℝ≥0∞)]
        gcongr
        exact le_self_add
    _ = _ := by
        push_cast
        ring

/-- **Composing two gains of integrability**, from `p` to `s` and from `s` to `r`, on two concentric
balls. -/
private theorem InteriorGain.trans {p s r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ s)]
    {lam Lam θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₁1 : θ₁ < 1) (hθ₂ : θ₂ < 1) (hsr : s ≤ r)
    (hr_top : r ≠ ⊤) (h₁ : InteriorGain n lam Lam p s θ₁) (h₂ : InteriorGain n lam Lam s r θ₂) :
    InteriorGain n lam Lam p r (θ₂ * θ₁) := by
  obtain ⟨C₁, δ₁, hδ₁, h₁⟩ := h₁
  obtain ⟨C₂, δ₂, hδ₂, h₂⟩ := h₂
  refine ⟨C₂ * (1 + θ₁⁻¹.toNNReal ^ (n + 1) * C₁), min δ₁ δ₂, lt_min hδ₁ hδ₂,
    fun {a r₀} ham hell hη {Ω x₀ R} hR hRr hball u G f hG hf hu => ?_⟩
  have hθR : θ₁ * R ≤ R := by nlinarith
  have hV₁V : ball x₀ (θ₁ * R) ⊆ ball x₀ R := ball_subset_ball hθR
  have hμ : volume.restrict (ball x₀ (θ₁ * R)) ≤ volume.restrict (ball x₀ R) :=
    Measure.restrict_mono hV₁V le_rfl
  have : IsFiniteMeasure (volume.restrict (ball x₀ R)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  obtain ⟨hv₁, hg₁, hle₁⟩ := h₁ ham hell
    (hη.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))) hR hRr hball u G f
    (hG.mono_exponent hsr) (hf.mono_exponent hsr) hu
  -- On the smaller ball the solution is represented in `W^{1,s}`, and the second gain applies.
  obtain ⟨v, hv, hvg, heq⟩ := exists_w1p_forall_setIntegral_eq (hV₁V.trans hball)
    isOpen_ball u hv₁ hg₁ hu
  obtain ⟨hv₂, hg₂, hle₂⟩ := h₂ ham hell
    (hη.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
    (Ω := ⟨ball x₀ (θ₁ * R), isOpen_ball⟩) (by positivity) (hθR.trans hRr) subset_rfl v G f
    (hG.mono_measure hμ) (hf.mono_measure hμ) heq
  rw [← mul_assoc] at hv₂ hg₂ hle₂
  have hsub : volume.restrict (ball x₀ (θ₂ * θ₁ * R)) ≤ volume.restrict (ball x₀ (θ₁ * R)) :=
    Measure.restrict_mono (ball_subset_ball (by nlinarith [mul_pos hθ₁ hR])) le_rfl
  rw [eLpNorm_congr_ae (ae_mono hsub hvg), eLpNorm_congr_ae hvg] at hle₂
  exact ⟨hv₂.ae_eq (ae_mono hsub hv), hg₂.ae_eq (ae_mono hsub hvg),
    le_of_two_steps hθ₁ hθ₁1 hsr hr_top hR hle₁ hle₂⟩

/-- **Iterating the step.** The exponent gains `1/p - 1/r < (k + 1) / (n + 1)` are divided into
`k + 1` equal steps, by induction on `k`: the last step is split off, and the balls with ratio `θ`
are interpolated by one with ratio `√θ`. -/
private theorem interiorGain_of_le (lam Lam : ℝ) (k : ℕ) {p r : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hpr : p ≤ r) (hr_top : r ≠ ⊤)
    (hgap : p.toReal⁻¹ - r.toReal⁻¹ < (k + 1) * ((n : ℝ) + 1)⁻¹) {θ : ℝ} (hθ : 0 < θ)
    (hθ1 : θ < 1) : InteriorGain n lam Lam p r θ := by
  induction k generalizing r θ with
  | zero => exact interiorGain_of_sub_lt hp hpr hr_top (by simpa using hgap) lam Lam hθ hθ1
  | succ k ih =>
    have hp_top : p ≠ ⊤ := ne_top_of_le_ne_top hr_top hpr
    have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hp_top
    have hpr' : p.toReal ≤ r.toReal := ENNReal.toReal_mono hr_top hpr
    have hr0 : 0 < r.toReal := hp0.trans_le hpr'
    have hD : 0 ≤ p.toReal⁻¹ - r.toReal⁻¹ := sub_nonneg.2 (inv_anti₀ hp0 hpr')
    -- The intermediate exponent `s`, with `1/s = 1/r + (1/p - 1/r) / (k + 2)`.
    set D := p.toReal⁻¹ - r.toReal⁻¹
    set y := r.toReal⁻¹ + D / (k + 2)
    have hy : 0 < y := by positivity
    have hyp : y ≤ p.toReal⁻¹ := by
      have : D / (k + 2) ≤ D := div_le_self hD (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      simp only [y, D] at this ⊢
      linarith
    set s := ENNReal.ofReal y⁻¹
    have hs : s.toReal⁻¹ = y := by
      rw [ENNReal.toReal_ofReal (inv_nonneg.2 hy.le), inv_inv]
    have hps : p ≤ s := by
      rw [ENNReal.le_ofReal_iff_toReal_le hp_top (inv_nonneg.2 hy.le)]
      exact (le_inv_comm₀ hy hp0).1 hyp
    have hsr : s ≤ r := by
      refine ENNReal.ofReal_le_of_le_toReal ((inv_le_comm₀ hy hr0).2 ?_)
      simp only [y]
      linarith [div_nonneg hD (by positivity : (0 : ℝ) ≤ k + 2)]
    have hs1 : 1 < s := hp.trans_le hps
    have : Fact (1 ≤ s) := ⟨hs1.le⟩
    push_cast at hgap
    have hDk : D / (k + 2) < ((n : ℝ) + 1)⁻¹ := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have hsq : 0 < √θ := Real.sqrt_pos.2 hθ
    have hsq1 : √θ < 1 := (Real.sqrt_lt' one_pos).2 (by simpa using hθ1)
    have h₁ : InteriorGain n lam Lam p s √θ := ih hps ENNReal.ofReal_ne_top (by
      rw [hs]
      have : p.toReal⁻¹ - y = (k + 1) * (D / (k + 2)) := by
        simp only [y, D]
        field_simp
        ring
      rw [this]
      gcongr) hsq hsq1
    have h₂ : InteriorGain n lam Lam s r √θ := interiorGain_of_sub_lt hs1 hsr hr_top (by
      rw [hs]
      simpa only [y, add_sub_cancel_left] using hDk) lam Lam hsq hsq1
    simpa only [Real.mul_self_sqrt hθ.le] using h₁.trans hsq hsq1 hsq1 hsr hr_top h₂

/-- The interior gain of integrability from any `p > 1` to any finite `r`. For `r ≤ p` it is
Hölder's inequality. -/
private theorem interiorGain {p r : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hr_top : r ≠ ⊤)
    (lam Lam : ℝ) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) : InteriorGain n lam Lam p r θ := by
  rcases le_total p r with hpr | hrp
  · obtain ⟨k, hk⟩ := exists_nat_gt ((p.toReal⁻¹ - r.toReal⁻¹) * ((n : ℝ) + 1))
    refine interiorGain_of_le lam Lam k hp hpr hr_top ?_ hθ hθ1
    rw [← div_eq_mul_inv, lt_div_iff₀ (by positivity)]
    linarith
  -- For `r ≤ p` this is Hölder's inequality.
  refine ⟨1, 1, one_pos, fun {a r₀} _ _ _ {Ω x₀ R} hR _ hball u G f _ _ _ => ?_⟩
  have hV : volume.restrict (ball x₀ R) ≤ volume.restrict (Ω : Set E) :=
    Measure.restrict_mono hball le_rfl
  have hθV : volume.restrict (ball x₀ (θ * R)) ≤ volume.restrict (ball x₀ R) :=
    Measure.restrict_mono (ball_subset_ball (by nlinarith)) le_rfl
  have : IsFiniteMeasure (volume.restrict (ball x₀ R)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hg := (Lp.memLp (W1p.gradient u)).mono_measure hV
  refine ⟨(((Lp.memLp (W1p.value u)).mono_measure hV).mono_exponent hrp).mono_measure hθV,
    (hg.mono_exponent hrp).mono_measure hθV, (eLpNorm_mono_measure _ hθV).trans ?_⟩
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hrp hg.aestronglyMeasurable
  rw [Measure.restrict_apply_univ, one_div, one_div, mul_comm] at h
  rw [ENNReal.coe_one, one_mul]
  exact h.trans le_add_self

/-- **Interior `W^{1,r}` regularity of `W^{1,p}` solutions for coefficients of small mean
oscillation.** Let `1 < p`, `r < ∞`, `0 < θ < 1` and `0 < λ ≤ Λ`. There are constants `C` and
`δ > 0`, depending only on `n`, `p`, `r`, `θ`, `λ` and `Λ`, with the following property. Let `a` be
a measurable coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`, not
necessarily symmetric, whose VMO modulus at the radius `r₀` is at most `δ`. Let `u ∈ W^{1,p}(Ω)`
solve `-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` weakly in `Ω`, and let `B = B(x₀, R) ⊆ Ω` with `R ≤ r₀`, and
`f, G ∈ Lʳ(B)`. Then `u` and `∇u` lie in `Lʳ(B(x₀, θ R))`, and

`‖∇u‖_{Lʳ(B(x₀, θ R))} ≤ C (‖G‖_{Lʳ(B)} + R ‖f‖_{Lʳ(B)} + |B|^(1/r - 1/p) ‖∇u‖_{Lᵖ(B)})`.

The integrability of `∇u` is part of the conclusion, and only `u ∈ W^{1,p}(Ω)` is assumed, so for
`p < 2` the solution need not have locally finite energy; compare
`TauCeti.PDE.exists_memLp_gradient_ball_and_eLpNorm_le_of_vmoModulus_le` for solutions in
`H¹(Ω)`. -/
theorem exists_memLp_gradient_ball_and_eLpNorm_le_of_vmoModulus_le_of_w1p {p r : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hr_top : r ≠ ⊤) (lam Lam : ℝ) {θ : ℝ} (hθ : 0 < θ)
    (hθ1 : θ < 1) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam →
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤ ENNReal.ofReal δ →
        ∀ {Ω : Opens E} {x₀ : E} {R : ℝ}, R ≤ r₀ → ball x₀ R ⊆ (Ω : Set E) →
        ∀ (u : W1p volume Ω p) (G : E → E) (f : E → ℝ),
          MemLp G r (volume.restrict (ball x₀ R)) → MemLp f r (volume.restrict (ball x₀ R)) →
          (∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, matrixBilinearForm (a x) (∇ φ x) (W1p.gradient u x) =
            (∫ x in Ω, f x * φ x) + ∫ x in Ω, ⟪G x, ∇ φ x⟫_ℝ) →
          MemLp (W1p.value u) r (volume.restrict (ball x₀ (θ * R))) ∧
          MemLp (W1p.gradient u) r (volume.restrict (ball x₀ (θ * R))) ∧
          eLpNorm (W1p.gradient u) r (volume.restrict (ball x₀ (θ * R))) ≤
            C * (eLpNorm G r (volume.restrict (ball x₀ R)) +
              ENNReal.ofReal R * eLpNorm f r (volume.restrict (ball x₀ R)) +
              volume (ball x₀ R) ^ (r.toReal⁻¹ - p.toReal⁻¹) *
                eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ R))) := by
  obtain ⟨C, δ, hδ, h⟩ := interiorGain (n := n) hp hr_top lam Lam hθ hθ1
  refine ⟨C, δ, hδ, fun {a r₀} ham hell hη {Ω x₀ R} hRr hball u G f hG hf hu => ?_⟩
  rcases le_or_gt R 0 with hR | hR
  · simp [ball_eq_empty.2 (mul_nonpos_of_nonneg_of_nonpos hθ.le hR)]
  · exact h ham hell hη hR hRr hball u G f hG hf hu

/-- **Interior `W^{1,r}` regularity of `W^{1,p}` solutions for coefficients of vanishing mean
oscillation.** Let `1 < p`, `r < ∞`, `0 < θ < 1` and `0 < λ ≤ Λ`. There is a constant `C`, depending
only on `n`, `p`, `r`, `θ`, `λ` and `Λ`, with the following property. Let `a` be a coefficient
matrix on `ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`, not necessarily symmetric, whose
operators `a(x)` have vanishing mean oscillation. Then there is a radius `r₀ > 0` such that,
whenever `u ∈ W^{1,p}(Ω)` solves `-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` weakly in `Ω`, `B = B(x₀, R) ⊆ Ω`
with `R ≤ r₀` and `f, G ∈ Lʳ(B)`, both `u` and `∇u` lie in `Lʳ(B(x₀, θ R))`, and

`‖∇u‖_{Lʳ(B(x₀, θ R))} ≤ C (‖G‖_{Lʳ(B)} + R ‖f‖_{Lʳ(B)} + |B|^(1/r - 1/p) ‖∇u‖_{Lᵖ(B)})`.

The radius depends on `a` only through its VMO modulus; see
`TauCeti.PDE.exists_memLp_gradient_ball_and_eLpNorm_le_of_vmoModulus_le_of_w1p`. -/
theorem exists_memLp_gradient_ball_and_eLpNorm_le_of_memVMO_of_w1p {p r : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hr_top : r ≠ ⊤) (lam Lam : ℝ) {θ : ℝ} (hθ : 0 < θ)
    (hθ1 : θ < 1) :
    ∃ C : ℝ≥0, ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
      UniformlyEllipticOn univ a lam Lam →
      ∃ r₀ : ℝ, 0 < r₀ ∧
        ∀ {Ω : Opens E} {x₀ : E} {R : ℝ}, R ≤ r₀ → ball x₀ R ⊆ (Ω : Set E) →
        ∀ (u : W1p volume Ω p) (G : E → E) (f : E → ℝ),
          MemLp G r (volume.restrict (ball x₀ R)) → MemLp f r (volume.restrict (ball x₀ R)) →
          (∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, matrixBilinearForm (a x) (∇ φ x) (W1p.gradient u x) =
            (∫ x in Ω, f x * φ x) + ∫ x in Ω, ⟪G x, ∇ φ x⟫_ℝ) →
          MemLp (W1p.value u) r (volume.restrict (ball x₀ (θ * R))) ∧
          MemLp (W1p.gradient u) r (volume.restrict (ball x₀ (θ * R))) ∧
          eLpNorm (W1p.gradient u) r (volume.restrict (ball x₀ (θ * R))) ≤
            C * (eLpNorm G r (volume.restrict (ball x₀ R)) +
              ENNReal.ofReal R * eLpNorm f r (volume.restrict (ball x₀ R)) +
              volume (ball x₀ R) ^ (r.toReal⁻¹ - p.toReal⁻¹) *
                eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ R))) := by
  obtain ⟨C, δ, hδ, hmain⟩ :=
    exists_memLp_gradient_ball_and_eLpNorm_le_of_vmoModulus_le_of_w1p (n := n) hp hr_top lam Lam
      hθ hθ1
  refine ⟨C, fun {a} hvmo hell => ?_⟩
  obtain ⟨hbmo, hη⟩ := memVMO_iff.1 hvmo
  obtain ⟨r₀, hr₀, hηr⟩ := hη _ (ENNReal.ofReal_pos.2 hδ)
  exact ⟨r₀, hr₀, hmain
    (Matrix.aestronglyMeasurable_toEuclideanCLM_iff.1 hbmo.locallyIntegrable.aestronglyMeasurable)
    hell hηr⟩

/-- **Local regularity in the full range of exponents, for coefficients of vanishing mean
oscillation.** Let `a` be a uniformly elliptic coefficient matrix on `ℝ^{n+1}` whose operators
`a(x)` have vanishing mean oscillation, and let `u ∈ W^{1,p}(Ω)`, `p > 1`, solve
`-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` weakly in `Ω`. If `f, G ∈ Lʳ_loc(Ω)` with `r < ∞`, then
`u, ∇u ∈ Lʳ_loc(Ω)`. For `r = 2` this says that a `W^{1,p}` solution with `p < 2` has locally finite
energy when the data are locally square integrable. -/
theorem memLpLoc_value_and_memLpLoc_gradient_of_memVMO {p r : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hr_top : r ≠ ⊤) {lam Lam : ℝ} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) {Ω : Opens E} {u : W1p volume Ω p} {G : E → E}
    {f : E → ℝ} (hG : MemLpLoc r Ω G volume) (hf : MemLpLoc r Ω f volume)
    (hu : ∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, matrixBilinearForm (a x) (∇ φ x) (W1p.gradient u x) =
      (∫ x in Ω, f x * φ x) + ∫ x in Ω, ⟪G x, ∇ φ x⟫_ℝ) :
    MemLpLoc r Ω (W1p.value u) volume ∧ MemLpLoc r Ω (W1p.gradient u) volume := by
  obtain ⟨_, h⟩ := exists_memLp_gradient_ball_and_eLpNorm_le_of_memVMO_of_w1p (n := n) hp hr_top
    lam Lam one_half_pos one_half_lt_one
  obtain ⟨r₀, hr₀, h⟩ := h hvmo hell
  -- Around every point of `Ω` both lie in `Lʳ` on a small ball.
  have key (x : E) (hx : x ∈ Ω) : ∃ ε > 0,
      MemLp (W1p.value u) r (volume.restrict (ball x ε)) ∧
        MemLp (W1p.gradient u) r (volume.restrict (ball x ε)) := by
    obtain ⟨ρ, hρ, hρΩ⟩ := nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hx)
    set R := min ρ r₀
    have : 0 < R := lt_min hρ hr₀
    have hRΩ : closedBall x R ⊆ Ω := (closedBall_subset_closedBall (min_le_left _ _)).trans hρΩ
    have hle : volume.restrict (ball x R) ≤ volume.restrict (closedBall x R) :=
      Measure.restrict_mono ball_subset_closedBall le_rfl
    obtain ⟨h1, h2, -⟩ := h (min_le_right _ _) (ball_subset_closedBall.trans hRΩ) u G f
      ((memLpLoc_iff.1 hG _ hRΩ (isCompact_closedBall x R)).mono_measure hle)
      ((memLpLoc_iff.1 hf _ hRΩ (isCompact_closedBall x R)).mono_measure hle) hu
    exact ⟨1 / 2 * R, by positivity, h1, h2⟩
  constructor <;>
    refine memLpLoc_iff.2 fun K hKΩ hK =>
      hK.memLp_restrict_of_forall_nhdsWithin fun x hx => ?_ <;>
    obtain ⟨ε, hε, h1, h2⟩ := key x (hKΩ hx)
  exacts [⟨_, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hε), h1⟩,
    ⟨_, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hε), h2⟩]

/-- **Interior `W^{1,r}` regularity of `W^{1,p}` solutions for coefficients of small mean
oscillation, normalized by the ellipticity constant.** Let `1 < p`, `r < ∞` and `0 < θ < 1`. There
are constants `C` and `δ > 0`, depending only on `n`, `p`, `r`, `θ` and a bound `ratio` for the
ellipticity ratio `Λ / λ`, with the following property. Let `a` be a measurable coefficient matrix
on `ℝ^{n+1}`, uniformly elliptic with constants `λ ≤ Λ ≤ ratio · λ`, not necessarily symmetric,
whose VMO modulus at the radius `r₀` is at most `λ δ`. Let `u ∈ W^{1,p}(Ω)` solve
`-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` weakly in `Ω`, and let `B = B(x₀, R) ⊆ Ω` with `R ≤ r₀`, and
`f, G ∈ Lʳ(B)`. Then `u` and `∇u` lie in `Lʳ(B(x₀, θ R))`, and

`‖∇u‖_{Lʳ(B(x₀, θ R))} ≤ C ((‖G‖_{Lʳ(B)} + R ‖f‖_{Lʳ(B)}) / λ + |B|^(1/r - 1/p) ‖∇u‖_{Lᵖ(B)})`.

Dividing `a`, `f` and `G` by `λ` changes neither the weak solutions nor the two sides of the
estimate; compare `TauCeti.PDE.exists_memLp_gradient_ball_and_eLpNorm_le_of_vmoModulus_le_of_w1p`,
whose constants depend on `λ` and `Λ` separately. -/
theorem exists_memLp_gradient_ball_and_eLpNorm_le_of_vmoModulus_le_of_w1p_of_le_mul
    {p r : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hr_top : r ≠ ⊤) (ratio : ℝ) {θ : ℝ} (hθ : 0 < θ)
    (hθ1 : θ < 1) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ lam Lam : ℝ},
        AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam → Lam ≤ ratio * lam →
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤
          ENNReal.ofReal (lam * δ) →
        ∀ {Ω : Opens E} {x₀ : E} {R : ℝ}, R ≤ r₀ → ball x₀ R ⊆ (Ω : Set E) →
        ∀ (u : W1p volume Ω p) (G : E → E) (f : E → ℝ),
          MemLp G r (volume.restrict (ball x₀ R)) → MemLp f r (volume.restrict (ball x₀ R)) →
          (∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, matrixBilinearForm (a x) (∇ φ x) (W1p.gradient u x) =
            (∫ x in Ω, f x * φ x) + ∫ x in Ω, ⟪G x, ∇ φ x⟫_ℝ) →
          MemLp (W1p.value u) r (volume.restrict (ball x₀ (θ * R))) ∧
          MemLp (W1p.gradient u) r (volume.restrict (ball x₀ (θ * R))) ∧
          eLpNorm (W1p.gradient u) r (volume.restrict (ball x₀ (θ * R))) ≤
            C * (ENNReal.ofReal lam⁻¹ * (eLpNorm G r (volume.restrict (ball x₀ R)) +
              ENNReal.ofReal R * eLpNorm f r (volume.restrict (ball x₀ R))) +
              volume (ball x₀ R) ^ (r.toReal⁻¹ - p.toReal⁻¹) *
                eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ R))) := by
  obtain ⟨C, δ, hδ, h⟩ :=
    exists_memLp_gradient_ball_and_eLpNorm_le_of_vmoModulus_le_of_w1p (n := n) hp hr_top 1 ratio
      hθ hθ1
  refine ⟨C, δ, hδ,
    fun {a r₀ lam Lam} ham hell hratio hη {Ω x₀ R} hRr hball u G f hG hf hu => ?_⟩
  have hlam := hell.pos
  have key := h (ham.const_smul lam⁻¹) (hell.inv_smul_of_le_mul hratio)
    (by
      simp only [Pi.smul_apply, map_smul]
      exact vmoModulus_inv_smul_le hlam (hη.trans_eq (ENNReal.ofReal_mul hlam.le)))
    hRr hball u (lam⁻¹ • G) (lam⁻¹ • f) (hG.const_smul lam⁻¹) (hf.const_smul lam⁻¹)
    (forall_integral_smul_eq hu lam⁻¹)
  rwa [eLpNorm_const_smul, eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_pos.2 hlam).le,
    mul_left_comm (ENNReal.ofReal R), ← mul_add] at key

/-- **Interior `W^{1,r}` regularity of `W^{1,p}` solutions for coefficients of vanishing mean
oscillation, normalized by the ellipticity constant.** Let `1 < p`, `r < ∞` and `0 < θ < 1`. There
is a constant `C`, depending only on `n`, `p`, `r`, `θ` and a bound `ratio` for the ellipticity
ratio `Λ / λ`, with the following property. Let `a` be a coefficient matrix on `ℝ^{n+1}`, uniformly
elliptic with constants `λ ≤ Λ ≤ ratio · λ`, not necessarily symmetric, whose operators `a(x)` have
vanishing mean oscillation. Then there is a radius `r₀ > 0` such that, whenever `u ∈ W^{1,p}(Ω)`
solves `-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` weakly in `Ω`, `B = B(x₀, R) ⊆ Ω` with `R ≤ r₀` and
`f, G ∈ Lʳ(B)`, both `u` and `∇u` lie in `Lʳ(B(x₀, θ R))`, and

`‖∇u‖_{Lʳ(B(x₀, θ R))} ≤ C ((‖G‖_{Lʳ(B)} + R ‖f‖_{Lʳ(B)}) / λ + |B|^(1/r - 1/p) ‖∇u‖_{Lᵖ(B)})`.

The radius depends on `a` only through `λ` and its VMO modulus; see
`TauCeti.PDE.exists_memLp_gradient_ball_and_eLpNorm_le_of_vmoModulus_le_of_w1p_of_le_mul`. -/
theorem exists_memLp_gradient_ball_and_eLpNorm_le_of_memVMO_of_w1p_of_le_mul
    {p r : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hr_top : r ≠ ⊤) (ratio : ℝ) {θ : ℝ} (hθ : 0 < θ)
    (hθ1 : θ < 1) :
    ∃ C : ℝ≥0, ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ},
      MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
      UniformlyEllipticOn univ a lam Lam → Lam ≤ ratio * lam →
      ∃ r₀ : ℝ, 0 < r₀ ∧
        ∀ {Ω : Opens E} {x₀ : E} {R : ℝ}, R ≤ r₀ → ball x₀ R ⊆ (Ω : Set E) →
        ∀ (u : W1p volume Ω p) (G : E → E) (f : E → ℝ),
          MemLp G r (volume.restrict (ball x₀ R)) → MemLp f r (volume.restrict (ball x₀ R)) →
          (∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, matrixBilinearForm (a x) (∇ φ x) (W1p.gradient u x) =
            (∫ x in Ω, f x * φ x) + ∫ x in Ω, ⟪G x, ∇ φ x⟫_ℝ) →
          MemLp (W1p.value u) r (volume.restrict (ball x₀ (θ * R))) ∧
          MemLp (W1p.gradient u) r (volume.restrict (ball x₀ (θ * R))) ∧
          eLpNorm (W1p.gradient u) r (volume.restrict (ball x₀ (θ * R))) ≤
            C * (ENNReal.ofReal lam⁻¹ * (eLpNorm G r (volume.restrict (ball x₀ R)) +
              ENNReal.ofReal R * eLpNorm f r (volume.restrict (ball x₀ R))) +
              volume (ball x₀ R) ^ (r.toReal⁻¹ - p.toReal⁻¹) *
                eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ R))) := by
  obtain ⟨C, δ, hδ, hmain⟩ :=
    exists_memLp_gradient_ball_and_eLpNorm_le_of_vmoModulus_le_of_w1p_of_le_mul (n := n) hp hr_top
      ratio hθ hθ1
  refine ⟨C, fun {a lam Lam} hvmo hell hratio => ?_⟩
  obtain ⟨hbmo, hη⟩ := memVMO_iff.1 hvmo
  obtain ⟨r₀, hr₀, hηr⟩ := hη _ (ENNReal.ofReal_pos.2 (mul_pos hell.pos hδ))
  exact ⟨r₀, hr₀, hmain
    (Matrix.aestronglyMeasurable_toEuclideanCLM_iff.1 hbmo.locallyIntegrable.aestronglyMeasurable)
    hell hratio hηr⟩

end Interior

end PDE

end TauCeti
