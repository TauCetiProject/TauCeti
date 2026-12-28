/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.Localization
public import TauCeti.MeasureTheory.Function.MemLpLoc
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Matrix.EuclideanLin.Measurable
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Analysis.PDE.Regularity.Hessian.VanishingMeanOscillation.Basic
import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.Basic
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Sobolev
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.Ball
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Interior `W^{1,r}` regularity of `W^{1,p}` solutions for VMO coefficients

Let `a` be a measurable coefficient matrix on `ℝ^{n+1}`, neither symmetric nor continuous in
general, whose VMO modulus `η_a(r₀)` (`TauCeti.vmoModulus`) at a radius `r₀` is at most a threshold
`δ`. Let `1 < p < ∞` and let
`u ∈ W^{1,p}(Ω)` be a local weak solution of

`-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` in `Ω`,

that is `∫_Ω ⟨∇φ, a ∇u⟩ = ∫_Ω f φ + ∫_Ω ⟪G, ∇φ⟫` for every test function `φ` on `Ω`. This file
proves that `u` is as regular as the data allow, whatever the exponent `p > 1` it starts from: if
`f, G ∈ Lʳ(B(x₀, R))`, `r < ∞`, on a ball `B(x₀, R) ⊆ Ω` with `R ≤ r₀` on which `a` is uniformly
elliptic with constants `0 < λ ≤ Λ`, then `u` and `∇u` lie in `Lʳ(B(x₀, θ R))` for every `θ < 1`,
and

`‖∇u‖_{Lʳ(B(x₀, θ R))} ≤ C (‖G‖_{Lʳ(B(x₀, R))} + R ‖f‖_{Lʳ(B(x₀, R))} +
  |B(x₀, R)|^(1/r - 1/p) ‖∇u‖_{Lᵖ(B(x₀, R))})`,

with `C` and `δ` depending only on `n`, `p`, `r`, `θ`, `λ` and `Λ`
(`TauCeti.PDE.exists_memLp_gradient_ball_and_eLpNorm_le_of_vmoModulus_le_of_w1p`). For coefficients
of vanishing mean oscillation the threshold is reached below some radius, so `u` and `∇u` lie in
`Lʳ_loc(Ω)` as soon as `f` and `G` do
(`TauCeti.PDE.memLpLoc_value_and_memLpLoc_gradient_of_memVMO`). Ellipticity is asked only on the
ball, or on `Ω`; elsewhere `a` may degenerate, and only its mean oscillation is controlled. The
versions for almost-everywhere inverse-coercive coefficients are in
`TauCeti.Analysis.PDE.Regularity.InverseCoercive.InteriorVanishingMeanOscillation`.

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
  `1/(n + 1)`, on concentric balls: at each step the remaining ratio `θ` of the radii is split as
  `√θ · √θ`, one factor for the last step and one for the steps before it.
* **Ellipticity only on the ball.** The steps above are carried out for coefficients elliptic
  everywhere. If `a` is elliptic only on `B(x₀, R)`, put `s = (1 - θ) R / 16`. At every `y` in the
  closed ball of radius `θ R`, `a` is elliptic on `B(y, 2 s) ⊆ B(x₀, R)`, so on `B(y, s)` it agrees
  with a coefficient elliptic everywhere whose BMO seminorm is at most a multiple of
  `η_a(16 s) ≤ η_a(r₀)` (`TauCeti.PDE.UniformlyEllipticOn.exists_bmoSeminorm_le_and_eqOn_ball`).
  This gives the estimate on `B(y, s/2)`, and a number of these balls bounded in terms of `n` and
  `θ` covers `B(x₀, θ R)`.

## Main declarations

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

section Interior

variable (n) in
/-- **The interior gain of integrability from `p` to `r`** on concentric balls with ratio `θ` of
the radii: the property established by the main theorem of this file, for solutions in `W^{1,p}(Ω)`
with data in `Lʳ` and coefficients elliptic on the whole space. It is composed over finitely many
exponents (`TauCeti.PDE.InteriorGain.trans`). -/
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
    exists_shifted_wholeSpace_cutoff hpr (ne_top_of_le_ne_top hr_top hpr) ham hbd hθR.le hball hG hf
      hv hu hζ hζc hts (fun x => abs_le.2 ⟨by linarith [(hζr ⟨x, rfl⟩).1], (hζr ⟨x, rfl⟩).2⟩) hζ1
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

/-- The conclusion of the interior regularity theorem for `r ≤ p`, where it is Hölder's inequality:
neither the equation nor the coefficients enter. -/
private theorem memLp_ball_and_eLpNorm_gradient_le_of_le {p r : ℝ≥0∞} [Fact (1 ≤ p)] (hrp : r ≤ p)
    {θ : ℝ} (hθ1 : θ < 1) {Ω : Opens E} {x₀ : E} {R : ℝ} (hR : 0 < R)
    (hball : ball x₀ R ⊆ (Ω : Set E)) (u : W1p volume Ω p) :
    MemLp (W1p.value u) r (volume.restrict (ball x₀ (θ * R))) ∧
      MemLp (W1p.gradient u) r (volume.restrict (ball x₀ (θ * R))) ∧
      eLpNorm (W1p.gradient u) r (volume.restrict (ball x₀ (θ * R))) ≤
        volume (ball x₀ R) ^ (r.toReal⁻¹ - p.toReal⁻¹) *
          eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ R)) := by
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
  rwa [Measure.restrict_apply_univ, one_div, one_div, mul_comm] at h

/-! ### Coefficients elliptic only on the ball -/

/-- A weak equation in `Ω` holds in every open `U ⊆ Ω`, for the restriction of the solution, and
there only the values of the coefficients on `U` matter. -/
private theorem setIntegral_matrixBilinearForm_restrictL_eq {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {U Ω : Opens E} (hU : U ≤ Ω) {a a' : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (haa' : EqOn a' a U) {u : W1p volume Ω p} {G : E → E} {f : E → ℝ}
    (hu : ∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, matrixBilinearForm (a x) (∇ φ x) (W1p.gradient u x) =
      (∫ x in Ω, f x * φ x) + ∫ x in Ω, ⟪G x, ∇ φ x⟫_ℝ) (φ : 𝓓(U, ℝ)) :
    ∫ x in U, matrixBilinearForm (a' x) (∇ φ x) (W1p.gradient (W1p.restrictL hU u) x) =
      (∫ x in U, f x * φ x) + ∫ x in U, ⟪G x, ∇ φ x⟫_ℝ := by
  have h := hu (TestFunction.monoCLM ℝ φ)
  rw [TestFunction.coe_monoCLM_of_le le_rfl hU] at h
  have h0 (x : E) (hx : x ∈ (Ω : Set E) \ U) : φ x = 0 ∧ ∇ φ x = 0 := by
    have hx' : x ∉ tsupport φ := fun h' => hx.2 (φ.tsupport_subset h')
    exact ⟨image_eq_zero_of_notMem_tsupport hx', gradient_of_notMem_tsupport hx'⟩
  have hΩ := Ω.isOpen.measurableSet
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ hU fun x hx => by simp [(h0 x hx).2],
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ hU fun x hx => by simp [(h0 x hx).1],
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ hU fun x hx => by simp [(h0 x hx).2]] at h
  rw [← h]
  refine integral_congr_ae ?_
  filter_upwards [W1p.gradient_restrictL_ae hU u, ae_restrict_mem U.isOpen.measurableSet]
    with x hx hxU
  rw [hx, haa' hxU]

/-- **The interior gain on half balls, for coefficients elliptic only on the double ball.** On
`B(y, s)` the coefficient agrees with one that is elliptic everywhere and has small mean oscillation
on all balls, to which the gain for coefficients elliptic everywhere applies. -/
private theorem exists_memLp_half_ball_and_eLpNorm_gradient_le {p r : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hpr : p ≤ r) (hr_top : r ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        AEStronglyMeasurable a volume →
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤ ENNReal.ofReal δ →
        ∀ {Ω : Opens E} {y : E} {s : ℝ}, 0 < s → 16 * s ≤ r₀ →
        UniformlyEllipticOn (ball y (2 * s)) a lam Lam → ball y s ⊆ (Ω : Set E) →
        ∀ (u : W1p volume Ω p) (G : E → E) (f : E → ℝ),
          MemLp G r (volume.restrict (ball y s)) → MemLp f r (volume.restrict (ball y s)) →
          (∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, matrixBilinearForm (a x) (∇ φ x) (W1p.gradient u x) =
            (∫ x in Ω, f x * φ x) + ∫ x in Ω, ⟪G x, ∇ φ x⟫_ℝ) →
          MemLp (W1p.value u) r (volume.restrict (ball y (1 / 2 * s))) ∧
          MemLp (W1p.gradient u) r (volume.restrict (ball y (1 / 2 * s))) ∧
          eLpNorm (W1p.gradient u) r (volume.restrict (ball y (1 / 2 * s))) ≤
            C * (eLpNorm G r (volume.restrict (ball y s)) +
              ENNReal.ofReal s * eLpNorm f r (volume.restrict (ball y s)) +
              volume (ball y s) ^ (r.toReal⁻¹ - p.toReal⁻¹) *
                eLpNorm (W1p.gradient u) p (volume.restrict (ball y s))) := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((p.toReal⁻¹ - r.toReal⁻¹) * ((n : ℝ) + 1))
  obtain ⟨C, δ, hδ, h⟩ := interiorGain_of_le (n := n) lam Lam k hp hpr hr_top (by
    rw [← div_eq_mul_inv, lt_div_iff₀ (by positivity)]
    linarith) one_half_pos one_half_lt_one
  set D : ℝ := 2 + 20 * 8 ^ finrank ℝ E with hD
  have hD0 : 0 < D := by positivity
  refine ⟨C, δ / D, div_pos hδ hD0,
    fun {a r₀} ham hη {Ω y s} hs hsr hell hball u G f hG hf hu => ?_⟩
  have hloc := (Matrix.aestronglyMeasurable_toEuclideanCLM_iff.2 ham)
    |>.locallyIntegrable_of_vmoModulus_ne_top (by linarith : 0 < r₀)
      (hη.trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨a', hloc', hell', hbmo, haa'⟩ := hell.exists_bmoSeminorm_le_and_eqOn_ball hs hloc
  have hη' : vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a' x)) volume s ≤
      ENNReal.ofReal δ := by
    refine (vmoModulus_le_bmoSeminorm _ _ _).trans (hbmo.trans ?_)
    refine (mul_le_mul_right ((monotone_vmoModulus _ _ hsr).trans hη) _).trans_eq ?_
    have e : δ = D * (δ / D) := by field_simp
    rw [e, ENNReal.ofReal_mul hD0.le, ← e, hD]
    norm_cast
  have hB : (⟨ball y s, isOpen_ball⟩ : Opens E) ≤ Ω := hball
  have hsub : volume.restrict (ball y (1 / 2 * s)) ≤ volume.restrict (ball y s) :=
    Measure.restrict_mono (ball_subset_ball (by linarith)) le_rfl
  have hgrad : W1p.gradient (W1p.restrictL hB u) =ᵐ[volume.restrict (ball y s)] W1p.gradient u :=
    W1p.gradient_restrictL_ae hB u
  obtain ⟨h1, h2, h3⟩ := h
    (Matrix.aestronglyMeasurable_toEuclideanCLM_iff.1 hloc'.aestronglyMeasurable) hell' hη' hs
    le_rfl (Ω := ⟨ball y s, isOpen_ball⟩) subset_rfl (W1p.restrictL hB u) G f hG hf
    (setIntegral_matrixBilinearForm_restrictL_eq hB haa' hu)
  rw [eLpNorm_congr_ae (hgrad.filter_mono (ae_mono hsub)), eLpNorm_congr_ae hgrad] at h3
  exact ⟨h1.ae_eq ((W1p.value_restrictL_ae hB u).filter_mono (ae_mono hsub)),
    h2.ae_eq (hgrad.filter_mono (ae_mono hsub)), h3⟩

/-- **Estimates on a ball from estimates on small balls.** Let `s = R / κ`, `κ > 0`. If `g`
satisfies `‖g‖_{Lʳ(B(y, s/2))} ≤ M` at every `y` in the closed ball of radius `θ R` about `x₀`, then
`‖g‖_{Lʳ(B(x₀, θ R))} ≤ (1 + 8 θ κ)^(n+1) M`. -/
private theorem eLpNorm_ball_le_of_forall_eLpNorm_half_ball_le {F : Type*} [NormedAddCommGroup F]
    {r : ℝ≥0∞} (hr : 1 ≤ r) {g : E → F} {x₀ : E} {R θ κ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (hκ : 0 < κ) {M : ℝ≥0∞} (h : ∀ y ∈ closedBall x₀ (θ * R),
      eLpNorm g r (volume.restrict (ball y (1 / 2 * (R / κ)))) ≤ M) :
    eLpNorm g r (volume.restrict (ball x₀ (θ * R))) ≤
      ENNReal.ofReal ((1 + 8 * θ * κ) ^ (n + 1)) * M := by
  obtain ⟨N, hN, hcard, hcov⟩ := exists_finset_subset_closedBall_forall_dist_le (y := x₀)
    (R := θ * R) (δ := R / κ / 4) (by positivity) (by positivity)
  have hsub : ball x₀ (θ * R) ⊆ ⋃ y ∈ N, ball y (1 / 2 * (R / κ)) := fun z hz => by
    obtain ⟨w, hw, hzw⟩ := hcov z (ball_subset_closedBall hz)
    have : 0 < R / κ := by positivity
    exact mem_iUnion₂.2 ⟨w, hw, mem_ball.2 (by linarith)⟩
  have hcard' : (N.card : ℝ) ≤ (1 + 8 * θ * κ) ^ (n + 1) := by
    rw [finrank_euclideanSpace_fin] at hcard
    refine hcard.trans_eq ?_
    congr 2
    field_simp
    ring
  calc _ ≤ ∑ y ∈ N, eLpNorm g r (volume.restrict (ball y (1 / 2 * (R / κ)))) :=
        (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)).trans
          (eLpNorm_restrict_biUnion_finset_le g hr N _)
    _ ≤ N.card * M := by
        rw [← nsmul_eq_mul]
        exact Finset.sum_le_card_nsmul _ _ _ fun y hy => h y (hN hy)
    _ ≤ _ := by
        gcongr
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hcard'

/-- The right-hand side of the interior estimate on a ball `B(y, R / κ) ⊆ B(x₀, R)`, `κ ≥ 1`, is at
most `κ^(n+1)` times the one on `B(x₀, R)`. -/
private theorem interior_data_ball_div_le {p r : ℝ≥0∞} (hp : 1 ≤ p) {x₀ y : E} {R κ : ℝ}
    (hR : 0 < R) (hκ : 1 ≤ κ) (hsub : ball y (R / κ) ⊆ ball x₀ R) (G g : E → E) (f : E → ℝ) :
    eLpNorm G r (volume.restrict (ball y (R / κ))) +
        ENNReal.ofReal (R / κ) * eLpNorm f r (volume.restrict (ball y (R / κ))) +
        volume (ball y (R / κ)) ^ (r.toReal⁻¹ - p.toReal⁻¹) *
          eLpNorm g p (volume.restrict (ball y (R / κ))) ≤
      ENNReal.ofReal (κ ^ (n + 1)) * (eLpNorm G r (volume.restrict (ball x₀ R)) +
        ENNReal.ofReal R * eLpNorm f r (volume.restrict (ball x₀ R)) +
        volume (ball x₀ R) ^ (r.toReal⁻¹ - p.toReal⁻¹) *
          eLpNorm g p (volume.restrict (ball x₀ R))) := by
  have hle : volume.restrict (ball y (R / κ)) ≤ volume.restrict (ball x₀ R) :=
    Measure.restrict_mono hsub le_rfl
  have h1 : 1 ≤ ENNReal.ofReal (κ ^ (n + 1)) := ENNReal.one_le_ofReal.2 (one_le_pow₀ hκ)
  have he : -1 ≤ r.toReal⁻¹ - p.toReal⁻¹ := by
    have : p.toReal⁻¹ ≤ 1 := by
      rw [← ENNReal.toReal_inv, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.inv_le_one.2 hp)
    linarith [inv_nonneg.2 (ENNReal.toReal_nonneg (a := r))]
  have hvol := volume.addHaar_ball_div_rpow_le x₀ y hR hκ he
  rw [finrank_euclideanSpace_fin, ← ENNReal.ofReal_pow (zero_le_one.trans hκ)] at hvol
  rw [mul_add, mul_add, ← mul_assoc _ (volume (ball x₀ R) ^ _)]
  refine add_le_add (add_le_add ?_ ?_) (mul_le_mul' hvol (eLpNorm_mono_measure _ hle))
  · exact (eLpNorm_mono_measure _ hle).trans (le_mul_of_one_le_left' h1)
  · refine le_trans ?_ (le_mul_of_one_le_left' h1)
    gcongr
    exact div_le_self hR.le hκ

/-- **Interior `W^{1,r}` regularity of `W^{1,p}` solutions for coefficients of small mean
oscillation.** Let `1 < p`, `r < ∞`, `0 < θ < 1` and `0 < λ ≤ Λ`. There are constants `C` and
`δ > 0`, depending only on `n`, `p`, `r`, `θ`, `λ` and `Λ`, with the following property. Let `a` be
a measurable coefficient matrix on `ℝ^{n+1}`, not necessarily symmetric, whose VMO modulus at the
radius `r₀` is at most `δ`. Let `u ∈ W^{1,p}(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` weakly in `Ω`,
and let `B = B(x₀, R) ⊆ Ω` with `R ≤ r₀`, `a` uniformly elliptic on `B` with constants `λ, Λ`, and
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
        AEStronglyMeasurable a volume →
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤ ENNReal.ofReal δ →
        ∀ {Ω : Opens E} {x₀ : E} {R : ℝ}, R ≤ r₀ → UniformlyEllipticOn (ball x₀ R) a lam Lam →
        ball x₀ R ⊆ (Ω : Set E) →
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
  rcases le_total r p with hrp | hpr
  · refine ⟨1, 1, one_pos, fun {a r₀} _ _ {Ω x₀ R} _ _ hball u G f _ _ _ => ?_⟩
    rcases le_or_gt R 0 with hR | hR
    · simp [ball_eq_empty.2 (mul_nonpos_of_nonneg_of_nonpos hθ.le hR)]
    obtain ⟨h1, h2, h3⟩ := memLp_ball_and_eLpNorm_gradient_le_of_le hrp hθ1 hR hball u
    exact ⟨h1, h2, by simpa using h3.trans le_add_self⟩
  obtain ⟨C, δ, hδ, h⟩ :=
    exists_memLp_half_ball_and_eLpNorm_gradient_le (n := n) hp hpr hr_top lam Lam
  -- The small balls have radius `R / κ`, `κ = 16 / (1 - θ)`.
  have hθ' : 0 < 1 - θ := sub_pos.2 hθ1
  set κ : ℝ := 16 / (1 - θ) with hκ
  have hκ1 : 1 ≤ κ := (one_le_div hθ').2 (by linarith)
  have hκ0 : 0 < κ := one_pos.trans_le hκ1
  refine ⟨((1 + 8 * θ * κ) ^ (n + 1)).toNNReal * (C * (κ ^ (n + 1)).toNNReal), δ, hδ,
    fun {a r₀} ham hη {Ω x₀ R} hRr hell hball u G f hG hf hu => ?_⟩
  rcases le_or_gt R 0 with hR | hR
  · simp [ball_eq_empty.2 (mul_nonpos_of_nonneg_of_nonpos hθ.le hR)]
  have hs : 0 < R / κ := div_pos hR hκ0
  have hsR : 16 * (R / κ) = (1 - θ) * R := by
    rw [hκ]
    field_simp
  have hsub {y : E} (hy : y ∈ closedBall x₀ (θ * R)) : ball y (2 * (R / κ)) ⊆ ball x₀ R :=
    ball_subset_ball' (by linarith [mem_closedBall.1 hy])
  have hsub' {y : E} (hy : y ∈ closedBall x₀ (θ * R)) : ball y (R / κ) ⊆ ball x₀ R :=
    (ball_subset_ball (by linarith)).trans (hsub hy)
  have key {y : E} (hy : y ∈ closedBall x₀ (θ * R)) := h ham hη hs (by nlinarith)
    (hell.mono_set (hsub hy)) ((hsub' hy).trans hball) u G f
    (hG.mono_measure (Measure.restrict_mono (hsub' hy) le_rfl))
    (hf.mono_measure (Measure.restrict_mono (hsub' hy) le_rfl)) hu
  have hnhds (y : E) : ball y (1 / 2 * (R / κ)) ∈ 𝓝[closedBall x₀ (θ * R)] y :=
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds y (by positivity))
  have hle : volume.restrict (ball x₀ (θ * R)) ≤ volume.restrict (closedBall x₀ (θ * R)) :=
    Measure.restrict_mono ball_subset_closedBall le_rfl
  refine ⟨((isCompact_closedBall x₀ (θ * R)).memLp_restrict_of_forall_nhdsWithin fun y hy =>
      ⟨_, hnhds y, (key hy).1⟩).mono_measure hle,
    ((isCompact_closedBall x₀ (θ * R)).memLp_restrict_of_forall_nhdsWithin fun y hy =>
      ⟨_, hnhds y, (key hy).2.1⟩).mono_measure hle, ?_⟩
  refine (eLpNorm_ball_le_of_forall_eLpNorm_half_ball_le (hp.le.trans hpr) hR hθ hκ0 fun y hy =>
    (key hy).2.2.trans (mul_le_mul_right (interior_data_ball_div_le hp.le hR hκ1 (hsub' hy) G _ f)
      _)).trans_eq ?_
  simp only [ENNReal.coe_mul, ENNReal.ofReal, mul_assoc]

/-- **Interior `W^{1,r}` regularity of `W^{1,p}` solutions for coefficients of vanishing mean
oscillation.** Let `1 < p`, `r < ∞`, `0 < θ < 1` and `0 < λ ≤ Λ`. There is a constant `C`, depending
only on `n`, `p`, `r`, `θ`, `λ` and `Λ`, with the following property. Let `a` be a coefficient
matrix on `ℝ^{n+1}`, not necessarily symmetric, whose operators `a(x)` have vanishing mean
oscillation. Then there is a radius `r₀ > 0` such that, whenever `u ∈ W^{1,p}(Ω)` solves
`-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` weakly in `Ω`, `B = B(x₀, R) ⊆ Ω` with `R ≤ r₀`, `a` is uniformly
elliptic on `B` with constants `λ, Λ`, and `f, G ∈ Lʳ(B)`, both `u` and `∇u` lie in
`Lʳ(B(x₀, θ R))`, and

`‖∇u‖_{Lʳ(B(x₀, θ R))} ≤ C (‖G‖_{Lʳ(B)} + R ‖f‖_{Lʳ(B)} + |B|^(1/r - 1/p) ‖∇u‖_{Lᵖ(B)})`.

The radius depends on `a` only through its VMO modulus; see
`TauCeti.PDE.exists_memLp_gradient_ball_and_eLpNorm_le_of_vmoModulus_le_of_w1p`. -/
theorem exists_memLp_gradient_ball_and_eLpNorm_le_of_memVMO_of_w1p {p r : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hr_top : r ≠ ⊤) (lam Lam : ℝ) {θ : ℝ} (hθ : 0 < θ)
    (hθ1 : θ < 1) :
    ∃ C : ℝ≥0, ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
      ∃ r₀ : ℝ, 0 < r₀ ∧
        ∀ {Ω : Opens E} {x₀ : E} {R : ℝ}, R ≤ r₀ → UniformlyEllipticOn (ball x₀ R) a lam Lam →
        ball x₀ R ⊆ (Ω : Set E) →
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
  refine ⟨C, fun {a} hvmo => ?_⟩
  obtain ⟨hbmo, hη⟩ := memVMO_iff.1 hvmo
  obtain ⟨r₀, hr₀, hηr⟩ := hη _ (ENNReal.ofReal_pos.2 hδ)
  exact ⟨r₀, hr₀, hmain
    (Matrix.aestronglyMeasurable_toEuclideanCLM_iff.1 hbmo.locallyIntegrable.aestronglyMeasurable)
    hηr⟩

/-- **Local regularity in the full range of exponents, for coefficients of vanishing mean
oscillation.** Let `a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic on `Ω`, whose
operators `a(x)` have vanishing mean oscillation, and let `u ∈ W^{1,p}(Ω)`, `p > 1`, solve
`-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` weakly in `Ω`. If `f, G ∈ Lʳ_loc(Ω)` with `r < ∞`, then
`u, ∇u ∈ Lʳ_loc(Ω)`. For `r = 2` this says that a `W^{1,p}` solution with `p < 2` has locally finite
energy when the data are locally square integrable. -/
theorem memLpLoc_value_and_memLpLoc_gradient_of_memVMO {p r : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hr_top : r ≠ ⊤) {lam Lam : ℝ} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    {Ω : Opens E} (hell : UniformlyEllipticOn Ω a lam Lam) {u : W1p volume Ω p} {G : E → E}
    {f : E → ℝ} (hG : MemLpLoc r Ω G volume) (hf : MemLpLoc r Ω f volume)
    (hu : ∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, matrixBilinearForm (a x) (∇ φ x) (W1p.gradient u x) =
      (∫ x in Ω, f x * φ x) + ∫ x in Ω, ⟪G x, ∇ φ x⟫_ℝ) :
    MemLpLoc r Ω (W1p.value u) volume ∧ MemLpLoc r Ω (W1p.gradient u) volume := by
  obtain ⟨_, h⟩ := exists_memLp_gradient_ball_and_eLpNorm_le_of_memVMO_of_w1p (n := n) hp hr_top
    lam Lam one_half_pos one_half_lt_one
  obtain ⟨r₀, hr₀, h⟩ := h hvmo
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
    obtain ⟨h1, h2, -⟩ := h (min_le_right _ _) (hell.mono_set (ball_subset_closedBall.trans hRΩ))
      (ball_subset_closedBall.trans hRΩ) u G f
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
on `ℝ^{n+1}`, not necessarily symmetric, whose VMO modulus at the radius `r₀` is at most `λ δ`. Let
`u ∈ W^{1,p}(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` weakly in `Ω`, and let `B = B(x₀, R) ⊆ Ω` with
`R ≤ r₀`, `a` uniformly elliptic on `B` with constants `λ ≤ Λ ≤ ratio · λ`, and `f, G ∈ Lʳ(B)`.
Then `u` and `∇u` lie in `Lʳ(B(x₀, θ R))`, and

`‖∇u‖_{Lʳ(B(x₀, θ R))} ≤ C ((‖G‖_{Lʳ(B)} + R ‖f‖_{Lʳ(B)}) / λ + |B|^(1/r - 1/p) ‖∇u‖_{Lᵖ(B)})`.

Dividing `a`, `f` and `G` by `λ` changes neither the weak solutions nor the two sides of the
estimate; compare `TauCeti.PDE.exists_memLp_gradient_ball_and_eLpNorm_le_of_vmoModulus_le_of_w1p`,
whose constants depend on `λ` and `Λ` separately. -/
theorem exists_memLp_gradient_ball_and_eLpNorm_le_of_vmoModulus_le_of_w1p_of_le_mul
    {p r : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hr_top : r ≠ ⊤) (ratio : ℝ) {θ : ℝ} (hθ : 0 < θ)
    (hθ1 : θ < 1) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ lam Lam : ℝ},
        AEStronglyMeasurable a volume → Lam ≤ ratio * lam →
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤
          ENNReal.ofReal (lam * δ) →
        ∀ {Ω : Opens E} {x₀ : E} {R : ℝ}, R ≤ r₀ → UniformlyEllipticOn (ball x₀ R) a lam Lam →
        ball x₀ R ⊆ (Ω : Set E) →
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
    fun {a r₀ lam Lam} ham hratio hη {Ω x₀ R} hRr hell hball u G f hG hf hu => ?_⟩
  have hlam := hell.pos
  have key := h (ham.const_smul lam⁻¹)
    (by
      simp only [Pi.smul_apply, map_smul]
      exact vmoModulus_inv_smul_le hlam (hη.trans_eq (ENNReal.ofReal_mul hlam.le)))
    hRr (hell.inv_smul_of_le_mul hratio) hball u (lam⁻¹ • G) (lam⁻¹ • f)
    (hG.const_smul lam⁻¹) (hf.const_smul lam⁻¹)
    (setIntegral_matrixBilinearForm_smul_eq hu lam⁻¹)
  rwa [eLpNorm_const_smul, eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_pos.2 hlam).le,
    mul_left_comm (ENNReal.ofReal R), ← mul_add] at key

/-- **Interior `W^{1,r}` regularity of `W^{1,p}` solutions for coefficients of vanishing mean
oscillation, normalized by the ellipticity constant.** Let `1 < p`, `r < ∞` and `0 < θ < 1`. There
is a constant `C`, depending only on `n`, `p`, `r`, `θ` and a bound `ratio` for the ellipticity
ratio `Λ / λ`, with the following property. Let `Λ ≤ ratio · λ`, and let `a` be a
coefficient matrix on `ℝ^{n+1}`, not necessarily symmetric, whose operators `a(x)` have vanishing
mean oscillation. Then there is a radius `r₀ > 0` such that, whenever `u ∈ W^{1,p}(Ω)` solves
`-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` weakly in `Ω`, `B = B(x₀, R) ⊆ Ω` with `R ≤ r₀`, `a` is uniformly
elliptic on `B` with constants `λ, Λ`, and `f, G ∈ Lʳ(B)`, both `u` and `∇u` lie in
`Lʳ(B(x₀, θ R))`, and

`‖∇u‖_{Lʳ(B(x₀, θ R))} ≤ C ((‖G‖_{Lʳ(B)} + R ‖f‖_{Lʳ(B)}) / λ + |B|^(1/r - 1/p) ‖∇u‖_{Lᵖ(B)})`.

The radius depends on `a` only through `λ` and its VMO modulus; see
`TauCeti.PDE.exists_memLp_gradient_ball_and_eLpNorm_le_of_vmoModulus_le_of_w1p_of_le_mul`. -/
theorem exists_memLp_gradient_ball_and_eLpNorm_le_of_memVMO_of_w1p_of_le_mul
    {p r : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hr_top : r ≠ ⊤) (ratio : ℝ) {θ : ℝ} (hθ : 0 < θ)
    (hθ1 : θ < 1) :
    ∃ C : ℝ≥0, ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ},
      MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume → Lam ≤ ratio * lam →
      ∃ r₀ : ℝ, 0 < r₀ ∧
        ∀ {Ω : Opens E} {x₀ : E} {R : ℝ}, R ≤ r₀ → UniformlyEllipticOn (ball x₀ R) a lam Lam →
        ball x₀ R ⊆ (Ω : Set E) →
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
  refine ⟨C, fun {a lam Lam} hvmo hratio => ?_⟩
  rcases le_or_gt lam 0 with hlam | hlam
  · exact ⟨1, one_pos, fun _ hell => absurd hell.pos hlam.not_gt⟩
  obtain ⟨hbmo, hη⟩ := memVMO_iff.1 hvmo
  obtain ⟨r₀, hr₀, hηr⟩ := hη _ (ENNReal.ofReal_pos.2 (mul_pos hlam hδ))
  exact ⟨r₀, hr₀, hmain
    (Matrix.aestronglyMeasurable_toEuclideanCLM_iff.1 hbmo.locallyIntegrable.aestronglyMeasurable)
    hratio hηr⟩

end Interior

end PDE

end TauCeti
