/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Boundary.Curved.VanishingMeanOscillation.Regularity
import TauCeti.Analysis.Matrix.EuclideanLin.BoundedMeanOscillation
import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.FullRange
import TauCeti.Topology.MetricSpace.Bounded

/-!
# The `W^{1,p}` Dirichlet problem on a `C¹` domain for VMO coefficients, `1 < p < ∞`

Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C¹` graph boundary (`Set.HasC1GraphBoundary`), and let
`a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic on `Ω` with constants `0 < λ ≤ Λ`, not
assumed symmetric or continuous, whose operators `a(x)` have vanishing mean oscillation. No
ellipticity or bound is assumed off `Ω`. This file treats the Dirichlet problem

`-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in `Ω`, `u = 0` on `∂Ω`,

for weak solutions `u ∈ W^{1,p}_0(Ω)`, tested against `C_c^∞(Ω)`, at every exponent `1 < p < ∞`.

* **Well-posedness.** For every `F ∈ Lᵖ(Ω; ℝ^{n+1})` there is exactly one weak solution in
  `W^{1,p}_0(Ω)`
  (`TauCeti.PDE.existsUnique_forall_testFunction_eq_divergence_of_memVMO_of_contDiff_graph`).
* **Regularity.** Let `1 < p ≤ ∞` and `1 < r < ∞`. If `F ∈ Lʳ(Ω)`, then a weak solution
  `u ∈ W^{1,p}_0(Ω)` lies in `W^{1,r}_0(Ω)`, with `‖∇u‖_{Lʳ(Ω)} ≤ C ‖F‖_{Lʳ(Ω)}`
  (`TauCeti.PDE.exists_w1p0_ae_eq_and_eLpNorm_gradient_le_of_memVMO_of_contDiff_graph`). For
  `r = p` this is the a priori estimate for every weak solution in `W^{1,p}_0(Ω)`.

The solution does not need to have finite energy: `p < 2` is allowed. This is the global counterpart
of the interior regularity theorem
`TauCeti.PDE.exists_memLp_gradient_ball_and_eLpNorm_le_of_memVMO_of_w1p`.

Both statements hold uniformly in the coefficients. There is a threshold `δ > 0`, depending only on
`n`, the exponents and a bound for `Λ / λ`, such that it is enough that the VMO modulus of `a` is at
most `λ δ` at some scale `r₀`, and then the constant depends on `a` only through `λ`, the bound for
`Λ / λ` and `r₀`; in this form the unique solution also obeys the estimate with `r = p` (see
`TauCeti.PDE.existsUnique_forall_testFunction_eq_and_eLpNorm_le_of_vmoModulus_le_of_contDiff_graph`
and `TauCeti.PDE.exists_w1p0_ae_eq_and_eLpNorm_gradient_le_of_vmoModulus_le_of_contDiff_graph`).

## The argument

A `C¹` domain is Reifenberg flat at a small scale, and the VMO modulus of `a` controls its mean
oscillation on balls
(`Set.HasC1GraphBoundary.exists_isReifenbergFlat_and_setAverage_le_of_vmoModulus_le`), so these are
the theorems on Reifenberg-flat domains of
`TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.FullRange`.

## References

* P. Auscher, M. Qafsaoui, *Observations on `W^{1,p}` estimates for divergence elliptic equations
  with VMO coefficients*, Boll. Unione Mat. Ital. Sez. B (8) **5** (2002), 487–509.
* S.-S. Byun, L. Wang, *Elliptic equations with BMO coefficients in Reifenberg domains*, Comm. Pure
  Appl. Math. **57** (2004), 1283–1310, Theorem 1.5.
-/

public section

open MeasureTheory Metric Set TopologicalSpace Matrix
open scoped ENNReal NNReal InnerProductSpace Distributions Gradient

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- **Global `W^{1,r}` regularity of `W^{1,p}` solutions on a bounded `C¹` domain, uniformly in the
VMO modulus of the coefficients.** Let `1 < p ≤ ∞` and `1 < r < ∞`, and fix `ratio`. There
are constants `C` and `δ > 0`, depending only on `n`, `p`, `r` and `ratio`, with the following
property. Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C¹` graph boundary
(`Set.HasC1GraphBoundary`). Then there is a radius `R > 0` such that for every scale `r₀ > 0` and
every coefficient matrix `a` on `ℝ^{n+1}`, measurable and uniformly elliptic on `Ω` with constants
`λ ≤ Λ ≤ ratio · λ`, whose operators `a(x)` have VMO modulus at most `λ δ` at the scale `r₀`, every
weak solution `u ∈ W^{1,p}_0(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` with `F ∈ Lʳ(Ω; ℝ^{n+1})` lies in
`W^{1,r}_0(Ω)`: some `w ∈ W^{1,r}_0(Ω)` has its value and gradient, and

`‖∇u‖_{Lʳ(Ω)} ≤ C (1 + (|Ω| / |B(0, min r₀ R)|)^(1/2)) ‖F‖_{Lʳ(Ω)} / λ`. -/
theorem exists_w1p0_ae_eq_and_eLpNorm_gradient_le_of_vmoModulus_le_of_contDiff_graph
    {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hp : 1 < p) (hr : 1 < r) (hr_top : r ≠ ⊤)
    (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∀ {Ω : Opens E}, Bornology.IsBounded (Ω : Set E) →
      (Ω : Set E).HasC1GraphBoundary → ∃ R : ℝ, 0 < R ∧
        ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ lam Lam : ℝ}, 0 < r₀ →
          AEStronglyMeasurable a (volume.restrict Ω) →
          UniformlyEllipticOn (Ω : Set E) a lam Lam →
          Lam ≤ ratio * lam →
          vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤
            ENNReal.ofReal (lam * δ) →
          ∀ (u : W1p0 volume Ω p) (F : E → E), MemLp F r (volume.restrict Ω) →
            (∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, matrixBilinearForm (a x) (∇ (φ : E → ℝ) x)
              (W1p.gradient (u : W1p volume Ω p) x) = -∫ x in Ω, ⟪F x, ∇ (φ : E → ℝ) x⟫_ℝ) →
            ∃ w : W1p0 volume Ω r,
              W1p.value (w : W1p volume Ω r) =ᵐ[volume.restrict (Ω : Set E)]
                  W1p.value (u : W1p volume Ω p) ∧
                W1p.gradient (w : W1p volume Ω r) =ᵐ[volume.restrict (Ω : Set E)]
                  W1p.gradient (u : W1p volume Ω p) ∧
                eLpNorm (W1p.gradient (u : W1p volume Ω p)) r (volume.restrict Ω) ≤
                  C * (1 + (volume (Ω : Set E) / volume (ball (0 : E) (min r₀ R))) ^ (2⁻¹ : ℝ)) *
                    eLpNorm F r (volume.restrict Ω) / ENNReal.ofReal lam := by
  obtain ⟨C, δ, hδ, hreg⟩ :=
    exists_w1p0_ae_eq_and_eLpNorm_gradient_le_of_isReifenbergFlat (n := n) hp hr hr_top ratio
  -- The oscillation relative to `Ω` is at most twice the VMO modulus.
  refine ⟨C, δ / 2, half_pos hδ, fun {Ω} hΩ hbdry => ?_⟩
  obtain ⟨R, hR, hRΩ⟩ := hbdry.exists_isReifenbergFlat_and_setAverage_le_of_vmoModulus_le
    Ω.isOpen.measurableSet hΩ.isCompact_frontier hδ
  refine ⟨R, hR, fun {a r₀ lam Lam} hr₀ ham hell hratio hη u F hF hu => ?_⟩
  obtain ⟨hflat, hosc⟩ := hRΩ ham hell (mul_pos hell.pos (half_pos hδ)).le hη
  rw [show 2 * (lam * (δ / 2)) = δ * lam by ring] at hosc
  exact hreg hΩ hell hratio ham (lt_min hr₀ hR) hflat hosc hF hu

/-- **Well-posedness of the Dirichlet problem on a bounded `C¹` domain for coefficients of small VMO
modulus, `1 < p < ∞`.** Let `1 < p < ∞` and fix `ratio`. There are constants `C` and `δ > 0`,
depending only on `n`, `p` and `ratio`, with the following property. Let `Ω ⊆ ℝ^{n+1}` be a bounded
open set with `C¹` graph boundary (`Set.HasC1GraphBoundary`). Then there is a radius `R > 0` such
that for every scale `r₀ > 0` and every coefficient matrix `a` on `ℝ^{n+1}`, measurable and
uniformly elliptic on `Ω` with constants `λ ≤ Λ ≤ ratio · λ`, whose operators `a(x)` have VMO
modulus at most `λ δ` at the scale `r₀`, and every `F ∈ Lᵖ(Ω; ℝ^{n+1})`, the problem
`-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in `Ω`, `u = 0` on `∂Ω`, has exactly one weak solution `u ∈ W^{1,p}_0(Ω)`, and
it obeys

`‖∇u‖_{Lᵖ(Ω)} ≤ C (1 + (|Ω| / |B(0, min r₀ R)|)^(1/2)) ‖F‖_{Lᵖ(Ω)} / λ`. -/
theorem existsUnique_forall_testFunction_eq_and_eLpNorm_le_of_vmoModulus_le_of_contDiff_graph
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∀ {Ω : Opens E}, Bornology.IsBounded (Ω : Set E) →
      (Ω : Set E).HasC1GraphBoundary → ∃ R : ℝ, 0 < R ∧
        ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {F : E → E} {r₀ lam Lam : ℝ}, 0 < r₀ →
          AEStronglyMeasurable a (volume.restrict Ω) →
          UniformlyEllipticOn (Ω : Set E) a lam Lam →
          Lam ≤ ratio * lam →
          vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤
            ENNReal.ofReal (lam * δ) →
          MemLp F p (volume.restrict Ω) →
          (∃! u : W1p0 volume Ω p, ∀ φ : 𝓓(Ω, ℝ),
            ∫ x in Ω, matrixBilinearForm (a x) (∇ (φ : E → ℝ) x)
              (W1p.gradient (u : W1p volume Ω p) x) = -∫ x in Ω, ⟪F x, ∇ (φ : E → ℝ) x⟫_ℝ) ∧
            ∀ u : W1p0 volume Ω p, (∀ φ : 𝓓(Ω, ℝ),
              ∫ x in Ω, matrixBilinearForm (a x) (∇ (φ : E → ℝ) x)
                (W1p.gradient (u : W1p volume Ω p) x) = -∫ x in Ω, ⟪F x, ∇ (φ : E → ℝ) x⟫_ℝ) →
              eLpNorm (W1p.gradient (u : W1p volume Ω p)) p (volume.restrict Ω) ≤
                C * (1 + (volume (Ω : Set E) / volume (ball (0 : E) (min r₀ R))) ^ (2⁻¹ : ℝ)) *
                  eLpNorm F p (volume.restrict Ω) / ENNReal.ofReal lam := by
  obtain ⟨C, δ, hδ, hwell⟩ :=
    existsUnique_forall_testFunction_eq_and_eLpNorm_le_of_isReifenbergFlat (n := n) hp hp_top ratio
  -- The oscillation relative to `Ω` is at most twice the VMO modulus.
  refine ⟨C, δ / 2, half_pos hδ, fun {Ω} hΩ hbdry => ?_⟩
  obtain ⟨R, hR, hRΩ⟩ := hbdry.exists_isReifenbergFlat_and_setAverage_le_of_vmoModulus_le
    Ω.isOpen.measurableSet hΩ.isCompact_frontier hδ
  refine ⟨R, hR, fun {a F r₀ lam Lam} hr₀ ham hell hratio hη hF => ?_⟩
  obtain ⟨hflat, hosc⟩ := hRΩ ham hell (mul_pos hell.pos (half_pos hδ)).le hη
  rw [show 2 * (lam * (δ / 2)) = δ * lam by ring] at hosc
  exact hwell hΩ hell hratio ham (lt_min hr₀ hR) hflat hosc hF

/-- **Global `W^{1,r}` regularity of `W^{1,p}` solutions on a bounded `C¹` domain for coefficients
of vanishing mean oscillation.** Let `1 < p ≤ ∞` and `1 < r < ∞`, let `Ω ⊆ ℝ^{n+1}` be a bounded
open set with `C¹` graph boundary (`Set.HasC1GraphBoundary`), and let `a` be a coefficient matrix on
`ℝ^{n+1}`, uniformly elliptic on `Ω`, not assumed symmetric or continuous, whose operators `a(x)`
have vanishing mean oscillation. There is a constant `C` such that every weak solution
`u ∈ W^{1,p}_0(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` with `F ∈ Lʳ(Ω; ℝ^{n+1})` lies in `W^{1,r}_0(Ω)`: some
`w ∈ W^{1,r}_0(Ω)` has its value and gradient, and `‖∇u‖_{Lʳ(Ω)} ≤ C ‖F‖_{Lʳ(Ω)}`.

For `p < 2` the solution is not assumed to have finite energy. The dependence of `C` on `a` is made
explicit in
`TauCeti.PDE.exists_w1p0_ae_eq_and_eLpNorm_gradient_le_of_vmoModulus_le_of_contDiff_graph`. -/
theorem exists_w1p0_ae_eq_and_eLpNorm_gradient_le_of_memVMO_of_contDiff_graph {p r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hp : 1 < p) (hr : 1 < r) (hr_top : r ≠ ⊤) {Ω : Opens E}
    (hΩ : Bornology.IsBounded (Ω : Set E)) (hbdry : (Ω : Set E).HasC1GraphBoundary)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume) {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (Ω : Set E) a lam Lam) :
    ∃ C : ℝ≥0, ∀ (u : W1p0 volume Ω p) (F : E → E), MemLp F r (volume.restrict Ω) →
      (∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, matrixBilinearForm (a x) (∇ (φ : E → ℝ) x)
        (W1p.gradient (u : W1p volume Ω p) x) = -∫ x in Ω, ⟪F x, ∇ (φ : E → ℝ) x⟫_ℝ) →
      ∃ w : W1p0 volume Ω r,
        W1p.value (w : W1p volume Ω r) =ᵐ[volume.restrict (Ω : Set E)]
            W1p.value (u : W1p volume Ω p) ∧
          W1p.gradient (w : W1p volume Ω r) =ᵐ[volume.restrict (Ω : Set E)]
            W1p.gradient (u : W1p volume Ω p) ∧
          eLpNorm (W1p.gradient (u : W1p volume Ω p)) r (volume.restrict Ω) ≤
            C * eLpNorm F r (volume.restrict Ω) := by
  have hlam := hell.pos
  obtain ⟨C, δ, hδ, hunif⟩ :=
    exists_w1p0_ae_eq_and_eLpNorm_gradient_le_of_vmoModulus_le_of_contDiff_graph (n := n) hp hr
      hr_top (Lam / lam)
  obtain ⟨R, hR, hest⟩ := hunif hΩ hbdry
  -- The VMO modulus of `a` falls below `λ δ` at some scale `r₀`.
  obtain ⟨r₀, hr₀, hη⟩ :=
    (memVMO_iff.1 hvmo).2 (ENNReal.ofReal (lam * δ)) (ENNReal.ofReal_pos.2 (mul_pos hlam hδ))
  obtain ⟨C', hC'⟩ := exists_coe_eq_mul_one_add_rpow C hΩ.measure_lt_top.ne (lt_min hr₀ hR)
  refine ⟨C' / lam.toNNReal, fun u F hF hu => ?_⟩
  obtain ⟨w, hval, hgrad, hle⟩ := hest hr₀ (aestronglyMeasurable_of_memBMO_toEuclideanCLM
    hvmo.memBMO).restrict hell (div_mul_cancel₀ Lam hlam.ne').ge hη u F hF hu
  refine ⟨w, hval, hgrad, hle.trans_eq ?_⟩
  rw [← hC', ENNReal.coe_div (Real.toNNReal_pos.2 hlam).ne', ENNReal.ofReal,
    ENNReal.mul_div_right_comm]

/-- **Well-posedness of the Dirichlet problem on a bounded `C¹` domain for coefficients of vanishing
mean oscillation, `1 < p < ∞`.** Let `1 < p < ∞`, let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C¹`
graph boundary (`Set.HasC1GraphBoundary`), and let `a` be a coefficient matrix on `ℝ^{n+1}`,
uniformly elliptic on `Ω`, not assumed symmetric or continuous, whose operators `a(x)` have
vanishing mean oscillation. For every `F ∈ Lᵖ(Ω; ℝ^{n+1})` the problem `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in `Ω`,
`u = 0` on `∂Ω`, has exactly one weak solution `u ∈ W^{1,p}_0(Ω)`. It obeys the estimate of
`TauCeti.PDE.exists_w1p0_ae_eq_and_eLpNorm_gradient_le_of_memVMO_of_contDiff_graph` with
`r = p`. -/
theorem existsUnique_forall_testFunction_eq_divergence_of_memVMO_of_contDiff_graph {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) {Ω : Opens E}
    (hΩ : Bornology.IsBounded (Ω : Set E)) (hbdry : (Ω : Set E).HasC1GraphBoundary)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume) {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (Ω : Set E) a lam Lam) {F : E → E}
    (hF : MemLp F p (volume.restrict Ω)) :
    ∃! u : W1p0 volume Ω p, ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in Ω, matrixBilinearForm (a x) (∇ (φ : E → ℝ) x)
        (W1p.gradient (u : W1p volume Ω p) x) = -∫ x in Ω, ⟪F x, ∇ (φ : E → ℝ) x⟫_ℝ := by
  have hlam := hell.pos
  obtain ⟨_, δ, hδ, hwell⟩ :=
    existsUnique_forall_testFunction_eq_and_eLpNorm_le_of_vmoModulus_le_of_contDiff_graph (n := n)
      hp hp_top (Lam / lam)
  obtain ⟨_, -, hwell⟩ := hwell hΩ hbdry
  obtain ⟨r₀, hr₀, hη⟩ :=
    (memVMO_iff.1 hvmo).2 (ENNReal.ofReal (lam * δ)) (ENNReal.ofReal_pos.2 (mul_pos hlam hδ))
  exact (hwell hr₀ (aestronglyMeasurable_of_memBMO_toEuclideanCLM hvmo.memBMO).restrict hell
    (div_mul_cancel₀ Lam hlam.ne').ge hη hF).1

end PDE

end TauCeti
