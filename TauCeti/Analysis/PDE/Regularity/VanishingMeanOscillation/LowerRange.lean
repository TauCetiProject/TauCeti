/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.GlobalEstimate
public import TauCeti.Analysis.PDE.Regularity.Boundary.LowerRange
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.Regularity.HarmonicReplacement
import TauCeti.Data.ENNReal.Holder

/-!
# The global `W^{1,p}` estimate on Reifenberg-flat domains below `2`

Let `Ω ⊆ ℝ^{n+1}` be open, of finite measure and `(δ, R₀)`-Reifenberg flat
(`Set.IsReifenbergFlat`), and let `a` be measurable and uniformly elliptic on `Ω` with constants
`0 < λ ≤ Λ`, neither symmetric nor continuous in general, with mean oscillation at most `δ λ`
relative to `Ω` on every ball of radius at most `R₀`. Let `1 < p ≤ 2`, with conjugate exponent
`q ≥ 2`. This file proves the `W^{1,p}` estimate, existence and uniqueness for the Dirichlet
problem

`-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in `Ω`, `u = 0` on `∂Ω`,

with `F ∈ Lᵖ(Ω; ℝ^{n+1})`, which need not be square integrable. In each statement `δ > 0` and the
constant `C` depend only on `n`, `p`, `λ` and `Λ`; the scale `R₀` and the measure of `Ω` enter only
through the dimensionless factor `1 + (|Ω| / |B(0, R₀)|)^(1/2)`.

* **The estimate.** Every `u ∈ W^{1,p}_0(Ω)` with `∫_Ω ⟪∇v, a ∇u⟫ = -∫_Ω ⟪F, ∇v⟫` for every
  `v ∈ H¹₀(Ω)` with `∇v ∈ L^q(Ω)` satisfies
  `‖∇u‖_{Lᵖ(Ω)} ≤ C (1 + (|Ω| / |B(0, R₀)|)^(1/2)) ‖F‖_{Lᵖ(Ω)}`
  (`TauCeti.PDE.exists_eLpNorm_gradient_le_of_isReifenbergFlat_of_le_two`). On a bounded domain
  the same holds for solutions tested against `W^{1,q}_0(Ω)`
  (`exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_isReifenbergFlat`, in the
  `TauCeti.PDE` namespace).
* **Existence.** For every `F ∈ Lᵖ(Ω; ℝ^{n+1})` there is `u ∈ W^{1,p}_0(Ω)` with
  `a(u, v) = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ W^{1,q}_0(Ω)`, obeying the estimate
  (`exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_le_of_isReifenbergFlat`, in the
  `TauCeti.PDE` namespace).
* **Well-posedness.** On a bounded domain this solution is unique
  (`existsUnique_forall_energyFormIntegral_eq_divergence_of_isReifenbergFlat`, in the
  `TauCeti.PDE` namespace).

Together with the estimate for `2 < p < ∞`
(`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_mul_of_isReifenbergFlat`), this gives the
global gradient estimate of Byun and Wang on Reifenberg-flat domains at every exponent
`1 < p < ∞`.

## The argument

The estimate is the dual of the regularity statement for the adjoint problem
(`TauCeti.PDE.eLpNorm_gradient_le_of_forall_eLpNorm_gradient_le_transpose`), as for `C¹` domains in
`TauCeti.Analysis.PDE.Regularity.Boundary.Curved.VanishingMeanOscillation.LowerRange`. The adjoint
coefficient `aᵀ` is uniformly elliptic with the constants of `a`, and it has the same mean
oscillation as `a` with respect to the transposed constant matrices, since transposing does not
change the norm of a matrix bilinear form (`TauCeti.PDE.norm_matrixBilinearForm_transpose`). So
for `q > 2` the solution `v ∈ H¹₀(Ω)` of `-∂ⱼ(aⁱʲ ∂ᵢv) = ∂ᵢgⁱ` has
`‖∇v‖_{L^q} ≤ C (1 + (|Ω| / |B(0, R₀)|)^(1/2)) ‖g‖_{L^q}`; for `q = 2` this is the energy estimate.
Because these constants do not depend on `Ω` or `a`, neither does the dual constant. Existence
follows by density
(`TauCeti.PDE.exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_gradient_le`). A
Reifenberg-flat set has exterior measure density
(`Set.IsReifenbergFlat.mul_measureReal_ball_le_measureReal_ball_diff_of_notMem`), so on a bounded
domain the two classes of test functions agree
(`TauCeti.PDE.forall_energyFormIntegral_eq_iff_of_measureReal_ball_diff`), and uniqueness follows
from the estimate with datum `0`
(`TauCeti.PDE.eq_of_forall_energyFormIntegral_eq_divergence_of_eLpNorm_gradient_le`).

## References

* S.-S. Byun, L. Wang, *Elliptic equations with BMO coefficients in Reifenberg domains*, Comm. Pure
  Appl. Math. **57** (2004), 1283–1310, Theorem 1.5 (the range `1 < p < 2` by duality).
* N. G. Meyers, *An `Lᵖ`-estimate for the gradient of solutions of second order elliptic
  divergence equations*, Ann. Scuola Norm. Sup. Pisa **17** (1963), 189–206, Theorem 1 (the
  duality argument below `2`).
-/

public section

open MeasureTheory Metric Module Set TopologicalSpace Matrix
open scoped ENNReal InnerProductSpace NNReal

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- **The adjoint estimate at every `q ≥ 2`.** For `2 ≤ q < ∞` and `0 < λ` there are `C` and
`δ > 0`, depending only on `n`, `q`, `λ` and `Λ`, such that under the hypotheses of
`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_mul_of_isReifenbergFlat` on `a`, every
`v ∈ H¹₀(Ω)` solving the adjoint problem `-∂ⱼ(aⁱʲ ∂ᵢv) = ∂ᵢgⁱ` with `g ∈ L² ∩ L^q` has
`∇v ∈ L^q(Ω)` and `‖∇v‖_{L^q} ≤ C (1 + (|Ω| / |B(0, R₀)|)^(1/2)) ‖g‖_{L^q}`. This is the hypothesis
of the duality argument. -/
private theorem exists_eLpNorm_gradient_transpose_le_of_isReifenbergFlat {q : ℝ≥0∞} (hq : 2 ≤ q)
    (hq_top : q ≠ ⊤) {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {Omega : Opens E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {R₀ : ℝ},
      UniformlyEllipticOn (Omega : Set E) a lam Lam →
      AEStronglyMeasurable a (volume.restrict (Omega : Set E)) → volume (Omega : Set E) ≠ ⊤ →
      0 < R₀ → (Omega : Set E).IsReifenbergFlat δ R₀ →
      (∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        UniformlyEllipticOn (Omega : Set E) (fun _ => A) lam Lam ∧
          ⨍ w in ball z ρ, (Omega : Set E).indicator
            (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ * lam) →
      ∀ (v : W1p0 volume Omega 2) (g : E → E), MemLp g 2 (volume.restrict (Omega : Set E)) →
        MemLp g q (volume.restrict (Omega : Set E)) →
        (∀ w : W1p0 volume Omega 2, energyFormH1 (fun x => (a x)ᵀ) 0 0 (v : W1p volume Omega 2)
          (w : W1p volume Omega 2) =
            -∫ x in Omega, ⟪g x, W1p.gradient (w : W1p volume Omega 2) x⟫_ℝ) →
        MemLp (W1p.gradient (v : W1p volume Omega 2)) q (volume.restrict (Omega : Set E)) ∧
          eLpNorm (W1p.gradient (v : W1p volume Omega 2)) q (volume.restrict (Omega : Set E)) ≤
            C * (1 + (volume (Omega : Set E) / volume (ball (0 : E) R₀)) ^ (2⁻¹ : ℝ)) *
              eLpNorm g q (volume.restrict (Omega : Set E)) := by
  -- The adjoint equation in the form `-∂ⱼ(aⁱʲ ∂ᵢv) = -div (-g)`.
  have hneg {Omega : Opens E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {v : W1p0 volume Omega 2} {g : E → E}
      (hv : ∀ w : W1p0 volume Omega 2, energyFormH1 (fun x => (a x)ᵀ) 0 0 (v : W1p volume Omega 2)
        (w : W1p volume Omega 2) =
          -∫ x in Omega, ⟪g x, W1p.gradient (w : W1p volume Omega 2) x⟫_ℝ)
      (w : W1p0 volume Omega 2) : energyFormH1 (fun x => (a x)ᵀ) 0 0 (v : W1p volume Omega 2)
        (w : W1p volume Omega 2) =
          ∫ x in Omega, ⟪(-g) x, W1p.gradient (w : W1p volume Omega 2) x⟫_ℝ := by
    simp only [hv w, Pi.neg_apply, inner_neg_left, integral_neg]
  rcases hq.eq_or_lt with rfl | hq2
  · -- For `q = 2` this is the energy estimate `‖∇v‖_{L²} ≤ ‖g‖_{L²} / λ`.
    refine ⟨(ENNReal.ofReal lam)⁻¹.toNNReal, 1, one_pos,
      fun {Omega a R₀} ha ham hfin _ _ _ v g hg2 _ hv => ⟨Lp.memLp _, ?_⟩⟩
    have hE := ha.transpose.eLpNorm_gradient_two_le_mul_eLpNorm_of_mem_w1p0Submodule
      (continuous_id.matrix_transpose.comp_aestronglyMeasurable ham) hfin v.property
      (energyFormH1_ofTestFunctionₗ_eq_setIntegral_inner_of_forall_w1p0 (hneg hv)) le_rfl hg2.neg
    rw [ENNReal.toReal_ofNat, sub_self, ENNReal.rpow_zero, one_mul, eLpNorm_neg] at hE
    rw [ENNReal.coe_toNNReal (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hlam).ne')]
    exact hE.trans (by gcongr; exact le_mul_of_one_le_right' le_self_add)
  · -- For `q > 2` this is the estimate of Byun and Wang for the coefficient `aᵀ`.
    obtain ⟨C, δ, hδ, hC⟩ :=
      exists_memLp_gradient_and_eLpNorm_le_mul_of_isReifenbergFlat (n := n) hq2 hq_top
        (Lam := Lam) hlam
    refine ⟨C, δ, hδ, fun {Omega a R₀} ha ham hfin hR₀ hflat hosc v g _ hgq hv => ?_⟩
    have hosc' (z : E) (ρ : ℝ) (hρ : 0 < ρ) (hρR : ρ ≤ R₀) :
        ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
          UniformlyEllipticOn (Omega : Set E) (fun _ => A) lam Lam ∧
            ⨍ w in ball z ρ, (Omega : Set E).indicator
              (fun w => ‖matrixBilinearForm (a w)ᵀ - matrixBilinearForm A‖) w ≤ δ * lam := by
      obtain ⟨A, hA, hAosc⟩ := hosc z ρ hρ hρR
      refine ⟨Aᵀ, hA.transpose, ?_⟩
      simpa only [← matrixBilinearForm_sub, ← Matrix.transpose_sub,
        norm_matrixBilinearForm_transpose] using hAosc
    simpa only [eLpNorm_neg] using hC ha.transpose
      (continuous_id.matrix_transpose.comp_aestronglyMeasurable ham) hfin (hneg hv) hR₀ hflat
      hosc' hgq.neg

/-- **The global `W^{1,p}` estimate on Reifenberg-flat domains, `1 < p ≤ 2`.** Let `1 < p ≤ 2` with
conjugate exponent `q`, and let `0 < λ`. There are constants `C` and `δ > 0`, depending only on
`n`, `p`, `λ` and `Λ`, with the following property. Let `Ω ⊆ ℝ^{n+1}` be open, of finite measure
and `(δ, R₀)`-Reifenberg flat for some `R₀ > 0`. Let `a` be measurable and uniformly elliptic on
`Ω` with constants `λ, Λ`, with mean oscillation at most `δ λ` relative to `Ω` on every ball `B`
of radius at most `R₀`: some constant matrix `A_B`, uniformly elliptic on `Ω` with the same
constants, has `⨍_B 1_Ω ‖a - A_B‖ ≤ δ λ`. Then every `u ∈ W^{1,p}_0(Ω)` solving
`-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in the sense that `∫_Ω ⟪∇v, a ∇u⟫ = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ H¹₀(Ω)` with
`∇v ∈ L^q(Ω)` satisfies

`‖∇u‖_{Lᵖ(Ω)} ≤ C (1 + (|Ω| / |B(0, R₀)|)^(1/2)) ‖F‖_{Lᵖ(Ω)}`.

The coefficients need not be symmetric or continuous. For `2 < p < ∞` the corresponding estimate
is `TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_mul_of_isReifenbergFlat`. -/
theorem exists_eLpNorm_gradient_le_of_isReifenbergFlat_of_le_two {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2) {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {Omega : Opens E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {F : E → E}
        {u : W1p0 volume Omega p} {R₀ : ℝ},
      UniformlyEllipticOn (Omega : Set E) a lam Lam →
      AEStronglyMeasurable a (volume.restrict (Omega : Set E)) → volume (Omega : Set E) ≠ ⊤ →
      (∀ v : W1p0 volume Omega 2,
        MemLp (W1p.gradient (v : W1p volume Omega 2)) q (volume.restrict (Omega : Set E)) →
        ∫ x in Omega, matrixBilinearForm (a x) (W1p.gradient (v : W1p volume Omega 2) x)
          (W1p.gradient (u : W1p volume Omega p) x) =
            -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ) →
      0 < R₀ → (Omega : Set E).IsReifenbergFlat δ R₀ →
      (∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        UniformlyEllipticOn (Omega : Set E) (fun _ => A) lam Lam ∧
          ⨍ w in ball z ρ, (Omega : Set E).indicator
            (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ * lam) →
      eLpNorm (W1p.gradient (u : W1p volume Omega p)) p (volume.restrict (Omega : Set E)) ≤
        C * (1 + (volume (Omega : Set E) / volume (ball (0 : E) R₀)) ^ (2⁻¹ : ℝ)) *
          eLpNorm F p (volume.restrict (Omega : Set E)) := by
  have hq : 2 ≤ q :=
    not_lt.1 fun h => (ENNReal.HolderConjugate.two_lt (p := q) (q := p) h).not_ge hp2
  have hq_top : q ≠ ⊤ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 hp.ne'
  obtain ⟨C, δ, hδ, hC⟩ :=
    exists_eLpNorm_gradient_transpose_le_of_isReifenbergFlat (n := n) hq hq_top (Lam := Lam) hlam
  exact ⟨C, δ, hδ, fun ha ham hfin hu hR₀ hflat hosc =>
    eLpNorm_gradient_le_of_forall_eLpNorm_gradient_le_transpose ha ham hfin
      (fun v g hg2 hgq hv => hC ha ham hfin hR₀ hflat hosc v g hg2 hgq hv) hu⟩

/-- **The Dirichlet problem on a Reifenberg-flat domain with `Lᵖ` divergence data,
`1 < p ≤ 2`.** Let `1 < p ≤ 2` with conjugate exponent `q`, and let `0 < λ`. There are constants
`C` and `δ > 0`, depending only on `n`, `p`, `λ` and `Λ`, with the following property. Let
`Ω ⊆ ℝ^{n+1}` be open, of finite measure and `(δ, R₀)`-Reifenberg flat for some `R₀ > 0`, and let
`a` be measurable and uniformly elliptic on `Ω` with constants `λ, Λ`, with mean oscillation at
most `δ λ` relative to `Ω` on every ball of radius at most `R₀`, as in
`TauCeti.PDE.exists_eLpNorm_gradient_le_of_isReifenbergFlat_of_le_two`. Then for every
`F ∈ Lᵖ(Ω; ℝ^{n+1})`, which need not be square integrable, the problem `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in
`Ω`, `u = 0` on `∂Ω`, has a solution `u ∈ W^{1,p}_0(Ω)` in the sense that
`a(u, v) = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ W^{1,q}_0(Ω)`, with

`‖∇u‖_{Lᵖ(Ω)} ≤ C (1 + (|Ω| / |B(0, R₀)|)^(1/2)) ‖F‖_{Lᵖ(Ω)}`. -/
theorem exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_le_of_isReifenbergFlat
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2)
    {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {Omega : Opens E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {F : E → E} {R₀ : ℝ},
      UniformlyEllipticOn (Omega : Set E) a lam Lam →
      AEStronglyMeasurable a (volume.restrict (Omega : Set E)) → volume (Omega : Set E) ≠ ⊤ →
      0 < R₀ → (Omega : Set E).IsReifenbergFlat δ R₀ →
      (∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        UniformlyEllipticOn (Omega : Set E) (fun _ => A) lam Lam ∧
          ⨍ w in ball z ρ, (Omega : Set E).indicator
            (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ * lam) →
      MemLp F p (volume.restrict (Omega : Set E)) →
      ∃ u : W1p0 volume Omega p,
        (∀ v : W1p0 volume Omega q, energyFormIntegral (volume.restrict (Omega : Set E)) a 0 0
            (jetField (u : W1p volume Omega p)) (jetField (v : W1p volume Omega q)) =
          -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p volume Omega q) x⟫_ℝ) ∧
        eLpNorm (W1p.gradient (u : W1p volume Omega p)) p (volume.restrict (Omega : Set E)) ≤
          C * (1 + (volume (Omega : Set E) / volume (ball (0 : E) R₀)) ^ (2⁻¹ : ℝ)) *
            eLpNorm F p (volume.restrict (Omega : Set E)) := by
  obtain ⟨C, δ, hδ, hC⟩ :=
    exists_eLpNorm_gradient_le_of_isReifenbergFlat_of_le_two (n := n) (q := q) hp hp2
      (Lam := Lam) hlam
  refine ⟨C, δ, hδ, fun {Omega a F R₀} ha ham hfin hR₀ hflat hosc hF => ?_⟩
  have := (measure_ball_pos volume (0 : E) hR₀).ne'
  exact exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_gradient_le hp2 hfin ha ham
    (by finiteness) (fun _ _ hu => hC ha ham hfin hu hR₀ hflat hosc) hF

/-- **The global `W^{1,p}` estimate on a bounded Reifenberg-flat domain, `1 < p ≤ 2`, against
`W^{1,q}_0` test functions.** Let `1 < p ≤ 2` with conjugate exponent `q`, and let `0 < λ`. There
are constants `C` and `δ > 0`, depending only on `n`, `p`, `λ` and `Λ`, with the following
property. Let `Ω ⊆ ℝ^{n+1}` be a bounded open set, `(δ, R₀)`-Reifenberg flat for some `R₀ > 0`, and
let `a` be measurable and uniformly elliptic on `Ω` with constants `λ, Λ`, with mean oscillation at
most `δ λ` relative to `Ω` on every ball of radius at most `R₀`, as in
`TauCeti.PDE.exists_eLpNorm_gradient_le_of_isReifenbergFlat_of_le_two`. Then every
`u ∈ W^{1,p}_0(Ω)` solving `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in the sense that `a(u, v) = -∫_Ω ⟪F, ∇v⟫` for
every `v ∈ W^{1,q}_0(Ω)` satisfies

`‖∇u‖_{Lᵖ(Ω)} ≤ C (1 + (|Ω| / |B(0, R₀)|)^(1/2)) ‖F‖_{Lᵖ(Ω)}`.

This is the solution class of
`TauCeti.PDE.exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_le_of_isReifenbergFlat`:
the exterior measure density of a Reifenberg-flat set makes its test functions those of the
estimate `TauCeti.PDE.exists_eLpNorm_gradient_le_of_isReifenbergFlat_of_le_two`
(`TauCeti.PDE.forall_energyFormIntegral_eq_iff_of_measureReal_ball_diff`). -/
theorem exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_isReifenbergFlat
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2)
    {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {Omega : Opens E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {F : E → E}
        {u : W1p0 volume Omega p} {R₀ : ℝ},
      UniformlyEllipticOn (Omega : Set E) a lam Lam →
      AEStronglyMeasurable a (volume.restrict (Omega : Set E)) →
      Bornology.IsBounded (Omega : Set E) →
      (∀ v : W1p0 volume Omega q, energyFormIntegral (volume.restrict (Omega : Set E)) a 0 0
          (jetField (u : W1p volume Omega p)) (jetField (v : W1p volume Omega q)) =
        -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p volume Omega q) x⟫_ℝ) →
      0 < R₀ → (Omega : Set E).IsReifenbergFlat δ R₀ →
      (∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        UniformlyEllipticOn (Omega : Set E) (fun _ => A) lam Lam ∧
          ⨍ w in ball z ρ, (Omega : Set E).indicator
            (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ * lam) →
      eLpNorm (W1p.gradient (u : W1p volume Omega p)) p (volume.restrict (Omega : Set E)) ≤
        C * (1 + (volume (Omega : Set E) / volume (ball (0 : E) R₀)) ^ (2⁻¹ : ℝ)) *
          eLpNorm F p (volume.restrict (Omega : Set E)) := by
  have hq : 2 ≤ q :=
    not_lt.1 fun h => (ENNReal.HolderConjugate.two_lt (p := q) (q := p) h).not_ge hp2
  have hq_top : q ≠ ⊤ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 hp.ne'
  obtain ⟨C, δ, hδ, hC⟩ :=
    exists_eLpNorm_gradient_le_of_isReifenbergFlat_of_le_two (n := n) (q := q) hp hp2
      (Lam := Lam) hlam
  refine ⟨C, min δ (1 / 2), lt_min hδ (by norm_num),
    fun {Omega a F u R₀} ha ham hb hu hR₀ hflat hosc => ?_⟩
  have hδ₀ : 0 ≤ min δ (1 / 2) := le_min hδ.le (by norm_num)
  have hδ₁ : min δ (1 / 2) < 1 := (min_le_right _ _).trans_lt (by norm_num)
  -- The complement of `Ω` has density `((1 - δ) / 4)ⁿ⁺¹` at its points up to the scale `2 R₀`, so
  -- the `W^{1,q}_0` test class is the test class of the estimate.
  have hiff := forall_energyFormIntegral_eq_iff_of_measureReal_ball_diff hb
    (pow_pos (by linarith) _) (by linarith : (0 : ℝ) < 2 * R₀)
    (fun z hz r hr hrR => hflat.mul_measureReal_ball_le_measureReal_ball_diff_of_notMem volume hδ₀
      hδ₁ hz hr hrR) hq hq_top a F (u : W1p volume Omega p)
  exact hC ha ham hb.measure_lt_top.ne (hiff.1 hu) hR₀ (hflat.mono (min_le_left _ _) le_rfl)
    fun z ρ hρ hρR => (hosc z ρ hρ hρR).imp fun A hA =>
      ⟨hA.1, hA.2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hlam.le)⟩

/-- **Well-posedness of the Dirichlet problem on a bounded Reifenberg-flat domain with `Lᵖ`
divergence data, `1 < p ≤ 2`.** Let `1 < p ≤ 2` with conjugate exponent `q`, and let `0 < λ`.
There is `δ > 0`, depending only on `n`, `p`, `λ` and `Λ`, with the following property. Let
`Ω ⊆ ℝ^{n+1}` be a bounded open set, `(δ, R₀)`-Reifenberg flat for some `R₀ > 0`, and let `a` be
measurable and uniformly elliptic on `Ω` with constants `λ, Λ`, with mean oscillation at most
`δ λ` relative to `Ω` on every ball of radius at most `R₀`, as in
`TauCeti.PDE.exists_eLpNorm_gradient_le_of_isReifenbergFlat_of_le_two`. Then for every
`F ∈ Lᵖ(Ω; ℝ^{n+1})`, which need not be square integrable, the problem `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in
`Ω`, `u = 0` on `∂Ω`, has exactly one solution `u ∈ W^{1,p}_0(Ω)` in the sense that
`a(u, v) = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ W^{1,q}_0(Ω)`. It obeys the estimate
`exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_isReifenbergFlat`, in the
`TauCeti.PDE` namespace. -/
theorem existsUnique_forall_energyFormIntegral_eq_divergence_of_isReifenbergFlat
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2)
    {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {Omega : Opens E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {F : E → E} {R₀ : ℝ},
      UniformlyEllipticOn (Omega : Set E) a lam Lam →
      AEStronglyMeasurable a (volume.restrict (Omega : Set E)) →
      Bornology.IsBounded (Omega : Set E) → 0 < R₀ → (Omega : Set E).IsReifenbergFlat δ R₀ →
      (∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        UniformlyEllipticOn (Omega : Set E) (fun _ => A) lam Lam ∧
          ⨍ w in ball z ρ, (Omega : Set E).indicator
            (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ * lam) →
      MemLp F p (volume.restrict (Omega : Set E)) →
      ∃! u : W1p0 volume Omega p, ∀ v : W1p0 volume Omega q,
        energyFormIntegral (volume.restrict (Omega : Set E)) a 0 0
            (jetField (u : W1p volume Omega p)) (jetField (v : W1p volume Omega q)) =
          -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p volume Omega q) x⟫_ℝ := by
  obtain ⟨C₁, δ₁, hδ₁, hex⟩ :=
    exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_le_of_isReifenbergFlat (n := n)
      (q := q) hp hp2 (Lam := Lam) hlam
  obtain ⟨C₂, δ₂, hδ₂, hest⟩ :=
    exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_isReifenbergFlat (n := n)
      (q := q) hp hp2 (Lam := Lam) hlam
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {Omega a F R₀} ha ham hb hR₀ hflat hosc hF => ?_⟩
  have hosc' {δ : ℝ} (hδ : min δ₁ δ₂ ≤ δ) (z : E) (ρ : ℝ) (hρ : 0 < ρ) (hρR : ρ ≤ R₀) :
      ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        UniformlyEllipticOn (Omega : Set E) (fun _ => A) lam Lam ∧
          ⨍ w in ball z ρ, (Omega : Set E).indicator
            (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ * lam :=
    (hosc z ρ hρ hρR).imp fun A hA =>
      ⟨hA.1, hA.2.trans (mul_le_mul_of_nonneg_right hδ hlam.le)⟩
  have hfin : volume (Omega : Set E) ≠ ⊤ := hb.measure_lt_top.ne
  obtain ⟨u, hu, -⟩ := hex ha ham hfin hR₀ (hflat.mono (min_le_left _ _) le_rfl)
    (hosc' (min_le_left _ _)) hF
  refine ⟨u, hu, fun w hw => ?_⟩
  -- Uniqueness is the estimate applied to the difference of two solutions.
  set D := (C₂ : ℝ≥0∞) * (1 + (volume (Omega : Set E) / volume (ball (0 : E) R₀)) ^ (2⁻¹ : ℝ))
  have hD : D ≠ ⊤ := by
    have := (measure_ball_pos volume (0 : E) hR₀).ne'
    finiteness
  exact eq_of_forall_energyFormIntegral_eq_divergence_of_eLpNorm_gradient_le (C := D.toNNReal)
    (ne_top_of_le_ne_top ENNReal.ofNat_ne_top hp2) ha ham
    (fun u' F' hu' => by
      rw [ENNReal.coe_toNNReal hD]
      exact hest ha ham hb hu' hR₀ (hflat.mono (min_le_right _ _) le_rfl)
        (hosc' (min_le_right _ _))) hw hu

end PDE

end TauCeti
