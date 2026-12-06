/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Boundary.LowerRange
public import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.GlobalEstimate
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.Regularity.HarmonicReplacement
import TauCeti.Data.ENNReal.Holder

/-!
# The global `W^{1,p}` estimate on Reifenberg-flat domains, `1 < p ≤ 2`

Let `Ω ⊆ ℝ^{n+1}` be open, of finite measure and `(δ, R₀)`-Reifenberg flat
(`Set.IsReifenbergFlat`), and let `a` be measurable and uniformly elliptic on `Ω` with constants
`0 < λ ≤ Λ`, neither symmetric nor continuous in general, with mean oscillation at most `δ λ`
relative to `Ω` on every ball of radius at most `R₀`. Let `1 < p ≤ 2`, and let `q ≥ 2` be the
conjugate exponent. This file proves Byun and Wang's global gradient estimate for the Dirichlet
problem

`-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in `Ω`, `u = 0` on `∂Ω`,

with `F ∈ Lᵖ(Ω; ℝ^{n+1})`, which need not be square integrable, together with existence and
uniqueness of its solutions in `W^{1,p}_0(Ω)`. In each statement `δ > 0` depends only on `n`, `p`,
`λ` and `Λ`, and so does the constant `C` where one appears; the domain enters only through the
dimensionless factor `(1 + (|Ω| / |B(0, R₀)|)^(1/2))`.

* **The estimate.** Every `u ∈ W^{1,p}_0(Ω)` with `∫_Ω ⟪∇v, a ∇u⟫ = -∫_Ω ⟪F, ∇v⟫` for every
  `v ∈ H¹₀(Ω)` with `∇v ∈ L^q(Ω)` satisfies

  `‖∇u‖_{Lᵖ(Ω)} ≤ C (1 + (|Ω| / |B(0, R₀)|)^(1/2)) ‖F‖_{Lᵖ(Ω)}`

  (`TauCeti.PDE.exists_eLpNorm_gradient_le_of_isReifenbergFlat_of_le_two`).
* **Existence.** For every `F ∈ Lᵖ(Ω; ℝ^{n+1})` there is `u ∈ W^{1,p}_0(Ω)` with
  `a(u, v) = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ W^{1,q}_0(Ω)`, obeying the same estimate
  (`exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_le_of_isReifenbergFlat`, in the
  `TauCeti.PDE` namespace).
* **Well-posedness on bounded domains.** If `Ω` is bounded, every solution tested against
  `W^{1,q}_0(Ω)` obeys the estimate
  (`exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_isReifenbergFlat`, in the
  `TauCeti.PDE` namespace), two such solutions with the same datum are equal
  (`TauCeti.PDE.eq_of_forall_energyFormIntegral_eq_divergence_of_isReifenbergFlat`), and the
  problem has exactly one solution in `W^{1,p}_0(Ω)`
  (`TauCeti.PDE.existsUnique_forall_energyFormIntegral_eq_divergence_of_isReifenbergFlat`).

Together with the estimate for `2 < p < ∞`
(`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_mul_of_isReifenbergFlat`), this gives the global
gradient estimate on Reifenberg-flat domains for coefficients of small mean oscillation at every
exponent `1 < p < ∞`. A domain with `C¹` graph boundary and compact frontier is `(δ, R)`-Reifenberg
flat for every `δ > 0` and some `R > 0` (`Set.HasC1GraphBoundary.exists_isReifenbergFlat`).

## The argument

The estimate is the dual of the estimate above `2` for the adjoint problem
(`TauCeti.PDE.eLpNorm_gradient_le_of_forall_eLpNorm_gradient_le_transpose`). For a bounded field `g`
vanishing off a set of finite measure, the solution `v ∈ H¹₀(Ω)` of `-∂ⱼ(aⁱʲ ∂ᵢv) = ∂ᵢgⁱ` has
`‖∇v‖_{L^q} ≤ C (1 + (|Ω| / |B(0, R₀)|)^(1/2)) ‖g‖_{L^q}`: for `q = 2` this is the energy estimate,
and for `q > 2` it is the estimate above `2` for the coefficient `aᵀ`. That coefficient is
uniformly elliptic with the constants of `a`, and its mean oscillation is that of `a`, since the
bilinear form of a transposed matrix is the flip of the original one
(`TauCeti.PDE.norm_matrixBilinearForm_transpose`). Existence follows by density
(`TauCeti.PDE.exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_gradient_le`), and
uniqueness from the estimate with datum `0`
(`TauCeti.PDE.eq_of_forall_energyFormIntegral_eq_divergence_of_eLpNorm_gradient_le`). On a bounded
domain the two classes of test functions agree
(`TauCeti.PDE.forall_energyFormIntegral_eq_iff_of_measureReal_ball_diff`), because the complement of
a Reifenberg-flat set has positive density at its points
(`Set.IsReifenbergFlat.mul_measureReal_ball_le_measureReal_ball_diff_of_notMem`).

## References

* S.-S. Byun, L. Wang, *Elliptic equations with BMO coefficients in Reifenberg domains*, Comm. Pure
  Appl. Math. **57** (2004), 1283–1310, Theorem 1.5 (the range `1 < p < 2` by duality).
* N. G. Meyers, *An `Lᵖ`-estimate for the gradient of solutions of second order elliptic
  divergence equations*, Ann. Scuola Norm. Sup. Pisa **17** (1963), 189–206, Theorem 1 (the
  duality argument below `2`).
-/

public section

open MeasureTheory Metric Set TopologicalSpace Matrix
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- Mean oscillation at most `δ λ` on the balls of radius at most `R₀` implies mean oscillation at
most `δ' λ` there for `δ ≤ δ'`. -/
private theorem forall_setAverage_le_of_le {Omega : Set E}
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam δ δ' R₀ : ℝ} (hδ : δ ≤ δ')
    (hlam : 0 ≤ lam)
    (hosc : ∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      UniformlyEllipticOn Omega (fun _ => A) lam Lam ∧
        ⨍ w in ball z ρ, Omega.indicator
          (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ * lam)
    (z : E) (ρ : ℝ) (hρ : 0 < ρ) (hρR : ρ ≤ R₀) :
    ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, UniformlyEllipticOn Omega (fun _ => A) lam Lam ∧
      ⨍ w in ball z ρ, Omega.indicator
        (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ' * lam :=
  (hosc z ρ hρ hρR).imp fun _ hA => ⟨hA.1, hA.2.trans (mul_le_mul_of_nonneg_right hδ hlam)⟩

/-- **The adjoint estimate on Reifenberg-flat domains, `2 ≤ q < ∞`.** There are `C` and
`0 < δ < 1`, depending only on `n`, `q`, `λ` and `Λ`, such that under the hypotheses of
`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_mul_of_isReifenbergFlat` the solution
`v ∈ H¹₀(Ω)` of the adjoint problem `-∂ⱼ(aⁱʲ ∂ᵢv) = ∂ᵢgⁱ` with `g ∈ L² ∩ L^q` has `∇v ∈ L^q(Ω)` and
`‖∇v‖_{L^q} ≤ C (1 + (|Ω| / |B(0, R₀)|)^(1/2)) ‖g‖_{L^q}`. For `q = 2` this is the energy
estimate; for `q > 2` it is the estimate above `2` for `aᵀ`. -/
private theorem exists_memLp_gradient_and_eLpNorm_le_transpose {q : ℝ≥0∞} (hq : 2 ≤ q)
    (hq_top : q ≠ ⊤) {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ {Omega : Opens E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {R₀ : ℝ},
      UniformlyEllipticOn (Omega : Set E) a lam Lam →
      AEStronglyMeasurable a (volume.restrict (Omega : Set E)) →
      volume (Omega : Set E) ≠ ⊤ → 0 < R₀ → (Omega : Set E).IsReifenbergFlat δ R₀ →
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
  -- The adjoint equation with datum `-div (-g)`, in the form the estimates take.
  have hneg {Omega : Opens E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {v : W1p0 volume Omega 2} {g : E → E}
      (hv : ∀ w : W1p0 volume Omega 2, energyFormH1 (fun x => (a x)ᵀ) 0 0
        (v : W1p volume Omega 2) (w : W1p volume Omega 2) =
          -∫ x in Omega, ⟪g x, W1p.gradient (w : W1p volume Omega 2) x⟫_ℝ)
      (w : W1p0 volume Omega 2) : energyFormH1 (fun x => (a x)ᵀ) 0 0 (v : W1p volume Omega 2)
        (w : W1p volume Omega 2) =
          ∫ x in Omega, ⟪(-g) x, W1p.gradient (w : W1p volume Omega 2) x⟫_ℝ := by
    simp only [hv w, Pi.neg_apply, inner_neg_left, integral_neg]
  rcases hq.eq_or_lt with rfl | hq2
  · -- For `q = 2` this is the energy estimate `‖∇v‖_{L²} ≤ ‖g‖_{L²} / λ`.
    have hlam' : (ENNReal.ofReal lam)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hlam).ne'
    refine ⟨(ENNReal.ofReal lam)⁻¹.toNNReal, 1 / 2, by norm_num, by norm_num,
      fun {Omega a R₀} ha ham _ _ _ _ v g hg2 _ hv => ⟨Lp.memLp _, ?_⟩⟩
    have hE := ha.transpose.eLpNorm_gradient_two_le_of_mem_w1p0Submodule
      (continuous_id.matrix_transpose.comp_aestronglyMeasurable ham) v.property
      (energyFormH1_ofTestFunctionₗ_eq_setIntegral_inner_of_forall_w1p0 (hneg hv)) hg2.neg
    rw [eLpNorm_neg, div_eq_mul_inv, mul_comm] at hE
    refine hE.trans (mul_le_mul_left ?_ _)
    rw [ENNReal.coe_toNNReal hlam']
    exact le_mul_of_one_le_right' le_self_add
  · -- For `q > 2` this is the estimate above `2` for the transposed coefficient, whose mean
    -- oscillation is that of `a`.
    obtain ⟨C, δ, hδ, hreg⟩ :=
      exists_memLp_gradient_and_eLpNorm_le_mul_of_isReifenbergFlat (n := n) hq2 hq_top
        (Lam := Lam) hlam
    have hT (B A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
        ‖matrixBilinearForm Bᵀ - matrixBilinearForm Aᵀ‖ =
          ‖matrixBilinearForm B - matrixBilinearForm A‖ := by
      rw [← matrixBilinearForm_sub, ← transpose_sub, norm_matrixBilinearForm_transpose,
        matrixBilinearForm_sub]
    refine ⟨C, min δ (1 / 2), lt_min hδ (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
      fun {Omega a R₀} ha ham hfin hR₀ hflat hosc v g _ hgq hv => ?_⟩
    have h := hreg ha.transpose (continuous_id.matrix_transpose.comp_aestronglyMeasurable ham) hfin
      (hneg hv) hR₀ (hflat.mono (min_le_left _ _) le_rfl) (fun z ρ hρ hρR => by
        obtain ⟨A, hA, hAosc⟩ :=
          forall_setAverage_le_of_le (min_le_left _ _) hlam.le hosc z ρ hρ hρR
        exact ⟨Aᵀ, hA.transpose, by simpa only [hT] using hAosc⟩) hgq.neg
    rwa [eLpNorm_neg] at h

/-- **The global `W^{1,p}` estimate on Reifenberg-flat domains, `1 < p ≤ 2`.** Let `1 < p ≤ 2`
with conjugate exponent `q`, and let `0 < λ`. There are constants `C` and `δ > 0`, depending only
on `n`, `p`, `λ` and `Λ`, with the following property. Let `Ω ⊆ ℝ^{n+1}` be open, of finite
measure and `(δ, R₀)`-Reifenberg flat for some `R₀ > 0`. Let `a` be measurable and uniformly
elliptic on `Ω` with constants `λ, Λ`, with mean oscillation at most `δ λ` relative to `Ω` on every
ball `B` of radius at most `R₀`: some constant matrix `A_B`, uniformly elliptic on `Ω` with the
same constants, has `⨍_B 1_Ω ‖a - A_B‖ ≤ δ λ`. Then every `u ∈ W^{1,p}_0(Ω)` solving
`-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in the sense that `∫_Ω ⟪∇v, a ∇u⟫ = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ H¹₀(Ω)`
with `∇v ∈ L^q(Ω)` satisfies

`‖∇u‖_{Lᵖ(Ω)} ≤ C (1 + (|Ω| / |B(0, R₀)|)^(1/2)) ‖F‖_{Lᵖ(Ω)}`.

The coefficients need not be symmetric or continuous, and the datum `F` need not be square
integrable. -/
theorem exists_eLpNorm_gradient_le_of_isReifenbergFlat_of_le_two {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2) {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {Omega : Opens E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {F : E → E}
        {u : W1p0 volume Omega p} {R₀ : ℝ},
      UniformlyEllipticOn (Omega : Set E) a lam Lam →
      AEStronglyMeasurable a (volume.restrict (Omega : Set E)) →
      volume (Omega : Set E) ≠ ⊤ → 0 < R₀ → (Omega : Set E).IsReifenbergFlat δ R₀ →
      (∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        UniformlyEllipticOn (Omega : Set E) (fun _ => A) lam Lam ∧
          ⨍ w in ball z ρ, (Omega : Set E).indicator
            (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ * lam) →
      (∀ v : W1p0 volume Omega 2,
        MemLp (W1p.gradient (v : W1p volume Omega 2)) q (volume.restrict (Omega : Set E)) →
        ∫ x in Omega, matrixBilinearForm (a x) (W1p.gradient (v : W1p volume Omega 2) x)
          (W1p.gradient (u : W1p volume Omega p) x) =
            -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ) →
      eLpNorm (W1p.gradient (u : W1p volume Omega p)) p (volume.restrict (Omega : Set E)) ≤
        C * (1 + (volume (Omega : Set E) / volume (ball (0 : E) R₀)) ^ (2⁻¹ : ℝ)) *
          eLpNorm F p (volume.restrict (Omega : Set E)) := by
  have hq : 2 ≤ q :=
    not_lt.1 fun h => (ENNReal.HolderConjugate.two_lt (p := q) (q := p) h).not_ge hp2
  have hq_top : q ≠ ⊤ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 hp.ne'
  obtain ⟨C, δ, hδ, -, hadj⟩ :=
    exists_memLp_gradient_and_eLpNorm_le_transpose (n := n) hq hq_top (Lam := Lam) hlam
  exact ⟨C, δ, hδ, fun ha ham hfin hR₀ hflat hosc hu =>
    eLpNorm_gradient_le_of_forall_eLpNorm_gradient_le_transpose ha ham hfin
      (hadj ha ham hfin hR₀ hflat hosc) hu⟩

/-- **Existence for the Dirichlet problem on Reifenberg-flat domains, `1 < p ≤ 2`.** Let
`1 < p ≤ 2` with conjugate exponent `q`, and let `0 < λ`. There are constants `C` and `δ > 0`,
depending only on `n`, `p`, `λ` and `Λ`, with the following property. Let `Ω ⊆ ℝ^{n+1}` and `a` be
as in `TauCeti.PDE.exists_eLpNorm_gradient_le_of_isReifenbergFlat_of_le_two`. For every
`F ∈ Lᵖ(Ω; ℝ^{n+1})`, which need not be square integrable, the problem `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in
`Ω`, `u = 0` on `∂Ω`, has a solution `u ∈ W^{1,p}_0(Ω)` in the sense that
`a(u, v) = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ W^{1,q}_0(Ω)`, with

`‖∇u‖_{Lᵖ(Ω)} ≤ C (1 + (|Ω| / |B(0, R₀)|)^(1/2)) ‖F‖_{Lᵖ(Ω)}`. -/
theorem exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_le_of_isReifenbergFlat
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2)
    {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {Omega : Opens E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {R₀ : ℝ},
      UniformlyEllipticOn (Omega : Set E) a lam Lam →
      AEStronglyMeasurable a (volume.restrict (Omega : Set E)) →
      volume (Omega : Set E) ≠ ⊤ → 0 < R₀ → (Omega : Set E).IsReifenbergFlat δ R₀ →
      (∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        UniformlyEllipticOn (Omega : Set E) (fun _ => A) lam Lam ∧
          ⨍ w in ball z ρ, (Omega : Set E).indicator
            (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ * lam) →
      ∀ F : E → E, MemLp F p (volume.restrict (Omega : Set E)) →
        ∃ u : W1p0 volume Omega p,
          (∀ v : W1p0 volume Omega q, energyFormIntegral (volume.restrict (Omega : Set E)) a 0 0
              (jetField (u : W1p volume Omega p)) (jetField (v : W1p volume Omega q)) =
            -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p volume Omega q) x⟫_ℝ) ∧
          eLpNorm (W1p.gradient (u : W1p volume Omega p)) p (volume.restrict (Omega : Set E)) ≤
            C * (1 + (volume (Omega : Set E) / volume (ball (0 : E) R₀)) ^ (2⁻¹ : ℝ)) *
              eLpNorm F p (volume.restrict (Omega : Set E)) := by
  obtain ⟨C, δ, hδ, hest⟩ :=
    exists_eLpNorm_gradient_le_of_isReifenbergFlat_of_le_two (n := n) (q := q) hp hp2
      (Lam := Lam) hlam
  refine ⟨C, δ, hδ, fun {Omega a R₀} ha ham hfin hR₀ hflat hosc F hF => ?_⟩
  have hB := (measure_ball_pos volume (0 : E) hR₀).ne'
  exact exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_gradient_le hp2 hfin ha ham
    (by finiteness) (fun _ _ hu => hest ha ham hfin hR₀ hflat hosc hu) hF

/-- **The global `W^{1,p}` estimate on bounded Reifenberg-flat domains, `1 < p ≤ 2`, against
`W^{1,q}_0` test functions.** Let `1 < p ≤ 2` with conjugate exponent `q`, and let `0 < λ`. There
are constants `C` and `δ > 0`, depending only on `n`, `p`, `λ` and `Λ`, with the following
property. Let `Ω ⊆ ℝ^{n+1}` be open, bounded and `(δ, R₀)`-Reifenberg flat for some `R₀ > 0`, and
let `a` be as in `TauCeti.PDE.exists_eLpNorm_gradient_le_of_isReifenbergFlat_of_le_two`. Then every
`u ∈ W^{1,p}_0(Ω)` solving `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in the sense that `a(u, v) = -∫_Ω ⟪F, ∇v⟫` for
every `v ∈ W^{1,q}_0(Ω)` satisfies

`‖∇u‖_{Lᵖ(Ω)} ≤ C (1 + (|Ω| / |B(0, R₀)|)^(1/2)) ‖F‖_{Lᵖ(Ω)}`.

This is the solution class in which
`exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_le_of_isReifenbergFlat` (in the
`TauCeti.PDE` namespace) constructs its solutions. -/
theorem exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_isReifenbergFlat
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2)
    {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {Omega : Opens E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {F : E → E}
        {u : W1p0 volume Omega p} {R₀ : ℝ},
      Bornology.IsBounded (Omega : Set E) → UniformlyEllipticOn (Omega : Set E) a lam Lam →
      AEStronglyMeasurable a (volume.restrict (Omega : Set E)) →
      0 < R₀ → (Omega : Set E).IsReifenbergFlat δ R₀ →
      (∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        UniformlyEllipticOn (Omega : Set E) (fun _ => A) lam Lam ∧
          ⨍ w in ball z ρ, (Omega : Set E).indicator
            (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ * lam) →
      (∀ v : W1p0 volume Omega q, energyFormIntegral (volume.restrict (Omega : Set E)) a 0 0
          (jetField (u : W1p volume Omega p)) (jetField (v : W1p volume Omega q)) =
        -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p volume Omega q) x⟫_ℝ) →
      eLpNorm (W1p.gradient (u : W1p volume Omega p)) p (volume.restrict (Omega : Set E)) ≤
        C * (1 + (volume (Omega : Set E) / volume (ball (0 : E) R₀)) ^ (2⁻¹ : ℝ)) *
          eLpNorm F p (volume.restrict (Omega : Set E)) := by
  have hq : 2 ≤ q :=
    not_lt.1 fun h => (ENNReal.HolderConjugate.two_lt (p := q) (q := p) h).not_ge hp2
  have hq_top : q ≠ ⊤ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 hp.ne'
  obtain ⟨C, δ, hδ, hδ1, hadj⟩ :=
    exists_memLp_gradient_and_eLpNorm_le_transpose (n := n) hq hq_top (Lam := Lam) hlam
  refine ⟨C, δ, hδ, fun {Omega a F u R₀} hb ha ham hR₀ hflat hosc hu => ?_⟩
  have hfin : volume (Omega : Set E) ≠ ⊤ := hb.measure_lt_top.ne
  -- The complement of a Reifenberg-flat set has positive density at its points, so the two classes
  -- of test functions give the same equation.
  have hθ : 0 < ((1 - δ) / 4) ^ (n + 1) := pow_pos (div_pos (sub_pos.2 hδ1) four_pos) _
  have hu' := (forall_energyFormIntegral_eq_iff_of_measureReal_ball_diff hb hθ
    (mul_pos two_pos hR₀) (fun z hz r hr hrR => by
      simpa only [finrank_euclideanSpace_fin] using
        hflat.mul_measureReal_ball_le_measureReal_ball_diff_of_notMem volume hδ.le hδ1 hz hr hrR)
    hq hq_top a F _).1 hu
  exact eLpNorm_gradient_le_of_forall_eLpNorm_gradient_le_transpose ha ham hfin
    (hadj ha ham hfin hR₀ hflat hosc) hu'

/-- **Uniqueness for the Dirichlet problem on bounded Reifenberg-flat domains, `1 < p ≤ 2`.** Let
`1 < p ≤ 2` with conjugate exponent `q`, and let `0 < λ`. There is `δ > 0`, depending only on `n`,
`p`, `λ` and `Λ`, with the following property. Let `Ω ⊆ ℝ^{n+1}` be open, bounded and
`(δ, R₀)`-Reifenberg flat for some `R₀ > 0`, and let `a` be as in
`TauCeti.PDE.exists_eLpNorm_gradient_le_of_isReifenbergFlat_of_le_two`. If `u₁, u₂ ∈ W^{1,p}_0(Ω)`
both solve `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in the sense that `a(u, v) = -∫_Ω ⟪F, ∇v⟫` for every
`v ∈ W^{1,q}_0(Ω)`, then `u₁ = u₂`. -/
theorem eq_of_forall_energyFormIntegral_eq_divergence_of_isReifenbergFlat
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2)
    {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {Omega : Opens E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {F : E → E}
        {u₁ u₂ : W1p0 volume Omega p} {R₀ : ℝ},
      Bornology.IsBounded (Omega : Set E) → UniformlyEllipticOn (Omega : Set E) a lam Lam →
      AEStronglyMeasurable a (volume.restrict (Omega : Set E)) →
      0 < R₀ → (Omega : Set E).IsReifenbergFlat δ R₀ →
      (∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        UniformlyEllipticOn (Omega : Set E) (fun _ => A) lam Lam ∧
          ⨍ w in ball z ρ, (Omega : Set E).indicator
            (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ * lam) →
      (∀ v : W1p0 volume Omega q, energyFormIntegral (volume.restrict (Omega : Set E)) a 0 0
          (jetField (u₁ : W1p volume Omega p)) (jetField (v : W1p volume Omega q)) =
        -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p volume Omega q) x⟫_ℝ) →
      (∀ v : W1p0 volume Omega q, energyFormIntegral (volume.restrict (Omega : Set E)) a 0 0
          (jetField (u₂ : W1p volume Omega p)) (jetField (v : W1p volume Omega q)) =
        -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p volume Omega q) x⟫_ℝ) →
      u₁ = u₂ := by
  obtain ⟨C, δ, hδ, hest⟩ :=
    exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_isReifenbergFlat (n := n)
      (q := q) hp hp2 (Lam := Lam) hlam
  refine ⟨δ, hδ, fun {Omega a F u₁ u₂ R₀} hb ha ham hR₀ hflat hosc hu₁ hu₂ => ?_⟩
  have hfin : volume (Omega : Set E) ≠ ⊤ := hb.measure_lt_top.ne
  have hB := (measure_ball_pos volume (0 : E) hR₀).ne'
  have hD : (C : ℝ≥0∞) * (1 + (volume (Omega : Set E) / volume (ball (0 : E) R₀)) ^ (2⁻¹ : ℝ)) ≠
      ⊤ := by finiteness
  exact eq_of_forall_energyFormIntegral_eq_divergence_of_eLpNorm_gradient_le
    (ne_top_of_le_ne_top ENNReal.ofNat_ne_top hp2) ha ham (C := ENNReal.toNNReal _)
    (fun _ _ hu => by
      rw [ENNReal.coe_toNNReal hD]
      exact hest hb ha ham hR₀ hflat hosc hu) hu₁ hu₂

/-- **Well-posedness of the Dirichlet problem on bounded Reifenberg-flat domains, `1 < p ≤ 2`.**
Let `1 < p ≤ 2` with conjugate exponent `q`, and let `0 < λ`. There is `δ > 0`, depending only on
`n`, `p`, `λ` and `Λ`, with the following property. Let `Ω ⊆ ℝ^{n+1}` be open, bounded and
`(δ, R₀)`-Reifenberg flat for some `R₀ > 0`, and let `a` be as in
`TauCeti.PDE.exists_eLpNorm_gradient_le_of_isReifenbergFlat_of_le_two`. For every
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
      Bornology.IsBounded (Omega : Set E) → UniformlyEllipticOn (Omega : Set E) a lam Lam →
      AEStronglyMeasurable a (volume.restrict (Omega : Set E)) →
      0 < R₀ → (Omega : Set E).IsReifenbergFlat δ R₀ →
      (∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        UniformlyEllipticOn (Omega : Set E) (fun _ => A) lam Lam ∧
          ⨍ w in ball z ρ, (Omega : Set E).indicator
            (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ * lam) →
      MemLp F p (volume.restrict (Omega : Set E)) →
      ∃! u : W1p0 volume Omega p, ∀ v : W1p0 volume Omega q,
        energyFormIntegral (volume.restrict (Omega : Set E)) a 0 0
          (jetField (u : W1p volume Omega p)) (jetField (v : W1p volume Omega q)) =
        -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p volume Omega q) x⟫_ℝ := by
  obtain ⟨_, δ₁, hδ₁, hex⟩ :=
    exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_le_of_isReifenbergFlat (n := n)
      (q := q) hp hp2 (Lam := Lam) hlam
  obtain ⟨δ₂, hδ₂, huniq⟩ :=
    eq_of_forall_energyFormIntegral_eq_divergence_of_isReifenbergFlat (n := n) (q := q) hp hp2
      (Lam := Lam) hlam
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {Omega a F R₀} hb ha ham hR₀ hflat hosc hF => ?_⟩
  obtain ⟨u, hu, -⟩ := hex ha ham hb.measure_lt_top.ne hR₀ (hflat.mono (min_le_left _ _) le_rfl)
    (forall_setAverage_le_of_le (min_le_left _ _) hlam.le hosc) F hF
  exact ⟨u, hu, fun w hw => huniq hb ha ham hR₀ (hflat.mono (min_le_right _ _) le_rfl)
    (forall_setAverage_le_of_le (min_le_right _ _) hlam.le hosc) hw hu⟩

end PDE

end TauCeti
