/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.InverseCoercive
public import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.ZeroOrderShift.W1p
import TauCeti.Analysis.Real.Sqrt
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Krylov's whole-space `W^{1,p}` theorem under inverse-coercive ellipticity

Let `a` be a measurable coefficient matrix on `ℝ^{n+1}` which is uniformly elliptic in the
almost-everywhere inverse-coercive sense (`TauCeti.PDE.IsUniformlyEllipticAE`) with constants
`0 < λ ≤ Λ`: for almost every `x` and every `ξ`, `ξ · a(x)ξ ≥ λ‖ξ‖²` and `ξ · a(x)⁻¹ξ ≥ Λ⁻¹‖ξ‖²`,
with no symmetry. This is the ellipticity hypothesis of the divergence-form theory. This file proves
Krylov's theorem for the equation with a zero-order shift `κ > 0`,

`-∂ᵢ(aⁱʲ ∂ⱼu) + κ u = f - div G` in `ℝ^{n+1}`,

under this hypothesis, for every `1 < p < ∞` and coefficients of small or vanishing mean
oscillation. All declarations are in the namespace `TauCeti.PDE.IsUniformlyEllipticAE`.

* **Data in `L²`.** For every `κ > 0`, with no hypothesis on the oscillation of `a` and in every
  dimension, the equation has exactly one weak solution in `H¹`
  (`TauCeti.PDE.IsUniformlyEllipticAE.existsUnique_forall_energyFormH1_eq_of_pos`), which satisfies
  the energy estimate
  (`TauCeti.PDE.IsUniformlyEllipticAE.eLpNorm_gradient_add_sqrt_mul_eLpNorm_value_two_le`). Both are
  in `TauCeti/Analysis/PDE/DirichletProblem/WholeSpace.lean`.
* **Data in `L² ∩ Lᵖ`.** If the VMO modulus of `a` at a scale `r₀ > 0` is at most `λ δ` and
  `κ ≥ 16 λ / r₀²`, that solution lies in `W^{1,p}(ℝ^{n+1})` and satisfies
  `‖∇u‖_{Lᵖ} + (κ / λ)^{1/2} ‖u‖_{Lᵖ} ≤ C (‖G‖_{Lᵖ} / λ + (κ λ)^{-1/2} ‖f‖_{Lᵖ})`
  (`exists_memLp_and_eLpNorm_gradient_add_sqrt_mul_eLpNorm_value_le_of_vmoModulus_le_of_le_mul`).
  For `a` of vanishing mean oscillation this holds for every `κ` above a threshold depending on `a`
  (`exists_memLp_and_eLpNorm_gradient_add_sqrt_mul_eLpNorm_value_le_of_memVMO_of_le_mul`).
* **Data in `Lᵖ`.** Under the same hypotheses on `a` and `κ`, the equation has exactly one weak
  solution in `W^{1,p}(ℝ^{n+1})` for all `f, G ∈ Lᵖ`, and it satisfies the same estimate
  (`existsUnique_forall_integral_eq_and_eLpNorm_le_of_vmoModulus_le_of_le_mul` and
  `existsUnique_forall_integral_eq_and_eLpNorm_le_of_memVMO_of_le_mul`).
* **Uniformity in the coefficients.** Let `η(r) → 0` as `r → 0`. There are `C` and `κ₀`, depending
  only on `n`, `p`, `λ`, `Λ` and `η`, such that for every `a` whose VMO modulus is at most `η`,
  every `κ ≥ κ₀` and all `f, G ∈ Lᵖ`, the unique solution satisfies
  `‖u‖_{W^{1,p}} ≤ C (‖G‖_{Lᵖ} + ‖f‖_{Lᵖ})`
  (`existsUnique_forall_integral_eq_and_norm_le_of_tendsto_vmoModulus`).

For data in `L² ∩ Lᵖ` and in `Lᵖ`, the constant `C` and the oscillation threshold `δ` depend only on
`n`, `p` and a bound `ratio` for `Λ / λ`.

## The argument

An inverse-coercive field with constants `(λ, Λ)` agrees almost everywhere with a field satisfying
the pointwise operator-bound predicate `TauCeti.PDE.UniformlyEllipticOn` everywhere, with the same
constants (`TauCeti.PDE.IsUniformlyEllipticAE.exists_ae_eq_uniformlyEllipticOn`). The VMO modulus
is built from averages over balls and the weak equation from integrals, so neither changes when `a`
is modified on a null set. Each statement with constants depending on `ratio` is therefore its
operator-bound counterpart, of the same name in the namespace `TauCeti.PDE` or
`TauCeti.PDE.UniformlyEllipticOn`, applied to the representative. So is the statement for data in
`L²`.

For the uniform statement, the scale `r₀` is chosen with `η(r₀) ≤ λ δ`, which does not depend on
`a`. For `κ ≥ 16 λ / r₀²` both `(κ / λ)^{-1/2}` and `λ (κ λ)^{-1/2}` are at most `r₀ / 4`, so the
weights in the estimate are bounded uniformly in `κ`.

## References

* N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Comm. Partial
  Differential Equations **32** (2007), 453–475, Theorem 2.8.
-/

public section

open Filter MeasureTheory Set TopologicalSpace Matrix
open scoped ENNReal NNReal Distributions Gradient InnerProductSpace Topology

namespace TauCeti.PDE

namespace IsUniformlyEllipticAE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-! ### Data in `L² ∩ Lᵖ` -/

/-- **Krylov's whole-space `W^{1,p}` theorem with a zero-order shift, for coefficients of small VMO
modulus, under inverse-coercive ellipticity.** Let `1 < p < ∞` and fix `ratio`. There are constants
`C` and `δ > 0`, depending only on `n`, `p` and `ratio`, with the following property. Let `a` be a
measurable coefficient matrix on `ℝ^{n+1}`, uniformly elliptic in the inverse-coercive sense with
constants `λ ≤ Λ ≤ ratio · λ`, not necessarily symmetric, whose VMO modulus at a scale `r₀ > 0` is
at most `λ δ`, and let `κ ≥ 16 λ / r₀²`. If `u ∈ H¹(ℝ^{n+1})` solves

`-∂ᵢ(aⁱʲ ∂ⱼu) + κ u = f - div G`

weakly, with `f, G ∈ L² ∩ Lᵖ`, then `u ∈ W^{1,p}(ℝ^{n+1})` and

`‖∇u‖_{Lᵖ} + (κ / λ)^{1/2} ‖u‖_{Lᵖ} ≤ C (‖G‖_{Lᵖ} / λ + (κ λ)^{-1/2} ‖f‖_{Lᵖ})`.

Such a solution exists and is unique for every `κ > 0`
(`TauCeti.PDE.IsUniformlyEllipticAE.existsUnique_forall_energyFormH1_eq_of_pos`). -/
theorem
    exists_memLp_and_eLpNorm_gradient_add_sqrt_mul_eLpNorm_value_le_of_vmoModulus_le_of_le_mul
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ κ lam Lam : ℝ}, 0 < r₀ →
        16 * lam / r₀ ^ 2 ≤ κ → AEStronglyMeasurable a volume →
        IsUniformlyEllipticAE volume univ a lam Lam → Lam ≤ ratio * lam →
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤
          ENNReal.ofReal (lam * δ) →
        ∀ (u : W1p volume (⊤ : Opens E) 2) (G : E → E) (f : E → ℝ),
          MemLp G 2 volume → MemLp f 2 volume → MemLp G p volume → MemLp f p volume →
          (∀ φ : 𝓓((⊤ : Opens E), ℝ),
            energyFormH1 a 0 (fun _ => κ) u (W1p.ofTestFunctionₗ volume ⊤ 2 φ) =
              ∫ x, f x * φ x ∂volume + ∫ x, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume) →
          MemLp (W1p.gradient u : E → E) p volume ∧ MemLp (W1p.value u : E → ℝ) p volume ∧
            eLpNorm (W1p.gradient u : E → E) p volume +
                ENNReal.ofReal √(κ / lam) * eLpNorm (W1p.value u : E → ℝ) p volume ≤
              C * (ENNReal.ofReal lam⁻¹ * eLpNorm G p volume +
                ENNReal.ofReal (√(κ * lam))⁻¹ * eLpNorm f p volume) := by
  obtain ⟨C, δ, hδ, H⟩ :=
    PDE.exists_memLp_and_eLpNorm_gradient_add_sqrt_mul_eLpNorm_value_le_of_vmoModulus_le_of_le_mul
      (n := n) hp hp_top ratio
  refine ⟨C, δ, hδ, fun {a r₀ κ lam Lam} hr₀ hκ ha h hratio hη u G f hG hf hGp hfp hu => ?_⟩
  -- Replace `a` by an almost everywhere equal field with the pointwise operator bound.
  obtain ⟨b, hab, hb⟩ := h.exists_ae_eq_uniformlyEllipticOn
  rw [Measure.restrict_univ] at hab
  exact H hr₀ hκ (ha.congr hab) hb hratio
    ((vmoModulus_congr_ae (hab.fun_comp (toEuclideanCLM (𝕜 := ℝ))) r₀).symm.trans_le hη)
    u G f hG hf hGp hfp fun φ =>
      (energyFormH1_congr_ae (ae_restrict_of_ae hab.symm) .rfl .rfl _ _).trans (hu φ)

/-- **Krylov's whole-space `W^{1,p}` theorem with a zero-order shift, for coefficients of vanishing
mean oscillation, under inverse-coercive ellipticity.** Let `1 < p < ∞` and fix `ratio`. There is a
constant `C`, depending only on `n`, `p` and `ratio`, with the following property. Let `a` be a
coefficient matrix on `ℝ^{n+1}`, uniformly elliptic in the inverse-coercive sense with constants
`λ ≤ Λ ≤ ratio · λ`, not necessarily symmetric, whose operators `a(x)` have vanishing mean
oscillation. Then there is a threshold `κ₀ > 0` such that for every `κ ≥ κ₀`, every
`u ∈ H¹(ℝ^{n+1})` solving `-∂ᵢ(aⁱʲ ∂ⱼu) + κ u = f - div G` weakly, with `f, G ∈ L² ∩ Lᵖ`, lies in
`W^{1,p}(ℝ^{n+1})` and satisfies

`‖∇u‖_{Lᵖ} + (κ / λ)^{1/2} ‖u‖_{Lᵖ} ≤ C (‖G‖_{Lᵖ} / λ + (κ λ)^{-1/2} ‖f‖_{Lᵖ})`.

An explicit threshold, `16 λ / r₀²` for a scale `r₀` at which the VMO modulus of `a` is at most
`λ δ`, is given in the same namespace by
`exists_memLp_and_eLpNorm_gradient_add_sqrt_mul_eLpNorm_value_le_of_vmoModulus_le_of_le_mul`. -/
theorem exists_memLp_and_eLpNorm_gradient_add_sqrt_mul_eLpNorm_value_le_of_memVMO_of_le_mul
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ},
      MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
      IsUniformlyEllipticAE volume univ a lam Lam → Lam ≤ ratio * lam →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ {κ : ℝ}, κ₀ ≤ κ →
        ∀ (u : W1p volume (⊤ : Opens E) 2) (G : E → E) (f : E → ℝ),
          MemLp G 2 volume → MemLp f 2 volume → MemLp G p volume → MemLp f p volume →
          (∀ φ : 𝓓((⊤ : Opens E), ℝ),
            energyFormH1 a 0 (fun _ => κ) u (W1p.ofTestFunctionₗ volume ⊤ 2 φ) =
              ∫ x, f x * φ x ∂volume + ∫ x, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume) →
          MemLp (W1p.gradient u : E → E) p volume ∧ MemLp (W1p.value u : E → ℝ) p volume ∧
            eLpNorm (W1p.gradient u : E → E) p volume +
                ENNReal.ofReal √(κ / lam) * eLpNorm (W1p.value u : E → ℝ) p volume ≤
              C * (ENNReal.ofReal lam⁻¹ * eLpNorm G p volume +
                ENNReal.ofReal (√(κ * lam))⁻¹ * eLpNorm f p volume) := by
  obtain ⟨C, H⟩ :=
    PDE.exists_memLp_and_eLpNorm_gradient_add_sqrt_mul_eLpNorm_value_le_of_memVMO_of_le_mul
      (n := n) hp hp_top ratio
  refine ⟨C, fun {a lam Lam} hvmo h hratio => ?_⟩
  obtain ⟨b, hab, hb⟩ := h.exists_ae_eq_uniformlyEllipticOn
  rw [Measure.restrict_univ] at hab
  obtain ⟨κ₀, hκ₀, hest⟩ :=
    H (hvmo.congr_ae (hab.fun_comp (toEuclideanCLM (𝕜 := ℝ)))) hb hratio
  exact ⟨κ₀, hκ₀, fun hκ u G f hG hf hGp hfp hu => hest hκ u G f hG hf hGp hfp fun φ =>
    (energyFormH1_congr_ae (ae_restrict_of_ae hab.symm) .rfl .rfl _ _).trans (hu φ)⟩

/-! ### Data in `Lᵖ` -/

/-- The left side of the weak equation `-∂ᵢ(aⁱʲ ∂ⱼu) + κ u = f - div G` for `u ∈ W^{1,p}(ℝ^{n+1})`
only sees the coefficients `a` almost everywhere. -/
private theorem integral_matrixBilinearForm_add_congr_ae {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {a b : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hab : a =ᵐ[volume] b) (κ : ℝ)
    (u : W1p volume (⊤ : Opens E) p) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ x, (matrixBilinearForm (a x) (∇ (φ : E → ℝ) x) (W1p.gradient u x) +
        κ * W1p.value u x * φ x) ∂volume =
      ∫ x, (matrixBilinearForm (b x) (∇ (φ : E → ℝ) x) (W1p.gradient u x) +
        κ * W1p.value u x * φ x) ∂volume :=
  integral_congr_ae (hab.mono fun x hx => by simp only [hx])

/-- **Krylov's whole-space `W^{1,p}` theorem with a zero-order shift, for coefficients of small VMO
modulus and data in `Lᵖ`, under inverse-coercive ellipticity.** Let `1 < p < ∞`. There are constants
`C` and `δ > 0`, depending only on `n`, `p` and a bound `ratio` for the ellipticity ratio `Λ / λ`,
with the following property. Let `a` be a measurable coefficient matrix on `ℝ^{n+1}`, uniformly
elliptic in the inverse-coercive sense with constants `λ ≤ Λ ≤ ratio · λ`, not necessarily
symmetric, whose VMO modulus at a scale `r₀ > 0` is at most `λ δ`, and let `κ ≥ 16 λ / r₀²`. For all
`f, G ∈ Lᵖ` the equation

`-∂ᵢ(aⁱʲ ∂ⱼu) + κ u = f - div G`

has exactly one weak solution `u ∈ W^{1,p}(ℝ^{n+1})`, and every weak solution in
`W^{1,p}(ℝ^{n+1})` satisfies

`‖∇u‖_{Lᵖ} + (κ / λ)^{1/2} ‖u‖_{Lᵖ} ≤ C (‖G‖_{Lᵖ} / λ + (κ λ)^{-1/2} ‖f‖_{Lᵖ})`.

This is N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Theorem 2.8, with
the threshold for `κ` explicit in the scale `r₀`. -/
theorem existsUnique_forall_integral_eq_and_eLpNorm_le_of_vmoModulus_le_of_le_mul {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ κ lam Lam : ℝ}, 0 < r₀ →
        16 * lam / r₀ ^ 2 ≤ κ → AEStronglyMeasurable a volume →
        IsUniformlyEllipticAE volume univ a lam Lam → Lam ≤ ratio * lam →
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤
          ENNReal.ofReal (lam * δ) →
        ∀ (G : E → E) (f : E → ℝ), MemLp G p volume → MemLp f p volume →
          (∃! u : W1p volume (⊤ : Opens E) p, ∀ φ : 𝓓((⊤ : Opens E), ℝ),
            ∫ x, (matrixBilinearForm (a x) (∇ (φ : E → ℝ) x) (W1p.gradient u x) +
              κ * W1p.value u x * φ x) ∂volume =
              ∫ x, f x * φ x ∂volume + ∫ x, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume) ∧
          ∀ u : W1p volume (⊤ : Opens E) p, (∀ φ : 𝓓((⊤ : Opens E), ℝ),
            ∫ x, (matrixBilinearForm (a x) (∇ (φ : E → ℝ) x) (W1p.gradient u x) +
              κ * W1p.value u x * φ x) ∂volume =
              ∫ x, f x * φ x ∂volume + ∫ x, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume) →
            eLpNorm (W1p.gradient u : E → E) p volume +
                ENNReal.ofReal √(κ / lam) * eLpNorm (W1p.value u : E → ℝ) p volume ≤
              C * (ENNReal.ofReal lam⁻¹ * eLpNorm G p volume +
                ENNReal.ofReal (√(κ * lam))⁻¹ * eLpNorm f p volume) := by
  obtain ⟨C, δ, hδ, H⟩ :=
    PDE.existsUnique_forall_integral_eq_and_eLpNorm_le_of_vmoModulus_le_of_le_mul (n := n)
      hp hp_top ratio
  refine ⟨C, δ, hδ, fun {a r₀ κ lam Lam} hr₀ hκ ha h hratio hη G f hG hf => ?_⟩
  obtain ⟨b, hab, hb⟩ := h.exists_ae_eq_uniformlyEllipticOn
  rw [Measure.restrict_univ] at hab
  simpa only [integral_matrixBilinearForm_add_congr_ae hab] using
    H hr₀ hκ (ha.congr hab) hb hratio
      ((vmoModulus_congr_ae (hab.fun_comp (toEuclideanCLM (𝕜 := ℝ))) r₀).symm.trans_le hη) G f hG hf

/-- **Krylov's whole-space `W^{1,p}` theorem with a zero-order shift, for coefficients of vanishing
mean oscillation and data in `Lᵖ`, under inverse-coercive ellipticity.** Let `1 < p < ∞`. There is a
constant `C`, depending only on `n`, `p` and a bound `ratio` for the ellipticity ratio `Λ / λ`, with
the following property. Let `a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic in the
inverse-coercive sense with constants `λ ≤ Λ ≤ ratio · λ`, not necessarily symmetric, whose
operators `a(x)` have vanishing mean oscillation. Then there is a threshold `κ₀ > 0` such that for
every `κ ≥ κ₀` and all `f, G ∈ Lᵖ` the equation `-∂ᵢ(aⁱʲ ∂ⱼu) + κ u = f - div G` has exactly one
weak solution `u ∈ W^{1,p}(ℝ^{n+1})`, and every weak solution in `W^{1,p}(ℝ^{n+1})` satisfies

`‖∇u‖_{Lᵖ} + (κ / λ)^{1/2} ‖u‖_{Lᵖ} ≤ C (‖G‖_{Lᵖ} / λ + (κ λ)^{-1/2} ‖f‖_{Lᵖ})`.

An explicit threshold, `16 λ / r₀²` for a scale `r₀` at which the VMO modulus of `a` is at most
`λ δ`, is given in the same namespace by
`existsUnique_forall_integral_eq_and_eLpNorm_le_of_vmoModulus_le_of_le_mul`. A threshold which is
uniform over all `a` with a given bound on the VMO modulus is given by
`existsUnique_forall_integral_eq_and_norm_le_of_tendsto_vmoModulus`. -/
theorem existsUnique_forall_integral_eq_and_eLpNorm_le_of_memVMO_of_le_mul {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ},
      MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
      IsUniformlyEllipticAE volume univ a lam Lam → Lam ≤ ratio * lam →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ {κ : ℝ}, κ₀ ≤ κ →
        ∀ (G : E → E) (f : E → ℝ), MemLp G p volume → MemLp f p volume →
          (∃! u : W1p volume (⊤ : Opens E) p, ∀ φ : 𝓓((⊤ : Opens E), ℝ),
            ∫ x, (matrixBilinearForm (a x) (∇ (φ : E → ℝ) x) (W1p.gradient u x) +
              κ * W1p.value u x * φ x) ∂volume =
              ∫ x, f x * φ x ∂volume + ∫ x, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume) ∧
          ∀ u : W1p volume (⊤ : Opens E) p, (∀ φ : 𝓓((⊤ : Opens E), ℝ),
            ∫ x, (matrixBilinearForm (a x) (∇ (φ : E → ℝ) x) (W1p.gradient u x) +
              κ * W1p.value u x * φ x) ∂volume =
              ∫ x, f x * φ x ∂volume + ∫ x, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume) →
            eLpNorm (W1p.gradient u : E → E) p volume +
                ENNReal.ofReal √(κ / lam) * eLpNorm (W1p.value u : E → ℝ) p volume ≤
              C * (ENNReal.ofReal lam⁻¹ * eLpNorm G p volume +
                ENNReal.ofReal (√(κ * lam))⁻¹ * eLpNorm f p volume) := by
  obtain ⟨C, H⟩ :=
    PDE.existsUnique_forall_integral_eq_and_eLpNorm_le_of_memVMO_of_le_mul (n := n) hp hp_top ratio
  refine ⟨C, fun {a lam Lam} hvmo h hratio => ?_⟩
  obtain ⟨b, hab, hb⟩ := h.exists_ae_eq_uniformlyEllipticOn
  rw [Measure.restrict_univ] at hab
  obtain ⟨κ₀, hκ₀, hest⟩ :=
    H (hvmo.congr_ae (hab.fun_comp (toEuclideanCLM (𝕜 := ℝ)))) hb hratio
  refine ⟨κ₀, hκ₀, fun {κ} hκ G f hG hf => ?_⟩
  simpa only [integral_matrixBilinearForm_add_congr_ae hab] using hest hκ G f hG hf

/-! ### Uniformity in the coefficients -/

/-- The weights in Krylov's estimate are bounded uniformly in the shift: if
`X + (κ / λ)^{1/2} Y ≤ C (g / λ + (κ λ)^{-1/2} h)` and `κ ≥ 16 λ / r²`, then
`X + Y ≤ C λ⁻¹ (1 + r)² (g + h)`. -/
private theorem add_le_mul_add_of_add_sqrt_mul_le {C : ℝ≥0} {r κ lam X Y g h : ℝ} (hr : 0 < r)
    (hlam : 0 < lam) (hκ : 16 * lam / r ^ 2 ≤ κ) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hg : 0 ≤ g) (hh : 0 ≤ h)
    (H : ENNReal.ofReal X + ENNReal.ofReal √(κ / lam) * ENNReal.ofReal Y ≤
      C * (ENNReal.ofReal lam⁻¹ * ENNReal.ofReal g +
        ENNReal.ofReal (√(κ * lam))⁻¹ * ENNReal.ofReal h)) :
    X + Y ≤ C * lam⁻¹ * (1 + r) ^ 2 * (g + h) := by
  -- The hypothesis as an inequality of real numbers.
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add hX (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at H
  -- `s = (κ / λ)^{1/2}` satisfies `s⁻¹ ≤ r`, and `(κ λ)^{1/2} = λ s`.
  rw [Real.sqrt_mul_eq_mul_sqrt_div κ hlam.le] at H
  set s := √(κ / lam)
  have hs0 : 0 < s :=
    Real.sqrt_pos.2 (div_pos ((by positivity : (0 : ℝ) < 16 * lam / r ^ 2).trans_le hκ) hlam)
  have hsi : s⁻¹ ≤ r := by
    refine Real.inv_sqrt_le_of_inv_sq_le hr ((le_div_iff₀ hlam).2 (le_trans ?_ hκ))
    rw [inv_mul_eq_div]
    gcongr
    linarith
  have hsr : 1 ≤ r * s := (inv_le_iff_one_le_mul₀ hs0).1 hsi
  calc X + Y ≤ (1 + r) * (X + s * Y) := by
        nlinarith [mul_le_mul_of_nonneg_right hsr hY, mul_nonneg hr.le hX, mul_nonneg hs0.le hY]
    _ ≤ (1 + r) * (C * (lam⁻¹ * g + (lam * s)⁻¹ * h)) := by gcongr
    _ = C * lam⁻¹ * (1 + r) * (g + s⁻¹ * h) := by
        rw [mul_inv]
        ring
    _ ≤ C * lam⁻¹ * (1 + r) * ((1 + r) * (g + h)) := by
        gcongr
        nlinarith [mul_le_mul_of_nonneg_right hsi hh, mul_nonneg hr.le hg]
    _ = _ := by ring

/-- **Krylov's whole-space `W^{1,p}` theorem with a zero-order shift, uniformly in the
coefficients.** Let `1 < p < ∞`, let `0 < λ ≤ Λ`, and let `η(r) → 0` as `r → 0` from above. There
are constants `C` and `κ₀ > 0`, depending only on `n`, `p`, `λ`, `Λ` and `η`, with the following
property. Let `a` be a measurable coefficient matrix on `ℝ^{n+1}`, not necessarily symmetric,
elliptic almost everywhere in the inverse-coercive sense with constants `λ, Λ`, whose VMO modulus at
every radius `r > 0` is at most `η(r)`, and let `κ ≥ κ₀`. For all `f, G ∈ Lᵖ` the equation

`-∂ᵢ(aⁱʲ ∂ⱼu) + κ u = f - div G`

has exactly one weak solution `u ∈ W^{1,p}(ℝ^{n+1})`, and every weak solution in
`W^{1,p}(ℝ^{n+1})` satisfies

`‖u‖_{W^{1,p}} ≤ C (‖G‖_{Lᵖ} + ‖f‖_{Lᵖ})`.

This is N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Theorem 2.8. The
form with explicit weights in `κ` and `λ` is, in the same namespace,
`existsUnique_forall_integral_eq_and_eLpNorm_le_of_vmoModulus_le_of_le_mul`. -/
theorem existsUnique_forall_integral_eq_and_norm_le_of_tendsto_vmoModulus {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) {η : ℝ → ℝ≥0∞}
    (hη : Tendsto η (𝓝[>] 0) (𝓝 0)) :
    ∃ C : ℝ≥0, ∃ κ₀ : ℝ, 0 < κ₀ ∧
      ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {κ : ℝ}, κ₀ ≤ κ →
        AEStronglyMeasurable a volume → IsUniformlyEllipticAE volume univ a lam Lam →
        (∀ r, 0 < r → vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r ≤ η r) →
        ∀ (G : E → E) (f : E → ℝ), MemLp G p volume → MemLp f p volume →
          (∃! u : W1p volume (⊤ : Opens E) p, ∀ φ : 𝓓((⊤ : Opens E), ℝ),
            ∫ x, (matrixBilinearForm (a x) (∇ (φ : E → ℝ) x) (W1p.gradient u x) +
              κ * W1p.value u x * φ x) ∂volume =
              ∫ x, f x * φ x ∂volume + ∫ x, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume) ∧
          ∀ u : W1p volume (⊤ : Opens E) p, (∀ φ : 𝓓((⊤ : Opens E), ℝ),
            ∫ x, (matrixBilinearForm (a x) (∇ (φ : E → ℝ) x) (W1p.gradient u x) +
              κ * W1p.value u x * φ x) ∂volume =
              ∫ x, f x * φ x ∂volume + ∫ x, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ ∂volume) →
            ‖u‖ ≤ C * (lpNorm G p volume + lpNorm f p volume) := by
  rcases le_or_gt lam 0 with hlam | hlam
  · exact ⟨0, 1, one_pos, fun _ _ hell => absurd hell.pos hlam.not_gt⟩
  obtain ⟨C, δ, hδ, h⟩ := existsUnique_forall_integral_eq_and_eLpNorm_le_of_vmoModulus_le_of_le_mul
    (n := n) hp hp_top (Lam / lam)
  -- A scale at which the modulus `η` is below the threshold, chosen before the coefficients.
  obtain ⟨r, hηr, hr : 0 < r⟩ := ((hη.eventually (gt_mem_nhds
    (ENNReal.ofReal_pos.2 (mul_pos hlam hδ)))).and self_mem_nhdsWithin).exists
  refine ⟨C * Real.toNNReal lam⁻¹ * Real.toNNReal ((1 + r) ^ 2), 16 * lam / r ^ 2, by positivity,
    fun {a κ} hκ ham hell hmod G f hG hf => ?_⟩
  obtain ⟨hex, hest⟩ := h hr hκ ham hell (div_mul_cancel₀ Lam hlam.ne').ge
    ((hmod r hr).trans hηr.le) G f hG hf
  refine ⟨hex, fun u hu => (W1p.norm_le_norm_value_add_norm_gradient u).trans ?_⟩
  have key := hest u hu
  -- The estimate and the claim, written in terms of `lpNorm`.
  rw [← ofReal_lpNorm (W1p.memLp_gradient u), ← ofReal_lpNorm (W1p.memLp_value u),
    ← ofReal_lpNorm hG, ← ofReal_lpNorm hf] at key
  rw [Lp.norm_eq_lpNorm_of_restrict_coe_opens_top, Lp.norm_eq_lpNorm_of_restrict_coe_opens_top,
    add_comm, NNReal.coe_mul, NNReal.coe_mul, Real.coe_toNNReal _ (inv_pos.2 hlam).le,
    Real.coe_toNNReal _ (sq_nonneg _)]
  exact add_le_mul_add_of_add_sqrt_mul_le hr hlam hκ lpNorm_nonneg lpNorm_nonneg lpNorm_nonneg
    lpNorm_nonneg key

end IsUniformlyEllipticAE

end TauCeti.PDE
