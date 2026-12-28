/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.InverseCoercive
public import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.ZeroOrderShift.W1p
import TauCeti.Analysis.PDE.DirichletProblem.WholeSpace

/-!
# Krylov's whole-space `W^{1,p}` theorem under inverse-coercive ellipticity

Let `a` be a measurable coefficient matrix on `ℝ^{n+1}` which is uniformly elliptic in the
almost-everywhere inverse-coercive sense (`TauCeti.PDE.IsUniformlyEllipticAE`) with constants
`0 < λ ≤ Λ`: for almost every `x` and every `ξ`, `ξ · a(x)ξ ≥ λ‖ξ‖²` and `ξ · a(x)⁻¹ξ ≥ Λ⁻¹‖ξ‖²`,
with no symmetry. This is the ellipticity hypothesis of the divergence-form theory. This file proves
Krylov's theorem for the equation with a zero-order shift `κ > 0`,

`-∂ᵢ(aⁱʲ ∂ⱼu) + κ u = f - div G` in `ℝ^{n+1}`,

under this hypothesis, for every `1 < p < ∞` and coefficients of small or vanishing mean
oscillation. The constant `C` and the oscillation threshold `δ` depend only on `n`, `p` and a bound
`ratio` for `Λ / λ`. All declarations are in the namespace `TauCeti.PDE.IsUniformlyEllipticAE`.

* **Data in `L²`.** For every `κ > 0`, with no hypothesis on the oscillation of `a` and in every
  dimension, the equation has exactly one weak solution in `H¹`
  (`existsUnique_forall_energyFormH1_eq_of_pos`).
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

## The argument

An inverse-coercive field with constants `(λ, Λ)` agrees almost everywhere with a field satisfying
the pointwise operator-bound predicate `TauCeti.PDE.UniformlyEllipticOn` everywhere, with the same
constants (`TauCeti.PDE.IsUniformlyEllipticAE.exists_ae_eq_uniformlyEllipticOn`). The VMO modulus
is built from averages over balls and the weak equation from integrals, so neither changes when `a`
is modified on a null set. Each statement is therefore its operator-bound counterpart, of the same
name in the namespace `TauCeti.PDE` or `TauCeti.PDE.UniformlyEllipticOn`, applied to the
representative.

## References

* N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Comm. Partial
  Differential Equations **32** (2007), 453–475, Theorem 2.8.
-/

public section

open MeasureTheory Set TopologicalSpace Matrix
open scoped ENNReal NNReal Distributions Gradient InnerProductSpace

namespace TauCeti.PDE

namespace IsUniformlyEllipticAE

/-! ### Data in `L²` -/

/-- **Existence and uniqueness for the whole-space equation with a zero-order shift under
inverse-coercive ellipticity.** Let `a` be a measurable coefficient matrix on
`ℝ^ι = EuclideanSpace ℝ ι`, uniformly elliptic in the inverse-coercive sense with constants `λ, Λ`,
not necessarily symmetric, and let `κ > 0`. For all `f ∈ L²(ℝ^ι)` and `G ∈ L²(ℝ^ι; ℝ^ι)` there is
exactly one `u ∈ H¹(ℝ^ι)` solving

`-∂ᵢ(aⁱʲ ∂ⱼu) + κ u = f - div G`

weakly, that is `∫ ⟨a ∇u, ∇φ⟩ + κ ∫ u φ = ∫ f φ + ∫ ⟨G, ∇φ⟩` for every test function `φ`. -/
theorem existsUnique_forall_energyFormH1_eq_of_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam Lam κ : ℝ} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (h : IsUniformlyEllipticAE volume univ a lam Lam) (ha : AEStronglyMeasurable a volume)
    (hκ : 0 < κ) {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {f : EuclideanSpace ℝ ι → ℝ}
    (hG : MemLp G 2 volume) (hf : MemLp f 2 volume) :
    ∃! u : W1p volume (⊤ : Opens (EuclideanSpace ℝ ι)) 2,
      ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ ι)), ℝ),
        energyFormH1 a 0 (fun _ => κ) u (W1p.ofTestFunctionₗ volume ⊤ 2 φ) =
          ∫ x, f x * φ x ∂volume +
            ∫ x, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂volume := by
  obtain ⟨b, hab, hb⟩ := h.exists_ae_eq_uniformlyEllipticOn
  rw [Measure.restrict_univ] at hab
  simpa only [energyFormH1_congr_ae (ae_restrict_of_ae hab) .rfl .rfl] using
    hb.existsUnique_forall_energyFormH1_eq_of_pos (ha.congr hab) hκ hG hf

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
`existsUnique_forall_integral_eq_and_eLpNorm_le_of_vmoModulus_le_of_le_mul`. -/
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

end IsUniformlyEllipticAE

end TauCeti.PDE
