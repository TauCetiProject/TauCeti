/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.IdempotentKernel.Basic
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Group.Integral

/-!
# Schur's orthogonality relation for an idempotent kernel

Let `G` be a first countable topological group with its Borel σ-algebra and measurable
multiplication, `μ` an s-finite measure invariant under left translations and under inversion (for
example, a Haar measure of a unimodular second countable locally compact group), and `e` an
idempotent kernel on `G`
(`TauCeti.IsIdempotentKernel`). Write `(F ⋆ x) y = ∫ a, x a⁻¹ • F (y * a) ∂μ` for the convolution
of a function `F` with an integrable function `x`. For an integrable `x : G → ℂ` with `e ⋆ x = x`,
a function in the minimal right ideal `e ⋆ L¹(G, μ)` of the convolution algebra, the inner
products of the left translates of `x` are the matrix coefficient `e / e 1` times `∫ ‖x‖²`:

```text
∫ g, x (a⁻¹ * g) * conj (x (b⁻¹ * g)) ∂μ = e (a⁻¹ * b) / e 1 * ∫ ‖x‖².
```

For the coefficient `e = deg_π · conj ⟨π(·) v, v⟩` of a unit vector of an integrable discrete
series representation `π`, `‖e 1‖` is the formal degree `deg_π`, and this is the classical
orthogonality relation (Harish-Chandra; Godement).

## Main results

* `TauCeti.IsIdempotentKernel.integral_mul_conj_left_translate_eq`: Schur's orthogonality
  relation.

## Implementation notes

The autocorrelation `K t = ∫ g, x g * conj (x (t * g))` is `ρ(x) (conj ∘ x)` for the operator `ρ`
of `TauCeti.rightRegularIntegral`. The composition law
`TauCeti.rightRegularIntegral_rightRegularIntegral_apply` and `e ⋆ x = x` show that `K` is
reproduced by `e` from the right; since `K` is hermitian (`TauCeti.integral_mul_conj_inv_mul`) it
is reproduced from the left as well, and the minimality of `e`
(`TauCeti.IsIdempotentKernel.eq_div_mul_of_integral_mul_eq`) makes it a multiple of
`t ↦ e t⁻¹`.

## References

* R. Godement, *Sur les relations d'orthogonalité de V. Bargmann*, C. R. Acad. Sci. Paris 225
  (1947), 521–523 and 657–659 (the orthogonality relations for square integrable representations
  of unimodular groups).
* J. Dixmier, *C*-Algebras*, North-Holland (1977), Chapter 14 (square integrable
  representations).
* The statement follows `New.IsIdempotentKernel.integral_mul_conj_translate` in
  `grh/src/Lib/DiscreteSeries/Bessel/SchurBound.lean` of grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), where the
  kernel is assumed bounded (derived here, `TauCeti.IsIdempotentKernel.norm_apply_le`) and the
  relation is deduced from `New.IsBoundedMeasurable.integral_inner_translate`, a statement on
  quotients `S \ G`. The autocorrelation argument above is the one of
  `New.IsBoundedMeasurable.integral_inner_translate`: there too the autocorrelation is shown to be
  reproduced by the kernel from the right, then from the left by its hermitian symmetry, and the
  minimality of the kernel identifies it. The local adaptation runs the argument directly on `G`,
  with the right reproduction obtained from the composition law of `TauCeti.rightRegularIntegral`
  and the minimality step isolated as `TauCeti.IsIdempotentKernel.eq_div_mul_of_integral_mul_eq`.
* Adapted from TauCetiProject/TauCeti#50184 by righi.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped BoundedContinuousFunction ComplexConjugate

namespace TauCeti

namespace IsIdempotentKernel

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [FirstCountableTopology G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G]
  {μ : Measure G} [μ.IsMulLeftInvariant] [μ.IsInvInvariant] [SFinite μ] {e x : G → ℂ}

/-- **Schur's orthogonality relation.** Let `G` be a first countable topological group with its
Borel σ-algebra and measurable multiplication, and `e` an idempotent kernel for an s-finite measure
invariant under left translations and inversion. If `x` is integrable with `e ⋆ x = x`, the inner
products of the left translates of `x` are the matrix coefficient `e / e 1` times `∫ ‖x‖²`:
`∫ g, x (a⁻¹ * g) * conj (x (b⁻¹ * g)) ∂μ = e (a⁻¹ * b) / e 1 * ∫ ‖x‖²`. -/
theorem integral_mul_conj_left_translate_eq (he : IsIdempotentKernel e μ) (hx : Integrable x μ)
    (hex : ∀ y, ∫ a, x a⁻¹ * e (y * a) ∂μ = x y) (a b : G) :
    ∫ g, x (a⁻¹ * g) * conj (x (b⁻¹ * g)) ∂μ =
      e (a⁻¹ * b) / e 1 * ((∫ g, ‖x g‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  -- The autocorrelation `K = ρ(x) (conj ∘ x)` is bounded, continuous and reproduced by `e` from
  -- both sides, so it is the multiple `K t = e t⁻¹ / e 1 * K 1` (`eq_div_mul_of_integral_mul_eq`).
  set K : G → ℂ := fun t => ∫ g, x g * conj (x (t * g)) ∂μ with hK
  -- `x = ρ(x ∘ inv) e` is bounded and continuous, and so is its conjugate `F`.
  let X := rightRegularIntegral (fun a => x a⁻¹) μ he.toBCF
  have hX : ⇑X = x := funext fun y => by
    rw [rightRegularIntegral_apply hx.comp_inv, coe_toBCF, hex]
  let F : G →ᵇ ℂ := X.comp conj Complex.isometry_conj.lipschitzWith
  have hF : ⇑F = fun y => conj (x y) := funext fun y => by
    simp only [F, BoundedContinuousFunction.comp_apply, hX]
  have hKρ : ⇑(rightRegularIntegral x μ F) = K := funext fun t => by
    rw [rightRegularIntegral_apply hx, hF, hK]
  -- `x y = ∫ s, e s * x (s⁻¹ * y)`, after the substitution `a ↦ y⁻¹ * s`.
  have hrep (y : G) : x y = ∫ s, e s * x (s⁻¹ * y) ∂μ := by
    rw [← hex y, ← integral_mul_left_eq_self _ y⁻¹]
    simp [mul_comm]
  -- Right reproduction: `ρ(e) K = ρ(e ⋆ x) (conj ∘ x) = ρ(x) (conj ∘ x) = K`.
  have hR (t : G) : K t = ∫ s, e s * K (t * s) ∂μ := by
    have h := rightRegularIntegral_rightRegularIntegral_apply he.integrable hx F t
    rw [rightRegularIntegral_apply he.integrable, hKρ] at h
    simp only [← hrep, hF] at h
    rw [h, hK]
  have hinv (t : G) : K t⁻¹ = conj (K t) := integral_mul_conj_inv_mul x t
  -- Left reproduction, from the right one and the hermitian symmetry of `K`.
  have hL (t : G) : K t = ∫ s, e s * K (s * t) ∂μ := by
    calc K t = conj (∫ s, e s * K (t⁻¹ * s) ∂μ) := by rw [← hR, hinv, Complex.conj_conj]
      _ = ∫ s, e s⁻¹ * K (s⁻¹ * t) ∂μ := by
        rw [← integral_conj]
        refine integral_congr_ae (Eventually.of_forall fun s => ?_)
        dsimp only
        rw [map_mul, ← he.apply_inv, ← hinv, mul_inv_rev, inv_inv]
      _ = ∫ s, e s * K (s * t) ∂μ := by
        rw [← integral_inv_eq_self _ μ]
        simp
  have hK1 : K 1 = ((∫ g, ‖x g‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [hK, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc ∫ g, x (a⁻¹ * g) * conj (x (b⁻¹ * g)) ∂μ = K (b⁻¹ * a) := by
        rw [← integral_mul_left_eq_self _ a]
        simp [hK, mul_assoc]
    _ = _ := by
        rw [eq_div_mul_of_integral_mul_eq he (hKρ ▸ (rightRegularIntegral x μ F).continuous)
          (fun t => hKρ ▸ (rightRegularIntegral x μ F).norm_coe_le_norm t) hL hR, hK1,
          mul_inv_rev, inv_inv]

end IsIdempotentKernel

end TauCeti
