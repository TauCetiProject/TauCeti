/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.CuspKernel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.PlaceKernel
import TauCeti.Topology.Algebra.Support

/-!
# Products over the infinite places of kernels are cusp kernels

Let `E` be a CM field, `s ∈ {±1}^ι` a sign vector and `G_∞(s)` the archimedean adelic unitary group,
the product over the infinite places `w` of copies of `U(diag s)(ℂ)`. Suppose that at every `w` a
kernel `e_w` on `U(diag s)(ℂ)` satisfies the conditions of a cusp kernel of order `B` for the
operator norm: it is an idempotent kernel, `|e_w(x)| ‖x‖ ^ (B + 1)` is integrable,
`|e_w(x)| ‖x‖ ^ B` is bounded, and `α_w ∗ e_w = e_w` for some continuous compactly supported `α_w`.
Then the place kernel `x ↦ ∏_w e_w(x_w)` (`TauCeti.infiniteAdelicUnitaryGroup.placeKernel`) is a
cusp kernel of order `B` on `G_∞(s)` (`TauCeti.IsCuspKernel`), because the size of `x` is
`∏_w ‖x_w‖`.

The intended kernels are the discrete series kernels, formal degree times conjugate matrix
coefficient, of parameters with a large gap. That they satisfy the local conditions
is not proved here.

## Main results

* `TauCeti.infiniteAdelicUnitaryGroup.isCuspKernel_prod_of_measurePreserving`: the same for the
  components read through any place decomposition `P` that preserves the operator norms of the
  components, such as the one through a CM type.
* `TauCeti.infiniteAdelicUnitaryGroup.isCuspKernel_placeKernel_of_measurePreserving`: the place
  kernel is a cusp kernel for a measure that `placeEquiv` carries to the product measure.
* `TauCeti.infiniteAdelicUnitaryGroup.isCuspKernel_placeKernel`: the same for the transported
  product measure.

## Attribution

Adapted from `New.isCuspKernel_typeKernel` in `src/Lib/Adelic/AutomorphicForms/RealConvolution.lean`
of <https://github.com/leanprover-community/riemann-hypothesis> at commit `bc0e48a9c6` (Apache 2.0),
which descends from grh-lean (<https://github.com/lsernau/grh-lean>, Apache 2.0, Copyright 2026
Anthropic, PBC). There the factors are discrete series kernels, whose decay and moments are proved
from the gap of their parameters; here the factors are arbitrary and these are hypotheses.
-/

public section

noncomputable section

open CompactlySupported MeasureTheory NumberField Matrix
open scoped Matrix.Norms.L2Operator

namespace TauCeti.infiniteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ}
  {e : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)) → ℂ}

variable [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [BorelSpace (infiniteAdelicUnitaryGroup E s)]
  [MeasurableSpace (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)))]
  [BorelSpace (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)))]
  {μ : InfinitePlace E → Measure (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)))}
  [∀ w, SigmaFinite (μ w)] {B : ℕ}

/-- **Products of local cusp kernels are cusp kernels.** Let `P : G_∞(s) ≃ ∏_w U(diag s)(ℂ)` be
an isomorphism of topological groups whose components `P(x)_w` have the operator norms of the
components `x_w` of `x`. Suppose that at every infinite place `w`, for a σ-finite measure `μ_w`,
the kernel `e_w` on `U(diag s)(ℂ)` is idempotent, `|e_w(x)| ‖x‖ ^ (B + 1)` is integrable,
`|e_w(x)| ‖x‖ ^ B` is bounded, and `α_w ∗ e_w = e_w` for some continuous compactly supported `α_w`.
Then `x ↦ ∏_w e_w(P(x)_w)` is a cusp kernel of order `B` on `G_∞(s)` for every measure `ν` that `P`
carries to the product measure `∏_w μ_w`. -/
theorem isCuspKernel_prod_of_measurePreserving
    (P : infiniteAdelicUnitaryGroup E s ≃ₜ*
      (InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ))))
    (hP : ∀ x w, ‖((P x w : GL ι ℂ) : Matrix ι ι ℂ)‖ = ‖((proj s w x : GL ι ℂ) : Matrix ι ι ℂ)‖)
    (he : ∀ w, IsIdempotentKernel (e w) (μ w))
    (hint : ∀ w, Integrable (fun x ↦ ‖e w x‖ * ‖((x : GL ι ℂ) : Matrix ι ι ℂ)‖ ^ (B + 1)) (μ w))
    (hα : ∀ w, ∃ α : C_c(unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)), ℂ),
      ∀ y, ∫ x, α x * e w (x⁻¹ * y) ∂μ w = e w y)
    (hbdd : ∀ w, ∃ C : ℝ, ∀ x, ‖e w x‖ * ‖((x : GL ι ℂ) : Matrix ι ι ℂ)‖ ^ B ≤ C)
    {ν : Measure (infiniteAdelicUnitaryGroup E s)} (hν : MeasurePreserving P ν (Measure.pi μ)) :
    IsCuspKernel ν B fun x ↦ ∏ w, e w (P x w) where
  toIsIdempotentKernel := (IsIdempotentKernel.pi he).comp_continuousMulEquiv P hν
  integrable_mul_size_pow := by
    have h (x : infiniteAdelicUnitaryGroup E s) (n : ℕ) : ‖∏ w, e w (P x w)‖ * size x ^ n =
        ∏ w, ‖e w (P x w)‖ * ‖((P x w : GL ι ℂ) : Matrix ι ι ℂ)‖ ^ n := by
      simp only [size_def, ← hP, norm_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    simpa only [Function.comp_def, ← h] using
      hν.integrable_comp_of_integrable (Integrable.fintype_prod_dep hint)
  exists_integral_mul_eq := by
    choose α hα using hα
    refine ⟨⟨⟨fun x ↦ ∏ w, α w (P x w), by fun_prop⟩,
      (HasCompactSupport.fintype_prod fun w ↦ (α w).hasCompactSupport).comp_homeomorph
        P.toHomeomorph⟩, fun y ↦ ?_⟩
    calc ∫ x, (∏ w, α w (P x w)) * ∏ w, e w (P (x⁻¹ * y) w) ∂ν
      _ = ∫ x, ∏ w, α w (P x w) * e w ((P x w)⁻¹ * P y w) ∂ν := by
        simp [Finset.prod_mul_distrib]
      _ = ∫ p, ∏ w, α w (p w) * e w ((p w)⁻¹ * P y w) ∂Measure.pi μ :=
        hν.integral_comp P.toHomeomorph.measurableEmbedding
          fun p ↦ ∏ w, α w (p w) * e w ((p w)⁻¹ * P y w)
      _ = ∏ w, ∫ x, α w x * e w (x⁻¹ * P y w) ∂μ w :=
        integral_fintype_prod_eq_prod fun w x ↦ α w x * e w (x⁻¹ * P y w)
      _ = ∏ w, e w (P y w) := by simp [hα]
  exists_mul_size_pow_le := by
    choose C hC using hbdd
    refine ⟨∏ w, C w, fun x ↦ ?_⟩
    rw [size_def, norm_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun w _ ↦ by positivity) fun w _ ↦ hP x w ▸ hC w _

/-- **The place kernel of local cusp kernels is a cusp kernel.** Suppose that at every infinite
place `w`, for a σ-finite measure `μ_w`, the kernel `e_w` on `U(diag s)(ℂ)` is idempotent,
`|e_w(x)| ‖x‖ ^ (B + 1)` is integrable, `|e_w(x)| ‖x‖ ^ B` is bounded, and `α_w ∗ e_w = e_w` for
some continuous compactly supported `α_w`. Then `x ↦ ∏_w e_w(x_w)` is a cusp kernel of order `B` on
`G_∞(s)` for every measure `ν` that `placeEquiv E s` carries to the product measure `∏_w μ_w`. -/
theorem isCuspKernel_placeKernel_of_measurePreserving
    (he : ∀ w, IsIdempotentKernel (e w) (μ w))
    (hint : ∀ w, Integrable (fun x ↦ ‖e w x‖ * ‖((x : GL ι ℂ) : Matrix ι ι ℂ)‖ ^ (B + 1)) (μ w))
    (hα : ∀ w, ∃ α : C_c(unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)), ℂ),
      ∀ y, ∫ x, α x * e w (x⁻¹ * y) ∂μ w = e w y)
    (hbdd : ∀ w, ∃ C : ℝ, ∀ x, ‖e w x‖ * ‖((x : GL ι ℂ) : Matrix ι ι ℂ)‖ ^ B ≤ C)
    {ν : Measure (infiniteAdelicUnitaryGroup E s)}
    (hν : MeasurePreserving (placeEquiv E s) ν (Measure.pi μ)) :
    IsCuspKernel ν B (placeKernel s e) := by
  have h : placeKernel s e = fun x ↦ ∏ w, e w (placeEquiv E s x w) :=
    funext fun x ↦ by simp
  rw [h]
  exact isCuspKernel_prod_of_measurePreserving (placeEquiv E s)
    (fun x w ↦ by rw [placeEquiv_apply]) he hint hα hbdd hν

/-- **The place kernel of local cusp kernels is a cusp kernel** for the transported product measure:
under the same local conditions on the `e_w`, the kernel `x ↦ ∏_w e_w(x_w)` is a cusp kernel of
order `B` for the product measure `∏_w μ_w` carried back along `placeEquiv E s`. -/
theorem isCuspKernel_placeKernel
    (he : ∀ w, IsIdempotentKernel (e w) (μ w))
    (hint : ∀ w, Integrable (fun x ↦ ‖e w x‖ * ‖((x : GL ι ℂ) : Matrix ι ι ℂ)‖ ^ (B + 1)) (μ w))
    (hα : ∀ w, ∃ α : C_c(unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)), ℂ),
      ∀ y, ∫ x, α x * e w (x⁻¹ * y) ∂μ w = e w y)
    (hbdd : ∀ w, ∃ C : ℝ, ∀ x, ‖e w x‖ * ‖((x : GL ι ℂ) : Matrix ι ι ℂ)‖ ^ B ≤ C) :
    IsCuspKernel ((Measure.pi μ).map (placeEquiv E s).symm) B (placeKernel s e) :=
  isCuspKernel_placeKernel_of_measurePreserving he hint hα hbdd
    ((placeEquiv E s).symm.toHomeomorph.toMeasurableEquiv.measurePreserving_symm _)

end TauCeti.infiniteAdelicUnitaryGroup
