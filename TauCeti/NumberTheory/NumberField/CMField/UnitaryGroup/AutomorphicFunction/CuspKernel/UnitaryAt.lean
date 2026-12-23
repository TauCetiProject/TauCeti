/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.CuspKernel.PlaceKernel
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Topology.Algebra.Support

/-!
# Products of local cusp kernels read through a CM type

Let `E` be a CM field with CM type `Φ`, `s ∈ {±1}^ι` a sign vector and `G_∞(s)` the archimedean
adelic unitary group. The component `x_w` of `x ∈ G_∞(s)` at an infinite place `w` can be read
through the embedding of `w` (`TauCeti.infiniteAdelicUnitaryGroup.proj`, used by the place kernels
and by the size) or through `Φ_w` (`TauCeti.CMType.unitaryAt`, used by the real Weil action). The
two readings differ by entrywise conjugation when the embedding of `w` is not in `Φ`, so they have
the same operator norm. Hence the size of `x` is also `∏_w ‖Φ.unitaryAt w s x‖`, and the product
`x ↦ ∏_w e_w(x_w)` of local cusp kernels, with components read through `Φ`, is a cusp kernel.

## Main results

* `TauCeti.CMType.norm_unitaryAt`: the two readings of a component have the same operator norm.
* `TauCeti.CMType.size_eq_prod_norm_unitaryAt`: the size through the components read through `Φ`.
* `TauCeti.CMType.isCuspKernel_prod_unitaryAt`: the product of local cusp kernels read through `Φ`
  is a cusp kernel for every measure that `Φ.placeEquiv s` carries to the product measure.

## Attribution

Adapted from `New.isCuspKernel_typeKernel` in `src/Lib/Adelic/AutomorphicForms/RealConvolution.lean`
of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the
kernels are discrete series kernels and the components are read through a fixed CM type; here they
are any local cusp kernels, and the size is compared with the reading through the embeddings.
-/

public section

noncomputable section

open CompactlySupported MeasureTheory NumberField Matrix
open scoped Matrix.Norms.L2Operator

namespace TauCeti.CMType

open infiniteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] (Φ : CMType E) {ι : Type*}
  [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ}

/-- The component of `g ∈ G_∞(s)` at `w` read through `Φ_w` has the operator norm of the
component read through the embedding of `w`: the two differ at most by entrywise conjugation. -/
theorem norm_unitaryAt (w : InfinitePlace E) (g : infiniteAdelicUnitaryGroup E s) :
    ‖((Φ.unitaryAt w s g : GL ι ℂ) : Matrix ι ι ℂ)‖ = ‖((proj s w g : GL ι ℂ) : Matrix ι ι ℂ)‖ := by
  rw [coe_unitaryAt, coe_proj]
  by_cases h : w.embedding ∈ Φ
  · congr 2
    ext a
    simp [completionEmbedding_def, h]
  · have : Φ.infiniteAdeleToComplex w =
        (starRingEnd ℂ).comp (_root_.TauCeti.infiniteAdeleToComplex E w) := by
      ext a
      simp [completionEmbedding_def, h]
    rw [this, RingHom.coe_comp, ← Matrix.map_map]
    exact Matrix.l2_opNorm_map_star _

/-- The size of `x ∈ G_∞(s)` is the product of the operator norms of its components read through
`Φ`. -/
theorem size_eq_prod_norm_unitaryAt (x : infiniteAdelicUnitaryGroup E s) :
    size x = ∏ w, ‖((Φ.unitaryAt w s x : GL ι ℂ) : Matrix ι ι ℂ)‖ := by
  simp only [size_def, norm_unitaryAt]

/-- The norm of `x ↦ ∏_w f_w(x_w)`, with components read through `Φ`, times a power of the size, as
a product over the places. -/
theorem norm_prod_unitaryAt_mul_size_pow (f : InfinitePlace E →
    unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)) → ℂ) (x : infiniteAdelicUnitaryGroup E s)
    (n : ℕ) : ‖∏ w, f w (Φ.unitaryAt w s x)‖ * size x ^ n =
      ∏ w, ‖f w (Φ.unitaryAt w s x)‖ * ‖((Φ.unitaryAt w s x : GL ι ℂ) : Matrix ι ι ℂ)‖ ^ n := by
  rw [size_eq_prod_norm_unitaryAt Φ, norm_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]

variable {e : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)) → ℂ}
  [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [BorelSpace (infiniteAdelicUnitaryGroup E s)]
  [MeasurableSpace (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)))]
  [BorelSpace (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)))]
  {μ : InfinitePlace E → Measure (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)))}
  [∀ w, SigmaFinite (μ w)] {B : ℕ} {ν : Measure (infiniteAdelicUnitaryGroup E s)}

variable {Φ} in
/-- **The product of local cusp kernels read through a CM type is a cusp kernel**: under the local
conditions of `TauCeti.infiniteAdelicUnitaryGroup.isCuspKernel_placeKernel_of_measurePreserving`
on the `e_w`, the kernel `x ↦ ∏_w e_w(x_w)`, with `x_w` the component of `x` read through `Φ_w`,
is a cusp kernel of order `B` for every measure that `Φ.placeEquiv s` carries to `∏_w μ_w`. -/
theorem isCuspKernel_prod_unitaryAt (he : ∀ w, IsIdempotentKernel (e w) (μ w))
    (hint : ∀ w, Integrable (fun x ↦ ‖e w x‖ * ‖((x : GL ι ℂ) : Matrix ι ι ℂ)‖ ^ (B + 1)) (μ w))
    (hα : ∀ w, ∃ α : C_c(unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)), ℂ),
      ∀ y, ∫ x, α x * e w (x⁻¹ * y) ∂μ w = e w y)
    (hbdd : ∀ w, ∃ C : ℝ, ∀ x, ‖e w x‖ * ‖((x : GL ι ℂ) : Matrix ι ι ℂ)‖ ^ B ≤ C)
    (hν : MeasurePreserving (Φ.placeEquiv s) ν (Measure.pi μ)) :
    IsCuspKernel ν B fun x ↦ ∏ w, e w (Φ.unitaryAt w s x) where
  toIsIdempotentKernel := by
    have h : (fun x ↦ ∏ w, e w (Φ.unitaryAt w s x)) =
        fun x ↦ ∏ w, e w (Φ.placeEquiv s x w) := funext fun x ↦ by simp
    rw [h]
    exact (IsIdempotentKernel.pi he).comp_continuousMulEquiv (Φ.placeEquiv s) hν
  integrable_mul_size_pow := by
    simpa only [Function.comp_def, placeEquiv_apply, ← norm_prod_unitaryAt_mul_size_pow] using
      hν.integrable_comp_of_integrable (Integrable.fintype_prod_dep hint)
  exists_integral_mul_eq := by
    choose α hα using hα
    refine ⟨⟨⟨fun x ↦ ∏ w, α w (Φ.placeEquiv s x w), by fun_prop⟩,
      (HasCompactSupport.fintype_prod fun w ↦ (α w).hasCompactSupport).comp_homeomorph
        (Φ.placeEquiv s).toHomeomorph⟩, fun y ↦ ?_⟩
    calc ∫ x, (∏ w, α w (Φ.placeEquiv s x w)) * (∏ w, e w (Φ.unitaryAt w s (x⁻¹ * y))) ∂ν
      _ = ∫ x, ∏ w, α w (Φ.placeEquiv s x w) *
            e w ((Φ.placeEquiv s x w)⁻¹ * Φ.unitaryAt w s y) ∂ν := by
        simp [Finset.prod_mul_distrib]
      _ = ∫ p, ∏ w, α w (p w) * e w ((p w)⁻¹ * Φ.unitaryAt w s y) ∂Measure.pi μ :=
        hν.integral_comp (Φ.placeEquiv s).toHomeomorph.measurableEmbedding
          fun p ↦ ∏ w, α w (p w) * e w ((p w)⁻¹ * Φ.unitaryAt w s y)
      _ = ∏ w, ∫ x, α w x * e w (x⁻¹ * Φ.unitaryAt w s y) ∂μ w :=
        integral_fintype_prod_eq_prod fun w x ↦ α w x * e w (x⁻¹ * Φ.unitaryAt w s y)
      _ = ∏ w, e w (Φ.unitaryAt w s y) := by simp [hα]
  exists_mul_size_pow_le := by
    choose C hC using hbdd
    refine ⟨∏ w, C w, fun x ↦ ?_⟩
    rw [norm_prod_unitaryAt_mul_size_pow]
    exact Finset.prod_le_prod₀ (fun w _ ↦ by positivity) fun w _ ↦ hC w _

end TauCeti.CMType
