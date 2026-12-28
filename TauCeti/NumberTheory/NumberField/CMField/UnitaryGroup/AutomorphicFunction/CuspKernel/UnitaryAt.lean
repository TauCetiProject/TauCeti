/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.CuspKernel.PlaceKernel

/-!
# Products of local cusp kernels read through a CM type

Let `E` be a CM field with CM type `Φ`, `s ∈ {±1}^ι` a sign vector and `G_∞(s)` the archimedean
adelic unitary group. The component `x_w` of `x ∈ G_∞(s)` at an infinite place `w` can be read
through the embedding of `w` (`TauCeti.infiniteAdelicUnitaryGroup.proj`, used by the place kernels
and by the size) or through `Φ_w` (`TauCeti.CMType.unitaryAt`, used by the real Weil action). The
two readings differ by entrywise conjugation when the embedding of `w` is not in `Φ`, so they have
the same operator norm (`TauCeti.CMType.norm_unitaryAt`). Hence the product `x ↦ ∏_w e_w(x_w)` of
local cusp kernels, with components read through `Φ`, is a cusp kernel.

## Main results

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

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {ι : Type*}
  [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ}
  {e : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)) → ℂ}
  [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [BorelSpace (infiniteAdelicUnitaryGroup E s)]
  [MeasurableSpace (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)))]
  [BorelSpace (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)))]
  {μ : InfinitePlace E → Measure (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)))}
  [∀ w, SigmaFinite (μ w)] {B : ℕ} {ν : Measure (infiniteAdelicUnitaryGroup E s)}

/-- **The product of local cusp kernels read through a CM type is a cusp kernel**: under the local
conditions of `TauCeti.infiniteAdelicUnitaryGroup.isCuspKernel_prod_of_measurePreserving` on
the `e_w`, the kernel `x ↦ ∏_w e_w(x_w)`, with `x_w` the component of `x` read through `Φ_w`,
is a cusp kernel of order `B` for every measure that `Φ.placeEquiv s` carries to `∏_w μ_w`. -/
theorem isCuspKernel_prod_unitaryAt (he : ∀ w, IsIdempotentKernel (e w) (μ w))
    (hint : ∀ w, Integrable (fun x ↦ ‖e w x‖ * ‖((x : GL ι ℂ) : Matrix ι ι ℂ)‖ ^ (B + 1)) (μ w))
    (hα : ∀ w, ∃ α : C_c(unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)), ℂ),
      ∀ y, ∫ x, α x * e w (x⁻¹ * y) ∂μ w = e w y)
    (hbdd : ∀ w, ∃ C : ℝ, ∀ x, ‖e w x‖ * ‖((x : GL ι ℂ) : Matrix ι ι ℂ)‖ ^ B ≤ C)
    (hν : MeasurePreserving (Φ.placeEquiv s) ν (Measure.pi μ)) :
    IsCuspKernel ν B fun x ↦ ∏ w, e w (Φ.unitaryAt w s x) := by
  have h : (fun x ↦ ∏ w, e w (Φ.unitaryAt w s x)) = fun x ↦ ∏ w, e w (Φ.placeEquiv s x w) :=
    funext fun x ↦ by simp
  rw [h]
  exact isCuspKernel_prod_of_measurePreserving (Φ.placeEquiv s)
    (fun x w ↦ by rw [placeEquiv_apply, norm_unitaryAt]) he hint hα hbdd hν

end TauCeti.CMType
