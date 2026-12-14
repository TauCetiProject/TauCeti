/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.IdempotentKernel.Pi
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct

/-!
# Products over the infinite places of kernels on the archimedean unitary group

Let `E` be a CM field, `s ∈ {±1}^ι` a sign vector, `G_∞(s)` the archimedean adelic unitary group
(`TauCeti.infiniteAdelicUnitaryGroup`) and `x_w ∈ U(diag s)(ℂ)` the component of `x ∈ G_∞(s)` at
an infinite place `w` (`TauCeti.infiniteAdelicUnitaryGroup.proj`). For a kernel `e_w` on
`U(diag s)(ℂ)` at every infinite place `w`, the *place kernel* is `x ↦ ∏_w e_w(x_w)`
(`TauCeti.infiniteAdelicUnitaryGroup.placeKernel`). For the discrete series kernels
`e_w = d(l_w)·conj c_{l_w}` it is the type kernel `e_l` of ShortGRH, sub-roadmap
`AdelicUnitaryGroupsAndAlgebraicModularForms` §5.1.

If every `e_w` is an idempotent kernel for a σ-finite measure `μ_w`, the place kernel is an
idempotent kernel for the product measure `∏_w μ_w` carried to `G_∞(s)` along the isomorphism
`G_∞(s) ≃ ∏_w U(diag s)(ℂ)` (`TauCeti.infiniteAdelicUnitaryGroup.placeEquiv`). This is the
product over the infinite places of the idempotence in the method of §5.2 (a), that `e_l` is a
cusp kernel; the decay and the moments are not treated here.

## Main definitions

* `TauCeti.infiniteAdelicUnitaryGroup.placeKernel s e`: the kernel `x ↦ ∏_w e_w(x_w)` on `G_∞(s)`.

## Main results

* `TauCeti.infiniteAdelicUnitaryGroup.isIdempotentKernel_placeKernel`: the place kernel of
  idempotent kernels is an idempotent kernel for the transported product measure.

## Provenance

`New.typeKernel` in `grh/src/Lib/Adelic/AutomorphicForms/Basic.lean` and
`New.isIdempotentKernel_typeKernel` in `grh/src/Lib/Adelic/AutomorphicForms/RealConvolution.lean`
of grh-lean (https://github.com/lsernau/grh-lean at `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC). There `G_∞(s)` is by definition the product of the complex unitary groups with
its Haar measure and the factors are the discrete series kernels; here the factors are arbitrary
idempotent kernels and the measure is the product measure transported along `placeEquiv`.
-/

public section

noncomputable section

open MeasureTheory NumberField Matrix

namespace TauCeti.infiniteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

variable (s : ι → ℤˣ) in
/-- The *place kernel* `x ↦ ∏_w e_w(x_w)` on `G_∞(s)` of kernels `e_w` on `U(diag s)(ℂ)` at the
infinite places `w`, where `x_w` is the component of `x` at `w`. -/
def placeKernel (e : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)) → ℂ)
    (x : infiniteAdelicUnitaryGroup E s) : ℂ :=
  ∏ w, e w (proj s w x)

variable {s : ι → ℤˣ} {e : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)) → ℂ}

/-- The place kernel at `x` is the product over the infinite places `w` of `e_w(x_w)`. -/
@[simp]
theorem placeKernel_apply (x : infiniteAdelicUnitaryGroup E s) :
    placeKernel s e x = ∏ w, e w (proj s w x) :=
  (rfl)

/-- **The place kernel of idempotent kernels is an idempotent kernel**: if `e_w` is an idempotent
kernel on `U(diag s)(ℂ)` for a σ-finite measure `μ_w` at every infinite place `w`, then
`x ↦ ∏_w e_w(x_w)` is an idempotent kernel on `G_∞(s)` for the product measure `∏_w μ_w`
transported along `placeEquiv E s : G_∞(s) ≃ ∏_w U(diag s)(ℂ)`. -/
theorem isIdempotentKernel_placeKernel [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    [BorelSpace (infiniteAdelicUnitaryGroup E s)]
    [MeasurableSpace (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)))]
    [BorelSpace (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)))]
    {μ : InfinitePlace E → Measure (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)))}
    [∀ w, SigmaFinite (μ w)] (he : ∀ w, IsIdempotentKernel (e w) (μ w)) :
    IsIdempotentKernel (placeKernel s e) ((Measure.pi μ).map (placeEquiv E s).symm) := by
  have h : placeKernel s e = fun x ↦ ∏ w, e w (placeEquiv E s x w) :=
    funext fun x ↦ by simp
  rw [h]
  exact (IsIdempotentKernel.pi he).comp_continuousMulEquiv (placeEquiv E s)

end TauCeti.infiniteAdelicUnitaryGroup
