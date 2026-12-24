/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Descent.Parameter
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.CuspKernel.PlaceKernel

/-!
# The type kernel of the descent parameter family

For admissible data `D` with target rank `r = 3 ^ D.e'`, host field `E = P.hostField (22 e)` and a
sign vector `s ∈ {±1}^r`, the forms on the descent spaces `W_j` have parameter the doubled target
row `D.paramW τ` at each infinite place `τ`
(`TauCeti.OneSidedBound.AdmissibleData.paramW`). A *local kernel assignment* `k` gives, for each
highest weight `l : Fin r → ℤ`, a kernel `k l` on the complex unitary group `U(diag s)(ℂ)`. Its
*type kernel* is the place kernel of the per-place family `τ ↦ k (D.paramW τ)`, that is the function
`x ↦ ∏_τ k (D.paramW τ) (x_τ)` on the archimedean adelic unitary group `G_∞(s)`
(`TauCeti.OneSidedBound.AdmissibleData.typeKernel`). It is the kernel of the forms of the
discrete-series type of the parameter family `D.paramW` that the theta-lift chain carries;
abstracting the assignment `k` lets one choice of local kernel per highest weight determine the
type kernel at every place at once.

Because the type kernel is a place kernel, its continuity, idempotency and cusp property reduce to
the same properties of the single kernels `k (D.paramW τ)`, one infinite place at a time, through
`TauCeti.infiniteAdelicUnitaryGroup.placeKernel` and its lemmas. The gap `2 r ^ 8` of `D.paramW`
for the signs of each `W_j` (`TauCeti.OneSidedBound.AdmissibleData.hasGap_paramW`) is what makes a
discrete-series kernel of these highest weights satisfy the local conditions; that implication is
not part of this file, which takes the local conditions as hypotheses on `k`.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.typeKernel`: the type kernel `x ↦ ∏_τ k (D.paramW τ) (x_τ)`
  of a local kernel assignment `k`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.continuous_typeKernel`: the type kernel of continuous
  assignments is continuous.
* `TauCeti.OneSidedBound.AdmissibleData.isIdempotentKernel_typeKernel` and
  `TauCeti.OneSidedBound.AdmissibleData.isIdempotentKernel_typeKernel_of_measurePreserving`: the
  type kernel of place-wise idempotent assignments is an idempotent kernel, for the transported
  product measure and for any measure carried to the product measure.
* `TauCeti.OneSidedBound.AdmissibleData.isCuspKernel_typeKernel` and
  `TauCeti.OneSidedBound.AdmissibleData.isCuspKernel_typeKernel_of_measurePreserving`: the type
  kernel of place-wise cusp assignments is a cusp kernel, for the same two measures.

## Provenance

`typeKernel` adapts `New.typeKernel` of `src/Lib/Adelic/AutomorphicForms/Basic.lean` and its cusp
property adapts `New.isCuspKernel_typeKernel` and `New.Data.isCuspKernel_typeKernel_paramW` of
`src/Lib/Adelic/AutomorphicForms/RealConvolution.lean` and `src/New/UpperBound/Objects/Rows.lean` in
<https://github.com/leanprover-community/riemann-hypothesis> at commit `bc0e48a9c6` (Apache 2.0),
which descends from lsernau/grh-lean (Copyright 2026 Anthropic, PBC). There the single kernels are
the discrete series kernels `dsKernel` and the local conditions are proved from the gap of the
parameters; here the assignment `k` is arbitrary and the local conditions are hypotheses.
-/

public section

noncomputable section

open CompactlySupported MeasureTheory Matrix NumberField
open scoped Matrix.Norms.L2Operator NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

open infiniteAdelicUnitaryGroup

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)

variable {s : Fin (3 ^ D.e') → ℤˣ}
  (k : (Fin (3 ^ D.e') → ℤ) → unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)) → ℂ)

/-- The **type kernel** `x ↦ ∏_τ k (D.paramW τ) (x_τ)` on `G_∞(s)` of a local kernel assignment `k`,
one kernel per highest weight: the place kernel of the per-place family `τ ↦ k (D.paramW τ)`, whose
highest weight at the infinite place `τ` is the doubled target row `D.paramW τ`. -/
def typeKernel : infiniteAdelicUnitaryGroup E s → ℂ :=
  placeKernel s fun τ ↦ k (D.paramW τ)

/-- The type kernel at `x` is the product over the infinite places `τ` of `k (D.paramW τ) (x_τ)`. -/
@[simp]
theorem typeKernel_apply (x : infiniteAdelicUnitaryGroup E s) :
    D.typeKernel k x = ∏ τ, k (D.paramW τ) (proj s τ x) :=
  placeKernel_apply (e := fun τ ↦ k (D.paramW τ)) x

/-- The type kernel of a place-wise continuous assignment is continuous. -/
theorem continuous_typeKernel (hk : ∀ τ, Continuous (k (D.paramW τ))) :
    Continuous (D.typeKernel k) :=
  continuous_placeKernel hk

variable [MeasurableSpace (infiniteAdelicUnitaryGroup (P.hostField (22 * D.e)) s)]
  [BorelSpace (infiniteAdelicUnitaryGroup (P.hostField (22 * D.e)) s)]
  [MeasurableSpace (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)))]
  [BorelSpace (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)))]
  {μ : InfinitePlace (P.hostField (22 * D.e)) →
    Measure (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)))}
  [∀ τ, SigmaFinite (μ τ)] {B : ℕ}

/-- **The type kernel of place-wise idempotent assignments is an idempotent kernel**: if
`k (D.paramW τ)` is an idempotent kernel for a σ-finite measure `μ τ` at every infinite place `τ`,
then `D.typeKernel k` is an idempotent kernel on `G_∞(s)` for every measure `ν` that
`placeEquiv E s` carries to the product measure `∏_τ μ τ`. -/
theorem isIdempotentKernel_typeKernel_of_measurePreserving
    (hk : ∀ τ, IsIdempotentKernel (k (D.paramW τ)) (μ τ))
    {ν : Measure (infiniteAdelicUnitaryGroup E s)}
    (hν : MeasurePreserving (placeEquiv E s) ν (Measure.pi μ)) :
    IsIdempotentKernel (D.typeKernel k) ν :=
  isIdempotentKernel_placeKernel_of_measurePreserving hk hν

/-- **The type kernel of place-wise idempotent assignments is an idempotent kernel** for the
transported product measure `∏_τ μ τ` carried back along `placeEquiv E s`. -/
theorem isIdempotentKernel_typeKernel (hk : ∀ τ, IsIdempotentKernel (k (D.paramW τ)) (μ τ)) :
    IsIdempotentKernel (D.typeKernel k) ((Measure.pi μ).map (placeEquiv E s).symm) :=
  isIdempotentKernel_placeKernel hk

/-- **The type kernel of place-wise cusp assignments is a cusp kernel.** Suppose that at every
infinite place `τ`, for a σ-finite measure `μ τ`, the kernel `k (D.paramW τ)` of the highest weight
`D.paramW τ` is idempotent, `|k (D.paramW τ) x| ‖x‖ ^ (B + 1)` is integrable, some continuous
compactly supported `α` reproduces it, and `|k (D.paramW τ) x| ‖x‖ ^ B` is bounded. Then
`D.typeKernel k` is a cusp kernel of order `B` on `G_∞(s)` for every measure `ν` that
`placeEquiv E s` carries to the product measure `∏_τ μ τ`. -/
theorem isCuspKernel_typeKernel_of_measurePreserving
    (hk : ∀ τ, IsIdempotentKernel (k (D.paramW τ)) (μ τ))
    (hint : ∀ τ, Integrable (fun y ↦ ‖k (D.paramW τ) y‖ *
        ‖((y : GL (Fin (3 ^ D.e')) ℂ) : Matrix (Fin (3 ^ D.e')) (Fin (3 ^ D.e')) ℂ)‖ ^ (B + 1))
      (μ τ))
    (hα : ∀ τ, ∃ α : C_c(unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)), ℂ),
      ∀ y, ∫ z, α z * k (D.paramW τ) (z⁻¹ * y) ∂μ τ = k (D.paramW τ) y)
    (hbdd : ∀ τ, ∃ C : ℝ, ∀ y, ‖k (D.paramW τ) y‖ *
      ‖((y : GL (Fin (3 ^ D.e')) ℂ) : Matrix (Fin (3 ^ D.e')) (Fin (3 ^ D.e')) ℂ)‖ ^ B ≤ C)
    {ν : Measure (infiniteAdelicUnitaryGroup E s)}
    (hν : MeasurePreserving (placeEquiv E s) ν (Measure.pi μ)) :
    IsCuspKernel ν B (D.typeKernel k) :=
  isCuspKernel_placeKernel_of_measurePreserving hk hint hα hbdd hν

/-- **The type kernel of place-wise cusp assignments is a cusp kernel** of order `B` for the
transported product measure `∏_τ μ τ` carried back along `placeEquiv E s`. -/
theorem isCuspKernel_typeKernel
    (hk : ∀ τ, IsIdempotentKernel (k (D.paramW τ)) (μ τ))
    (hint : ∀ τ, Integrable (fun y ↦ ‖k (D.paramW τ) y‖ *
        ‖((y : GL (Fin (3 ^ D.e')) ℂ) : Matrix (Fin (3 ^ D.e')) (Fin (3 ^ D.e')) ℂ)‖ ^ (B + 1))
      (μ τ))
    (hα : ∀ τ, ∃ α : C_c(unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)), ℂ),
      ∀ y, ∫ z, α z * k (D.paramW τ) (z⁻¹ * y) ∂μ τ = k (D.paramW τ) y)
    (hbdd : ∀ τ, ∃ C : ℝ, ∀ y, ‖k (D.paramW τ) y‖ *
      ‖((y : GL (Fin (3 ^ D.e')) ℂ) : Matrix (Fin (3 ^ D.e')) (Fin (3 ^ D.e')) ℂ)‖ ^ B ≤ C) :
    IsCuspKernel ((Measure.pi μ).map (placeEquiv E s).symm) B (D.typeKernel k) :=
  isCuspKernel_placeKernel hk hint hα hbdd

end TauCeti.OneSidedBound.AdmissibleData
