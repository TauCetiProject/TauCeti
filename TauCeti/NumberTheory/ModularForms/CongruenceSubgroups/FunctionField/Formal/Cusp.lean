/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Basic
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Formal.Basic
import TauCeti.FieldTheory.FunctionField.Place.OfLaurentSeries
import TauCeti.RingTheory.HahnSeries.Inverse

/-!
# The cusp at infinity of the formal `q`-expansion field

The order of a Laurent series in `q` restricts to the field `TauCeti.qExpansionField K N` generated
by the series `j(q ^ d)`, `d ∣ N`. It is the order function of a place of degree one, the *cusp at
infinity*, and `1 / j(q) = q + O(q²)` is a uniformizer there. The change of coefficients preserves
the order at infinity, and the degeneracy embedding `q ↦ q ^ d` multiplies it by `d`.

## Main definitions

* `TauCeti.qExpansionCuspInfty K N`: the place at infinity of the field of level `N`.

## Main results

* `TauCeti.ord_qExpansionCuspInfty`: its order function is the order of a Laurent series in `q`.
* `TauCeti.degree_qExpansionCuspInfty`: it has degree one.
* `TauCeti.isUniformizer_qExpansionCuspInfty_inv_j`: `1 / j(q)` is a uniformizer.
* `TauCeti.ord_qExpansionCuspInfty_qExpansionDegeneracy`: `q ↦ q ^ d` has ramification index `d`
  at infinity.

## References

* The [FLTEichlerShimura][flt-eichler-shimura] project of LeanPool, at commit `f8b9b72`, whose
  `Definitions/Def_ModularCurve_QAdicPlaceMod.lean` constructs the place at infinity of a subfield
  of `K⸨q⸩` containing `j(q)` (`qInftyPlaceMod`), with its order function, the uniformizer
  `1 / j(q)` and its degree. The same statements are proved here independently, from the place
  attached to an embedding into Laurent series; no code is copied.

[flt-eichler-shimura]: https://github.com/LeanPool/lean-pool/tree/f8b9b721d616a2cc0b22fc226e4a9e3dd6cea2d0/LeanPool/FLTEichlerShimura
-/

public noncomputable section

open HahnSeries
open scoped LaurentSeries

namespace TauCeti

variable (K : Type*) {L : Type*} [Field K] [Field L] (N : ℕ)

/-- **The cusp at infinity** of the formal `q`-expansion field of level `N`: the place whose order
function is the order of a Laurent series in `q`. -/
def qExpansionCuspInfty : Place K (qExpansionField K N) :=
  .ofLaurentSeries (qExpansionField K N).val
    ⟨⟨_, inv_mem (tateCurveLaurent_j_mem_qExpansionField K N)⟩, by simp⟩

variable {K N}

/-- The order at infinity is the order of the Laurent series. -/
@[simp]
theorem ord_qExpansionCuspInfty (f : qExpansionField K N) :
    (qExpansionCuspInfty K N).ord f = (f : K⸨X⸩).order :=
  Place.ord_ofLaurentSeries _ _ f

/-- A function is regular at infinity exactly when its Laurent series has nonnegative order. -/
theorem mem_integers_qExpansionCuspInfty_iff {f : qExpansionField K N} :
    f ∈ (qExpansionCuspInfty K N).integers ↔ 0 ≤ (f : K⸨X⸩).order :=
  Place.mem_integers_ofLaurentSeries_iff _ _

variable (K N)

/-- **The cusp at infinity has degree one.** -/
@[simp]
theorem degree_qExpansionCuspInfty : (qExpansionCuspInfty K N).degree = 1 :=
  Place.degree_ofLaurentSeries _ _

/-- **`1 / j(q)` is a uniformizer at infinity.** -/
theorem isUniformizer_qExpansionCuspInfty_inv_j :
    (qExpansionCuspInfty K N).valuation.IsUniformizer
      (⟨(tateCurveLaurent K).j, tateCurveLaurent_j_mem_qExpansionField K N⟩ :
        qExpansionField K N)⁻¹ := by
  simp

variable {K N}

/-- The change of coefficients preserves the order at infinity. -/
theorem ord_qExpansionCuspInfty_qExpansionFieldMap (σ : K →+* L) (f : qExpansionField K N) :
    (qExpansionCuspInfty L N).ord (qExpansionFieldMap N σ f) = (qExpansionCuspInfty K N).ord f := by
  simp [order_mapRingHom_of_injective _ σ.injective]

/-- **The degeneracy embedding `q ↦ q ^ d` has ramification index `d` at infinity.** -/
theorem ord_qExpansionCuspInfty_qExpansionDegeneracy {M : ℕ} (d : ℕ+) (h : M * d ∣ N)
    (f : qExpansionField K M) :
    (qExpansionCuspInfty K N).ord (qExpansionDegeneracy K d h f) =
      d * (qExpansionCuspInfty K M).ord f := by
  simp

end TauCeti
