/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct

/-!
# The archimedean components of `G_∞(s)` in the unitary groups of the Fock model

Let `E` be a CM field with a CM type `Φ`. The component of `g ∈ G_∞(s)` at an infinite place `w`,
read in `ℂ` through the embedding `Φ_w` (`TauCeti.CMType.unitaryAt`), lies in `U(diag s)(ℂ)`. This
file transports it to the unitary group `TauCeti.Fock.unitaryGroup s` of the Fock model, the
group on which the Fock multiplier and the Weil actions of the Fock model are defined.

## Main definitions

* `TauCeti.fockUnitaryAt Φ w s`: the component at `w` of `g ∈ G_∞(s)` read through `Φ_w`, in the
  unitary group `TauCeti.Fock.unitaryGroup s` of the Fock model.

## Main results

* `TauCeti.coe_fockUnitaryAt`: the transport does not change the matrix.
* `TauCeti.continuous_fockUnitaryAt`: the component is continuous.
-/

public noncomputable section

open NumberField Matrix

namespace TauCeti

variable {E : Type*} [Field E] [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E] {ι : Type*}
  [Fintype ι] [DecidableEq ι]

/-- The component of `g ∈ G_∞(s)` at `w` read through `Φ_w`, as an element of the unitary group
`TauCeti.Fock.unitaryGroup s` of the Fock model: `TauCeti.CMType.unitaryAt` followed by the
identification of `U(diag s)(ℂ)` with `U(s)` (`TauCeti.Fock.signMatrix_eq_diagonal`). -/
def fockUnitaryAt (Φ : CMType E) (w : InfinitePlace E) (s : ι → ℤˣ) :
    infiniteAdelicUnitaryGroup E s →* Fock.unitaryGroup s :=
  (MulEquiv.subgroupCongr
    (congrArg unitaryGroupOf (Fock.signMatrix_eq_diagonal s)).symm).toMonoidHom.comp
      (Φ.unitaryAt w s)

/-- The transport to `U(s)` does not change the matrix. -/
@[simp]
theorem coe_fockUnitaryAt (Φ : CMType E) (w : InfinitePlace E) {s : ι → ℤˣ}
    (g : infiniteAdelicUnitaryGroup E s) :
    (fockUnitaryAt Φ w s g : GL ι ℂ) = Φ.unitaryAt w s g := by
  rw [fockUnitaryAt, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.subgroupCongr_apply]

/-- The component of `G_∞(s)` at `w`, read in `U(s)` through `Φ_w`, is continuous. -/
@[fun_prop]
theorem continuous_fockUnitaryAt (Φ : CMType E) (w : InfinitePlace E) (s : ι → ℤˣ) :
    Continuous (fockUnitaryAt Φ w s) :=
  continuous_induced_rng.2 <| (continuous_subtypeVal.comp (Φ.continuous_unitaryAt w s)).congr
    fun g ↦ (coe_fockUnitaryAt Φ w g).symm

end TauCeti
