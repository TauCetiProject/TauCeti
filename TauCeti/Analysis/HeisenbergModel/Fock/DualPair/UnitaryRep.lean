/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.Highest
public import TauCeti.RepresentationTheory.DiscreteSeries.Unitary.HilbertCompletion

/-!
# The two factors of the pair action as unitary representations

Let `R`, `C` be finite types with sign vectors `ε`, `ε'`, and let `U(ε) × U(ε')` act on the Fock
space of `R × C` by the determinant-twisted Weil action `TauCeti.Fock.pairWeil ε ε' γ γ'`. Each of
the two factors, the row action `h ↦ pairWeil (h, 1)` and the column action `g ↦ pairWeil (1, g)`,
is a unitary representation of exponent `|R × C|` (`TauCeti.DiscreteSeries.IsUnitaryRep`) for the
bounded positive definite form `ReproducingModel.innerSL` of the Fock model. The derivative of the
row action along the polynomial vectors `P ↦ v_P` is the `𝔤𝔩_R`-module
`TauCeti.Fock.pairRowHom`, `Y ↦ fockRowHom Y + (γ - |C| / 2) tr Y`; that of the column action is
`TauCeti.Fock.pairColHom` (`TauCeti.Fock.isDerivedAction_pairWeil_right`). The two actions commute
on the common Hilbert space completion for `ReproducingModel.innerSL`.

## Main definitions

* `TauCeti.Fock.pairRowHom`: the action of `𝔤𝔩_R` on polynomials derived from the row action.

## Main results

* `TauCeti.Fock.isUnitaryRep_pairWeil_left`, `TauCeti.Fock.isUnitaryRep_pairWeil_right`: the row
  and the column actions are unitary representations of exponent `|R × C|`.
* `TauCeti.Fock.isDerivedAction_pairWeil_left`: the derivative of the row action along the
  polynomial vectors is `TauCeti.Fock.pairRowHom`.
* `TauCeti.Fock.hilbertRep_pairWeil_commute`: the completed row and column actions commute.

## Attribution

Adapted from the fields `unitary_rep` and `derives` of `New.OscillatorRep` and their construction
for the dual pair, in `src/Lib/Weil/Fock/OscillatorPair.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`,
Apache 2.0; it descends from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section
noncomputable section

open Matrix MvPolynomial TauCeti.DiscreteSeries
open scoped ComplexOrder

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.Fock

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

/-- The action of `𝔤𝔩_R` on polynomials derived from the action `TauCeti.Fock.pairWeil` of the
row group: `Y` acts by `fockRowHom Y + (γ - |C| / 2) tr Y`. -/
def pairRowHom (ε : R → ℤˣ) (ε' : C → ℤˣ) (γ : ℤ) :
    Matrix R R ℂ →ₗ⁅ℂ⁆ Module.End ℂ (MvPolynomial (R × C) ℂ) :=
  glTraceTwistHom (fockRowHom ℂ (fun r ↦ decide (ε r = 1)) (fun c ↦ decide (ε' c = 1)))
    (γ - Fintype.card C / 2)

variable {ε : R → ℤˣ} {ε' : C → ℤˣ}

/-- The formula for the derived row action. -/
@[simp]
theorem pairRowHom_apply (γ : ℤ) (Y : Matrix R R ℂ) (P : MvPolynomial (R × C) ℂ) :
    pairRowHom ε ε' γ Y P =
      fockRowHom ℂ (fun r ↦ decide (ε r = 1)) (fun c ↦ decide (ε' c = 1)) Y P +
        (((γ : ℂ) - Fintype.card C / 2) * Y.trace) • P := by
  simp [pairRowHom, glTraceTwistHom_apply]

/-- **The derivative of the row action** of `U(ε)` on polynomial vectors is
`TauCeti.Fock.pairRowHom`. -/
theorem isDerivedAction_pairWeil_left (γ γ' : ℤ) :
    IsDerivedAction ((pairWeil ε ε' γ γ').comp (MonoidHom.inl _ _))
      (polyVector (pairSigns ε ε')) (pairRowHom ε ε' γ) := by
  refine isDerivedAction_iff.2 fun Y P ↦ ?_
  have hh : HasDerivAt (fun t : ℝ ↦ ((expU (t • Y) : GL R ℂ) : Matrix R R ℂ)) Y 0 := by
    simpa using hasDerivAt_const_mul_expU_smul_const Y 1 0
  simpa [pairRowHom_apply] using
    hasDerivAt_pairWeil_left_polyVector_fockRowHom (ε' := ε') γ γ' (by simp) hh P

open scoped Matrix.Norms.L2Operator in
/-- **The row action is a unitary representation** of exponent `|R × C|` of `U(ε)` on the Fock
space, for its bounded positive definite form. -/
theorem isUnitaryRep_pairWeil_left (γ γ' : ℤ) :
    IsUnitaryRep (Fintype.card (R × C)) ((pairWeil ε ε' γ γ').comp (MonoidHom.inl _ _))
      ReproducingModel.innerSL where
  continuous _ := (continuous_pairWeil ε ε' γ γ').comp
    ((continuous_id.prodMk continuous_const).prodMk continuous_const)
  invariant g v w := innerSL_pairWeil ε ε' γ γ' (g, 1) v w
  conj_symm v w := ReproducingModel.conj_innerSL v w
  pos := ReproducingModel.re_innerSL_self_pos
  growth := ⟨_, norm_pairWeil_left_le ε ε' γ γ'⟩

open scoped Matrix.Norms.L2Operator in
/-- **The column action is a unitary representation** of exponent `|R × C|` of `U(ε')` on the Fock
space, for its bounded positive definite form. -/
theorem isUnitaryRep_pairWeil_right (γ γ' : ℤ) :
    IsUnitaryRep (Fintype.card (R × C)) ((pairWeil ε ε' γ γ').comp (MonoidHom.inr _ _))
      ReproducingModel.innerSL where
  continuous _ := (continuous_pairWeil ε ε' γ γ').comp
    ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  invariant g v w := innerSL_pairWeil ε ε' γ γ' (1, g) v w
  conj_symm v w := ReproducingModel.conj_innerSL v w
  pos := ReproducingModel.re_innerSL_self_pos
  growth := ⟨_, norm_pairWeil_right_le ε ε' γ γ'⟩

/-- The row and column factors of the determinant-twisted Weil action commute on the Hilbert
completion of the Fock space for its bounded positive definite form. -/
theorem hilbertRep_pairWeil_commute (γ γ' : ℤ) (h : unitaryGroup ε) (g : unitaryGroup ε') :
    Commute ((isUnitaryRep_pairWeil_left (ε := ε) (ε' := ε') γ γ').hilbertRep h)
      ((isUnitaryRep_pairWeil_right (ε := ε) (ε' := ε') γ γ').hilbertRep g) := by
  refine ((isUnitaryRep_pairWeil_left (ε := ε) (ε' := ε') γ γ').commute_hilbertRep_iff
    (isUnitaryRep_pairWeil_right (ε := ε) (ε' := ε') γ γ') h g).2 ?_
  simpa only [MonoidHom.comp_apply, MonoidHom.inl_apply, MonoidHom.inr_apply] using
    pairWeil_commute ε ε' γ γ' h g

end TauCeti.Fock
