/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocalUnits.Basic
public import TauCeti.NumberTheory.NumberField.PadicIntegralAlgebra.Semilocal
import TauCeti.Topology.Algebra.Group.Equiv.Pi

/-!
# Local units and the integral p-adic algebra

For a prime `p`, `Places.equivLiesOver` identifies the places dividing `(p)` with
those above `p` in the semilocal decomposition. Thus `padicIntegralAlgebraUnitsEquiv`
identifies local units with the units of `ℤ_[p] ⊗[ℤ] 𝓞 K`. The diagonal map on
global units corresponds to the algebra map on units.
-/

public noncomputable section

open IsDedekindDomain NumberField
open TauCeti.NumberField TauCeti.NumberField.PadicIntegralAlgebra

namespace TauCeti.GlobalNumberFields.LocalUnitsAt

variable {K : Type*} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

/-- Assemble the local units above `p` into a unit of the integral `p`-adic algebra. -/
def padicIntegralAlgebraUnitsEquiv (K : Type*) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    LocalUnitsAt K p ≃ₜ* (PadicIntegralAlgebra K p)ˣ :=
  (ContinuousMulEquiv.piCongrLeft (fun w : Places K p ↦ (w.val.adicCompletionIntegers K)ˣ)
    (Places.equivLiesOver K p).symm).symm.trans (unitsSemilocalEquiv K p).symm

/-- The semilocal coordinate at a prime divisor is the original local unit. -/
@[simp] theorem semilocalEquiv_padicIntegralAlgebraUnitsEquiv_apply (u : LocalUnitsAt K p)
    (w : Places K p) :
    semilocalEquiv K p (padicIntegralAlgebraUnitsEquiv K p u).val ⟨w.val, w.liesOver⟩ =
      (u w).val := by
  rw [← val_unitsSemilocalEquiv_apply]
  apply congrArg Units.val
  -- The two index types for the semilocal factors agree after unfolding Nat.Primes.
  erw [padicIntegralAlgebraUnitsEquiv, ContinuousMulEquiv.trans_apply,
    ContinuousMulEquiv.apply_symm_apply]
  refine (ContinuousMulEquiv.piCongrLeft_symm_apply _ (Places.equivLiesOver K p).symm u
    ⟨w.val, w.liesOver⟩).trans ?_
  -- The component type depends on the place.
  exact eq_of_heq (congr_arg_heq u (Subtype.ext (Places.val_equivLiesOver_symm _)))

/-- The inverse reads each local unit from the corresponding semilocal coordinate. -/
@[simp] theorem padicIntegralAlgebraUnitsEquiv_symm_apply (x : (PadicIntegralAlgebra K p)ˣ)
    (w : Places K p) :
    ((padicIntegralAlgebraUnitsEquiv K p).symm x w).val =
      semilocalEquiv K p x.val ⟨w.val, w.liesOver⟩ := by
  rw [← semilocalEquiv_padicIntegralAlgebraUnitsEquiv_apply, ContinuousMulEquiv.apply_symm_apply]

/-- Diagonal localisation is the algebra map on units of the ring of integers. -/
@[simp] theorem padicIntegralAlgebraUnitsEquiv_diagonal (u : (𝓞 K)ˣ) :
    padicIntegralAlgebraUnitsEquiv K p (diagonal K p u) =
      Units.map (algebraMap (𝓞 K) (PadicIntegralAlgebra K p)) u := by
  rw [← ContinuousMulEquiv.eq_symm_apply]
  funext w
  apply Units.ext
  rw [diagonal_apply, padicIntegralAlgebraUnitsEquiv_symm_apply, Units.coe_map,
    MonoidHom.coe_ofClass, semilocalEquiv_algebraMap]

end TauCeti.GlobalNumberFields.LocalUnitsAt
