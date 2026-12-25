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

For a number field `K` and prime `p`, `PrimesDividingNat.equivLiesOver` identifies prime divisors
of `(p)` with the primes above `p` in the semilocal decomposition.
Under `PadicIntegralAlgebra.unitsSemilocalEquiv`, this gives a topological
isomorphism `padicIntegralAlgebraUnitsEquiv` from the local units to the units of
`ℤ_[p] ⊗[ℤ] 𝓞 K`. The diagonal map on global units corresponds to the algebra map on units.

Adapted from the Tau Ceti contributors' formalization of local units in
[Tau Ceti #65190](https://github.com/TauCetiProject/TauCeti/pull/65190).
-/

public noncomputable section

open IsDedekindDomain NumberField
open TauCeti.NumberField TauCeti.NumberField.PadicIntegralAlgebra

namespace TauCeti.GlobalNumberFields.LocalUnitsAt

variable {K : Type*} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

variable (K p) in
/-- Assemble the local units above `p` into a unit of the integral `p`-adic algebra. -/
def padicIntegralAlgebraUnitsEquiv :
    LocalUnitsAt (𝓞 K) K p ≃ₜ* (PadicIntegralAlgebra K p)ˣ :=
  (ContinuousMulEquiv.piCongrLeft (fun w ↦ ((Subtype.val w).adicCompletionIntegers K)ˣ)
    (PrimesDividingNat.equivLiesOver (𝓞 K) p)).trans
    (unitsSemilocalEquiv K p).symm

/-- The inverse reads each local unit from the corresponding semilocal coordinate. -/
@[simp] theorem padicIntegralAlgebraUnitsEquiv_symm_apply (x : (PadicIntegralAlgebra K p)ˣ)
    (w : PrimesDividingNat (𝓞 K) p) :
    ((padicIntegralAlgebraUnitsEquiv K p).symm x w).val =
      semilocalEquiv K p x.val ⟨w.val, w.liesOver⟩ := by
  rw [← val_unitsSemilocalEquiv_apply]
  -- By definition the inverse of the composite is the semilocal equivalence followed by the inverse
  -- of the reindexing, and `equivLiesOver` sends `w` to `⟨w.val, w.liesOver⟩`. The type of a
  -- coordinate depends on its index, so rewriting with `symm_trans_apply` or
  -- `equivLiesOver_apply` gives an ill-typed goal.
  exact congrArg Units.val (ContinuousMulEquiv.piCongrLeft_symm_apply _
    (PrimesDividingNat.equivLiesOver (𝓞 K) p) (unitsSemilocalEquiv K p x) w)

/-- The semilocal coordinate at a prime divisor is the original local unit. -/
@[simp] theorem semilocalEquiv_padicIntegralAlgebraUnitsEquiv_apply (u : LocalUnitsAt (𝓞 K) K p)
    (w : PrimesDividingNat (𝓞 K) p) :
    semilocalEquiv K p (padicIntegralAlgebraUnitsEquiv K p u).val ⟨w.val, w.liesOver⟩ =
      (u w).val := by
  rw [← padicIntegralAlgebraUnitsEquiv_symm_apply, ContinuousMulEquiv.symm_apply_apply]

/-- Diagonal localisation is the algebra map on units of the ring of integers. -/
@[simp] theorem padicIntegralAlgebraUnitsEquiv_diagonal (u : (𝓞 K)ˣ) :
    padicIntegralAlgebraUnitsEquiv K p (diagonal (𝓞 K) K p u) =
      Units.map (algebraMap (𝓞 K) (PadicIntegralAlgebra K p)) u := by
  rw [← ContinuousMulEquiv.eq_symm_apply]
  funext w
  exact Units.ext (by simp)

end TauCeti.GlobalNumberFields.LocalUnitsAt
