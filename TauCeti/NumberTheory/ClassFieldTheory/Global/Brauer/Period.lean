/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.CentralSimple.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.SumFormula

/-!
# The period of a global Brauer class and its local invariants

Let `K` be a number field. By the Hasse principle (`brLocalization_injective`), a Brauer class of
`K` is determined by its local invariants, and these are additive. So an integer kills a Brauer
class exactly when it kills each of its local invariants
(`nsmul_eq_zero_iff_forall_finiteInvAt_infiniteInvAt`), and the **period** of the class, its order
in the Brauer group, is the least common multiple of the orders of its local invariants
(`addOrderOf_eq_lcm_finiteInvAt_infiniteInvAt`). Only finitely many places contribute: the finite
places of the ramification set `brauerSupport K x`, and the infinite places. The order of an
element `q` of `ℚ/ℤ` is the denominator of `q` (Mathlib's `AddCircle.addOrderOf_coe_rat`), so the
period is the least common multiple of the denominators of the local invariants.

Read through `brauerGroupEquivBr`, the same holds for the order of the class of a central simple
algebra (`TauCeti.BrauerGroup.orderOf_eq_lcm_finiteInvAt_infiniteInvAt`). Combined with
`TauCeti.BrauerGroup.orderOf_mk_dvd_index`, the least common multiple of the orders of the local
invariants of a central simple algebra over a number field divides its index.

## Main results

* `TauCeti.ClassFieldTheory.nsmul_eq_zero_iff_forall_finiteInvAt_infiniteInvAt`: `n • x = 0`
  exactly when `n` kills every local invariant of `x`.
* `TauCeti.ClassFieldTheory.br_ext_of_invAt`: two classes with the same invariants at the finite and
  the real places are equal.
* `TauCeti.ClassFieldTheory.addOrderOf_eq_lcm_finiteInvAt_infiniteInvAt`: the order of a global
  Brauer class is the least common multiple of the orders of its local invariants.
* `TauCeti.BrauerGroup.orderOf_eq_lcm_finiteInvAt_infiniteInvAt`: the same for the Brauer group of
  central simple algebras.

## References

* B. Poonen, *Rational Points on Varieties*, Theorem 1.5.36.
* J. S. Milne, *Class Field Theory*, Chapter VIII, §4.
-/

public section

noncomputable section

open IsDedekindDomain NumberField

namespace TauCeti.ClassFieldTheory

variable (K : Type) [Field K] [NumberField K]

/-- **An integer kills a global Brauer class exactly when it kills every local invariant**: the
local invariants are additive, and by the Hasse principle a class with vanishing local invariants
vanishes. -/
theorem nsmul_eq_zero_iff_forall_finiteInvAt_infiniteInvAt (n : ℕ) (x : Br K) :
    n • x = 0 ↔
      (∀ v : HeightOneSpectrum (𝓞 K), n • finiteInvAt K v x = 0) ∧
        ∀ w : InfinitePlace K, n • infiniteInvAt K w x = 0 := by
  simp only [← map_nsmul, finiteInvAt_eq_zero_iff, infiniteInvAt_eq_zero_iff]
  rw [← map_eq_zero_iff _ (brLocalization_injective K), Prod.ext_iff, DFinsupp.ext_iff, funext_iff]
  simp

variable {K} in
/-- **A global Brauer class is determined by its invariants at the finite and the real places.** -/
theorem br_ext_of_invAt {x y : Br K}
    (hfin : ∀ v : HeightOneSpectrum (𝓞 K), finiteInvAt K v x = finiteInvAt K v y)
    (hreal : ∀ w : InfinitePlace K, w.IsReal → infiniteInvAt K w x = infiniteInvAt K w y) :
    x = y := by
  rw [← sub_eq_zero, ← one_nsmul (x - y), nsmul_eq_zero_iff_forall_finiteInvAt_infiniteInvAt]
  refine ⟨fun v ↦ by simp [hfin], fun w ↦ ?_⟩
  rcases w.isReal_or_isComplex with hw | hw
  · simp [hreal w hw]
  · rw [infiniteInvAt_eq_zero_of_isComplex K w hw, nsmul_zero]

/-- **The period of a global Brauer class is the least common multiple of the orders of its local
invariants**, at the finite places of its ramification set and at the infinite places. -/
theorem addOrderOf_eq_lcm_finiteInvAt_infiniteInvAt (x : Br K) :
    addOrderOf x =
      ((brauerSupport K x).lcm fun v ↦ addOrderOf (finiteInvAt K v x)).lcm
        (Finset.univ.lcm fun w ↦ addOrderOf (infiniteInvAt K w x)) := by
  refine Nat.dvd_antisymm (addOrderOf_dvd_of_nsmul_eq_zero
    ((nsmul_eq_zero_iff_forall_finiteInvAt_infiniteInvAt K _ x).2 ⟨fun v ↦ ?_, fun w ↦ ?_⟩))
    (Nat.lcm_dvd (Finset.lcm_dvd fun v _ ↦ addOrderOf_map_dvd _ x)
      (Finset.lcm_dvd fun w _ ↦ addOrderOf_map_dvd _ x))
  · by_cases hv : v ∈ brauerSupport K x
    · exact addOrderOf_dvd_iff_nsmul_eq_zero.1
        ((Finset.dvd_lcm hv).trans (Nat.dvd_lcm_left _ _))
    · rw [finiteInvAt_eq_zero_of_notMem_brauerSupport K hv, nsmul_zero]
  · exact addOrderOf_dvd_iff_nsmul_eq_zero.1
      ((Finset.dvd_lcm (Finset.mem_univ w)).trans (Nat.dvd_lcm_right _ _))

end TauCeti.ClassFieldTheory

namespace TauCeti.BrauerGroup

open ClassFieldTheory

variable {K : Type} [Field K] [NumberField K]

/-- **The period of a Brauer class of a number field is the least common multiple of the orders
of its local invariants**, read on the Brauer group of central simple algebras. -/
theorem orderOf_eq_lcm_finiteInvAt_infiniteInvAt (x : BrauerGroup K) :
    orderOf x =
      ((brauerSupport K (brauerGroupEquivBr K (.ofMul x))).lcm fun v ↦
          addOrderOf (finiteInvAt K v (brauerGroupEquivBr K (.ofMul x)))).lcm
        (Finset.univ.lcm fun w ↦
          addOrderOf (infiniteInvAt K w (brauerGroupEquivBr K (.ofMul x)))) := by
  rw [← addOrderOf_eq_lcm_finiteInvAt_infiniteInvAt, ← addOrderOf_ofMul_eq_orderOf,
    AddEquiv.addOrderOf_eq]

end TauCeti.BrauerGroup
