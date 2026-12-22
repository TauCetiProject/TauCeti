/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.CoefficientReflection
public import TauCeti.LinearAlgebra.RootSystem.Component.Base

/-!
# Simple-root coefficients and irreducible components

For a base `b` of a finite root system over a field of characteristic zero, the simple-root
coefficients of a root of an irreducible component `C` in the component base `b.componentBase C`
are its coefficients in `b`, and its coefficients at the simple roots outside `C` vanish.

## Main results

* `RootPairing.Base.rootCoefficients_componentBase`: coefficients in the component base are the
  coefficients in `b`.
* `RootPairing.Base.rootCoefficients_eq_zero_of_componentOf_ne`: a root has zero coefficient at
  every simple root of a different irreducible component.
-/

public section

namespace RootPairing.Base

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {P : RootPairing ι K M N} [Finite ι] [P.IsRootSystem]
  (b : P.Base)

private lemma root_eq_sum_componentBase (C : P.Component) (r : C.supp) :
    P.root (r : ι) = ∑ j : (b.componentBase C).support,
      (b.componentBase C).rootCoefficients r j • P.root (j : ι) := by
  have h := congrArg Subtype.val ((b.componentBase C).sum_rootCoefficients_smul_root r)
  rw [Submodule.coe_sum] at h
  simpa only [Submodule.coe_smul_of_tower, P.coe_componentPairing_root] using h.symm

/-- Simple-root coefficients in a component base agree with those in the ambient base. -/
theorem rootCoefficients_componentBase (C : P.Component) (r : C.supp)
    (j : (b.componentBase C).support) :
    (b.componentBase C).rootCoefficients r j =
      b.rootCoefficients (r : ι) ⟨j.val.val, (b.mem_support_componentBase C).mp j.property⟩ :=
  (b.rootCoefficients_apply_of_injective (e := fun k : (b.componentBase C).support ↦ (k : ι))
    (Subtype.val_injective.comp Subtype.val_injective)
    (fun k ↦ (b.mem_support_componentBase C).mp k.property)
    (b.root_eq_sum_componentBase C r) j).symm

/-- A root has zero coefficient at every simple root in a different irreducible component. -/
theorem rootCoefficients_eq_zero_of_componentOf_ne {r : ι} {j : b.support}
    (h : P.componentOf r ≠ P.componentOf (j : ι)) :
    b.rootCoefficients r j = 0 := by
  let C := P.componentOf r
  have hj : (j : ι) ∉ C.supp := fun hj' ↦
    h ((SimpleGraph.ConnectedComponent.mem_supp_iff C (j : ι)).mp hj').symm
  rw [b.rootCoefficients_eq_extend_of_injective (e := fun k : (b.componentBase C).support ↦ (k : ι))
    (Subtype.val_injective.comp Subtype.val_injective)
    (fun k ↦ (b.mem_support_componentBase C).mp k.property)
    (b.root_eq_sum_componentBase C ⟨r, rfl⟩)]
  exact Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ ↦ hj (hk ▸ k.val.property))

end RootPairing.Base
