/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Takeuchi.Coinsertion
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Exactness
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced

/-!
# The Takeuchi correspondence for geometrically reduced groups

For a geometrically reduced commutative Hopf algebra `H` of finite type over a field, the
Takeuchi Galois connection `TauCeti.CommHopfAlgCat.gc_kernelHopfIdeal_coinvariants` between Hopf
subalgebras and normal Hopf ideals is an order isomorphism. Geometrically, normal closed
subgroups of a geometrically reduced affine group of finite type correspond to its quotients.

The two identities behind it are the following.
* For a normal Hopf ideal `I`, the kernel Hopf ideal of the inclusion of the coinvariants
  `H^{co H/I}` is `I`: this is `TauCeti.CommHopfAlgCat.kernelHopfIdeal_coinvariantsι_eq`, and it
  is where the hypotheses on `H` are used.
* For a Hopf subalgebra `B`, the coinvariants of `H·B⁺` are `B`: this is
  `TauCeti.CommHopfAlgCat.HopfSubalgebra.coinvariants_kernelHopfIdeal`, which holds for every
  commutative Hopf algebra over a field.

Over a general field, without geometric reducedness, the first identity still holds (Takeuchi
1972, Theorem 4.3), but needs the quotient by a normal subgroup of a nonreduced group.

## Main declarations

* `TauCeti.CommHopfAlgCat.NormalHopfIdeal.kernelHopfIdeal_coinvariants`: a normal Hopf ideal is
  recovered from its Hopf subalgebra of coinvariants.
* `TauCeti.CommHopfAlgCat.HopfSubalgebra.orderIsoNormalHopfIdeal`: `B ↦ H·B⁺` as an order
  isomorphism from Hopf subalgebras onto normal Hopf ideals.

## References

* M. Takeuchi, *A correspondence between Hopf ideals and sub-Hopf algebras*, Manuscripta Math.
  **7** (1972), 251–270, Theorem 4.3.
* J. S. Milne, *Algebraic Groups* (2017), §5.c.
-/

public section

namespace TauCeti.CommHopfAlgCat

universe u v

section Quotient

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{v} k}
  [Algebra.FiniteType k H] [Algebra.IsGeometricallyReduced k H]

/-- A normal Hopf ideal is recovered from its Hopf subalgebra of coinvariants. -/
@[simp]
theorem NormalHopfIdeal.kernelHopfIdeal_coinvariants (I : NormalHopfIdeal H) :
    I.coinvariants.kernelHopfIdeal = I :=
  Subtype.ext <| by
    rw [NormalHopfIdeal.coe_kernelHopfIdeal_coinvariants, kernelHopfIdeal_coinvariantsι_eq]

end Quotient

/-! The subalgebra side `HopfSubalgebra.coinvariants_kernelHopfIdeal` is stated for Hopf algebras
in the universe of the base field. -/

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Algebra.IsGeometricallyReduced k H]

/-- **The Takeuchi correspondence, geometrically reduced case.** For a geometrically reduced
commutative Hopf algebra `H` of finite type over a field, `B ↦ H·B⁺` is an order isomorphism from
Hopf subalgebras onto normal Hopf ideals, with inverse `I ↦ H^{co H/I}`. -/
noncomputable def HopfSubalgebra.orderIsoNormalHopfIdeal :
    HopfSubalgebra H ≃o NormalHopfIdeal H :=
  Equiv.toOrderIso ⟨kernelHopfIdeal, NormalHopfIdeal.coinvariants,
      HopfSubalgebra.coinvariants_kernelHopfIdeal, NormalHopfIdeal.kernelHopfIdeal_coinvariants⟩
    gc_kernelHopfIdeal_coinvariants.monotone_l gc_kernelHopfIdeal_coinvariants.monotone_u

@[simp]
theorem HopfSubalgebra.orderIsoNormalHopfIdeal_apply (B : HopfSubalgebra H) :
    orderIsoNormalHopfIdeal B = B.kernelHopfIdeal :=
  (rfl)

@[simp]
theorem HopfSubalgebra.orderIsoNormalHopfIdeal_symm_apply (I : NormalHopfIdeal H) :
    orderIsoNormalHopfIdeal.symm I = I.coinvariants :=
  (rfl)

end TauCeti.CommHopfAlgCat
