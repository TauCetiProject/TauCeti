/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Even
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# The even part of an exterior algebra

Let `M` be a module over a commutative ring `R`. The even part of the exterior algebra `⋀ M`, the
subalgebra `CliffordAlgebra.even 0` spanned by the products of an even number of vectors, is
central in `⋀ M`, since elements of even exterior degree are central
(`TauCeti.ExteriorAlgebra.mem_center_of_mem_of_even`). It is therefore a commutative ring. As an
additive subgroup of `⋀ M`, it has no `ℤ`-torsion when `⋀ M` has none.

## Main definitions

* `TauCeti.ExteriorAlgebra.instCommRingEven`: the even part of the exterior algebra as a
  commutative ring.
* `TauCeti.ExteriorAlgebra.instHasUniqueDivEven`: the even part of the exterior algebra has no
  `ℤ`-torsion when `⋀ M` has none.

## Main results

* `TauCeti.ExteriorAlgebra.even_le_center`: the even part of `⋀ M` is central.
* `TauCeti.ExteriorAlgebra.exteriorPower_le_even`: the exterior powers of even degree lie in the
  even part.
-/

public section

open ExteriorAlgebra

namespace TauCeti.ExteriorAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **The even part of an exterior algebra is central.** A product of an even number of vectors
commutes with every element of `⋀ M`. -/
theorem even_le_center :
    CliffordAlgebra.even (0 : QuadraticForm R M) ≤ Subalgebra.center R (ExteriorAlgebra R M) := by
  intro x hx
  induction x, (hx : x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) 0) using
    CliffordAlgebra.even_induction with
  | algebraMap r => exact Subalgebra.algebraMap_mem _ r
  | add x y _ _ hx hy => exact add_mem hx hy
  | ι_mul_ι_mul m₁ m₂ x _ hx =>
    exact mul_mem (mem_center_of_mem_of_even (ι_mul_ι_mem_exteriorPower_two m₁ m₂) even_two) hx

/-- The exterior powers of even degree lie in the even part of the exterior algebra. -/
theorem exteriorPower_le_even {k : ℕ} (hk : Even k) :
    ⋀[R]^k M ≤ Subalgebra.toSubmodule (CliffordAlgebra.even (0 : QuadraticForm R M)) := by
  rw [CliffordAlgebra.even_toSubmodule]
  exact le_iSup (fun j : {k : ℕ // (k : ZMod 2) = 0} ↦
    LinearMap.range (CliffordAlgebra.ι (0 : QuadraticForm R M)) ^ (j : ℕ))
    ⟨k, (ZMod.natCast_eq_zero_iff_even).2 hk⟩

/-- The even part of an exterior algebra is a commutative ring, since it is central
(`TauCeti.ExteriorAlgebra.even_le_center`). -/
instance instCommRingEven : CommRing (CliffordAlgebra.even (0 : QuadraticForm R M)) where
  __ := (inferInstance : Ring (CliffordAlgebra.even (0 : QuadraticForm R M)))
  mul_comm x y := Subtype.ext <|
    (Subalgebra.mem_center_iff.1 (even_le_center x.property) (y : ExteriorAlgebra R M)).symm

/-- The even part of an exterior algebra has no `ℤ`-torsion when the exterior algebra has none. -/
instance instHasUniqueDivEven [HasUniqueDiv (ExteriorAlgebra R M)] :
    HasUniqueDiv (CliffordAlgebra.even (0 : QuadraticForm R M)) :=
  Function.Injective.hasUniqueDiv (CliffordAlgebra.even (0 : QuadraticForm R M)).val.toAddMonoidHom
    Subtype.val_injective

end TauCeti.ExteriorAlgebra
