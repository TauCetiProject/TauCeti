/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.SpinorNorm.Sign
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Reflection

/-!
# The real spinor norm of a lattice isometry

A self-isometry of an integral lattice `L` is an orthogonal transformation of the rational norm
form `L.norm` (`TauCeti.IntegralLattice.Isometry.toOrthogonalGroup`). For a nondegenerate lattice,
composing with the real spinor norm of that rational quadratic space gives the **real spinor norm**
`O(L) →* ℤˣ`. In the normalisation of Gritsenko, Hulek and Sankaran used here, the reflection in a
vector `v` has real spinor norm the sign of `-v²`. Its kernel is the subgroup they write `O⁺(L)`,
here `TauCeti.IntegralLattice.realSpinorKernel`. For a lattice of signature `(2, n)`, such as the
anti-invariant lattice `U ⊕ U(2) ⊕ E₈(-2)` of the Enriques involution of the K3 lattice, they
identify `O⁺(L)` with the isometries preserving each component of the period domain of `L`; that
geometric characterisation is not formalized here.

Accordingly the reflection in a root of norm `2` has real spinor norm `-1`, while the reflection in
a vector of norm `-2` has real spinor norm `1`.

## Main definitions and results

* `TauCeti.IntegralLattice.Isometry.realSpinorNorm`: the real spinor norm `O(L) →* ℤˣ`.
* `TauCeti.IntegralLattice.Isometry.realSpinorNorm_rootReflection` and
  `TauCeti.IntegralLattice.Isometry.realSpinorNorm_negRootReflection`: its values `-1` and `1` on
  reflections in vectors of norm `2` and `-2`.
* `TauCeti.IntegralLattice.realSpinorKernel`: its kernel `O⁺(L)`.

## References

* V. Gritsenko, K. Hulek and G. K. Sankaran, *Abelianisation of orthogonal groups and the
  fundamental group of modular varieties*, J. Algebra 322 (2009), §1.
* V. Gritsenko and K. Hulek, *Moduli of polarized Enriques surfaces*, §2.
-/

public section

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}

namespace Isometry

/-- **The real spinor norm** `O(L) →* ℤˣ` of a nondegenerate integral lattice: the real spinor
norm `CliffordAlgebra.realSpinorNorm` of the rational norm form, applied to a self-isometry. The
reflection in a vector `v` has real spinor norm the sign of `-v²`. Its kernel is the subgroup
`O⁺(L)` (`TauCeti.IntegralLattice.realSpinorKernel`). -/
noncomputable def realSpinorNorm (L : IntegralLattice V) [L.IsNondegenerate] :
    Isometry L L →* ℤˣ :=
  have := L.finiteDimensional
  (CliffordAlgebra.realSpinorNorm L.norm L.nondegenerate_norm).comp (toOrthogonalGroup L)

theorem realSpinorNorm_apply [L.IsNondegenerate] (g : Isometry L L) :
    have := L.finiteDimensional
    realSpinorNorm L g =
      CliffordAlgebra.realSpinorNorm L.norm L.nondegenerate_norm (toOrthogonalGroup L g) :=
  (rfl)

/-- The reflection in a root of norm `2` has real spinor norm `-1`: it does not lie in `O⁺(L)`. -/
@[simp]
theorem realSpinorNorm_rootReflection [L.IsNondegenerate] (x : L) (hx : L.integralNorm x = 2) :
    realSpinorNorm L (rootReflection x hx) = -1 := by
  have := L.finiteDimensional
  have hxx : L.norm x = 2 := by rw [← L.integralNorm_cast, hx, Int.cast_ofNat]
  let := invertibleOfNonzero (hxx ▸ two_ne_zero : L.norm x ≠ 0)
  rw [realSpinorNorm_apply, toOrthogonalGroup_rootReflection,
    CliffordAlgebra.realSpinorNorm_reflectionOrthogonal_eq_neg_one_iff, hxx]
  exact two_pos

/-- The reflection in a vector of norm `-2` has real spinor norm `1`: it lies in `O⁺(L)`. -/
@[simp]
theorem realSpinorNorm_negRootReflection [L.IsNondegenerate] (x : L)
    (hx : L.integralNorm x = -2) :
    realSpinorNorm L (negRootReflection x hx) = 1 := by
  have := L.finiteDimensional
  have hxx : L.norm x = -2 := by rw [← L.integralNorm_cast, hx, Int.cast_neg, Int.cast_ofNat]
  let := invertibleOfNonzero (hxx ▸ neg_ne_zero.mpr two_ne_zero : L.norm x ≠ 0)
  rw [realSpinorNorm_apply, toOrthogonalGroup_negRootReflection,
    CliffordAlgebra.realSpinorNorm_reflectionOrthogonal_eq_one_iff, hxx]
  exact neg_neg_of_pos two_pos

end Isometry

/-- The **real spinor kernel** `O⁺(L)` of a nondegenerate integral lattice: the self-isometries of
real spinor norm `1`. -/
noncomputable def realSpinorKernel (L : IntegralLattice V) [L.IsNondegenerate] :
    Subgroup (Isometry L L) :=
  (Isometry.realSpinorNorm L).ker

@[simp]
theorem mem_realSpinorKernel_iff [L.IsNondegenerate] {g : Isometry L L} :
    g ∈ realSpinorKernel L ↔ Isometry.realSpinorNorm L g = 1 :=
  MonoidHom.mem_ker

instance [L.IsNondegenerate] : (realSpinorKernel L).Normal :=
  MonoidHom.normal_ker _

end TauCeti.IntegralLattice
