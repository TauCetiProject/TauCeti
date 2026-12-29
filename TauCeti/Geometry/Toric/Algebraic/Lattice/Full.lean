/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice
public import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic

/-!
# Integral lattices and full lattices

An integral lattice `i : N →+ V` exhibits a real vector space `V` as the scalar extension of a
finite free `ℤ`-module `N`. Its range is a full `ℤ`-lattice in `V` over `ℝ`, in Mathlib's
sense `Submodule.IsFullLattice`, so every result stated for full lattices applies to the
integral lattices of toric geometry. Conversely, the inclusion of a full `ℤ`-lattice in a real
vector space is an integral lattice.

The two notions differ in their hypotheses: an integral lattice is a map from a finite free
`ℤ`-module that exhibits the target as its scalar extension from `ℤ` to `ℝ`. Its injectivity and
full real span are consequences of this base-change condition, which is essential: the additive
map `ℤ² → ℝ`, `(a, b) ↦ a + b * √2`, has a finite free source, is injective and has full real
span, yet it is neither an integral lattice nor is its range a full lattice. A full lattice is a
finitely generated submodule whose `ℤ`-linear independence is real-linear independence and whose
real span is everything.

## Main statements

* `TauCeti.Toric.isFullLattice_range_of_isIntegralLattice`: the range of an integral lattice is a
  full lattice in the ambient real vector space.
* `Submodule.isIntegralLattice_subtype_of_isFullLattice`: conversely, the inclusion of a full
  lattice is an integral lattice.

## References

* D. Cox, J. Little and H. Schenck, *Toric Varieties*, §1.2.
-/

public section

open TauCeti.Toric

namespace TauCeti.Toric

/-- **The range of an integral lattice is a full lattice.** If `i : N →+ V` exhibits `V` as the
real scalar extension of a finite free `ℤ`-module `N`, then its range is a full `ℤ`-lattice in
`V` over `ℝ`. -/
theorem isFullLattice_range_of_isIntegralLattice {N V : Type*} [AddCommGroup N]
    [AddCommGroup V] [Module ℝ V] {i : N →+ V} (h : IsIntegralLattice i) :
    (LinearMap.range i.toIntLinearMap).IsFullLattice ℝ := by
  let _ := h.free
  let _ := h.finite
  let b := Module.Free.chooseBasis ℤ N
  rw [h.range_eq_span b]
  exact Submodule.IsFullLattice.span_range_basis ℝ (h.isBaseChange.basis b)

/-- **The inclusion of a full lattice is an integral lattice.** A full `ℤ`-lattice `L` in a real
vector space `E` is a free and finitely generated `ℤ`-module, and its inclusion exhibits `E` as
the real scalar extension of `L`. -/
theorem _root_.Submodule.isIntegralLattice_subtype_of_isFullLattice {E : Type*}
    [AddCommGroup E] [Module ℝ E] (L : Submodule ℤ E) [L.IsFullLattice ℝ] :
    IsIntegralLattice L.subtype.toAddMonoidHom := by
  let _ := Submodule.IsLattice.free (K := ℝ) L
  let _ := Submodule.IsLattice.finite (A := ℝ) L
  exact ⟨inferInstance, inferInstance, Submodule.isBaseChange_subtype L⟩

end TauCeti.Toric
