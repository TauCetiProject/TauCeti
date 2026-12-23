/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.KFlat.Basic
public import TauCeti.RingTheory.VonNeumannRegular
public import Mathlib.CategoryTheory.Localization.Monoidal.Basic
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.Algebra.Homology.CyclesComplex
import TauCeti.Algebra.Homology.Monoidal.KFlat.Tensor
import TauCeti.RingTheory.GlobalDimension.Weak
import Mathlib.RingTheory.Flat.CategoryTheory

/-!
# K-flat complexes over a field

Every cochain complex of vector spaces over a field is K-flat, with no boundedness condition, so
the quasi-isomorphisms between complexes of vector spaces are stable under tensoring with an
arbitrary complex on either side. In other words they form a monoidal class of morphisms, which is
the hypothesis under which Mathlib's `CategoryTheory.LocalizedMonoidal` puts a monoidal structure
on a localization, here the derived category. No resolutions are needed to compute the derived
tensor product in this case.

The only property of a field that matters is that all its modules are flat. The results are
therefore stated over a commutative von Neumann regular ring; fields, semisimple commutative rings
and Boolean rings are examples. Over a general commutative ring an unbounded complex of flat
modules need not be K-flat, and a module in a single degree need not be either: see
`TauCeti.Examples.Algebra.Homology.UnboundedFlat`.

## Main results

* `CochainComplex.isKFlat_of_isVonNeumannRegularRing`: every cochain complex of modules over a
  commutative von Neumann regular ring is K-flat.
* `CochainComplex.isMonoidal_quasiIso_of_isVonNeumannRegularRing`: over such a ring, the
  quasi-isomorphisms of cochain complexes of modules are a monoidal class of morphisms.

## References

* N. Spaltenstein, *Resolutions of unbounded complexes*, Compositio Math. 65 (1988), 121–154.
* [Stacks Project, Tag 06XZ](https://stacks.math.columbia.edu/tag/06XZ), K-flat complexes.
-/

public section

open CategoryTheory HomologicalComplex

namespace CochainComplex

universe u

variable {R : Type u} [CommRing R] [TauCeti.IsVonNeumannRegularRing R]

/-- Every cochain complex of modules over a commutative von Neumann regular ring, for instance over
a field, is K-flat. No boundedness is required. -/
instance (priority := 100) isKFlat_of_isVonNeumannRegularRing
    (K : CochainComplex (ModuleCat.{u} R) ℤ) : K.IsKFlat := by
  have (M : ModuleCat.{u} R) : Module.Flat R M :=
    TauCeti.Module.balancedFlat_iff_flat.1 inferInstance
  -- `K` is an extension of `K / Z(K)` by the cycles `Z(K)`. Both have zero differentials, and the
  -- extension stays exact after tensoring with any `A` because the terms of `A` are flat.
  have h₁ : IsKFlat K.cyclesComplexShortComplex.X₁ :=
    isKFlat_of_d_eq_zero _ K.cyclesComplexShortComplex_X₁_d
  have h₃ : IsKFlat K.cyclesComplexShortComplex.X₃ :=
    isKFlat_of_d_eq_zero _ K.cyclesComplexShortComplex_X₃_d
  have h₂ : IsKFlat K.cyclesComplexShortComplex.X₂ := ⟨fun A hA ↦
    (shortExact_tensorRightShortComplex_of_preservesFiniteLimits A
      K.cyclesComplexShortComplex_shortExact).acyclic_X₂ (h₁.acyclic_tensor A hA)
        (h₃.acyclic_tensor A hA)⟩
  rwa [cyclesComplexShortComplex_X₂] at h₂

/-- Over a commutative von Neumann regular ring, for instance over a field, the quasi-isomorphisms
of cochain complexes of modules are a monoidal class of morphisms: the tensor product of a
quasi-isomorphism with any complex, on either side, is a quasi-isomorphism. -/
instance isMonoidal_quasiIso_of_isVonNeumannRegularRing :
    MorphismProperty.IsMonoidal (quasiIso (ModuleCat.{u} R) (.up ℤ)) where
  whiskerLeft K _ _ f hf := by
    rw [mem_quasiIso_iff] at hf ⊢
    exact quasiIso_whiskerLeft K f
  whiskerRight f hf K := by
    rw [mem_quasiIso_iff] at hf ⊢
    exact quasiIso_whiskerRight K f

end CochainComplex
