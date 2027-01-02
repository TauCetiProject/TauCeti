/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Lattice.Full
public import Mathlib.RingTheory.Localization.Defs
import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Localization.Module
import TauCeti.LinearAlgebra.Pi

/-!
# Full lattices over a localization

Let `A` be a localization of a commutative ring `R`, such as `ℤ[1/p]` over `ℤ`. An `R`-linearly
independent family in an `A`-module is `A`-linearly independent, so a finitely generated
`R`-submodule spanning an `A`-module is a full lattice. Hence the following operations preserve full
lattices:

* the image under a surjective `A`-linear map (`Submodule.isFullLattice_map_of_isLocalization`);
* finite products (`Submodule.IsFullLattice.pi_of_isLocalization`), and the product of two full
  lattices (`Submodule.IsFullLattice.prod_of_isLocalization`);
* the intersection of two full lattices, when it is finitely generated
  (`Submodule.IsFullLattice.inf_of_fg_of_isLocalization`).

The cases of the total ring of fractions are `Submodule.isFullLattice_map`,
`Submodule.IsFullLattice.pi`, `Submodule.IsFullLattice.prod` and
`Submodule.IsFullLattice.inf_of_fg`.
Preimages under injective maps are treated in `Submodule.isFullLattice_comap_of_isLocalization`.
-/

public section

namespace Submodule

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- A surjective linear map over a localization sends a full lattice to a full lattice. -/
theorem isFullLattice_map_of_isLocalization {V W : Type*} [AddCommGroup V] [Module R V]
    [Module A V] [IsScalarTower R A V] [AddCommGroup W] [Module R W] [Module A W]
    [IsScalarTower R A W] (L : Submodule R V) [L.IsFullLattice A] (S : Submonoid R)
    [IsLocalization S A] (f : V →ₗ[A] W) (hf : Function.Surjective f) :
    (L.map (f.restrictScalars R)).IsFullLattice A where
  fg := (IsLattice.fg A L).map (f.restrictScalars R)
  linearIndepOn _ _ h := h.localization A S
  span_eq_top := by
    simp [map_coe, span_image, IsFullLattice.span_eq_top, LinearMap.range_eq_top.mpr hf]

/-- Over a localization, the families all of whose values lie in full lattices form a full lattice
of the product. -/
theorem IsFullLattice.pi_of_isLocalization {ι : Type*} [Finite ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] [∀ i, Module A (V i)]
    [∀ i, IsScalarTower R A (V i)] (M : ∀ i, Submodule R (V i)) [∀ i, (M i).IsFullLattice A]
    (S : Submonoid R) [IsLocalization S A] : (Submodule.pi Set.univ M).IsFullLattice A where
  fg := fg_pi fun i ↦ IsLattice.fg A (M i)
  linearIndepOn _ _ h := h.localization A S
  span_eq_top := span_pi_eq_top fun _ ↦ IsFullLattice.span_eq_top

/-- Over a localization, the product of two full lattices is a full lattice of the product. -/
theorem IsFullLattice.prod_of_isLocalization {V W : Type*} [AddCommGroup V] [Module R V]
    [Module A V] [IsScalarTower R A V] [AddCommGroup W] [Module R W] [Module A W]
    [IsScalarTower R A W] (M : Submodule R V) (N : Submodule R W) [M.IsFullLattice A]
    [N.IsFullLattice A] (S : Submonoid R) [IsLocalization S A] : (M.prod N).IsFullLattice A where
  fg := (IsLattice.fg A M).prod (IsLattice.fg A N)
  linearIndepOn _ _ h := h.localization A S
  span_eq_top := by
    rw [prod_coe, span_prod_eq (R := A) M.zero_mem N.zero_mem, IsFullLattice.span_eq_top,
      IsFullLattice.span_eq_top, prod_top]

/-- Over a localization, the intersection of two full lattices is a full lattice as soon as it is
finitely generated. -/
theorem IsFullLattice.inf_of_fg_of_isLocalization {V : Type*} [AddCommGroup V] [Module R V]
    [Module A V] [IsScalarTower R A V] (L M : Submodule R V) [L.IsFullLattice A]
    [M.IsFullLattice A] (S : Submonoid R) [IsLocalization S A] (h : (L ⊓ M).FG) :
    (L ⊓ M).IsFullLattice A where
  toIsLattice := .mono_of_fg A inf_le_left h
  span_eq_top := by
    have := isLocalizedModule_id S V A
    have hspan (N : Submodule R V) : N.localized' A S LinearMap.id = span A N := by
      simp [localized'_eq_span]
    rw [← hspan, localized'_inf, hspan, hspan, IsFullLattice.span_eq_top,
      IsFullLattice.span_eq_top, inf_top_eq]

end Submodule
