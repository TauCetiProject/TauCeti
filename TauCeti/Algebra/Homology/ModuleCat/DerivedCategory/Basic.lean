/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.RingTheory.Ideal.Maps
import TauCeti.Algebra.Homology.DerivedCategory.Homology.SingleShift
import TauCeti.Algebra.Module.LinearMap.SMul

/-!
# Vanishing and shifts in the derived category of modules

Over a zero ring every derived object is zero. Over any ring, maps between stalks in the
same degree vanish if a scalar annihilates the source and acts injectively on the target.
For a nonzero ring, the shift of the regular module determines its index
(`DerivedCategory.nonempty_iso_shift_singleFunctor_obj_ring_iff`).
-/

public section

open CategoryTheory Limits DerivedCategory

universe u v w

/-- Every object of the derived category over the zero ring is zero. -/
theorem DerivedCategory.isZero_of_subsingleton_ring {S : Type u} [Ring S] [Subsingleton S]
    [HasDerivedCategory.{w} (ModuleCat.{v} S)] (X : DerivedCategory (ModuleCat.{v} S)) :
    IsZero X := by
  rw [isZero_iff_forall_isZero_homologyFunctor_obj]
  intro n
  rw [ModuleCat.isZero_iff_subsingleton]
  exact Module.subsingleton S _

/-- Maps between stalks in the same degree vanish if a scalar kills the source module
and acts injectively on the target module. -/
theorem IsSMulRegular.subsingleton_hom_single_of_mem_annihilator
    {R : Type u} [Ring R] {M N : ModuleCat.{v} R} [HasDerivedCategory.{w} (ModuleCat.{v} R)]
    {r : R} (hr : IsSMulRegular M r) (hN : r ∈ Module.annihilator R N) (i : ℤ) :
    Subsingleton ((singleFunctor _ i).obj N ⟶ (singleFunctor _ i).obj M) := by
  refine ((Functor.FullyFaithful.ofFullyFaithful (singleFunctor (ModuleCat R) i)).homEquiv
    (X := N) (Y := M)).subsingleton_congr.mp (ModuleCat.homEquiv.subsingleton_congr.mpr ?_)
  -- Zero acts as r on N and as zero on M, with regular difference r.
  exact TauCeti.subsingleton_linearMap_of_smul_eq_of_isSMulRegular (z := (0 : R)) (μ := r) (ν := 0)
    (fun x ↦ (zero_smul R x).trans (Module.mem_annihilator.mp hN x).symm)
    (fun _ ↦ rfl) (by simpa only [sub_zero] using hr)

/-- For a ring `R` viewed as a module over itself in degree zero of the derived category
of `R`-modules, the shifts by `m` and `n` are isomorphic exactly when `m = n` or `R` is
the zero ring. -/
theorem DerivedCategory.nonempty_iso_shift_singleFunctor_obj_ring_iff
    (R : Type u) [Ring R]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] (m n : ℤ) :
    Nonempty (((singleFunctor (ModuleCat R) 0).obj (ModuleCat.of R R))⟦m⟧ ≅
      ((singleFunctor (ModuleCat R) 0).obj (ModuleCat.of R R))⟦n⟧) ↔
      m = n ∨ Subsingleton R :=
  (nonempty_iso_shift_singleFunctor_obj_iff (ModuleCat.of R R) 0 m n).trans
    (or_congr Iff.rfl ModuleCat.isZero_iff_subsingleton)
