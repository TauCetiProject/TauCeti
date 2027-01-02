/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.Torsion
public import TauCeti.Algebra.Category.Grp.FilteredColimits
public import TauCeti.Algebra.Category.Grp.Preadditive
public import TauCeti.CategoryTheory.ObjectProperty.KilledBy

/-!
# Exhaustion by bounded torsion

The kernels of multiplication by `n!` form an increasing sequence. An additive
functor to abelian groups preserving kernels and sequential colimits identifies
their union with the whole group exactly when every element has finite order.
Applying this to stalks detects when a sheaf is a filtered colimit of its
bounded torsion subsheaves.
-/

public noncomputable section

open CategoryTheory Limits

namespace CategoryTheory.Preadditive

universe u

variable {C : Type*} [Category* C] [Preadditive C] (X : C)

variable [∀ n : ℕ, HasKernel (n.factorial • 𝟙 X)]

/-- The sequence of subobjects killed by `n!`, ordered by inclusion. -/
@[simps obj]
abbrev factorialTorsion : ℕ ⥤ C where
  obj n := kernel (n.factorial • 𝟙 X)
  map {m n} i := kernel.lift _ (kernel.ι (m.factorial • 𝟙 X)) (by
    obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial (leOfHom i)
    rw [hk, mul_comm, mul_smul, comp_nsmul, kernel.condition, smul_zero])
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp

/-- The inclusions of the factorial torsion subobjects in the ambient object. -/
@[simps pt ι_app]
abbrev factorialTorsionCocone : Cocone (factorialTorsion X) where
  pt := X
  ι :=
    { app := fun n ↦ kernel.ι (n.factorial • 𝟙 X)
      naturality := fun _ _ _ ↦ by simp }

variable (P : C ⥤ AddCommGrpCat.{u}) [P.Additive]
  [∀ n : ℕ, PreservesLimit (parallelPair (n.factorial • 𝟙 X) 0) P]
  [HasColimit (factorialTorsion X)] [PreservesColimit (factorialTorsion X) P]

/-- After applying an additive functor preserving the defining kernels and colimit,
the union of the factorial torsion subobjects exhausts the target precisely
when the target group is torsion. -/
theorem isIso_map_factorialTorsion_desc_iff :
    IsIso (P.map (colimit.desc _ (factorialTorsionCocone X))) ↔ IsAddTorsion (P.obj X) := by
  rw [colimit.desc, ← preserves_desc_mapCocone (G := P) (c₂ := factorialTorsionCocone X)
      (t := colimit.isColimit _), ← IsColimit.nonempty_isColimit_iff_isIso_desc,
    TauCeti.AddCommGrpCat.nonempty_isColimit_iff]
  constructor
  · rintro ⟨hs, _⟩ x
    obtain ⟨n, y, rfl⟩ := hs x
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n.factorial, Nat.factorial_pos _, ?_⟩
    have hkill := ObjectProperty.isKilledBy_le_inverseImage P n.factorial _
      (isKilledBy_kernel_nsmul_id X n.factorial)
    rw [ObjectProperty.prop_inverseImage_iff, ObjectProperty.prop_isKilledBy_iff,
      AddCommGrpCat.nsmul_id_eq_zero_iff] at hkill
    rw [← map_nsmul, hkill y, map_zero]
  · intro h
    constructor
    · intro x
      obtain ⟨n, hn, hx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (h x)
      have hz : n.factorial • x = 0 := by
        obtain ⟨k, hk⟩ := Nat.dvd_factorial hn le_rfl
        rw [hk, mul_comm, mul_smul, hx, smul_zero]
      let S := ShortComplex.mk (kernel.ι (n.factorial • 𝟙 X)) _ (kernel.condition _)
      have ex := (ShortComplex.ab_exact_iff _).mp ((S.map P).exact_of_f_is_kernel
        (KernelFork.mapIsLimit _ (kernelIsKernel _) P))
      obtain ⟨y, hy⟩ := ex x (by
        have e : (P.map (n.factorial • 𝟙 X)).hom x = 0 := by
          simpa [Functor.map_nsmul, AddCommGrpCat.hom_nsmul] using hz
        exact e)
      exact ⟨n, y, hy⟩
    · intro n x hx
      have hinj := (AddCommGrpCat.mono_iff_injective (P.map (kernel.ι (n.factorial • 𝟙 X)))).1
        (mono_of_isLimit_fork (KernelFork.mapIsLimit _ (kernelIsKernel _) P))
      have hx' : x = 0 := hinj (by rw [map_zero]; exact hx)
      exact ⟨n, 𝟙 n, by rw [hx', map_zero]⟩

end CategoryTheory.Preadditive
