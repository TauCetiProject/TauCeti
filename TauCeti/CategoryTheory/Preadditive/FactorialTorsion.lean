/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.Torsion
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

/-- The kernel of multiplication by a natural number is killed by that number. -/
lemma isKilledBy_kernel_nsmul_id (n : ℕ) [HasKernel (n • 𝟙 X)] :
    ObjectProperty.isKilledBy C n (kernel (n • 𝟙 X)) := by
  rw [ObjectProperty.prop_isKilledBy_iff, ← cancel_mono (kernel.ι (n • 𝟙 X))]
  simpa [nsmul_comp, comp_nsmul] using kernel.condition (n • 𝟙 X)

variable [HasKernels C]

/-- The sequence of subobjects killed by `n!`, ordered by inclusion. -/
abbrev factorialTorsion : ℕ ⥤ C where
  obj n := kernel (n.factorial • 𝟙 X)
  map {m n} i := kernel.lift _ (kernel.ι (m.factorial • 𝟙 X)) (by
    obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial (leOfHom i)
    rw [hk, mul_comm, mul_smul, comp_nsmul, kernel.condition, smul_zero])
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp

/-- The inclusions of the factorial torsion subobjects in the ambient object. -/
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
  let d : P.obj (colimit (factorialTorsion X)) ⟶ P.obj X :=
    P.map (colimit.desc _ (factorialTorsionCocone X))
  let i (n : ℕ) := P.map (colimit.ι (factorialTorsion X) n)
  have fac (n : ℕ) : i n ≫ d = P.map (kernel.ι (n.factorial • 𝟙 X)) := by
    exact (P.map_comp _ _).symm.trans
      (congrArg P.map (colimit.ι_desc (factorialTorsionCocone X) n))
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{u}) :=
    preservesFilteredColimitsOfSize_of_univLE.{u, u, 0, 0} _
  have rep (x : P.obj (colimit (factorialTorsion X))) : ∃ n y, i n y = x :=
    Concrete.isColimit_exists_rep _ (isColimitOfPreserves P (colimit.isColimit _)) x
  have : Mono d := by
    apply (AddCommGrpCat.mono_iff_injective d).2
    refine (injective_iff_map_eq_zero d.hom).2 fun x hx ↦ ?_
    obtain ⟨n, y, rfl⟩ := rep x
    have hinj := (AddCommGrpCat.mono_iff_injective (i n ≫ d)).1 (by
      rw [fac]
      exact mono_of_isLimit_fork (KernelFork.mapIsLimit _ (kernelIsKernel _) P))
    have hy : y = 0 := hinj (by rw [map_zero]; exact hx)
    rw [hy, map_zero]
  constructor
  · intro h x
    have : IsIso d := h
    obtain ⟨z, rfl⟩ := (AddCommGrpCat.epi_iff_surjective d).1 inferInstance x
    obtain ⟨n, y, rfl⟩ := rep z
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n.factorial, Nat.factorial_pos _, ?_⟩
    have hkill := ObjectProperty.isKilledBy_le_inverseImage P n.factorial _
      (isKilledBy_kernel_nsmul_id X n.factorial)
    rw [ObjectProperty.prop_inverseImage_iff, ObjectProperty.prop_isKilledBy_iff,
      AddCommGrpCat.nsmul_id_eq_zero_iff] at hkill
    rw [← map_nsmul, ← map_nsmul, hkill y, map_zero, map_zero]
  · intro h
    have : Epi d := by
      apply (AddCommGrpCat.epi_iff_surjective d).2
      intro x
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
      exact ⟨i n y, (congrArg (fun f ↦ f.hom y) (fac n)).trans hy⟩
    exact isIso_of_mono_of_epi d

end CategoryTheory.Preadditive
