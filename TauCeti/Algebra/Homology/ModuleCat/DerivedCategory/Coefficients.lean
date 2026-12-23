/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import TauCeti.Algebra.Category.ModuleCat.ZModCoefficientSequence
import TauCeti.Algebra.Regular.NatCast

/-!
# Cyclic coefficients in derived categories

Let `F` be a triangulated functor out of `D(ℤ)` with `F(ℤ[0]) ≅ Y`. If a positive
integer `n` annihilates `Y`, the image under `F` of the multiplication-by-`n` triangle
has zero first map. The rotated image triangle therefore splits, giving
`F(ℤ/n[0]) ≅ Y ⊞ Y⟦1⟧`.

The splitting holds in any module universe, using universe lifts of ℤ and ℤ/n.
For small modules, `CategoryTheory.Functor.nonempty_iso_map_single_zmod_of_small`
gives the same splitting directly for ℤ and ℤ/n.
Multiplication by `n` kills the cyclic stalk, and all maps from it to a stalk in the
same degree vanish when multiplication by `n` is injective on the target module.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory

universe u w

namespace CategoryTheory.Functor

variable [HasDerivedCategory.{w} (ModuleCat.{u} ℤ)]
  {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- If a triangulated functor `F` sends the free generator to `Y` and a positive integer
`n` annihilates `Y`, then `F(ℤ/n[0]) ≅ Y ⊞ Y⟦1⟧`. -/
theorem nonempty_iso_map_single_zmod (F : DerivedCategory (ModuleCat.{u} ℤ) ⥤ D)
    [F.CommShift ℤ] [F.IsTriangulated] (n : ℕ) [NeZero n] {Y : D}
    (e : F.obj ((singleFunctor _ 0).obj (ModuleCat.of ℤ (ULift.{u} ℤ))) ≅ Y)
    (h : (n : ℤ) • 𝟙 Y = 0) :
    Nonempty (F.obj ((singleFunctor _ 0).obj (ModuleCat.of ℤ (ULift.{u} (ZMod n)))) ≅
      Y ⊞ Y⟦(1 : ℤ)⟧) := by
  let T := F.mapTriangle.obj (TauCeti.zmodCoefficientSequence_shortExact.{u} n).singleTriangle
  have ht : T ∈ distTriang D := F.map_distinguished _
    (TauCeti.zmodCoefficientSequence_shortExact n).singleTriangle_distinguished
  have hz : T.mor₁ = 0 := by
    apply (cancel_mono e.hom).mp
    simp only [T, mapTriangle_obj, ShortComplex.ShortExact.singleTriangle_mor₁,
      TauCeti.zmodCoefficientSequence_f, zero_comp]
    simpa using congrArg (e.hom ≫ ·) h
  obtain ⟨i, _, _⟩ := exists_iso_binaryBiproduct_of_distTriang T.rotate
    (rot_of_distTriang _ ht) (by simp [hz])
  exact ⟨i ≪≫ biprod.mapIso e ((shiftFunctor D (1 : ℤ)).mapIso e)⟩

omit [HasDerivedCategory (ModuleCat.{u} ℤ)] in
/-- For small integer modules, if a triangulated functor sends ℤ in degree zero to `Y`
and a positive integer `n` annihilates `Y`, its value on ℤ/n in degree zero splits as
`Y ⊞ Y⟦1⟧` without universe lifts. -/
theorem nonempty_iso_map_single_zmod_of_small [HasDerivedCategory.{w} (ModuleCat.{0} ℤ)]
    (F : DerivedCategory (ModuleCat.{0} ℤ) ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (n : ℕ) [NeZero n] {Y : D} (e : F.obj ((singleFunctor _ 0).obj (ModuleCat.of ℤ ℤ)) ≅ Y)
    (h : (n : ℤ) • 𝟙 Y = 0) :
    Nonempty (F.obj ((singleFunctor _ 0).obj (ModuleCat.of ℤ (ZMod n))) ≅
      Y ⊞ Y⟦(1 : ℤ)⟧) := by
  let G := singleFunctor (ModuleCat.{0} ℤ) 0 ⋙ F
  let u := (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso
  let v := (ULift.moduleEquiv : ULift.{0} (ZMod n) ≃ₗ[ℤ] ZMod n).toModuleIso
  obtain ⟨i⟩ := F.nonempty_iso_map_single_zmod n (G.mapIso u ≪≫ e) h
  exact ⟨(G.mapIso v).symm ≪≫ i⟩

end CategoryTheory.Functor

namespace TauCeti

/-- Multiplication by `n` kills the stalk of ℤ/n for any compatible module structure. -/
@[simp]
lemma nsmul_single_zmod (R : Type*) [Ring R] [HasDerivedCategory.{w} (ModuleCat.{0} R)]
    (n : ℕ) [Module R (ZMod n)] (i : ℤ) :
    n • 𝟙 ((singleFunctor _ i).obj (ModuleCat.of R (ZMod n))) = 0 := by
  rw [← (singleFunctor (ModuleCat R) i).map_id, ← Functor.map_nsmul, ← Functor.map_zero]
  apply congrArg (singleFunctor (ModuleCat R) i).map
  ext
  simp

end TauCeti

/-- Maps from the cyclic stalk vanish if `n` acts injectively on the target in the same degree. -/
theorem Nat.subsingleton_hom_single_zmod_of_isSMulRegular (n : ℕ) (i : ℤ)
    [HasDerivedCategory.{w} (ModuleCat.{0} ℤ)] (M : ModuleCat.{0} ℤ)
    (hn : IsSMulRegular M (n : ℤ)) :
    Subsingleton ((singleFunctor _ i).obj (ModuleCat.of ℤ (ZMod n)) ⟶
      (singleFunctor _ i).obj M) :=
  -- Compare the additive group action in hn with the bundled module action.
  IsSMulRegular.subsingleton_hom_single_of_mem_annihilator (r := (n : ℤ))
    (TauCeti.isSMulRegular_natCast_iff.mpr (by
      simpa only [IsSMulRegular, natCast_zsmul] using hn))
    (Module.mem_annihilator.mpr fun x ↦ by simp) i
