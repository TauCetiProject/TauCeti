/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.QuotSMulTop
import Mathlib.Data.ZMod.QuotientRing
import TauCeti.Algebra.Homology.DerivedCategory.SingleTriangle.Splitting
import TauCeti.RingTheory.QuotSMulTop

/-!
# Regular quotients and cyclic coefficients in derived categories

Let `r` act injectively on a module `M` over a commutative ring. If a triangulated functor
`F` kills multiplication by `r` on `M[0]` and `F(M[0]) ≅ Y`, then `F((M/rM)[0]) ≅ Y ⊞ Y⟦1⟧`.
For a positive integer `n` killing the image of ℤ in degree zero, this computes the image
of ℤ/n in degree zero. Multiplication by `n` kills the cyclic stalk in every degree.
-/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory

universe u v w

namespace CategoryTheory.Functor

variable {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- If `r` acts injectively on `M` and a triangulated functor `F` kills multiplication by
`r` on `M[0]`, then `F((M/rM)[0]) ≅ Y ⊞ Y⟦1⟧` for any identification `F(M[0]) ≅ Y`. -/
theorem nonempty_iso_obj_singleFunctor_quotSMulTop_of_map_eq_zero
    {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{v} R)]
    (F : DerivedCategory (ModuleCat.{v} R) ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (M : ModuleCat.{v} R) {r : R} (hr : IsSMulRegular M r)
    (h : F.map ((singleFunctor _ 0).map (r • 𝟙 M)) = 0)
    {Y : D} (e : F.obj ((singleFunctor _ 0).obj M) ≅ Y) :
    Nonempty (F.obj ((singleFunctor _ 0).obj (ModuleCat.of R (QuotSMulTop r M))) ≅
      Y ⊞ Y⟦(1 : ℤ)⟧) := by
  -- The terms of M.smulShortComplex r are M, M and ModuleCat.of R (QuotSMulTop r M).
  obtain ⟨i⟩ := hr.smulShortComplex_shortExact.nonempty_iso_obj_singleFunctor_of_map_eq_zero F
    (by rw [ModuleCat.smulShortComplex_f_eq_smul_id]; exact h)
  exact ⟨i ≪≫ biprod.mapIso e ((shiftFunctor D (1 : ℤ)).mapIso e)⟩

/-- If a triangulated functor sends ℤ in degree zero to `Y` and a positive integer
`n` annihilates `Y`, it sends ℤ/n in degree zero to `Y ⊞ Y⟦1⟧` up to isomorphism. -/
theorem nonempty_iso_map_single_zmod [HasDerivedCategory.{w} (ModuleCat.{0} ℤ)]
    (F : DerivedCategory (ModuleCat.{0} ℤ) ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (n : ℕ) [NeZero n] {Y : D} (e : F.obj ((singleFunctor _ 0).obj (ModuleCat.of ℤ ℤ)) ≅ Y)
    (h : (n : ℤ) • 𝟙 Y = 0) :
    Nonempty (F.obj ((singleFunctor _ 0).obj (ModuleCat.of ℤ (ZMod n))) ≅
      Y ⊞ Y⟦(1 : ℤ)⟧) := by
  let q : QuotSMulTop (n : ℤ) ℤ ≃ₗ[ℤ] ZMod n :=
    (QuotSMulTop.equivQuotSpanSingleton (n : ℤ)).trans
      (Int.quotientSpanNatEquivZMod n).toAddEquiv.toIntLinearEquiv
  obtain ⟨i⟩ := F.nonempty_iso_obj_singleFunctor_quotSMulTop_of_map_eq_zero (ModuleCat.of ℤ ℤ)
    (.of_ne_zero (NeZero.ne (n : ℤ))) (by
      apply (cancel_mono e.hom).mp
      simpa using congrArg (e.hom ≫ ·) h) e
  exact ⟨(singleFunctor _ 0 ⋙ F).mapIso q.symm.toModuleIso ≪≫ i⟩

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
