/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Category.ModuleCat.RatAddCircle
import TauCeti.Algebra.Homology.DerivedCategory.Linear
import TauCeti.RingTheory.KoszulComplex.Derived

/-!
# The cohomology torsion hypothesis for the Koszul generator

The rational stalk over `ℤ` is nonzero and right orthogonal to all shifts of the
Koszul object on `2`. Multiplication by `2` is invertible on the rational stalk and
zero on the Koszul object.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits DerivedCategory

example [HasDerivedCategory (ModuleCat.{0} ℤ)] :
    let E := (singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℚ)
    ¬ IsZero E ∧ ∀ (n : ℤ) (a : (TauCeti.koszulDerived (fun _ : Fin 1 ↦ (2 : ℤ)))⟦n⟧ ⟶ E),
      a = 0 := by
  let F := singleFunctor (ModuleCat.{0} ℤ) 0
  let M := ModuleCat.of ℤ ℚ
  let E := F.obj M
  refine ⟨fun h ↦ ?_, fun n a ↦ ?_⟩
  · have hM := ((homologyFunctor _ 0).map_isZero h).of_iso
      ((singleFunctorCompHomologyFunctorIso _ 0).symm.app M)
    exact not_subsingleton_iff_nontrivial.mpr (inferInstance : Nontrivial ℚ)
      (ModuleCat.isZero_of_iff_subsingleton.1 hM)
  · let K := TauCeti.koszulDerived (fun _ : Fin 1 ↦ (2 : ℤ))
    let S := shiftFunctor (DerivedCategory (ModuleCat.{0} ℤ)) n
    have := ModuleCat.isIso_zsmul_id_rat (m := 2) (by decide)
    have hF := (Functor.linear_iff ℤ F).1 inferInstance M 2
    have hunit : IsIso ((2 : ℤ) • 𝟙 E) :=
      hF ▸ (inferInstance : IsIso (F.map ((2 : ℤ) • 𝟙 M)))
    -- Convert the ring action to integer multiplication before specializing to `ℤ`.
    have hcast {R : Type} [CommRing R] [HasDerivedCategory (ModuleCat.{0} R)]
        (f : Fin 1 → R) (m : ℤ) (hm : f 0 = (m : R)) :
        m • 𝟙 (TauCeti.koszulDerived f) = 0 := by
      rw [← Int.cast_smul_eq_zsmul R, ← hm]
      exact TauCeti.koszulDerived.smul_id f 0
    have hk : (2 : ℤ) • 𝟙 K = 0 := hcast (fun _ ↦ (2 : ℤ)) 2 (by simp)
    have hkill : (2 : ℤ) • 𝟙 (S.obj K) = 0 := by
      calc
        _ = S.map ((2 : ℤ) • 𝟙 K) := ((Functor.linear_iff ℤ S).1 inferInstance K 2).symm
        _ = 0 := (congrArg S.map hk).trans (S.map_zero _ _)
    apply (cancel_mono ((2 : ℤ) • 𝟙 E)).1
    calc
      a ≫ ((2 : ℤ) • 𝟙 E) = (2 : ℤ) • a := by
        rw [Linear.comp_smul]
        exact congrArg ((2 : ℤ) • ·) (Category.comp_id a)
      _ = ((2 : ℤ) • 𝟙 (S.obj K)) ≫ a := by rw [Linear.smul_comp, Category.id_comp]
      _ = 0 ≫ ((2 : ℤ) • 𝟙 E) := by rw [hkill, zero_comp, zero_comp]
