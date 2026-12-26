/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.TestRing
public import TauCeti.CategoryTheory.Subfunctor.MayerVietoris
import Mathlib.CategoryTheory.Abelian.CommSq
import TauCeti.Algebra.Homology.Ext.MayerVietoris

/-!
# Mayer–Vietoris for the cohomology of functors on rings

For subfunctors `U, V ≤ W` of a functor `Y` on rings such that `U ⊔ V` is dense in `W` on test
rings and `U ⊓ V` has points on test rings only over the zero ring, restriction
`Hⁿ_Λ(W) ⟶ Hⁿ_Λ(U) × Hⁿ_Λ(V)` is bijective. The proof uses the Mayer–Vietoris sequence
`0 ⟶ ℤ[U ⊓ V] ⟶ ℤ[U] ⊞ ℤ[V] ⟶ ℤ[U ⊔ V] ⟶ 0` restricted to test rings (from
`CategoryTheory.Subfunctor.isPushout_free`), in which `ℤ[U ⊓ V]` has no cohomology,
the Mayer–Vietoris steps for `Ext` (`ShortComplex.ShortExact.eq_of_mayerVietoris_shortExact` and
`ShortComplex.ShortExact.exists_gluing_of_mayerVietoris_shortExact`), and the density of `U ⊔ V`
in `W`.

## Main results

* `TauCeti.TestRingCat.bijective_cohomologyMap_prod`: Mayer–Vietoris.

## References

Adapted from `New.Variety.TestCohomology.isCohomEquiv_sup_of_isCohomDense` and
`New.Variety.TestCohomology.mayer_vietoris_bijective` in
`src/Lib/Cohomology/Etale/ProperFunctors.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open CategoryTheory Limits Abelian

universe t w u

namespace TauCeti.TestRingCat

variable (Λ : Type (max (u + 1) w)) [AddCommGroup Λ]
  [HasExt.{t} (TestRingCat.{u} ⥤ AddCommGrpCat.{max (u + 1) w})]
  {X Y : CommRingCat.{u} ⥤ Type (max (u + 1) w)}

/-- **Mayer–Vietoris on test rings.** Let `U, V ≤ W` be subfunctors of `Y` such that `U ⊔ V` is
dense in `W` on test rings and `U ⊓ V` has points only over the zero ring. Then restriction
`Hⁿ_Λ(W) → Hⁿ_Λ(U) × Hⁿ_Λ(V)` is bijective. -/
theorem bijective_cohomologyMap_prod {U V W : Subfunctor Y} (hUW : U ≤ W) (hVW : V ≤ W)
    (h_dense : HasDenseImage.{t} Λ (Subfunctor.homOfLe (sup_le hUW hVW)))
    (h_zero : ∀ B : TestRingCat.{u}, (U ⊓ V).obj B.obj → Subsingleton B.obj) (n : ℕ) :
    Function.Bijective fun x : cohomology.{t} Λ W.toFunctor n ↦
      (cohomologyMap Λ (Subfunctor.homOfLe hUW) n x,
        cohomologyMap Λ (Subfunctor.homOfLe hVW) n x) := by
  -- the free Mayer–Vietoris square of `U` and `V`, restricted to test rings
  have hsq : IsPushout
      (Functor.whiskerRight (CommRingCat.isTestRing.ι.whiskerLeft
        (Subfunctor.homOfLe (inf_le_left : U ⊓ V ≤ U))) AddCommGrpCat.free)
      (Functor.whiskerRight (CommRingCat.isTestRing.ι.whiskerLeft
        (Subfunctor.homOfLe (inf_le_right : U ⊓ V ≤ V))) AddCommGrpCat.free)
      (Functor.whiskerRight (CommRingCat.isTestRing.ι.whiskerLeft
        (Subfunctor.homOfLe (le_sup_left : U ≤ U ⊔ V))) AddCommGrpCat.free)
      (Functor.whiskerRight (CommRingCat.isTestRing.ι.whiskerLeft
        (Subfunctor.homOfLe (le_sup_right : V ≤ U ⊔ V))) AddCommGrpCat.free) :=
    (U.isPushout_free V).map
      ((Functor.whiskeringLeft _ _ AddCommGrpCat).obj CommRingCat.isTestRing.ι)
  have : Mono (CommRingCat.isTestRing.ι.whiskerLeft
      (Subfunctor.homOfLe (inf_le_left : U ⊓ V ≤ U))) :=
    (NatTrans.mono_iff_mono_app _).2 fun A ↦
      inferInstanceAs (Mono ((Subfunctor.homOfLe (inf_le_left : U ⊓ V ≤ U)).app A.obj))
  have : Mono hsq.shortComplex.f := by
    dsimp only [CommSq.shortComplex_f]
    infer_instance
  have hS : hsq.shortComplex.ShortExact :=
    ShortComplex.ShortExact.mk' hsq.exact_shortComplex inferInstance hsq.epi_shortComplex_g
  -- `ℤ[U ⊓ V]` has no cohomology: its points lie over the zero ring.
  have hvanish (m : ℕ) : Subsingleton (cohomology.{t} Λ (U ⊓ V).toFunctor m) :=
    subsingleton_cohomology_of_subsingleton Λ (Y := (U ⊓ V).toFunctor)
      (fun B z ↦ h_zero B z) m
  -- Mayer–Vietoris over `U ⊔ V`
  have hsup : Function.Bijective fun x : cohomology.{t} Λ (U ⊔ V).toFunctor n ↦
      (cohomologyMap Λ (Subfunctor.homOfLe (le_sup_left : U ≤ U ⊔ V)) n x,
        cohomologyMap Λ (Subfunctor.homOfLe (le_sup_right : V ≤ U ⊔ V)) n x) := by
    refine ⟨fun x y h ↦ hS.eq_of_mayerVietoris_shortExact (fun m _ ↦ hvanish m) le_rfl
      (by simpa only [cohomologyMap_apply] using congr($(h).1))
      (by simpa only [cohomologyMap_apply] using congr($(h).2)), fun x ↦ ?_⟩
    have := hvanish n
    obtain ⟨z, hz₁, hz₂⟩ :=
      hS.exists_gluing_of_mayerVietoris_shortExact x.1 x.2 (Subsingleton.elim _ _)
    exact ⟨z, Prod.ext (by simpa only [cohomologyMap_apply] using hz₁)
      (by simpa only [cohomologyMap_apply] using hz₂)⟩
  -- restriction from `W` to the dense `U ⊔ V` is bijective
  have hA := (isCohomologyEquiv_iff Λ _).1 (isCohomologyEquiv_of_hasDenseImage Λ
    (Subfunctor.homOfLe (sup_le hUW hVW)) (fun _ ↦ injective_of_mono _) h_dense) n
  convert hsup.comp hA using 1
  funext x
  simp only [Function.comp_apply, ← AddMonoidHom.comp_apply, ← cohomologyMap_comp,
    Subfunctor.homOfLe_comp_homOfLe]

end TauCeti.TestRingCat
