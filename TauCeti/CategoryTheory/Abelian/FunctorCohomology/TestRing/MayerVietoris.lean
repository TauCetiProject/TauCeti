/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.TestRing
public import TauCeti.CategoryTheory.Subfunctor.MayerVietoris
import Mathlib.CategoryTheory.Abelian.CommSq

/-!
# Mayer–Vietoris for the cohomology of functors on rings

For subfunctors `U, V ≤ W` of a functor `Y` on rings such that `U ⊔ V` is dense in `W` on test
rings and `U ⊓ V` has points only over the zero ring, restriction
`Hⁿ_Λ(W) ⟶ Hⁿ_Λ(U) × Hⁿ_Λ(V)` is bijective. The proof uses the Mayer–Vietoris sequence
`0 ⟶ ℤ[U ⊓ V] ⟶ ℤ[U] ⊞ ℤ[V] ⟶ ℤ[U ⊔ V] ⟶ 0` restricted to test rings (from
`CategoryTheory.Subfunctor.isPushout_free`), in which `ℤ[U ⊓ V]` has no cohomology, and the
density of `U ⊔ V` in `W`.

## Main results

* `TauCeti.TestRingCat.isCohomologyEquiv_of_hasDenseImage`: a map injective at every test ring
  with dense image is a `Λ`-equivalence.
* `TauCeti.TestRingCat.subsingleton_cohomology_of_subsingleton`: a functor whose points lie over
  the zero ring has no cohomology.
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

/-- A map of functors on rings that is injective at every test ring and has dense image is a
`Λ`-equivalence. -/
theorem isCohomologyEquiv_of_hasDenseImage (u : X ⟶ Y)
    (hu : ∀ A : TestRingCat.{u}, Function.Injective (u.app A.obj))
    (h : HasDenseImage.{t} Λ u) : IsCohomologyEquiv.{t} Λ u := by
  have : Mono (CommRingCat.isTestRing.ι.whiskerLeft u) :=
    (NatTrans.mono_iff_mono_app _).2 fun A ↦ (mono_iff_injective _).2 (hu A)
  rw [isCohomologyEquiv_iff_isExtEquivFor]
  exact (isExtEquivFor_map_iff_of_range_eq
    ((Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free) _ rfl).2
    ((hasDenseImage_iff Λ u).1 h).isExtEquivFor

/-- If every point of `Y` with values in a ring lies over the zero ring, then `Y` has no
cohomology: `Hⁿ_Λ(Y) = 0`. -/
theorem subsingleton_cohomology_of_subsingleton
    (h : ∀ A : CommRingCat.{u}, Y.obj A → Subsingleton A) (n : ℕ) :
    Subsingleton (cohomology.{t} Λ Y n) := by
  let _ := HasExt.standard
    ((CommRingCat.isTestRing.ι ⋙ Y).Elements ⥤ AddCommGrpCat.{max (u + 1) w})
  exact (hasPartitions_locallyConstant Λ).subsingleton_ext_free_of_subsingleton_ring
    (CommRingCat.isTestRing.ι ⋙ Y) (fun c hc ↦ h _ hc) n

omit [HasExt.{t} (TestRingCat.{u} ⥤ AddCommGrpCat.{max (u + 1) w})] in
/-- The free abelian functor sends the intersection-union square of two subfunctors `U, V` of
`Y`, restricted to test rings, to a pushout square: `CategoryTheory.Subfunctor.isPushout_free`
evaluated at each test ring. -/
theorem isPushout_free_inf_sup (U V : Subfunctor Y) :
    IsPushout
      (Functor.whiskerRight (CommRingCat.isTestRing.ι.whiskerLeft
        (Subfunctor.homOfLe (inf_le_left : U ⊓ V ≤ U))) AddCommGrpCat.free)
      (Functor.whiskerRight (CommRingCat.isTestRing.ι.whiskerLeft
        (Subfunctor.homOfLe (inf_le_right : U ⊓ V ≤ V))) AddCommGrpCat.free)
      (Functor.whiskerRight (CommRingCat.isTestRing.ι.whiskerLeft
        (Subfunctor.homOfLe (le_sup_left : U ≤ U ⊔ V))) AddCommGrpCat.free)
      (Functor.whiskerRight (CommRingCat.isTestRing.ι.whiskerLeft
        (Subfunctor.homOfLe (le_sup_right : V ≤ U ⊔ V))) AddCommGrpCat.free) :=
  IsPushout.of_forall_isPushout_app fun c ↦
    (U.isPushout_free V).map ((evaluation _ _).obj (CommRingCat.isTestRing.ι.obj c))

/-- **Mayer–Vietoris on test rings.** Let `U, V ≤ W` be subfunctors of `Y` such that `U ⊔ V` is
dense in `W` on test rings and `U ⊓ V` has points only over the zero ring. Then restriction
`Hⁿ_Λ(W) → Hⁿ_Λ(U) × Hⁿ_Λ(V)` is bijective. -/
theorem bijective_cohomologyMap_prod {U V W : Subfunctor Y} (hUW : U ≤ W) (hVW : V ≤ W)
    (h_dense : HasDenseImage.{t} Λ (Subfunctor.homOfLe (sup_le hUW hVW)))
    (h_zero : ∀ B : CommRingCat.{u}, (U ⊓ V).obj B → Subsingleton B) (n : ℕ) :
    Function.Bijective fun x : cohomology.{t} Λ W.toFunctor n ↦
      (cohomologyMap Λ (Subfunctor.homOfLe hUW) n x,
        cohomologyMap Λ (Subfunctor.homOfLe hVW) n x) := by
  have hsq := isPushout_free_inf_sup (Y := Y) U V
  let S := hsq.shortComplex
  have : Mono (CommRingCat.isTestRing.ι.whiskerLeft
      (Subfunctor.homOfLe (inf_le_left : U ⊓ V ≤ U))) :=
    (NatTrans.mono_iff_mono_app _).2 fun A ↦
      (mono_iff_injective _).2 fun _ _ h ↦ Subtype.ext congr($(h).val)
  have : Mono S.f := by
    dsimp only [S, CommSq.shortComplex_f]
    infer_instance
  have hS : S.ShortExact :=
    ShortComplex.ShortExact.mk' hsq.exact_shortComplex inferInstance hsq.epi_shortComplex_g
  -- `ℤ[U ⊓ V]` has no cohomology: its points lie over the zero ring.
  have hg := (isExtEquivFor_iff _).1 (isExtEquivFor_g_of_shortExact hS
    (subsingleton_cohomology_of_subsingleton Λ (Y := (U ⊓ V).toFunctor) h_zero)) n
  have hA := (isCohomologyEquiv_iff Λ _).1 (isCohomologyEquiv_of_hasDenseImage Λ
    (Subfunctor.homOfLe (sup_le hUW hVW)) (fun _ _ _ h ↦ Subtype.ext congr($(h).val)) h_dense) n
  convert Ext.biprodAddEquiv.bijective.comp (hg.comp hA) using 1
  funext x
  simp only [Function.comp_apply, Ext.precomp, Ext.bilinearComp_apply_apply,
    cohomologyMap_apply]
  ext <;> simp only [Ext.biprodAddEquiv_apply_fst, Ext.biprodAddEquiv_apply_snd,
    Ext.mk₀_comp_mk₀_assoc] <;> congr 2 <;>
    simp only [S, CommSq.shortComplex_g, biprod.inl_desc_assoc, biprod.inr_desc_assoc,
      ← Functor.whiskerRight_comp, ← Functor.whiskerLeft_comp] <;> rfl

end TauCeti.TestRingCat
