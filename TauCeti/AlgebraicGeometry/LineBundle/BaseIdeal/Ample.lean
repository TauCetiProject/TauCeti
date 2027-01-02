/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.BaseIdeal.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Ample
import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality

/-! # Finite equations for an ideal in high powers of an ample line bundle

A finite-type ideal admits a finite system of global equations in each sufficiently high
degree. The system generates the ideal itself, not just its radical. For any line bundle,
`InvertibleSheaf.zeroIdealSheaf_le_ker_iff` tests whether an equation vanishes after pullback. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Opposite TopologicalSpace
open MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

/-- A morphism factors through the zero scheme of a section precisely when the section
pulls back to zero. -/
public theorem zeroIdealSheaf_le_ker_iff {X Y : Scheme.{u}} (L : InvertibleSheaf X)
    (f : Y ⟶ X) (s : Γ(L.obj, ⊤)) :
    L.zeroIdealSheaf s ≤ f.ker ↔ f.pullbackSections L.obj ⊤ s = 0 := by
  rw [Scheme.IdealSheafData.le_ker_iff_comap_eq_bot]
  exact ((L.zeroIdealSheaf_pullbackSections f s).symm ▸
    (((InvertibleSheaf.pullback f).obj L).zeroIdealSheaf_eq_bot_iff
      (f.pullbackSections L.obj ⊤ s)))

end TauCeti.AlgebraicGeometry.InvertibleSheaf

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- A finite-type ideal is the base ideal of finitely many equations in each sufficiently
high degree. The sections are chosen on the original scheme, before any base change. -/
public theorem eventually_exists_baseIdeal_eq_of_isAmple {X : Scheme.{u}}
    (I : X.IdealSheafData) [I.sheaf.IsFiniteType] (L : InvertibleSheaf X)
    (hL : (LineBundleClass.mk L).IsAmple) :
    ∀ᶠ n in atTop, ∃ (k : ℕ) (s : Fin k → Γ((TauCeti.tensorPow L n).obj, ⊤)),
      (TauCeti.tensorPow L n).baseIdeal s = I := by
  filter_upwards [I.sheaf.eventually_exists_epi_biproduct_tensorPow_dual_of_isAmple L hL]
    with n hn
  obtain ⟨k, p, hp⟩ := hn
  let M := TauCeti.tensorPow L n
  let D := fun _ : Fin k ↦ M.dual.obj
  let e : M.dual.obj ≅ (ihom M.obj).obj (𝟙_ X.Modules) := eqToIso M.dual_obj
  let s := fun a ↦ M.evaluationEquiv.symm (e.inv ≫ biproduct.ι D a ≫ p ≫ I.sheafι)
  refine ⟨k, s, ?_⟩
  calc
    M.baseIdeal s = ⨆ a, (biproduct.ι D a ≫ p ≫ I.sheafι).imageIdealSheaf := by
      let J := fun a ↦ (biproduct.ι D a ≫ p ≫ I.sheafι).imageIdealSheaf
      have hJ (a : Fin k) : M.zeroIdealSheaf (s a) = J a := by
        simp only [s, M.zeroIdealSheaf_def, Equiv.apply_symm_apply]
        exact Scheme.Modules.Hom.imageIdealSheaf_comp_iso (biproduct.ι D a ≫ p ≫ I.sheafι) e.symm
      have hle := (M.baseIdeal_le_iff s (M.baseIdeal s)).mp le_rfl
      exact le_antisymm ((M.baseIdeal_le_iff s _).mpr fun a ↦ (hJ a).le.trans (le_iSup J a))
        (iSup_le fun a ↦ (hJ a).ge.trans (hle a))
    _ = (p ≫ I.sheafι).imageIdealSheaf :=
      (Scheme.Modules.Hom.imageIdealSheaf_eq_iSup_of_isColimit (ιF := biproduct.ι D)
        (p ≫ I.sheafι) (biproduct.isColimit D)).symm
    _ = I := (Scheme.Modules.Hom.imageIdealSheaf_comp_of_epi I.sheafι p).trans
      I.imageIdealSheaf_sheafι

/-- One high degree recovers the inverse image of a closed subscheme from the kernel of
restriction of sections. The degree bound is independent of the test morphism. The twist on
the test scheme can be any representative of the pulled-back power. -/
public theorem eventually_comap_eq_baseIdeal_of_isAmple {X : Scheme.{u}}
    (I : X.IdealSheafData) [I.sheaf.IsFiniteType] (L : InvertibleSheaf X)
    (hL : (LineBundleClass.mk L).IsAmple) :
    ∀ᶠ n in atTop, ∀ {Y : Scheme.{u}} (f : Y ⟶ X) (M : InvertibleSheaf Y),
      Nonempty (((InvertibleSheaf.pullback f).obj (TauCeti.tensorPow L n)).obj ≅ M.obj) →
      I.comap f = M.baseIdeal (fun s : {s : Γ(M.obj, ⊤) //
        (I.comap f).subschemeι.pullbackSections M.obj ⊤ s = 0} ↦ s.val) := by
  filter_upwards [I.eventually_exists_baseIdeal_eq_of_isAmple L hL] with n hn
  obtain ⟨k, s, hs⟩ := hn
  rintro Y f M ⟨e⟩
  let J := I.comap f
  let P := (InvertibleSheaf.pullback f).obj (TauCeti.tensorPow L n)
  let t := fun a ↦ f.pullbackSections (TauCeti.tensorPow L n).obj ⊤ (s a)
  have ht : P.baseIdeal t = J :=
    ((TauCeti.tensorPow L n).baseIdeal_pullbackSections f s).trans
      (congrArg (fun A ↦ Scheme.IdealSheafData.comap A f) hs)
  have hz (a : Γ(M.obj, ⊤)) : M.zeroIdealSheaf a ≤ J ↔
      J.subschemeι.pullbackSections M.obj ⊤ a = 0 := by
    rw [← M.zeroIdealSheaf_le_ker_iff, J.ker_subschemeι]
  let K := {a : Γ(M.obj, ⊤) // J.subschemeι.pullbackSections M.obj ⊤ a = 0}
  let u : K → Γ(M.obj, ⊤) := fun a ↦ a.val
  refine le_antisymm (ht.ge.trans ((P.baseIdeal_le_iff t (M.baseIdeal u)).mpr ?_))
    ((M.baseIdeal_le_iff u J).mpr fun a ↦ (hz a.val).mpr a.property)
  intro a
  have ha := (P.baseIdeal_le_iff t J).mp ht.le a
  have he := P.zeroIdealSheaf_hom_app (K := M) e (t a)
  let b : K := ⟨e.hom.app ⊤ (t a), (hz _).mp (he.le.trans ha)⟩
  exact he.ge.trans ((M.baseIdeal_le_iff u (M.baseIdeal u)).mp le_rfl b)

end AlgebraicGeometry.Scheme.IdealSheafData
