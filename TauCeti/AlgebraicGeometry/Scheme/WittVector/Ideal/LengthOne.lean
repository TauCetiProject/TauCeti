/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Scheme.WittVector.Ideal.Basic
import TauCeti.CategoryTheory.Sites.EpiMono

/-!
# The Witt ideal sheaf of length one

Let `X` be a scheme, `p` a prime and `I` an ideal sheaf on `X`. Witt vectors of length one are
their zeroth Witt coordinate, so the Witt ideal sheaf `W₁I` is the ideal sheaf `I` itself. This
file constructs the isomorphism `W₁I ≅ I` of sheaves of abelian groups, where `I` is the
`O_X`-module `AlgebraicGeometry.Scheme.IdealSheafData.sheaf` viewed as a sheaf of abelian groups,
and computes it on sections through the zeroth Witt coordinate. With it, the Verschiebung sequence
`0 → WₙI → W_{n+1}I → W₁I → 0` ends in `I`.

## Main definitions

* `AlgebraicGeometry.Scheme.IdealSheafData.truncatedWittIdealSheafOneIso`: the isomorphism
  `W₁I ≅ I`, given on sections by the zeroth Witt coordinate.

## Main results

* `sheafι_app_truncatedWittIdealSheafOneIso_hom_app`,
  `coeff_truncatedWittIdealSheafι_app_truncatedWittIdealSheafOneIso_inv_app` (in the namespace
  `AlgebraicGeometry.Scheme.IdealSheafData`): the isomorphism and its inverse on sections.

## References

* P. Berthelot, S. Bloch and H. Esnault, *On Witt vector cohomology for singular varieties*,
  Compos. Math. 143 (2007), §2.
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable (p : ℕ) [Fact p.Prime] {X : Scheme.{u}} (I : X.IdealSheafData)

/-- The map `I → W₁O_X` sending a section of the ideal sheaf to the Witt vector of length one with
this zeroth Witt coordinate. -/
private noncomputable def sheafToTruncatedWittVectorOne :
    (SheafOfModules.toSheaf X.ringCatSheaf).obj I.sheaf ⟶
      X.truncatedWittVectorAddCommGrpSheaf p 1 :=
  ObjectProperty.homMk
    { app U := AddCommGrpCat.ofHom
        ((TruncatedWittVector.oneEquiv p Γ(X, U.unop)).symm.toAddMonoidHom.comp
          (Scheme.Modules.Hom.app I.sheafι U.unop).hom)
      naturality U V i := by
        ext s : 2
        apply (TruncatedWittVector.oneEquiv p _).injective
        -- both sides have zeroth Witt coordinate the restriction of the image of `s` in `O_X`
        let a := Scheme.Modules.Hom.app I.sheafι U.unop s
        exact ((TruncatedWittVector.oneEquiv p _).apply_symm_apply _).trans <|
          (I.sheafι_app_map i.unop s).trans <|
            (congrArg (X.presheaf.map i).hom (TruncatedWittVector.oneEquiv_symm_apply_coeff
              (p := p) (A := Γ(X, U.unop)) a).symm).trans <|
              (TruncatedWittVector.map_coeff 1 (X.presheaf.map i).hom
                ((TruncatedWittVector.oneEquiv p Γ(X, U.unop)).symm a) 0).symm.trans
                (TruncatedWittVector.oneEquiv_apply _).symm }

private theorem sheafToTruncatedWittVectorOne_hom_app_apply (U : X.Opens) (s : Γ(I.sheaf, U)) :
    (I.sheafToTruncatedWittVectorOne p).hom.app (op U) s =
      (TruncatedWittVector.oneEquiv p Γ(X, U)).symm (Scheme.Modules.Hom.app I.sheafι U s) :=
  (rfl)

private theorem sheafToTruncatedWittVectorOne_hom_app_mem (U : X.Opens) (s : Γ(I.sheaf, U)) :
    (I.sheafToTruncatedWittVectorOne p).hom.app (op U) s ∈
      ((I.truncatedWittIdealSheafι p 1).hom.app (op U)).hom.range := by
  refine (I.mem_range_truncatedWittIdealSheafι_app_iff p 1 U _).2 <|
    (congrArg (· ∈ TruncatedWittVector.ideal p 1 (RingHom.ker (I.subschemeι.app U).hom))
      (I.sheafToTruncatedWittVectorOne_hom_app_apply p U s)).mpr <|
    TruncatedWittVector.mem_ideal_iff.2 fun j ↦ ?_
  obtain rfl := Subsingleton.elim j 0
  exact (congrArg (· ∈ RingHom.ker (I.subschemeι.app U).hom)
    (TruncatedWittVector.oneEquiv_symm_apply_coeff (p := p) (A := Γ(X, U)) _)).mpr
    (RingHom.mem_ker.2 (I.mem_sections_iff.1 (I.sheafι_app_mem U s)))

/-- The map `I → W₁I` sending a section of the ideal sheaf to the Witt vector of length one with
this zeroth Witt coordinate. -/
private noncomputable def sheafToTruncatedWittIdealSheafOne :
    (SheafOfModules.toSheaf X.ringCatSheaf).obj I.sheaf ⟶ I.truncatedWittIdealSheaf p 1 :=
  (KernelFork.IsLimit.lift' (I.isLimitTruncatedWittIdealSheafKernelFork p 1)
    (I.sheafToTruncatedWittVectorOne p) <|
    (I.comp_truncatedWittVectorSheafRestrict_eq_zero_iff p 1 _).2 fun U _ ⟨s, hs⟩ ↦
      hs ▸ I.sheafToTruncatedWittVectorOne_hom_app_mem p U s).val

private theorem sheafToTruncatedWittIdealSheafOne_truncatedWittIdealSheafι :
    I.sheafToTruncatedWittIdealSheafOne p ≫ I.truncatedWittIdealSheafι p 1 =
      I.sheafToTruncatedWittVectorOne p :=
  (KernelFork.IsLimit.lift' _ _ _).property

private theorem truncatedWittIdealSheafι_app_sheafToTruncatedWittIdealSheafOne_app (U : X.Opens)
    (s : Γ(I.sheaf, U)) :
    (I.truncatedWittIdealSheafι p 1).hom.app (op U)
        ((I.sheafToTruncatedWittIdealSheafOne p).hom.app (op U) s) =
      (TruncatedWittVector.oneEquiv p Γ(X, U)).symm (Scheme.Modules.Hom.app I.sheafι U s) :=
  congr(($(I.sheafToTruncatedWittIdealSheafOne_truncatedWittIdealSheafι p)).hom.app (op U) s).trans
    (I.sheafToTruncatedWittVectorOne_hom_app_apply p U s)

private instance : Mono (I.sheafToTruncatedWittIdealSheafOne p) := by
  refine Sheaf.mono_of_injective _ fun ⟨U⟩ s t h ↦ I.sheafι_app_injective U <|
    (TruncatedWittVector.oneEquiv p Γ(X, U)).symm.injective ?_
  rw [← I.truncatedWittIdealSheafι_app_sheafToTruncatedWittIdealSheafOne_app p U s,
    ← I.truncatedWittIdealSheafι_app_sheafToTruncatedWittIdealSheafOne_app p U t]
  exact congrArg _ h

private instance : Epi (I.sheafToTruncatedWittIdealSheafOne p) :=
  TopCat.Sheaf.epi_of_isBasis X.isBasis_affineOpens _ fun U _ y ↦ by
    have hy := (I.mem_range_truncatedWittIdealSheafι_app_iff p 1 U _).1 ⟨y, rfl⟩
    have h0 : ((I.truncatedWittIdealSheafι p 1).hom.app (op U) y).coeff 0 ∈ I.sections U :=
      I.mem_sections_iff.2 (RingHom.mem_ker.1 (TruncatedWittVector.mem_ideal_iff.1 hy 0))
    refine ⟨I.sectionMk _ h0,
      Sheaf.injective_app_of_mono (I.truncatedWittIdealSheafι p 1) (op U) ?_⟩
    refine (I.truncatedWittIdealSheafι_app_sheafToTruncatedWittIdealSheafOne_app p U _).trans ?_
    rw [sheafι_app_sectionMk]
    exact (TruncatedWittVector.oneEquiv p Γ(X, U)).symm_apply_eq.2
      (TruncatedWittVector.oneEquiv_apply (p := p) (A := Γ(X, U))
        ((I.truncatedWittIdealSheafι p 1).hom.app (op U) y : TruncatedWittVector p 1 Γ(X, U))).symm

private instance : IsIso (I.sheafToTruncatedWittIdealSheafOne p) := isIso_of_mono_of_epi _

/-- The Witt ideal sheaf `W₁I` of Witt vectors of length one is the ideal sheaf `I`, as a sheaf
of abelian groups, by the zeroth Witt coordinate. -/
noncomputable def truncatedWittIdealSheafOneIso :
    I.truncatedWittIdealSheaf p 1 ≅ (SheafOfModules.toSheaf X.ringCatSheaf).obj I.sheaf :=
  (asIso (I.sheafToTruncatedWittIdealSheafOne p)).symm

/-- The inverse of `W₁I ≅ I` sends a section of `I` to the Witt vector of length one with this
zeroth Witt coordinate. -/
@[simp]
theorem coeff_truncatedWittIdealSheafι_app_truncatedWittIdealSheafOneIso_inv_app (U : X.Opens)
    (s : Γ(I.sheaf, U)) :
    TruncatedWittVector.coeff (p := p) 0 ((I.truncatedWittIdealSheafι p 1).hom.app (op U)
        ((I.truncatedWittIdealSheafOneIso p).inv.hom.app (op U) s)) =
      Scheme.Modules.Hom.app I.sheafι U s :=
  (congrArg (TruncatedWittVector.coeff 0)
    (I.truncatedWittIdealSheafι_app_sheafToTruncatedWittIdealSheafOne_app p U s)).trans
    (TruncatedWittVector.oneEquiv_symm_apply_coeff _)

/-- The isomorphism `W₁I ≅ I` sends a section of `W₁I` to its zeroth Witt coordinate. -/
@[simp]
theorem sheafι_app_truncatedWittIdealSheafOneIso_hom_app (U : X.Opens)
    (y : (I.truncatedWittIdealSheaf p 1).obj.obj (op U)) :
    Scheme.Modules.Hom.app I.sheafι U ((I.truncatedWittIdealSheafOneIso p).hom.hom.app (op U) y) =
      TruncatedWittVector.coeff (p := p) 0 ((I.truncatedWittIdealSheafι p 1).hom.app (op U) y) :=
  (I.coeff_truncatedWittIdealSheafι_app_truncatedWittIdealSheafOneIso_inv_app p U _).symm.trans
    (congrArg (fun w ↦
      TruncatedWittVector.coeff (p := p) 0 ((I.truncatedWittIdealSheafι p 1).hom.app (op U) w))
      congr(($((I.truncatedWittIdealSheafOneIso p).hom_inv_id)).hom.app (op U) y))

end AlgebraicGeometry.Scheme.IdealSheafData
