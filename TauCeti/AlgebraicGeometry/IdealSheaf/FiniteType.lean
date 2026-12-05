/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Extension
public import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
public import TauCeti.AlgebraicGeometry.IdealSheaf.Restriction
public import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Extension.FiniteType

/-!
# Finite-type ideal sheaves and constructible closed subsets

A finite-type quasi-coherent submodule of the structure sheaf defines a finitely generated
ideal on every affine open. On a quasi-compact quasi-separated scheme, finite-type ideal
sheaves extend from quasi-compact opens. Consequently every constructible closed subset is
the support of a finite-type ideal sheaf. These ideals give proper blowups with prescribed
set-theoretic centres, without a Noetherian hypothesis.

## References

* The Stacks Project, Lemma 28.23.2 (Tag 01PF), extension of finite-type submodules.
* The Stacks Project, Lemma 28.25.1 (Tag 01PH), ideals defining constructible closed subsets.
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules.Hom

variable {X : Scheme.{u}} {M : X.Modules} [M.IsQuasicoherent]

/-- The image ideal of a functional on a finite-type quasi-coherent module has finitely
generated ideals on affine opens. -/
theorem fg_imageIdealSheaf [M.IsFiniteType]
    (φ : M ⟶ SheafOfModules.unit X.ringCatSheaf) (U : X.affineOpens) :
    (φ.imageIdealSheaf.ideal U).FG := by
  have := M.finite_sections_of_isAffineOpen U.val U.property
  let f : Γ(M, U.val) →ₗ[Γ(X, U.val)] Γ(X, U.val) := (φ.val.app (.op U.val)).hom
  have h : φ.imageIdeal U.val = f.range := by
    ext s
    exact φ.mem_imageIdeal
  rw [φ.imageIdealSheaf_ideal, h]
  exact Submodule.fg_range f

end AlgebraicGeometry.Scheme.Modules.Hom

namespace AlgebraicGeometry.Scheme.IdealSheafData

open Scheme.Modules

variable {X Y : Scheme.{u}}

/-- An ideal sheaf is a finite-type module exactly when its ideals on affine opens are
finitely generated. -/
theorem isFiniteType_sheaf_iff (I : X.IdealSheafData) :
    I.sheaf.IsFiniteType ↔ ∀ U : X.affineOpens, (I.ideal U).FG := by
  constructor
  · intro h U
    have := I.sheaf.finite_sections_of_isAffineOpen U.val U.property
    rw [← I.sections_eq_ideal U]
    have := Module.Finite.equiv (I.sheafSectionsEquiv U.val)
    exact Module.Finite.iff_fg.mp this
  · intro h
    apply isFiniteType_of_finite_sections
    intro U hU
    have : Module.Finite Γ(X, U) (I.sections U) := by
      rw [I.sections_eq_ideal ⟨U, hU⟩]
      exact Module.Finite.of_fg (h ⟨U, hU⟩)
    exact Module.Finite.equiv (I.sheafSectionsEquiv U).symm

/-- An ideal sheaf on a qcqs scheme that is of finite type on a quasi-compact open contains
a finite-type subideal agreeing with it on that open. -/
theorem exists_fg_le_comap_eq [CompactSpace Y] [QuasiSeparatedSpace Y]
    (K : Y.IdealSheafData) (j : X ⟶ Y) [IsOpenImmersion j] [QuasiCompact j]
    (hK : ∀ U : X.affineOpens, ((K.comap j).ideal U).FG) :
    ∃ J : Y.IdealSheafData, (∀ U : Y.affineOpens, (J.ideal U).FG) ∧
      J ≤ K ∧ J.comap j = K.comap j := by
  have : (K.comap j).sheaf.IsFiniteType := ((K.comap j).isFiniteType_sheaf_iff).2 hK
  obtain ⟨N, _, _, i, _, e', hi⟩ :=
    exists_isFiniteType_mono_restrict_iso j (K.restrictSheafIso j).inv
  have : IsIso ((Scheme.Modules.restrictFunctor j).map i) := by
    rw [hi]
    infer_instance
  let φ := i ≫ K.sheafι
  refine ⟨φ.imageIdealSheaf, φ.fg_imageIdealSheaf,
    φ.imageIdealSheaf_le_of_factor K i rfl, ?_⟩
  ext U s
  rw [ideal_comap_of_isOpenImmersion, Modules.Hom.imageIdealSheaf_ideal,
    Ideal.mem_comap, Modules.Hom.mem_imageIdeal,
    ideal_comap_of_isOpenImmersion, Ideal.mem_comap, ← sections_eq_ideal]
  constructor
  · rintro ⟨t, ht⟩
    exact ht ▸ K.sheafι_app_mem _ (i.app _ t)
  · intro hs
    have hsurj := ConcreteCategory.bijective_of_isIso
      (((Scheme.Modules.restrictFunctor j).map i).app U.val)
    let t := (K.sheaf.restrictAppIso j U.val).inv (K.sectionMk _ hs)
    obtain ⟨n, hn⟩ := hsurj.2 t
    refine ⟨(N.restrictAppIso j U.val).hom n, ?_⟩
    have he := ConcreteCategory.congr_hom
      (restrictFunctor_map_app_restrictAppIso_hom j i U.val) n
    simp only [ConcreteCategory.comp_apply] at he
    rw [hn] at he
    simp only [t, Iso.inv_hom_id_apply] at he
    exact (congrArg (K.sheafι.app _) he.symm).trans (K.sheafι_app_sectionMk _ hs)

/-- A finite-type ideal sheaf on a quasi-compact open of a qcqs scheme extends to a
finite-type ideal sheaf on the whole scheme. -/
theorem exists_fg_comap_eq [CompactSpace Y] [QuasiSeparatedSpace Y]
    (I : X.IdealSheafData) (j : X ⟶ Y) [IsOpenImmersion j] [QuasiCompact j]
    (hI : ∀ U : X.affineOpens, (I.ideal U).FG) :
    ∃ J : Y.IdealSheafData, (∀ U : Y.affineOpens, (J.ideal U).FG) ∧ J.comap j = I := by
  have h := I.comap_map_of_isOpenImmersion j
  obtain ⟨J, hJ, -, hJI⟩ := (I.map j).exists_fg_le_comap_eq j (by simpa only [h] using hI)
  exact ⟨J, hJ, hJI.trans h⟩

end AlgebraicGeometry.Scheme.IdealSheafData

namespace TopologicalSpace.Closeds

open AlgebraicGeometry AlgebraicGeometry.Scheme.IdealSheafData

/-- A closed subset with quasi-compact complement in a qcqs scheme is cut out
set-theoretically by a finite-type ideal sheaf. In particular this applies to constructible
closed subsets. -/
theorem exists_idealSheafData_fg_support_eq {X : Scheme.{u}}
    [CompactSpace X] [QuasiSeparatedSpace X]
    (Z : Closeds X) (hZ : IsCompact (Zᶜ : Set X)) :
    ∃ I : X.IdealSheafData, (∀ U : X.affineOpens, (I.ideal U).FG) ∧ I.support = Z := by
  let K := vanishingIdeal Z
  let V : X.Opens := Z.compl
  have hK : K.support = Z := SetLike.coe_injective (coe_support_vanishingIdeal _)
  have : CompactSpace V.toScheme := isCompact_iff_compactSpace.mp hZ
  have hKV : K.comap V.ι = ⊤ := by
    apply (comap_eq_top_iff _ _).2
    rw [hK]
    ext x
    exact iff_true_intro x.property
  obtain ⟨I, hI, hIK, hIV⟩ := K.exists_fg_le_comap_eq V.ι
    (by intro U; simpa only [hKV, ideal_top, Pi.top_apply] using
      (Ideal.fg_top Γ(V.toScheme, U.val)))
  refine ⟨I, hI, le_antisymm ?_ (hK ▸ support_antitone hIK)⟩
  have hpre : I.support.compl ≥ Z.compl := by
    have h := (comap_eq_top_iff I V.ι).1 (hIV.trans hKV)
    intro x hx
    exact h.ge (TopologicalSpace.Opens.mem_top ⟨x, hx⟩)
  intro x hx
  by_contra hxZ
  exact hpre hxZ hx

end TopologicalSpace.Closeds
