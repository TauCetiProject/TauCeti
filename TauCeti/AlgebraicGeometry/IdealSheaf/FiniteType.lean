/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.Restriction
import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Product
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FilteredColimit

/-!
# Finite-type ideal sheaves and constructible closed subsets

An ideal sheaf is of finite type exactly when its ideals on affine opens are finitely
generated. On a quasi-compact quasi-separated scheme, finite-type ideals extend across
quasi-compact open immersions, including prescribed subideals of a restricted ideal.
Every closed subset with quasi-compact complement is the support of a finite-type ideal
sheaf. The application to separating closed subsets by blowups is in
`TauCeti.AlgebraicGeometry.Blowup.Separation.Closed`.

## References

* The Stacks Project, Lemma 28.23.2 (Tag 01PF), extension of finite-type submodules.
* The Stacks Project, Lemma 28.25.1 (Tag 01PH), ideals defining constructible closed subsets.
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

open Scheme.Modules

variable {X Y : Scheme.{u}}

/-- An ideal sheaf is a finite-type module exactly when its ideals on affine opens are
finitely generated. This is the ideal-sheaf specialization of
`Scheme.Modules.isFiniteType_iff_finite_sections`. -/
theorem isFiniteType_sheaf_iff {X : Scheme.{u}} (I : X.IdealSheafData) :
    I.sheaf.IsFiniteType ↔ ∀ U : X.affineOpens, (I.ideal U).FG := by
  rw [Scheme.Modules.isFiniteType_iff_finite_sections]
  have h (U : X.affineOpens) :
      Module.Finite Γ(X, U.val) Γ(I.sheaf, U.val) ↔ (I.ideal U).FG := by
    rw [Module.Finite.equiv_iff (I.sheafSectionsEquiv U.val), I.sections_eq_ideal U,
      Module.Finite.iff_fg]
    -- Ideal.FG and Submodule.FG both assert that a finite set spans the same ideal.
    rfl
  exact ⟨fun H U ↦ (h U).mp (H U.val U.property),
    fun H U hU ↦ (h ⟨U, hU⟩).mpr (H ⟨U, hU⟩)⟩

/-- On a quasi-compact quasi-separated scheme, containment of an ideal sheaf can be tested
on its finite-type subideals. -/
theorem le_of_forall_isFiniteType_imp_le [CompactSpace X] [QuasiSeparatedSpace X]
    (I J : X.IdealSheafData)
    (h : ∀ K : X.IdealSheafData, K.sheaf.IsFiniteType → K ≤ I → K ≤ J) : I ≤ J := by
  intro U f hf
  rw [← I.sections_eq_ideal U] at hf
  obtain ⟨N, _, _, j, _, t, ht⟩ := exists_isFiniteType_mono_app_eq I.sheaf
    (U := fun _ : Unit ↦ U.val) (fun _ ↦ U.property) (fun _ ↦ I.sectionMk f hf)
  let φ := j ≫ I.sheafι
  have hle := h φ.imageIdealSheaf (isFiniteType_of_epi φ.toImageIdealSheaf)
    (φ.imageIdealSheaf_le_of_factor I j rfl)
  apply hle U
  rw [Scheme.Modules.Hom.imageIdealSheaf_ideal, Scheme.Modules.Hom.mem_imageIdeal]
  refine ⟨t (), ?_⟩
  exact (congrArg (I.sheafι.app U.val) (ht ())).trans (I.sheafι_app_sectionMk f hf)

/-- A finite-type subideal of the restriction of an ideal on a qcqs scheme extends to a
finite-type subideal of that ideal. This applies
`Scheme.Modules.exists_isFiniteType_mono_restrict_iso` to the prescribed inclusion. -/
theorem exists_fg_le_comap_eq [CompactSpace Y] [QuasiSeparatedSpace Y]
    (K : Y.IdealSheafData) (j : X ⟶ Y) [IsOpenImmersion j] [QuasiCompact j]
    (I : X.IdealSheafData) (hIK : I ≤ K.comap j)
    (hI : ∀ U : X.affineOpens, (I.ideal U).FG) :
    ∃ J : Y.IdealSheafData, (∀ U : Y.affineOpens, (J.ideal U).FG) ∧
      J ≤ K ∧ J.comap j = I := by
  have : I.sheaf.IsFiniteType := I.isFiniteType_sheaf_iff.2 hI
  obtain ⟨N, _, _, i, _, e', hi⟩ :=
    exists_isFiniteType_mono_restrict_iso j
      (I.sheafHomOfLE hIK ≫ (K.restrictSheafIso j).inv)
  let φ : N ⟶ 𝟙_ Y.Modules := i ≫ K.sheafιUnit
  refine ⟨φ.imageIdealSheaf,
    φ.imageIdealSheaf.isFiniteType_sheaf_iff.mp (isFiniteType_of_epi φ.toImageIdealSheaf),
    φ.imageIdealSheaf_le_of_factor K i (by dsimp only [φ]; rw [sheafιUnit_def]), ?_⟩
  let e := Scheme.Modules.restrictFunctorIsoPullback j
  let ψ := (Scheme.Modules.pullback j).map φ ≫
    (Scheme.Modules.pullbackObjUnitIso j).hom
  let r : (Scheme.Modules.restrictFunctor j).obj (𝟙_ Y.Modules) ≅ 𝟙_ X.Modules :=
    Scheme.Modules.restrictUnitIso j
  have hr : (e.app (𝟙_ Y.Modules)).hom ≫
      (Scheme.Modules.pullbackObjUnitIso j).hom = r.hom :=
    restrictFunctorIsoPullback_unit j
  have hK : (K.restrictSheafIso j).hom ≫ (K.comap j).sheafιUnit =
      (Scheme.Modules.restrictFunctor j).map K.sheafιUnit ≫ r.hom := by
    simpa only [sheafιUnit_def, r] using K.restrictSheafIso_hom_sheafι j
  have hψ : (e.app N).hom ≫ ψ = e'.hom ≫ I.sheafιUnit := by
    calc
      _ = (Scheme.Modules.restrictFunctor j).map φ ≫ r.hom := by
        dsimp only [ψ]
        simp only [Iso.app_hom] at hr ⊢
        rw [← Category.assoc, ← e.hom.naturality φ, Category.assoc, hr]
      _ = e'.hom ≫ I.sheafιUnit := by
        dsimp only [φ]
        rw [Functor.map_comp, Category.assoc, ← hK, ← Category.assoc, hi]
        simp [Category.assoc, sheafιUnit_def]
  rw [sheafιUnit_def] at hψ
  rw [← φ.imageIdealSheaf_pullback j, ← ψ.imageIdealSheaf_comp_iso (e.app N), hψ,
    Modules.Hom.imageIdealSheaf_comp_iso, imageIdealSheaf_sheafι]

/-- A finite-type ideal sheaf on a quasi-compact open of a qcqs scheme extends to a
finite-type ideal sheaf on the whole scheme, by extending it inside the unit ideal. -/
theorem exists_fg_comap_eq [CompactSpace Y] [QuasiSeparatedSpace Y]
    (I : X.IdealSheafData) (j : X ⟶ Y) [IsOpenImmersion j] [QuasiCompact j]
    (hI : ∀ U : X.affineOpens, (I.ideal U).FG) :
    ∃ J : Y.IdealSheafData, (∀ U : Y.affineOpens, (J.ideal U).FG) ∧ J.comap j = I := by
  obtain ⟨J, hJ, -, hJI⟩ := (⊤ : Y.IdealSheafData).exists_fg_le_comap_eq j I
    (by simp) hI
  exact ⟨J, hJ, hJI⟩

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
  have hK : K.support = Z := support_vanishingIdeal Z
  have : CompactSpace V.toScheme := isCompact_iff_compactSpace.mp hZ
  have hKV : K.comap V.ι = ⊤ := by
    apply (comap_eq_top_iff _ _).2
    rw [hK]
    exact V.ι_preimage_self
  obtain ⟨I, hI, hIK, hIV⟩ := K.exists_fg_le_comap_eq V.ι ⊤ (by simp only [hKV, le_refl])
    (by intro U; simpa only [ideal_top, Pi.top_apply] using
      (Ideal.fg_top Γ(V.toScheme, U.val)))
  refine ⟨I, hI, le_antisymm ?_ (hK ▸ support_antitone hIK)⟩
  apply (Closeds.complOrderIso X).le_iff_le.mp
  have h := (comap_eq_top_iff I V.ι).1 hIV
  have hrange := Set.preimage_eq_univ_iff.mp
    (congrArg (fun W : V.toScheme.Opens ↦ (W : Set V.toScheme)) h)
  rw [Scheme.Opens.range_ι] at hrange
  exact hrange

end TopologicalSpace.Closeds
