/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Image.FiniteType
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import TauCeti.AlgebraicGeometry.IdealSheaf.Extension
import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.Restriction
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Extension.FiniteType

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

namespace AlgebraicGeometry.Scheme.IdealSheafData

open Scheme.Modules

variable {X Y : Scheme.{u}}

/-- An ideal sheaf on a qcqs scheme that is of finite type on a quasi-compact open contains
a finite-type subideal agreeing with it on that open. This applies
`Scheme.Modules.exists_isFiniteType_mono_restrict_iso` to its inclusion. -/
theorem exists_fg_le_comap_eq [CompactSpace Y] [QuasiSeparatedSpace Y]
    (K : Y.IdealSheafData) (j : X ⟶ Y) [IsOpenImmersion j] [QuasiCompact j]
    (hK : ∀ U : X.affineOpens, ((K.comap j).ideal U).FG) :
    ∃ J : Y.IdealSheafData, (∀ U : Y.affineOpens, (J.ideal U).FG) ∧
      J ≤ K ∧ J.comap j = K.comap j := by
  have : (K.comap j).sheaf.IsFiniteType := ((K.comap j).isFiniteType_sheaf_iff).2 hK
  obtain ⟨N, _, _, i, _, e', hi⟩ :=
    exists_isFiniteType_mono_restrict_iso j (K.restrictSheafIso j).inv
  -- The unit is presented as a scheme module so functorial rewriting preserves its type.
  let φ : N ⟶ (show Y.Modules from SheafOfModules.unit Y.ringCatSheaf) := i ≫ K.sheafι
  refine ⟨φ.imageIdealSheaf, φ.fg_imageIdealSheaf_ideal,
    φ.imageIdealSheaf_le_of_factor K i rfl, ?_⟩
  let e := Scheme.Modules.restrictFunctorIsoPullback j
  let ψ := (Scheme.Modules.pullback j).map φ ≫
    (Scheme.Modules.pullbackObjUnitIso j).hom
  have hψ : (e.app N).hom ≫ ψ = e'.hom ≫ (K.comap j).sheafι := by
    -- Elaborated rewriting identifies the structure-sheaf and module presentations of the unit.
    calc
      _ = (Scheme.Modules.restrictFunctor j).map φ ≫
          (Scheme.Modules.restrictUnitIso j).hom := by
        dsimp only [ψ]
        erw [← Category.assoc, ← e.hom.naturality φ, Category.assoc,
          restrictFunctorIsoPullback_unit]
      _ = e'.hom ≫ (K.comap j).sheafι := by
        dsimp only [φ]
        erw [Functor.map_comp, Category.assoc, ← K.restrictSheafIso_hom_sheafι j,
          ← Category.assoc, hi]
        simp
  -- Image ideals use the sheaf unit presentation; elaborated rewriting matches the module unit.
  erw [← φ.imageIdealSheaf_pullback j, ← ψ.imageIdealSheaf_comp_iso (e.app N), hψ,
    Modules.Hom.imageIdealSheaf_comp_iso]
  ext U s
  erw [Modules.Hom.imageIdealSheaf_ideal, Modules.Hom.mem_imageIdeal,
    ← Set.mem_range, range_sheafι_app, SetLike.mem_coe, sections_eq_ideal]
  rfl

/-- A finite-type ideal sheaf on a quasi-compact open of a qcqs scheme extends to a
finite-type ideal sheaf on the whole scheme, using the ambient ideal supplied by
`Scheme.IdealSheafData.comap_map_of_isOpenImmersion`. -/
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
    exact V.ι_preimage_self
  obtain ⟨I, hI, hIK, hIV⟩ := K.exists_fg_le_comap_eq V.ι
    (by intro U; simpa only [hKV, ideal_top, Pi.top_apply] using
      (Ideal.fg_top Γ(V.toScheme, U.val)))
  refine ⟨I, hI, le_antisymm ?_ (hK ▸ support_antitone hIK)⟩
  apply (Closeds.complOrderIso X).le_iff_le.mp
  have h := (comap_eq_top_iff I V.ι).1 (hIV.trans hKV)
  have hrange := Set.preimage_eq_univ_iff.mp
    (congrArg (fun W : V.toScheme.Opens ↦ (W : Set V.toScheme)) h)
  rw [Scheme.Opens.range_ι] at hrange
  exact hrange

end TopologicalSpace.Closeds
