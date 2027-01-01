/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import TauCeti.Algebra.Homology.Homotopy
import Mathlib.CategoryTheory.Abelian.Refinements
import TauCeti.Algebra.Homology.Single.Homology

/-!
# Chain maps from a projective object placed in one degree

Let `P` be a projective object of an abelian category, placed in degree `n` of a cochain complex,
and let `L` be any cochain complex. Chain maps from `P` placed in degree `n` to `L` are determined
up to homotopy by their effect on `Hⁿ`:

* every morphism `P ⟶ Hⁿ(L)` is the cohomology of such a chain map
  (`CochainComplex.exists_homologyMap_eq_of_projective`);
* such a chain map which vanishes on `Hⁿ` is null-homotopic
  (`CochainComplex.nonempty_homotopy_zero_of_homologyMap_eq_zero`).

Both statements lift along the epimorphisms `Zⁿ(L) ⟶ Hⁿ(L)` and `Lⁿ⁻¹ ⟶ Bⁿ(L)` from the
projective `P`. No boundedness of `L` is needed. For an arbitrary object `P`, the first statement
holds for the morphisms `P ⟶ Hⁿ(L)` which lift to `Zⁿ(L)`
(`CochainComplex.exists_homologyMap_eq_comp_homologyπ`), and the second holds after an epimorphism
`B ⟶ P` (`CochainComplex.exists_epi_nonempty_homotopy_zero_of_homologyMap_eq_zero`).
-/

public section

open CategoryTheory Limits HomologicalComplex

universe v u

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C] {P : C} [Projective P]
  {L : CochainComplex C ℤ} {n : ℤ}

omit [Projective P] in
/-- Every morphism from an object `P` to the cocycles `Zⁿ(L)` is given by a chain map from `P`
placed in degree `n` to `L`, whose cohomology is the composite `P ⟶ Zⁿ(L) ⟶ Hⁿ(L)`, up to the
identification `Hⁿ(P[-n]) ≅ P`. -/
lemma exists_homologyMap_eq_comp_homologyπ (β : P ⟶ L.cycles n) :
    ∃ g : (singleFunctor C n).obj P ⟶ L,
      homologyMap g n = (singleObjHomologySelfIso _ n P).hom ≫ β ≫ L.homologyπ n := by
  refine ⟨mkHomFromSingle (β ≫ L.iCycles n) (by rintro k rfl; simp), ?_⟩
  have hc : cyclesMap (mkHomFromSingle (β ≫ L.iCycles n) (by rintro k rfl; simp)) n =
      (singleObjCyclesSelfIso _ n P).hom ≫ β := by
    exact (Iso.inv_comp_eq ..).mp (singleObjCyclesSelfIso_inv_comp_cyclesMap_mkHomFromSingle L β)
  rw [← cancel_epi (((single C _ n).obj P).homologyπ n), homologyπ_naturality, hc,
    homologyπ_singleObjHomologySelfIso_hom_assoc, Category.assoc]

/-- Every morphism from a projective object `P` to `Hⁿ(L)` is the cohomology of a chain map from
`P` placed in degree `n` to `L`, up to the identification `Hⁿ(P[-n]) ≅ P`. -/
lemma exists_homologyMap_eq_of_projective (α : P ⟶ L.homology n) :
    ∃ g : (singleFunctor C n).obj P ⟶ L,
      homologyMap g n = (singleObjHomologySelfIso _ n P).hom ≫ α := by
  simpa using exists_homologyMap_eq_comp_homologyπ (Projective.factorThru α (L.homologyπ n))

omit [Projective P] in
/-- A chain map from an object `P` placed in degree `n` which vanishes on `Hⁿ` becomes
null-homotopic after an epimorphism `B ⟶ P`. -/
lemma exists_epi_nonempty_homotopy_zero_of_homologyMap_eq_zero
    (g : (singleFunctor C n).obj P ⟶ L) (hg : homologyMap g n = 0) :
    ∃ (B : C) (π : B ⟶ P) (_ : Epi π),
      Nonempty (Homotopy ((singleFunctor C n).map π ≫ g) 0) := by
  -- `g` is given by `γ : P ⟶ Zⁿ(L)`, whose image in `Hⁿ(L)` vanishes.
  let γ : P ⟶ L.cycles n :=
    L.liftCycles ((singleObjXSelf _ n P).inv ≫ g.f n) (n + 1) (by simp) (by simp)
  have hγ : γ ≫ L.homologyπ n = 0 := by
    have h := homologyπ_naturality g n
    rw [hg, comp_zero] at h
    have hc : cyclesMap g n = (singleObjCyclesSelfIso _ n P).hom ≫ γ := by
      exact (Iso.inv_comp_eq ..).mp (singleObjCyclesSelfIso_inv_comp_cyclesMap g (n + 1) (by simp))
    rw [hc, Category.assoc] at h
    rw [← cancel_epi (singleObjCyclesSelfIso _ n P).hom, comp_zero]
    exact h.symm
  -- So `γ` lifts along `Lⁿ⁻¹ ⟶ Zⁿ(L)` after an epimorphism, which gives a null-homotopy.
  have hex : (ShortComplex.mk (L.toCycles (n - 1) n) (L.homologyπ n)
      (L.toCycles_comp_homologyπ _ _)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (L.homologyIsCokernel (n - 1) n (by simp))
  obtain ⟨B, π, hπ, y, hy⟩ := hex.exact_up_to_refinements γ hγ
  refine ⟨B, π, hπ, (nonempty_homotopy_zero_iff_of_single L (sub_add_cancel n 1) _).2 ⟨y, ?_⟩⟩
  have hf : ((singleFunctor C n).map π).f n =
      (singleObjXSelf _ n B).hom ≫ π ≫ (singleObjXSelf _ n P).inv := single_map_f_self ..
  have := hy =≫ L.iCycles n
  simpa [γ, hf] using this.symm

/-- A chain map from a projective object `P` placed in degree `n` which vanishes on `Hⁿ` is
null-homotopic. -/
lemma nonempty_homotopy_zero_of_homologyMap_eq_zero
    (g : (singleFunctor C n).obj P ⟶ L) (hg : homologyMap g n = 0) :
    Nonempty (Homotopy g 0) := by
  obtain ⟨B, π, _, ⟨h⟩⟩ := exists_epi_nonempty_homotopy_zero_of_homologyMap_eq_zero g hg
  have hs : g = (singleFunctor C n).map (Projective.factorThru (𝟙 P) π) ≫
      (singleFunctor C n).map π ≫ g := by
    rw [← Functor.map_comp_assoc, Projective.factorThru_comp, CategoryTheory.Functor.map_id,
      Category.id_comp]
  exact ⟨(Homotopy.ofEq hs).trans ((h.compLeft _).trans (Homotopy.ofEq comp_zero))⟩

end CochainComplex
