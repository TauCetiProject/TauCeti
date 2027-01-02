/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Bockstein.Endomorphism
public import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Computing Bockstein maps by division of coboundaries

For a short exact sequence identifying the first arrow with multiplication
by a scalar on the middle complex, one can divide the differential of any
lift of a reduced cycle by that scalar. Its reduction represents the
Bockstein class. Conversely each cohomology class admits such a pair of
representatives.
-/

public section

open CategoryTheory HomologicalComplex

namespace CategoryTheory.ShortComplex.ShortExact

universe v

variable {R ι : Type*} [CommRing R] {c : ComplexShape ι}
  {S : ShortComplex (HomologicalComplex (ModuleCat.{v} R) c)}
  (hS : S.ShortExact) (u : S.X₁ ⟶ S.X₂)

theorem moduleCat_bockstein_homologyπ (i j : ι) (hij : c.Rel i j)
    (z : S.X₃.cycles i) (x : S.X₂.X i) (hx : (S.g.f i).hom x = (S.X₃.iCycles i).hom z)
    (y : S.X₁.cycles j)
    (hy : (S.f.f j).hom ((S.X₁.iCycles j).hom y) = (S.X₂.d i j).hom x) :
    (hS.bockstein u i j hij).hom ((S.X₃.homologyπ i).hom z) =
      (S.X₃.homologyπ j).hom
        (HomologicalComplex.cyclesMap S.g j (HomologicalComplex.cyclesMap u j y)) := by
  rw [bockstein, ModuleCat.hom_comp, LinearMap.comp_apply,
    hS.moduleCat_δ_homologyπ i j hij z x hx y hy]
  erw [ModuleCat.comp_apply, moduleCat_homologyMap_homologyπ, moduleCat_homologyMap_homologyπ]

variable {r : R} (hu : ∀ i (x : S.X₁.X i), (S.f.f i).hom x = r • (u.f i).hom x)

include hu in
/-- Lift a class and simultaneously represent its Bockstein by a divided coboundary. -/
theorem exists_bockstein_representatives (i j : ι) (hij : c.Rel i j) (α : S.X₃.homology i) :
    ∃ (x : S.X₂.X i) (y : S.X₂.X j) (z : S.X₃.cycles i) (w : S.X₃.cycles j),
      (S.X₂.d i j).hom x = r • y ∧
      (S.g.f i).hom x = (S.X₃.iCycles i).hom z ∧
      (S.g.f j).hom y = (S.X₃.iCycles j).hom w ∧
      (S.X₃.homologyπ i).hom z = α ∧
      (hS.bockstein u i j hij).hom α = (S.X₃.homologyπ j).hom w := by
  obtain ⟨b, hb⟩ := S.X₁.moduleCat_homologyπ_surjective j ((hS.δ i j hij).hom α)
  obtain ⟨x, z, hd, hx, rfl⟩ := hS.moduleCat_exists_d_eq_of_δ_eq i j hij α b hb.symm
  refine ⟨x, (u.f j).hom ((S.X₁.iCycles j).hom b), z,
    HomologicalComplex.cyclesMap S.g j (HomologicalComplex.cyclesMap u j b),
    hd.trans (hu j _), hx, ?_, rfl, hS.moduleCat_bockstein_homologyπ u i j hij z x hx b hd.symm⟩
  erw [moduleCat_iCycles_cyclesMap_apply, moduleCat_iCycles_cyclesMap_apply]

include hu in
/-- Any pair with coboundary equal to the scalar times the second element
computes the Bockstein after reduction. -/
theorem bockstein_of_divided_coboundary [IsIso u] (i j : ι) (hij : c.Rel i j)
    (x : S.X₂.X i) (y : S.X₂.X j) (z : S.X₃.cycles i) (w : S.X₃.cycles j)
    (hd : (S.X₂.d i j).hom x = r • y)
    (hx : (S.g.f i).hom x = (S.X₃.iCycles i).hom z)
    (hy : (S.g.f j).hom y = (S.X₃.iCycles j).hom w) :
    (hS.bockstein u i j hij).hom ((S.X₃.homologyπ i).hom z) = (S.X₃.homologyπ j).hom w := by
  obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso (u.f j)).surjective y
  have he : (S.f.f j).hom a = (S.X₂.d i j).hom x := by
    erw [hu, ha, hd]
  have hc : (S.X₁.d j (c.next j)).hom a = 0 := by
    apply hS.moduleCat_injective_f_f (c.next j)
    erw [map_zero, ← HomologicalComplex.Hom.comm_apply, he, d_comp_d_apply]
  let b := S.X₁.moduleCatCyclesMk a _ rfl hc
  have hb : (S.X₁.iCycles j).hom b = a := S.X₁.iCycles_moduleCatCyclesMk _ _ _ _ _
  rw [hS.moduleCat_bockstein_homologyπ u i j hij z x hx b (by rw [hb, he])]
  congr 1
  apply S.X₃.moduleCat_iCycles_injective j
  erw [moduleCat_iCycles_cyclesMap_apply, moduleCat_iCycles_cyclesMap_apply, hb, ha, hy]

end CategoryTheory.ShortComplex.ShortExact
