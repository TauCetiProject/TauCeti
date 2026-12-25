/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Linear
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Homotopy

/-!
# Chain maps with a retraction up to a scalar

Let `u : K ⟶ L` be a map of complexes of `R`-modules, `R` a commutative ring, for which there is a
map `v : L ⟶ K` with `u ≫ v` chain homotopic to `r • 𝟙 K`. On homology `v ∘ u` is multiplication by
`r`, so the kernel of `u` is killed by `r`
(`Homotopy.smul_eq_zero_of_homologyMap_eq_zero`), and `u` is injective on homology when `r` is a
unit (`Homotopy.homologyMap_injective_of_isUnit`). A map of degree `d` between closed manifolds
gives such a `u` with `r = d`: the Umkehr map, with the direct map as `v`.

Such a retraction passes to a factor of `u`: if `u`, followed by an isomorphism, factors up to
homotopy through `s`, then `s` has a retraction up to the same scalar (`Homotopy.compInvComp`).
-/

public section

open CategoryTheory HomologicalComplex

namespace Homotopy

universe w u

section Factor

variable {V ι : Type*} [Category* V] [Preadditive V] {c : ComplexShape ι}
  {A B C D E : HomologicalComplex V c}

/-- If `u ≫ w` is chain homotopic to `s ≫ t` with `w` an isomorphism, and `u ≫ z` is chain homotopic
to `g`, then `s ≫ (t ≫ w⁻¹ ≫ z)` is chain homotopic to `g`. For `g = r • 𝟙` this says that a
retraction of `u` up to a scalar gives one of the factor `s`. -/
noncomputable def compInvComp {u : A ⟶ B} {w : B ⟶ D} [hw : IsIso w] {s : A ⟶ C}
    {t : C ⟶ D} (h : Homotopy (u ≫ w) (s ≫ t)) {z : B ⟶ E} {g : A ⟶ E}
    (hz : Homotopy (u ≫ z) g) :
    Homotopy (s ≫ t ≫ inv w ≫ z) g :=
  (Homotopy.ofEq (Category.assoc _ _ _).symm).trans <|
    (h.symm.compRight (inv w ≫ z)).trans <| (Homotopy.ofEq (by simp)).trans hz

end Factor

variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}
  {K L : HomologicalComplex (ModuleCat.{w} R) c} {u : K ⟶ L} {v : L ⟶ K} {r : R}

/-- If `u ≫ v` is chain homotopic to `r • 𝟙`, then `v ∘ u` is multiplication by `r` on homology. -/
theorem homologyMap_homologyMap_apply_eq_smul (h : Homotopy (u ≫ v) (r • 𝟙 K)) (i : ι)
    (α : K.homology i) :
    (homologyMap v i).hom ((homologyMap u i).hom α) = r • α := by
  have e := h.homologyMap_eq i
  rw [homologyMap_comp, homologyMap_smul, homologyMap_id] at e
  simpa using congr($(e).hom α)

/-- If `u ≫ v` is chain homotopic to `r • 𝟙`, the kernel of the map induced by `u` on homology is
killed by `r`. -/
theorem smul_eq_zero_of_homologyMap_eq_zero (h : Homotopy (u ≫ v) (r • 𝟙 K)) {i : ι}
    {α : K.homology i} (hα : (homologyMap u i).hom α = 0) : r • α = 0 := by
  rw [← h.homologyMap_homologyMap_apply_eq_smul, hα, map_zero]

/-- If `u ≫ v` is chain homotopic to `r • 𝟙` for a unit `r`, then `u` is injective on homology. -/
theorem homologyMap_injective_of_isUnit (h : Homotopy (u ≫ v) (r • 𝟙 K)) (hr : IsUnit r) (i : ι) :
    Function.Injective (homologyMap u i).hom :=
  (injective_iff_map_eq_zero _).mpr fun _ hα ↦
    hr.smul_eq_zero.mp (h.smul_eq_zero_of_homologyMap_eq_zero hα)

end Homotopy
