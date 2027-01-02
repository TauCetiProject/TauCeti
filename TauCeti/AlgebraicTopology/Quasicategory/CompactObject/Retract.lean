/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Retract
import TauCeti.AlgebraicTopology.Quasicategory.EquivalenceCartesian
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Faces
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Join
import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration

/-!
# Retracts of compact objects in a quasicategory

Suppose a triangle has vertices `x`, `y`, `z` and long edge an equivalence. Restricting
cocones under the triangle to `x` is a trivial fibration. A section exhibits the coslice
under `x` as a retract over the base of the coslice under the first edge, which in turn
maps by a trivial fibration to the coslice under `y`. Thus any colimit preserved by mapping
out of `y` is also preserved by mapping out of `x`. In particular compact objects are closed
under retracts in the homotopy category.
-/

public section

open CategoryTheory Limits MorphismProperty Simplicial

universe w u

namespace SSet

variable {A A' B : SSet.{u}} {i : A ⟶ B} {i' : A' ⟶ B}

/-- If the long edge of a triangle is an equivalence, restriction of cocones from the
first edge to its source admits a section. -/
theorem Edge.CompStruct.isSplitEpi_coslice_map [Quasicategory B] {x y z : B _⦋0⦌}
    {e : Edge x y} {f : Edge y z} {g : Edge x z} (s : Edge.CompStruct e f g)
    (hg : g.IsEquivalence) :
    IsSplitEpi (coslice.map (stdSimplex.δ 1) (𝟙 B) (by simp) :
      coslice (yonedaEquiv.symm e.edge) ⟶ coslice (const x)) := by
  let t : Δ[2] ⟶ B := yonedaEquiv.symm s.simplex
  have he : stdSimplex.δ 2 ≫ t = yonedaEquiv.symm e.edge := by
    unfold t
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, s.d₂]
  have hl : stdSimplex.δ 1 ≫ t = yonedaEquiv.symm g.edge := by
    unfold t
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, s.d₁]
  let p :
    coslice t ⟶ coslice (yonedaEquiv.symm e.edge) :=
      coslice.map (stdSimplex.δ 2) (𝟙 B) (by simp [he])
  let r :
    coslice (yonedaEquiv.symm e.edge) ⟶ coslice (const x) :=
      coslice.map (stdSimplex.δ 1) (𝟙 B) (by simp)
  have hr : (monomorphisms SSet.{u}).rlp (p ≫ r) := by
    have h : stdSimplex.{u}.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
        stdSimplex.δ 1 ≫ stdSimplex.δ 1 := (stdSimplex.δ_comp_δ_self (i := 1)).symm
    have H := (monomorphisms SSet.{u}).rlp.comp_mem _ _
      ((coslice.map_mem_iff _ _ (show stdSimplex.δ 1 ≫ t ≫ 𝟙 B = yonedaEquiv.symm g.edge by
        simp [hl])).2 (coslice.rlp_map_of_rightAnodyneExtensions t
          rightAnodyneExtensions.δ_two_one))
      ((coslice.map_mem_iff _ _ (show stdSimplex.δ 1 ≫ yonedaEquiv.symm g.edge ≫ 𝟙 B =
        const x by simp)).2 ((Edge.isEquivalence_iff_rlp_coslice_map _).1 hg))
    simpa only [p, r, coslice.map_comp, h] using H
  have := isSplitEpi_of_rlp_monomorphisms hr
  exact IsSplitEpi.mk' ⟨section_ (p ≫ r) ≫ p, by rw [Category.assoc, IsSplitEpi.id]⟩

/-- In a triangle with invertible long edge, a weak homotopy equivalence of comma objects
under the middle vertex induces one under the first vertex. -/
theorem Edge.CompStruct.isWeakHomotopyEquivalence_comma_map [Quasicategory B]
    {x y z : B _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (s : Edge.CompStruct e f g) (hg : g.IsEquivalence) (a : A' ⟶ A) (h : a ≫ i = i')
    (hy : IsWeakHomotopyEquivalence (comma.map a h (b := y))) :
    IsWeakHomotopyEquivalence (comma.map a h (b := x)) := by
  let q : Δ[1] ⟶ B := yonedaEquiv.symm e.edge
  let r : coslice q ⟶ coslice (const x) := coslice.map (stdSimplex.δ 1) (𝟙 B) (by simp [q])
  have : IsSplitEpi r := s.isSplitEpi_coslice_map hg
  have ht : (monomorphisms SSet.{u}).rlp (coslice.map (stdSimplex.δ 0) (𝟙 B)
      (by simp [q]) : coslice q ⟶ coslice (const y)) :=
    (coslice.map_mem_iff _ _ _).2
      (coslice.rlp_map_of_rightAnodyneExtensions q rightAnodyneExtensions.δ_one_zero)
  apply (comma.isWeakHomotopyEquivalence_map_iff_of_rlp (rlp_of_isIso _ (𝟙 _))
    (Category.id_comp _) a h).2
  exact isWeakHomotopyEquivalence_pullback_map_of_retract r
    ((coslice.map_π _ _ _).trans (Category.comp_id _)) a h
    ((comma.isWeakHomotopyEquivalence_map_iff_of_rlp ht
      ((coslice.map_π _ _ _).trans (Category.comp_id _)) a h).1 hy)

open HomotopyCategory in
/-- A retract in the homotopy category of a `κ`-compact object is `κ`-compact. -/
theorem IsCardinalCompact.of_retract [Quasicategory B] {x y : B _⦋0⦌} {κ : Cardinal.{w}}
    (r : Retract (HomotopyCategory.mk x) (HomotopyCategory.mk y)) [IsCardinalCompact y κ] :
    IsCardinalCompact x κ := by
  obtain ⟨e, he⟩ := homMk_surjective r.i
  obtain ⟨f, hf⟩ := homMk_surjective r.r
  obtain ⟨s⟩ := (homMk_comp_homMk_eq_iff e f (.id x)).1
    (by rw [he, hf, r.retract, homMk_id])
  exact ⟨hasCardinalFilteredColimits y, fun _ _ _ _ _ hc ↦
    s.isWeakHomotopyEquivalence_comma_map (Edge.isEquivalence_id x) _ _
      (isWeakHomotopyEquivalence_map κ hc)⟩

end SSet
