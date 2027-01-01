/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomotopyCofiber.HomologySequence
import TauCeti.Algebra.Homology.AddCommGrpCat.Basic

/-!
# Mapping cones of complexes of abelian groups

Let `φ : K ⟶ L` be a morphism of homological complexes of abelian groups. An element `x` of the
mapping cone `homotopyCofiber φ` has the coordinates `fstX x` in `K` and `sndX x` in `L`. Those of
its differential are `-d (fstX x)` (`HomologicalComplex.homotopyCofiber.addCommGrpCat_d_fstX_apply`)
and `φ (fstX x) + d (sndX x)`
(`HomologicalComplex.homotopyCofiber.addCommGrpCat_d_sndX_apply`). These are the `AddCommGrpCat`
counterparts of the lemmas for complexes of modules in
`TauCeti.Algebra.Homology.ModuleCat.HomotopyCofiber`.

So a cycle of `K` and an element of `L` which bounds its image up to sign are the coordinates of a
cycle of the mapping cone
(`HomologicalComplex.homotopyCofiber.addCommGrpCat_exists_cycles_of_add_eq_zero`). The connecting
morphism `HomologicalComplex.homotopyCofiber.homologyδ` sends the class of a cycle to that of its
coordinate in `K` (`HomologicalComplex.homotopyCofiber.addCommGrpCat_homologyδ_homologyπ_eq`), and
every cycle in the class of the image arises in this way
(`HomologicalComplex.homotopyCofiber.addCommGrpCat_exists_homologyπ_eq`). Its image consists of the
classes killed by `φ` (`HomologicalComplex.homotopyCofiber.addCommGrpCat_exists_homologyδ_eq_iff`).
-/

public section

open CategoryTheory

namespace HomologicalComplex.homotopyCofiber

variable {ι : Type*} {c : ComplexShape ι} [DecidableRel c.Rel]
  {K L : HomologicalComplex AddCommGrpCat c} (φ : K ⟶ L) [HasHomotopyCofiber φ]

/-- The coordinate in `K` of the differential of an element of the mapping cone. -/
theorem addCommGrpCat_d_fstX_apply {i j k : ι} (hij : c.Rel i j) (hjk : c.Rel j k)
    (x : (homotopyCofiber φ).X i) :
    (fstX φ j k hjk).hom (((homotopyCofiber φ).d i j).hom x) =
      -(K.d j k).hom ((fstX φ i j hij).hom x) :=
  congr(($(d_fstX φ i j k hij hjk)).hom x)

/-- The coordinate in `L` of the differential of an element of the mapping cone. -/
theorem addCommGrpCat_d_sndX_apply {i j : ι} (hij : c.Rel i j) (x : (homotopyCofiber φ).X i) :
    (sndX φ j).hom (((homotopyCofiber φ).d i j).hom x) =
      (φ.f j).hom ((fstX φ i j hij).hom x) + (L.d i j).hom ((sndX φ i).hom x) :=
  congr(($(d_sndX φ i j hij)).hom x)

/-- The connecting morphism of the homology sequence of the mapping cone sends the class of a cycle
to the class of its coordinate in `K`. -/
theorem addCommGrpCat_homologyδ_homologyπ_eq (hc : ∀ j, ∃ i, c.Rel i j) {i j : ι} (hij : c.Rel i j)
    (z : (homotopyCofiber φ).cycles i) (y : K.cycles j)
    (h : (fstX φ i j hij).hom (((homotopyCofiber φ).iCycles i).hom z) = (K.iCycles j).hom y) :
    (homologyδ φ hc i j hij).hom (((homotopyCofiber φ).homologyπ i).hom z) =
      (K.homologyπ j).hom y := by
  rw [← AddCommGrpCat.comp_apply, homologyπ_homologyδ, AddCommGrpCat.comp_apply]
  congr 1
  apply addCommGrpCat_iCycles_injective
  rwa [← AddCommGrpCat.comp_apply, liftCycles_i, AddCommGrpCat.comp_apply]

/-- **Representatives with a prescribed boundary.** If the connecting morphism of the homology
sequence of the mapping cone sends the class `x` to that of the cycle `y`, then `x` is the class of
a cycle whose coordinate in `K` is `y`. -/
theorem addCommGrpCat_exists_homologyπ_eq (hc : ∀ j, ∃ i, c.Rel i j) {i j : ι} (hij : c.Rel i j)
    (x : (homotopyCofiber φ).homology i) (y : K.cycles j)
    (h : (homologyδ φ hc i j hij).hom x = (K.homologyπ j).hom y) :
    ∃ z : (homotopyCofiber φ).cycles i, ((homotopyCofiber φ).homologyπ i).hom z = x ∧
      (fstX φ i j hij).hom (((homotopyCofiber φ).iCycles i).hom z) = (K.iCycles j).hom y := by
  obtain ⟨z, rfl⟩ := addCommGrpCat_homologyπ_surjective _ i x
  obtain ⟨k, hk⟩ := hc i
  rw [← AddCommGrpCat.comp_apply, homologyπ_homologyδ, AddCommGrpCat.comp_apply, ← sub_eq_zero,
    ← map_sub, addCommGrpCat_homologyπ_eq_zero_iff _ (c.prev_eq' hij)] at h
  obtain ⟨a, ha⟩ := h
  -- Subtract the boundary of `a`, seen in the first summand of the cone.
  refine ⟨z + ((homotopyCofiber φ).toCycles k i).hom ((inlX φ i k hk).hom a), ?_, ?_⟩
  · rw [map_add, ← AddCommGrpCat.comp_apply _ ((homotopyCofiber φ).homologyπ i),
      toCycles_comp_homologyπ, AddCommGrpCat.zero_apply, add_zero]
  · have h₁ := congr(($(inlX_fstX φ i k hk)).hom a)
    rw [AddCommGrpCat.comp_apply, AddCommGrpCat.id_apply] at h₁
    simp only [map_add, map_sub, addCommGrpCat_iCycles_toCycles_apply,
      addCommGrpCat_d_fstX_apply φ hk hij, h₁, ha]
    rw [← AddCommGrpCat.comp_apply _ (K.iCycles j), liftCycles_i, AddCommGrpCat.comp_apply]
    abel

/-- **Exactness of the homology sequence of the mapping cone at `K`.** A homology class of `K` is in
the image of the connecting morphism if and only if `φ` sends it to zero. -/
theorem addCommGrpCat_exists_homologyδ_eq_iff (hc : ∀ j, ∃ i, c.Rel i j) {i j : ι}
    (hij : c.Rel i j) (x : K.homology j) :
    (∃ y : (homotopyCofiber φ).homology i, (homologyδ φ hc i j hij).hom y = x) ↔
      (homologyMap φ j).hom x = 0 :=
  ((ShortComplex.ab_exact_iff_function_exact _).1 (exact_homologyδ_homologyMap φ hc i j hij) x).symm

/-- **Cycles of the mapping cone with given coordinates.** A cycle `x` of `K` and an element `y` of
`L` with `φ x + d y = 0` are the coordinates of a cycle of the mapping cone of `φ`. -/
theorem addCommGrpCat_exists_cycles_of_add_eq_zero {i j : ι} (hij : c.Rel i j)
    (x : K.cycles j) (y : L.X i)
    (h : (φ.f j).hom ((K.iCycles j).hom x) + (L.d i j).hom y = 0) :
    ∃ z : (homotopyCofiber φ).cycles i,
      (fstX φ i j hij).hom (((homotopyCofiber φ).iCycles i).hom z) = (K.iCycles j).hom x ∧
        (sndX φ i).hom (((homotopyCofiber φ).iCycles i).hom z) = y := by
  let t := (inlX φ j i hij).hom ((K.iCycles j).hom x) + (inrX φ i).hom y
  have hf : (fstX φ i j hij).hom t = (K.iCycles j).hom x := by
    have h₁ := congr(($(inlX_fstX φ j i hij)).hom ((K.iCycles j).hom x))
    have h₂ := congr(($(inrX_fstX φ i j hij)).hom y)
    rw [AddCommGrpCat.comp_apply] at h₁ h₂
    rw [map_add, h₁, h₂]
    simp
  have hs : (sndX φ i).hom t = y := by
    have h₁ := congr(($(inlX_sndX φ j i hij)).hom ((K.iCycles j).hom x))
    have h₂ := congr(($(inrX_sndX φ i)).hom y)
    rw [AddCommGrpCat.comp_apply] at h₁ h₂
    rw [map_add, h₁, h₂]
    simp
  -- The coordinates of the differential of `t` vanish.
  have hd : (sndX φ j).hom (((homotopyCofiber φ).d i j).hom t) = 0 := by
    rw [addCommGrpCat_d_sndX_apply φ hij, hf, hs, h]
  obtain ⟨z, hz⟩ := (homotopyCofiber φ).addCommGrpCat_exists_iCycles_eq (c.next_eq' hij) t <| by
    by_cases hj : c.Rel j (c.next j)
    · have hx := congr(($(fstX_inlX_add_sndX_inrX φ j _ hj)).hom
        (((homotopyCofiber φ).d i j).hom t))
      rw [AddCommGrpCat.hom_add, _root_.add_apply, AddCommGrpCat.comp_apply,
        AddCommGrpCat.comp_apply, addCommGrpCat_d_fstX_apply φ hij, hd, hf] at hx
      simpa using hx.symm
    · have hx := congr(($(sndX_inrX φ j hj)).hom (((homotopyCofiber φ).d i j).hom t))
      rw [AddCommGrpCat.comp_apply, hd, map_zero] at hx
      exact hx.symm
  exact ⟨z, hz ▸ hf, hz ▸ hs⟩

end HomologicalComplex.homotopyCofiber
