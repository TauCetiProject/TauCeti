/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Composites of maps induced in homology

Mathlib's `HomologicalComplex.homologyMap_comp` says that the map induced in homology by a composite
of two morphisms of complexes is the composite of the induced maps. This file records the
consequences for a composite of three morphisms, including replacing the middle one by a morphism
with the same map in homology, and for a commuting square of complexes followed by a square which
commutes only in homology.

The statements are about arbitrary composable morphisms, with the commutativity as a hypothesis.
They can therefore be applied as terms when the objects at which the morphisms meet agree only by
unfolding definitions, where rewriting with `HomologicalComplex.homologyMap_comp` fails.

## Main results

* `HomologicalComplex.homologyMap_comp_comp_eq_of_comp_eq`: if `φ ≫ ψ ≫ χ = ω`, the maps induced by
  `φ`, `ψ` and `χ` compose to the one induced by `ω`.
* `HomologicalComplex.homologyMap_comp_comp_congr`: if `ψ` and `ψ'` induce the same map in homology,
  so do `φ ≫ ψ ≫ χ` and `φ ≫ ψ' ≫ χ`.
* `HomologicalComplex.homologyMap_comp_eq_of_comp_eq_of_homologyMap_comp_eq`: a commuting square
  followed by a square commuting in homology commutes in homology.
-/

public section

open CategoryTheory Limits

namespace HomologicalComplex

variable {C ι : Type*} [Category* C] [HasZeroMorphisms C] {c : ComplexShape ι}

/-- If `φ ≫ ψ ≫ χ = ω`, then the composite of the maps induced by `φ`, `ψ` and `χ` in homology is
the map induced by `ω`. -/
lemma homologyMap_comp_comp_eq_of_comp_eq {K₁ K₂ K₃ K₄ : HomologicalComplex C c} {φ : K₁ ⟶ K₂}
    {ψ : K₂ ⟶ K₃} {χ : K₃ ⟶ K₄} {ω : K₁ ⟶ K₄} (h : φ ≫ ψ ≫ χ = ω) (i : ι) [K₁.HasHomology i]
    [K₂.HasHomology i] [K₃.HasHomology i] [K₄.HasHomology i] :
    homologyMap φ i ≫ homologyMap ψ i ≫ homologyMap χ i = homologyMap ω i := by
  rw [← homologyMap_comp, ← homologyMap_comp, h]

/-- If `ψ` and `ψ'` induce the same map in homology, then so do their composites `φ ≫ ψ ≫ χ` and
`φ ≫ ψ' ≫ χ` with fixed morphisms on both sides. -/
lemma homologyMap_comp_comp_congr {K₁ K₂ K₃ K₄ : HomologicalComplex C c} (φ : K₁ ⟶ K₂)
    {ψ ψ' : K₂ ⟶ K₃} (χ : K₃ ⟶ K₄) {i : ι} [K₁.HasHomology i] [K₂.HasHomology i]
    [K₃.HasHomology i] [K₄.HasHomology i] (h : homologyMap ψ i = homologyMap ψ' i) :
    homologyMap (φ ≫ ψ ≫ χ) i = homologyMap (φ ≫ ψ' ≫ χ) i := by
  simp only [homologyMap_comp, h]

/-- If the square `a ≫ s = b ≫ m ≫ a'` commutes, and `d ≫ e` and `s ≫ d'` induce the same map in
homology, then the maps induced by `a ≫ d` and `e` compose to the same map as those induced by `b`,
`m` and `a' ≫ d'`. -/
lemma homologyMap_comp_eq_of_comp_eq_of_homologyMap_comp_eq
    {K K' L M M' N P : HomologicalComplex C c} {a : K ⟶ K'} {d : K' ⟶ L} {e : L ⟶ P}
    {b : K ⟶ M} {m : M ⟶ M'} {a' : M' ⟶ N} {d' : N ⟶ P} {s : K' ⟶ N}
    (hsq : a ≫ s = b ≫ m ≫ a') {i : ι} [K.HasHomology i] [K'.HasHomology i] [L.HasHomology i]
    [M.HasHomology i] [M'.HasHomology i] [P.HasHomology i]
    (h : homologyMap (d ≫ e) i = homologyMap (s ≫ d') i) :
    homologyMap (a ≫ d) i ≫ homologyMap e i =
      homologyMap b i ≫ homologyMap m i ≫ homologyMap (a' ≫ d') i := by
  rw [homologyMap_comp_comp_eq_of_comp_eq (ω := a ≫ s ≫ d') (by rw [reassoc_of% hsq]),
    ← homologyMap_comp, Category.assoc, homologyMap_comp, h, ← homologyMap_comp]

end HomologicalComplex
