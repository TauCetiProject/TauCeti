/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import TauCeti.CategoryTheory.Shift.ShiftMap

/-!
# Exactness, cycles and homology of shifted cochain complexes

The shift `K⟦n⟧` of a cochain complex `K` has `K.X (i + n)` in degree `i` and differential
`(-1)ⁿ • d`. Mathlib identifies the short complex of `K⟦n⟧` in degree `i` with the short complex of
`K` in degree `n + i` (`CochainComplex.shiftShortComplexFunctorIso`). This file records the
consequences used for degreewise arguments: exactness at `i` of `K⟦n⟧` is exactness at `n + i` of
`K`, so that shifting preserves and reflects acyclicity, the cycles of `K⟦n⟧` in degree `i` are the
cycles of `K` in degree `n + i`, and shifting preserves and reflects equality of induced maps on
homology. It also states the naturality of Mathlib's identification
`(K⟦n⟧).homology i ≅ K.homology (n + i)` in terms of `HomologicalComplex.homologyMap`, and compares
Mathlib's two identifications of the shift by `s = 0` with the identity.

A morphism `f : K ⟶ L⟦n⟧` induces, for `n + a = a'`, the map
`(homologyFunctor C _ 0).shiftMap f a a' : K.homology a ⟶ L.homology a'` through Mathlib's shift
sequence of the homology functor. This file unfolds that map into `HomologicalComplex.homologyMap`
and shows that it depends on `f` only up to chain homotopy.

## Main results

* `CochainComplex.shiftFunctorZero'_eq`: the general zero-shift isomorphism agrees with the
  degreewise one.
* `CochainComplex.exactAt_shift_iff`: `K⟦n⟧` is exact at `i` iff `K` is exact at `n + i`.
* `CochainComplex.acyclic_shift_iff`: `K⟦n⟧` is acyclic iff `K` is.
* `CochainComplex.shiftCyclesIso`: the isomorphism `(K⟦n⟧).cycles i ≅ K.cycles (n + i)`.
* `CochainComplex.homologyMap_shift_eq_iff`: two morphisms induce equal maps on the homology of
  the shifts in degree `i` iff they induce equal maps on homology in degree `n + i`.
* `CochainComplex.homologyπ_homologyFunctor_shiftIso_hom_app`: the identification
  `(K⟦n⟧).homology i ≅ K.homology (n + i)` on homology classes of cycles.
* `CochainComplex.homologyMap_shift_comp_homologyFunctor_shiftIso_hom_app`: naturality of
  `(K⟦n⟧).homology i ≅ K.homology (n + i)` in `K`.
* `CochainComplex.homologyFunctor_shift_map`, `CochainComplex.homologyFunctor_shiftMap_eq`: the
  shift sequence of the homology functor in terms of `HomologicalComplex.homologyMap`.
* `CochainComplex.homologyMap_comp_homologyFunctor_shiftMap_of_comm`: a commutative square with two
  morphisms of degree `n` gives a commutative square in homology.
* `Homotopy.homologyFunctor_shiftMap_eq`: homotopic morphisms of degree `n` induce the same map in
  homology.
* `CochainComplex.homologyMap_comp_homologyFunctor_shiftMap_of_homotopy`: a square with two
  morphisms of degree `n` which commutes up to homotopy gives a commutative square in homology.
-/

public section

open CategoryTheory

namespace CochainComplex

/-- For cochain complexes, the general zero-shift isomorphism `CategoryTheory.shiftFunctorZero'`
agrees with the degreewise one `CochainComplex.shiftFunctorZero'`. -/
lemma shiftFunctorZero'_eq (C : Type*) [Category* C] [Preadditive C] (s : ℤ) (hs : s = 0) :
    CategoryTheory.shiftFunctorZero' (CochainComplex C ℤ) s hs =
      CochainComplex.shiftFunctorZero' C s hs := by
  subst hs
  rw [shiftFunctorZero'_eq_shiftFunctorZero, CochainComplex.shiftFunctorZero_eq]

variable {C : Type*} [Category* C] [Preadditive C] (K : CochainComplex C ℤ)

/-- The shift `K⟦n⟧` is exact in degree `i` exactly when `K` is exact in degree `i' = n + i`. -/
lemma exactAt_shift_iff (n i i' : ℤ) (hi : n + i = i') :
    (K⟦n⟧).ExactAt i ↔ K.ExactAt i' :=
  ShortComplex.exact_iff_of_iso ((shiftShortComplexFunctorIso C n i i' hi).app K)

/-- A shift of a cochain complex is acyclic exactly when the complex is. -/
@[simp]
lemma acyclic_shift_iff (n : ℤ) : (K⟦n⟧).Acyclic ↔ K.Acyclic :=
  ⟨fun h i ↦ (K.exactAt_shift_iff n (i - n) i (by lia)).1 (h _),
    fun h i ↦ (K.exactAt_shift_iff n i (n + i) rfl).2 (h _)⟩

/-- The cycles of `K⟦n⟧` in degree `i` are the cycles of `K` in degree `i' = n + i`. -/
noncomputable def shiftCyclesIso (n i i' : ℤ) (hi : n + i = i')
    [(K⟦n⟧).HasHomology i] [K.HasHomology i'] :
    (K⟦n⟧).cycles i ≅ K.cycles i' :=
  ShortComplex.cyclesMapIso (S₁ := (K⟦n⟧).sc i) (S₂ := K.sc i')
    ((shiftShortComplexFunctorIso C n i i' hi).app K)

/-- The forward morphism of `CochainComplex.shiftCyclesIso` is the map on cycles induced by the
isomorphism of short complexes `shiftShortComplexFunctorIso`. -/
lemma shiftCyclesIso_hom (n i i' : ℤ) (hi : n + i = i')
    [(K⟦n⟧).HasHomology i] [K.HasHomology i'] :
    (K.shiftCyclesIso n i i' hi).hom =
      ShortComplex.cyclesMap (S₁ := (K⟦n⟧).sc i) (S₂ := K.sc i')
        ((shiftShortComplexFunctorIso C n i i' hi).hom.app K) :=
  (rfl)

/-- The inverse morphism of `CochainComplex.shiftCyclesIso` is the map on cycles induced by the
inverse of `shiftShortComplexFunctorIso`. -/
lemma shiftCyclesIso_inv (n i i' : ℤ) (hi : n + i = i')
    [(K⟦n⟧).HasHomology i] [K.HasHomology i'] :
    (K.shiftCyclesIso n i i' hi).inv =
      ShortComplex.cyclesMap (S₁ := K.sc i') (S₂ := (K⟦n⟧).sc i)
        ((shiftShortComplexFunctorIso C n i i' hi).inv.app K) :=
  (rfl)

/-- The isomorphism `CochainComplex.shiftCyclesIso` commutes with the inclusions of the cycles,
up to the identification `(K⟦n⟧).X i ≅ K.X i'`. -/
@[reassoc (attr := simp)]
lemma shiftCyclesIso_hom_iCycles (n i i' : ℤ) (hi : n + i = i')
    [(K⟦n⟧).HasHomology i] [K.HasHomology i'] :
    (K.shiftCyclesIso n i i' hi).hom ≫ K.iCycles i' =
      (K⟦n⟧).iCycles i ≫ (K.shiftFunctorObjXIso n i i' (by lia)).hom := by
  refine (ShortComplex.cyclesMap_i (S₁ := (K⟦n⟧).sc i) (S₂ := K.sc i')
    ((shiftShortComplexFunctorIso C n i i' hi).hom.app K)).trans ?_
  simp [shiftShortComplexFunctorIso]
  -- `CategoryTheory.shiftFunctor` on cochain complexes is `CochainComplex.shiftFunctor`, and
  -- `HomologicalComplex.iCycles` is the inclusion of the cycles of `HomologicalComplex.sc`.
  rfl

/-- The inverse of `CochainComplex.shiftCyclesIso` commutes with the inclusions of the cycles,
up to the identification `K.X i' ≅ (K⟦n⟧).X i`. -/
@[reassoc (attr := simp)]
lemma shiftCyclesIso_inv_iCycles (n i i' : ℤ) (hi : n + i = i')
    [(K⟦n⟧).HasHomology i] [K.HasHomology i'] :
    (K.shiftCyclesIso n i i' hi).inv ≫ (K⟦n⟧).iCycles i =
      K.iCycles i' ≫ (K.shiftFunctorObjXIso n i i' (by lia)).inv := by
  rw [Iso.inv_comp_eq, shiftCyclesIso_hom_iCycles_assoc, Iso.hom_inv_id, Category.comp_id]

/-- The isomorphism `CochainComplex.shiftCyclesIso` is natural in the complex. -/
@[reassoc]
lemma shiftCyclesIso_hom_naturality {L : CochainComplex C ℤ} (φ : K ⟶ L) (n i i' : ℤ)
    (hi : n + i = i') [(K⟦n⟧).HasHomology i] [K.HasHomology i']
    [(L⟦n⟧).HasHomology i] [L.HasHomology i'] :
    HomologicalComplex.cyclesMap (φ⟦n⟧') i ≫ (L.shiftCyclesIso n i i' hi).hom =
      (K.shiftCyclesIso n i i' hi).hom ≫ HomologicalComplex.cyclesMap φ i' := by
  rw [← cancel_mono (L.iCycles i')]
  obtain rfl : i' = i + n := by lia
  simp [CochainComplex.shiftFunctor_map_f']

/-- Two morphisms of cochain complexes induce the same map on homology in degree `i` after shifting
by `n` exactly when they induce the same map on homology in degree `i' = n + i`. -/
lemma homologyMap_shift_eq_iff {L : CochainComplex C ℤ} (u v : K ⟶ L) (n i i' : ℤ)
    (hi : n + i = i') [(K⟦n⟧).HasHomology i] [K.HasHomology i']
    [(L⟦n⟧).HasHomology i] [L.HasHomology i'] :
    HomologicalComplex.homologyMap (u⟦n⟧') i = HomologicalComplex.homologyMap (v⟦n⟧') i ↔
      HomologicalComplex.homologyMap u i' = HomologicalComplex.homologyMap v i' := by
  -- `HasHomology` is only assumed for `(K⟦n⟧).sc i`, `K.sc i'`, `(L⟦n⟧).sc i`, and `L.sc i'`
  -- (so `homologyFunctor`'s `shiftIso` naturality is unavailable). The ascriptions identify
  -- `(shiftFunctor C n ⋙ shortComplexFunctor C _ i).obj K` with `(K⟦n⟧).sc i` (via
  -- `CategoryTheory.shiftFunctor` = `CochainComplex.shiftFunctor`) so typeclass synthesis finds
  -- the local `HasHomology` instances.
  let eK : (K⟦n⟧).sc i ≅ K.sc i' := (shiftShortComplexFunctorIso C n i i' hi).app K
  let eL : (L⟦n⟧).sc i ≅ L.sc i' := (shiftShortComplexFunctorIso C n i i' hi).app L
  have nat (φ : K ⟶ L) :
      HomologicalComplex.homologyMap (φ⟦n⟧') i ≫ (ShortComplex.homologyMapIso eL).hom =
        (ShortComplex.homologyMapIso eK).hom ≫ HomologicalComplex.homologyMap φ i' := by
    have hnat : (HomologicalComplex.shortComplexFunctor C (ComplexShape.up ℤ) i).map (φ⟦n⟧') ≫
        eL.hom = eK.hom ≫ (HomologicalComplex.shortComplexFunctor C (ComplexShape.up ℤ) i').map φ :=
      (shiftShortComplexFunctorIso C n i i' hi).hom.naturality φ
    simp only [HomologicalComplex.homologyMap, ShortComplex.homologyMapIso_hom,
      ← ShortComplex.homologyMap_comp, hnat]
  rw [← cancel_mono (ShortComplex.homologyMapIso eL).hom, nat u, nat v, cancel_epi]

variable [CategoryWithHomology C]

/-- The identification `(K⟦n⟧).homology i ≅ K.homology i'` of the shift sequence of the homology
functor sends the class of a cycle of `K⟦n⟧` in degree `i` to the class of the corresponding cycle
of `K` in degree `i' = n + i` (`CochainComplex.shiftCyclesIso`). -/
@[reassoc (attr := simp)]
lemma homologyπ_homologyFunctor_shiftIso_hom_app (n i i' : ℤ) (hi : n + i = i') :
    (K⟦n⟧).homologyπ i ≫
        ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftIso n i i' hi).hom.app
          K =
      (K.shiftCyclesIso n i i' hi).hom ≫ K.homologyπ i' := by
  -- The `ShiftSequence` instance's `shiftIso` field is `CochainComplex.ShiftSequence.shiftIso`,
  -- which is the homology map of `shiftShortComplexFunctorIso`
  -- (`CochainComplex.ShiftSequence.shiftIso_hom_app`). Identifying
  -- `(shiftFunctor C n ⋙ shortComplexFunctor C _ i).obj K` with `(K⟦n⟧).sc i`, naturality of
  -- `ShortComplex.homologyπ` gives the result.
  dsimp only [Functor.shiftIso, Functor.ShiftSequence.shiftIso]
  rw [ShiftSequence.shiftIso_hom_app, shiftCyclesIso_hom]
  exact ShortComplex.homologyπ_naturality (S₁ := (K⟦n⟧).sc i) (S₂ := K.sc i')
    ((shiftShortComplexFunctorIso C n i i' hi).hom.app K)

/-- The identification `(K⟦n⟧).homology i ≅ K.homology i'` of the shift sequence of the homology
functor is natural in the complex. The shifted homology functor
`(homologyFunctor C (up ℤ) 0).shift i` is `homologyFunctor C (up ℤ) i`
(`CochainComplex.homologyFunctor_shift`), so this is
`CategoryTheory.Functor.shiftIso_hom_naturality` stated with `HomologicalComplex.homologyMap`. -/
@[reassoc]
lemma homologyMap_shift_comp_homologyFunctor_shiftIso_hom_app {L : CochainComplex C ℤ}
    (φ : K ⟶ L) (n i i' : ℤ) (hi : n + i = i') :
    HomologicalComplex.homologyMap (φ⟦n⟧') i ≫
        ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftIso n i i' hi).hom.app
          L =
      ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftIso n i i' hi).hom.app
          K ≫ HomologicalComplex.homologyMap φ i' :=
  (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftIso_hom_naturality n i i' hi φ

/-! ### Maps of degree `n` in homology -/

section ShiftMap

open HomologicalComplex

/-- The functor in degree `a` of the shift sequence of the homology functor maps a morphism to the
map it induces in homology in degree `a`. -/
@[simp]
theorem homologyFunctor_shift_map (a : ℤ) {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    ((homologyFunctor C (ComplexShape.up ℤ) 0).shift a).map f = homologyMap f a :=
  (rfl)

/-- The map `K.homology a ⟶ L.homology a'` induced by a morphism `f : K ⟶ L⟦n⟧` is the map induced
by `f` in homology in degree `a`, followed by the identification
`(L⟦n⟧).homology a ≅ L.homology a'`. -/
theorem homologyFunctor_shiftMap_eq {K L : CochainComplex C ℤ} {n : ℤ} (f : K ⟶ L⟦n⟧)
    (a a' : ℤ) (ha' : n + a = a') :
    (homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap f a a' ha' =
      homologyMap f a ≫
        ((homologyFunctor C (ComplexShape.up ℤ) 0).shiftIso n a a' ha').hom.app L :=
  (rfl)

/-- **Morphisms of degree `n` which commute with cochain maps do so in homology**: a square
`α ≫ g = f ≫ β⟦n⟧'` formed by `f : K ⟶ L⟦n⟧` and `g : K' ⟶ L'⟦n⟧` gives a commutative square formed
by the maps `K.homology a ⟶ L.homology a'` and `K'.homology a ⟶ L'.homology a'` which `f` and `g`
induce. -/
@[reassoc]
theorem homologyMap_comp_homologyFunctor_shiftMap_of_comm {K K' L L' : CochainComplex C ℤ} {n : ℤ}
    {α : K ⟶ K'} {β : L ⟶ L'} {f : K ⟶ L⟦n⟧} {g : K' ⟶ L'⟦n⟧} (h : α ≫ g = f ≫ β⟦n⟧')
    (a a' : ℤ) (ha' : n + a = a') :
    homologyMap α a ≫ (homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap g a a' ha' =
      (homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap f a a' ha' ≫ homologyMap β a' := by
  rw [← homologyFunctor_shift_map, ← homologyFunctor_shift_map]
  exact (homologyFunctor C (ComplexShape.up ℤ) 0).shift_map_comp_shiftMap_of_map_eq a a' ha'
    (congrArg _ h)

/-- Homotopic morphisms `K ⟶ L⟦n⟧` induce the same map `K.homology a ⟶ L.homology a'`. -/
theorem _root_.Homotopy.homologyFunctor_shiftMap_eq {K L : CochainComplex C ℤ} {n : ℤ}
    {f g : K ⟶ L⟦n⟧} (h : Homotopy f g) (a a' : ℤ) (ha' : n + a = a') :
    (homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap f a a' ha' =
      (homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap g a a' ha' := by
  rw [CochainComplex.homologyFunctor_shiftMap_eq, CochainComplex.homologyFunctor_shiftMap_eq,
    h.homologyMap_eq]

/-- **Morphisms of degree `n` which commute with cochain maps up to homotopy do so in homology**:
the form of `CochainComplex.homologyMap_comp_homologyFunctor_shiftMap_of_comm` for a square formed
by `f : K ⟶ L⟦n⟧` and `g : K' ⟶ L'⟦n⟧` which commutes up to homotopy. -/
@[reassoc]
theorem homologyMap_comp_homologyFunctor_shiftMap_of_homotopy {K K' L L' : CochainComplex C ℤ}
    {n : ℤ} {α : K ⟶ K'} {β : L ⟶ L'} {f : K ⟶ L⟦n⟧} {g : K' ⟶ L'⟦n⟧}
    (h : Homotopy (α ≫ g) (f ≫ β⟦n⟧')) (a a' : ℤ) (ha' : n + a = a') :
    homologyMap α a ≫ (homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap g a a' ha' =
      (homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap f a a' ha' ≫ homologyMap β a' := by
  rw [← homologyFunctor_shift_map, ← homologyFunctor_shift_map]
  exact (homologyFunctor C (ComplexShape.up ℤ) 0).shift_map_comp_shiftMap_of_map_eq a a' ha'
    (by rw [homologyFunctor_shift_map, homologyFunctor_shift_map]; exact h.homologyMap_eq a)

end ShiftMap

end CochainComplex
