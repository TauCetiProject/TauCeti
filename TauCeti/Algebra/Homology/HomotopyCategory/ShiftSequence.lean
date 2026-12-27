/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

/-!
# Exactness, cycles and homology of shifted cochain complexes

The shift `K⟦n⟧` of a cochain complex `K` has `K.X (i + n)` in degree `i` and differential
`(-1)ⁿ • d`. Mathlib identifies the short complex of `K⟦n⟧` in degree `i` with the short complex of
`K` in degree `n + i` (`CochainComplex.shiftShortComplexFunctorIso`). This file records the two
consequences used for degreewise arguments: exactness at `i` of `K⟦n⟧` is exactness at `n + i` of
`K`, so that shifting preserves and reflects acyclicity, and the cycles of `K⟦n⟧` in degree `i`
are the cycles of `K` in degree `n + i`. It also states the naturality of Mathlib's identification
`(K⟦n⟧).homology i ≅ K.homology (n + i)` in terms of `HomologicalComplex.homologyMap`, and deduces
that shifting preserves and reflects equality of induced maps on homology.

A morphism `f : K ⟶ L⟦n⟧` induces, for `n + a = a'`, the map
`(homologyFunctor C _ 0).shiftMap f a a' : K.homology a ⟶ L.homology a'` through Mathlib's shift
sequence of the homology functor. This file unfolds that map into `HomologicalComplex.homologyMap`,
shows that it depends on `f` only up to chain homotopy, compares Mathlib's two identifications of
the shift by `n = 0` with the identity, and records how the map induced in homology by a morphism
`U : A ⟶ B⟦s⟧` with `s = 0` behaves under conjugation by isomorphisms `A ≅ A'` and `B ≅ B'`.

## Main results

* `CochainComplex.exactAt_shift_iff`: `K⟦n⟧` is exact at `i` iff `K` is exact at `n + i`.
* `CochainComplex.acyclic_shift_iff`: `K⟦n⟧` is acyclic iff `K` is.
* `CochainComplex.shiftCyclesIso`: the isomorphism `(K⟦n⟧).cycles i ≅ K.cycles (n + i)`.
* `CochainComplex.homologyπ_homologyFunctor_shiftIso_hom_app`: the identification
  `(K⟦n⟧).homology i ≅ K.homology (n + i)` on homology classes of cycles.
* `CochainComplex.homologyMap_shift_comp_homologyFunctor_shiftIso_hom_app`: naturality of
  `(K⟦n⟧).homology i ≅ K.homology (n + i)` in `K`.
* `CochainComplex.homologyMap_shift_eq_iff`: two morphisms induce equal maps on the homology of
  the shifts in degree `i` iff they induce equal maps on homology in degree `n + i`.
* `CochainComplex.homologyFunctor_shift_map`, `CochainComplex.homologyFunctor_shiftMap_eq`: the
  shift sequence of the homology functor in terms of `HomologicalComplex.homologyMap`.
* `CochainComplex.homologyMap_comp_homologyFunctor_shiftMap_of_comm`: a commutative square with two
  morphisms of degree `n` gives a commutative square in homology.
* `Homotopy.homologyFunctor_shiftMap_eq`: homotopic morphisms of degree `n` induce the same map in
  homology.
* `CochainComplex.homologyMap_comp_homologyFunctor_shiftMap_of_homotopy`: a square with two
  morphisms of degree `n` which commutes up to homotopy gives a commutative square in homology.
* `CochainComplex.shiftFunctorZero'_eq_shiftFunctorZero'`: the degreewise identification of the
  shift by `0` with the identity is the one of a general shift.
* `CochainComplex.homologyMap_conj_eq_of_shiftFunctorZero'`,
  `CochainComplex.homologyMap_conj_comp_eq_smul_of_shiftFunctorZero'`: conjugating a morphism of
  degree zero by isomorphisms conjugates the map it induces in homology.
-/

public section

open CategoryTheory

namespace CochainComplex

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

/-- For cochain complexes, the two identifications of the shift by `s = 0` with the identity, the
one given degreewise and the one of a general shift, agree. -/
theorem shiftFunctorZero'_eq_shiftFunctorZero' {s : ℤ} (hs : s = 0) :
    CochainComplex.shiftFunctorZero' C s hs =
      CategoryTheory.shiftFunctorZero' (CochainComplex C ℤ) s hs := by
  subst hs
  rw [shiftFunctorZero'_eq_shiftFunctorZero, CochainComplex.shiftFunctorZero_eq]

variable [CategoryWithHomology C]

/-- The cycles of `K⟦n⟧` in degree `i` are the cycles of `K` in degree `i' = n + i`. -/
noncomputable def shiftCyclesIso (n i i' : ℤ) (hi : n + i = i') :
    (K⟦n⟧).cycles i ≅ K.cycles i' :=
  ShortComplex.cyclesMapIso ((shiftShortComplexFunctorIso C n i i' hi).app K)

/-- The isomorphism `CochainComplex.shiftCyclesIso` is the map on cycles induced by the
isomorphism of short complexes `shiftShortComplexFunctorIso`. -/
lemma shiftCyclesIso_hom (n i i' : ℤ) (hi : n + i = i') :
    (K.shiftCyclesIso n i i' hi).hom =
      ShortComplex.cyclesMap ((shiftShortComplexFunctorIso C n i i' hi).hom.app K) :=
  (rfl)

/-- The isomorphism `CochainComplex.shiftCyclesIso` commutes with the inclusions of the cycles,
up to the identification `(K⟦n⟧).X i = K.X (i + n)`. -/
@[reassoc (attr := simp)]
lemma shiftCyclesIso_hom_iCycles (n i i' : ℤ) (hi : n + i = i') :
    (K.shiftCyclesIso n i i' hi).hom ≫ K.iCycles i' =
      (K⟦n⟧).iCycles i ≫ (K.shiftFunctorObjXIso n i i' (by lia)).hom := by
  refine (ShortComplex.cyclesMap_i ((shiftShortComplexFunctorIso C n i i' hi).hom.app K)).trans ?_
  simp [shiftShortComplexFunctorIso]
  -- `CategoryTheory.shiftFunctor` on cochain complexes is `CochainComplex.shiftFunctor`, and
  -- `HomologicalComplex.iCycles` is the inclusion of the cycles of `HomologicalComplex.sc`.
  rfl

/-- The isomorphism `CochainComplex.shiftCyclesIso` is natural in the complex. -/
@[reassoc]
lemma shiftCyclesIso_hom_naturality {L : CochainComplex C ℤ} (φ : K ⟶ L) (n i i' : ℤ)
    (hi : n + i = i') :
    HomologicalComplex.cyclesMap (φ⟦n⟧') i ≫ (L.shiftCyclesIso n i i' hi).hom =
      (K.shiftCyclesIso n i i' hi).hom ≫ HomologicalComplex.cyclesMap φ i' := by
  rw [← cancel_mono (L.iCycles i')]
  obtain rfl : i' = i + n := by lia
  simp [CochainComplex.shiftFunctor_map_f']

/-- The identification `(K⟦n⟧).homology i ≅ K.homology i'` of the shift sequence of the homology
functor sends the class of a cycle of `K⟦n⟧` in degree `i` to the class of the corresponding cycle
of `K` in degree `i' = n + i` (`CochainComplex.shiftCyclesIso`). -/
@[reassoc (attr := simp)]
lemma homologyπ_homologyFunctor_shiftIso_hom_app (n i i' : ℤ) (hi : n + i = i') :
    (K⟦n⟧).homologyπ i ≫
        ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftIso n i i' hi).hom.app
          K =
      (K.shiftCyclesIso n i i' hi).hom ≫ K.homologyπ i' :=
  -- The identification is the map on homology induced by `shiftShortComplexFunctorIso`
  -- (`CochainComplex.ShiftSequence.shiftIso_hom_app`), and the homology class of a cycle is
  -- natural for maps of short complexes.
  ((congrArg _ (ShiftSequence.shiftIso_hom_app n i i' hi K)).trans
    (ShortComplex.homologyπ_naturality _)).trans
      (congrArg (· ≫ _) (shiftCyclesIso_hom K n i i' hi).symm)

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

/-- Two morphisms of cochain complexes induce the same map on homology in degree `i` after shifting
by `n` exactly when they induce the same map on homology in degree `i' = n + i`. -/
lemma homologyMap_shift_eq_iff {L : CochainComplex C ℤ} (u v : K ⟶ L) (n i i' : ℤ)
    (hi : n + i = i') :
    HomologicalComplex.homologyMap (u⟦n⟧') i = HomologicalComplex.homologyMap (v⟦n⟧') i ↔
      HomologicalComplex.homologyMap u i' = HomologicalComplex.homologyMap v i' := by
  rw [← cancel_mono
      (((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftIso n i i' hi).hom.app L),
    homologyMap_shift_comp_homologyFunctor_shiftIso_hom_app,
    homologyMap_shift_comp_homologyFunctor_shiftIso_hom_app, cancel_epi]

/-! ### Maps of degree `n` in homology -/

section ShiftMap

open HomologicalComplex

/-- The functor in degree `a` of the shift sequence of the homology functor maps a morphism to the
map it induces in homology in degree `a`. -/
@[simp]
theorem homologyFunctor_shift_map (a : ℤ) {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    ((homologyFunctor C (ComplexShape.up ℤ) 0).shift a).map f = homologyMap f a :=
  rfl

/-- The map `K.homology a ⟶ L.homology a'` induced by a morphism `f : K ⟶ L⟦n⟧` is the map induced
by `f` in homology in degree `a`, followed by the identification
`(L⟦n⟧).homology a ≅ L.homology a'`. -/
theorem homologyFunctor_shiftMap_eq {K L : CochainComplex C ℤ} {n : ℤ} (f : K ⟶ L⟦n⟧)
    (a a' : ℤ) (ha' : n + a = a') :
    (homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap f a a' ha' =
      homologyMap f a ≫
        ((homologyFunctor C (ComplexShape.up ℤ) 0).shiftIso n a a' ha').hom.app L :=
  rfl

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
  rw [← homologyFunctor_shift_map, ← homologyFunctor_shift_map, ← Functor.shiftMap_comp', h,
    Functor.shiftMap_comp]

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
theorem homologyMap_comp_homologyFunctor_shiftMap_of_homotopy {K K' L L' : CochainComplex C ℤ}
    {n : ℤ} {α : K ⟶ K'} {β : L ⟶ L'} {f : K ⟶ L⟦n⟧} {g : K' ⟶ L'⟦n⟧}
    (h : Homotopy (α ≫ g) (f ≫ β⟦n⟧')) (a a' : ℤ) (ha' : n + a = a') :
    homologyMap α a ≫ (homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap g a a' ha' =
      (homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap f a a' ha' ≫ homologyMap β a' := by
  rw [← homologyFunctor_shift_map, ← homologyFunctor_shift_map, ← Functor.shiftMap_comp',
    h.homologyFunctor_shiftMap_eq, Functor.shiftMap_comp]

variable {A A' B B' : CochainComplex C ℤ} (e₁ : A ≅ A') (e₀ : B ≅ B') {s : ℤ} (hs : s = 0)
  (U : A ⟶ B⟦s⟧)

/-- If `U : A ⟶ B⟦s⟧`, with `s = 0`, is in homology a morphism `a : A ⟶ B`, then its conjugate by
isomorphisms `A ≅ A'` and `B ≅ B'` is in homology the conjugate `a'` of `a`. -/
theorem homologyMap_conj_eq_of_shiftFunctorZero' (a : A ⟶ B) (a' : A' ⟶ B')
    (ha : e₁.hom ≫ a' = a ≫ e₀.hom) (n : ℤ)
    (hU : homologyMap U n = homologyMap
      (a ≫ (CategoryTheory.shiftFunctorZero' (CochainComplex C ℤ) s hs).inv.app B) n) :
    homologyMap (e₁.inv ≫ U ≫ e₀.hom⟦s⟧') n = homologyMap
      (a' ≫ (CategoryTheory.shiftFunctorZero' (CochainComplex C ℤ) s hs).inv.app B') n := by
  rw [homologyMap_comp, homologyMap_comp, hU, ← homologyMap_comp, ← homologyMap_comp]
  congr 1
  rw [Iso.inv_comp_eq, reassoc_of% ha, Category.assoc,
    ← (CategoryTheory.shiftFunctorZero' (CochainComplex C ℤ) s hs).inv.naturality e₀.hom,
    Functor.id_map]

/-- If `U : A ⟶ B⟦s⟧`, with `s = 0`, followed by `d : B ⟶ A` is multiplication by `r` in homology,
then so is the conjugate of `U` by isomorphisms `A ≅ A'` and `B ≅ B'` followed by that of `d`. -/
theorem homologyMap_conj_comp_eq_smul_of_shiftFunctorZero' {R : Type*} [Semiring R] [Linear R C]
    (d : B ⟶ A) (d' : B' ⟶ A') (hd : d ≫ e₁.hom = e₀.hom ≫ d') (r : R) (n : ℤ)
    (hr : homologyMap (U ≫ (CochainComplex.shiftFunctorZero' C s hs).hom.app B ≫ d) n =
      r • 𝟙 _) :
    homologyMap ((e₁.inv ≫ U ≫ e₀.hom⟦s⟧') ≫
      (CategoryTheory.shiftFunctorZero' (CochainComplex C ℤ) s hs).hom.app B' ≫ d') n =
        r • 𝟙 _ := by
  have h : (e₁.inv ≫ U ≫ e₀.hom⟦s⟧') ≫
      (CategoryTheory.shiftFunctorZero' (CochainComplex C ℤ) s hs).hom.app B' ≫ d' =
      e₁.inv ≫ (U ≫ (CochainComplex.shiftFunctorZero' C s hs).hom.app B ≫ d) ≫ e₁.hom := by
    rw [shiftFunctorZero'_eq_shiftFunctorZero', Category.assoc, Category.assoc,
      NatTrans.naturality_assoc, Functor.id_map, Category.assoc, Category.assoc, hd]
  rw [h, homologyMap_comp, homologyMap_comp, hr, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, ← homologyMap_comp, e₁.inv_hom_id, homologyMap_id]

end ShiftMap

end CochainComplex
