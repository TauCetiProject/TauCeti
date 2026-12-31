/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero

import TauCeti.CategoryTheory.Exact.KernelCokernelPair

/-!
# Additive functions on object properties

Let `C` be a category with zero morphisms, `P : ObjectProperty C` a property containing a zero
object and closed under isomorphisms, and `v : C → G` a function into an abelian group that is
additive on short exact sequences whose terms lie in `P`
(`CategoryTheory.ObjectProperty.IsAdditiveOn`):

```text
v S.X₂ = v S.X₁ + v S.X₃.
```

Then `v` vanishes on every zero object
(`CategoryTheory.ObjectProperty.IsAdditiveOn.eq_zero_of_isZero`), takes equal values on
isomorphic objects in `P` (`CategoryTheory.ObjectProperty.IsAdditiveOn.eq_of_iso`), and reduces
a sum over a finset to a single term when all other terms vanish
(`CategoryTheory.ObjectProperty.IsAdditiveOn.eq_sum_of_isZero`). That `v` vanishes on a zero object
which satisfies `P` needs no closure condition on `P`
(`CategoryTheory.ObjectProperty.IsAdditiveOn.eq_zero_of_isZero_of_prop`).

For a fully faithful functor `F : B ⥤ C`, a function on the objects of `B` which is invariant under
isomorphisms and additive on the short complexes that `F` sends to short exact sequences extends to
a function on `C` which is additive on the essential image of `F`
(`CategoryTheory.Functor.exists_isAdditiveOn_essImage`).
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.ObjectProperty

section IsAdditiveOn

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] (P : ObjectProperty C)
  {G : Type*} [AddCommGroup G] (v : C → G)

/-- A function `v : C → G` into an abelian group is **additive on `P`** if
`v S.X₂ = v S.X₁ + v S.X₃` for every short exact sequence `S` whose three terms lie in `P`. -/
def IsAdditiveOn : Prop :=
  ∀ S : ShortComplex C, S.ShortExact → P S.X₁ → P S.X₂ → P S.X₃ →
    v S.X₂ = v S.X₁ + v S.X₃

/-- Characterization of `ObjectProperty.IsAdditiveOn` by short exact sequences in `P`. -/
lemma isAdditiveOn_iff :
    P.IsAdditiveOn v ↔
      ∀ S : ShortComplex C, S.ShortExact → P S.X₁ → P S.X₂ → P S.X₃ →
        v S.X₂ = v S.X₁ + v S.X₃ := Iff.rfl

variable {P v}

/-- Applying additivity on `P` to a short exact sequence whose terms lie in `P`. -/
lemma IsAdditiveOn.map_shortExact (hv : P.IsAdditiveOn v) {S : ShortComplex C} (hS : S.ShortExact)
    (h₁ : P S.X₁) (h₂ : P S.X₂) (h₃ : P S.X₃) : v S.X₂ = v S.X₁ + v S.X₃ :=
  hv S hS h₁ h₂ h₃

/-- A function into an abelian group that is additive on short exact sequences in `P` vanishes on
every zero object with `P`. -/
lemma IsAdditiveOn.eq_zero_of_isZero_of_prop (hv : P.IsAdditiveOn v) {Z : C} (hZ : IsZero Z)
    (hPZ : P Z) : v Z = 0 := by
  have hS : (ShortComplex.mk (𝟙 Z) (𝟙 Z) (hZ.eq_of_src _ _)).ShortExact :=
    { exact := ShortComplex.exact_of_isZero_X₂ _ hZ
      mono_f := inferInstance
      epi_g := inferInstance }
  exact left_eq_add.mp (hv.map_shortExact hS hPZ hPZ hPZ)

end IsAdditiveOn

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {P : ObjectProperty C}
  [P.ContainsZero] [P.IsClosedUnderIsomorphisms]
  {G : Type*} [AddCommGroup G] {v : C → G}

/-- A function into an abelian group that is additive on short exact sequences in `P` vanishes on
every zero object, provided `P` contains zero and is closed under isomorphisms. -/
lemma IsAdditiveOn.eq_zero_of_isZero (hv : P.IsAdditiveOn v) {Z : C} (hZ : IsZero Z) :
    v Z = 0 :=
  hv.eq_zero_of_isZero_of_prop hZ (P.prop_of_isZero hZ)

/-- A function into an abelian group that is additive on short exact sequences in `P` takes the
same value on isomorphic objects in `P`. -/
lemma IsAdditiveOn.eq_of_iso (hv : P.IsAdditiveOn v) {X Y : C} (e : X ≅ Y) (hX : P X) :
    v X = v Y := by
  obtain ⟨Z, hZ, hPZ⟩ := P.exists_prop_of_containsZero
  have := hZ.hasZeroObject
  let S : ShortComplex C := ShortComplex.mk e.hom (0 : Y ⟶ Z) (by simp)
  have hpair : TauCeti.IsKernelCokernelPair S :=
    TauCeti.IsKernelCokernelPair.of_isIso_f_of_isZero S hZ
  have := hpair.hasHomology
  have h := hv.map_shortExact hpair.shortExact hX (P.prop_of_iso e hX) hPZ
  dsimp [S] at h
  rw [hv.eq_zero_of_isZero hZ, add_zero] at h
  exact h.symm

/-- If `f : ι → C` vanishes on `s \ {k}` and outside `s` whenever `k ∉ s`, then `v (f k)` equals
`∑ x ∈ s, v (f x)`. -/
lemma IsAdditiveOn.eq_sum_of_isZero (hv : P.IsAdditiveOn v) {ι : Type*} (s : Finset ι)
    (f : ι → C) (k : ι)
    (hne : ∀ x ∈ s, x ≠ k → IsZero (f x)) (hnot : k ∉ s → IsZero (f k)) :
    v (f k) = ∑ x ∈ s, v (f x) := by
  classical
  exact (Finset.sum_eq_single k
    (fun x hx hne' ↦ hv.eq_zero_of_isZero (hne x hx hne'))
    (fun hmem ↦ hv.eq_zero_of_isZero (hnot hmem))).symm

end CategoryTheory.ObjectProperty

namespace CategoryTheory.Functor

variable {B C : Type*} [Category* B] [Category* C] [HasZeroMorphisms B] [HasZeroMorphisms C]
  {G : Type*} [AddCommGroup G]

/-- **Extension of additive functions.** Let `F : B ⥤ C` be fully faithful, and let `w` be a
function on the objects of `B` which is invariant under isomorphisms and additive on the short
complexes that `F` sends to short exact sequences. Then `w` extends along `F` to a function on `C`
which is additive on the short exact sequences with terms in the essential image of `F`. -/
theorem exists_isAdditiveOn_essImage (F : B ⥤ C) [F.Full] [F.Faithful] [F.PreservesZeroMorphisms]
    (w : B → G) (hiso : ∀ {X Y : B}, (X ≅ Y) → w X = w Y)
    (hw : ∀ S : ShortComplex B, (S.map F).ShortExact → w S.X₂ = w S.X₁ + w S.X₃) :
    ∃ v : C → G, F.essImage.IsAdditiveOn v ∧ ∀ Y, v (F.obj Y) = w Y := by
  classical
  let v : C → G := fun X ↦ if hX : F.essImage X then w hX.witness else 0
  have hv {X : C} {Y : B} (e : F.obj Y ≅ X) : v X = w Y :=
    have hX : F.essImage X := ⟨Y, ⟨e⟩⟩
    (dite_eq_left hX).trans (hiso (F.preimageIso (hX.getIso ≪≫ e.symm)))
  refine ⟨v, (ObjectProperty.isAdditiveOn_iff _ _).2 ?_, fun Y ↦ hv (Iso.refl _)⟩
  rintro S hS ⟨Y₁, ⟨e₁⟩⟩ ⟨Y₂, ⟨e₂⟩⟩ ⟨Y₃, ⟨e₃⟩⟩
  let T := ShortComplex.mk (F.preimage (e₁.hom ≫ S.f ≫ e₂.inv))
    (F.preimage (e₂.hom ≫ S.g ≫ e₃.inv)) (F.map_injective (by simp))
  have hT : (T.map F).ShortExact :=
    ShortComplex.shortExact_of_iso (ShortComplex.isoMk e₁.symm e₂.symm e₃.symm
      (by simp [T]) (by simp [T])) hS
  rw [hv e₁, hv e₂, hv e₃, hw T hT]

end CategoryTheory.Functor
