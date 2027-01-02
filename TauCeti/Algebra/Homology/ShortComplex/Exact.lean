/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
import TauCeti.Algebra.Homology.ShortComplex.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Kernel

/-!
# Exactness under composition, and morphisms of exact short complexes

A short complex `X ⟶ Y ⟶ Z` stays exact, and reflects exactness, when its first map is
precomposed with an epimorphism (`CategoryTheory.ShortComplex.exact_mk_epi_comp_iff`) or its second
map is postcomposed with a monomorphism (`CategoryTheory.ShortComplex.exact_mk_comp_mono_iff`).
Both are the case of `CategoryTheory.ShortComplex.exact_iff_of_epi_of_isIso_of_mono` in which the
middle component is the identity.

Conversely, in a balanced preadditive category with a zero object, if `X ⟶ Y ⟶ Z` is exact with
an epimorphism `g` as second map, and postcomposing `g` with `h` leaves it exact, then `h` is a
monomorphism (`CategoryTheory.ShortComplex.Exact.mono_of_exact_comp`). Even without balance, the
first map of an exact `X ⟶ Y ⟶ Z` lifts to an epimorphism onto any kernel of the second
(`CategoryTheory.ShortComplex.Exact.epi_lift_of_isLimit`). So a morphism from a projective object to
`Y` that the second map kills lifts along the first
(`CategoryTheory.ShortComplex.Exact.exists_comp_eq_of_projective`).

Exactness also gives morphisms of short complexes: in a balanced preadditive category, a morphism of
the middle objects extends uniquely to one when its composite from the first object of the source to
the third object of the target vanishes (`CategoryTheory.ShortComplex.Exact.existsUnique_hom`).

## Main results

* `CategoryTheory.ShortComplex.exact_of_mono_g`, `CategoryTheory.ShortComplex.exact_of_epi_f`:
  a monomorphic second map or an epimorphic first map gives exactness in a category with zero.

* `CategoryTheory.ShortComplex.exact_mk_epi_comp_iff`: `X' ⟶ Y ⟶ Z` with first map `p ≫ f`, for an
  epimorphism `p`, is exact exactly when `X ⟶ Y ⟶ Z` with first map `f` is.
* `CategoryTheory.ShortComplex.exact_mk_comp_mono_iff`: `X ⟶ Y ⟶ Z'` with second map `g ≫ m`, for a
  monomorphism `m`, is exact exactly when `X ⟶ Y ⟶ Z` with second map `g` is.
* `CategoryTheory.ShortComplex.Exact.mono_of_exact_comp`: if `X ⟶ Y ⟶ Z` is exact with second map
  an epimorphism `g`, and so is `X ⟶ Y ⟶ Z'` with second map `g ≫ h`, then `h` is a monomorphism.
* `CategoryTheory.ShortComplex.Exact.epi_lift_of_isLimit`: the lift of the first map of an exact
  short complex to a kernel of its second map is an epimorphism.
* `CategoryTheory.ShortComplex.Exact.exists_comp_eq_of_projective`: lifting a morphism from a
  projective object along the first map of an exact short complex.
* `CategoryTheory.ShortComplex.Exact.isLimitKernelForkOfIsPullback`: for an exact `0 ⟶ X₁ ⟶ X₂ ⟶ X₃`
  and `c : G ⟶ X₂`, the pullback of `c` and `X₁ ⟶ X₂` is the kernel of `c ≫ g`.
* `CategoryTheory.ShortComplex.Exact.existsUnique_hom`: if `S.X₁ ⟶ S.X₂ ⟶ S.X₃ ⟶ 0` and
  `0 ⟶ S'.X₁ ⟶ S'.X₂ ⟶ S'.X₃` are exact, then a morphism `f : S.X₂ ⟶ S'.X₂` with
  `S.f ≫ f ≫ S'.g = 0` extends uniquely to a morphism `S ⟶ S'`.
-/

public section

namespace CategoryTheory.ShortComplex

open Limits ZeroObject

variable {C : Type*} [Category* C]

section HasZeroMorphisms

variable [HasZeroMorphisms C]

/-- A short complex is exact if its second map is a monomorphism. -/
lemma exact_of_mono_g [HasZeroObject C] (S : ShortComplex C) [Mono S.g] : S.Exact :=
  ⟨ShortComplex.HomologyData.ofIsLimitKernelFork _
    ((cancel_mono S.g).1 (by simp)) _
    (zeroKernelOfCancelZero _ fun Z g hg ↦ (cancel_mono S.g).1 (by simpa using hg)),
    Limits.isZero_zero C⟩

/-- A short complex is exact if its first map is an epimorphism. -/
lemma exact_of_epi_f [HasZeroObject C] (S : ShortComplex C) [Epi S.f] : S.Exact :=
  ⟨ShortComplex.HomologyData.ofIsColimitCokernelCofork _
    ((cancel_epi S.f).1 (by simp)) _
    (zeroCokernelOfZeroCancel _ fun Z g hg ↦ (cancel_epi S.f).1 (by simpa using hg)),
    Limits.isZero_zero C⟩

/-- Precomposing the first map of a short complex with an epimorphism does not change exactness. -/
theorem exact_mk_epi_comp_iff {X' X Y Z : C} (p : X' ⟶ X) [Epi p] (f : X ⟶ Y) (g : Y ⟶ Z)
    (w : (p ≫ f) ≫ g = 0) (w' : f ≫ g = 0) :
    (ShortComplex.mk (p ≫ f) g w).Exact ↔ (ShortComplex.mk f g w').Exact :=
  exact_iff_of_epi_of_isIso_of_mono
    { τ₁ := p, τ₂ := 𝟙 Y, τ₃ := 𝟙 Z, comm₁₂ := by simp, comm₂₃ := by simp }

/-- Postcomposing the second map of a short complex with a monomorphism does not change
exactness. -/
theorem exact_mk_comp_mono_iff {X Y Z Z' : C} (f : X ⟶ Y) (g : Y ⟶ Z) (m : Z ⟶ Z') [Mono m]
    (w : f ≫ g ≫ m = 0) (w' : f ≫ g = 0) :
    (ShortComplex.mk f (g ≫ m) w).Exact ↔ (ShortComplex.mk f g w').Exact :=
  (exact_iff_of_epi_of_isIso_of_mono
    { τ₁ := 𝟙 X, τ₂ := 𝟙 Y, τ₃ := m, comm₁₂ := by simp, comm₂₃ := by simp }).symm

end HasZeroMorphisms

section Preadditive

variable [Preadditive C] {S : ShortComplex C}

/-- If `S` is exact, a morphism from a projective object to `S.X₂` whose composite with `S.g`
vanishes lifts along `S.f`. In an abelian category `Exact.liftFromProjective` is such a lift. -/
lemma Exact.exists_comp_eq_of_projective (hS : S.Exact) {P : C} [Projective P] (x : P ⟶ S.X₂)
    (hx : x ≫ S.g = 0) : ∃ l : P ⟶ S.X₁, l ≫ S.f = x :=
  have := hS.hasHomology
  have := hS.epi_toCycles
  ⟨Projective.factorThru (S.liftCycles x hx) S.toCycles, by
    rw [← S.toCycles_i, Projective.factorThru_comp_assoc, S.liftCycles_i]⟩

/-- Let `S.X₁ ⟶ S.X₂ ⟶ S.X₃ ⟶ 0` and `0 ⟶ S'.X₁ ⟶ S'.X₂ ⟶ S'.X₃` be exact. If the composite
`S.X₁ ⟶ S.X₂ ⟶ S'.X₂ ⟶ S'.X₃` with a morphism `f : S.X₂ ⟶ S'.X₂` vanishes, then `f` extends uniquely
to a morphism `S ⟶ S'`. -/
theorem Exact.existsUnique_hom [Balanced C] {S' : ShortComplex C} (hS : S.Exact) [Epi S.g]
    (hS' : S'.Exact) [Mono S'.f] (f : S.X₂ ⟶ S'.X₂) (hf : S.f ≫ f ≫ S'.g = 0) :
    ∃! φ : S ⟶ S', φ.τ₂ = f := by
  exact ⟨homMk (hS'.lift (S.f ≫ f) (by simpa using hf)) f (hS.desc (f ≫ S'.g) hf) (by simp)
    (by simp), rfl, fun _ hφ ↦ hom_ext_of_τ₂ hφ⟩

/-- Let `0 ⟶ X₁ ⟶ X₂ ⟶ X₃` be exact and `c : G ⟶ X₂`. The pullback of `c` and `X₁ ⟶ X₂` is the
kernel of the composite `G ⟶ X₂ ⟶ X₃`. -/
noncomputable def Exact.isLimitKernelForkOfIsPullback [Balanced C] (hS : S.Exact) [Mono S.f]
    {G P : C}
    {a : P ⟶ G} {b : P ⟶ S.X₁} {c : G ⟶ S.X₂} (h : IsPullback a b c S.f) :
    IsLimit (KernelFork.ofι a (show a ≫ c ≫ S.g = 0 by simp [reassoc_of% h.w])) := by
  have := hS.hasZeroObject
  exact (h.paste_vert (IsPullback.of_isLimit_kernelFork hS.fIsKernel)).isLimitKernelForkOfIsZero
    (isZero_zero C)

variable [HasZeroObject C]

/-- If `X ⟶ Y ⟶ Z` is exact, then the lift of its first map to any kernel of its second map is an
epimorphism. -/
theorem Exact.epi_lift_of_isLimit (hS : S.Exact) {kf : KernelFork S.g} (hkf : IsLimit kf) :
    Epi (hkf.lift (KernelFork.ofι S.f S.zero)) := by
  -- the lift is the map `f'` of the left homology data of `S` with cycles `kf`
  have e : (hS.leftHomologyDataOfIsLimitKernelFork kf hkf).f' =
      hkf.lift (KernelFork.ofι S.f S.zero) :=
    Fork.IsLimit.hom_ext hkf (by
      simpa using (hS.leftHomologyDataOfIsLimitKernelFork kf hkf).f'_i)
  exact e ▸ hS.epi_f' _

/-- If `X ⟶ Y ⟶ Z` is exact with an epimorphism `g : Y ⟶ Z` as second map, and postcomposing `g`
with `h : Z ⟶ Z'` leaves it exact, then `h` is a monomorphism. -/
theorem Exact.mono_of_exact_comp [Balanced C] (hS : S.Exact) [Epi S.g] {Z' : C} (h : S.X₃ ⟶ Z')
    (w : S.f ≫ S.g ≫ h = 0) (hS' : (ShortComplex.mk S.f (S.g ≫ h) w).Exact) : Mono h := by
  -- `h` is the map `g'` of the right homology data of `X ⟶ Y ⟶ Z'` with opcycles `g`
  have e : (hS'.rightHomologyDataOfIsColimitCokernelCofork _ hS.gIsCokernel).g' = h :=
    (cancel_epi S.g).1 (by
      simpa using (hS'.rightHomologyDataOfIsColimitCokernelCofork _ hS.gIsCokernel).p_g')
  exact e ▸ hS'.mono_g' _

end Preadditive

end CategoryTheory.ShortComplex
