/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension

import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Ring.Shrink
import Mathlib.Order.UpperLower.Closure
import TauCeti.Algebra.Category.ModuleCat.Subobject
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Abelian.GrothendieckCategory.ProjectiveDimension

/-!
# Projective dimension of a span along a well-ordered family

Let `f : J → M` be a family of elements of a module, indexed by a well-ordered type. If, for every
`i`, the span of the `f j` with `j < i` has projective dimension at most `n` and the span of the
`f j` with `j ≤ i` has projective dimension at most `n + 1`, then the span of all the `f j` has
projective dimension at most `n + 1`
(`Submodule.hasProjectiveDimensionLE_succ_span_range`). This is Auslander's lemma on well-ordered
unions (`CategoryTheory.IsGrothendieckAbelian.hasProjectiveDimensionLE_of_iSup_eq_top`) applied to
the submodules spanned by the initial segments of the family: each successive quotient has
projective dimension at most `n + 1`.

## References

* M. Auslander, *On the dimension of modules and algebras III. Global dimension*, Nagoya Math.
  J. 9 (1955), 67–77, Proposition 3, p. 68.
-/

public section

universe u v

open CategoryTheory Set

namespace Submodule

variable {A : Type u} [Ring A] {M : Type v} [AddCommGroup M] [Module A M]

/-- **Spans along a well-ordered family.** Let `f : J → M` be indexed by a well-ordered type. If,
for every `i`, the span of the `f j` with `j < i` has projective dimension at most `n` and the span
of the `f j` with `j ≤ i` has projective dimension at most `n + 1`, then the span of all the `f j`
has projective dimension at most `n + 1`. -/
theorem hasProjectiveDimensionLE_succ_span_range [Small.{v} A] {J : Type v} [LinearOrder J]
    [WellFoundedLT J] (f : J → M) {n : ℕ}
    (hIio : ∀ i, HasProjectiveDimensionLE (ModuleCat.of A (span A (f '' Iio i))) n)
    (hIic : ∀ i, HasProjectiveDimensionLE (ModuleCat.of A (span A (f '' Iic i))) (n + 1)) :
    HasProjectiveDimensionLE (ModuleCat.of A (span A (range f))) (n + 1) := by
  have : IsGrothendieckAbelian.{v} (ModuleCat.{v} A) := .of_equivalence
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv (Shrink.ringEquiv.{v} A).symm)
  let X := ModuleCat.of A (span A (range f))
  -- The generators `f j` with `j ∈ t`, as elements of `span A (range f)`.
  let T : Set J → Set (span A (range f)) := fun t ↦ (↑) ⁻¹' (f '' t)
  have himage (t : Set J) : (span A (range f)).subtype '' T t = f '' t :=
    image_preimage_eq_of_subset fun x hx ↦ ⟨⟨x, subset_span (image_subset_range f t hx)⟩, rfl⟩
  -- The subobject of `X` spanned by `T t` is isomorphic to the span of `f '' t` in `M`.
  have hsub (t : Set J) {k : ℕ}
      (h : HasProjectiveDimensionLE (ModuleCat.of A (span A (f '' t))) k) :
      HasProjectiveDimensionLE ((ModuleCat.subobjectModule X).symm (span A (T t)) : ModuleCat A)
        k :=
    hasProjectiveDimensionLT_of_iso
      ((((span A (T t)).equivMapOfInjective _ (span A (range f)).injective_subtype).trans
        (LinearEquiv.ofEq _ _ (by rw [map_span, himage]))).toModuleIso.symm ≪≫
          (X.subobjectModuleSymmIso (span A (T t))).symm) (k + 1)
  let N : J → Subobject X := fun i ↦ (ModuleCat.subobjectModule X).symm (span A (T (Iic i)))
  have hN : Monotone N := fun i j hij ↦ (ModuleCat.subobjectModule X).symm.monotone
    (span_mono (preimage_mono (image_mono (Iic_subset_Iic.2 hij))))
  -- The union of the `N j` over a lower set `s` is spanned by the generators indexed by `s`.
  have hsup {s : Set J} (hs : IsLowerSet s) :
      ⨆ j ∈ s, N j = (ModuleCat.subobjectModule X).symm (span A (T s)) := by
    conv_rhs => rw [← hs.lowerClosure, coe_lowerClosure]
    simp only [T]
    rw [image_iUnion₂, preimage_iUnion₂, span_iUnion₂, OrderIso.map_iSup₂]
  have htop : ⨆ i, N i = ⊤ := by
    rw [← iSup_univ, hsup isLowerSet_univ]
    simp only [T]
    rw [image_univ, span_span_coe_preimage, OrderIso.map_top]
  refine IsGrothendieckAbelian.hasProjectiveDimensionLE_of_iSup_eq_top N hN htop fun i ↦ ?_
  have hlt := hsup (IsLowerSet.Iio i)
  -- The quotient `N i / ⋃_{j < i} N j` has projective dimension at most `n + 1`.
  have hS := TauCeti.cokernelSequence_shortExact
    (Subobject.ofLE (⨆ j ∈ Iio i, N j) (N i) (iSup₂_le fun _ hj ↦ hN (le_of_lt hj)))
  have := hsub _ (hIio i)
  exact hS.hasProjectiveDimensionLT_X₃ (n + 1)
    (hasProjectiveDimensionLT_of_iso (Subobject.isoOfEq _ _ hlt).symm (n + 1)) (hsub _ (hIic i))

end Submodule
