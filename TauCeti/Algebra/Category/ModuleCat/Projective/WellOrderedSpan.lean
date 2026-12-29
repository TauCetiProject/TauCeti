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
import Mathlib.Order.Interval.Set.Disjoint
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
  have htop : ⨆ i, N i = ⊤ := by
    rw [← OrderIso.map_iSup, ← span_iUnion, ← preimage_iUnion, ← image_iUnion, iUnion_Iic,
      image_univ, span_span_coe_preimage, OrderIso.map_top]
  refine IsGrothendieckAbelian.hasProjectiveDimensionLE_of_iSup_eq_top N hN htop fun i ↦ ?_
  -- The union of the `N j` for `j < i` is spanned by the generators of index less than `i`.
  have hlt : ⨆ (j) (_ : j < i), N j = (ModuleCat.subobjectModule X).symm (span A (T (Iio i))) := by
    have : ⋃ (j) (_ : j < i), Iic j = Iio i := by
      ext k
      simp only [mem_iUnion₂, mem_Iic, mem_Iio, exists_prop]
      exact ⟨fun ⟨j, hj, hkj⟩ ↦ hkj.trans_lt hj, fun hk ↦ ⟨k, hk, le_rfl⟩⟩
    simp only [T]
    rw [← this, image_iUnion₂, preimage_iUnion₂, span_iUnion₂, OrderIso.map_iSup₂]
  -- So the quotient `N i / ⋃_{j < i} N j` has projective dimension at most `n + 1`.
  have hS := TauCeti.cokernelSequence_shortExact
    (Subobject.ofLE (⨆ (j) (_ : j < i), N j) (N i) (iSup₂_le fun _ hj ↦ hN hj.le))
  have := hsub _ (hIio i)
  exact hS.hasProjectiveDimensionLT_X₃ (n + 1)
    (hasProjectiveDimensionLT_of_iso (Subobject.isoOfEq _ _ hlt).symm (n + 1)) (hsub _ (hIic i))

end Submodule
