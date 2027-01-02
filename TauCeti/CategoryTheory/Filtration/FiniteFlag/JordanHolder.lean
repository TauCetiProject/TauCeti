/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.Subobject.JordanHolder
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Closure
public import TauCeti.CategoryTheory.ObjectProperty.AdditiveFunction
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Filtration.FiniteFlag.AdditiveFunction
import TauCeti.Data.Fin.PartialProd

/-!
# Composition series as finite flags, and additivity of multiplicities

In an abelian category, a composition series of subobjects of `X` from `⊥` to `⊤` is a finite
filtration of `X` whose factors are simple. So an object that is Noetherian and Artinian has a
finite flag, for the abelian exact structure, whose factors lie in any class `P` containing the
simple objects.

The Jordan–Hölder multiplicity `[X : T]` (`CategoryTheory.jordanHolderMultiplicity`) is additive on
short exact sequences of Noetherian and Artinian objects: `[X₂ : T] = [X₁ : T] + [X₃ : T]`. It is
the extension to objects of finite length of the function `Y ↦ 1` if `Y ≅ T` and `0` otherwise on
the objects that are simple or zero, which is additive on the short exact sequences between such
objects. The extension theorem for additive functions along finite flags
(`CategoryTheory.ObjectProperty.IsAdditiveOn.exists_isAdditiveOn_hasFiniteFlag`) provides an
additive extension `u`, and adding up `u` along a composition series shows that `u X = [X : T]`.

## Main results

* `TauCeti.ExactStructure.hasFiniteFlag_of_compositionSeries`: the terms of a composition series
  starting at `⊥` have finite flags with simple factors.
* `TauCeti.ExactStructure.hasFiniteFlag_of_isNoetherianObject_of_isArtinianObject`: a Noetherian and
  Artinian object has a finite flag with factors in any class containing the simple objects.
* `CategoryTheory.ObjectProperty.IsAdditiveOn.eq_sum_of_compositionSeries`: a function additive on
  the objects with finite flags with simple factors is the sum of its values on the factors of a
  composition series.
* `CategoryTheory.jordanHolderMultiplicity_eq_add_of_shortExact`: **additivity of Jordan–Hölder
  multiplicities** on short exact sequences.

## References

* [Stacks, Tag 0FCK](https://stacks.math.columbia.edu/tag/0FCK)
-/

public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace TauCeti.ExactStructure

variable {C : Type u} [Category.{v} C] [Abelian C] {P : ObjectProperty C} {X : C}

/-- **The terms of a composition series have finite flags.** If `s` is a composition series of
subobjects of `X` starting at `⊥` and `P` contains the simple objects, then each term of `s` has a
finite flag with factors in `P`: its factors are those of `s` below it. -/
theorem hasFiniteFlag_of_compositionSeries (hP : ∀ Y : C, Simple Y → P Y)
    (s : CompositionSeries (Subobject X)) (hb : s.head = ⊥) (k : Fin (s.length + 1)) :
    (abelian C).hasFiniteFlag P (s k : C) := by
  induction k using Fin.induction with
  | zero =>
    rw [RelSeries.apply_zero, hb]
    exact ObjectProperty.prop_of_isZero _ ((isZero_zero C).of_iso Subobject.botCoeIsoZero)
  | succ i ih =>
    exact (isExtensionClosed_hasFiniteFlag _ P).prop_X₂
      ((abelian_conflation _).mpr (cokernelSequence_shortExact (Subobject.ofLE _ _ (s.step i).le)))
      ih (le_hasFiniteFlag _ P _ (hP _ (Subobject.simple_cokernel_step s i)))

variable (X) in
/-- **A Noetherian and Artinian object has a finite flag with simple factors**: it has a finite
flag, for the abelian exact structure, whose factors lie in any class `P` containing the simple
objects. -/
theorem hasFiniteFlag_of_isNoetherianObject_of_isArtinianObject (hP : ∀ Y : C, Simple Y → P Y)
    [IsNoetherianObject X] [IsArtinianObject X] : (abelian C).hasFiniteFlag P X := by
  obtain ⟨s, hb, ht⟩ := exists_compositionSeries_of_isNoetherianObject_isArtinianObject X
  have h := hasFiniteFlag_of_compositionSeries hP s hb (Fin.last _)
  rw [RelSeries.apply_last, ht] at h
  exact ObjectProperty.prop_of_iso _ (asIso (⊤ : Subobject X).arrow) h

end TauCeti.ExactStructure

namespace CategoryTheory

open TauCeti TauCeti.ExactStructure Subobject

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- **An additive function is the sum of its values on the factors of a composition series.** If
`u` is additive on the short exact sequences of objects with a finite flag with factors in `P`, and
`P` contains the simple objects, then `u X` is the sum of the values of `u` on the factors of any
composition series of `X` from `⊥` to `⊤`. -/
theorem ObjectProperty.IsAdditiveOn.eq_sum_of_compositionSeries {G : Type*} [AddCommGroup G]
    {P : ObjectProperty C} {u : C → G} (hu : ((abelian C).hasFiniteFlag P).IsAdditiveOn u)
    (hP : ∀ Y : C, Simple Y → P Y) {X : C} (s : CompositionSeries (Subobject X)) (hb : s.head = ⊥)
    (ht : s.last = ⊤) :
    u X = ∑ i : Fin s.length, u (cokernel (ofLE (s i.castSucc) (s i.succ) (s.step i).le)) := by
  have hs := hasFiniteFlag_of_compositionSeries hP s hb
  -- Along `s`, the values of `u` are the partial sums of its values on the factors.
  have hsum : (fun k ↦ u (s k : C)) = Fin.partialSum fun i : Fin s.length ↦
      u (cokernel (ofLE (s i.castSucc) (s i.succ) (s.step i).le)) := by
    refine Fin.eq_partialSum_iff.2 ⟨?_, fun i ↦ ?_⟩
    · refine hu.eq_zero_of_isZero ?_
      rw [RelSeries.apply_zero, hb]
      exact (isZero_zero C).of_iso botCoeIsoZero
    · exact hu.map_shortExact (cokernelSequence_shortExact (ofLE _ _ (s.step i).le)) (hs _) (hs _)
        (le_hasFiniteFlag (abelian C) _ _ (hP _ (simple_cokernel_step s i)))
  have hlast : (abelian C).hasFiniteFlag P ((⊤ : Subobject X) : C) := by
    rw [← ht]
    exact hs (Fin.last _)
  rw [← hu.eq_of_iso (asIso (⊤ : Subobject X).arrow) hlast, ← ht, ← RelSeries.apply_last,
    congrFun hsum, Fin.partialSum_last]

/-- The objects that are zero or simple: a class closed under subobjects and quotients on which
counting the objects isomorphic to a simple object is additive. -/
private def isZeroOrSimple : ObjectProperty C := fun Y ↦ IsZero Y ∨ Simple Y

private instance : (isZeroOrSimple (C := C)).IsClosedUnderSubobjects where
  prop_of_mono {X Y} f _ hY := by
    refine hY.elim (fun hY ↦ Or.inl (hY.of_mono f)) fun _ ↦ ?_
    by_cases hf : f = 0
    · exact Or.inl (IsZero.of_mono_eq_zero f hf)
    · have := isIso_of_mono_of_ne_zero hf
      exact Or.inr (Simple.of_iso (asIso f))

private instance : (isZeroOrSimple (C := C)).IsClosedUnderQuotients where
  prop_of_epi {X Y} f _ hX := by
    refine hX.elim (fun hX ↦ Or.inl (hX.of_epi f)) fun _ ↦ ?_
    by_cases hf : f = 0
    · exact Or.inl (IsZero.of_epi_eq_zero f hf)
    · have := isIso_of_epi_of_ne_zero hf
      exact Or.inr (Simple.of_iso (asIso f).symm)

open Classical in
/-- Counting the objects isomorphic to a simple object `T` is additive on the short exact sequences
of objects that are zero or simple: in such a sequence with nonzero middle term, exactly one of the
outer terms is zero and the other is isomorphic to the middle term. -/
private theorem isAdditiveOn_isZeroOrSimple_ite (T : C) [Simple T] :
    isZeroOrSimple.IsAdditiveOn fun Y : C ↦ if Nonempty (Y ≅ T) then (1 : ℤ) else 0 := by
  have h₀ {Y : C} (hY : IsZero Y) : ¬ Nonempty (Y ≅ T) := fun ⟨e⟩ ↦
    Simple.not_isZero T (hY.of_iso e.symm)
  refine (ObjectProperty.isAdditiveOn_iff _ _).2 fun S hS _ h₂ _ ↦ ?_
  have := hS.mono_f
  have := hS.epi_g
  rcases h₂ with h₂ | _
  · rw [ite_eq_right (h₀ h₂), ite_eq_right (h₀ (h₂.of_mono S.f)),
      ite_eq_right (h₀ (h₂.of_epi S.g)), add_zero]
  by_cases hf : S.f = 0
  · -- The first term is zero, so `S.g` is an isomorphism.
    have := hS.exact.mono_g hf
    have := isIso_of_mono_of_epi S.g
    have e := asIso S.g
    rw [ite_eq_right (h₀ (IsZero.of_mono_eq_zero _ hf)), zero_add]
    exact if_congr ⟨fun ⟨e'⟩ ↦ ⟨e.symm ≪≫ e'⟩, fun ⟨e'⟩ ↦ ⟨e ≪≫ e'⟩⟩ rfl rfl
  · -- The first term is nonzero, so `S.f` is an isomorphism and the last term is zero.
    have := isIso_of_mono_of_ne_zero hf
    have e := asIso S.f
    rw [ite_eq_right (h₀ (IsZero.of_epi_eq_zero _ (hS.exact.epi_f_iff.1 inferInstance))), add_zero]
    exact if_congr ⟨fun ⟨e'⟩ ↦ ⟨e ≪≫ e'⟩, fun ⟨e'⟩ ↦ ⟨e.symm ≪≫ e'⟩⟩ rfl rfl

/-- **Additivity of Jordan–Hölder multiplicities.** For a short exact sequence
`0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` of Noetherian and Artinian objects, `[X₂ : T] = [X₁ : T] + [X₃ : T]`.

The outer terms are Noetherian and Artinian as soon as the middle term is; their instances appear
here because the multiplicities `[X₁ : T]` and `[X₃ : T]` in the statement need them. -/
theorem jordanHolderMultiplicity_eq_add_of_shortExact {S : ShortComplex C} (hS : S.ShortExact)
    [IsNoetherianObject S.X₁] [IsArtinianObject S.X₁] [IsNoetherianObject S.X₂]
    [IsArtinianObject S.X₂] [IsNoetherianObject S.X₃] [IsArtinianObject S.X₃] (T : C) :
    jordanHolderMultiplicity S.X₂ T =
      jordanHolderMultiplicity S.X₁ T + jordanHolderMultiplicity S.X₃ T := by
  classical
  by_cases hT : Simple T
  swap
  · simp only [jordanHolderMultiplicity_eq_zero_of_not_simple _ hT, add_zero]
  obtain ⟨u, hu, huv, -⟩ := (isAdditiveOn_isZeroOrSimple_ite T).exists_isAdditiveOn_hasFiniteFlag
  have hP (Y : C) (_ : Simple Y) : isZeroOrSimple Y := Or.inr ‹_›
  -- The additive extension `u` of the count computes the multiplicity on every object of finite
  -- length.
  have key (Y : C) [IsNoetherianObject Y] [IsArtinianObject Y] :
      u Y = jordanHolderMultiplicity Y T := by
    obtain ⟨s, hb, ht⟩ := exists_compositionSeries_of_isNoetherianObject_isArtinianObject Y
    rw [hu.eq_sum_of_compositionSeries hP s hb ht,
      ← compositionMultiplicity_eq_jordanHolderMultiplicity s hb ht,
      compositionMultiplicity_eq_sum_ite]
    push_cast
    exact Finset.sum_congr rfl fun i _ ↦ (huv _ (hP _ (simple_cokernel_step s i))).trans
      (if_congr isCompositionFactorAt_iff.symm rfl rfl)
  have h₁ := hasFiniteFlag_of_isNoetherianObject_of_isArtinianObject S.X₁ hP
  have h₂ := hasFiniteFlag_of_isNoetherianObject_of_isArtinianObject S.X₂ hP
  have h₃ := hasFiniteFlag_of_isNoetherianObject_of_isArtinianObject S.X₃ hP
  have := hu.map_shortExact hS h₁ h₂ h₃
  rw [key, key, key] at this
  exact_mod_cast this

end CategoryTheory
