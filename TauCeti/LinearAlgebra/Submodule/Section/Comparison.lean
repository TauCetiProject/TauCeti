/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.Section.Cover

/-!
# Comparing modules on two filtrations

To test a map on two families of sections, first pass to the factors
of the first family and then test each of the resulting maps on the
sections induced by the second. Naturality of the iterated quotient
identifies those tests with maps on paired factors.

Injectivity uses element separation by the first source family and
coset separation by the second. Surjectivity only
requires separation of cosets on the target. For ordered families on
Artinian modules the two tests together detect isomorphisms from
ordinary element separation on both sides.

This is the module-theoretic comparison step of the functorial filtration
method. Compare W. Crawley-Boevey, *Classification of modules for
infinite-dimensional string algebras*, §§7, 9–10.
-/

public section

namespace Submodule.Section

variable {ι κ R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {f : M →ₗ[R] N}

namespace MapsTo

variable {B D : Section R M} {C E : Section R N}

/-- The induced map is injective exactly when membership in the target lower
endpoint reflects membership in the source lower endpoint on the upper piece. -/
theorem factorMap_injective_iff (h : B.MapsTo C f) :
    Function.Injective h.factorMap ↔ B.snd ⊓ C.fst.comap f ≤ B.fst :=
  Subquotient.map_injective_iff f h.snd_le h.fst_le

/-- Surjectivity on a section factor means that the image of the upper
endpoint generates the target upper endpoint modulo its lower endpoint. -/
theorem factorMap_surjective_iff (h : B.MapsTo C f) :
    Function.Surjective h.factorMap ↔ C.snd ≤ B.snd.map f ⊔ C.fst :=
  Subquotient.map_surjective_iff f h.snd_le h.fst_le

/-- Injectivity on a paired factor gives injectivity on the iterated factor. -/
theorem induced_factorMap_injective (h : B.MapsTo C f) (k : D.MapsTo E f)
    (hi : Function.Injective (h.pair k).factorMap) :
    Function.Injective (h.induced k).factorMap := by
  intro x y he
  obtain ⟨x, rfl⟩ := (B.pairEquivInduced D).surjective x
  obtain ⟨y, rfl⟩ := (B.pairEquivInduced D).surjective y
  rw [← pairEquivInduced_factorMap h k, ← pairEquivInduced_factorMap h k] at he
  exact congrArg _ (hi ((C.pairEquivInduced E).injective he))

/-- Surjectivity on a paired factor gives surjectivity on the iterated factor. -/
theorem induced_factorMap_surjective (h : B.MapsTo C f) (k : D.MapsTo E f)
    (hs : Function.Surjective (h.pair k).factorMap) :
    Function.Surjective (h.induced k).factorMap := by
  intro z
  obtain ⟨y, rfl⟩ := (C.pairEquivInduced E).surjective z
  obtain ⟨x, rfl⟩ := hs y
  exact ⟨_, (pairEquivInduced_factorMap h k x).symm⟩

end MapsTo

variable {B : ι → Section R M} {C : ι → Section R N}
  {D : κ → Section R M} {E : κ → Section R N}

/-- If the source family separates elements and every factor map is injective,
then `f` is injective. -/
theorem Separates.injective (hB : Separates B) (h : ∀ i, (B i).MapsTo (C i) f)
    (hi : ∀ i, Function.Injective (h i).factorMap) : Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hn
  obtain ⟨i, hu, hl⟩ := separates_iff.mp hB x hn
  exact hl (((h i).factorMap_injective_iff.mp (hi i)) ⟨hu, by simp [hx]⟩)

/-- If the target family separates cosets and every factor map is surjective,
then `f` is surjective. -/
theorem SeparatesCosets.surjective (hC : SeparatesCosets C)
    (h : ∀ i, (B i).MapsTo (C i) f) (hs : ∀ i, Function.Surjective (h i).factorMap) :
    Function.Surjective f := by
  intro y
  by_contra hn
  obtain ⟨i, hy, hy'⟩ := separatesCosets_iff.mp hC (LinearMap.range f) y hn
  apply hy'
  refine sup_le le_sup_left (((h i).factorMap_surjective_iff.mp (hs i)).trans ?_) hy
  exact sup_le_sup (LinearMap.map_le_range) le_rfl

/-- If every paired factor map is injective, element separation by the first source
family and coset separation by the second imply that the original map is injective. -/
theorem Separates.injective_of_pair (hB : Separates B) (hD : SeparatesCosets D)
    (h : ∀ i, (B i).MapsTo (C i) f) (k : ∀ j, (D j).MapsTo (E j) f)
    (hi : ∀ i j, Function.Injective ((h i).pair (k j)).factorMap) : Function.Injective f :=
  hB.injective h fun i ↦
    (hD.induced (B i)).separates.injective (fun j ↦ (h i).induced (k j))
      fun j ↦ (h i).induced_factorMap_injective (k j) (hi i j)

/-- If every paired factor map is surjective, coset separation by both target families
implies that the original map is surjective. -/
theorem SeparatesCosets.surjective_of_pair (hC : SeparatesCosets C) (hE : SeparatesCosets E)
    (h : ∀ i, (B i).MapsTo (C i) f) (k : ∀ j, (D j).MapsTo (E j) f)
    (hs : ∀ i j, Function.Surjective ((h i).pair (k j)).factorMap) : Function.Surjective f :=
  hC.surjective h fun i ↦
    (hE.induced (C i)).surjective (fun j ↦ (h i).induced (k j))
      fun j ↦ (h i).induced_factorMap_surjective (k j) (hs i j)

/-- If `B` separates elements and `C`, `D` and `E` separate cosets, then `f` is bijective
whenever it induces a bijection from each paired factor of `B i` and `D j` to the
corresponding paired factor of `C i` and `E j`.

For ordered families on Artinian modules,
use `Separates.separatesCosets` to supply all three coset hypotheses from
element separation. No order is required on the first source family. -/
theorem bijective_of_pair (hB : Separates B) (hC : SeparatesCosets C)
    (hD : SeparatesCosets D) (hE : SeparatesCosets E)
    (h : ∀ i, (B i).MapsTo (C i) f) (k : ∀ j, (D j).MapsTo (E j) f)
    (hb : ∀ i j, Function.Bijective ((h i).pair (k j)).factorMap) :
    Function.Bijective f :=
  ⟨hB.injective_of_pair hD h k fun i j ↦ (hb i j).1,
    hC.surjective_of_pair hE h k fun i j ↦ (hb i j).2⟩

end Submodule.Section
