/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.CyclicTrace
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Trace quotients and state spaces

The ideal detected by all reverse trace tests is contained in the kernel of the
state functor. Hence the latter descends to the trace quotient. Morphisms from
the distinguished object in that quotient are exactly its states, with the
identification commuting with postcomposition.

The two ideals need not coincide on all morphisms. A finite resolution of an
object's identity through the distinguished object makes the converse hold for
morphisms out of that object. This is the algebraic step turning finite identity
resolutions into faithfulness of the state functor.

## References

* C. Blanchet, N. Habegger, G. Masbaum and P. Vogel, *Topological quantum field theories
  derived from the Kauffman bracket*, Topology 34 (1995), 883–927, Proposition 1.1.
* H. Goertz, L. Marino and P. Wedrich, *Monoidal 2-categories from foam evaluation*,
  arXiv:2602.11120v1, Lemmas 3.18–3.19 and 3.24–3.26.
-/

public section

open CategoryTheory

namespace TauCeti.CyclicTrace

open UniversalConstruction

universe u v w

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear R C] (t : CyclicTrace R C) (U : C)

/-- Negligible morphisms act as zero on states: close a filling and test into a reverse loop. -/
theorem ideal_le_actionIdeal : t.ideal ≤ actionIdeal U (t.trace U) := by
  intro X Y f hf
  rw [mem_actionIdeal_iff]
  intro a b
  rw [t.cyclic a (f ≫ b)]
  simpa only [Category.assoc] using (t.mem_ideal_iff f).mp hf (b ≫ a)

private theorem ker_quotient_map (X : C) :
    LinearMap.ker (t.ideal.quotientFunctor.mapLinearMap R :
      (U ⟶ X) →ₗ[R] _) = radical U (t.trace U) X := by
  ext a
  rw [LinearMap.mem_ker]
  exact t.ideal.quotientFunctor_map_eq_zero_iff.trans
    ((t.mem_ideal_iff a).trans (mem_radical_iff U (t.trace U) a).symm)

/-- States are the morphisms from the distinguished object in the trace quotient. -/
noncomputable def stateHomEquiv (X : C) :
    State U (t.trace U) X ≃ₗ[R]
      (t.ideal.quotientFunctor.obj U ⟶ t.ideal.quotientFunctor.obj X) :=
  (Submodule.quotEquivOfEq _ _ (t.ker_quotient_map U X).symm).trans
    ((t.ideal.quotientFunctor.mapLinearMap R).quotKerEquivOfSurjective
      t.ideal.quotientFunctor.map_surjective)

@[simp]
theorem stateHomEquiv_mk {X : C} (a : U ⟶ X) :
    t.stateHomEquiv U X (Submodule.Quotient.mk a) = t.ideal.quotientFunctor.map a := (rfl)

@[simp]
theorem stateHomEquiv_symm_map {X : C} (a : U ⟶ X) :
    (t.stateHomEquiv U X).symm (t.ideal.quotientFunctor.map a) =
      Submodule.Quotient.mk a := by
  rw [LinearEquiv.symm_apply_eq, stateHomEquiv_mk]

/-- The identification of states with quotient morphisms commutes with cobordism maps. -/
theorem stateHomEquiv_stateMap {X Y : C} (f : X ⟶ Y) (x : State U (t.trace U) X) :
    t.stateHomEquiv U Y (stateMap U (t.trace U) f x) =
      t.stateHomEquiv U X x ≫ t.ideal.quotientFunctor.map f := by
  obtain ⟨a, rfl⟩ := (radical U (t.trace U) X).mkQ_surjective x
  simp only [Submodule.mkQ_apply, stateMap_mk, stateHomEquiv_mk, Functor.map_comp]

/-- A finite identity resolution detects negligible morphisms using only filling tests.
Only the source needs such a resolution; no condition on the target is required. -/
theorem mem_ideal_iff_of_id_eq_sum {X Y : C} {ι : Type*} (s : Finset ι)
    (a : ι → (U ⟶ X)) (b : ι → (X ⟶ U))
    (h : ∑ i ∈ s, b i ≫ a i = 𝟙 X) (f : X ⟶ Y) :
    f ∈ t.ideal.hom X Y ↔ f ∈ (actionIdeal U (t.trace U)).hom X Y := by
  refine ⟨fun hf ↦ MorphismIdeal.le_def.mp (t.ideal_le_actionIdeal U) f hf, fun hf ↦ ?_⟩
  rw [t.mem_ideal_iff]
  intro g
  calc
    t.trace X (f ≫ g) = t.trace X ((∑ i ∈ s, b i ≫ a i) ≫ (f ≫ g)) := by rw [h]; simp
    _ = ∑ i ∈ s, t.trace X (b i ≫ (a i ≫ f ≫ g)) := by
      simp only [Preadditive.sum_comp, Category.assoc, map_sum]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [t.cyclic]
      simpa only [Category.assoc] using
        (mem_actionIdeal_iff U (t.trace U) f).mp hf (a i) (g ≫ b i)

/-- If all objects admit finite identity resolutions through `U`, trace tests and
state-action tests define the same ideal. This does not assert such resolutions exist. -/
theorem ideal_eq_actionIdeal
    (h : ∀ X : C, ∃ (n : ℕ) (a : Fin n → (U ⟶ X)) (b : Fin n → (X ⟶ U)),
      ∑ i, b i ≫ a i = 𝟙 X) :
    t.ideal = actionIdeal U (t.trace U) := by
  classical
  ext X Y f
  obtain ⟨n, a, b, hab⟩ := h X
  exact t.mem_ideal_iff_of_id_eq_sum U Finset.univ a b hab f

end TauCeti.CyclicTrace
