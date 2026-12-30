/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.UniversalConstruction.Basic
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Trace.Basic

/-!
# Cyclic traces and negligible morphisms

A scalar-valued cyclic trace is a linear functional on each endomorphism module,
invariant under exchanging the two factors of a composable loop. A morphism is
negligible if every reverse morphism closes it to a loop of trace zero. Cyclicity
makes these morphisms a two-sided ideal, so the existing ideal quotient applies.

Evaluating the left pivotal trace gives a cyclic trace. The abstract interface also
allows closure operations to be used before a pivotal structure has been constructed.

## References

* P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor categories*, §4.7.
* H. Goertz, L. Marino and P. Wedrich, *Monoidal 2-categories from foam evaluation*,
  arXiv:2602.11120v1, Lemmas 3.18–3.19.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

universe u v w

/-- Linear functionals on endomorphisms satisfying cyclicity across different objects. -/
@[ext]
structure CyclicTrace (R : Type w) [CommRing R] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear R C] where
  /-- The trace at each object. -/
  trace (X : C) : (X ⟶ X) →ₗ[R] R
  /-- Cutting a loop at either of its two composable factors gives the same scalar. -/
  cyclic {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) : trace X (f ≫ g) = trace Y (g ≫ f)

namespace CyclicTrace

open UniversalConstruction

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear R C] (t : CyclicTrace R C)

/-- Morphisms whose trace against every reverse morphism vanishes. -/
def ideal : MorphismIdeal C where
  hom X Y := (radical X (t.trace X) Y).toAddSubgroup
  comp_mem_left := by
    intro X Y Z f g hg
    simp only [Submodule.mem_toAddSubgroup, mem_radical_iff] at hg ⊢
    intro h
    rw [Category.assoc, t.cyclic]
    simpa only [Category.assoc] using hg (h ≫ f)
  comp_mem_right := by
    intro X Y Z f g hf
    simp only [Submodule.mem_toAddSubgroup, mem_radical_iff] at hf ⊢
    intro h
    simpa only [Category.assoc] using hf (g ≫ h)

/-- Membership in the trace ideal is detected by all reverse morphisms. -/
@[simp]
theorem mem_ideal_iff {X Y : C} (f : X ⟶ Y) :
    f ∈ t.ideal.hom X Y ↔ ∀ g : Y ⟶ X, t.trace X (f ≫ g) = 0 := by
  exact mem_radical_iff X (t.trace X) f

/-- A negligible endomorphism has trace zero. -/
theorem trace_eq_zero_of_mem_ideal {X : C} {f : X ⟶ X}
    (hf : f ∈ t.ideal.hom X X) : t.trace X f = 0 := by
  simpa using (t.mem_ideal_iff f).mp hf (𝟙 X)

/-- Scalar evaluation of the left pivotal trace is a cyclic trace. -/
noncomputable def ofLeftTrace [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear R C]
    (ev : (𝟙_ C ⟶ 𝟙_ C) →ₗ[R] R) : CyclicTrace R C where
  trace X :=
    { toFun := fun f ↦ ev (leftTrace f)
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  cyclic f g := congrArg ev (leftTrace_comm f g)

@[simp]
theorem ofLeftTrace_trace [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear R C]
    (ev : (𝟙_ C ⟶ 𝟙_ C) →ₗ[R] R) {X : C} (f : X ⟶ X) :
    (ofLeftTrace ev).trace X f = ev (leftTrace f) := (rfl)

end CyclicTrace

end TauCeti
