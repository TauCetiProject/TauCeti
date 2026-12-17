/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Fractions

/-!
# Equality of chain maps in the derived category

The calculus of right fractions in the homotopy category gives a common quasi-isomorphism
after which two chain maps representing the same derived morphism are homotopic.
-/

public section

open CategoryTheory HomologicalComplex

namespace DerivedCategory

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- Chain maps that agree in the derived category become homotopic after precomposition
with a quasi-isomorphism. -/
lemma exists_quasiIso_homotopy_of_Q_map_eq {P M : CochainComplex C ℤ} (f g : P ⟶ M)
    (h : Q.map f = Q.map g) :
    ∃ (K : CochainComplex C ℤ) (s : K ⟶ P), QuasiIso s ∧ Nonempty (Homotopy (s ≫ f) (s ≫ g)) := by
  let L := HomotopyCategory.quotient C (.up ℤ)
  have he : Qh.map (L.map f) = Qh.map (L.map g) := by
    rw [← cancel_mono ((quotientCompQhIso C).hom.app M),
      quotientCompQhIso_hom_naturality, quotientCompQhIso_hom_naturality, h]
  obtain ⟨A, s, hs, hfg⟩ := (MorphismProperty.map_eq_iff_precomp Qh
    (HomotopyCategory.quasiIso C (.up ℤ)) _ _).mp he
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective A
  obtain ⟨s, rfl⟩ := L.map_surjective s
  have : QuasiIso s := by
    rwa [← mem_quasiIso_iff, ← HomotopyCategory.quotient_map_mem_quasiIso_iff]
  refine ⟨K, s, this, ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩⟩
  rw [Functor.map_comp, Functor.map_comp]
  exact hfg

end DerivedCategory
