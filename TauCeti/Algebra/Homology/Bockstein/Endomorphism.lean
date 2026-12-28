/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# The Bockstein differential for a short exact sequence of complexes

Given a short exact sequence of complexes and a map from its kernel
to the middle term, compose the connecting morphism with the projection
through this map. The result squares to zero by exactness. For a quotient
by a regular scalar the kernel is the original complex, and one uses
the identity map into the middle term.

The construction keeps the shape of the original complex. A comparison
which is a quasi-isomorphism on the quotients induces an isomorphism
of the resulting Bockstein complexes.
-/

public noncomputable section

open CategoryTheory HomologicalComplex

namespace CategoryTheory.ShortComplex.ShortExact

variable {C ι : Type*} [Category* C] [Abelian C] {c : ComplexShape ι}
  {S T : ShortComplex (HomologicalComplex C c)}
  (hS : S.ShortExact) (u : S.X₁ ⟶ S.X₂)

/-- The connecting map followed by reduction using the given kernel identification. -/
@[expose] def bockstein (i j : ι) (hij : c.Rel i j) :
    S.X₃.homology i ⟶ S.X₃.homology j :=
  hS.δ i j hij ≫ HomologicalComplex.homologyMap u j ≫ HomologicalComplex.homologyMap S.g j

@[reassoc (attr := simp)]
theorem comp_bockstein (i j : ι) (hij : c.Rel i j) :
    HomologicalComplex.homologyMap S.g i ≫ hS.bockstein u i j hij = 0 := by
  rw [bockstein, hS.comp_δ_assoc, Limits.zero_comp]

@[reassoc (attr := simp)]
theorem bockstein_comp_bockstein (v : S.X₁ ⟶ S.X₂) (i j k : ι)
    (hij : c.Rel i j) (hjk : c.Rel j k) :
    hS.bockstein u i j hij ≫ hS.bockstein v j k hjk = 0 := by
  rw [bockstein, Category.assoc, Category.assoc, comp_bockstein, Limits.comp_zero,
    Limits.comp_zero]

/-- The quotient homology equipped with the Bockstein differential. -/
@[expose] def bocksteinComplex : HomologicalComplex C c := by
  classical
  exact
    { X := fun i ↦ S.X₃.homology i
      d := fun i j ↦ if hij : c.Rel i j then hS.bockstein u i j hij else 0
      shape := fun i j hij ↦ dite_eq_right hij
      d_comp_d' := fun i j k hij hjk ↦ by
        rw [dite_eq_left hij, dite_eq_left hjk, bockstein_comp_bockstein] }

theorem bocksteinComplex_d (i j : ι) (hij : c.Rel i j) :
    (hS.bocksteinComplex u).d i j = hS.bockstein u i j hij := by
  classical
  exact dite_eq_left hij

variable (hT : T.ShortExact) (v : T.X₁ ⟶ T.X₂)
  (a : S ⟶ T) (ha : u ≫ a.τ₂ = a.τ₁ ≫ v)

include ha in
@[reassoc]
theorem bockstein_naturality (i j : ι) (hij : c.Rel i j) :
    hS.bockstein u i j hij ≫ HomologicalComplex.homologyMap a.τ₃ j =
      HomologicalComplex.homologyMap a.τ₃ i ≫ hT.bockstein v i j hij := by
  rw [bockstein, bockstein, Category.assoc, Category.assoc, ← HomologicalComplex.homologyMap_comp,
    ← a.comm₂₃, HomologicalComplex.homologyMap_comp,
    ← Category.assoc (HomologicalComplex.homologyMap u j),
    ← HomologicalComplex.homologyMap_comp, ha, HomologicalComplex.homologyMap_comp,
    Category.assoc, HomologySequence.δ_naturality_assoc a hS hT]

/-- Comparison map on Bockstein complexes. -/
@[expose] def bocksteinMap : hS.bocksteinComplex u ⟶ hT.bocksteinComplex v where
  f i := HomologicalComplex.homologyMap a.τ₃ i
  comm' i j hij := by
    rw [bocksteinComplex_d _ _ i j hij, bocksteinComplex_d _ _ i j hij]
    exact (bockstein_naturality hS u hT v a ha i j hij).symm

@[simp] theorem bocksteinMap_f (i : ι) :
    (hS.bocksteinMap u hT v a ha).f i = HomologicalComplex.homologyMap a.τ₃ i := rfl

instance [h : _root_.QuasiIso a.τ₃] : IsIso (hS.bocksteinMap u hT v a ha) := by
  have : ∀ i, IsIso ((hS.bocksteinMap u hT v a ha).f i) := fun i ↦ by
    rw [bocksteinMap_f]
    exact (quasiIsoAt_iff_isIso_homologyMap a.τ₃ i).mp (h.quasiIsoAt i)
  exact HomologicalComplex.Hom.isIso_of_components _

end CategoryTheory.ShortComplex.ShortExact
