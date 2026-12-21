/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Detecting scalar linearity through a comparison square

A faithful scalar-linear functor detects scalar linearity of a functor composed with it.
An essentially surjective linear functor detects linearity by precomposition, even without
fullness (`CategoryTheory.Functor.linear_of_essSurj_comp`). Together these detection results
give invariance under a naturally commuting square of scalar-linear comparisons.
In particular, scalar-linear equivalences of source and target preserve linearity. The opposite of
a linear functor is linear (`CategoryTheory.Functor.op_linear`).

Additive maps from the Hom functor `Hom(X, Q(-))` of a scalar-linear functor `Q` to a functor `G`
with values in modules are automatically scalar-linear once they are natural, provided scalars act
on the values of `G` through the images of scalar multiples of identities, as they do when `G` is
scalar-linear (`CategoryTheory.Functor.map_smul_of_naturality`).

## Identity, composite and inverse equivalences

The functor of the identity equivalence is the identity functor, and the functor of a composite
equivalence is the composite of the two functors. The first is therefore additive and linear, and
the second is additive or linear as soon as both factors are. The functors of the inverse
and of the opposite equivalence are linear when the original functor is. These six facts are
instances, so that statements about additive or linear equivalences can be specialized to
`CategoryTheory.Equivalence.refl`, `CategoryTheory.Equivalence.trans`,
`CategoryTheory.Equivalence.symm` and `CategoryTheory.Equivalence.op`. In particular, the
existence of a linear equivalence is invariant under linear equivalences of source and target
(`CategoryTheory.Equivalence.exists_linear_congr`).
-/

public section

namespace CategoryTheory.Functor

variable (R : Type*) [Semiring R]
  {C D E C' D' : Type*} [Category* C] [Category* D] [Category* E]
  [Category* C'] [Category* D']
  [Preadditive C] [Preadditive D] [Preadditive E] [Preadditive C'] [Preadditive D']
  [CategoryTheory.Linear R C] [CategoryTheory.Linear R D] [CategoryTheory.Linear R E]
  [CategoryTheory.Linear R C'] [CategoryTheory.Linear R D']

/-- A faithful scalar-linear functor detects linearity of a functor composed with it. -/
lemma linear_of_comp_faithful (F : C ⥤ D) (G : D ⥤ E) [G.Linear R] [G.Faithful]
    [(F ⋙ G).Linear R] : F.Linear R where
  map_smul f r := G.map_injective (by
    simpa only [comp_map, G.map_smul] using (F ⋙ G).map_smul r f)

/-- The opposite of a linear functor is linear for the opposite linear structures. -/
instance op_linear (F : C ⥤ D) [F.Linear R] : F.op.Linear R where
  map_smul f r := Quiver.Hom.unop_inj (F.map_smul r f.unop)

/-- **Scalar commutation**: for an `R`-linear category `C`, the image under any functor of a
morphism `f : X ⟶ Y` commutes with the images of `r • 𝟙`. -/
theorem map_smul_id_comp_map {R : Type*} [Semiring R] {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [CategoryTheory.Linear R C] (H : C ⥤ D) {X Y : C} (f : X ⟶ Y) (r : R) :
    H.map (r • 𝟙 X) ≫ H.map f = H.map f ≫ H.map (r • 𝟙 Y) := by
  rw [← H.map_comp, ← H.map_comp, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    Category.comp_id]

/-- A linear essentially surjective functor detects linearity by precomposition.
Fullness is unnecessary since linearity can be checked on scalar multiples of identity
morphisms. -/
lemma linear_of_essSurj_comp (F : C ⥤ D) [F.Linear R] [F.EssSurj]
    (G : D ⥤ E) [(F ⋙ G).Linear R] : G.Linear R := by
  rw [Functor.linear_iff]
  intro X r
  let e := F.objObjPreimageIso X
  have h : G.map (r • 𝟙 (F.obj (F.objPreimage X))) =
      r • 𝟙 (G.obj (F.obj (F.objPreimage X))) := by
    rw [← F.map_id, ← F.map_smul, ← Functor.comp_map, Functor.map_smul, Functor.map_id]
    rfl
  rw [← cancel_epi (G.map e.hom), ← map_smul_id_comp_map, h]
  simp

/-- Scalar linearity is invariant under a naturally commuting square whose source comparison
is essentially surjective and linear, and whose target comparison is faithful and linear.
In particular this applies to a square of scalar-linear equivalences. -/
lemma linear_iff_of_comp_iso (F : C ⥤ D) (G : C' ⥤ D') (U : C ⥤ C') (V : D ⥤ D')
    [U.Linear R] [U.EssSurj] [V.Linear R] [V.Faithful]
    (e : F ⋙ V ≅ U ⋙ G) : F.Linear R ↔ G.Linear R := by
  constructor
  · intro h
    let := h
    let := linear_of_iso R e
    exact linear_of_essSurj_comp R U G
  · intro h
    let := h
    let := linear_of_iso R e.symm
    exact linear_of_comp_faithful R F V

/-- **Natural additive maps are linear.** Let `Q : C ⥤ D` be an `R`-linear functor, `X` an object
of `D`, and `G : C ⥤ ModuleCat R` a functor on which a scalar `r` acts through `G.map (r • 𝟙 N)`,
as it does when `G` is `R`-linear. Additive maps `e N : (X ⟶ Q.obj N) →+ G.obj N`, natural in
`N : C`, commute with scalars. -/
theorem map_smul_of_naturality {R : Type*} [Ring R] {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [CategoryTheory.Linear R C] [CategoryTheory.Linear R D]
    (Q : C ⥤ D) [Q.Linear R] (G : C ⥤ ModuleCat R)
    (hG : ∀ (N : C) (r : R) (x : G.obj N), G.map (r • 𝟙 N) x = r • x) {X : D}
    (e : ∀ N : C, (X ⟶ Q.obj N) →+ G.obj N)
    (he : ∀ {N N' : C} (g : N ⟶ N') (φ : X ⟶ Q.obj N), e N' (φ ≫ Q.map g) = G.map g (e N φ))
    {N : C} (r : R) (φ : X ⟶ Q.obj N) : e N (r • φ) = r • e N φ := by
  -- On both sides `r` acts through the image of `r • 𝟙 N`.
  rw [← hG, ← he, Q.map_smul, Q.map_id, Linear.comp_smul, Category.comp_id]

end CategoryTheory.Functor

namespace CategoryTheory.Equivalence

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Preadditive C] [Preadditive D] [Preadditive E]

/-- The functor of the identity equivalence is additive. -/
instance refl_functor_additive : (Equivalence.refl : C ≌ C).functor.Additive :=
  inferInstanceAs (𝟭 C).Additive

/-- The functor of a composite of equivalences with additive functors is additive. -/
instance trans_functor_additive (e : C ≌ D) (e' : D ≌ E) [e.functor.Additive]
    [e'.functor.Additive] : (e.trans e').functor.Additive :=
  inferInstanceAs (e.functor ⋙ e'.functor).Additive

variable (R : Type*) [Semiring R] [Linear R C] [Linear R D] [Linear R E]

/-- The functor of the identity equivalence is linear. -/
instance refl_functor_linear : (Equivalence.refl : C ≌ C).functor.Linear R :=
  inferInstanceAs ((𝟭 C).Linear R)

/-- The functor of a composite of equivalences with linear functors is linear. -/
instance trans_functor_linear (e : C ≌ D) (e' : D ≌ E) [e.functor.Linear R]
    [e'.functor.Linear R] : (e.trans e').functor.Linear R :=
  inferInstanceAs ((e.functor ⋙ e'.functor).Linear R)

/-- The functor of the inverse of an equivalence with linear functor is linear. -/
instance symm_functor_linear (e : C ≌ D) [e.functor.Linear R] : e.symm.functor.Linear R :=
  inferInstanceAs (e.inverse.Linear R)

/-- The functor of the opposite of an equivalence with linear functor is linear. -/
instance op_functor_linear (e : C ≌ D) [e.functor.Linear R] : e.op.functor.Linear R :=
  inferInstanceAs (e.functor.op.Linear R)

/-- **Transport of linear equivalences.** Along `R`-linear equivalences `E₁ : C ≌ C'` and
`E₂ : D ≌ D'`, there is an `R`-linear equivalence `C ≌ D` exactly when there is an `R`-linear
equivalence `C' ≌ D'`. -/
theorem exists_linear_congr {C' D' : Type*} [Category* C'] [Category* D'] [Preadditive C']
    [Preadditive D'] [Linear R C'] [Linear R D'] (E₁ : C ≌ C') (E₂ : D ≌ D')
    [E₁.functor.Linear R] [E₂.functor.Linear R] :
    (∃ e : C ≌ D, e.functor.Linear R) ↔ ∃ e : C' ≌ D', e.functor.Linear R :=
  ⟨fun ⟨e, _⟩ ↦ ⟨E₁.symm.trans (e.trans E₂), inferInstance⟩,
    fun ⟨e, _⟩ ↦ ⟨E₁.trans (e.trans E₂.symm), inferInstance⟩⟩

end CategoryTheory.Equivalence
