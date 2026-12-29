/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.CategoryTheory.Abelian.Injective.Basic
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.Algebra.Homology.ShortComplex.Injective

/-!
# Dimension shifting a natural isomorphism by effacements

For short exact sequences `0 ⟶ X ⟶ I ⟶ Y ⟶ 0` with `X` satisfying `P` and `I` satisfying `Q`,
`CategoryTheory.Functor.EffacementBoundary` records natural exact sequences
`F I ⟶ F Y ⟶ F' X ⟶ 0`. In a balanced preadditive target, the second map is a cokernel
(`CategoryTheory.Functor.EffacementBoundary.isColimit`).

Suppose the source is abelian with enough injectives and the target preadditive and balanced.
If `Q` contains the injectives, a natural isomorphism between `F` and `G` on the injectives
and all admissible quotients induces one between `F'` and `G'` on `P`, compatible with
every admissible boundary
(`CategoryTheory.Functor.EffacementBoundary.exists_iso_of_effacement`).
Compatibility includes sequences with noninjective middle terms.

Adapted from Richard Eager's unpublished Lean formalization of Grassmannians.
The projection calculation follows the Tau Ceti contributors' degree-one comparison
in `TauCeti.Topology.Sheaves.Leray.One`.
-/

public section

open CategoryTheory

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D]

section

variable [Limits.HasZeroMorphisms C] [Limits.HasZeroMorphisms D]

/-- Natural epimorphic boundaries, exact after `F.map S.g`, for short exact sequences
whose first and second objects satisfy `P` and `Q`. -/
structure EffacementBoundary (F F' : C ⥤ D) (P Q : C → Prop) where
  /-- The connecting map. -/
  δ {S : ShortComplex C} : S.ShortExact → P S.X₁ → Q S.X₂ → (F.obj S.X₃ ⟶ F'.obj S.X₁)
  comp_δ {S : ShortComplex C} (s : S.ShortExact) (x : P S.X₁) (i : Q S.X₂) :
    F.map S.g ≫ δ s x i = 0
  exact {S : ShortComplex C} (s : S.ShortExact) (x : P S.X₁) (i : Q S.X₂) :
    (ShortComplex.mk _ _ (comp_δ s x i)).Exact
  epi {S : ShortComplex C} (s : S.ShortExact) (x : P S.X₁) (i : Q S.X₂) :
    Epi (δ s x i)
  naturality {S T : ShortComplex C} (φ : S ⟶ T)
      (s : S.ShortExact) (x : P S.X₁) (i : Q S.X₂)
      (t : T.ShortExact) (y : P T.X₁) (j : Q T.X₂) :
    F.map φ.τ₃ ≫ δ t y j = δ s x i ≫ F'.map φ.τ₁

attribute [reassoc (attr := simp)] EffacementBoundary.comp_δ

end

namespace EffacementBoundary

variable {F G F' G' : C ⥤ D} {P Q R : C → Prop} [Preadditive D] [Balanced D]

/-- In a balanced preadditive target, the boundary of an admissible short exact sequence
presents `F'.obj S.X₁` as the cokernel of `F.map S.g`. -/
noncomputable def isColimit [Limits.HasZeroMorphisms C] (d : EffacementBoundary F F' P Q)
    {S : ShortComplex C} (s : S.ShortExact) (x : P S.X₁) (i : Q S.X₂) :
    Limits.IsColimit (Limits.CokernelCofork.ofπ (d.δ s x i) (d.comp_δ s x i)) := by
  have := d.epi s x i
  exact (d.exact s x i).gIsCokernel

/-- Suppose the source is abelian with enough injectives, the target is balanced and
preadditive, and `Q` contains all injectives. A natural isomorphism on a class `R` containing
the injectives and all admissible quotients induces a natural isomorphism on `P` compatible
with both boundaries for every admissible sequence, even if its middle term is not injective. -/
theorem exists_iso_of_effacement [Abelian C] [EnoughInjectives C]
    (d : EffacementBoundary F F' P Q) (d' : EffacementBoundary G G' P Q)
    (hQ : ∀ I, Injective I → Q I) (hR : ∀ I, Injective I → R I)
    (hS : ∀ {S : ShortComplex C}, S.ShortExact → P S.X₁ → Q S.X₂ → R S.X₃)
    (e : ∀ X, R X → (F.obj X ≅ G.obj X))
    (he : ∀ {X Y} (u : X ⟶ Y) (x : R X) (y : R Y),
      F.map u ≫ (e Y y).hom = (e X x).hom ≫ G.map u) :
    ∃ t : ∀ X, P X → (F'.obj X ≅ G'.obj X),
      (∀ {X Y} (u : X ⟶ Y) (x : P X) (y : P Y),
        F'.map u ≫ (t Y y).hom = (t X x).hom ≫ G'.map u) ∧
      ∀ {S : ShortComplex C} (s : S.ShortExact) (x : P S.X₁) (i : Q S.X₂),
        d.δ s x i ≫ (t S.X₁ x).hom = (e S.X₃ (hS s x i)).hom ≫ d'.δ s x i := by
  let S₀ := fun X : C ↦ TauCeti.injectiveCokernelSequence X
  let s₀ := fun X : C ↦ TauCeti.injectiveCokernelSequence_shortExact X
  let i₀ := fun X : C ↦ hQ (Injective.under X) inferInstance
  let r₀ := fun X : C ↦ hR (Injective.under X) inferInstance
  -- Compare the two cokernels for each chosen injective effacement.
  let t (X : C) (x : P X) : F'.obj X ≅ G'.obj X :=
    Limits.CokernelCofork.mapIsoOfIsColimit
      (d.isColimit (s₀ X) x (i₀ X))
      (d'.isColimit (s₀ X) x (i₀ X))
      (Arrow.isoMk (e (S₀ X).X₂ (r₀ X))
        (e (S₀ X).X₃ (hS (s₀ X) x (i₀ X)))
        (he (S₀ X).g (r₀ X) (hS (s₀ X) x (i₀ X))).symm)
  have ht (X : C) (x : P X) :
      d.δ (s₀ X) x (i₀ X) ≫ (t X x).hom =
        (e (S₀ X).X₃ (hS (s₀ X) x (i₀ X))).hom ≫ d'.δ (s₀ X) x (i₀ X) := by
    simp only [t, Limits.CokernelCofork.mapIsoOfIsColimit_hom]
    conv_lhs =>
      arg 1
      rw [← Limits.CokernelCofork.π_ofπ _ _ (d.comp_δ (s₀ X) x (i₀ X))]
    rw [Limits.CokernelCofork.π_mapOfIsColimit, Limits.CokernelCofork.π_ofπ]
    -- The right component of the arrow is the chosen comparison on the quotient.
    rfl
  -- Lift a morphism into the chosen effacement and use both naturality squares.
  have hmap {S : ShortComplex C} (s : S.ShortExact) (x : P S.X₁) (i : Q S.X₂)
      {Y : C} (y : P Y) (u : S.X₁ ⟶ Y) :
      d.δ s x i ≫ F'.map u ≫ (t Y y).hom =
        (e S.X₃ (hS s x i)).hom ≫ d'.δ s x i ≫ G'.map u := by
    let φ := s.homOfInjective (T := S₀ Y) u
    have hf : φ.τ₁ = u := s.homOfInjective_τ₁ (T := S₀ Y) u
    rw [← hf, ← Category.assoc, ← d.naturality φ s x i (s₀ Y) y (i₀ Y)]
    rw [Category.assoc, ht, ← Category.assoc (F.map φ.τ₃)]
    rw [he φ.τ₃ (hS s x i) (hS (s₀ Y) y (i₀ Y))]
    rw [Category.assoc, d'.naturality φ s x i (s₀ Y) y (i₀ Y)]
  refine ⟨t, ?_, ?_⟩
  · intro X Y u x y
    have := d.epi (s₀ X) x (i₀ X)
    apply (cancel_epi (d.δ (s₀ X) x (i₀ X))).1
    rw [hmap (s₀ X) x (i₀ X) y u]
    rw [← Category.assoc, ← Category.assoc, ht]
  · intro S s x i
    simpa only [Functor.map_id, Category.id_comp, Category.comp_id] using hmap s x i x (𝟙 S.X₁)

end EffacementBoundary

end CategoryTheory.Functor
