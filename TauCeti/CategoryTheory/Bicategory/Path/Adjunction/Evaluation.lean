/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Adjunction.FullyFaithful
public import TauCeti.CategoryTheory.Bicategory.Path.Adjunction.Basic
public import TauCeti.CategoryTheory.Bicategory.Path.Functor
public import TauCeti.CategoryTheory.Bicategory.Adj.Functor

/-!
# Specified adjunctions under path evaluation

An adjunction between arbitrary paths corresponds to an adjunction between their evaluated
1-cells. Evaluation inserts the concatenation comparison in the unit and its inverse in the
counit. Conversely, these comparisons lift a specified adjunction to the paths. Both round
trips recover the full unit and counit, even when one of the paths is empty.

The inverse reflects the adjunction along the locally fully faithful evaluation pseudofunctor.
No strictness of the ambient bicategory is assumed.

Evaluation also lifts to the bicategory of specified path adjunctions, using
`Pseudofunctor.mapAdj`. Its local functors are equivalences on the categories of
specified adjunctions and conjugate pairs, not just on adjunctions with fixed adjoints.
Comparing the singleton pseudofunctor's action with `toPaths` yields isomorphisms in
`Adj (Paths B)` for the identity and composite adjunctions.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Proposition 2.5 and comparisons 2.7, 2.9–2.10.
-/

public section

open CategoryTheory CategoryTheory.Bicategory Quiver

universe w v u

namespace TauCeti.Bicategory.Paths

variable {B : Type u} [Bicategory.{w, v} B] {a b : Paths B}
  (p : a ⟶ b) (q : b ⟶ a)

/-- Lift an adjunction of evaluated arrows to the given paths by local full faithfulness
of evaluation. The unit and counit insert the concatenation comparisons. -/
def liftAdjunction (adj : p.eval ⊣ q.eval) : p ⊣ q :=
  (evaluation B).liftAdjunction (fun _ _ ↦ { preimage θ := θ }) adj

/-- The lifted unit inserts the inverse concatenation comparison. -/
@[simp]
theorem liftAdjunction_unit (adj : p.eval ⊣ q.eval) :
    (liftAdjunction p q adj).unit = adj.unit ≫ (Path.evalComp p q).inv :=
  ((evaluation B).map₂_liftAdjunction_unit (fun _ _ ↦ { preimage θ := θ }) adj).trans
    (Category.id_comp (obj := a.as ⟶ a.as) _)

/-- The lifted counit inserts the concatenation comparison. -/
@[simp]
theorem liftAdjunction_counit (adj : p.eval ⊣ q.eval) :
    (liftAdjunction p q adj).counit = (Path.evalComp q p).hom ≫ adj.counit :=
  ((evaluation B).map₂_liftAdjunction_counit (fun _ _ ↦ { preimage θ := θ }) adj).trans
    (congrArg (fun θ ↦ (Path.evalComp q p).hom ≫ θ) (Category.comp_id adj.counit))

/-- Evaluation of a lifted adjunction recovers its specified unit and counit. -/
@[simp]
theorem mapAdjunction_liftAdjunction (adj : p.eval ⊣ q.eval) :
    (evaluation B).mapAdjunction (liftAdjunction p q adj) = adj :=
  (evaluation B).mapAdjunction_liftAdjunction (fun _ _ ↦ { preimage θ := θ }) adj

/-- Lifting an evaluated adjunction recovers its specified unit and counit. -/
@[simp]
theorem liftAdjunction_mapAdjunction (adj : p ⊣ q) :
    liftAdjunction p q ((evaluation B).mapAdjunction adj) = adj :=
  (evaluation B).liftAdjunction_mapAdjunction (fun _ _ ↦ { preimage θ := θ }) adj

/-- Evaluation and lifting are inverse on the full specified adjunction data. -/
def evaluationAdjunctionEquiv : (p ⊣ q) ≃ (p.eval ⊣ q.eval) :=
  (evaluation B).adjunctionEquiv (fun _ _ ↦ { preimage θ := θ })

/-- Evaluation acts by Mathlib's pseudofunctor action on adjunctions. -/
@[simp]
theorem evaluationAdjunctionEquiv_apply (adj : p ⊣ q) :
    evaluationAdjunctionEquiv p q adj = (evaluation B).mapAdjunction adj :=
  (evaluation B).adjunctionEquiv_apply _ adj

/-- The inverse correspondence is the specified lift to the original paths. -/
@[simp]
theorem evaluationAdjunctionEquiv_symm_apply (adj : p.eval ⊣ q.eval) :
    (evaluationAdjunctionEquiv p q).symm adj = liftAdjunction p q adj :=
  (evaluation B).adjunctionEquiv_symm_apply _ adj

variable {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- Lifting to singleton paths agrees with the specified singleton transfer. -/
@[simp]
theorem liftAdjunction_toPath (adj : f ⊣ g) :
    liftAdjunction (a := ⟨a⟩) (b := ⟨b⟩) f.toPath g.toPath adj = adj.toPaths := by
  ext
  · erw [liftAdjunction_unit, Adjunction.toPaths_unit]
    erw [Path.evalComp_toPath, Path.evalCons_cons]
    exact Category.comp_id _
  · erw [liftAdjunction_counit, Adjunction.toPaths_counit]
    erw [Path.evalComp_toPath, Path.evalCons_cons]
    exact Category.id_comp _

variable (B)

/-- Evaluation of specified path adjunctions is an equivalence on each hom-category.
Every ambient adjunction is represented by its lift between singleton paths. -/
instance adjunctionEvaluationIsEquivalence (a b : Paths B) :
    ((evaluation B).mapAdj.mapFunctor (Adj.mk a) (Adj.mk b)).IsEquivalence where
  essSurj := {
    mem_essImage f := by
      refine ⟨Adj.Hom.mk (liftAdjunction (a := a) (b := b)
        f.l.toPath f.r.toPath f.adj), ⟨eqToIso ?_⟩⟩
      exact congrArg Adj.Hom.mk (mapAdjunction_liftAdjunction
        (a := a) (b := b) f.l.toPath f.r.toPath f.adj) }

variable {B}

/-- Mapping a specified adjunction by the singleton pseudofunctor agrees with transferring it
to singleton paths. -/
@[simp]
theorem singleton_mapAdjunction {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    (singleton B).mapAdjunction adj = adj.toPaths := by
  ext
  · simp only [Pseudofunctor.mapAdjunction_unit, singleton_mapId_inv, singleton_map₂,
      singleton_mapComp_hom, Adjunction.toPaths_unit]
    -- Path vertical composition is composition in the ambient hom-category.
    erw [Paths.comp₂_def, Paths.comp₂_def, Category.id_comp, Category.comp_id]
  · simp only [Pseudofunctor.mapAdjunction_counit, singleton_mapComp_inv, singleton_map₂,
      singleton_mapId_hom, Adjunction.toPaths_counit]
    -- Path vertical composition is composition in the ambient hom-category.
    erw [Paths.comp₂_def, Paths.comp₂_def, Category.id_comp, Category.comp_id]

/-- The identity adjunction on `a` transferred to singleton paths is isomorphic in `Adj (Paths B)`
to the empty-path identity adjunction, via the identity 2-cell of `𝟙 a`. -/
def singletonAdjunctionIdIso (a : B) :
    @Iso ((Adj.mk (⟨a⟩ : Paths B) : Adj (Paths B)) ⟶ Adj.mk (⟨a⟩ : Paths B)) inferInstance
      (Adj.Hom.mk (Adjunction.id a).toPaths) (𝟙 (Adj.mk (⟨a⟩ : Paths B))) :=
  Adj.iso₂Mk ((singleton B).mapId a) ((singleton B).mapId a).symm (by
    dsimp only [Iso.symm_hom]
    -- Identify the transferred specified adjunction before reusing its conjugate components.
    erw [← singleton_mapAdjunction (Adjunction.id a),
      ← Pseudofunctor.mapAdjunctionIdIso_hom_τl (singleton B) a,
      ← Pseudofunctor.mapAdjunctionIdIso_hom_τr (singleton B) a]
    exact ((singleton B).mapAdjunctionIdIso a).hom.conjugateEquiv_τl)

@[simp]
theorem singletonAdjunctionIdIso_hom_τl (a : B) :
    (singletonAdjunctionIdIso a).hom.τl =
      (𝟙 (𝟙 a) : (𝟙 a).toPath.eval ⟶ (Path.nil : Path a a).eval) := (rfl)

@[simp]
theorem singletonAdjunctionIdIso_hom_τr (a : B) :
    (singletonAdjunctionIdIso a).hom.τr =
      (𝟙 (𝟙 a) : (Path.nil : Path a a).eval ⟶ (𝟙 a).toPath.eval) := (rfl)

@[simp]
theorem singletonAdjunctionIdIso_inv_τl (a : B) :
    (singletonAdjunctionIdIso a).inv.τl =
      (𝟙 (𝟙 a) : (Path.nil : Path a a).eval ⟶ (𝟙 a).toPath.eval) := (rfl)

@[simp]
theorem singletonAdjunctionIdIso_inv_τr (a : B) :
    (singletonAdjunctionIdIso a).inv.τr =
      (𝟙 (𝟙 a) : (𝟙 a).toPath.eval ⟶ (Path.nil : Path a a).eval) := (rfl)

/-- Composing two singleton-path adjunctions is isomorphic in `Adj (Paths B)` to transferring
their composite adjunction, via the identity 2-cells on the composite adjoints. -/
def singletonAdjunctionCompIso {a b c : B} {f₁ : a ⟶ b} {g₁ : b ⟶ a}
    {f₂ : b ⟶ c} {g₂ : c ⟶ b} (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    @Iso ((Adj.mk (⟨a⟩ : Paths B) : Adj (Paths B)) ⟶ Adj.mk (⟨c⟩ : Paths B)) inferInstance
      (Adj.Hom.mk (adj₁.comp adj₂).toPaths)
      ((Adj.Hom.mk adj₁.toPaths : Adj.mk (⟨a⟩ : Paths B) ⟶ Adj.mk (⟨b⟩ : Paths B)) ≫
        Adj.Hom.mk adj₂.toPaths) :=
  Adj.iso₂Mk ((singleton B).mapComp f₁ f₂) ((singleton B).mapComp g₂ g₁).symm (by
    dsimp only [Iso.symm_hom]
    erw [← singleton_mapAdjunction adj₁, ← singleton_mapAdjunction adj₂,
      ← singleton_mapAdjunction (adj₁.comp adj₂)]
    exact (singleton B).conjugateEquiv_mapComp adj₁ adj₂)

@[simp]
theorem singletonAdjunctionCompIso_hom_τl {a b c : B} {f₁ : a ⟶ b} {g₁ : b ⟶ a}
    {f₂ : b ⟶ c} {g₂ : c ⟶ b} (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    (singletonAdjunctionCompIso adj₁ adj₂).hom.τl =
      (𝟙 (f₁ ≫ f₂) : (f₁ ≫ f₂).toPath.eval ⟶ (f₁.toPath.comp f₂.toPath).eval) := (rfl)

@[simp]
theorem singletonAdjunctionCompIso_hom_τr {a b c : B} {f₁ : a ⟶ b} {g₁ : b ⟶ a}
    {f₂ : b ⟶ c} {g₂ : c ⟶ b} (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    (singletonAdjunctionCompIso adj₁ adj₂).hom.τr =
      (𝟙 (g₂ ≫ g₁) : (g₂.toPath.comp g₁.toPath).eval ⟶ (g₂ ≫ g₁).toPath.eval) := (rfl)

@[simp]
theorem singletonAdjunctionCompIso_inv_τl {a b c : B} {f₁ : a ⟶ b} {g₁ : b ⟶ a}
    {f₂ : b ⟶ c} {g₂ : c ⟶ b} (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    (singletonAdjunctionCompIso adj₁ adj₂).inv.τl =
      (𝟙 (f₁ ≫ f₂) : (f₁.toPath.comp f₂.toPath).eval ⟶ (f₁ ≫ f₂).toPath.eval) := (rfl)

@[simp]
theorem singletonAdjunctionCompIso_inv_τr {a b c : B} {f₁ : a ⟶ b} {g₁ : b ⟶ a}
    {f₂ : b ⟶ c} {g₂ : c ⟶ b} (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    (singletonAdjunctionCompIso adj₁ adj₂).inv.τr =
      (𝟙 (g₂ ≫ g₁) : (g₂ ≫ g₁).toPath.eval ⟶ (g₂.toPath.comp g₁.toPath).eval) := (rfl)

end TauCeti.Bicategory.Paths
