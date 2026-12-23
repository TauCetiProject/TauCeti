/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic

/-!
# Augmented simplicial commutative algebras as augmented simplicial rings

An augmented simplicial commutative algebra over a commutative ring `A` has an underlying augmented
simplicial commutative ring, obtained by forgetting the algebra structures degreewise
(`CategoryTheory.SimplicialObject.Augmented.toCommRingCat`). This lets augmented simplicial
algebras over different base rings be compared by morphisms of augmented simplicial rings. For `P`
augmented to `B` over `A` and `P'` augmented to `B'` over `A'`, such a morphism lies over ring
homomorphisms `a : A →+* A'` and `b : B →+* B'` if it is `b` on the augmentation objects and is
compatible with the scalars through `a`
(`CategoryTheory.SimplicialObject.Augmented.IsOver`).

If the underlying augmented simplicial set of `P` has an extra degeneracy, then `P_1 ⇉ P_0 → B` is
exact: `P_0 → B` is surjective
(`CategoryTheory.SimplicialObject.Augmented.augmentation_surjective_of_extraDegeneracy`), and every
element of its kernel is `d₀ q` for some `q` with `d₁ q = 0`
(`CategoryTheory.SimplicialObject.Augmented.exists_δ_zero_eq_of_extraDegeneracy`). The extra
degeneracy is only a map of sets, so it is not part of a contraction of simplicial algebras.
-/

public section

open CategoryTheory Opposite Simplicial

universe u

namespace CategoryTheory.SimplicialObject.Augmented

section

variable (A : Type u) [CommRing A]

/-- The underlying augmented simplicial commutative ring of an augmented simplicial algebra. -/
abbrev toCommRingCat : SimplicialObject.Augmented (CommAlgCat.{u} A) ⥤
    SimplicialObject.Augmented CommRingCat.{u} :=
  (SimplicialObject.Augmented.whiskering _ _).obj (forget₂ (CommAlgCat.{u} A) CommRingCat.{u})

/-- In each degree, the augmentation of the underlying augmented simplicial ring is the ring
homomorphism underlying the augmentation of the simplicial algebra. -/
lemma toCommRingCat_obj_hom_app (P : SimplicialObject.Augmented (CommAlgCat.{u} A))
    (n : SimplexCategoryᵒᵖ) :
    ((toCommRingCat A).obj P).hom.app n =
      (forget₂ (CommAlgCat.{u} A) CommRingCat.{u}).map (P.hom.app n) :=
  -- Whiskering composes with the identity which compares the two constant simplicial objects.
  Category.comp_id _

end

variable {A : Type u} [CommRing A] (P : SimplicialObject.Augmented (CommAlgCat.{u} A))

/-- The augmentation of an augmented simplicial algebra in degree `n`, as a homomorphism of
algebras. -/
abbrev augmentation (n : SimplexCategoryᵒᵖ) : P.left.obj n →ₐ[A] P.right :=
  (P.hom.app n).hom

lemma augmentation_map {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (t : P.left.obj n) :
    P.augmentation m ((P.left.map θ).hom t) = P.augmentation n t :=
  congrArg (fun φ ↦ φ.hom t) ((P.hom.naturality θ).trans (Category.comp_id _))

section ExtraDegeneracy

variable {P} (ed : ExtraDegeneracy (((whiskering _ _).obj (forget (CommAlgCat.{u} A))).obj P))

/-- An extra degeneracy of the underlying augmented simplicial set of `P`, as a map between the
underlying sets of the terms of `P`. -/
def extraDegeneracyMap (n : ℕ) : P.left _⦋n⦌ → P.left _⦋n + 1⦌ := ed.s n

lemma extraDegeneracyMap_def (n : ℕ) (x : P.left _⦋n⦌) : extraDegeneracyMap ed n x = ed.s n x :=
  (rfl)

@[simp]
lemma δ_zero_extraDegeneracyMap (n : ℕ) (x : P.left _⦋n⦌) :
    (P.left.δ 0).hom (extraDegeneracyMap ed n x) = x :=
  congr($(ed.s_comp_δ₀ n) x)

@[simp]
lemma δ_succ_extraDegeneracyMap (n : ℕ) (i : Fin (n + 2)) (x : P.left _⦋n + 1⦌) :
    (P.left.δ i.succ).hom (extraDegeneracyMap ed (n + 1) x) =
      extraDegeneracyMap ed n ((P.left.δ i).hom x) :=
  congr($(ed.s_comp_δ n i) x)

/-- The face `d₁` of the extra degeneracy of `x` in `P_0` depends only on the image of `x` in
`B`. -/
lemma δ_one_extraDegeneracyMap_zero_eq {x y : P.left _⦋0⦌}
    (h : P.augmentation _ x = P.augmentation _ y) :
    (P.left.δ (n := 0) 1).hom (extraDegeneracyMap ed 0 x) =
      (P.left.δ (n := 0) 1).hom (extraDegeneracyMap ed 0 y) :=
  (congr($(ed.s₀_comp_δ₁) x)).trans ((congrArg ed.s' h).trans (congr($(ed.s₀_comp_δ₁) y)).symm)

include ed in
/-- If the underlying augmented simplicial set of `P` has an extra degeneracy, then `P_0 → B` is
surjective. -/
lemma augmentation_surjective_of_extraDegeneracy :
    Function.Surjective (P.augmentation (op ⦋0⦌)) :=
  fun b ↦ ⟨ed.s' b, congr($(ed.s'_comp_ε) b)⟩

include ed in
/-- If the underlying augmented simplicial set of `P` has an extra degeneracy, then every element of
the kernel of `P_0 → B` is `d₀ q` for some `q` with `d₁ q = 0`. -/
lemma exists_δ_zero_eq_of_extraDegeneracy (x : P.left _⦋0⦌) (hx : P.augmentation _ x = 0) :
    ∃ q : P.left _⦋1⦌, (P.left.δ (n := 0) 0).hom q = x ∧ (P.left.δ (n := 0) 1).hom q = 0 := by
  refine ⟨extraDegeneracyMap ed 0 x - extraDegeneracyMap ed 0 0, ?_, ?_⟩
  · rw [map_sub, δ_zero_extraDegeneracyMap, δ_zero_extraDegeneracyMap, sub_zero]
  · rw [map_sub, δ_one_extraDegeneracyMap_zero_eq ed (hx.trans (map_zero _).symm), sub_self]

end ExtraDegeneracy

section IsOver

variable {A' A'' : Type u} [CommRing A'] [CommRing A'']
  {P : SimplicialObject.Augmented (CommAlgCat.{u} A)}
  {P' : SimplicialObject.Augmented (CommAlgCat.{u} A')}
  {P'' : SimplicialObject.Augmented (CommAlgCat.{u} A'')}

variable (φ : (toCommRingCat A).obj P ⟶ (toCommRingCat A').obj P') (a : A →+* A')
  (b : P.right →+* P'.right)

/-- The homomorphism of rings in degree `n` underlying a morphism of augmented simplicial rings. -/
abbrev ringMap (φ : (toCommRingCat A).obj P ⟶ (toCommRingCat A').obj P') (n : SimplexCategoryᵒᵖ) :
    P.left.obj n →+* P'.left.obj n :=
  (φ.left.app n).hom

/-- A morphism `φ` of the underlying augmented simplicial rings of `P`, augmented to `B` over `A`,
and `P'`, augmented to `B'` over `A'`, lies over the ring homomorphisms `a : A →+* A'` and
`b : B →+* B'` when it is `b` on the augmentation objects and is compatible with the scalars
through `a`. -/
structure IsOver : Prop where
  left_algebraMap (n : SimplexCategoryᵒᵖ) (r : A) :
    ringMap φ n (algebraMap A (P.left.obj n) r) = algebraMap A' (P'.left.obj n) (a r)
  right_hom : φ.right.hom = b

variable {φ a b}

lemma IsOver.augmentation (h : IsOver φ a b) (n : SimplexCategoryᵒᵖ) (t : P.left.obj n) :
    P'.augmentation n (ringMap φ n t) = b (P.augmentation n t) := by
  have h₁ : φ.left.app n ≫ ((toCommRingCat A').obj P').hom.app n =
      ((toCommRingCat A).obj P).hom.app n ≫ φ.right := congr_app φ.w n
  rw [toCommRingCat_obj_hom_app, toCommRingCat_obj_hom_app, CommAlgCat.forget₂_commRingCat_map,
    CommAlgCat.forget₂_commRingCat_map] at h₁
  rw [← h.right_hom]
  exact ConcreteCategory.congr_hom h₁ t

/-- The identity morphism lies over the identities. -/
lemma IsOver.id : IsOver (𝟙 ((toCommRingCat A).obj P)) (RingHom.id A) (RingHom.id P.right) :=
  ⟨fun _ _ ↦ rfl, rfl⟩

/-- Morphisms of augmented simplicial rings over ring homomorphisms compose. -/
lemma IsOver.comp {ψ : (toCommRingCat A').obj P' ⟶ (toCommRingCat A'').obj P''} {a' : A' →+* A''}
    {b' : P'.right →+* P''.right} (h : IsOver φ a b) (h' : IsOver ψ a' b') :
    IsOver (φ ≫ ψ) (a'.comp a) (b'.comp b) where
  left_algebraMap n r :=
    (congrArg (ringMap ψ n) (h.left_algebraMap n r)).trans (h'.left_algebraMap n (a r))
  right_hom := by
    rw [← h.right_hom, ← h'.right_hom]
    rfl

end IsOver

end CategoryTheory.SimplicialObject.Augmented
