/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Discrete

/-!
# Lax monoidal functors out of a discrete monoidal category

Let `M` be an additive monoid. A lax monoidal functor `φ : Discrete M ⥤ C` is a family of objects
`φ m` of `C` with structure maps `φ m ⊗ φ n ⟶ φ (m + n)` and `𝟙_ C ⟶ φ 0`. The laws of the structure
maps compare objects such as `φ (m + n + p)` and `φ (m + (n + p))`, which are equal but not by
definition. As for `CategoryTheory.shiftFunctorAdd'`, this file states them for structure maps
`φ m ⊗ φ n ⟶ φ k` that depend on a proof of `m + n = k`, so that no transport along equalities
occurs in them.

## Main declarations

* `CategoryTheory.Functor.discreteε`: the map `𝟙_ C ⟶ φ 0`;
* `CategoryTheory.Functor.discreteμ`: the map `φ m ⊗ φ n ⟶ φ k` for `m + n = k`;
* `CategoryTheory.Functor.discreteμIso`: this map is an isomorphism if `φ` is monoidal.
-/

public section

namespace CategoryTheory.Functor

open MonoidalCategory LaxMonoidal

variable {M C D : Type*} [AddMonoid M] [Category* C] [MonoidalCategory C] [Category* D]
  [MonoidalCategory D] (φ : Discrete M ⥤ C)

section Lax

variable [φ.LaxMonoidal]

/-- The unit map `𝟙_ C ⟶ φ 0` of a lax monoidal functor `φ` out of a discrete monoidal category.
This is Mathlib's `ε φ` with the target written as `φ.obj ⟨0⟩` instead of `φ.obj (𝟙_ (Discrete M))`,
the form in which the objects occur in the type of `CategoryTheory.Functor.discreteμ`. -/
def discreteε : 𝟙_ C ⟶ φ.obj ⟨0⟩ := ε φ

/-- The structure map `φ m ⊗ φ n ⟶ φ k` of a lax monoidal functor `φ` out of a discrete monoidal
category, for `m + n = k`. -/
def discreteμ {m n k : M} (h : m + n = k) : φ.obj ⟨m⟩ ⊗ φ.obj ⟨n⟩ ⟶ φ.obj ⟨k⟩ :=
  μ φ ⟨m⟩ ⟨n⟩ ≫ φ.map (Discrete.eqToHom h)

lemma discreteε_def : φ.discreteε = ε φ := (rfl)

lemma discreteμ_def {m n k : M} (h : m + n = k) :
    φ.discreteμ h = μ φ ⟨m⟩ ⟨n⟩ ≫ φ.map (Discrete.eqToHom h) := (rfl)

/-- Changing the name of the target degree of `CategoryTheory.Functor.discreteμ`. -/
@[reassoc (attr := simp)]
lemma discreteμ_comp_map {m n k l : M} (h : m + n = k) (f : (⟨k⟩ : Discrete M) ⟶ ⟨l⟩) :
    φ.discreteμ h ≫ φ.map f = φ.discreteμ (h.trans (Discrete.eq_of_hom f)) := by
  rw [discreteμ_def, discreteμ_def, Category.assoc, ← φ.map_comp]
  exact congrArg (fun g ↦ μ φ _ _ ≫ φ.map g) (Subsingleton.elim _ _)

/-- Associativity of the structure maps, for arbitrary names `mn`, `np` and `k` of the intermediate
and total degrees. -/
@[reassoc]
lemma discreteμ_associativity {m n p mn np k : M} (hmn : m + n = mn) (hnp : n + p = np)
    (h : mn + p = k) (h' : m + np = k) :
    φ.discreteμ hmn ▷ φ.obj ⟨p⟩ ≫ φ.discreteμ h =
      (α_ _ _ _).hom ≫ φ.obj ⟨m⟩ ◁ φ.discreteμ hnp ≫ φ.discreteμ h' := by
  subst hmn hnp h
  -- The tensor product of the objects `m` and `n` of `Discrete M` is `m + n` by definition.
  have h₁ : μ φ ⟨m⟩ ⟨n⟩ ▷ φ.obj ⟨p⟩ ≫ μ φ ⟨m + n⟩ ⟨p⟩ ≫ φ.map (Discrete.eqToHom h'.symm) =
      (α_ _ _ _).hom ≫ φ.obj ⟨m⟩ ◁ μ φ ⟨n⟩ ⟨p⟩ ≫ μ φ ⟨m⟩ ⟨n + p⟩ :=
    associativity φ ⟨m⟩ ⟨n⟩ ⟨p⟩
  simp [discreteμ_def, ← reassoc_of% h₁, ← φ.map_comp]

-- The unit laws are not `@[simp]`: the simp lemma `LaxMonoidal.left_unitality` of Mathlib rewrites
-- the unitor of `φ.obj ⟨m⟩` in the opposite direction.
/-- The left unit law of the structure maps. -/
@[reassoc]
lemma discreteε_whiskerRight_comp_discreteμ (m : M) :
    φ.discreteε ▷ φ.obj ⟨m⟩ ≫ φ.discreteμ (zero_add m) = (λ_ _).hom :=
  -- The unit of `Discrete M` is `0`, and its left unitor is given by `zero_add`, by definition.
  (left_unitality φ ⟨m⟩).symm

/-- The right unit law of the structure maps. -/
@[reassoc]
lemma whiskerLeft_discreteε_comp_discreteμ (m : M) :
    φ.obj ⟨m⟩ ◁ φ.discreteε ≫ φ.discreteμ (add_zero m) = (ρ_ _).hom :=
  -- The unit of `Discrete M` is `0`, and its right unitor is given by `add_zero`, by definition.
  (right_unitality φ ⟨m⟩).symm

variable (F : C ⥤ D) [F.LaxMonoidal]

/-- The unit map of a composite lax monoidal functor. -/
@[simp]
lemma discreteε_comp : (φ ⋙ F).discreteε = ε F ≫ F.map φ.discreteε := (rfl)

/-- The structure maps of a composite lax monoidal functor. -/
@[simp]
lemma discreteμ_comp {m n k : M} (h : m + n = k) :
    (φ ⋙ F).discreteμ h = μ F _ _ ≫ F.map (φ.discreteμ h) := by
  simp [discreteμ_def]

end Lax

variable [φ.Monoidal]

/-- The isomorphism `φ m ⊗ φ n ≅ φ k` for a monoidal functor `φ` out of a discrete monoidal
category and `m + n = k`. -/
def discreteμIso {m n k : M} (h : m + n = k) : φ.obj ⟨m⟩ ⊗ φ.obj ⟨n⟩ ≅ φ.obj ⟨k⟩ :=
  Monoidal.μIso φ ⟨m⟩ ⟨n⟩ ≪≫ φ.mapIso (Discrete.eqToIso h)

@[simp]
lemma discreteμIso_hom {m n k : M} (h : m + n = k) :
    (φ.discreteμIso h).hom = φ.discreteμ h := (rfl)

instance : IsIso φ.discreteε := inferInstanceAs (IsIso (ε φ))

instance {m n k : M} (h : m + n = k) : IsIso (φ.discreteμ h) :=
  inferInstanceAs (IsIso (φ.discreteμIso h).hom)

@[simp]
lemma discreteμIso_inv {m n k : M} (h : m + n = k) :
    (φ.discreteμIso h).inv = CategoryTheory.inv (φ.discreteμ h) := by
  simp only [← discreteμIso_hom, IsIso.Iso.inv_hom]

end CategoryTheory.Functor
