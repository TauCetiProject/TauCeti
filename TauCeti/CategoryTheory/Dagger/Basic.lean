/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Basic
public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import TauCeti.CategoryTheory.Preadditive.Endomorphism

/-!
# Dagger categories

A dagger is chosen identity-on-objects, contravariant involutive data on a native category.
Additive and conjugate-linear compatibility are separate properties of this data; in particular,
none of these interfaces imposes norm, completeness, or positivity assumptions.

Unitary arrows have their dagger as a two-sided inverse. They compose, and define native
categorical isomorphisms. Isometries `v`, with `v ≫ dagger v = 𝟙`, that have the same
range projection `dagger v ≫ v` differ by a unique unitary. A dagger category has unitary
splittings, `TauCeti.HasUnitarySplittings`, when every self-adjoint idempotent is the range
projection of an isometry. Endomorphisms inherit the usual algebraic star structures, with
Mathlib's operator-order multiplication on `CategoryTheory.End`, unitary object isomorphisms
conjugate endomorphism algebras by star-algebra equivalences (`CategoryTheory.Iso.endStarAlgEquiv`),
and induced and full subcategories inherit the dagger and its additive and scalar compatibilities.
A full subcategory on a class of objects stable under retracts also inherits unitary splittings.
-/

public section

open CategoryTheory

universe w v u

namespace TauCeti

/-- An identity-on-objects contravariant involution on a category. -/
class DaggerCategory (C : Type u) [Category.{v} C] where
  /-- The dagger reverses the direction of an arrow. -/
  dagger : {X Y : C} → (X ⟶ Y) → (Y ⟶ X)
  /-- The dagger fixes identity arrows. -/
  dagger_id : ∀ X : C, dagger (𝟙 X) = 𝟙 X
  /-- The dagger reverses composition. -/
  dagger_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
    dagger (f ≫ g) = dagger g ≫ dagger f
  /-- Applying the dagger twice recovers the original arrow. -/
  dagger_dagger : ∀ {X Y : C} (f : X ⟶ Y), dagger (dagger f) = f

export DaggerCategory (dagger dagger_id dagger_comp dagger_dagger)

attribute [simp] dagger_id dagger_comp dagger_dagger
attribute [grind =] dagger_id dagger_dagger
attribute [grind _=_] dagger_comp

namespace DaggerCategory

/-- Postfix notation for the chosen dagger. -/
scoped postfix:max "†" => TauCeti.DaggerCategory.dagger

end DaggerCategory

variable {C : Type u} [Category.{v} C] [DaggerCategory C]
variable {W X Y Z : C}

/-- Taking daggers is a bijection between opposite Hom spaces. -/
def daggerEquiv (X Y : C) : (X ⟶ Y) ≃ (Y ⟶ X) where
  toFun := dagger
  invFun := dagger
  left_inv := dagger_dagger
  right_inv := dagger_dagger

/-- Evaluation of the dagger bijection. -/
@[simp] theorem daggerEquiv_apply (f : X ⟶ Y) : daggerEquiv X Y f = dagger f := (rfl)

/-- The inverse dagger bijection also takes daggers. -/
theorem daggerEquiv_symm_apply (f : Y ⟶ X) :
    (daggerEquiv X Y).symm f = dagger f := (rfl)

/-- The inverse dagger bijection reverses its endpoints. -/
@[simp] theorem daggerEquiv_symm : (daggerEquiv X Y).symm = daggerEquiv Y X := (rfl)

/-- Taking the dagger reverses an equality arrow. -/
@[simp, grind =] theorem dagger_eqToHom (h : X = Y) :
    dagger (eqToHom h) = eqToHom h.symm := by
  cases h
  simp

/-- Taking daggers detects equality. -/
@[simp] theorem dagger_inj {f g : X ⟶ Y} : dagger f = dagger g ↔ f = g :=
  (daggerEquiv X Y).injective.eq_iff

/-- Taking the dagger preserves invertibility. -/
instance isIso_dagger (f : X ⟶ Y) [IsIso f] : IsIso (dagger f) where
  out := ⟨dagger (inv f), by
    rw [← dagger_comp, IsIso.inv_hom_id, dagger_id], by
    rw [← dagger_comp, IsIso.hom_inv_id, dagger_id]⟩

/-- Taking the dagger preserves and reflects invertibility. -/
@[simp] theorem isIso_dagger_iff (f : X ⟶ Y) : IsIso (dagger f) ↔ IsIso f := by
  constructor
  · intro h
    have := h
    simpa only [dagger_dagger] using (isIso_dagger (dagger f))
  · intro h
    have := h
    infer_instance

/-- The dagger of an arrow is a monomorphism exactly when the arrow is an epimorphism. -/
@[simp] theorem mono_dagger_iff (f : X ⟶ Y) : Mono (dagger f) ↔ Epi f := by
  refine ⟨fun h => ⟨fun g g' hg => ?_⟩, fun h => ⟨fun g g' hg => ?_⟩⟩
  · rw [← dagger_inj, ← cancel_mono (dagger f), ← dagger_comp, ← dagger_comp, hg]
  · rw [← dagger_inj, ← cancel_epi f, ← dagger_inj]
    simpa only [dagger_comp, dagger_dagger] using hg

/-- The dagger of an arrow is an epimorphism exactly when the arrow is a monomorphism. -/
@[simp] theorem epi_dagger_iff (f : X ⟶ Y) : Epi (dagger f) ↔ Mono f := by
  rw [← mono_dagger_iff, dagger_dagger]

/-- Taking the dagger commutes with the inverse of an invertible arrow. -/
@[simp] theorem dagger_inv (f : X ⟶ Y) [IsIso f] :
    dagger (inv f) = inv (dagger f) := by
  apply IsIso.eq_inv_of_hom_inv_id
  rw [← dagger_comp, IsIso.inv_hom_id, dagger_id]

/-- Additive compatibility of the chosen dagger on a preadditive category. -/
class DaggerPreadditive (C : Type u) [Category.{v} C] [DaggerCategory C]
    [Preadditive C] : Prop where
  /-- Taking daggers commutes with addition. -/
  dagger_add : ∀ {X Y : C} (f g : X ⟶ Y), dagger (f + g) = dagger f + dagger g

export DaggerPreadditive (dagger_add)
attribute [simp, grind =] dagger_add

section Preadditive

variable [Preadditive C] [DaggerPreadditive C]

/-- The dagger as an additive equivalence of Hom groups. -/
def daggerAddEquiv (X Y : C) : (X ⟶ Y) ≃+ (Y ⟶ X) where
  toEquiv := daggerEquiv X Y
  map_add' := dagger_add

/-- Evaluation of the additive dagger equivalence. -/
@[simp] theorem daggerAddEquiv_apply (f : X ⟶ Y) :
    daggerAddEquiv X Y f = dagger f := (rfl)

/-- The inverse additive dagger equivalence reverses its endpoints. -/
@[simp] theorem daggerAddEquiv_symm : (daggerAddEquiv X Y).symm = daggerAddEquiv Y X := (rfl)

/-- Forgetting additivity recovers the dagger bijection. -/
@[simp] theorem daggerAddEquiv_toEquiv :
    (daggerAddEquiv X Y : (X ⟶ Y) ≃ (Y ⟶ X)) = daggerEquiv X Y := (rfl)

/-- The dagger fixes the zero arrow. -/
@[simp, grind =] theorem dagger_zero : dagger (0 : X ⟶ Y) = 0 :=
  (daggerAddEquiv X Y).map_zero

/-- An arrow has zero dagger precisely when it is zero. -/
@[simp] theorem dagger_eq_zero (f : X ⟶ Y) : dagger f = 0 ↔ f = 0 :=
  (daggerAddEquiv X Y).map_eq_zero_iff

/-- The dagger commutes with negation. -/
@[simp, grind =] theorem dagger_neg (f : X ⟶ Y) : dagger (-f) = -dagger f :=
  (daggerAddEquiv X Y).map_neg f

/-- The dagger commutes with subtraction. -/
@[simp, grind =] theorem dagger_sub (f g : X ⟶ Y) : dagger (f - g) = dagger f - dagger g :=
  (daggerAddEquiv X Y).map_sub f g

/-- Taking daggers commutes with natural scalar multiplication. -/
@[simp, grind =] theorem dagger_nsmul (n : ℕ) (f : X ⟶ Y) :
    dagger (n • f) = n • dagger f :=
  map_nsmul (daggerAddEquiv X Y) n f

/-- Taking daggers commutes with integer scalar multiplication. -/
@[simp, grind =] theorem dagger_zsmul (n : ℤ) (f : X ⟶ Y) :
    dagger (n • f) = n • dagger f :=
  map_zsmul (daggerAddEquiv X Y) n f

/-- Taking daggers commutes with finite sums of arrows. -/
@[simp] theorem dagger_sum {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    dagger (∑ i ∈ s, f i) = ∑ i ∈ s, dagger (f i) :=
  map_sum (daggerAddEquiv X Y) f s

/-- For arrows pairwise orthogonal on a finite set, composing their sum with its dagger cancels
all cross terms. -/
theorem sum_comp_dagger_sum_of_pairwise {ι : Type*} {s : Finset ι} {g : ι → (X ⟶ Y)}
    (h : (s : Set ι).Pairwise fun i j ↦ g i ≫ dagger (g j) = 0) :
    (∑ i ∈ s, g i) ≫ dagger (∑ i ∈ s, g i) = ∑ i ∈ s, g i ≫ dagger (g i) := by
  classical
  rw [dagger_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Preadditive.comp_sum, Finset.sum_eq_single i]
  · intro j hj hij
    exact h hi hj (Ne.symm hij)
  · simp [hi]

end Preadditive

/-- Conjugate-scalar compatibility for a dagger on a native linear category.
The scalar star operation is arbitrary; complex conjugation is its standard specialization. -/
class DaggerLinear (R : Type w) [Semiring R] [Star R]
    (C : Type u) [Category.{v} C] [DaggerCategory C] [Preadditive C]
    [Linear R C] : Prop where
  /-- Taking daggers conjugates the scalar. -/
  dagger_smul : ∀ {X Y : C} (r : R) (f : X ⟶ Y),
    dagger (r • f) = star r • dagger f

export DaggerLinear (dagger_smul)
attribute [simp, grind =] dagger_smul

section Semilinear

variable (R : Type w) [CommSemiring R] [StarRing R] [Preadditive C] [Linear R C]
  [DaggerPreadditive C] [DaggerLinear R C]

/-- The dagger as a conjugate-linear equivalence between opposite Hom modules. -/
def daggerLinearEquiv (A B : C) : (A ⟶ B) ≃ₛₗ[starRingEnd R] (B ⟶ A) where
  __ := daggerAddEquiv A B
  map_smul' := dagger_smul

/-- Evaluation of the conjugate-linear dagger equivalence. -/
@[simp] theorem daggerLinearEquiv_apply (f : X ⟶ Y) :
    daggerLinearEquiv R X Y f = dagger f := (rfl)

/-- The inverse conjugate-linear dagger equivalence reverses its endpoints. -/
@[simp] theorem daggerLinearEquiv_symm :
    (daggerLinearEquiv R X Y).symm = daggerLinearEquiv R Y X := (rfl)

/-- Forgetting scalar linearity recovers the additive dagger equivalence. -/
@[simp] theorem daggerLinearEquiv_toAddEquiv :
    (daggerLinearEquiv R X Y).toAddEquiv = daggerAddEquiv X Y := (rfl)

end Semilinear

/-- An arrow is unitary when its dagger is its two-sided inverse. -/
def IsUnitary (f : X ⟶ Y) : Prop :=
  f ≫ dagger f = 𝟙 X ∧ dagger f ≫ f = 𝟙 Y

/-- The two inverse equations characterize a unitary arrow. -/
theorem isUnitary_iff (f : X ⟶ Y) :
    IsUnitary f ↔ f ≫ dagger f = 𝟙 X ∧ dagger f ≫ f = 𝟙 Y := Iff.rfl

namespace IsUnitary

/-- A unitary arrow composed with its dagger is the identity. -/
@[reassoc (attr := simp), grind =] theorem hom_dagger_id {f : X ⟶ Y} (hf : IsUnitary f) :
    f ≫ dagger f = 𝟙 X := hf.1

/-- The dagger of a unitary arrow composed with that arrow is the identity. -/
@[reassoc (attr := simp), grind =] theorem dagger_hom_id {f : X ⟶ Y} (hf : IsUnitary f) :
    dagger f ≫ f = 𝟙 Y := hf.2

/-- Identity arrows are unitary. -/
@[simp] theorem id (X : C) : IsUnitary (𝟙 X) := by
  simp [isUnitary_iff]

/-- The dagger of a unitary arrow is unitary. -/
theorem dagger {f : X ⟶ Y} (hf : IsUnitary f) : IsUnitary (TauCeti.dagger f) := by
  simpa only [isUnitary_iff, dagger_dagger] using And.intro hf.2 hf.1

/-- Composites of unitary arrows are unitary. -/
theorem comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsUnitary f) (hg : IsUnitary g) :
    IsUnitary (f ≫ g) := by
  constructor <;> simp [Category.assoc, hg.hom_dagger_id_assoc, hf.dagger_hom_id_assoc,
    hf.hom_dagger_id, hg.dagger_hom_id]

/-- A unitary arrow determines an isomorphism whose inverse is its dagger. -/
def toIso {f : X ⟶ Y} (hf : IsUnitary f) : X ≅ Y where
  hom := f
  inv := TauCeti.dagger f
  hom_inv_id := hf.1
  inv_hom_id := hf.2

/-- The isomorphism of a unitary arrow has the original arrow as its forward map. -/
@[simp, grind =] theorem toIso_hom {f : X ⟶ Y} (hf : IsUnitary f) : hf.toIso.hom = f := (rfl)

/-- The isomorphism of a unitary arrow has the dagger as its inverse. -/
@[simp, grind =] theorem toIso_inv {f : X ⟶ Y} (hf : IsUnitary f) :
    hf.toIso.inv = TauCeti.dagger f := (rfl)

/-- A unitary arrow is invertible. -/
theorem isIso {f : X ⟶ Y} (hf : IsUnitary f) : IsIso f := hf.toIso.isIso_hom

end IsUnitary

/-- Equality arrows are unitary. -/
@[simp] theorem isUnitary_eqToHom (h : X = Y) : IsUnitary (eqToHom h) := by
  cases h
  simp

/-- Taking the dagger preserves and reflects unitarity. -/
@[simp] theorem isUnitary_dagger_iff (f : X ⟶ Y) : IsUnitary (dagger f) ↔ IsUnitary f :=
  ⟨fun h => by simpa using h.dagger, IsUnitary.dagger⟩

/-- Taking inverses preserves and reflects unitarity. -/
@[simp] theorem isUnitary_inv_iff (f : X ⟶ Y) [IsIso f] :
    IsUnitary (inv f) ↔ IsUnitary f := by
  constructor
  · intro h
    have hd : dagger (inv f) = f := by
      simpa only [IsIso.inv_inv] using IsIso.eq_inv_of_hom_inv_id h.hom_dagger_id
    simpa only [hd] using h.dagger
  · intro h
    have hd : dagger f = inv f := IsIso.eq_inv_of_hom_inv_id h.hom_dagger_id
    simpa only [hd] using h.dagger

/-- An arrow `u` through which an isometry `v` factors as `u ≫ w = v`, for an isometry `w`, is
`v ≫ dagger w`. Here `w` is an isometry when `w ≫ dagger w = 𝟙`, that is `w† w = 1`. -/
theorem eq_comp_dagger_of_comp_eq {u : Y ⟶ Z} {v : Y ⟶ X} {w : Z ⟶ X}
    (hw : w ≫ dagger w = 𝟙 Z) (h : u ≫ w = v) : u = v ≫ dagger w := by
  rw [← h, Category.assoc, hw, Category.comp_id]

/-- Isometries `v : Y ⟶ X` and `w : Z ⟶ X` with the same range projection
`dagger v ≫ v = dagger w ≫ w` differ by the unitary `v ≫ dagger w`; by
`TauCeti.eq_comp_dagger_of_comp_eq` it is the only arrow `u` with `u ≫ w = v`. -/
theorem isUnitary_comp_dagger_of_dagger_comp_eq {v : Y ⟶ X} {w : Z ⟶ X}
    (hv : v ≫ dagger v = 𝟙 Y) (hw : w ≫ dagger w = 𝟙 Z) (h : dagger v ≫ v = dagger w ≫ w) :
    IsUnitary (v ≫ dagger w) := by
  constructor
  · rw [dagger_comp, dagger_dagger, Category.assoc, reassoc_of% h.symm, hv, Category.comp_id, hv]
  · rw [dagger_comp, dagger_dagger, Category.assoc, reassoc_of% h, hw, Category.comp_id, hw]

/-- Isometries `v : Y ⟶ X` and `w : Z ⟶ X` with the same range projection satisfy
`(v ≫ dagger w) ≫ w = v`. -/
@[reassoc] theorem comp_dagger_comp_of_dagger_comp_eq {v : Y ⟶ X} {w : Z ⟶ X}
    (hv : v ≫ dagger v = 𝟙 Y) (h : dagger v ≫ v = dagger w ≫ w) :
    (v ≫ dagger w) ≫ w = v := by
  rw [Category.assoc, ← h, reassoc_of% hv]

variable (C) in
/-- A dagger category *has unitary splittings* when every self-adjoint idempotent `p : X ⟶ X` has
a unitary splitting: an isometry `v : Y ⟶ X`, with `v ≫ dagger v = 𝟙 Y`, whose range projection
`dagger v ≫ v` is `p`. -/
class HasUnitarySplittings : Prop where
  /-- Every self-adjoint idempotent is the range projection of an isometry. -/
  exists_isometry : ∀ (X : C) (p : X ⟶ X), dagger p = p → p ≫ p = p →
    ∃ (Y : C) (v : Y ⟶ X), v ≫ dagger v = 𝟙 Y ∧ dagger v ≫ v = p

variable (C) in
/-- Unfolding `TauCeti.HasUnitarySplittings`. -/
theorem hasUnitarySplittings_iff : HasUnitarySplittings C ↔
    ∀ (X : C) (p : X ⟶ X), dagger p = p → p ≫ p = p →
      ∃ (Y : C) (v : Y ⟶ X), v ≫ dagger v = 𝟙 Y ∧ dagger v ≫ v = p :=
  ⟨fun h => h.exists_isometry, fun h => ⟨h⟩⟩

end TauCeti

namespace CategoryTheory.End

open TauCeti

variable {C : Type u} [Category.{v} C] [DaggerCategory C] {X : C}

/-- The dagger is the star operation on endomorphisms. -/
instance daggerStar : Star (End X) where
  star f := .of (dagger f.asHom)

/-- The endomorphism star acts by the dagger on its underlying arrow. -/
@[simp, grind =] theorem star_asHom (f : End X) : (star f).asHom = dagger f.asHom := (rfl)

/-- Bundling the dagger of an endomorphism arrow gives the star of the bundled endomorphism. -/
@[simp, grind =] theorem of_dagger (f : X ⟶ X) : End.of (dagger f) = star (End.of f) := (rfl)

/-- The endomorphism dagger is involutive. -/
instance daggerInvolutiveStar : InvolutiveStar (End X) where
  star_involutive f := by ext; simp

/-- Operator-order multiplication makes endomorphisms a star monoid. -/
instance daggerStarMul : StarMul (End X) where
  star_mul f g := by ext; simp

/-- In an additive dagger category the endomorphism ring is a star ring. -/
instance [Preadditive C] [DaggerPreadditive C] : StarRing (End X) where
  star_add f g := by ext; simp

/-- The scalar action on endomorphisms is compatible with the dagger involution. -/
instance {R : Type w} [Semiring R] [Star R] [Preadditive C] [Linear R C]
    [DaggerLinear R C] : StarModule R (End X) where
  star_smul r f := by ext; simp

end CategoryTheory.End

namespace CategoryTheory.Iso

open TauCeti

variable {C : Type u} [Category.{v} C] [DaggerCategory C] {X Y : C}

/-- An isomorphism is unitary precisely when its inverse is its dagger. -/
theorem isUnitary_hom_iff (e : X ≅ Y) : IsUnitary e.hom ↔ dagger e.hom = e.inv := by
  constructor
  · intro h
    exact (cancel_epi e.hom).mp (h.1.trans e.hom_inv_id.symm)
  · intro h
    simp [isUnitary_iff, h]

/-- The inverse of a unitary isomorphism is its dagger. -/
theorem dagger_hom_eq_inv_of_isUnitary (e : X ≅ Y) (h : IsUnitary e.hom) :
    dagger e.hom = e.inv :=
  e.isUnitary_hom_iff.mp h

section EndStarAlgEquiv

variable (R : Type w) [Semiring R] [Preadditive C] [CategoryTheory.Linear R C]

/-- A unitary isomorphism between objects conjugates their endomorphism star-algebras by a
star-algebra equivalence. -/
def endStarAlgEquiv (e : X ≅ Y) (he : IsUnitary e.hom) :
    End X ≃⋆ₐ[R] End Y where
  __ := e.endRingEquiv
  map_smul' r f := by ext; simp
  map_star' f := by
    ext
    simp [← e.dagger_hom_eq_inv_of_isUnitary he]

/-- Forgetting linearity and star from `CategoryTheory.Iso.endStarAlgEquiv` recovers
`CategoryTheory.Iso.endRingEquiv`. -/
@[simp] theorem toRingEquiv_endStarAlgEquiv (e : X ≅ Y) (he : IsUnitary e.hom) :
    (e.endStarAlgEquiv R he).toRingEquiv = e.endRingEquiv := (rfl)

/-- Conjugation by a unitary isomorphism acts as `dagger e.hom ≫ f.asHom ≫ e.hom`. -/
@[simp, grind =] theorem endStarAlgEquiv_apply_asHom (e : X ≅ Y)
    (he : IsUnitary e.hom) (f : End X) :
    (e.endStarAlgEquiv R he f).asHom = dagger e.hom ≫ f.asHom ≫ e.hom := by
  rw [e.dagger_hom_eq_inv_of_isUnitary he]
  exact e.endRingEquiv_apply_asHom f

/-- Inverse conjugation by a unitary isomorphism acts as `e.hom ≫ g.asHom ≫ dagger e.hom`. -/
@[simp, grind =] theorem endStarAlgEquiv_symm_apply_asHom (e : X ≅ Y)
    (he : IsUnitary e.hom) (g : End Y) :
    ((e.endStarAlgEquiv R he).symm g).asHom = e.hom ≫ g.asHom ≫ dagger e.hom := by
  have h := congrArg End.asHom ((e.endStarAlgEquiv R he).apply_symm_apply g)
  rw [endStarAlgEquiv_apply_asHom, e.dagger_hom_eq_inv_of_isUnitary he] at h
  rw [e.dagger_hom_eq_inv_of_isUnitary he, ← h]
  simp

end EndStarAlgEquiv

end CategoryTheory.Iso

namespace CategoryTheory.InducedCategory

open TauCeti

variable {C : Type u} [Category.{v} C] [DaggerCategory C] {D : Type w}

/-- A category induced along a map on objects inherits the ambient dagger. -/
instance instDaggerCategory (F : D → C) : DaggerCategory (InducedCategory C F) where
  dagger f := homMk (dagger f.hom)
  dagger_id _ := by ext; simp
  dagger_comp _ _ := by ext; simp
  dagger_dagger _ := by ext; simp

/-- The underlying arrow of a dagger in an induced category is the dagger of the underlying
arrow. -/
@[simp, grind =] theorem dagger_hom {F : D → C} {X Y : InducedCategory C F} (f : X ⟶ Y) :
    (dagger f).hom = dagger f.hom := (rfl)

/-- Bundling an arrow in an induced category commutes with taking daggers. -/
@[simp, grind =] theorem homMk_dagger {F : D → C} {X Y : InducedCategory C F} (f : F X ⟶ F Y) :
    homMk (F := F) (dagger f) = dagger (homMk (F := F) f) := (rfl)

/-- An induced category inherits additive compatibility of the ambient dagger. -/
instance instDaggerPreadditive (F : D → C) [Preadditive C] [DaggerPreadditive C] :
    DaggerPreadditive (InducedCategory C F) where
  dagger_add f g := hom_ext (dagger_add f.hom g.hom)

/-- An induced category inherits conjugate-linear compatibility of the ambient dagger. -/
instance instDaggerLinear {R : Type*} [Semiring R] [Star R] (F : D → C)
    [Preadditive C] [Linear R C] [DaggerLinear R C] :
    DaggerLinear R (InducedCategory C F) where
  dagger_smul r f := hom_ext (dagger_smul r f.hom)

end CategoryTheory.InducedCategory

namespace CategoryTheory.ObjectProperty

open TauCeti

variable {C : Type u} [Category.{v} C] [DaggerCategory C]

/-- A full subcategory inherits the ambient dagger. -/
instance instDaggerCategoryFullSubcategory (P : ObjectProperty C) :
    DaggerCategory P.FullSubcategory :=
  InducedCategory.instDaggerCategory FullSubcategory.obj

/-- The underlying arrow of a dagger in a full subcategory is the dagger of the underlying
arrow. -/
@[simp, grind =] theorem dagger_hom {P : ObjectProperty C} {X Y : P.FullSubcategory} (f : X ⟶ Y) :
    (dagger f).hom = dagger f.hom := (rfl)

/-- Bundling an arrow in a full subcategory commutes with taking daggers. -/
@[simp, grind =] theorem homMk_dagger {P : ObjectProperty C} {X Y : P.FullSubcategory}
    (f : X.obj ⟶ Y.obj) :
    homMk (dagger f) = dagger (homMk f : X ⟶ Y) := (rfl)

/-- A full subcategory inherits additive compatibility of the ambient dagger. -/
instance instDaggerPreadditiveFullSubcategory (P : ObjectProperty C)
    [Preadditive C] [DaggerPreadditive C] :
    DaggerPreadditive P.FullSubcategory :=
  InducedCategory.instDaggerPreadditive FullSubcategory.obj

/-- A full subcategory inherits conjugate-linear compatibility of the ambient dagger. -/
instance instDaggerLinearFullSubcategory {R : Type w} [Semiring R] [Star R] (P : ObjectProperty C)
    [Preadditive C] [Linear R C] [DaggerLinear R C] :
    DaggerLinear R P.FullSubcategory :=
  InducedCategory.instDaggerLinear FullSubcategory.obj

/-- If a dagger category has unitary splittings, so does every full subcategory on a class of
objects which is stable under retracts. -/
instance hasUnitarySplittings_fullSubcategory [HasUnitarySplittings C] (P : ObjectProperty C)
    [P.IsStableUnderRetracts] : HasUnitarySplittings P.FullSubcategory where
  exists_isometry X p hp hpp := by
    obtain ⟨Y, v, hv, hvp⟩ := HasUnitarySplittings.exists_isometry X.obj p.hom
      (by simpa using congrArg (·.hom) hp) (by simpa using congrArg (·.hom) hpp)
    exact ⟨⟨Y, P.prop_of_retract ⟨v, dagger v, hv⟩ X.property⟩, P.homMk v,
      by ext; simpa using hv, by ext; simpa using hvp⟩

end CategoryTheory.ObjectProperty
