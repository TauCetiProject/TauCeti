/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Involution.Poincare.Pair
import TauCeti.Algebra.Homology.Involution.Poincare.Gluing
import TauCeti.GroupTheory.Congruence.Submonoid

/-!
# The short symmetric L-groups

Let `J` be a module with involution on `M` over a ring `R`. Two `n`-dimensional symmetric Poincaré
complexes with coefficients in `J` are *isometric* if there is an isomorphism of chain complexes
carrying one symmetric structure to the other. Isometry classes form a commutative monoid under
orthogonal sum, in which the classes of the boundaries of `(n + 1)`-dimensional symmetric Poincaré
pairs form a submonoid. The **short symmetric L-group**
`TauCeti.ModuleWithInvolution.ShortSymmetricLGroup` is the quotient, that is, the cokernel of the
boundary map in commutative monoids. By construction, two Poincaré complexes `X` and `Y` have the
same class in it if and only if `X ⊕ ∂P` and `Y ⊕ ∂Q` are isometric for some pairs `P` and `Q`.

The quotient is a group, because `X ⊕ (-X)` is a boundary: the class of `-X` is the negative of that
of `X`. Two Poincaré complexes related by a quasi-isomorphism that carries one symmetric
structure to the other have the same class.

**Equality is cobordism.** If `X ⊕ ∂P` is isometric to `∂Q`, then gluing `Q` and `-P` along `∂P`
exhibits `X` as a boundary
(`SymmetricPoincarePair.exists_boundary_eq_of_orthogonalSum_orthogonalSum_neg_self`).
So a Poincaré complex has the class zero if and only if it is itself a boundary, and `X` and `Y`
have the same class if and only if they are cobordant, that is, `X ⊕ (-Y)` is a boundary.

The symmetric structures are pairings on the dual `DC` of a complex `C`, with values in `DDC`, so
the definitions make sense for every `J`. If the bidual map `P ⟶ DDP` is an isomorphism for every
finitely generated projective module `P`, these are the symmetric structures on `C` itself, as in
the references, where the L-groups are defined as cobordism groups.

The group is universal among additive invariants that vanish on boundaries
(`TauCeti.ModuleWithInvolution.ShortSymmetricLGroup.lift`). Invariance under isometry need not be
assumed: if `X` and `Y` are isometric, then `X ⊕ (-Y)` and `Y ⊕ (-Y)` are both boundaries.

## Main definitions

* `TauCeti.ModuleWithInvolution.SymmetricPoincareComplex.IsometryClass`: the commutative
  monoid of isometry classes of symmetric Poincaré complexes.
* `TauCeti.ModuleWithInvolution.SymmetricPoincareComplex.IsometryClass.boundaries`: its submonoid
  of boundaries of pairs.
* `TauCeti.ModuleWithInvolution.ShortSymmetricLGroup`: the short symmetric L-groups.
* `TauCeti.ModuleWithInvolution.ShortSymmetricLGroup.ofIsometryClass`: the quotient map from
  isometry classes.
* `TauCeti.ModuleWithInvolution.ShortSymmetricLGroup.lift`: their universal property.

## Main results

* `TauCeti.ModuleWithInvolution.ShortSymmetricLGroup.mk_eq_mk_iff`: when two Poincaré complexes have
  the same class.
* `TauCeti.ModuleWithInvolution.ShortSymmetricLGroup.mk_eq_zero_iff`: when the class of a Poincaré
  complex vanishes.
* `TauCeti.ModuleWithInvolution.ShortSymmetricLGroup.mk_eq_zero_iff_exists_boundary_eq`: the class
  of a Poincaré complex vanishes if and only if it is a boundary.
* `TauCeti.ModuleWithInvolution.ShortSymmetricLGroup.mk_eq_mk_iff_exists_boundary_eq`: equality of
  classes is cobordism.
* `TauCeti.ModuleWithInvolution.ShortSymmetricLGroup.mk_eq_mk_of_quasiIso`: Poincaré complexes
  related by a quasi-isomorphism that carries one symmetric structure to the other have the same
  class.

## References

* A. Ranicki, *The algebraic theory of surgery I. Foundations*, Proc. London Math. Soc. (3) 40
  (1980), 87–192, §3, pp. 133–139.
* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus and
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, arXiv:2009.07225v4, Definition 1.2.19 and Remarks 1.2.20–1.2.21.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex ComplexShape

universe u v

namespace TauCeti.ModuleWithInvolution

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  {J : ModuleWithInvolution R M} {n : ℕ}

namespace SymmetricPoincareComplex

/-! ### Isometry classes -/

/-- Two symmetric Poincaré complexes are **isometric** if there is an isomorphism of the underlying
chain complexes carrying one symmetric structure to the other. -/
def IsIsometric (X Y : J.SymmetricPoincareComplex n) : Prop :=
  ∃ e : X.complex ≅ Y.complex,
    (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap e.hom)) n).hom X.form = Y.form

variable {X X' Y Y' Z : J.SymmetricPoincareComplex n}

/-- The definition of isometric symmetric Poincaré complexes. -/
theorem isIsometric_iff : IsIsometric X Y ↔ ∃ e : X.complex ≅ Y.complex,
    (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap e.hom)) n).hom X.form =
      Y.form :=
  Iff.rfl

/-- Isometry is reflexive. -/
@[refl]
theorem IsIsometric.refl (X : J.SymmetricPoincareComplex n) : IsIsometric X X :=
  ⟨Iso.refl _, by simp⟩

/-- Isometry is symmetric. -/
@[symm]
theorem IsIsometric.symm (h : IsIsometric X Y) : IsIsometric Y X := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, ?_⟩
  rw [← he, ← homologyMap_symmetricPairingComplexMap_formDualComplexMap_comp_apply]
  simp

/-- Isometry is transitive. -/
@[trans]
theorem IsIsometric.trans (h : IsIsometric X Y) (h' : IsIsometric Y Z) : IsIsometric X Z := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  refine ⟨e ≪≫ e', ?_⟩
  rw [Iso.trans_hom, homologyMap_symmetricPairingComplexMap_formDualComplexMap_comp_apply, he, he']

/-- Two Poincaré complexes are isometric if and only if their negatives are. -/
@[simp]
theorem isIsometric_neg_iff : IsIsometric (-X) (-Y) ↔ IsIsometric X Y := by
  simp only [isIsometric_iff, neg_form, map_neg, neg_inj]
  -- Negation does not change the underlying complexes.
  rfl

/-- Orthogonal sums preserve isometry. -/
theorem IsIsometric.orthogonalSum (h : IsIsometric X X') (h' : IsIsometric Y Y') :
    IsIsometric (X.orthogonalSum Y) (X'.orthogonalSum Y') := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  refine ⟨biprod.mapIso e e', ?_⟩
  refine (homologyMap_formDualComplexMap_orthogonalSum_form X Y _).trans ?_
  rw [biprod.mapIso_hom, biprod.inl_map, biprod.inr_map,
    homologyMap_symmetricPairingComplexMap_formDualComplexMap_comp_apply,
    homologyMap_symmetricPairingComplexMap_formDualComplexMap_comp_apply, he, he']
  exact (orthogonalSum_form X' Y').symm

/-- Orthogonal sums are commutative up to isometry. -/
theorem isIsometric_orthogonalSum_comm (X Y : J.SymmetricPoincareComplex n) :
    IsIsometric (X.orthogonalSum Y) (Y.orthogonalSum X) := by
  refine ⟨biprod.braiding' _ _, ?_⟩
  rw [homologyMap_formDualComplexMap_orthogonalSum_form, orthogonalSum_form, biprod.braiding'_hom,
    biprod.inl_desc, biprod.inr_desc, add_comm]

/-- Orthogonal sums are associative up to isometry. -/
theorem isIsometric_orthogonalSum_assoc (X Y Z : J.SymmetricPoincareComplex n) :
    IsIsometric ((X.orthogonalSum Y).orthogonalSum Z) (X.orthogonalSum (Y.orthogonalSum Z)) := by
  have h₁ : biprod.inl ≫ (biprod.inl : _ ⟶ (X.orthogonalSum Y).complex ⊞ _) ≫
      (biprod.associator X.complex Y.complex Z.complex).hom =
      biprod.inl := by
    apply biprod.hom_ext <;> [skip; apply biprod.hom_ext] <;> simp
  have h₂ : biprod.inr ≫ (biprod.inl : _ ⟶ (X.orthogonalSum Y).complex ⊞ _) ≫
      (biprod.associator X.complex Y.complex Z.complex).hom =
      biprod.inl ≫ biprod.inr := by
    apply biprod.hom_ext <;> [skip; apply biprod.hom_ext] <;> simp
  have h₃ : (biprod.inr : _ ⟶ (X.orthogonalSum Y).complex ⊞ _) ≫
      (biprod.associator X.complex Y.complex Z.complex).hom =
      biprod.inr ≫ biprod.inr := by
    apply biprod.hom_ext <;> [skip; apply biprod.hom_ext] <;> simp
  refine ⟨biprod.associator X.complex Y.complex Z.complex, ?_⟩
  rw [homologyMap_formDualComplexMap_orthogonalSum_form,
    homologyMap_formDualComplexMap_orthogonalSum_form, orthogonalSum_form X, orthogonalSum_form Y,
    map_add, ← homologyMap_symmetricPairingComplexMap_formDualComplexMap_comp_apply,
    ← homologyMap_symmetricPairingComplexMap_formDualComplexMap_comp_apply, h₁, h₂, h₃, add_assoc]
  -- The two sides differ in how the underlying complexes of the orthogonal sums are written.
  rfl

/-- The zero Poincaré complex is a left unit for orthogonal sums up to isometry. -/
theorem isIsometric_zero_orthogonalSum (X : J.SymmetricPoincareComplex n) :
    IsIsometric (orthogonalSum 0 X) X := by
  have h0 : IsZero (0 : J.SymmetricPoincareComplex n).complex := HomologicalComplex.isZero_zero
  refine ⟨(isoZeroBiprod h0).symm, ?_⟩
  rw [Iso.symm_hom, isoZeroBiprod_inv, homologyMap_formDualComplexMap_orthogonalSum_form]
  simp

variable (J n) in
/-- The setoid of `n`-dimensional symmetric Poincaré complexes up to isometry. -/
private def isometrySetoid : Setoid (J.SymmetricPoincareComplex n) where
  r := IsIsometric
  iseqv := ⟨.refl, .symm, .trans⟩

variable (J n) in
/-- The commutative monoid of **isometry classes** of `n`-dimensional symmetric Poincaré complexes
with coefficients in `J`, under orthogonal sum. -/
def IsometryClass : Type (max u (v + 1)) :=
  Quotient (isometrySetoid J n)

namespace IsometryClass

/-- The isometry class of a symmetric Poincaré complex. -/
def mk (X : J.SymmetricPoincareComplex n) : IsometryClass J n :=
  Quotient.mk (isometrySetoid J n) X

/-- Every isometry class is the class of a Poincaré complex. -/
theorem mk_surjective : Function.Surjective (mk : J.SymmetricPoincareComplex n → _) :=
  Quotient.mk_surjective

/-- Two Poincaré complexes have the same isometry class if and only if they are isometric. -/
theorem mk_eq_mk_iff {X Y : J.SymmetricPoincareComplex n} : mk X = mk Y ↔ IsIsometric X Y :=
  Quotient.eq (r := isometrySetoid J n)

/-- A property of isometry classes holds if it holds for the class of every Poincaré complex. -/
@[elab_as_elim]
theorem ind {p : IsometryClass J n → Prop} (h : ∀ X, p (mk X)) (x : IsometryClass J n) : p x :=
  mk_surjective.forall.2 h x

/-- An isometry invariant of symmetric Poincaré complexes, as a function on isometry classes. -/
def lift {A : Sort*} (f : J.SymmetricPoincareComplex n → A)
    (hf : ∀ X Y, IsIsometric X Y → f X = f Y) : IsometryClass J n → A :=
  Quotient.lift f hf

/-- The function on isometry classes defined by an invariant `f` takes the class of `X` to `f X`. -/
@[simp]
theorem lift_mk {A : Sort*} (f : J.SymmetricPoincareComplex n → A)
    (hf : ∀ X Y, IsIsometric X Y → f X = f Y) (X : J.SymmetricPoincareComplex n) :
    lift f hf (mk X) = f X :=
  (rfl)

/-- The zero isometry class is the class of the zero Poincaré complex. -/
@[no_expose] instance : Zero (IsometryClass J n) :=
  ⟨mk 0⟩

/-- The sum of isometry classes is induced by the orthogonal sum of Poincaré complexes. -/
@[no_expose] instance : Add (IsometryClass J n) :=
  ⟨Quotient.map₂ orthogonalSum fun _ _ h _ _ h' ↦ IsIsometric.orthogonalSum h h'⟩

/-- The isometry class of the zero Poincaré complex is zero. -/
@[simp]
theorem mk_zero : mk (0 : J.SymmetricPoincareComplex n) = 0 :=
  (rfl)

/-- The isometry class of an orthogonal sum is the sum of the isometry classes. -/
@[simp]
theorem mk_orthogonalSum (X Y : J.SymmetricPoincareComplex n) :
    mk (X.orthogonalSum Y) = mk X + mk Y :=
  (rfl)

/-- Isometry classes form a commutative monoid under orthogonal sum. -/
instance : AddCommMonoid (IsometryClass J n) where
  add_assoc := mk_surjective.forall₃.2 fun X Y Z ↦ by
    simpa only [← mk_orthogonalSum] using mk_eq_mk_iff.2 (isIsometric_orthogonalSum_assoc X Y Z)
  add_comm := mk_surjective.forall₂.2 fun X Y ↦ by
    simpa only [← mk_orthogonalSum] using mk_eq_mk_iff.2 (isIsometric_orthogonalSum_comm X Y)
  zero_add := mk_surjective.forall.2 fun X ↦ by
    rw [← mk_zero, ← mk_orthogonalSum, mk_eq_mk_iff]
    exact isIsometric_zero_orthogonalSum X
  add_zero := mk_surjective.forall.2 fun X ↦ by
    rw [← mk_zero, ← mk_orthogonalSum, mk_eq_mk_iff]
    exact (isIsometric_orthogonalSum_comm X 0).trans (isIsometric_zero_orthogonalSum X)
  nsmul := nsmulRec

variable (J n) in
/-- The submonoid of isometry classes of **boundaries** of `(n + 1)`-dimensional symmetric Poincaré
pairs. -/
def boundaries : AddSubmonoid (IsometryClass J n) where
  carrier := Set.range fun P : J.SymmetricPoincarePair n ↦ mk P.boundary
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨P, rfl⟩ ⟨Q, rfl⟩
    exact ⟨P.orthogonalSum Q, by simp⟩

/-- An isometry class lies in `boundaries` if and only if it is the class of the boundary of a
Poincaré pair. -/
theorem mem_boundaries_iff {x : IsometryClass J n} :
    x ∈ boundaries J n ↔ ∃ P : J.SymmetricPoincarePair n, mk P.boundary = x :=
  Iff.rfl

/-- The class of the boundary of a Poincaré pair lies in `boundaries`. -/
@[simp]
theorem mk_boundary_mem_boundaries (P : J.SymmetricPoincarePair n) :
    mk P.boundary ∈ boundaries J n :=
  mem_boundaries_iff.2 ⟨P, rfl⟩

end IsometryClass

end SymmetricPoincareComplex

open SymmetricPoincareComplex

/-! ### The short symmetric L-groups -/

/-- An additive invariant of Poincaré complexes that vanishes on boundaries takes the same value on
`X` and `Y` if a quasi-isomorphism carries the symmetric structure of `X` to that of `Y`:
`X ⊕ (-Y)` and `Y ⊕ (-Y)` are both boundaries. -/
private lemma eq_of_quasiIso {A : Type*} [AddCommMonoid A]
    (f : J.SymmetricPoincareComplex n → A)
    (hf : ∀ X Y, f (X.orthogonalSum Y) = f X + f Y)
    (hf₀ : ∀ P : J.SymmetricPoincarePair n, f P.boundary = 0)
    {X Y : J.SymmetricPoincareComplex n} (φ : X.complex ⟶ Y.complex) [QuasiIso φ]
    (hφ : (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap φ)) n).hom X.form =
      Y.form) : f X = f Y := by
  obtain ⟨P, hP, -⟩ := SymmetricPoincarePair.exists_boundary_eq_orthogonalSum_neg φ hφ
  obtain ⟨Q, hQ, -⟩ := SymmetricPoincarePair.exists_boundary_eq_orthogonalSum_neg_self Y
  have hX : f X + f (-Y) = 0 := by rw [← hf, ← hP, hf₀]
  have hY : f (-Y) + f Y = 0 := by rw [add_comm, ← hf, ← hQ, hf₀]
  exact left_neg_eq_right_neg hX hY

variable (J n) in
/-- The **short symmetric L-group** `L^short_n(R; M)`: the quotient of the commutative monoid of
isometry classes of `n`-dimensional symmetric Poincaré complexes by the submonoid of boundaries of
`(n + 1)`-dimensional symmetric Poincaré pairs. The symmetric structures on `C` are pairings on
`DC` with values in `DDC`; they are Ranicki's if the bidual maps of finitely generated projective
modules are isomorphisms. Two complexes `X` and `Y` have the same class if and only if `X ⊕ (-Y)` is
a boundary (`TauCeti.ModuleWithInvolution.ShortSymmetricLGroup.mk_eq_mk_iff_exists_boundary_eq`),
which is his cobordism relation. -/
def ShortSymmetricLGroup : Type (max u (v + 1)) :=
  (IsometryClass.boundaries J n).quotientAddCon.Quotient

namespace ShortSymmetricLGroup

/-- The group structure is induced by the orthogonal sum of Poincaré complexes. Negatives exist
because `X ⊕ (-X)` is a boundary; they are computed by
`TauCeti.ModuleWithInvolution.ShortSymmetricLGroup.mk_neg`. -/
@[no_expose] instance : AddCommGroup (J.ShortSymmetricLGroup n) :=
  AddSubmonoid.quotientAddConAddCommGroup <| IsometryClass.mk_surjective.forall.2 fun X ↦ by
    obtain ⟨P, hP, -⟩ := SymmetricPoincarePair.exists_boundary_eq_orthogonalSum_neg_self X
    exact ⟨.mk (-X), IsometryClass.mem_boundaries_iff.2
      ⟨P, by rw [hP, IsometryClass.mk_orthogonalSum]⟩⟩

/-- The **quotient map** from isometry classes of symmetric Poincaré complexes to the short
symmetric L-group. -/
def ofIsometryClass : IsometryClass J n →+ J.ShortSymmetricLGroup n :=
  (IsometryClass.boundaries J n).quotientAddCon.mk'

/-- The quotient map from isometry classes to the short symmetric L-group is surjective. -/
theorem ofIsometryClass_surjective :
    Function.Surjective (ofIsometryClass : IsometryClass J n →+ J.ShortSymmetricLGroup n) :=
  AddCon.mk'_surjective

/-- Two isometry classes have the same image in the short symmetric L-group if and only if they
become equal after adding boundaries. -/
theorem ofIsometryClass_eq_iff {x y : IsometryClass J n} :
    ofIsometryClass x = ofIsometryClass y ↔ ∃ a ∈ IsometryClass.boundaries J n,
      ∃ b ∈ IsometryClass.boundaries J n, x + a = y + b :=
  (AddCon.eq _).trans AddSubmonoid.quotientAddCon_rel_iff

/-- The class of a symmetric Poincaré complex in the short symmetric L-group. -/
def mk (X : J.SymmetricPoincareComplex n) : J.ShortSymmetricLGroup n :=
  ofIsometryClass (.mk X)

/-- The quotient map takes the isometry class of a Poincaré complex to its class in the short
symmetric L-group. -/
@[simp]
theorem ofIsometryClass_mk (X : J.SymmetricPoincareComplex n) : ofIsometryClass (.mk X) = mk X :=
  (rfl)

/-- Every element of the short symmetric L-group is the class of a Poincaré complex. -/
theorem mk_surjective : Function.Surjective (mk : J.SymmetricPoincareComplex n → _) :=
  ofIsometryClass_surjective.comp IsometryClass.mk_surjective

/-- Two Poincaré complexes have the same class in the short symmetric L-group if and only if they
become isometric after adding boundaries of Poincaré pairs. -/
theorem mk_eq_mk_iff {X Y : J.SymmetricPoincareComplex n} :
    mk X = mk Y ↔ ∃ P Q : J.SymmetricPoincarePair n,
      IsIsometric (X.orthogonalSum P.boundary) (Y.orthogonalSum Q.boundary) := by
  simp [← ofIsometryClass_mk, ofIsometryClass_eq_iff, IsometryClass.mem_boundaries_iff,
    ← IsometryClass.mk_orthogonalSum, IsometryClass.mk_eq_mk_iff]

/-- The class of an orthogonal sum is the sum of the classes. -/
@[simp]
theorem mk_orthogonalSum (X Y : J.SymmetricPoincareComplex n) :
    mk (X.orthogonalSum Y) = mk X + mk Y := by
  simp [← ofIsometryClass_mk]

/-- The class of the boundary of a Poincaré pair is zero. -/
@[simp]
theorem mk_boundary (P : J.SymmetricPoincarePair n) : mk P.boundary = 0 := by
  rw [← ofIsometryClass_mk, ← map_zero ofIsometryClass, ofIsometryClass_eq_iff]
  exact AddSubmonoid.quotientAddCon_rel_iff.1
    (AddSubmonoid.quotientAddCon_zero_of_mem (IsometryClass.mk_boundary_mem_boundaries P))

/-- The class of the zero Poincaré complex is zero. -/
@[simp]
theorem mk_zero : mk (0 : J.SymmetricPoincareComplex n) = 0 :=
  mk_boundary 0

/-- The class of a Poincaré complex `X` in the short symmetric L-group vanishes if and only if `X`
becomes isometric to a boundary after adding a boundary. -/
theorem mk_eq_zero_iff {X : J.SymmetricPoincareComplex n} :
    mk X = 0 ↔ ∃ P Q : J.SymmetricPoincarePair n,
      IsIsometric (X.orthogonalSum P.boundary) Q.boundary := by
  rw [← mk_zero, mk_eq_mk_iff]
  exact exists₂_congr fun P Q ↦ ⟨fun h ↦ h.trans (isIsometric_zero_orthogonalSum _),
    fun h ↦ h.trans (isIsometric_zero_orthogonalSum _).symm⟩

/-- The class of the negative of a Poincaré complex is the negative of its class. -/
@[simp]
theorem mk_neg (X : J.SymmetricPoincareComplex n) : mk (-X) = -mk X := by
  obtain ⟨P, hP, -⟩ := SymmetricPoincarePair.exists_boundary_eq_orthogonalSum_neg_self X
  exact eq_neg_of_add_eq_zero_right (by rw [← mk_orthogonalSum, ← hP, mk_boundary])

/-- **The kernel of the class map.** The class of a Poincaré complex `X` in the short symmetric
L-group vanishes if and only if `X` is itself the boundary of a Poincaré pair. If `X ⊕ ∂P` is
isometric to `∂Q`, then `X` is obtained from `Q ⊕ (-P)` by gluing along `∂P`. -/
theorem mk_eq_zero_iff_exists_boundary_eq {X : J.SymmetricPoincareComplex n} :
    mk X = 0 ↔ ∃ P : J.SymmetricPoincarePair n, P.boundary = X := by
  refine ⟨fun h ↦ ?_, fun ⟨P, hP⟩ ↦ hP ▸ mk_boundary P⟩
  obtain ⟨P, Q, h⟩ := mk_eq_zero_iff.1 h
  -- The boundary of `Q ⊕ (-P)` is `∂Q ⊕ (-∂P)` by definition.
  obtain ⟨e, he⟩ : IsIsometric _ (Q.orthogonalSum (-P)).boundary :=
    (isIsometric_orthogonalSum_assoc X P.boundary (-P.boundary)).symm.trans
      (h.orthogonalSum (.refl (-P.boundary)))
  exact (Q.orthogonalSum (-P)).exists_boundary_eq_of_orthogonalSum_orthogonalSum_neg_self e.hom he

/-- **Equality in the short symmetric L-group is cobordism**: two Poincaré complexes `X` and `Y`
have the same class if and only if `X ⊕ (-Y)` is the boundary of a Poincaré pair. -/
theorem mk_eq_mk_iff_exists_boundary_eq {X Y : J.SymmetricPoincareComplex n} :
    mk X = mk Y ↔ ∃ P : J.SymmetricPoincarePair n, P.boundary = X.orthogonalSum (-Y) := by
  rw [← mk_eq_zero_iff_exists_boundary_eq, mk_orthogonalSum, mk_neg, ← sub_eq_add_neg, sub_eq_zero]

/-- **Homotopy invariance.** If a quasi-isomorphism `C ⟶ C'` carries the symmetric structure of
`(C, q)` to that of `(C', q')`, then the two Poincaré complexes have the same class in the short
symmetric L-group. -/
theorem mk_eq_mk_of_quasiIso {X Y : J.SymmetricPoincareComplex n}
    (φ : X.complex ⟶ Y.complex) [QuasiIso φ]
    (hφ : (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap φ)) n).hom X.form =
      Y.form) :
    mk X = mk Y :=
  eq_of_quasiIso mk mk_orthogonalSum mk_boundary φ hφ

section Lift

variable {A : Type*} [AddCommMonoid A]

/-- **The universal property of the short symmetric L-group.** An invariant of symmetric Poincaré
complexes with values in a commutative monoid that is additive under orthogonal sums and vanishes on
boundaries of Poincaré pairs factors through the short symmetric L-group. -/
def lift (f : J.SymmetricPoincareComplex n → A)
    (hf : ∀ X Y, f (X.orthogonalSum Y) = f X + f Y)
    (hf₀ : ∀ P : J.SymmetricPoincarePair n, f P.boundary = 0) :
    J.ShortSymmetricLGroup n →+ A :=
  let φ : IsometryClass J n →+ A :=
    { toFun := IsometryClass.lift f fun _ _ ⟨e, he⟩ ↦ eq_of_quasiIso f hf hf₀ e.hom he
      map_zero' := by
        rw [← IsometryClass.mk_zero, IsometryClass.lift_mk, ← SymmetricPoincarePair.zero_boundary,
          hf₀]
      map_add' := IsometryClass.mk_surjective.forall₂.2 fun X Y ↦ by
        rw [← IsometryClass.mk_orthogonalSum, IsometryClass.lift_mk, IsometryClass.lift_mk,
          IsometryClass.lift_mk, hf] }
  (IsometryClass.boundaries J n).quotientAddCon.lift φ <|
    AddSubmonoid.quotientAddCon_le_ker_iff.2 fun x hx ↦ by
      obtain ⟨P, rfl⟩ := IsometryClass.mem_boundaries_iff.1 hx
      simp [φ, AddMonoidHom.mem_mker, hf₀]

/-- The homomorphism induced by an additive invariant `f` takes the class of `X` to `f X`. -/
@[simp]
theorem lift_mk (f : J.SymmetricPoincareComplex n → A)
    (hf : ∀ X Y, f (X.orthogonalSum Y) = f X + f Y)
    (hf₀ : ∀ P : J.SymmetricPoincarePair n, f P.boundary = 0) (X : J.SymmetricPoincareComplex n) :
    lift f hf hf₀ (mk X) = f X :=
  (rfl)

/-- Homomorphisms out of the short symmetric L-group agree if they agree on classes of Poincaré
complexes. -/
@[ext]
theorem hom_ext {f g : J.ShortSymmetricLGroup n →+ A} (h : ∀ X, f (mk X) = g (mk X)) : f = g :=
  AddMonoidHom.ext (mk_surjective.forall.2 h)

end Lift

end ShortSymmetricLGroup

end TauCeti.ModuleWithInvolution
