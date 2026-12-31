/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Involution.Poincare.LGroup
public import TauCeti.Algebra.Homology.Involution.QuadraticStructure
import Mathlib.Algebra.Category.ModuleCat.Projective
import TauCeti.Algebra.Homology.DerivedCategory.KProjective
import TauCeti.GroupTheory.Congruence.Submonoid

/-!
# Even symmetric Poincaré complexes and their L-groups

Let `J` be a module with involution on `M` over a ring `R`, and write `H_T⁰(C₂; M)` for the
symmetric elements of `M` modulo the norms `a + J a`. An `n`-dimensional symmetric Poincaré complex
`(C, q)` is **even** (`TauCeti.ModuleWithInvolution.SymmetricPoincareComplex.IsEven`) if its Wu
class `v₀(q) : Hⁿ(C) → H_T⁰(C₂; M)` vanishes. An `(n + 1)`-dimensional symmetric Poincaré pair
`(f : C ⟶ C', η)` is **even** (`TauCeti.ModuleWithInvolution.SymmetricPoincarePair.IsEven`) if its
relative Wu class `Hⁿ⁺¹(f) → H_T⁰(C₂; M)` vanishes; its boundary is then even as well.

The **short even L-group** `TauCeti.ModuleWithInvolution.EvenShortSymmetricLGroup` is the quotient
of the monoid of isometry classes of even Poincaré complexes by the submonoid of boundaries of even
pairs. In Ranicki's notation it is the even symmetric L-group, and his symmetric L-groups in
dimensions `-2` and `-1` are the groups of dimensions `0` and `1` for the sign twist `-J`.

The quotient is a group because, for an even Poincaré complex `X`, the sum `X ⊕ (-X)` is the
boundary of an even pair. The pair constructed in
`TauCeti.ModuleWithInvolution.SymmetricPoincarePair.exists_boundary_eq_orthogonalSum_neg` has a
target `C'` of dimension `n`, so that `Hⁿ⁺¹(C') = 0`. For such pairs the relative Wu class vanishes
as soon as the Wu class of the boundary does
(`TauCeti.ModuleWithInvolution.SymmetricPoincarePair.isEven_iff_isEven_boundary`).

Forgetting evenness gives a homomorphism to the short symmetric L-group, which is an isomorphism if
`H_T⁰(C₂; M) = 0`, for instance if `2` is a unit of `R`. The symmetrizations of quadratic structures
are even.

Two even complexes `X` and `Y` have the same class if `X ⊕ (-Y)` is the boundary of an even pair.
For the short symmetric L-groups the converse holds
(`ShortSymmetricLGroup.mk_eq_mk_iff_exists_boundary_eq`); for even pairs it is not proved here.

## Main definitions

* `TauCeti.ModuleWithInvolution.SymmetricPoincareComplex.IsEven`,
  `TauCeti.ModuleWithInvolution.SymmetricPoincarePair.IsEven`: even complexes and pairs.
* `TauCeti.ModuleWithInvolution.EvenShortSymmetricLGroup`: the short even L-groups.
* `TauCeti.ModuleWithInvolution.EvenShortSymmetricLGroup.lift`: their universal property.
* `TauCeti.ModuleWithInvolution.EvenShortSymmetricLGroup.toShortSymmetricLGroup`: the homomorphism
  to the short symmetric L-group.

## Main results

* `TauCeti.ModuleWithInvolution.SymmetricPoincarePair.IsEven.boundary`: the boundary of an even
  pair is even.
* `TauCeti.ModuleWithInvolution.SymmetricPoincarePair.exists_isEven_boundary_eq_orthogonalSum_neg`:
  even complexes related by a quasi-isomorphism that carries one symmetric structure to the other
  are cobordant through an even pair.
* `TauCeti.ModuleWithInvolution.EvenShortSymmetricLGroup.mk_eq_mk_iff`: when two even complexes have
  the same class.
* `TauCeti.ModuleWithInvolution.EvenShortSymmetricLGroup.equivShortSymmetricLGroup`: the comparison
  with the short symmetric L-group if `H_T⁰(C₂; M) = 0`.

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

/-! ### Even Poincaré complexes -/

namespace SymmetricPoincareComplex

variable {X Y : J.SymmetricPoincareComplex n}

/-- A symmetric Poincaré complex `(C, q)` of dimension `n` is **even** if its Wu class
`v₀(q) : Hⁿ(C) → H_T⁰(C₂; M)` vanishes. -/
def IsEven (X : J.SymmetricPoincareComplex n) : Prop :=
  J.wuClass (J.formDualComplex X.complex) n rfl (neg_add_cancel (n : ℤ)) X.form = 0

/-- The definition of even Poincaré complexes. -/
theorem isEven_iff : X.IsEven ↔
    J.wuClass (J.formDualComplex X.complex) n rfl (neg_add_cancel (n : ℤ)) X.form = 0 :=
  Iff.rfl

/-- If a chain map carries the symmetric structure of `X` to that of `Y` and `X` is even, then so is
`Y`. -/
theorem IsEven.of_homologyMap_eq (hX : X.IsEven) (φ : X.complex ⟶ Y.complex)
    (hφ : (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap φ)) n).hom X.form =
      Y.form) : Y.IsEven := by
  rw [isEven_iff, ← hφ, wuClass_homologyMap_symmetricPairingComplexMap, isEven_iff.1 hX,
    LinearMap.zero_comp]

/-- **Homotopy invariance.** If a quasi-isomorphism carries the symmetric structure of `X` to that
of `Y`, then `X` is even if and only if `Y` is. -/
theorem isEven_iff_of_quasiIso (φ : X.complex ⟶ Y.complex) [QuasiIso φ]
    (hφ : (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap φ)) n).hom X.form =
      Y.form) : X.IsEven ↔ Y.IsEven := by
  -- Both complexes are bounded below and projective, so `φ` is a homotopy equivalence.
  obtain ⟨e, rfl⟩ := (ChainComplex.quasiIso_iff_homotopyEquivalences_of_projective
    (fun i hi ↦ X.isZero_X i (.inl hi)) (fun i hi ↦ Y.isZero_X i (.inl hi)) φ).1 ‹_›
  have : IsIso (homologyMap (J.formDualComplexMap e.hom) (-(n : ℤ))) := by
    simpa using ((e.formDualComplex J).toHomologyIso (-(n : ℤ))).isIso_hom
  rw [isEven_iff, isEven_iff, ← hφ, wuClass_homologyMap_symmetricPairingComplexMap_eq_zero_iff]

/-- Isometric Poincaré complexes are either both even or both not even. -/
theorem IsIsometric.isEven_iff (h : IsIsometric X Y) : X.IsEven ↔ Y.IsEven := by
  obtain ⟨e, he⟩ := isIsometric_iff.1 h
  exact isEven_iff_of_quasiIso e.hom he

/-- The zero Poincaré complex is even. -/
@[simp]
theorem isEven_zero : (0 : J.SymmetricPoincareComplex n).IsEven := by
  rw [isEven_iff, zero_form, map_zero]

/-- A Poincaré complex is even if and only if its negative is. -/
@[simp]
theorem isEven_neg_iff : (-X).IsEven ↔ X.IsEven := by
  rw [isEven_iff, neg_form, map_neg, neg_eq_zero]
  -- Negation does not change the underlying complex.
  exact Iff.rfl

/-- An orthogonal sum of Poincaré complexes is even if and only if both summands are. -/
@[simp]
theorem isEven_orthogonalSum_iff : (X.orthogonalSum Y).IsEven ↔ X.IsEven ∧ Y.IsEven := by
  refine ⟨fun h ↦ ⟨h.of_homologyMap_eq biprod.fst ?_, h.of_homologyMap_eq biprod.snd ?_⟩, ?_⟩
  · rw [homologyMap_formDualComplexMap_orthogonalSum_form, biprod.inl_fst, biprod.inr_fst]
    simp
  · rw [homologyMap_formDualComplexMap_orthogonalSum_form, biprod.inl_snd, biprod.inr_snd]
    simp
  · rintro ⟨hX, hY⟩
    rw [isEven_iff, orthogonalSum_form, map_add, wuClass_homologyMap_symmetricPairingComplexMap,
      wuClass_homologyMap_symmetricPairingComplexMap, isEven_iff.1 hX, isEven_iff.1 hY,
      LinearMap.zero_comp, LinearMap.zero_comp, add_zero]

/-- Every Poincaré complex is even if `H_T⁰(C₂; M) = 0`. -/
theorem isEven_of_subsingleton [Subsingleton J.TateZero] (X : J.SymmetricPoincareComplex n) :
    X.IsEven :=
  isEven_iff.2 (Subsingleton.elim _ _)

/-- A Poincaré complex whose symmetric structure is the symmetrization of a quadratic structure is
even. -/
theorem isEven_of_homologyMap_symmetrization_eq
    (q : (J.quadraticPairingComplex (J.formDualComplex X.complex)).homology n)
    (hq : (homologyMap (J.symmetrization (J.formDualComplex X.complex)) n).hom q = X.form) :
    X.IsEven := by
  rw [isEven_iff, ← hq, wuClass_homologyMap_symmetrization_eq_zero]

end SymmetricPoincareComplex

/-! ### Even Poincaré pairs -/

namespace SymmetricPoincarePair

variable {P Q : J.SymmetricPoincarePair n}

/-- A symmetric Poincaré pair `(f, η)` of dimension `n + 1` is **even** if its relative Wu class
`Hⁿ⁺¹(f) → H_T⁰(C₂; M)` vanishes. -/
def IsEven (P : J.SymmetricPoincarePair n) : Prop :=
  J.relativeWuClass P.hom (n + 1) (Nat.cast_succ n) (neg_add_cancel ((n : ℤ) + 1)) P.form = 0

/-- The definition of even Poincaré pairs. -/
theorem isEven_iff : P.IsEven ↔
    J.relativeWuClass P.hom (n + 1) (Nat.cast_succ n) (neg_add_cancel ((n : ℤ) + 1)) P.form = 0 :=
  Iff.rfl

/-- **The boundary of an even pair is even.** -/
theorem IsEven.boundary (hP : P.IsEven) : P.boundary.IsEven := by
  rw [SymmetricPoincareComplex.isEven_iff, ← P.homologyδ_form]
  exact J.wuClass_homologyδ_eq_zero_of_relativeWuClass_eq_zero P.hom n _ _ _ _ _ _
    (isEven_iff.1 hP)

/-- A Poincaré pair `f : C ⟶ C'` whose target has dimension `n`, one less than the pair, is even if
and only if its boundary is. -/
theorem isEven_iff_isEven_boundary (hP : IsZero (P.complex.X (n + 1))) :
    P.IsEven ↔ P.boundary.IsEven := by
  have : Mono (homologyMap (J.formDualComplexMap P.hom) (-((n : ℤ) + 1))) :=
    (ExactAt.of_isZero (isZero_formDualComplex_X _ (by rwa [neg_neg]))).isZero_homology.mono _
  rw [isEven_iff, SymmetricPoincareComplex.isEven_iff, ← P.homologyδ_form]
  exact J.relativeWuClass_eq_zero_iff_wuClass_homologyδ_eq_zero P.hom n _ _ _ _ _ _

/-- The zero Poincaré pair is even. -/
@[simp]
theorem isEven_zero : (0 : J.SymmetricPoincarePair n).IsEven := by
  rw [isEven_iff, zero_form, map_zero]

/-- A Poincaré pair is even if and only if its negative is. -/
@[simp]
theorem isEven_neg_iff : (-P).IsEven ↔ P.IsEven := by
  rw [isEven_iff, neg_form, map_neg, neg_eq_zero]
  -- Negation does not change the underlying chain map.
  exact Iff.rfl

/-- An orthogonal sum of Poincaré pairs is even if and only if both summands are. -/
@[simp]
theorem isEven_orthogonalSum_iff : (P.orthogonalSum Q).IsEven ↔ P.IsEven ∧ Q.IsEven := by
  rw [isEven_iff, isEven_iff, isEven_iff]
  -- By definition, `P.orthogonalSum Q` consists of the biproduct of the chain maps and the
  -- orthogonal sum of the relative structures.
  exact relativeWuClass_relativeOrthogonalSum_eq_zero_iff _ _ _ _ _

/-- Every Poincaré pair is even if `H_T⁰(C₂; M) = 0`. -/
theorem isEven_of_subsingleton [Subsingleton J.TateZero] (P : J.SymmetricPoincarePair n) :
    P.IsEven :=
  isEven_iff.2 (Subsingleton.elim _ _)

/-- **Quasi-isomorphisms preserving the symmetric structures give even cobordisms.** If a
quasi-isomorphism carries the symmetric structure of `X` to that of `Y`, and `Y` is even, then
`X ⊕ (-Y)` is the boundary of an even Poincaré pair. -/
theorem exists_isEven_boundary_eq_orthogonalSum_neg {X Y : J.SymmetricPoincareComplex n}
    (hY : Y.IsEven) (φ : X.complex ⟶ Y.complex) [QuasiIso φ]
    (hφ : (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap φ)) n).hom X.form =
      Y.form) :
    ∃ P : J.SymmetricPoincarePair n, P.IsEven ∧ P.boundary = X.orthogonalSum (-Y) := by
  obtain ⟨P, hP, hP'⟩ := exists_boundary_eq_orthogonalSum_neg φ hφ
  refine ⟨P, (isEven_iff_isEven_boundary ?_).2 ?_, hP⟩
  · rw [hP']
    exact Y.isZero_X _ (.inr (lt_add_one _))
  · rw [hP, SymmetricPoincareComplex.isEven_orthogonalSum_iff,
      SymmetricPoincareComplex.isEven_neg_iff]
    exact ⟨(SymmetricPoincareComplex.isEven_iff_of_quasiIso φ hφ).2 hY, hY⟩

/-- For every even Poincaré complex `X`, the orthogonal sum `X ⊕ (-X)` is the boundary of an even
Poincaré pair. -/
theorem exists_isEven_boundary_eq_orthogonalSum_neg_self {X : J.SymmetricPoincareComplex n}
    (hX : X.IsEven) :
    ∃ P : J.SymmetricPoincarePair n, P.IsEven ∧ P.boundary = X.orthogonalSum (-X) :=
  exists_isEven_boundary_eq_orthogonalSum_neg hX (𝟙 X.complex) (by simp)

end SymmetricPoincarePair

/-! ### Isometry classes of even complexes -/

namespace SymmetricPoincareComplex.IsometryClass

variable (J n) in
/-- The submonoid of isometry classes of **even** symmetric Poincaré complexes. -/
def evenComplexes : AddSubmonoid (IsometryClass J n) where
  carrier := {x | ∃ X : J.SymmetricPoincareComplex n, X.IsEven ∧ ⟦X⟧ = x}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩
    exact ⟨X.orthogonalSum Y, by simp [hX, hY]⟩

/-- An isometry class lies in `evenComplexes` if and only if it is the class of an even Poincaré
complex. -/
theorem mem_evenComplexes_iff {x : IsometryClass J n} :
    x ∈ evenComplexes J n ↔ ∃ X : J.SymmetricPoincareComplex n, X.IsEven ∧ ⟦X⟧ = x :=
  Iff.rfl

/-- The isometry class of `X` lies in `evenComplexes` if and only if `X` is even. -/
@[simp]
theorem mk_mem_evenComplexes_iff {X : J.SymmetricPoincareComplex n} :
    (⟦X⟧ : IsometryClass J n) ∈ evenComplexes J n ↔ X.IsEven :=
  ⟨fun ⟨_, hY, h⟩ ↦ (mk_eq_mk_iff.1 h).isEven_iff.1 hY, fun hX ↦ ⟨X, hX, rfl⟩⟩

variable (J n) in
/-- The submonoid of isometry classes of boundaries of **even** symmetric Poincaré pairs. -/
def evenBoundaries : AddSubmonoid (IsometryClass J n) where
  carrier := {x | ∃ P : J.SymmetricPoincarePair n, P.IsEven ∧ ⟦P.boundary⟧ = x}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
    exact ⟨P.orthogonalSum Q, by simp [hP, hQ]⟩

/-- An isometry class lies in `evenBoundaries` if and only if it is the class of the boundary of an
even Poincaré pair. -/
theorem mem_evenBoundaries_iff {x : IsometryClass J n} :
    x ∈ evenBoundaries J n ↔ ∃ P : J.SymmetricPoincarePair n, P.IsEven ∧ ⟦P.boundary⟧ = x :=
  Iff.rfl

/-- The class of the boundary of an even Poincaré pair lies in `evenBoundaries`. -/
@[simp]
theorem mk_boundary_mem_evenBoundaries {P : J.SymmetricPoincarePair n} (hP : P.IsEven) :
    (⟦P.boundary⟧ : IsometryClass J n) ∈ evenBoundaries J n :=
  mem_evenBoundaries_iff.2 ⟨P, hP, rfl⟩

/-- Boundaries of even pairs are even. -/
theorem evenBoundaries_le_evenComplexes : evenBoundaries J n ≤ evenComplexes J n := by
  rintro _ ⟨P, hP, rfl⟩
  exact mk_mem_evenComplexes_iff.2 hP.boundary

/-- Boundaries of even pairs are boundaries. -/
theorem evenBoundaries_le_boundaries : evenBoundaries J n ≤ boundaries J n := by
  rintro _ ⟨P, -, rfl⟩
  exact mk_boundary_mem_boundaries P

end SymmetricPoincareComplex.IsometryClass

open SymmetricPoincareComplex

/-! ### The short even L-groups -/

variable (J n) in
/-- The **short even L-group** `L^{short,ev}_n(R; M)`: the quotient of the commutative monoid of
isometry classes of `n`-dimensional even symmetric Poincaré complexes by the submonoid of boundaries
of `(n + 1)`-dimensional even symmetric Poincaré pairs. As for
`TauCeti.ModuleWithInvolution.ShortSymmetricLGroup`, the symmetric structures are Ranicki's if the
bidual maps of finitely generated projective modules are isomorphisms. For
`TauCeti.ModuleWithInvolution.ShortSymmetricLGroup` equality in the quotient is his cobordism
relation; the analogue here, that `X ⊕ (-Y)` is the boundary of an even pair if `X` and `Y` have the
same class, is not proved. -/
def EvenShortSymmetricLGroup : Type (max u (v + 1)) :=
  ((IsometryClass.evenBoundaries J n).comap
    (IsometryClass.evenComplexes J n).subtype).quotientAddCon.Quotient

namespace EvenShortSymmetricLGroup

/-- The group structure is induced by the orthogonal sum of Poincaré complexes. Negatives exist
because `X ⊕ (-X)` is the boundary of an even pair for even `X`; they are computed by
`TauCeti.ModuleWithInvolution.EvenShortSymmetricLGroup.mk_neg`. -/
@[no_expose] instance : AddCommGroup (J.EvenShortSymmetricLGroup n) :=
  AddSubmonoid.quotientAddConAddCommGroup <| Subtype.forall.2 <|
    Quotient.ind fun X hX ↦ by
      rw [IsometryClass.mk_mem_evenComplexes_iff] at hX
      obtain ⟨P, hP, h⟩ :=
        SymmetricPoincarePair.exists_isEven_boundary_eq_orthogonalSum_neg_self hX
      exact ⟨⟨⟦-X⟧, IsometryClass.mk_mem_evenComplexes_iff.2 (isEven_neg_iff.2 hX)⟩,
        AddSubmonoid.mem_comap.2 (IsometryClass.mem_evenBoundaries_iff.2 ⟨P, hP, by simp [h]⟩)⟩

/-- The **quotient map** from isometry classes of even symmetric Poincaré complexes to the short
even L-group. -/
private def ofIsometryClass : IsometryClass.evenComplexes J n →+ J.EvenShortSymmetricLGroup n :=
  AddCon.mk' _

/-- The quotient map from isometry classes to the short even L-group is surjective. -/
private lemma ofIsometryClass_surjective : Function.Surjective
    (ofIsometryClass : IsometryClass.evenComplexes J n →+ J.EvenShortSymmetricLGroup n) :=
  AddCon.mk'_surjective

/-- Two isometry classes of even Poincaré complexes have the same image in the short even L-group if
and only if they become equal after adding boundaries of even pairs. -/
private lemma ofIsometryClass_eq_iff {x y : IsometryClass.evenComplexes J n} :
    ofIsometryClass x = ofIsometryClass y ↔ ∃ a ∈ IsometryClass.evenBoundaries J n,
      ∃ b ∈ IsometryClass.evenBoundaries J n, (x + a : IsometryClass J n) = y + b := by
  refine ((AddCon.eq _).trans AddSubmonoid.quotientAddCon_rel_iff).trans ⟨?_, ?_⟩
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨a, AddSubmonoid.mem_comap.1 ha, b, AddSubmonoid.mem_comap.1 hb,
      by simpa using congrArg Subtype.val h⟩
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨⟨a, IsometryClass.evenBoundaries_le_evenComplexes ha⟩, AddSubmonoid.mem_comap.2 ha,
      ⟨b, IsometryClass.evenBoundaries_le_evenComplexes hb⟩, AddSubmonoid.mem_comap.2 hb,
      Subtype.ext (by simpa using h)⟩

/-- The class of an even symmetric Poincaré complex in the short even L-group. -/
def mk (X : J.SymmetricPoincareComplex n) (hX : X.IsEven) : J.EvenShortSymmetricLGroup n :=
  ofIsometryClass ⟨⟦X⟧, IsometryClass.mk_mem_evenComplexes_iff.2 hX⟩

/-- The quotient map takes the isometry class of an even Poincaré complex to its class in the short
even L-group. -/
private lemma ofIsometryClass_mk {X : J.SymmetricPoincareComplex n}
    (h : ⟦X⟧ ∈ IsometryClass.evenComplexes J n) :
    ofIsometryClass ⟨⟦X⟧, h⟩ = mk X (IsometryClass.mk_mem_evenComplexes_iff.1 h) :=
  (rfl)

/-- Every element of the short even L-group is the class of an even Poincaré complex. -/
theorem exists_mk_eq (x : J.EvenShortSymmetricLGroup n) : ∃ X hX, mk X hX = x := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := ofIsometryClass_surjective x
  induction x using Quotient.ind with | _ X
  exact ⟨X, IsometryClass.mk_mem_evenComplexes_iff.1 hx, (ofIsometryClass_mk hx).symm⟩

/-- A property of elements of the short even L-group holds if it holds for the class of every even
Poincaré complex. -/
@[elab_as_elim, induction_eliminator]
theorem ind {p : J.EvenShortSymmetricLGroup n → Prop} (mk : ∀ X hX, p (mk X hX))
    (x : J.EvenShortSymmetricLGroup n) : p x := by
  obtain ⟨X, hX, rfl⟩ := exists_mk_eq x
  exact mk X hX

section

variable {X Y : J.SymmetricPoincareComplex n}

/-- Two even Poincaré complexes have the same class in the short even L-group if and only if they
become isometric after adding boundaries of even Poincaré pairs. -/
theorem mk_eq_mk_iff (hX : X.IsEven) (hY : Y.IsEven) :
    mk X hX = mk Y hY ↔ ∃ P Q : J.SymmetricPoincarePair n, P.IsEven ∧ Q.IsEven ∧
      IsIsometric (X.orthogonalSum P.boundary) (Y.orthogonalSum Q.boundary) := by
  rw [← ofIsometryClass_mk (IsometryClass.mk_mem_evenComplexes_iff.2 hX),
    ← ofIsometryClass_mk (IsometryClass.mk_mem_evenComplexes_iff.2 hY), ofIsometryClass_eq_iff]
  constructor
  · rintro ⟨_, ⟨P, hP, rfl⟩, _, ⟨Q, hQ, rfl⟩, h⟩
    exact ⟨P, Q, hP, hQ, IsometryClass.mk_eq_mk_iff.1 (by simpa using h)⟩
  · rintro ⟨P, Q, hP, hQ, h⟩
    exact ⟨_, IsometryClass.mk_boundary_mem_evenBoundaries hP, _,
      IsometryClass.mk_boundary_mem_evenBoundaries hQ,
      by simpa using IsometryClass.mk_eq_mk_iff.2 h⟩

/-- The class of an orthogonal sum is the sum of the classes. -/
@[simp]
theorem mk_orthogonalSum (h : (X.orthogonalSum Y).IsEven) :
    mk (X.orthogonalSum Y) h =
      mk X (isEven_orthogonalSum_iff.1 h).1 + mk Y (isEven_orthogonalSum_iff.1 h).2 := by
  obtain ⟨hX, hY⟩ := isEven_orthogonalSum_iff.1 h
  rw [← ofIsometryClass_mk (IsometryClass.mk_mem_evenComplexes_iff.2 h),
    ← ofIsometryClass_mk (IsometryClass.mk_mem_evenComplexes_iff.2 hX),
    ← ofIsometryClass_mk (IsometryClass.mk_mem_evenComplexes_iff.2 hY), ← map_add]
  exact congrArg _ (Subtype.ext (by simp))

/-- The class of the boundary of an even Poincaré pair is zero. -/
@[simp]
theorem mk_boundary {P : J.SymmetricPoincarePair n} (hP : P.IsEven) :
    mk P.boundary hP.boundary = 0 := by
  rw [← ofIsometryClass_mk (IsometryClass.mk_mem_evenComplexes_iff.2 hP.boundary),
    ← map_zero ofIsometryClass, ofIsometryClass_eq_iff]
  exact ⟨0, zero_mem _, _, IsometryClass.mk_boundary_mem_evenBoundaries hP, by simp⟩

/-- The class of the zero Poincaré complex is zero. -/
@[simp]
theorem mk_zero (h : (0 : J.SymmetricPoincareComplex n).IsEven) : mk 0 h = 0 :=
  mk_boundary SymmetricPoincarePair.isEven_zero

/-- The class of an even Poincaré complex `X` in the short even L-group vanishes if and only if `X`
becomes isometric to the boundary of an even pair after adding the boundary of an even pair. -/
theorem mk_eq_zero_iff (hX : X.IsEven) :
    mk X hX = 0 ↔ ∃ P Q : J.SymmetricPoincarePair n, P.IsEven ∧ Q.IsEven ∧
      IsIsometric (X.orthogonalSum P.boundary) Q.boundary := by
  rw [← mk_zero isEven_zero, mk_eq_mk_iff]
  exact exists₂_congr fun P Q ↦ and_congr_right' <| and_congr_right'
    ⟨fun h ↦ h.trans (isIsometric_zero_orthogonalSum _),
      fun h ↦ h.trans (isIsometric_zero_orthogonalSum _).symm⟩

/-- The class of the negative of an even Poincaré complex is the negative of its class. -/
@[simp]
theorem mk_neg (h : (-X).IsEven) : mk (-X) h = -mk X (isEven_neg_iff.1 h) := by
  have hX := isEven_neg_iff.1 h
  obtain ⟨P, hP, hP'⟩ := SymmetricPoincarePair.exists_isEven_boundary_eq_orthogonalSum_neg_self hX
  refine eq_neg_of_add_eq_zero_right ?_
  rw [← mk_orthogonalSum (isEven_orthogonalSum_iff.2 ⟨hX, h⟩), ← mk_boundary hP]
  congr 1
  exact hP'.symm

/-- If `X ⊕ (-Y)` is the boundary of an even Poincaré pair, then the even Poincaré complexes `X` and
`Y` have the same class in the short even L-group. -/
theorem mk_eq_mk_of_boundary_eq (hX : X.IsEven) (hY : Y.IsEven) {P : J.SymmetricPoincarePair n}
    (hP : P.IsEven) (h : P.boundary = X.orthogonalSum (-Y)) : mk X hX = mk Y hY := by
  have h₀ : mk (X.orthogonalSum (-Y)) (h ▸ hP.boundary) = 0 := by
    rw [← mk_boundary hP]
    congr 1
    exact h.symm
  rwa [mk_orthogonalSum, mk_neg, add_neg_eq_zero] at h₀

/-- **Homotopy invariance.** If a quasi-isomorphism carries the symmetric structure of an even
Poincaré complex `X` to that of `Y`, then `X` and `Y` have the same class in the short even
L-group. -/
theorem mk_eq_mk_of_quasiIso (hX : X.IsEven) (φ : X.complex ⟶ Y.complex) [QuasiIso φ]
    (hφ : (homologyMap (J.symmetricPairingComplexMap (J.formDualComplexMap φ)) n).hom X.form =
      Y.form) :
    mk X hX = mk Y (hX.of_homologyMap_eq φ hφ) := by
  obtain ⟨P, hP, h⟩ := SymmetricPoincarePair.exists_isEven_boundary_eq_orthogonalSum_neg
    (hX.of_homologyMap_eq φ hφ) φ hφ
  exact mk_eq_mk_of_boundary_eq hX _ hP h

/-- Isometric even Poincaré complexes have the same class in the short even L-group. -/
theorem mk_eq_mk_of_isIsometric (hX : X.IsEven) (h : IsIsometric X Y) :
    mk X hX = mk Y (h.isEven_iff.1 hX) := by
  obtain ⟨e, he⟩ := isIsometric_iff.1 h
  exact mk_eq_mk_of_quasiIso hX e.hom he

end

/-! ### The universal property -/

section Lift

variable {A : Type*} [AddCommMonoid A]

/-- An invariant of even Poincaré complexes that is additive under orthogonal sums and vanishes on
boundaries of even pairs is an isometry invariant: if `X` and `Y` are isometric, then `X ⊕ (-Y)`
and `Y ⊕ (-Y)` are both boundaries of even pairs. -/
private lemma eq_of_isIsometric (f : ∀ X : J.SymmetricPoincareComplex n, X.IsEven → A)
    (hf : ∀ X Y hX hY, f (X.orthogonalSum Y) (isEven_orthogonalSum_iff.2 ⟨hX, hY⟩) =
      f X hX + f Y hY)
    (hf₀ : ∀ (P : J.SymmetricPoincarePair n) (hP : P.IsEven), f P.boundary hP.boundary = 0)
    {X Y : J.SymmetricPoincareComplex n} (h : IsIsometric X Y) (hX : X.IsEven) (hY : Y.IsEven) :
    f X hX = f Y hY := by
  have key {Z : J.SymmetricPoincareComplex n} (hZ : Z.IsEven) (h : IsIsometric Z Y) :
      f Z hZ + f (-Y) (isEven_neg_iff.2 hY) = 0 := by
    obtain ⟨e, he⟩ := isIsometric_iff.1 h
    obtain ⟨P, hP, hP'⟩ :=
      SymmetricPoincarePair.exists_isEven_boundary_eq_orthogonalSum_neg hY e.hom he
    rw [← hf, ← hf₀ P hP]
    congr 1
    exact hP'.symm
  exact left_neg_eq_right_neg (key hX h) (by rw [add_comm, key hY (.refl Y)])

/-- The value of an invariant of even Poincaré complexes at a chosen representative of an isometry
class. -/
private def liftFun (f : ∀ X : J.SymmetricPoincareComplex n, X.IsEven → A)
    (x : IsometryClass.evenComplexes J n) : A :=
  f (IsometryClass.mem_evenComplexes_iff.1 x.property).choose
    (IsometryClass.mem_evenComplexes_iff.1 x.property).choose_spec.1

/-- `liftFun f` takes the isometry class of `X` to `f X`. -/
private lemma liftFun_eq (f : ∀ X : J.SymmetricPoincareComplex n, X.IsEven → A)
    (hf : ∀ X Y hX hY, f (X.orthogonalSum Y) (isEven_orthogonalSum_iff.2 ⟨hX, hY⟩) =
      f X hX + f Y hY)
    (hf₀ : ∀ (P : J.SymmetricPoincarePair n) (hP : P.IsEven), f P.boundary hP.boundary = 0)
    {x : IsometryClass.evenComplexes J n} {X : J.SymmetricPoincareComplex n} (hX : X.IsEven)
    (h : ⟦X⟧ = x.val) : liftFun f x = f X hX :=
  eq_of_isIsometric f hf hf₀ (IsometryClass.mk_eq_mk_iff.1
    ((IsometryClass.mem_evenComplexes_iff.1 x.property).choose_spec.2.trans h.symm)) _ _

/-- **The universal property of the short even L-group.** An invariant of even symmetric Poincaré
complexes with values in a commutative monoid that is additive under orthogonal sums and vanishes on
boundaries of even Poincaré pairs factors through the short even L-group. -/
def lift (f : ∀ X : J.SymmetricPoincareComplex n, X.IsEven → A)
    (hf : ∀ X Y hX hY, f (X.orthogonalSum Y) (isEven_orthogonalSum_iff.2 ⟨hX, hY⟩) =
      f X hX + f Y hY)
    (hf₀ : ∀ (P : J.SymmetricPoincarePair n) (hP : P.IsEven), f P.boundary hP.boundary = 0) :
    J.EvenShortSymmetricLGroup n →+ A :=
  let φ : IsometryClass.evenComplexes J n →+ A :=
    { toFun := liftFun f
      map_zero' := (liftFun_eq f hf hf₀ isEven_zero IsometryClass.mk_zero).trans
        (hf₀ 0 SymmetricPoincarePair.isEven_zero)
      map_add' x y := by
        obtain ⟨X, hX, h⟩ := IsometryClass.mem_evenComplexes_iff.1 x.property
        obtain ⟨Y, hY, h'⟩ := IsometryClass.mem_evenComplexes_iff.1 y.property
        rw [liftFun_eq f hf hf₀ hX h, liftFun_eq f hf hf₀ hY h', ← hf]
        exact liftFun_eq f hf hf₀ _
          (by rw [IsometryClass.mk_orthogonalSum, h, h', AddSubmonoid.coe_add]) }
  AddCon.lift _ φ <| AddSubmonoid.quotientAddCon_le_ker_iff.2 fun _ ⟨P, hP, h⟩ ↦
    (liftFun_eq f hf hf₀ hP.boundary h).trans (hf₀ P hP)

/-- The homomorphism induced by an additive invariant `f` takes the class of `X` to `f X`. -/
@[simp]
theorem lift_mk (f : ∀ X : J.SymmetricPoincareComplex n, X.IsEven → A)
    (hf : ∀ X Y hX hY, f (X.orthogonalSum Y) (isEven_orthogonalSum_iff.2 ⟨hX, hY⟩) =
      f X hX + f Y hY)
    (hf₀ : ∀ (P : J.SymmetricPoincarePair n) (hP : P.IsEven), f P.boundary hP.boundary = 0)
    (X : J.SymmetricPoincareComplex n) (hX : X.IsEven) : lift f hf hf₀ (mk X hX) = f X hX :=
  -- By definition, `lift` takes the image of an isometry class `x` to `liftFun f x`.
  liftFun_eq f hf hf₀ hX rfl

/-- Homomorphisms out of the short even L-group agree if they agree on classes of even Poincaré
complexes. -/
@[ext]
theorem hom_ext {f g : J.EvenShortSymmetricLGroup n →+ A}
    (h : ∀ X hX, f (mk X hX) = g (mk X hX)) : f = g :=
  AddMonoidHom.ext fun x ↦ by induction x with | mk X hX => exact h X hX

end Lift

/-! ### Comparison with the short symmetric L-group -/

variable (J n) in
/-- The homomorphism from the short even L-group to the short symmetric L-group that sends the class
of an even Poincaré complex to its class. -/
def toShortSymmetricLGroup : J.EvenShortSymmetricLGroup n →+ J.ShortSymmetricLGroup n :=
  lift (fun X _ ↦ .mk X) (fun X Y _ _ ↦ ShortSymmetricLGroup.mk_orthogonalSum X Y)
    fun P _ ↦ ShortSymmetricLGroup.mk_boundary P

/-- The comparison homomorphism sends the class of an even Poincaré complex to its class. -/
@[simp]
theorem toShortSymmetricLGroup_mk {X : J.SymmetricPoincareComplex n} (hX : X.IsEven) :
    toShortSymmetricLGroup J n (mk X hX) = .mk X :=
  lift_mk ..

variable (J n) in
/-- If `H_T⁰(C₂; M) = 0`, for instance if `2` is a unit of `R`
(`TauCeti.ModuleWithInvolution.TateZero.subsingleton_of_isUnit_two`), then all Poincaré complexes
and pairs are even, and the short even L-group is the short symmetric L-group. -/
def equivShortSymmetricLGroup [Subsingleton J.TateZero] :
    J.EvenShortSymmetricLGroup n ≃+ J.ShortSymmetricLGroup n :=
  (toShortSymmetricLGroup J n).toAddEquiv
    (ShortSymmetricLGroup.lift (fun X ↦ mk X X.isEven_of_subsingleton)
      (fun _ _ ↦ mk_orthogonalSum _) fun P ↦ mk_boundary P.isEven_of_subsingleton)
    (by ext; simp) (by ext; simp)

/-- The equivalence `equivShortSymmetricLGroup` is the comparison homomorphism. -/
@[simp]
theorem coe_equivShortSymmetricLGroup [Subsingleton J.TateZero] :
    (equivShortSymmetricLGroup J n : J.EvenShortSymmetricLGroup n →+ _) =
      toShortSymmetricLGroup J n :=
  (rfl)

/-- The equivalence `equivShortSymmetricLGroup` sends the class of an even Poincaré complex to its
class in the short symmetric L-group. -/
@[simp]
theorem equivShortSymmetricLGroup_mk [Subsingleton J.TateZero] {X : J.SymmetricPoincareComplex n}
    (hX : X.IsEven) : equivShortSymmetricLGroup J n (mk X hX) = .mk X := by
  rw [← AddMonoidHom.coe_ofClass (equivShortSymmetricLGroup J n), coe_equivShortSymmetricLGroup,
    toShortSymmetricLGroup_mk]

/-- The inverse of `equivShortSymmetricLGroup` sends the class of a Poincaré complex to its class
in the short even L-group. -/
@[simp]
theorem equivShortSymmetricLGroup_symm_mk [Subsingleton J.TateZero]
    (X : J.SymmetricPoincareComplex n) :
    (equivShortSymmetricLGroup J n).symm (.mk X) = mk X X.isEven_of_subsingleton :=
  (equivShortSymmetricLGroup J n).symm_apply_eq.2 (equivShortSymmetricLGroup_mk _).symm

end EvenShortSymmetricLGroup

end TauCeti.ModuleWithInvolution
