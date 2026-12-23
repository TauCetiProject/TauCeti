/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.Matsumoto.BruhatFactorization

import TauCeti.GroupTheory.Commutator.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Bruhat
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.DiagonalConjugation

/-!
# The central extension of the general linear group by the symbol group

For a field `F`, this file constructs a central extension of `GLₙ(F)` by the symbol group of `F`,
that is, by the abelian group with generators `{a, b}` for nonzero `a` and `b` and the relations of
Matsumoto's theorem. In it, lifts of the diagonal matrices `diag(a, a⁻¹, 1)` and `diag(b, 1, b⁻¹)`
have commutator `-{a, b}`. The existence of such an extension shows that the symbols in `K₂(F)`
satisfy no relations beyond the defining ones.

Following Milnor, the extension is a group of permutations. It acts on the set of pairs `(g, y)`
(`TauCeti.Matsumoto.BruhatPoint`) of an invertible matrix and a lift of its monomial factor by an
element of the symbol group. Left multiplications by unitriangular matrices, diagonal matrices and
simple Weyl elements lift to this set, and so do right multiplications. The lifts of left
multiplications commute with the lifts of right multiplications; the extension consists of all
permutations that lift a left multiplication and commute with the right ones
(`TauCeti.Matsumoto.symbolCover`). Since the right multiplications act transitively up to
translations by the symbol group, such a permutation is determined by its matrix up to one
translation, so the kernel is the symbol group.

## Main definitions

* `TauCeti.Matsumoto.BruhatPoint`: the points on which the extension acts.
* `TauCeti.Matsumoto.symbolCover`: the central extension.
* `TauCeti.Matsumoto.SymbolCover.toGL`, `TauCeti.Matsumoto.SymbolCover.ofSymbolGroup`: its
  projection to the general linear group and the embedding of the symbol group.

## Main results

* `TauCeti.Matsumoto.SymbolCover.toGL_surjective`,
  `TauCeti.Matsumoto.SymbolCover.range_ofSymbolGroup`,
  `TauCeti.Matsumoto.SymbolCover.ofSymbolGroup_injective`,
  `TauCeti.Matsumoto.SymbolCover.ker_toGL_le_center`: the symbol cover is a central extension of
  `GLₙ(F)` by the symbol group.
* `TauCeti.Matsumoto.SymbolCover.commutatorElement_eq`: the commutators of lifts of diagonal
  matrices.

## References

* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72 (1971), §12.
* H. Matsumoto, *Sur les sous-groupes arithmétiques des groupes semi-simples déployés*, Ann. Sci.
  École Norm. Sup. (4) 2 (1969), 1–62.
-/

public section

noncomputable section

open Matrix
open scoped commutatorElement

namespace TauCeti.Matsumoto

open SymbolGroup

variable {ι : Type*} {F : Type*} [Fintype ι] [LinearOrder ι] [Field F]

variable (ι F) in
/-- A point of the set on which the central extension acts: an invertible matrix together with a
lift of the monomial matrix in its Bruhat decomposition. -/
@[ext]
structure BruhatPoint where
  /-- The invertible matrix below the point. -/
  mat : GL ι F
  /-- The monomial matrix with its symbol. -/
  monomial : MonomialLift ι F
  /-- The matrix lies in the unipotent double coset of the monomial matrix. -/
  exists_eq : ∃ u ∈ upperUnitriangularGroup ι F, ∃ u' ∈ upperUnitriangularGroup ι F,
    mat = u * monomial.toGL * u'

namespace BruhatPoint

open MonomialLift

variable {k l m n : ι}

/-- Translation of the symbol-group coordinate of a point. -/
def shift (c : SymbolGroup F) (x : BruhatPoint ι F) : BruhatPoint ι F where
  mat := x.mat
  monomial := x.monomial.shift c
  exists_eq := by simpa only [toGL_shift] using x.exists_eq

/-- Left multiplication by an upper-unitriangular matrix. -/
def leftUnip (w : upperUnitriangularGroup ι F) (x : BruhatPoint ι F) : BruhatPoint ι F where
  mat := w * x.mat
  monomial := x.monomial
  exists_eq := by
    obtain ⟨u, hu, u', hu', h⟩ := x.exists_eq
    exact ⟨w * u, mul_mem w.property hu, u', hu', by rw [h]; simp only [mul_assoc]⟩

/-- Right multiplication by an upper-unitriangular matrix. -/
def rightUnip (w : upperUnitriangularGroup ι F) (x : BruhatPoint ι F) : BruhatPoint ι F where
  mat := x.mat * w
  monomial := x.monomial
  exists_eq := by
    obtain ⟨u, hu, u', hu', h⟩ := x.exists_eq
    exact ⟨u, hu, u' * w, mul_mem hu' w.property, by rw [h]; simp only [mul_assoc]⟩

/-- The matrix of a point after translation. -/
@[simp]
theorem shift_mat (c : SymbolGroup F) (x : BruhatPoint ι F) : (shift c x).mat = x.mat := (rfl)

/-- The monomial part of a point after translation. -/
@[simp]
theorem shift_monomial (c : SymbolGroup F) (x : BruhatPoint ι F) :
    (shift c x).monomial = x.monomial.shift c := (rfl)

/-- The matrix of a point after left multiplication by a unitriangular matrix. -/
@[simp]
theorem leftUnip_mat (w : upperUnitriangularGroup ι F) (x : BruhatPoint ι F) :
    (leftUnip w x).mat = w * x.mat := (rfl)

/-- The monomial part of a point after left multiplication by a unitriangular matrix. -/
@[simp]
theorem leftUnip_monomial (w : upperUnitriangularGroup ι F) (x : BruhatPoint ι F) :
    (leftUnip w x).monomial = x.monomial := (rfl)

/-- The matrix of a point after right multiplication by a unitriangular matrix. -/
@[simp]
theorem rightUnip_mat (w : upperUnitriangularGroup ι F) (x : BruhatPoint ι F) :
    (rightUnip w x).mat = x.mat * w := (rfl)

/-- The monomial part of a point after right multiplication by a unitriangular matrix. -/
@[simp]
theorem rightUnip_monomial (w : upperUnitriangularGroup ι F) (x : BruhatPoint ι F) :
    (rightUnip w x).monomial = x.monomial := (rfl)

private theorem diagonal_mul_mul_inv_mem (e : ι → Fˣ) {u : GL ι F}
    (hu : u ∈ upperUnitriangularGroup ι F) :
    GeneralLinearGroup.diagonal e * u * (GeneralLinearGroup.diagonal e)⁻¹ ∈
      upperUnitriangularGroup ι F :=
  (Subgroup.mem_normalizer_iff.1 (UpperUnitriangularGroup.diagGL_mem_normalizer e) u).1 hu

private theorem diagonal_inv_mul_mul_mem (e : ι → Fˣ) {u : GL ι F}
    (hu : u ∈ upperUnitriangularGroup ι F) :
    (GeneralLinearGroup.diagonal e)⁻¹ * u * GeneralLinearGroup.diagonal e ∈
      upperUnitriangularGroup ι F := by
  simpa only [map_inv, inv_inv] using diagonal_mul_mul_inv_mem e⁻¹ hu

private theorem diagonal_mul_eq (e : ι → Fˣ) (y : MonomialLift ι F) (u u' : GL ι F) :
    GeneralLinearGroup.diagonal e * (u * y.toGL * u') =
      GeneralLinearGroup.diagonal e * u * (GeneralLinearGroup.diagonal e)⁻¹ *
        (y.leftDiag e).toGL * u' := by
  rw [toGL_leftDiag]
  group

private theorem mul_diagonal_eq (e : ι → Fˣ) (y : MonomialLift ι F) (u u' : GL ι F) :
    u * y.toGL * u' * GeneralLinearGroup.diagonal e = u * (y.rightDiag e).toGL *
      ((GeneralLinearGroup.diagonal e)⁻¹ * u' * GeneralLinearGroup.diagonal e) := by
  rw [toGL_rightDiag]
  group

/-- Left multiplication by a diagonal matrix. -/
def leftTorus (e : ι → Fˣ) (x : BruhatPoint ι F) : BruhatPoint ι F where
  mat := GeneralLinearGroup.diagonal e * x.mat
  monomial := x.monomial.leftDiag e
  exists_eq := by
    obtain ⟨u, hu, u', hu', h⟩ := x.exists_eq
    exact ⟨_, diagonal_mul_mul_inv_mem e hu, u', hu', by rw [h, diagonal_mul_eq]⟩

/-- Right multiplication by a diagonal matrix. -/
def rightTorus (e : ι → Fˣ) (x : BruhatPoint ι F) : BruhatPoint ι F where
  mat := x.mat * GeneralLinearGroup.diagonal e
  monomial := x.monomial.rightDiag e
  exists_eq := by
    obtain ⟨u, hu, u', hu', h⟩ := x.exists_eq
    exact ⟨u, hu, _, diagonal_inv_mul_mul_mem e hu', by rw [h, mul_diagonal_eq]⟩

/-- The matrix of a point after left multiplication by a diagonal matrix. -/
@[simp]
theorem leftTorus_mat (e : ι → Fˣ) (x : BruhatPoint ι F) :
    (leftTorus e x).mat = GeneralLinearGroup.diagonal e * x.mat := (rfl)

/-- The monomial part of a point after left multiplication by a diagonal matrix. -/
@[simp]
theorem leftTorus_monomial (e : ι → Fˣ) (x : BruhatPoint ι F) :
    (leftTorus e x).monomial = x.monomial.leftDiag e := (rfl)

/-- The matrix of a point after right multiplication by a diagonal matrix. -/
@[simp]
theorem rightTorus_mat (e : ι → Fˣ) (x : BruhatPoint ι F) :
    (rightTorus e x).mat = x.mat * GeneralLinearGroup.diagonal e := (rfl)

/-- The monomial part of a point after right multiplication by a diagonal matrix. -/
@[simp]
theorem rightTorus_monomial (e : ι → Fˣ) (x : BruhatPoint ι F) :
    (rightTorus e x).monomial = x.monomial.rightDiag e := (rfl)

/-- Left multiplication by a simple Weyl element. -/
def leftWeyl (h : k ⋖ l) (x : BruhatPoint ι F) : BruhatPoint ι F where
  mat := transvectionWeylElement h.lt.ne' * x.mat
  monomial := leftStep k l ((x.exists_eq.choose : Matrix ι ι F) k l) x.monomial
  exists_eq := by
    have hx := x.exists_eq.choose_spec
    obtain ⟨u', hu', h'⟩ := hx.2
    obtain ⟨v, hv, v', hv', hvv, -⟩ := exists_weyl_mul_eq h x.monomial hx.1 hu'
    exact ⟨v, hv, v', hv', by rw [← hvv, ← h']⟩

/-- The matrix of a point after left multiplication by a simple Weyl element. -/
@[simp]
theorem leftWeyl_mat (h : k ⋖ l) (x : BruhatPoint ι F) :
    (leftWeyl h x).mat = transvectionWeylElement h.lt.ne' * x.mat := (rfl)

/-- The monomial part of `leftWeyl h x` can be computed from any factorization of `x`. -/
theorem leftWeyl_monomial (h : k ⋖ l) (x : BruhatPoint ι F) {u u' : GL ι F}
    (hu : u ∈ upperUnitriangularGroup ι F) (hu' : u' ∈ upperUnitriangularGroup ι F)
    (hx : x.mat = u * x.monomial.toGL * u') :
    (leftWeyl h x).monomial = leftStep k l ((u : Matrix ι ι F) k l) x.monomial := by
  have hc := x.exists_eq.choose_spec
  obtain ⟨u₁, hu₁, h₁⟩ := hc.2
  have hdef : (leftWeyl h x).monomial =
      leftStep k l ((x.exists_eq.choose : Matrix ι ι F) k l) x.monomial := rfl
  by_cases hp : x.monomial.perm.symm k < x.monomial.perm.symm l
  · rw [hdef, leftStep_of_lt _ hp, leftStep_of_lt _ hp]
  · rw [hdef, apply_eq_of_mul_toGL_mul_eq_left h hc.1 hu₁ hu hu'
      (lt_of_le_of_ne (not_lt.1 hp) (x.monomial.perm.symm.injective.ne h.lt.ne'))
      (h₁.symm.trans hx)]

/-- Right multiplication by a simple Weyl element. -/
def rightWeyl (h : m ⋖ n) (x : BruhatPoint ι F) : BruhatPoint ι F where
  mat := x.mat * transvectionWeylElement h.lt.ne
  monomial := rightStep m n ((x.exists_eq.choose_spec.2.choose : Matrix ι ι F) m n) x.monomial
  exists_eq := by
    have hx := x.exists_eq.choose_spec
    have h' := hx.2.choose_spec
    obtain ⟨v, hv, v', hv', hvv, -⟩ := exists_mul_weyl_eq h x.monomial hx.1 h'.1
    exact ⟨v, hv, v', hv', by rw [← hvv, ← h'.2]⟩

/-- The matrix of a point after right multiplication by a simple Weyl element. -/
@[simp]
theorem rightWeyl_mat (h : m ⋖ n) (x : BruhatPoint ι F) :
    (rightWeyl h x).mat = x.mat * transvectionWeylElement h.lt.ne := (rfl)

/-- The monomial part of `rightWeyl h x` can be computed from any factorization of `x`. -/
theorem rightWeyl_monomial (h : m ⋖ n) (x : BruhatPoint ι F) {u u' : GL ι F}
    (hu : u ∈ upperUnitriangularGroup ι F) (hu' : u' ∈ upperUnitriangularGroup ι F)
    (hx : x.mat = u * x.monomial.toGL * u') :
    (rightWeyl h x).monomial = rightStep m n ((u' : Matrix ι ι F) m n) x.monomial := by
  have hc := x.exists_eq.choose_spec
  have h₁ := hc.2.choose_spec
  have hdef : (rightWeyl h x).monomial =
      rightStep m n ((hc.2.choose : Matrix ι ι F) m n) x.monomial := rfl
  by_cases hp : x.monomial.perm m < x.monomial.perm n
  · rw [hdef, rightStep_of_lt _ hp, rightStep_of_lt _ hp]
  · rw [hdef, apply_eq_of_mul_toGL_mul_eq_right h hc.1 h₁.1 hu hu'
      (lt_of_le_of_ne (not_lt.1 hp) (x.monomial.perm.injective.ne h.lt.ne')) (h₁.2.symm.trans hx)]

/-- Left and right multiplications by simple Weyl elements commute. -/
theorem leftWeyl_rightWeyl (h : k ⋖ l) (h' : m ⋖ n) (x : BruhatPoint ι F) :
    leftWeyl h (rightWeyl h' x) = rightWeyl h' (leftWeyl h x) := by
  obtain ⟨u, hu, u', hu', hx⟩ := x.exists_eq
  obtain ⟨v, hv, v', hv', hvv, hc⟩ := exists_mul_weyl_eq h' x.monomial hu hu'
  obtain ⟨w, hw, w', hw', hww, hc'⟩ := exists_weyl_mul_eq h x.monomial hu hu'
  have h1 := rightWeyl_monomial h' x hu hu' hx
  have h2 := leftWeyl_monomial h x hu hu' hx
  ext1
  · exact (mul_assoc _ _ _).symm
  · rw [leftWeyl_monomial h (rightWeyl h' x) hv hv' (by rw [h1, ← hvv, ← hx, rightWeyl_mat]), h1,
      rightWeyl_monomial h' (leftWeyl h x) hw hw' (by rw [h2, ← hww, ← hx, leftWeyl_mat]), h2,
      hc k l h, hc' m n h', leftStep_rightStep h h']

variable (ι F) in
/-- A map from the set of points to itself is *right equivariant* if it commutes with translations
and with the right multiplications by upper-unitriangular matrices, diagonal matrices and simple
Weyl elements. -/
structure IsRightEquivariant (e : BruhatPoint ι F → BruhatPoint ι F) : Prop where
  /-- The map commutes with translations. -/
  map_shift (c : SymbolGroup F) (x) : e (shift c x) = shift c (e x)
  /-- The map commutes with right multiplications by unitriangular matrices. -/
  map_unip (w : upperUnitriangularGroup ι F) (x) : e (rightUnip w x) = rightUnip w (e x)
  /-- The map commutes with right multiplications by diagonal matrices. -/
  map_torus (t : ι → Fˣ) (x) : e (rightTorus t x) = rightTorus t (e x)
  /-- The map commutes with right multiplications by simple Weyl elements. -/
  map_weyl {m n : ι} (h : m ⋖ n) (x) : e (rightWeyl h x) = rightWeyl h (e x)

/-- Right multiplication by a simple Weyl element commutes with translations. -/
theorem rightWeyl_shift (h : m ⋖ n) (c : SymbolGroup F) (x : BruhatPoint ι F) :
    rightWeyl h (shift c x) = shift c (rightWeyl h x) := by
  obtain ⟨u, hu, u', hu', hx⟩ := x.exists_eq
  ext1
  · rfl
  · rw [rightWeyl_monomial h (shift c x) hu hu' (by rw [shift_mat, shift_monomial, toGL_shift, hx]),
      shift_monomial, shift_monomial, rightStep_shift, rightWeyl_monomial h x hu hu' hx]

/-- Left multiplication by a simple Weyl element commutes with translations. -/
theorem leftWeyl_shift (h : k ⋖ l) (c : SymbolGroup F) (x : BruhatPoint ι F) :
    leftWeyl h (shift c x) = shift c (leftWeyl h x) := by
  obtain ⟨u, hu, u', hu', hx⟩ := x.exists_eq
  ext1
  · rfl
  · rw [leftWeyl_monomial h (shift c x) hu hu' (by rw [shift_mat, shift_monomial, toGL_shift, hx]),
      shift_monomial, shift_monomial, leftStep_shift, leftWeyl_monomial h x hu hu' hx]

/-- Translations are right equivariant. -/
theorem isRightEquivariant_shift (c : SymbolGroup F) : IsRightEquivariant ι F (shift c) where
  map_shift c' x := by
    ext1
    · rfl
    · simp only [shift_monomial, MonomialLift.shift_shift, add_comm]
  map_unip _ _ := rfl
  map_torus t x := BruhatPoint.ext rfl <| by
    rw [shift_monomial, rightTorus_monomial, rightTorus_monomial, shift_monomial, rightDiag_shift]
  map_weyl h x := (rightWeyl_shift h c x).symm

/-- Left multiplication by an upper-unitriangular matrix is right equivariant. -/
theorem isRightEquivariant_leftUnip (w : upperUnitriangularGroup ι F) :
    IsRightEquivariant ι F (leftUnip w) where
  map_shift _ _ := rfl
  map_unip _ _ := BruhatPoint.ext (mul_assoc _ _ _).symm rfl
  map_torus _ _ := BruhatPoint.ext (mul_assoc _ _ _).symm rfl
  map_weyl h x := by
    obtain ⟨u, hu, u', hu', hx⟩ := x.exists_eq
    refine BruhatPoint.ext (mul_assoc _ _ _).symm ?_
    rw [rightWeyl_monomial h (leftUnip w x) (mul_mem w.property hu) hu' (by
      rw [leftUnip_mat, leftUnip_monomial, hx]; simp only [mul_assoc]),
      leftUnip_monomial, leftUnip_monomial, rightWeyl_monomial h x hu hu' hx]

/-- Left multiplication by a diagonal matrix is right equivariant. -/
theorem isRightEquivariant_leftTorus (t : ι → Fˣ) :
    IsRightEquivariant ι F (leftTorus t) where
  map_shift _ _ := BruhatPoint.ext rfl <| by
    rw [leftTorus_monomial, shift_monomial, shift_monomial, leftTorus_monomial, leftDiag_shift]
  map_unip _ _ := BruhatPoint.ext (mul_assoc _ _ _).symm rfl
  map_torus _ _ := BruhatPoint.ext (mul_assoc _ _ _).symm <| by
    rw [leftTorus_monomial, rightTorus_monomial, rightTorus_monomial, leftTorus_monomial,
      leftDiag_rightDiag]
  map_weyl h x := by
    obtain ⟨u, hu, u', hu', hx⟩ := x.exists_eq
    refine BruhatPoint.ext (mul_assoc _ _ _).symm ?_
    rw [rightWeyl_monomial h (leftTorus t x) (diagonal_mul_mul_inv_mem t hu) hu' (by
      rw [leftTorus_mat, leftTorus_monomial, hx, diagonal_mul_eq]),
      leftTorus_monomial, leftTorus_monomial, rightWeyl_monomial h x hu hu' hx, leftDiag_rightStep]

/-- Left multiplication by a simple Weyl element is right equivariant. -/
theorem isRightEquivariant_leftWeyl (h : k ⋖ l) : IsRightEquivariant ι F (leftWeyl h) where
  map_shift := leftWeyl_shift h
  map_unip w x := by
    obtain ⟨u, hu, u', hu', hx⟩ := x.exists_eq
    refine BruhatPoint.ext (mul_assoc _ _ _).symm ?_
    rw [leftWeyl_monomial h (rightUnip w x) hu (mul_mem hu' w.property) (by
      rw [rightUnip_mat, rightUnip_monomial, hx]; simp only [mul_assoc]),
      rightUnip_monomial, rightUnip_monomial, leftWeyl_monomial h x hu hu' hx]
  map_torus t x := by
    obtain ⟨u, hu, u', hu', hx⟩ := x.exists_eq
    refine BruhatPoint.ext (mul_assoc _ _ _).symm ?_
    rw [leftWeyl_monomial h (rightTorus t x) hu (diagonal_inv_mul_mul_mem t hu') (by
      rw [rightTorus_mat, rightTorus_monomial, hx, mul_diagonal_eq]),
      rightTorus_monomial, rightTorus_monomial, leftWeyl_monomial h x hu hu' hx,
      leftStep_rightDiag h]
  map_weyl h' := leftWeyl_rightWeyl h h'

/-- Two points over the same matrix differ by a translation. -/
theorem exists_shift_eq {x x' : BruhatPoint ι F} (h : x.mat = x'.mat) :
    ∃ c, shift c x = x' := by
  obtain ⟨u, hu, u', hu', hx⟩ := x.exists_eq
  obtain ⟨v, hv, v', hv', hx'⟩ := x'.exists_eq
  obtain ⟨he, hp⟩ := entry_eq_and_perm_eq hu hu' hv hv' (hx.symm.trans (h.trans hx'))
  obtain ⟨c, hc⟩ := MonomialLift.exists_shift_eq he hp
  exact ⟨c, BruhatPoint.ext h hc⟩

/-- Translation by zero is the identity. -/
@[simp]
theorem shift_zero (x : BruhatPoint ι F) : shift 0 x = x :=
  BruhatPoint.ext rfl (MonomialLift.shift_zero x.monomial)

/-- Translations add. -/
theorem shift_shift (c c' : SymbolGroup F) (x : BruhatPoint ι F) :
    shift c (shift c' x) = shift (c + c') x :=
  BruhatPoint.ext rfl (MonomialLift.shift_shift c c' x.monomial)

/-- Distinct elements of the symbol group translate a point to distinct points. -/
theorem shift_left_injective (x : BruhatPoint ι F) :
    Function.Injective fun c ↦ shift c x := fun _ _ h ↦
  MonomialLift.shift_left_injective x.monomial (congrArg monomial h)

private theorem exists_mul_inv_diagonal_mem {b : GL ι F} (hb : b ∈ upperTriangularGroup ι F) :
    ∃ d : ι → Fˣ, b * (GeneralLinearGroup.diagonal d)⁻¹ ∈ upperUnitriangularGroup ι F :=
  ⟨_, (UpperTriangularGroup.mul_inv_diagGL_mem_upperUnitriangularGroup_iff ⟨b, hb⟩ _).2 rfl⟩

/-- There is a point over every invertible matrix, by the Bruhat decomposition. -/
theorem exists_mat_eq {n : ℕ} (g : GL (Fin n) F) : ∃ x : BruhatPoint (Fin n) F, x.mat = g := by
  obtain ⟨p, hp⟩ := exists_mem_doubleCoset_permutationGL g
  obtain ⟨b, hb, b', hb', rfl⟩ := DoubleCoset.mem_doubleCoset.1 hp
  obtain ⟨d, hd⟩ := exists_mul_inv_diagonal_mem hb
  obtain ⟨d', hd'⟩ := exists_mul_inv_diagonal_mem (inv_mem hb')
  obtain ⟨y, hy, hy'⟩ := exists_entry_eq_and_perm_eq (R := F) 1 p
  have h : b * (GeneralLinearGroup.diagonal d)⁻¹ * ((y.leftDiag d).rightDiag d'⁻¹).toGL *
      (b'⁻¹ * (GeneralLinearGroup.diagonal d')⁻¹)⁻¹ = b * permutationGL p * b' := by
    rw [toGL_rightDiag, toGL_leftDiag, toGL_def, hy, hy', map_one, map_inv]
    group
  exact ⟨⟨_, (y.leftDiag d).rightDiag d'⁻¹, _, hd, _, inv_mem hd', rfl⟩, h⟩

/-- A right-equivariant map that lifts left multiplication by an invertible matrix is bijective. -/
theorem IsRightEquivariant.bijective {n : ℕ} {e : BruhatPoint (Fin n) F → BruhatPoint (Fin n) F}
    (he : IsRightEquivariant (Fin n) F e) {g : GL (Fin n) F} (hg : ∀ x, (e x).mat = g * x.mat) :
    Function.Bijective e := by
  constructor
  · intro x x' h
    obtain ⟨c, rfl⟩ := exists_shift_eq (x := x) (x' := x')
      (mul_left_cancel (((hg x).symm.trans (congrArg mat h)).trans (hg x')))
    rw [he.map_shift] at h
    have h0 : shift 0 (e x) = shift c (e x) := by rw [← h, shift_zero]
    rw [← shift_left_injective _ h0, shift_zero]
  · intro x'
    obtain ⟨x, hx⟩ := exists_mat_eq (g⁻¹ * x'.mat)
    obtain ⟨c, hc⟩ := exists_shift_eq (x := e x) (x' := x') (by rw [hg, hx, mul_inv_cancel_left])
    exact ⟨shift c x, by rw [he.map_shift, hc]⟩

end BruhatPoint

open BruhatPoint

/-- The *symbol cover* of `GLₙ(F)`: the group of pairs of a matrix `g` and a right-equivariant
permutation of the set of points that lifts left multiplication by `g`. It is a central extension of
`GLₙ(F)` by the symbol group of `F` (`TauCeti.Matsumoto.SymbolCover.toGL_surjective`,
`TauCeti.Matsumoto.SymbolCover.range_ofSymbolGroup`,
`TauCeti.Matsumoto.SymbolCover.ker_toGL_le_center`). -/
def symbolCover (n : ℕ) (F : Type*) [Field F] :
    Subgroup (GL (Fin n) F × Equiv.Perm (BruhatPoint (Fin n) F)) where
  carrier := {γ | (∀ x, (γ.2 x).mat = γ.1 * x.mat) ∧ IsRightEquivariant (Fin n) F γ.2}
  one_mem' := ⟨fun x ↦ (one_mul x.mat).symm, ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    fun _ _ ↦ rfl⟩⟩
  mul_mem' {γ δ} hγ hδ := by
    refine ⟨fun x ↦ ?_, ⟨fun c x ↦ ?_, fun c x ↦ ?_, fun c x ↦ ?_, fun h x ↦ ?_⟩⟩
    · simp only [Prod.snd_mul, Prod.fst_mul, Equiv.Perm.mul_apply, hγ.1, hδ.1, mul_assoc]
    · simp only [Prod.snd_mul, Equiv.Perm.mul_apply, hδ.2.map_shift, hγ.2.map_shift]
    · simp only [Prod.snd_mul, Equiv.Perm.mul_apply, hδ.2.map_unip, hγ.2.map_unip]
    · simp only [Prod.snd_mul, Equiv.Perm.mul_apply, hδ.2.map_torus, hγ.2.map_torus]
    · simp only [Prod.snd_mul, Equiv.Perm.mul_apply, hδ.2.map_weyl, hγ.2.map_weyl]
  inv_mem' {γ} hγ := by
    refine ⟨fun x ↦ ?_, ⟨fun c x ↦ ?_, fun c x ↦ ?_, fun c x ↦ ?_, fun h x ↦ ?_⟩⟩
    · rw [Prod.fst_inv, eq_inv_mul_iff_mul_eq, ← hγ.1, Prod.snd_inv, Equiv.Perm.inv_def,
        Equiv.apply_symm_apply]
    all_goals rw [Prod.snd_inv, Equiv.Perm.inv_eq_iff_eq]
    · rw [hγ.2.map_shift, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    · rw [hγ.2.map_unip, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    · rw [hγ.2.map_torus, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    · rw [hγ.2.map_weyl, Equiv.Perm.inv_def, Equiv.apply_symm_apply]

namespace SymbolCover

variable {n : ℕ}

/-- Membership in the symbol cover. -/
theorem mem_iff {γ : GL (Fin n) F × Equiv.Perm (BruhatPoint (Fin n) F)} :
    γ ∈ symbolCover n F ↔
      (∀ x, (γ.2 x).mat = γ.1 * x.mat) ∧ IsRightEquivariant (Fin n) F γ.2 := Iff.rfl

/-- The projection from the symbol cover to the general linear group. -/
def toGL (n : ℕ) (F : Type*) [Field F] : symbolCover n F →* GL (Fin n) F :=
  (MonoidHom.fst _ _).comp (symbolCover n F).subtype

/-- The action of the symbol cover on the set of points. -/
def toPerm (n : ℕ) (F : Type*) [Field F] : symbolCover n F →* Equiv.Perm (BruhatPoint (Fin n) F) :=
  (MonoidHom.snd _ _).comp (symbolCover n F).subtype

/-- The action of the symbol cover lifts left multiplication. -/
theorem mat_toPerm (γ : symbolCover n F) (x : BruhatPoint (Fin n) F) :
    (toPerm n F γ x).mat = toGL n F γ * x.mat := γ.property.1 x

/-- The symbol cover acts by right-equivariant maps. -/
theorem isRightEquivariant_toPerm (γ : symbolCover n F) :
    IsRightEquivariant (Fin n) F (toPerm n F γ) := γ.property.2

/-- Two elements of the symbol cover with the same action are equal. -/
@[ext]
theorem ext {γ δ : symbolCover n F} (h : ∀ x, toPerm n F γ x = toPerm n F δ x) : γ = δ := by
  obtain ⟨x, -⟩ := exists_mat_eq (n := n) (F := F) 1
  refine Subtype.ext (Prod.ext ?_ (Equiv.ext h))
  exact mul_right_cancel ((mat_toPerm γ x).symm.trans ((congrArg mat (h x)).trans (mat_toPerm δ x)))

/-- A right-equivariant map that lifts left multiplication by `g` comes from the symbol cover. -/
theorem exists_toGL_eq {e : BruhatPoint (Fin n) F → BruhatPoint (Fin n) F}
    (he : IsRightEquivariant (Fin n) F e) {g : GL (Fin n) F} (hg : ∀ x, (e x).mat = g * x.mat) :
    ∃ γ : symbolCover n F, toGL n F γ = g ∧ ∀ x, toPerm n F γ x = e x :=
  ⟨⟨(g, Equiv.ofBijective e (he.bijective hg)), hg, he⟩, rfl, fun _ ↦ rfl⟩

/-- The homomorphism from the symbol group to the symbol cover, by translations. -/
def ofSymbolGroup (n : ℕ) (F : Type*) [Field F] :
    Multiplicative (SymbolGroup F) →* symbolCover n F where
  toFun c := ⟨(1, ⟨shift c.toAdd, shift (-c.toAdd), fun x ↦ by simp [shift_shift],
    fun x ↦ by simp [shift_shift]⟩), fun x ↦ (one_mul x.mat).symm, isRightEquivariant_shift _⟩
  map_one' := Subtype.ext (Prod.ext rfl (Equiv.ext shift_zero))
  map_mul' c d := Subtype.ext (Prod.ext (one_mul 1).symm
    (Equiv.ext fun x ↦ (shift_shift c.toAdd d.toAdd x).symm))

/-- The symbol group acts by translations. -/
@[simp]
theorem toPerm_ofSymbolGroup (c : Multiplicative (SymbolGroup F)) (x : BruhatPoint (Fin n) F) :
    toPerm n F (ofSymbolGroup n F c) x = shift c.toAdd x := (rfl)

/-- The symbol group maps to the identity matrix. -/
@[simp]
theorem toGL_ofSymbolGroup (c : Multiplicative (SymbolGroup F)) :
    toGL n F (ofSymbolGroup n F c) = 1 := (rfl)

/-- The symbol group embeds in the symbol cover. -/
theorem ofSymbolGroup_injective : Function.Injective (ofSymbolGroup n F) := fun c d h ↦ by
  obtain ⟨x, -⟩ := exists_mat_eq (n := n) (F := F) 1
  exact Multiplicative.toAdd.injective
    (shift_left_injective x (congrArg (fun γ ↦ toPerm n F γ x) h))

/-- The image of the symbol group in the symbol cover is central. -/
theorem ofSymbolGroup_mem_center (c : Multiplicative (SymbolGroup F)) :
    ofSymbolGroup n F c ∈ Subgroup.center (symbolCover n F) :=
  Subgroup.mem_center_iff.2 fun γ ↦ ext fun x ↦ by
    simp only [map_mul, Equiv.Perm.mul_apply, toPerm_ofSymbolGroup,
      (isRightEquivariant_toPerm γ).map_shift]

/-- **The kernel of the symbol cover is the symbol group.** -/
theorem range_ofSymbolGroup : (ofSymbolGroup n F).range = (toGL n F).ker := by
  refine le_antisymm ?_ fun γ hγ ↦ ?_
  · rintro _ ⟨c, rfl⟩
    exact toGL_ofSymbolGroup c
  have hmat (x) : x.mat = (toPerm n F γ x).mat := by
    rw [mat_toPerm, MonoidHom.mem_ker.1 hγ, one_mul]
  choose φ hφ using fun x ↦ exists_shift_eq (hmat x)
  have hγ' := isRightEquivariant_toPerm γ
  -- `φ` is unchanged by every operation commuting with the shifts and with `γ`
  have key (f : BruhatPoint (Fin n) F → BruhatPoint (Fin n) F)
      (hf : ∀ c x, f (shift c x) = shift c (f x))
      (hf' : ∀ x, toPerm n F γ (f x) = f (toPerm n F γ x)) (x) : φ (f x) = φ x :=
    shift_left_injective (f x) (by dsimp only; rw [hφ, hf', ← hφ x, hf])
  have hφ_shift (c x) : φ (shift c x) = φ x :=
    key (shift c) (isRightEquivariant_shift c).map_shift (hγ'.map_shift c) x
  have hφ_mat {x x' : BruhatPoint (Fin n) F} (h : x.mat = x'.mat) : φ x = φ x' := by
    obtain ⟨c, rfl⟩ := exists_shift_eq h
    exact (hφ_shift c x).symm
  let H : Subgroup (GL (Fin n) F) :=
    { carrier := {g | ∀ x x', x'.mat = x.mat * g → φ x' = φ x}
      one_mem' := fun x x' h ↦ hφ_mat (by rw [h, mul_one])
      mul_mem' := fun {g g'} hg hg' x x' h ↦ by
        obtain ⟨x₁, hx₁⟩ := exists_mat_eq (x.mat * g)
        rw [hg' x₁ x' (by rw [h, hx₁, mul_assoc]), hg x x₁ hx₁]
      inv_mem' := fun {g} hg x x' h ↦ (hg x' x (by rw [h, inv_mul_cancel_right])).symm }
  have hH : H = ⊤ := by
    refine eq_top_of_upperUnitriangularGroup_le H (fun w hw x x' h ↦ ?_) (fun t x x' h ↦ ?_)
      (fun hkl x x' h ↦ ?_)
    · rw [hφ_mat (x' := rightUnip ⟨w, hw⟩ x) h]
      exact key _ (fun _ _ ↦ rfl) (hγ'.map_unip _) x
    · rw [hφ_mat (x' := rightTorus t x) h]
      exact key _ (fun c x ↦ ((isRightEquivariant_shift c).map_torus t x).symm) (hγ'.map_torus _) x
    · rw [hφ_mat (x' := rightWeyl hkl x) h]
      exact key _ (rightWeyl_shift hkl) (hγ'.map_weyl _) x
  obtain ⟨x₀, -⟩ := exists_mat_eq (n := n) (F := F) 1
  refine ⟨Multiplicative.ofAdd (φ x₀), ext fun x ↦ ?_⟩
  have hx : x₀.mat⁻¹ * x.mat ∈ H := hH ▸ Subgroup.mem_top _
  rw [toPerm_ofSymbolGroup, toAdd_ofAdd, ← hx x₀ x (mul_inv_cancel_left _ _).symm, hφ]

/-- The symbol cover is a central extension. -/
theorem ker_toGL_le_center : (toGL n F).ker ≤ Subgroup.center (symbolCover n F) := by
  rw [← range_ofSymbolGroup]
  rintro _ ⟨c, rfl⟩
  exact ofSymbolGroup_mem_center c

/-- The projection from the symbol cover to the general linear group is surjective. -/
theorem toGL_surjective : Function.Surjective (toGL n F) := by
  rw [← MonoidHom.range_eq_top]
  refine eq_top_of_upperUnitriangularGroup_le _ (fun w hw ↦ ?_) (fun t ↦ ?_) (fun hkl ↦ ?_)
  · obtain ⟨γ, hγ, -⟩ := exists_toGL_eq (isRightEquivariant_leftUnip ⟨w, hw⟩)
      (leftUnip_mat (ι := Fin n) (F := F) ⟨w, hw⟩)
    exact ⟨γ, hγ⟩
  · obtain ⟨γ, hγ, -⟩ := exists_toGL_eq (isRightEquivariant_leftTorus t) (leftTorus_mat t)
    exact ⟨γ, hγ⟩
  · obtain ⟨γ, hγ, -⟩ := exists_toGL_eq (isRightEquivariant_leftWeyl (F := F) hkl)
      (leftWeyl_mat hkl)
    rw [← inv_mem_iff, transvectionWeylElement_inv]
    exact ⟨γ, hγ⟩

/-- The commutator of any lifts of two diagonal matrices is the antisymmetrization of the diagonal
cocycle. -/
theorem commutatorElement_eq {e f : Fin n → Fˣ} {γ δ : symbolCover n F}
    (hγ : toGL n F γ = GeneralLinearGroup.diagonal e)
    (hδ : toGL n F δ = GeneralLinearGroup.diagonal f) :
    ⁅γ, δ⁆ = ofSymbolGroup n F (Multiplicative.ofAdd (cocycle e f - cocycle f e)) := by
  obtain ⟨γ', hγ', hγx⟩ := exists_toGL_eq (isRightEquivariant_leftTorus e) (leftTorus_mat e)
  obtain ⟨δ', hδ', hδx⟩ := exists_toGL_eq (isRightEquivariant_leftTorus f) (leftTorus_mat f)
  -- Commutators depend only on the images in `GLₙ(F)`, so the explicit lifts may be used.
  rw [MonoidHom.commutatorElement_eq_of_ker_le_center ker_toGL_le_center (hγ.trans hγ'.symm)
    (hδ.trans hδ'.symm), commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul,
    mul_assoc]
  have hT (e f : Fin n → Fˣ) (x : BruhatPoint (Fin n) F) :
      leftTorus e (leftTorus f x) = shift (cocycle e f) (leftTorus (e * f) x) :=
    BruhatPoint.ext (by simp [mul_assoc]) (MonomialLift.leftDiag_leftDiag e f x.monomial)
  refine ext fun x ↦ ?_
  simp only [map_mul, Equiv.Perm.mul_apply, toPerm_ofSymbolGroup, hγx, hδx, toAdd_ofAdd, hT,
    shift_shift, mul_comm f e, sub_add_cancel]

end SymbolCover

end TauCeti.Matsumoto
