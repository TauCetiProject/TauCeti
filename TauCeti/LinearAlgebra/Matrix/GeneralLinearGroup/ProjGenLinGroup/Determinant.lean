/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.GroupExtension.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.IsSquare

/-!
# The determinant obstruction to lifting a projective matrix to SL

The determinant of a projective matrix is well defined modulo nth powers of units, where n
is the matrix size. Its kernel is precisely the image of SL, which is also the image of PSL
(`Matrix.ProjectiveSpecialLinearGroup.range_toPGL`). For nonempty matrices the resulting
map is surjective, and identifies the quotient of PGL by that image with units modulo nth powers.
All these statements hold over a commutative ring, for the pointwise quotient defining PGL.

When the determinant realizes the abelianization of GL, its class realizes that of PGL.
For a finite cyclic unit group the index is the gcd of its order and the degree.
Over a finite field of order q the image of PSL has index gcd(q − 1, n) for positive n.
Thus every projective matrix lifts exactly when q − 1 and n are coprime.

In size two this detects the distinction between the full adjoint torus and the image of the
simply connected torus: the class of diag(a,1) lifts to SL exactly when a is a square unit.
In particular diag(2,1) over the rationals does not lift. Thus a group-scheme central quotient
need not be a surjection on rational points.

The construction uses Mathlib's `Matrix.ProjGenLinGroup.lift`, the scalar criterion
`Matrix.ProjGenLinGroup.mk_eq_mk_iff`, and the first isomorphism theorem.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 3, Lemma 28(c) and
  Corollary 5 to Theorem 4′.
* J. C. Jantzen, *Representations of Algebraic Groups*, II.1.
-/

public section

open scoped MatrixGroups

namespace Matrix.ProjGenLinGroup

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- A projective matrix has a determinant-one representative exactly when its determinant
is an nth power of a unit. -/
theorem mk_mem_range_toPGL_iff {g : GL n R} :
    mk g ∈ (SpecialLinearGroup.toPGL (n := n) (R := R)).range ↔
      ∃ u : Rˣ, u ^ Fintype.card n = g.det := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨u, hu⟩ := mk_eq_mk_iff.mp hs
    exact ⟨u, by simpa using congrArg GeneralLinearGroup.det hu⟩
  · rintro ⟨u, hu⟩
    have hd : (g * GeneralLinearGroup.scalar n u⁻¹).det = 1 := by
      simp [hu, map_mul, GeneralLinearGroup.det_scalar]
    obtain ⟨s, hs⟩ := SpecialLinearGroup.range_toGL_eq_ker_det.ge hd
    refine ⟨s, ?_⟩
    exact mk_eq_mk_iff.mpr ⟨u, by simp [hs, mul_assoc]⟩

/-- The determinant of a projective matrix, taken modulo nth powers of units. -/
def detClass : PGL(n, R) →* Rˣ ⧸ (powMonoidHom (α := Rˣ) (Fintype.card n)).range :=
  lift ((QuotientGroup.mk' _).comp GeneralLinearGroup.det) (by
    ext u
    simp only [MonoidHom.comp_apply, GeneralLinearGroup.det_scalar,
      QuotientGroup.mk'_apply, one_apply]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨u, rfl⟩)

/-- On a matrix representative, the determinant class is the class of its determinant. -/
@[simp]
theorem detClass_mk {g : GL n R} :
    detClass (mk g) = QuotientGroup.mk g.det :=
  (rfl)

/-- The kernel of the determinant class consists exactly of the projective matrices which
lift to SL. -/
theorem ker_detClass :
    (detClass (n := n) (R := R)).ker = (SpecialLinearGroup.toPGL (n := n) (R := R)).range := by
  ext x
  induction x using induction_on with
  | mk g =>
    rw [MonoidHom.mem_ker, detClass_mk, QuotientGroup.eq_one_iff, mk_mem_range_toPGL_iff]
    simp only [MonoidHom.mem_range, powMonoidHom_apply]

/-- The image of SL is a normal subgroup of the pointwise projective general linear group. -/
instance normal_range_toPGL :
    (SpecialLinearGroup.toPGL (n := n) (R := R)).range.Normal := by
  rw [← ker_detClass]
  infer_instance

/-- Surjectivity of the determinant descends to projective determinant classes. -/
theorem detClass_surjective_of_det_surjective
    (h : Function.Surjective (GeneralLinearGroup.det (n := n) (R := R))) :
    Function.Surjective (detClass (n := n) (R := R)) := by
  intro x
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨g, rfl⟩ := h u
  exact ⟨mk g, detClass_mk⟩

/-- Every unit class is the determinant class of a projective matrix of nonzero size. -/
theorem detClass_surjective [Nonempty n] :
    Function.Surjective (detClass (n := n) (R := R)) :=
  detClass_surjective_of_det_surjective GeneralLinearGroup.det_surjective

/-- The projective determinant realizes the abelianization of `PGL` whenever the
determinant realizes that of `GL`. -/
theorem isAbelianization_detClass
    (h : Group.IsAbelianization (GeneralLinearGroup.det (n := n) (R := R))) :
    Group.IsAbelianization (detClass (n := n) (R := R)) := by
  refine ⟨detClass_surjective_of_det_surjective h.surjective, ?_⟩
  rw [ker_detClass, SpecialLinearGroup.toPGL, MonoidHom.range_comp,
    SpecialLinearGroup.range_toGL_eq_ker_det, h.ker_eq,
    map_commutator_of_surjective mk_surjective]

/-- The pointwise cokernel of SL → PGL is the group of units modulo nth powers. -/
noncomputable def quotientRangeToPGLEquiv [Nonempty n] :
    PGL(n, R) ⧸ (SpecialLinearGroup.toPGL (n := n) (R := R)).range ≃*
      Rˣ ⧸ (powMonoidHom (α := Rˣ) (Fintype.card n)).range :=
  (QuotientGroup.quotientMulEquivOfEq ker_detClass.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective detClass detClass_surjective)

/-- The cokernel comparison sends the class represented by g to its determinant class. -/
@[simp]
theorem quotientRangeToPGLEquiv_mk [Nonempty n] (g : PGL(n, R)) :
    quotientRangeToPGLEquiv (QuotientGroup.mk g) = detClass g :=
  (rfl)

/-- In size two, the normalized diagonal torus element diag(a,1) lifts to SL exactly when a
is a square in the unit group. -/
theorem mk_diagGL_mem_range_toPGL_iff {a : Rˣ} :
    mk (Matrix.GeneralLinearGroup.diagonal ![a, 1]) ∈ (SpecialLinearGroup.toPGL (n := Fin 2)
        (R := R)).range ↔
      IsSquare a := by
  rw [mk_mem_range_toPGL_iff]
  simp [isSquare_iff_exists_sq, eq_comm]

/-- The rational projective matrix diag(2,1) is not the image of any determinant-one matrix. -/
theorem mk_diagGL_two_notMem_range_toPGL :
    mk (Matrix.GeneralLinearGroup.diagonal ![Units.mk0 (2 : ℚ) (by norm_num), 1]) ∉
      (SpecialLinearGroup.toPGL (n := Fin 2) (R := ℚ)).range := by
  rw [mk_diagGL_mem_range_toPGL_iff]
  rintro ⟨u, hu⟩
  have hs : IsSquare (2 : ℚ) := ⟨(u : ℚ), congrArg Units.val hu⟩
  norm_num at hs

end Matrix.ProjGenLinGroup

namespace Matrix.ProjectiveSpecialLinearGroup

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- The image of `PSL` in `PGL` is the image of `SL`: the quotient map `SL → PSL` is onto. -/
theorem range_toPGL :
    (toPGL (n := n) (R := R)).range = (SpecialLinearGroup.toPGL (n := n) (R := R)).range := by
  have h : toPGL.comp (QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup n R))) =
      SpecialLinearGroup.toPGL :=
    MonoidHom.ext toPGL_mk
  rw [← h, MonoidHom.range_comp, QuotientGroup.range_mk', Subgroup.map_top]

/-- The image of `PSL` is a normal subgroup of `PGL`. -/
instance normal_range_toPGL : (toPGL (n := n) (R := R)).range.Normal := by
  rw [range_toPGL]
  infer_instance

open Subgroup

/-- For a finite cyclic unit group, the index of the image of `PSL` in `PGL` is the
greatest common divisor of the order of the unit group and the degree. -/
theorem index_range_toPGL_eq_gcd [Nonempty n] [Finite Rˣ] [IsCyclic Rˣ] :
    (toPGL (n := n) (R := R)).range.index = (Nat.card Rˣ).gcd (Fintype.card n) := by
  rw [range_toPGL, index_eq_card, Nat.card_congr ProjGenLinGroup.quotientRangeToPGLEquiv.toEquiv,
    ← index_eq_card, IsCyclic.index_powMonoidHom_range]

/-- For a finite cyclic unit group, every projective matrix lifts to `SL` exactly when
the degree is coprime to the order of the unit group. -/
theorem toPGL_surjective_iff_coprime [Nonempty n] [Finite Rˣ] [IsCyclic Rˣ] :
    Function.Surjective (toPGL (n := n) (R := R)) ↔ (Nat.card Rˣ).Coprime (Fintype.card n) := by
  rw [← MonoidHom.range_eq_top, ← index_eq_one, index_range_toPGL_eq_gcd,
    Nat.coprime_iff_gcd_eq_one]

variable {F : Type*} [Field F]

/-- Over a finite field, every projective matrix of degree two lifts to `SL₂` exactly
when the field has even order. -/
theorem toPGL_surjective_fin_two_iff [Finite F] :
    Function.Surjective (toPGL (n := Fin 2) (R := F)) ↔ Even (Nat.card F) := by
  rw [toPGL_surjective_iff_coprime, Nat.card_units, Fintype.card_fin, Nat.coprime_two_right,
    Nat.odd_iff, Nat.even_iff]
  have := Nat.card_pos (α := F)
  omega

end Matrix.ProjectiveSpecialLinearGroup

namespace Matrix.ProjGenLinGroup

open ProjectiveSpecialLinearGroup

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [Nonempty n]

/-- The determinant exact sequence with kernel PSL and quotient the units modulo nth powers. -/
def detExtension : GroupExtension (ProjectiveSpecialLinearGroup n R) PGL(n, R)
    (Rˣ ⧸ (powMonoidHom (α := Rˣ) (Fintype.card n)).range) where
  inl := toPGL
  rightHom := detClass
  inl_injective := toPGL_injective
  range_inl_eq_ker_rightHom := range_toPGL.trans ker_detClass.symm
  rightHom_surjective := detClass_surjective

/-- The kernel inclusion of the determinant extension is the natural map from PSL. -/
@[simp]
theorem detExtension_inl : (detExtension (n := n) (R := R)).inl = toPGL := by rfl

/-- The quotient map of the determinant extension is the determinant class. -/
@[simp]
theorem detExtension_rightHom : (detExtension (n := n) (R := R)).rightHom = detClass := by rfl

end Matrix.ProjGenLinGroup
