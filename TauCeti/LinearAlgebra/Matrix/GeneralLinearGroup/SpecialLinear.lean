/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.NoncommCoprod
import TauCeti.FieldTheory.IsAlgClosed.Units
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Conj.Act
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Projective

/-!
# Scalar multiples of determinant-one matrices and `SL` versus `GL` conjugacy

Over an algebraically closed field, every invertible matrix is a determinant-one matrix
times a scalar matrix. Consequently, a subspace stable under the special linear group
and scalar matrices is stable under the general linear group.

The factorization uses Mathlib's `ProjectiveSpecialLinearGroup.toPGL_surj_of_roots`
when units have roots of degree the matrix size, as they do over algebraically closed fields
(`TauCeti.IsAlgClosed.unitsIsRootableByNat`).
The empty matrix index is included.

The file also compares conjugacy of matrices under the two groups. By
`Matrix.GeneralLinearGroup.toConjAct_smul_mem_orbit_specialLinearGroup_iff`, a `GL(n, K)`-conjugate
of `X` is an `SL(n, K)`-conjugate exactly when the determinant of the conjugator is corrected by an
invertible matrix in the centralizer of `X`. Scalar matrices commute with everything, so they
supply this correction whenever the determinant of the conjugator is the determinant of a scalar
matrix: when every unit has a root of degree the matrix size, and, through the factorization above,
over an algebraically closed field. In both cases the conjugation orbits of `SL(n, K)` and
`GL(n, K)` on `Matrix n n K` agree; over an algebraically closed field this holds for every index
type, including the empty and the one-element ones.

## Main results

* `Matrix.GeneralLinearGroup.exists_toGL_mul_scalar_eq_of_roots` and
  `Matrix.GeneralLinearGroup.exists_toGL_mul_scalar_eq`: when, in positive rank, units have roots
  of degree the matrix size, and over an algebraically closed field, an invertible matrix is a
  determinant-one matrix times a scalar matrix.
* `Matrix.GeneralLinearGroup.finite_center_inf_ker_det`: over a ring without zero divisors, only
  finitely many central elements of the general linear group have determinant one.
* `Matrix.GeneralLinearGroup.orbit_conjAct_specialLinearGroup_eq_of_roots` and
  `Matrix.GeneralLinearGroup.orbit_conjAct_specialLinearGroup_eq`: when units have roots of degree
  the matrix size, and over an algebraically closed field, the `SL(n, K)`- and
  `GL(n, K)`-conjugacy classes of a matrix agree.
* `Matrix.SpecialLinearGroup.isConj_toGL_iff`: over an algebraically closed field, conjugacy of
  two elements of `SL(n)` in `GL(n)` is equivalent to conjugacy in `SL(n)`.
* `Matrix.ProjectiveSpecialLinearGroup.bijective_toPGL_subgroupComap_of_roots`: when units have
  roots of degree the matrix size, the inclusion `PSL(n, K) → PGL(n, K)` identifies the preimage
  of a subgroup of `PGL(n, K)` with that subgroup.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {ι K : Type*} [Fintype ι] [DecidableEq ι]

section ScalarCover

variable (ι K) [CommRing K]

/-- Multiplication `(g, z) ↦ g · z` from the special linear group times the units to the
general linear group. Over the complex numbers in positive rank this is the covering
of dual groups associated to the quotient of GLₙ by μₙ. -/
def scalarCover : SpecialLinearGroup ι K × Kˣ →* GL ι K :=
  SpecialLinearGroup.toGL.noncommCoprod (scalar ι) fun _ z ↦ (scalar_commute z _).symm

@[simp]
theorem scalarCover_apply (x : SpecialLinearGroup ι K × Kˣ) :
    scalarCover ι K x = SpecialLinearGroup.toGL x.1 * scalar ι x.2 := by rfl

/-- Pulling back a subgroup containing the centre separates off the scalar factor. -/
theorem comap_scalarCover {H : Subgroup (GL ι K)} (hH : Subgroup.center _ ≤ H) :
    H.comap (scalarCover ι K) = (H.comap SpecialLinearGroup.toGL).prod ⊤ := by
  ext x
  rw [Subgroup.mem_comap, scalarCover_apply,
    H.mul_mem_cancel_right (hH (TauCeti.scalar_mem_center x.2)), Subgroup.mem_prod,
    Subgroup.mem_comap]
  simp

/-- The inverse image of the centre consists of central determinant-one matrices
paired with arbitrary units. -/
theorem comap_center_scalarCover :
    (Subgroup.center _).comap (scalarCover ι K) =
      (Subgroup.center (SpecialLinearGroup ι K)).prod (⊤ : Subgroup Kˣ) := by
  rw [comap_scalarCover ι K le_rfl]
  congr 1
  ext g
  exact SpecialLinearGroup.toGL_mem_center_iff g

end ScalarCover

/-- If every unit has a root of degree equal to the matrix size, an invertible matrix
is a determinant-one matrix times a scalar matrix. In rank zero no roots are needed. -/
theorem exists_toGL_mul_scalar_eq_of_roots [CommRing K] (g : GL ι K)
    (hK : Nonempty ι → ∀ r : Kˣ, ∃ z : Kˣ, z ^ Fintype.card ι = r) :
    ∃ (s : SpecialLinearGroup ι K) (z : Kˣ),
      SpecialLinearGroup.toGL s * scalar ι z = g := by
  cases isEmpty_or_nonempty ι with
  | inl _ => exact ⟨1, 1, Subsingleton.elim _ _⟩
  | inr h =>
    obtain ⟨s, hs⟩ :=
      ProjectiveSpecialLinearGroup.toPGL_surj_of_roots (hK h) (ProjGenLinGroup.mk g)
    induction s using QuotientGroup.induction_on with
    | H s =>
      obtain ⟨z, hz⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp hs
      exact ⟨s, z, hz⟩

/-- A scalar matrix with the determinant of `g` corrects `g` to a determinant-one conjugator. -/
private theorem toConjAct_smul_mem_orbit_specialLinearGroup_of_det_scalar [CommRing K]
    (g : GL ι K) (z : Kˣ) (hz : det (scalar ι z) = det g) (X : Matrix ι ι K) :
    ConjAct.toConjAct g • X ∈ MulAction.orbit (ConjAct (SpecialLinearGroup ι K)) X := by
  refine toConjAct_smul_mem_orbit_specialLinearGroup_iff.mpr ⟨scalar ι z, ?_, hz⟩
  rw [coe_scalar]
  exact Matrix.scalar_commute _ (Commute.all _) X

/-- If every unit has a root of degree equal to the matrix size, the conjugation orbit of a square
matrix under `SL(n, K)` is its conjugation orbit under `GL(n, K)`: a scalar matrix with the
determinant of the conjugator corrects it. -/
theorem orbit_conjAct_specialLinearGroup_eq_of_roots [CommRing K]
    (hK : ∀ r : Kˣ, ∃ z : Kˣ, z ^ Fintype.card ι = r) (X : Matrix ι ι K) :
    MulAction.orbit (ConjAct (SpecialLinearGroup ι K)) X =
      MulAction.orbit (ConjAct (GL ι K)) X := by
  refine (orbit_conjAct_specialLinearGroup_subset X).antisymm ?_
  rintro _ ⟨g, rfl⟩
  obtain ⟨z, hz⟩ := hK (det (ConjAct.ofConjAct g))
  rw [← ConjAct.toConjAct_ofConjAct g]
  exact toConjAct_smul_mem_orbit_specialLinearGroup_of_det_scalar _ z (by rw [det_scalar, hz]) X

/-- Over a commutative ring without zero divisors, only finitely many central elements of the
general linear group have determinant one. They are the images of the central elements of the
special linear group. -/
instance finite_center_inf_ker_det [CommRing K] [NoZeroDivisors K] :
    Finite ↥(Subgroup.center (GL ι K) ⊓ det.ker) := by
  refine Set.finite_coe_iff.mpr <| ((Set.finite_coe_iff.mp (SpecialLinearGroup.finite_center
    (R := K) (n := ι))).image SpecialLinearGroup.toGL).subset fun g ⟨hg, hdet⟩ ↦ ?_
  obtain ⟨s, rfl⟩ := SpecialLinearGroup.range_toGL_eq_ker_det.ge hdet
  exact ⟨s, (SpecialLinearGroup.toGL_mem_center_iff s).mp hg, rfl⟩

variable [Field K] [IsAlgClosed K]

/-- Over an algebraically closed field, an invertible matrix is a determinant-one
matrix times a scalar matrix. This also holds for the empty matrix index. -/
theorem exists_toGL_mul_scalar_eq (g : GL ι K) :
    ∃ (s : SpecialLinearGroup ι K) (z : Kˣ),
      SpecialLinearGroup.toGL s * scalar ι z = g :=
  g.exists_toGL_mul_scalar_eq_of_roots
    fun _ ↦ IsRootableBy.surjective_pow Kˣ ℕ Fintype.card_ne_zero

/-- **`SL` and `GL` conjugacy agree over an algebraically closed field.** The conjugation orbit of
a square matrix under `SL(n, K)` is its conjugation orbit under `GL(n, K)`: a conjugator `g` is a
determinant-one matrix times a scalar matrix, and the scalar matrix commutes with everything.
This includes the empty and the one-element index types. -/
theorem orbit_conjAct_specialLinearGroup_eq (X : Matrix ι ι K) :
    MulAction.orbit (ConjAct (SpecialLinearGroup ι K)) X =
      MulAction.orbit (ConjAct (GL ι K)) X := by
  refine (orbit_conjAct_specialLinearGroup_subset X).antisymm ?_
  rintro _ ⟨g, rfl⟩
  obtain ⟨s, z, hsz⟩ := exists_toGL_mul_scalar_eq (ConjAct.ofConjAct g)
  rw [← ConjAct.toConjAct_ofConjAct g]
  exact toConjAct_smul_mem_orbit_specialLinearGroup_of_det_scalar _ z
    (by rw [← hsz, map_mul, SpecialLinearGroup.coeToGL_det, one_mul]) X

end Matrix.GeneralLinearGroup

namespace Matrix.SpecialLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Over an algebraically closed field, two elements of `SL(n, K)` are conjugate in `GL(n, K)`
exactly when they are conjugate in `SL(n, K)`. -/
theorem isConj_toGL_iff {K : Type*} [Field K] [IsAlgClosed K] {γ δ : SpecialLinearGroup n K} :
    IsConj (toGL γ) (toGL δ) ↔ IsConj γ δ := by
  refine ⟨fun h ↦ ?_, toGL.map_isConj⟩
  obtain ⟨g, hg⟩ := isConj_iff.1 h
  have horbit : (δ : Matrix n n K) ∈
      MulAction.orbit (ConjAct (GL n K)) (γ : Matrix n n K) := by
    refine MulAction.mem_orbit_iff.2 ⟨ConjAct.toConjAct g, ?_⟩
    simpa only [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, Units.val_mul,
      coe_GL_coe_matrix] using congrArg Units.val hg
  rw [← GeneralLinearGroup.orbit_conjAct_specialLinearGroup_eq] at horbit
  obtain ⟨s, hs⟩ := MulAction.mem_orbit_iff.1 horbit
  refine isConj_iff.2 ⟨ConjAct.ofConjAct s, Subtype.ext ?_⟩
  simpa only [ConjAct.specialLinearGroup_smul_def, coe_mul] using hs

end Matrix.SpecialLinearGroup

namespace Matrix.ProjectiveSpecialLinearGroup

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]

/-- If every unit has a root of degree equal to the matrix size, the inclusion
`PSL(n, K) → PGL(n, K)` identifies the preimage of a subgroup of `PGL(n, K)` with that subgroup. -/
theorem bijective_toPGL_subgroupComap_of_roots
    (hK : ∀ r : Kˣ, ∃ z : Kˣ, z ^ Fintype.card ι = r) (H : Subgroup (ProjGenLinGroup ι K)) :
    Function.Bijective ((toPGL (n := ι) (R := K)).subgroupComap H) :=
  ⟨MonoidHom.subgroupComap_injective _ _ toPGL_injective,
    MonoidHom.subgroupComap_surjective _ _ (toPGL_surj_of_roots hK)⟩

end Matrix.ProjectiveSpecialLinearGroup
