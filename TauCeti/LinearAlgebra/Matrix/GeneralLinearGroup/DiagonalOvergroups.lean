/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.NoncommCoprod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import TauCeti.GroupTheory.Goursat.Diagonal
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Det.Ratio
import TauCeti.FieldTheory.IsAlgClosed.Units
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SpecialLinear
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unique

/-!
# Subgroups of `GL × GL` between the diagonal and the whole group

Let `R` be a commutative ring and `ι` a finite index type. The product `GL ι R × GL ι R` has the
following subgroups that contain the diagonal `{(g, g)}`:

* the *scalar-diagonal* subgroup of the pairs `(u g, g)`, for a scalar matrix `u`;
* the *determinant-equal* subgroup of the pairs `(g, h)` with `det g = det h`.

This file constructs them together with the maps that define them, and compares them. Under the
correspondence of `Subgroup.diagonalOrderIsoNormal`, which sends a subgroup `H` that contains the
diagonal to the normal subgroup `{a | (a, 1) ∈ H}`, the diagonal, the scalar-diagonal subgroup and
the determinant-equal subgroup correspond to the trivial subgroup, to the center and to the special
linear group. The diagonal is normal in the scalar-diagonal subgroup, which is its normalizer.

For at most one index, the determinant-equal subgroup is the diagonal and the scalar-diagonal
subgroup is the whole group. For at least two indices over a domain with infinitely many units,
neither of the two subgroups contains the other. They generate the whole group when every unit of
`R` has a root of degree the matrix size, for instance over an algebraically closed field.

The diagonal and its elementary properties only need a semiring, and the scalar-diagonal subgroup a
commutative semiring. Determinants and the description of the center need a commutative ring.

## Main definitions

* `TauCeti.DiagonalOvergroups.diagonalMap` and `TauCeti.DiagonalOvergroups.diagonal`: the
  homomorphism `g ↦ (g, g)` and its image.
* `TauCeti.DiagonalOvergroups.determinantRatio` and `TauCeti.DiagonalOvergroups.determinantEqual`:
  the character `(g, h) ↦ det g / det h` and its kernel.
* `TauCeti.DiagonalOvergroups.scalarDiagonalMap` and `TauCeti.DiagonalOvergroups.scalarDiagonal`:
  the homomorphism `(g, u) ↦ (u g, g)` and its image.
* `TauCeti.DiagonalOvergroups.quotientDeterminantEqualEquiv`: in positive rank, the quotient by the
  determinant-equal subgroup is `Rˣ`.
* `TauCeti.DiagonalOvergroups.scalarDiagonalEquiv`: in positive rank, the scalar-diagonal subgroup
  is `GL × Rˣ`.
* `TauCeti.DiagonalOvergroups.scalarDiagonalQuotientEquiv`: in positive rank, the quotient of the
  scalar-diagonal subgroup by the diagonal is `Rˣ`.

## Main results

* `TauCeti.DiagonalOvergroups.goursatFst_diagonal`,
  `TauCeti.DiagonalOvergroups.goursatFst_scalarDiagonal` and
  `TauCeti.DiagonalOvergroups.goursatFst_determinantEqual`: the corresponding normal subgroups.
* `TauCeti.DiagonalOvergroups.normalizer_diagonal`: the normalizer of the diagonal is the
  scalar-diagonal subgroup.
* `TauCeti.DiagonalOvergroups.not_normal_diagonal`: in rank at least two over a nontrivial ring, the
  diagonal is not normal in the whole group.
* `TauCeti.DiagonalOvergroups.scalarDiagonal_inf_determinantEqual`: the intersection of the two
  subgroups consists of the pairs `(u g, g)` where `u ^ Fintype.card ι = 1`.
* `TauCeti.DiagonalOvergroups.scalarDiagonal_sup_determinantEqual_of_roots` and
  `TauCeti.DiagonalOvergroups.scalarDiagonal_sup_determinantEqual`: when every unit has a root of
  degree the matrix size, and over an algebraically closed field, the two subgroups generate the
  whole group.
* `TauCeti.DiagonalOvergroups.not_scalarDiagonal_le_determinantEqual` and
  `TauCeti.DiagonalOvergroups.not_determinantEqual_le_scalarDiagonal`: the two subgroups are
  incomparable in rank at least two over a domain with infinitely many units.
-/

public section

open Matrix

namespace TauCeti.DiagonalOvergroups

variable (ι R : Type*) [Fintype ι] [DecidableEq ι]

/-! ### The diagonal -/

section Semiring

variable [Semiring R]

/-- The diagonal homomorphism `g ↦ (g, g)`. -/
abbrev diagonalMap : GL ι R →* GL ι R × GL ι R :=
  (MonoidHom.id _).prod (MonoidHom.id _)

/-- The diagonal subgroup of `GL ι R × GL ι R`, the graph of the identity. -/
def diagonal : Subgroup (GL ι R × GL ι R) :=
  (MonoidHom.id _).graph

variable {ι R} in
@[simp]
theorem mem_diagonal_iff {p : GL ι R × GL ι R} : p ∈ diagonal ι R ↔ p.1 = p.2 :=
  MonoidHom.mem_graph

/-- The diagonal subgroup is the image of the diagonal homomorphism. -/
@[simp]
theorem range_diagonalMap : (diagonalMap ι R).range = diagonal ι R :=
  ((MonoidHom.id _).graph_eq_range_prod).symm

/-- The normal subgroup `{a | (a, 1) ∈ diagonal}` is trivial. -/
@[simp]
theorem goursatFst_diagonal : (diagonal ι R).goursatFst = ⊥ := by
  ext a
  simp

end Semiring

/-! ### Pairs with equal determinant -/

section CommRing

variable [CommRing R]

/-- The determinant ratio `(g, h) ↦ det g / det h`, the character `Matrix.detRatio` for two matrices
of the same size and no reduction of the coefficients. -/
def determinantRatio : GL ι R × GL ι R →* Rˣ :=
  detRatio (RingHom.id R)

variable {ι R} in
@[simp]
theorem determinantRatio_apply (p : GL ι R × GL ι R) :
    determinantRatio ι R p = GeneralLinearGroup.det p.1 / GeneralLinearGroup.det p.2 := by
  have hdet (g : GL ι R) : Units.map (detMonoidHom.comp (RingHom.id R).mapMatrix.toMonoidHom) g =
      GeneralLinearGroup.det g := Units.ext (by simp)
  rw [determinantRatio, detRatio_apply, hdet, hdet]

/-- The determinant ratio is surjective in positive rank. -/
theorem determinantRatio_surjective [Nonempty ι] : Function.Surjective (determinantRatio ι R) :=
  fun u ↦ (GeneralLinearGroup.det_surjective (n := ι) u).imp' (·, 1) fun g hg ↦ by simp [hg]

/-- The subgroup of the pairs with equal determinant, the kernel of the determinant ratio. -/
def determinantEqual : Subgroup (GL ι R × GL ι R) :=
  (determinantRatio ι R).ker

/-- The kernel of the determinant ratio is the subgroup of the pairs with equal determinant. -/
@[simp]
theorem ker_determinantRatio : (determinantRatio ι R).ker = determinantEqual ι R :=
  (rfl)

variable {ι R} in
@[simp]
theorem mem_determinantEqual_iff {p : GL ι R × GL ι R} :
    p ∈ determinantEqual ι R ↔ GeneralLinearGroup.det p.1 = GeneralLinearGroup.det p.2 := by
  rw [← ker_determinantRatio, MonoidHom.mem_ker, determinantRatio_apply, div_eq_one]

instance normal_determinantEqual : (determinantEqual ι R).Normal :=
  ker_determinantRatio ι R ▸ inferInstance

/-- The normal subgroup `{a | (a, 1) ∈ determinantEqual}` is the special linear group. -/
@[simp]
theorem goursatFst_determinantEqual :
    (determinantEqual ι R).goursatFst = SpecialLinearGroup.toGL.range := by
  ext a
  simp [SpecialLinearGroup.range_toGL_eq_ker_det]

theorem diagonal_le_determinantEqual : diagonal ι R ≤ determinantEqual ι R := fun p hp ↦ by
  simp_all

/-- **The quotient by the pairs with equal determinant** is the group of units, through the
determinant ratio. The rank must be positive: in rank zero the quotient is trivial. -/
noncomputable def quotientDeterminantEqualEquiv [Nonempty ι] :
    (GL ι R × GL ι R) ⧸ determinantEqual ι R ≃* Rˣ :=
  QuotientGroup.liftEquiv _ (determinantRatio_surjective ι R) (ker_determinantRatio ι R).symm

variable {ι R} in
@[simp]
theorem quotientDeterminantEqualEquiv_mk [Nonempty ι] (p : GL ι R × GL ι R) :
    quotientDeterminantEqualEquiv ι R p = determinantRatio ι R p :=
  QuotientGroup.liftEquiv_coe _ _ _ _

end CommRing

/-! ### Pairs that differ by a scalar matrix -/

section CommSemiring

variable [CommSemiring R]

/-- The homomorphism `(g, u) ↦ (u g, g)`, where `u` acts as a scalar matrix. -/
def scalarDiagonalMap : GL ι R × Rˣ →* GL ι R × GL ι R :=
  ((MonoidHom.id _).noncommCoprod (GeneralLinearGroup.scalar ι)
    fun g u ↦ Subgroup.mem_center_iff.1 (scalar_mem_center u) g).prod (MonoidHom.fst _ _)

variable {ι R} in
@[simp]
theorem scalarDiagonalMap_apply (p : GL ι R × Rˣ) :
    scalarDiagonalMap ι R p = (GeneralLinearGroup.scalar ι p.2 * p.1, p.1) :=
  Prod.ext (MonoidHom.noncommCoprod_apply' _ _ _ p) rfl

/-- The subgroup of the pairs that differ by a scalar matrix, the image of `(g, u) ↦ (u g, g)`. -/
def scalarDiagonal : Subgroup (GL ι R × GL ι R) :=
  (scalarDiagonalMap ι R).range

/-- The image of `(g, u) ↦ (u g, g)` is the scalar-diagonal subgroup. -/
@[simp]
theorem range_scalarDiagonalMap : (scalarDiagonalMap ι R).range = scalarDiagonal ι R :=
  (rfl)

variable {ι R} in
theorem mem_scalarDiagonal_iff {p : GL ι R × GL ι R} :
    p ∈ scalarDiagonal ι R ↔ ∃ u : Rˣ, GeneralLinearGroup.scalar ι u * p.2 = p.1 := by
  simp [← range_scalarDiagonalMap, Prod.ext_iff]

theorem diagonal_le_scalarDiagonal : diagonal ι R ≤ scalarDiagonal ι R := fun p hp ↦
  mem_scalarDiagonal_iff.2 ⟨1, by simp_all⟩

/-- The diagonal is normal in the scalar-diagonal subgroup. -/
instance normal_diagonal_subgroupOf_scalarDiagonal :
    ((diagonal ι R).subgroupOf (scalarDiagonal ι R)).Normal :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer (diagonal_le_scalarDiagonal ι R)).2 fun p hp ↦ by
    obtain ⟨u, hu⟩ := mem_scalarDiagonal_iff.1 hp
    refine Subgroup.mem_normalizer_graph_id_iff.2 ?_
    rw [← hu, mul_inv_cancel_right]
    exact scalar_mem_center u

/-- The map `(g, u) ↦ (u g, g)` is injective in positive rank. In rank zero its kernel is `Rˣ`. -/
theorem scalarDiagonalMap_injective [Nonempty ι] :
    Function.Injective (scalarDiagonalMap ι R) := fun p q h ↦ by
  simp only [scalarDiagonalMap_apply, Prod.mk.injEq] at h
  obtain ⟨h₁, h₂⟩ := h
  rw [h₂, mul_left_inj] at h₁
  exact Prod.ext h₂ (GeneralLinearGroup.scalar_injective h₁)

/-- **The scalar-diagonal subgroup is `GL × Rˣ`** in positive rank, through `(g, u) ↦ (u g, g)`. -/
noncomputable def scalarDiagonalEquiv [Nonempty ι] : GL ι R × Rˣ ≃* scalarDiagonal ι R :=
  MonoidHom.ofInjective (scalarDiagonalMap_injective ι R)

variable {ι R} in
@[simp]
theorem coe_scalarDiagonalEquiv [Nonempty ι] (p : GL ι R × Rˣ) :
    (scalarDiagonalEquiv ι R p : GL ι R × GL ι R) = scalarDiagonalMap ι R p :=
  MonoidHom.ofInjective_apply _

/-- The scalar `u` of a pair `(u g, g)`, in positive rank. -/
noncomputable def scalarRatio [Nonempty ι] : scalarDiagonal ι R →* Rˣ :=
  (MonoidHom.snd _ _).comp (scalarDiagonalEquiv ι R).symm.toMonoidHom

variable {ι R} in
@[simp]
theorem scalarRatio_scalarDiagonalEquiv [Nonempty ι] (p : GL ι R × Rˣ) :
    scalarRatio ι R (scalarDiagonalEquiv ι R p) = p.2 := by
  simp [scalarRatio]

variable {ι R} in
/-- The first coordinate of the inverse of `(g, u) ↦ (u g, g)` is the second component of the
pair. -/
@[simp]
theorem fst_scalarDiagonalEquiv_symm [Nonempty ι] (p : scalarDiagonal ι R) :
    ((scalarDiagonalEquiv ι R).symm p).1 = p.val.2 := by
  obtain ⟨q, rfl⟩ := (scalarDiagonalEquiv ι R).surjective p
  simp

variable {ι R} in
/-- The second coordinate of the inverse of `(g, u) ↦ (u g, g)` is the scalar ratio. -/
@[simp]
theorem snd_scalarDiagonalEquiv_symm [Nonempty ι] (p : scalarDiagonal ι R) :
    ((scalarDiagonalEquiv ι R).symm p).2 = scalarRatio ι R p := by
  obtain ⟨q, rfl⟩ := (scalarDiagonalEquiv ι R).surjective p
  simp

variable {ι R} in
/-- The scalar ratio is characterized by `u h = g` for the pair `(g, h)`. -/
theorem scalarRatio_eq_iff [Nonempty ι] {p : scalarDiagonal ι R} {u : Rˣ} :
    scalarRatio ι R p = u ↔ GeneralLinearGroup.scalar ι u * p.val.2 = p.val.1 := by
  obtain ⟨q, rfl⟩ := (scalarDiagonalEquiv ι R).surjective p
  simp [GeneralLinearGroup.scalar_injective.eq_iff, eq_comm]

theorem scalarRatio_surjective [Nonempty ι] : Function.Surjective (scalarRatio ι R) :=
  fun u ↦ ⟨scalarDiagonalEquiv ι R (1, u), by simp⟩

/-- The kernel of the scalar ratio is the diagonal. -/
@[simp]
theorem ker_scalarRatio [Nonempty ι] :
    (scalarRatio ι R).ker = (diagonal ι R).subgroupOf (scalarDiagonal ι R) := by
  ext p
  rw [MonoidHom.mem_ker, scalarRatio_eq_iff, Subgroup.mem_subgroupOf, mem_diagonal_iff, map_one,
    one_mul, eq_comm]

/-- **The quotient of the scalar-diagonal subgroup by the diagonal** is the group of units, through
the scalar ratio, in positive rank. -/
noncomputable def scalarDiagonalQuotientEquiv [Nonempty ι] :
    scalarDiagonal ι R ⧸ (diagonal ι R).subgroupOf (scalarDiagonal ι R) ≃* Rˣ :=
  QuotientGroup.liftEquiv _ (scalarRatio_surjective ι R) (ker_scalarRatio ι R).symm

variable {ι R} in
@[simp]
theorem scalarDiagonalQuotientEquiv_mk [Nonempty ι] (p : scalarDiagonal ι R) :
    scalarDiagonalQuotientEquiv ι R p = scalarRatio ι R p :=
  QuotientGroup.liftEquiv_coe _ _ _ _

/-- In positive rank, over a semiring with a unit other than `1`, the diagonal is strictly smaller
than the scalar-diagonal subgroup. -/
theorem diagonal_lt_scalarDiagonal [Nonempty ι] [Nontrivial Rˣ] :
    diagonal ι R < scalarDiagonal ι R := by
  obtain ⟨u, hu⟩ := exists_ne (1 : Rˣ)
  refine (diagonal_le_scalarDiagonal ι R).lt_of_not_ge fun h ↦ hu ?_
  have hmem := mem_diagonal_iff.1 (h (scalarDiagonalEquiv ι R (1, u)).property)
  exact GeneralLinearGroup.scalar_injective (n := ι) (by simpa using hmem)

/-- For at most one index, every invertible matrix is scalar, so the scalar-diagonal subgroup is the
whole group. -/
theorem scalarDiagonal_eq_top [Subsingleton ι] : scalarDiagonal ι R = ⊤ :=
  eq_top_iff.2 fun p _ ↦ mem_scalarDiagonal_iff.2 <| by
    cases isEmpty_or_nonempty ι with
    | inl _ => exact ⟨1, Subsingleton.elim _ _⟩
    | inr h =>
      have : Unique ι := uniqueOfSubsingleton h.some
      obtain ⟨u, hu⟩ := GeneralLinearGroup.scalar_surjective (p.1 * p.2⁻¹)
      exact ⟨u, by rw [hu, inv_mul_cancel_right]⟩

/-- In rank at least two over a nontrivial semiring, the scalar-diagonal subgroup is proper: the
permutation matrix of a transposition is not scalar. -/
theorem scalarDiagonal_lt_top [Nontrivial ι] [Nontrivial R] : scalarDiagonal ι R < ⊤ := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  refine lt_top_iff_ne_top.2 fun h ↦ ?_
  obtain ⟨u, hu⟩ := mem_scalarDiagonal_iff.1
    (h ▸ Subgroup.mem_top (permutationGL (k := R) (Equiv.swap i j), 1))
  have hentry := congr_arg (fun g : GL ι R ↦ (g : Matrix ι ι R) i j) hu
  simp [hij] at hentry

end CommSemiring

section CommRing

variable [CommRing R]

variable {ι R} in
/-- A pair lies in the scalar-diagonal subgroup exactly when its first component is the second one
up to the center. -/
theorem mem_scalarDiagonal_iff_mul_inv_mem_center {p : GL ι R × GL ι R} :
    p ∈ scalarDiagonal ι R ↔ p.1 * p.2⁻¹ ∈ Subgroup.center (GL ι R) := by
  simp [mem_scalarDiagonal_iff, GeneralLinearGroup.center_eq_range_scalar, eq_mul_inv_iff_mul_eq]

variable {ι R} in
/-- A pair lies in the scalar-diagonal subgroup exactly when its two components have the same image
in the projective general linear group. -/
@[simp]
theorem mem_scalarDiagonal_iff_mk_eq_mk {p : GL ι R × GL ι R} :
    p ∈ scalarDiagonal ι R ↔ ProjGenLinGroup.mk p.1 = ProjGenLinGroup.mk p.2 := by
  rw [mem_scalarDiagonal_iff_mul_inv_mem_center, ← ProjGenLinGroup.mk_eq_one, map_mul, map_inv,
    mul_inv_eq_one]

/-- The normal subgroup `{a | (a, 1) ∈ scalarDiagonal}` is the center. -/
@[simp]
theorem goursatFst_scalarDiagonal :
    (scalarDiagonal ι R).goursatFst = Subgroup.center (GL ι R) := by
  ext a
  simp

/-- **The normalizer of the diagonal is the scalar-diagonal subgroup.** -/
@[simp]
theorem normalizer_diagonal :
    Subgroup.normalizer (diagonal ι R : Set (GL ι R × GL ι R)) = scalarDiagonal ι R := by
  ext p
  rw [mem_scalarDiagonal_iff_mul_inv_mem_center]
  exact Subgroup.mem_normalizer_graph_id_iff

/-! ### Comparison of the two subgroups -/

variable {ι R} in
/-- The determinant ratio of `(u g, g)` is `u` raised to the matrix size. -/
theorem determinantRatio_scalarDiagonalMap (p : GL ι R × Rˣ) :
    determinantRatio ι R (scalarDiagonalMap ι R p) = p.2 ^ Fintype.card ι := by
  simp

/-- The pairs that differ by a scalar matrix and have equal determinant are the pairs `(u g, g)`
where `u ^ Fintype.card ι = 1`. In rank zero this is no condition on `u`. -/
theorem scalarDiagonal_inf_determinantEqual :
    scalarDiagonal ι R ⊓ determinantEqual ι R =
      ((⊤ : Subgroup (GL ι R)).prod (rootsOfUnity (Fintype.card ι) R)).map
        (scalarDiagonalMap ι R) := by
  rw [← range_scalarDiagonalMap, ← ker_determinantRatio, ← Subgroup.map_comap_eq]
  congr 1
  ext p
  rw [Subgroup.mem_comap, MonoidHom.mem_ker, determinantRatio_scalarDiagonalMap]
  simp [Subgroup.mem_prod]

/-- The scalar-diagonal subgroup lies in the determinant-equal subgroup exactly when every unit `u`
satisfies `u ^ Fintype.card ι = 1`. In rank zero this always holds. -/
theorem scalarDiagonal_le_determinantEqual_iff :
    scalarDiagonal ι R ≤ determinantEqual ι R ↔ ∀ u : Rˣ, u ^ Fintype.card ι = 1 := by
  rw [← range_scalarDiagonalMap, ← ker_determinantRatio, MonoidHom.range_le_ker_iff]
  refine ⟨fun h u ↦ ?_, fun h ↦ MonoidHom.ext fun p ↦ ?_⟩
  · simpa using DFunLike.congr_fun h (1, u)
  · simpa using h p.2

/-- In positive rank, over a domain with infinitely many units, the scalar-diagonal subgroup is not
contained in the determinant-equal subgroup: a domain has only finitely many roots of unity of a
given positive order. -/
theorem not_scalarDiagonal_le_determinantEqual [Nonempty ι] [IsDomain R] [Infinite Rˣ] :
    ¬ scalarDiagonal ι R ≤ determinantEqual ι R := fun h ↦ by
  rw [scalarDiagonal_le_determinantEqual_iff] at h
  have htop : rootsOfUnity (Fintype.card ι) R = ⊤ :=
    eq_top_iff.2 fun u _ ↦ (mem_rootsOfUnity _ u).2 (h u)
  have : Finite (⊤ : Subgroup Rˣ) := htop ▸ inferInstance
  exact not_finite_iff_infinite.2 ‹_› (Subgroup.topEquiv.toEquiv.finite_iff.1 this)

/-- In rank at least two over a nontrivial ring, the determinant-equal subgroup is not contained in
the scalar-diagonal subgroup: a nonzero transvection has determinant one and is not central. -/
theorem not_determinantEqual_le_scalarDiagonal [Nontrivial ι] [Nontrivial R] :
    ¬ determinantEqual ι R ≤ scalarDiagonal ι R := fun h ↦ by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  have hmem : (SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hij (1 : R)), 1) ∈
      determinantEqual ι R := by simp
  have hcenter := mem_scalarDiagonal_iff_mul_inv_mem_center.1 (h hmem)
  rw [inv_one, mul_one, SpecialLinearGroup.toGL_mem_center_iff,
    SpecialLinearGroup.transvection_mem_center_iff] at hcenter
  exact one_ne_zero hcenter

/-- In rank at least two over a nontrivial ring, the diagonal is strictly smaller than the
determinant-equal subgroup. -/
theorem diagonal_lt_determinantEqual [Nontrivial ι] [Nontrivial R] :
    diagonal ι R < determinantEqual ι R :=
  (diagonal_le_determinantEqual ι R).lt_of_not_ge fun h ↦
    not_determinantEqual_le_scalarDiagonal ι R (h.trans (diagonal_le_scalarDiagonal ι R))

/-- In rank at least two over a nontrivial ring, the diagonal is not normal in `GL ι R × GL ι R`,
although it is normal in the scalar-diagonal subgroup: its normalizer is that proper subgroup. -/
theorem not_normal_diagonal [Nontrivial ι] [Nontrivial R] : ¬ (diagonal ι R).Normal := fun h ↦
  (scalarDiagonal_lt_top ι R).ne <|
    (normalizer_diagonal ι R).symm.trans (Subgroup.normalizer_eq_top_iff.2 h)

/-- In positive rank, over a ring with a unit other than `1`, the determinant-equal subgroup is
proper. -/
theorem determinantEqual_lt_top [Nonempty ι] [Nontrivial Rˣ] : determinantEqual ι R < ⊤ := by
  obtain ⟨u, hu⟩ := exists_ne (1 : Rˣ)
  obtain ⟨p, rfl⟩ := determinantRatio_surjective ι R u
  exact lt_top_iff_ne_top.2 fun h ↦ hu <| MonoidHom.mem_ker.1 <| by simp [h]

/-- For at most one index, two matrices with equal determinant are equal, so the determinant-equal
subgroup is the diagonal. -/
theorem determinantEqual_eq_diagonal [Subsingleton ι] : determinantEqual ι R = diagonal ι R := by
  ext p
  simp [GeneralLinearGroup.det_injective_of_subsingleton.eq_iff]

section Roots

/-! ### Generation

The hypothesis `hR` asks for roots of units of degree the matrix size. It is empty in rank zero. -/

variable {ι R} in
/-- If every unit has a root of degree the matrix size, every pair of invertible matrices is a pair
with equal determinant times a pair `(z, 1)` with `z` a scalar matrix. -/
theorem exists_mem_determinantEqual_mul_eq_of_roots
    (hR : Nonempty ι → ∀ u : Rˣ, ∃ z : Rˣ, z ^ Fintype.card ι = u) (p : GL ι R × GL ι R) :
    ∃ q ∈ determinantEqual ι R, ∃ z : Rˣ, q * (GeneralLinearGroup.scalar ι z, 1) = p := by
  obtain ⟨s, z, hs⟩ := (p.1 * p.2⁻¹).exists_toGL_mul_scalar_eq_of_roots hR
  refine ⟨(SpecialLinearGroup.toGL s * p.2, p.2), by simp, z, Prod.ext ?_ (mul_one _)⟩
  rw [Prod.mk_mul_mk, mul_assoc, ← GeneralLinearGroup.scalar_commute, ← mul_assoc, hs,
    inv_mul_cancel_right]

/-- If every unit has a root of degree the matrix size, the determinant-equal subgroup and the
center generate `GL ι R × GL ι R`. -/
theorem determinantEqual_sup_center_of_roots
    (hR : Nonempty ι → ∀ u : Rˣ, ∃ z : Rˣ, z ^ Fintype.card ι = u) :
    determinantEqual ι R ⊔ Subgroup.center _ = ⊤ := by
  refine eq_top_iff.2 fun p _ ↦ ?_
  obtain ⟨q, hq, z, rfl⟩ := exists_mem_determinantEqual_mul_eq_of_roots hR p
  refine Subgroup.mul_mem_sup hq ?_
  rw [Subgroup.center_prod]
  exact ⟨scalar_mem_center z, one_mem _⟩

/-- If every unit has a root of degree the matrix size, the scalar-diagonal and the
determinant-equal subgroup generate `GL ι R × GL ι R`. -/
theorem scalarDiagonal_sup_determinantEqual_of_roots
    (hR : Nonempty ι → ∀ u : Rˣ, ∃ z : Rˣ, z ^ Fintype.card ι = u) :
    scalarDiagonal ι R ⊔ determinantEqual ι R = ⊤ := by
  refine eq_top_iff.2 ((determinantEqual_sup_center_of_roots ι R hR).ge.trans
    (sup_le le_sup_right (le_sup_of_le_left ?_)))
  rw [← normalizer_diagonal]
  exact Subgroup.center_le_normalizer _

end Roots

end CommRing

section IsAlgClosed

variable (K : Type*) [Field K] [IsAlgClosed K]

variable {ι K} in
/-- Over an algebraically closed field, every pair of invertible matrices is a pair with equal
determinant times a pair `(z, 1)` with `z` a scalar matrix. -/
theorem exists_mem_determinantEqual_mul_eq (p : GL ι K × GL ι K) :
    ∃ q ∈ determinantEqual ι K, ∃ z : Kˣ, q * (GeneralLinearGroup.scalar ι z, 1) = p :=
  exists_mem_determinantEqual_mul_eq_of_roots
    (fun _ ↦ IsRootableBy.surjective_pow Kˣ ℕ Fintype.card_ne_zero) p

/-- Over an algebraically closed field, the determinant-equal subgroup and the center generate
`GL ι K × GL ι K`. -/
theorem determinantEqual_sup_center : determinantEqual ι K ⊔ Subgroup.center _ = ⊤ :=
  determinantEqual_sup_center_of_roots ι K
    fun _ ↦ IsRootableBy.surjective_pow Kˣ ℕ Fintype.card_ne_zero

/-- Over an algebraically closed field, the scalar-diagonal and the determinant-equal subgroup
generate `GL ι K × GL ι K`. -/
theorem scalarDiagonal_sup_determinantEqual : scalarDiagonal ι K ⊔ determinantEqual ι K = ⊤ :=
  scalarDiagonal_sup_determinantEqual_of_roots ι K
    fun _ ↦ IsRootableBy.surjective_pow Kˣ ℕ Fintype.card_ne_zero

end IsAlgClosed

end TauCeti.DiagonalOvergroups
