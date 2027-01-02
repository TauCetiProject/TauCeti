/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `isLocalHom_of_le_jacobson` makes reduction modulo `I ≤ jacobson` reflect units.
public import Mathlib.RingTheory.Jacobson.Ideal
-- `Subgroup.index_comap_of_surjective` and `Subgroup.index_ker`.
public import Mathlib.GroupTheory.Index
-- `Equiv.reindexGL` is reindexing of invertible matrices.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
-- `Matrix.GeneralLinearGroup.map_surjective` lifts invertible matrices modulo `I`.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Lift
-- `TauCeti.parahoricSubgroup` gives the general parahoric congruence subgroup.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
-- `TauCeti.UpperTriangularGroup.map_surjective` lifts invertible upper-triangular matrices.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Lift
-- `Matrix.exists_blockUnitriangular_mul_blockTriangular` is block row reduction.
public import TauCeti.LinearAlgebra.Matrix.LDU
-- `TauCeti.isPGroup_upperUnitriangularGroup` in prime characteristic.
public import TauCeti.LinearAlgebra.Matrix.UnitriangularP

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Upper-triangular congruence subgroups

For an ideal `I` of a commutative ring `R`, the **upper-triangular congruence subgroup**
`B(I) ⊆ GL_m(R)` consists of the invertible matrices that are upper triangular modulo `I`, and the
**upper-unitriangular congruence subgroup** `U(I) ⊆ B(I)` of those that are upper unitriangular
modulo `I`. They are the preimages, under reduction `GL_m(R) → GL_m(R ⧸ I)`, of the
upper-triangular and upper-unitriangular subgroups of `GL_m(R ⧸ I)`.

Over the valuation ring of a nonarchimedean local field, with `I` the maximal ideal, these are the
Iwahori subgroup and the pro-`p` Iwahori subgroup (`TauCeti.iwahori`, `TauCeti.iwahoriOne`); for
`m = 2` and `R = ℤ`, their determinant-one parts are the classical `Γ₀(N)` and `Γ₁(N)`. They are
the standard level subgroups at a finite place.

Reading off the diagonal modulo `I` is a homomorphism `B(I) → (m → (R ⧸ I)ˣ)` with kernel `U(I)`,
so `U(I)` is normal in `B(I)`. When `I` lies in the Jacobson radical, units and invertible
matrices lift modulo `I`; then the diagonal map is surjective, so
`B(I) ⧸ U(I) ≃* (m → (R ⧸ I)ˣ)`, and the indices of `B(I)` and `U(I)` in `GL_m(R)` are those of
the upper-triangular and upper-unitriangular subgroups of `GL_m(R ⧸ I)`.

When `I` lies in the Jacobson radical, every `g ∈ B(I)` also has an **Iwahori factorization**
`g = u * l`, with `u` upper unitriangular and `l` lower triangular (both then lie in `B(I)`).
Indeed the trailing principal blocks of `g`, on the indices above a given one, are upper
triangular with unit diagonal modulo `I`, so their determinants are units, and block row reduction
(`Matrix.exists_blockUnitriangular_mul_blockTriangular`, for the reversed order of the indices)
clears the entries of `g` above the diagonal by an upper-unitriangular matrix acting on the left.
The same argument gives a factorization along any labelling `ν` of the indices by a linear order,
into a block lower unitriangular and a block upper triangular element of `B(I)` for `ν`.

## Main declarations

* `TauCeti.upperTriangularCongruenceSubgroup`, `TauCeti.upperUnitriangularCongruenceSubgroup`:
  the subgroups `B(I)` and `U(I)` of `GL_m(R)`.
* `TauCeti.mem_upperTriangularCongruenceSubgroup_iff`,
  `TauCeti.mem_upperUnitriangularCongruenceSubgroup_iff`: membership through the entries below
  the diagonal and the diagonal congruences.
* `OrderIso.reindexGL_mem_upperTriangularCongruenceSubgroup_iff`,
  `OrderIso.reindexGL_mem_map_upperTriangularCongruenceSubgroup_iff`: reindexing along an
  isomorphism of linear orders preserves `B(I)` and its images under ring homomorphisms.
* `TauCeti.comap_generalLinearGroupMap_upperTriangularGroup`: the preimage of the
  upper-triangular group under any ring homomorphism `f` is `B(ker f)`.
* `TauCeti.comap_generalLinearGroupMap_upperTriangularCongruenceSubgroup`: the preimage of `B(J)`
  under any ring homomorphism `f` is `B(J.comap f)`.
* `TauCeti.map_upperTriangularCongruenceSubgroup_comap`: a surjective local homomorphism `f` maps
  `B(J.comap f)` onto `B(J)`.
* `TauCeti.det_sub_one_mem_of_mem_upperUnitriangularCongruenceSubgroup`: the elements of `U(I)` have
  determinant congruent to `1` modulo `I`.
* `TauCeti.isPGroup_map_upperUnitriangularCongruenceSubgroup`: if `R ⧸ I` has prime
  characteristic `p`, the reduction of `U(I)` modulo `I` is a `p`-group.
* `TauCeti.map_mem_upperUnitriangularCongruenceSubgroup`: a ring homomorphism `f` with
  `I ≤ J.comap f` maps `U(I)` into `U(J)`.
* `TauCeti.exists_mem_upperTriangularCongruenceSubgroup_coe_eq`: for `I` in the Jacobson radical, a
  matrix that is upper triangular modulo `I` with units on the diagonal is invertible and lies in
  `B(I)`.
* `TauCeti.exists_mem_upperUnitriangularCongruenceSubgroup_coe_eq`: for `I` in the Jacobson
  radical, a matrix that is upper unitriangular modulo `I` is invertible and lies in `U(I)`.
* `TauCeti.exists_mem_upperTriangularCongruenceSubgroup_updateCol_one`: replacing column `j` of
  the identity matrix by a column `c` with a unit at `j` and entries in `I` below `j` gives an
  element of `B(I)`.
* `TauCeti.UpperTriangularCongruenceSubgroup.diag`: the diagonal modulo `I`, with kernel `U(I)`
  (`TauCeti.UpperTriangularCongruenceSubgroup.ker_diag`).
* `TauCeti.UpperTriangularCongruenceSubgroup.quotientEquiv`: `B(I) ⧸ U(I) ≃* (m → (R ⧸ I)ˣ)`
  for `I` in the Jacobson radical.
* `TauCeti.relIndex_upperUnitriangularCongruenceSubgroup_upperTriangularCongruenceSubgroup`:
  `[B(I) : U(I)] = #((R ⧸ I)ˣ) ^ #m`.
* `TauCeti.index_upperTriangularCongruenceSubgroup`: `[GL_m(R) : B(I)]` is the index of the
  upper-triangular subgroup of `GL_m(R ⧸ I)`.
* `TauCeti.exists_mem_upperUnitriangularGroup_isLowerTriangular_inv_mul`: the Iwahori
  factorization of `B(I)` for `I` in the Jacobson radical.
* `TauCeti.exists_mem_ker_map_quotientMk_isLowerTriangular_inv_mul`: the Iwahori factorization of
  the kernel of `GL_m(R) → GL_m(R ⧸ I)`.
* `TauCeti.exists_eq_blockUnitriangular_mul_blockTriangular`: the factorization of the elements of
  `B(I)` along a labelling of the indices.
* `TauCeti.mem_upperUnitriangularCongruenceSubgroup_of_mem_unitriangularSubgroup`: the block
  unitriangular elements of `B(I)`, for any ranking of the indices, lie in `U(I)`.
* `TauCeti.exists_mem_leviSubgroup_val_eq_blockDiagonalPart`: the block diagonal part of an element
  of `B(I)` lies in `B(I)`, for `I` in the Jacobson radical.
* `TauCeti.exists_mem_leviSubgroup_mul_mul_inv_eq`: block diagonal matrices which are twisted
  conjugate under `B(I)` are twisted conjugate under its block diagonal part.
* `TauCeti.diagGL_mem_upperTriangularCongruenceSubgroup`,
  `TauCeti.isUnit_diag_of_mem_upperTriangularCongruenceSubgroup`,
  `TauCeti.inv_diagGL_mul_mem_upperUnitriangularCongruenceSubgroup_iff`: every diagonal matrix of
  units lies in `B(I)`, the diagonal entries of `g ∈ B(I)` are units when `I ≤ Ring.jacobson R`,
  and `(GeneralLinearGroup.diagonal d)⁻¹ * g ∈ U(I)` iff the diagonal of `g` is congruent to `d`
  modulo `I`.
* `TauCeti.exists_eq_mul_diagGL_of_mem_upperTriangularCongruenceSubgroup`: every `g ∈ B(I)` is the
  product of an element of `U(I)` and a diagonal matrix of units, for `I` in the Jacobson radical.

## References

* F. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*, Invent. Math.
  211 (2018), §5.2.1 and §9.0.1.
* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings
  of p-adic Chevalley groups*, Publ. Math. IHÉS 25 (1965), §2.
-/

public section

namespace TauCeti

open Matrix

variable (m : Type*) [Fintype m] [LinearOrder m] {R : Type*} [CommRing R]

/-- The **upper-triangular congruence subgroup** of `GL_m(R)` modulo an ideal `I`: the invertible
matrices that are upper triangular modulo `I`, that is, the preimage of the upper-triangular
subgroup of `GL_m(R ⧸ I)` under reduction modulo `I`. -/
def upperTriangularCongruenceSubgroup (I : Ideal R) : Subgroup (GL m R) :=
  (upperTriangularGroup m (R ⧸ I)).comap (GeneralLinearGroup.map (Ideal.Quotient.mk I))

/-- The **upper-unitriangular congruence subgroup** of `GL_m(R)` modulo an ideal `I`: the invertible
matrices that are upper unitriangular modulo `I`, that is, the preimage of the upper-unitriangular
subgroup of `GL_m(R ⧸ I)` under reduction modulo `I`. -/
def upperUnitriangularCongruenceSubgroup (I : Ideal R) : Subgroup (GL m R) :=
  (upperUnitriangularGroup m (R ⧸ I)).comap (GeneralLinearGroup.map (Ideal.Quotient.mk I))

variable {m} {I J : Ideal R}

/-- An invertible matrix lies in the upper-triangular congruence subgroup modulo `I` exactly when
its reduction modulo `I` is upper triangular. -/
theorem map_mem_upperTriangularGroup_iff {g : GL m R} :
    GeneralLinearGroup.map (Ideal.Quotient.mk I) g ∈ upperTriangularGroup m (R ⧸ I) ↔
      g ∈ upperTriangularCongruenceSubgroup m I :=
  Iff.rfl

/-- An invertible matrix lies in the upper-unitriangular congruence subgroup modulo `I` exactly
when its reduction modulo `I` is upper unitriangular. -/
theorem map_mem_upperUnitriangularGroup_iff {g : GL m R} :
    GeneralLinearGroup.map (Ideal.Quotient.mk I) g ∈ upperUnitriangularGroup m (R ⧸ I) ↔
      g ∈ upperUnitriangularCongruenceSubgroup m I :=
  Iff.rfl

/-- Membership in the upper-triangular congruence subgroup modulo `I`: every entry below the
diagonal lies in `I`. -/
@[simp]
theorem mem_upperTriangularCongruenceSubgroup_iff {g : GL m R} :
    g ∈ upperTriangularCongruenceSubgroup m I ↔
      ∀ ⦃i j : m⦄, j < i → (g : Matrix m m R) i j ∈ I := by
  simp only [← map_mem_upperTriangularGroup_iff, UpperTriangularGroup.mem_iff,
    Matrix.IsUpperTriangular, Matrix.BlockTriangular, id, GeneralLinearGroup.map_apply,
    Ideal.Quotient.eq_zero_iff_mem]

/-- Reindexing along an isomorphism of linear orders preserves the upper-triangular congruence
subgroups. -/
@[simp 1100]
theorem _root_.OrderIso.reindexGL_mem_upperTriangularCongruenceSubgroup_iff {n : Type*} [Fintype n]
    [LinearOrder n] (e : m ≃o n) {g : GL m R} :
    e.toEquiv.reindexGL R g ∈ upperTriangularCongruenceSubgroup n I ↔
      g ∈ upperTriangularCongruenceSubgroup m I := by
  simp only [mem_upperTriangularCongruenceSubgroup_iff, Equiv.coe_reindexGL, submatrix_apply]
  exact e.symm.toEquiv.forall₂_congr e.symm.toEquiv (by simp)

/-- Reindexing along an isomorphism of linear orders preserves the images of the upper-triangular
congruence subgroups under a ring homomorphism. -/
@[simp 1100]
theorem _root_.OrderIso.reindexGL_mem_map_upperTriangularCongruenceSubgroup_iff {n S : Type*}
    [Fintype n] [LinearOrder n] [CommRing S] (e : m ≃o n) (f : R →+* S) {g : GL m S} :
    e.toEquiv.reindexGL S g ∈
        (upperTriangularCongruenceSubgroup n I).map (GeneralLinearGroup.map f) ↔
      g ∈ (upperTriangularCongruenceSubgroup m I).map (GeneralLinearGroup.map f) := by
  simp only [Subgroup.mem_map]
  rw [(e.toEquiv.reindexGL R).surjective.exists]
  simp only [OrderIso.reindexGL_mem_upperTriangularCongruenceSubgroup_iff,
    GeneralLinearGroup.map_reindexGL, EmbeddingLike.apply_eq_iff_eq]

/-- The upper-triangular congruence subgroup modulo `I` coincides with `parahoricSubgroup` for the
dual order `OrderDual.toDual : m → mᵒᵈ`. -/
theorem parahoricSubgroup_toDual_eq_upperTriangularCongruenceSubgroup (I : Ideal R) :
    parahoricSubgroup (OrderDual.toDual : m → mᵒᵈ) I = upperTriangularCongruenceSubgroup m I := by
  ext g
  simp [mem_parahoricSubgroup, mem_upperTriangularCongruenceSubgroup_iff]

/-- For any antitone labelling `τ : m → α` and ideal `I` of a commutative ring `R`, the
upper-triangular congruence subgroup `upperTriangularCongruenceSubgroup m I` is contained in
`parahoricSubgroup τ I`.

Adapted from `New.proIwahori_le_blockParahoric` in
`grh/src/Lib/LocalGL/Iwahori/QuadraticRelation.lean` of `lsernau/grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic PBC). -/
theorem _root_.Antitone.upperTriangularCongruenceSubgroup_le_parahoricSubgroup {α : Type*}
    [LinearOrder α] {τ : m → α} (hτ : Antitone τ) (I : Ideal R) :
    upperTriangularCongruenceSubgroup m I ≤ parahoricSubgroup τ I := by
  intro g hg
  rw [mem_parahoricSubgroup]
  intro i j hij
  exact (mem_upperTriangularCongruenceSubgroup_iff.mp hg) (hτ.reflect_lt hij)

/-- Membership in the upper-unitriangular congruence subgroup modulo `I`: every entry below the
diagonal lies in `I`, and every diagonal entry is congruent to `1` modulo `I`. -/
@[simp]
theorem mem_upperUnitriangularCongruenceSubgroup_iff {g : GL m R} :
    g ∈ upperUnitriangularCongruenceSubgroup m I ↔
      (∀ ⦃i j : m⦄, j < i → (g : Matrix m m R) i j ∈ I) ∧
        ∀ i, (g : Matrix m m R) i i - 1 ∈ I := by
  simp only [← map_mem_upperUnitriangularGroup_iff, UpperUnitriangularGroup.mem_iff,
    Matrix.isUpperUnitriangular_def, ← map_mem_upperTriangularGroup_iff.trans
      mem_upperTriangularCongruenceSubgroup_iff, UpperTriangularGroup.mem_iff,
    GeneralLinearGroup.map_apply, ← Ideal.Quotient.eq, map_one]

/-- The upper-unitriangular congruence subgroup lies in the upper-triangular one. -/
theorem upperUnitriangularCongruenceSubgroup_le_upperTriangularCongruenceSubgroup :
    upperUnitriangularCongruenceSubgroup m I ≤ upperTriangularCongruenceSubgroup m I :=
  Subgroup.comap_mono UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup

/-- The determinant of a matrix which is upper unitriangular modulo `I` is congruent to `1`
modulo `I`. -/
theorem det_sub_one_mem_of_mem_upperUnitriangularCongruenceSubgroup {g : GL m R}
    (hg : g ∈ upperUnitriangularCongruenceSubgroup m I) : (g : Matrix m m R).det - 1 ∈ I := by
  have h := UpperUnitriangularGroup.mem_iff.mp (map_mem_upperUnitriangularGroup_iff.mpr hg)
  rw [← Ideal.Quotient.mk_eq_one_iff_sub_mem, ← GeneralLinearGroup.val_det_apply,
    ← GeneralLinearGroup.val_det_map, GeneralLinearGroup.val_det_apply]
  exact h.det_eq_one

/-- If `R ⧸ I` has prime characteristic `p`, the reduction modulo `I` of the upper-unitriangular
congruence subgroup `U(I) ≤ GL_m(R)` is a `p`-group. -/
theorem isPGroup_map_upperUnitriangularCongruenceSubgroup {p : ℕ} [Fact p.Prime]
    [CharP (R ⧸ I) p] :
    IsPGroup p ((upperUnitriangularCongruenceSubgroup m I).map
      (GeneralLinearGroup.map (Ideal.Quotient.mk I))) :=
  isPGroup_upperUnitriangularGroup.to_le <| Subgroup.map_le_iff_le_comap.mpr fun _ hg ↦
    map_mem_upperUnitriangularGroup_iff.mpr hg

/-- The upper-triangular congruence subgroup grows with the ideal. -/
theorem upperTriangularCongruenceSubgroup_mono (h : I ≤ J) :
    upperTriangularCongruenceSubgroup m I ≤ upperTriangularCongruenceSubgroup m J := fun _ hg ↦
  mem_upperTriangularCongruenceSubgroup_iff.mpr fun _ _ hji ↦
    h (mem_upperTriangularCongruenceSubgroup_iff.mp hg hji)

/-- The upper-unitriangular congruence subgroup grows with the ideal. -/
theorem upperUnitriangularCongruenceSubgroup_mono (h : I ≤ J) :
    upperUnitriangularCongruenceSubgroup m I ≤ upperUnitriangularCongruenceSubgroup m J :=
  fun _ hg ↦
    have hg := mem_upperUnitriangularCongruenceSubgroup_iff.mp hg
    mem_upperUnitriangularCongruenceSubgroup_iff.mpr
      ⟨fun _ _ hji ↦ h (hg.1 hji), fun i ↦ h (hg.2 i)⟩

/-- The preimage of the upper-triangular subgroup under entrywise application of a ring
homomorphism `f` is the upper-triangular congruence subgroup modulo `ker f`. -/
theorem comap_generalLinearGroupMap_upperTriangularGroup {S : Type*} [CommRing S] (f : R →+* S) :
    (upperTriangularGroup m S).comap (GeneralLinearGroup.map f) =
      upperTriangularCongruenceSubgroup m (RingHom.ker f) := by
  ext g
  simp only [Subgroup.mem_comap, UpperTriangularGroup.mem_iff, Matrix.IsUpperTriangular,
    Matrix.BlockTriangular, id, GeneralLinearGroup.map_apply,
    mem_upperTriangularCongruenceSubgroup_iff, RingHom.mem_ker]

/-- The preimage of the upper-unitriangular subgroup under entrywise application of a ring
homomorphism `f` is the upper-unitriangular congruence subgroup modulo `ker f`. -/
theorem comap_generalLinearGroupMap_upperUnitriangularGroup {S : Type*} [CommRing S]
    (f : R →+* S) :
    (upperUnitriangularGroup m S).comap (GeneralLinearGroup.map f) =
      upperUnitriangularCongruenceSubgroup m (RingHom.ker f) := by
  ext g
  simp only [Subgroup.mem_comap, UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def,
    Matrix.IsUpperTriangular, Matrix.BlockTriangular, id, GeneralLinearGroup.map_apply,
    mem_upperUnitriangularCongruenceSubgroup_iff, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]

/-- The preimage of the upper-triangular congruence subgroup modulo `J` under entrywise application
of a ring homomorphism `f` is the one modulo the preimage of `J`. -/
theorem comap_generalLinearGroupMap_upperTriangularCongruenceSubgroup {S : Type*} [CommRing S]
    (f : R →+* S) (J : Ideal S) :
    (upperTriangularCongruenceSubgroup m J).comap (GeneralLinearGroup.map f) =
      upperTriangularCongruenceSubgroup m (J.comap f) := by
  ext g
  simp

/-- A surjective ring homomorphism `f` which reflects units maps the upper-triangular congruence
subgroup modulo the preimage of an ideal `J` onto the one modulo `J`. -/
theorem map_upperTriangularCongruenceSubgroup_comap {S : Type*} [CommRing S] {f : R →+* S}
    [IsLocalHom f] (hf : Function.Surjective f) (J : Ideal S) :
    (upperTriangularCongruenceSubgroup m (J.comap f)).map (GeneralLinearGroup.map f) =
      upperTriangularCongruenceSubgroup m J := by
  rw [← comap_generalLinearGroupMap_upperTriangularCongruenceSubgroup,
    Subgroup.map_comap_eq_self_of_surjective (GeneralLinearGroup.map_surjective f hf)]

/-- A ring homomorphism `f : R →+* S` with `I ≤ J.comap f` maps the upper-unitriangular
congruence subgroup modulo `I` into the one modulo `J`. -/
theorem map_mem_upperUnitriangularCongruenceSubgroup {S : Type*} [CommRing S] {f : R →+* S}
    {J : Ideal S} (hf : I ≤ J.comap f) {g : GL m R}
    (hg : g ∈ upperUnitriangularCongruenceSubgroup m I) :
    GeneralLinearGroup.map f g ∈ upperUnitriangularCongruenceSubgroup m J := by
  -- `U(I) ≤ U(ker (f mod J))`, and `U(ker (f mod J))` is the preimage of `U` over `S ⧸ J`.
  have hker : I ≤ RingHom.ker ((Ideal.Quotient.mk J).comp f) := by
    simpa only [← RingHom.comap_ker, Ideal.mk_ker] using hf
  have hg' := upperUnitriangularCongruenceSubgroup_mono hker hg
  rw [← comap_generalLinearGroupMap_upperUnitriangularGroup, Subgroup.mem_comap,
    GeneralLinearGroup.map_comp, MonoidHom.comp_apply] at hg'
  exact map_mem_upperUnitriangularGroup_iff.mp hg'

/-- Modulo the zero ideal, the upper-triangular congruence subgroup is the upper-triangular
subgroup. -/
@[simp]
theorem upperTriangularCongruenceSubgroup_bot :
    upperTriangularCongruenceSubgroup m (⊥ : Ideal R) = upperTriangularGroup m R := by
  ext g
  simp [Matrix.IsUpperTriangular, Matrix.BlockTriangular]

/-- Modulo the zero ideal, the upper-unitriangular congruence subgroup is the upper-unitriangular
subgroup. -/
@[simp]
theorem upperUnitriangularCongruenceSubgroup_bot :
    upperUnitriangularCongruenceSubgroup m (⊥ : Ideal R) = upperUnitriangularGroup m R := by
  ext g
  simp [Matrix.isUpperUnitriangular_def, Matrix.IsUpperTriangular, Matrix.BlockTriangular,
    sub_eq_zero]

/-- Every upper-unitriangular matrix lies in `upperUnitriangularCongruenceSubgroup m I`. -/
theorem upperUnitriangularGroup_le_upperUnitriangularCongruenceSubgroup :
    upperUnitriangularGroup m R ≤ upperUnitriangularCongruenceSubgroup m I :=
  upperUnitriangularCongruenceSubgroup_bot (m := m) (R := R) ▸
    upperUnitriangularCongruenceSubgroup_mono bot_le

/-- Modulo the unit ideal, every invertible matrix is upper triangular. -/
@[simp]
theorem upperTriangularCongruenceSubgroup_top :
    upperTriangularCongruenceSubgroup m (⊤ : Ideal R) = ⊤ := by
  ext g
  simp

/-- Modulo the unit ideal, every invertible matrix is upper unitriangular. -/
@[simp]
theorem upperUnitriangularCongruenceSubgroup_top :
    upperUnitriangularCongruenceSubgroup m (⊤ : Ideal R) = ⊤ := by
  ext g
  simp

namespace UpperTriangularCongruenceSubgroup

variable (I) in
/-- Reduction modulo `I`, from the upper-triangular congruence subgroup to the upper-triangular
subgroup of `GL_m(R ⧸ I)`. -/
def reduction : upperTriangularCongruenceSubgroup m I →* upperTriangularGroup m (R ⧸ I) :=
  ((GeneralLinearGroup.map (Ideal.Quotient.mk I)).domRestrict
      (upperTriangularCongruenceSubgroup m I)).codRestrict
    (upperTriangularGroup m (R ⧸ I)) fun g ↦ map_mem_upperTriangularGroup_iff.mpr g.property

/-- The matrix underlying the reduction modulo `I` is the entrywise reduction. -/
@[simp]
theorem coe_reduction (g : upperTriangularCongruenceSubgroup m I) :
    ((reduction I g : upperTriangularGroup m (R ⧸ I)) : GL m (R ⧸ I)) =
      GeneralLinearGroup.map (Ideal.Quotient.mk I) (g : GL m R) :=
  (rfl)

/-- If `I` lies in the Jacobson radical, every invertible upper-triangular matrix modulo `I` is the
reduction of an element of the upper-triangular congruence subgroup. -/
theorem reduction_surjective (hI : I ≤ Ring.jacobson R) :
    Function.Surjective (reduction (m := m) I) := by
  have := isLocalHom_of_le_jacobson hI
  intro b
  obtain ⟨a, ha⟩ := UpperTriangularGroup.map_surjective (n := m) (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective b
  have hmem : (a : GL m R) ∈ upperTriangularCongruenceSubgroup m I := by
    rw [← map_mem_upperTriangularGroup_iff, ← UpperTriangularGroup.coe_map, ha]
    exact b.property
  refine ⟨⟨a, hmem⟩, Subtype.ext ?_⟩
  rw [coe_reduction, ← ha, UpperTriangularGroup.coe_map]

variable (I) in
/-- The **diagonal modulo `I`** of an element of the upper-triangular congruence subgroup, as a
homomorphism to the coordinatewise units of `R ⧸ I`. -/
def diag : upperTriangularCongruenceSubgroup m I →* (m → (R ⧸ I)ˣ) :=
  UpperTriangularGroup.diag.comp (reduction I)

/-- The `i`-th coordinate of the diagonal modulo `I` is the `i`-th diagonal entry reduced
modulo `I`. -/
@[simp]
theorem diag_apply_val (g : upperTriangularCongruenceSubgroup m I) (i : m) :
    ((diag I g i : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (((g : GL m R) : Matrix m m R) i i) := by
  simp [diag]

/-- The kernel of the diagonal modulo `I` is the upper-unitriangular congruence subgroup. -/
theorem ker_diag :
    (diag (m := m) I).ker =
      (upperUnitriangularCongruenceSubgroup m I).subgroupOf
        (upperTriangularCongruenceSubgroup m I) := by
  ext g
  rw [MonoidHom.mem_ker, diag, MonoidHom.comp_apply, UpperTriangularGroup.diag_eq_one_iff,
    Subgroup.mem_subgroupOf, coe_reduction, map_mem_upperUnitriangularGroup_iff]

/-- The upper-unitriangular congruence subgroup is normal in the upper-triangular one. -/
instance normal_upperUnitriangularCongruenceSubgroup_subgroupOf :
    ((upperUnitriangularCongruenceSubgroup m I).subgroupOf
      (upperTriangularCongruenceSubgroup m I)).Normal :=
  ker_diag (m := m) (I := I) ▸ MonoidHom.normal_ker _

/-- If `I` lies in the Jacobson radical, the diagonal modulo `I` is surjective. -/
theorem diag_surjective (hI : I ≤ Ring.jacobson R) :
    Function.Surjective (diag (m := m) I) :=
  UpperTriangularGroup.diag_surjective.comp (reduction_surjective hI)

/-- If `I` lies in the Jacobson radical, the diagonal modulo `I` identifies the quotient of the
upper-triangular congruence subgroup by the upper-unitriangular one with `m → (R ⧸ I)ˣ`. -/
noncomputable def quotientEquiv (hI : I ≤ Ring.jacobson R) :
    upperTriangularCongruenceSubgroup m I ⧸
        (upperUnitriangularCongruenceSubgroup m I).subgroupOf
          (upperTriangularCongruenceSubgroup m I) ≃*
      (m → (R ⧸ I)ˣ) :=
  (QuotientGroup.quotientMulEquivOfEq ker_diag.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (diag_surjective hI))

/-- The identification of the quotient sends a class to the diagonal modulo `I` of a
representative. -/
@[simp]
theorem quotientEquiv_mk (hI : I ≤ Ring.jacobson R) (g : upperTriangularCongruenceSubgroup m I) :
    quotientEquiv hI (g : upperTriangularCongruenceSubgroup m I ⧸
        (upperUnitriangularCongruenceSubgroup m I).subgroupOf
          (upperTriangularCongruenceSubgroup m I)) = diag I g :=
  (rfl)

end UpperTriangularCongruenceSubgroup

open UpperTriangularCongruenceSubgroup in
/-- If `I` lies in the Jacobson radical, the index of the upper-unitriangular congruence subgroup
in the upper-triangular one is `#((R ⧸ I)ˣ) ^ #m`. -/
theorem relIndex_upperUnitriangularCongruenceSubgroup_upperTriangularCongruenceSubgroup
    (hI : I ≤ Ring.jacobson R) :
    (upperUnitriangularCongruenceSubgroup m I).relIndex (upperTriangularCongruenceSubgroup m I) =
      Nat.card (R ⧸ I)ˣ ^ Fintype.card m := by
  rw [Subgroup.relIndex, ← ker_diag, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr (diag_surjective hI), Subgroup.card_top, Nat.card_fun,
    Nat.card_eq_fintype_card (α := m)]

/-- If `I` lies in the Jacobson radical, the index of the upper-triangular congruence subgroup
modulo `I` in `GL_m(R)` is the index of the upper-triangular subgroup in `GL_m(R ⧸ I)`. -/
theorem index_upperTriangularCongruenceSubgroup (hI : I ≤ Ring.jacobson R) :
    (upperTriangularCongruenceSubgroup m I).index = (upperTriangularGroup m (R ⧸ I)).index :=
  have := isLocalHom_of_le_jacobson hI
  Subgroup.index_comap_of_surjective _
    (GeneralLinearGroup.map_surjective _ Ideal.Quotient.mk_surjective)

/-- If `I` lies in the Jacobson radical, the index of the upper-unitriangular congruence subgroup
modulo `I` in `GL_m(R)` is the index of the upper-unitriangular subgroup in `GL_m(R ⧸ I)`. -/
theorem index_upperUnitriangularCongruenceSubgroup (hI : I ≤ Ring.jacobson R) :
    (upperUnitriangularCongruenceSubgroup m I).index =
      (upperUnitriangularGroup m (R ⧸ I)).index :=
  have := isLocalHom_of_le_jacobson hI
  Subgroup.index_comap_of_surjective _
    (GeneralLinearGroup.map_surjective _ Ideal.Quotient.mk_surjective)

/-- If `I` lies in the Jacobson radical, a matrix whose entries below the diagonal lie in `I` and
whose diagonal entries are units is invertible, and lies in the upper-triangular congruence subgroup
modulo `I`. -/
theorem exists_mem_upperTriangularCongruenceSubgroup_coe_eq (hI : I ≤ Ring.jacobson R)
    {M : Matrix m m R} (hlow : ∀ ⦃i j : m⦄, j < i → M i j ∈ I) (hdiag : ∀ i, IsUnit (M i i)) :
    ∃ g ∈ upperTriangularCongruenceSubgroup m I, (g : Matrix m m R) = M := by
  have := isLocalHom_of_le_jacobson hI
  have hunit : IsUnit M.det :=
    isUnit_det_of_isUpperTriangular_map (f := Ideal.Quotient.mk I)
      (fun i j hji ↦ by rw [map_apply, Ideal.Quotient.eq_zero_iff_mem]; exact hlow hji)
      fun i ↦ (hdiag i).map _
  have hval := GeneralLinearGroup.val_mk'' M hunit
  refine ⟨GeneralLinearGroup.mk'' M hunit, ?_, hval⟩
  rw [mem_upperTriangularCongruenceSubgroup_iff, hval]
  exact hlow

/-- If `I` lies in the Jacobson radical, a matrix whose entries below the diagonal lie in `I` and
whose diagonal entries are `≡ 1` modulo `I` is invertible, and lies in the upper-unitriangular
congruence subgroup modulo `I`. -/
theorem exists_mem_upperUnitriangularCongruenceSubgroup_coe_eq (hI : I ≤ Ring.jacobson R)
    {M : Matrix m m R} (hlow : ∀ ⦃i j : m⦄, j < i → M i j ∈ I) (hdiag : ∀ i, M i i - 1 ∈ I) :
    ∃ t ∈ upperUnitriangularCongruenceSubgroup m I, (t : Matrix m m R) = M := by
  have := isLocalHom_of_le_jacobson hI
  obtain ⟨t, -, rfl⟩ := exists_mem_upperTriangularCongruenceSubgroup_coe_eq hI hlow fun i ↦
    isUnit_of_map_unit (Ideal.Quotient.mk I) _ <| by
      rw [(Ideal.Quotient.mk_eq_one_iff_sub_mem (M i i)).2 (hdiag i)]
      exact isUnit_one
  exact ⟨t, mem_upperUnitriangularCongruenceSubgroup_iff.2 ⟨hlow, hdiag⟩, rfl⟩

/-- Over a commutative ring `R` with an ideal `I`, replacing column `j` of the identity matrix by
a column `c` whose `j`-th entry is a unit and whose entries below `j` lie in `I` produces an
element of `upperTriangularCongruenceSubgroup m I`.

Adapted from `src/Lib/LocalGL/Iwahori/SphericalExponents.lean` in `lsernau/grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC). -/
theorem exists_mem_upperTriangularCongruenceSubgroup_updateCol_one {c : m → R} {j : m}
    (hcj : IsUnit (c j)) (hc_below : ∀ r > j, c r ∈ I) :
    ∃ u ∈ upperTriangularCongruenceSubgroup m I, (u : Matrix m m R) = Matrix.updateCol 1 j c := by
  have hdet : IsUnit (Matrix.updateCol (1 : Matrix m m R) j c).det := by
    simpa [← Matrix.cramer_apply, Matrix.one_apply] using hcj
  refine ⟨GeneralLinearGroup.mk'' (Matrix.updateCol 1 j c) hdet, ?_, rfl⟩
  rw [mem_upperTriangularCongruenceSubgroup_iff]
  intro i l hli
  by_cases hlj : l = j
  · subst hlj; simpa [Matrix.updateCol_self] using hc_below i hli
  · simp [Matrix.updateCol_ne hlj, Matrix.one_apply_ne hli.ne']

/-- If `I` lies in the Jacobson radical, every diagonal entry of an element of the
upper-triangular congruence subgroup modulo `I` is a unit. -/
theorem isUnit_diag_of_mem_upperTriangularCongruenceSubgroup (hI : I ≤ Ring.jacobson R)
    {g : GL m R} (hg : g ∈ upperTriangularCongruenceSubgroup m I) (i : m) :
    IsUnit ((g : Matrix m m R) i i) :=
  have := isLocalHom_of_le_jacobson hI
  isUnit_of_map_unit (Ideal.Quotient.mk I) _ <| by
    rw [← UpperTriangularCongruenceSubgroup.diag_apply_val ⟨g, hg⟩]
    exact Units.isUnit _

/-- A block unitriangular matrix, for any ranking of the indices, that is upper triangular modulo
`I` is upper unitriangular modulo `I`. -/
theorem mem_upperUnitriangularCongruenceSubgroup_of_mem_unitriangularSubgroup {α : Type*}
    [LinearOrder α] {ν : m → α} {g : GL m R} (hg : g ∈ upperTriangularCongruenceSubgroup m I)
    (hgU : g ∈ unitriangularSubgroup ν R) : g ∈ upperUnitriangularCongruenceSubgroup m I :=
  mem_upperUnitriangularCongruenceSubgroup_iff.2
    ⟨mem_upperTriangularCongruenceSubgroup_iff.1 hg, fun i ↦ by
      simp [blockUnitriangular_iff_forall_le.1 ((mem_unitriangularSubgroup ν).1 hgU) i i le_rfl]⟩

/-- If `I` lies in the Jacobson radical, then the block diagonal part of an element of the
upper-triangular congruence subgroup modulo `I`, for any labelling `ν` of the indices, is again an
element of this subgroup. -/
theorem exists_mem_leviSubgroup_val_eq_blockDiagonalPart {α : Type*} [DecidableEq α]
    (hI : I ≤ Ring.jacobson R) {g : GL m R} (hg : g ∈ upperTriangularCongruenceSubgroup m I)
    (ν : m → α) :
    ∃ d ∈ leviSubgroup ν R ⊓ upperTriangularCongruenceSubgroup m I,
      d.val = g.val.blockDiagonalPart ν := by
  obtain ⟨d, hdI, hd⟩ := exists_mem_upperTriangularCongruenceSubgroup_coe_eq hI
    (M := g.val.blockDiagonalPart ν)
    (fun i j hij ↦ by
      rw [blockDiagonalPart_apply]
      split_ifs
      exacts [mem_upperTriangularCongruenceSubgroup_iff.1 hg hij, zero_mem I])
    fun i ↦ by
      rw [blockDiagonalPart_apply, ite_eq_left rfl]
      exact isUnit_diag_of_mem_upperTriangularCongruenceSubgroup hI hg i
  exact ⟨d, ⟨(mem_leviSubgroup ν).2 fun i j hij ↦ by
    rw [hd, blockDiagonalPart_apply, ite_eq_right hij], hdI⟩, hd⟩

/-- **Conjugacy under the Levi part.** Let `I` be an ideal of `R` in the Jacobson radical, and let
`B` be the image in `GL_m(S)` of the invertible matrices over `R` which are upper triangular modulo
`I`. If two elements `a` and `a'` of a block diagonal Levi subgroup `M` are `σ`-conjugate by an
element of `B`, then they are `σ`-conjugate by an element of `M ∩ B`. The labelling which defines
`M` is arbitrary. -/
theorem exists_mem_leviSubgroup_mul_mul_inv_eq {α S : Type*} [CommRing S] [Algebra R S]
    {σ : S →+* S} {ν : m → α} (hI : I ≤ Ring.jacobson R) {g a a' : GL m S}
    (hg : g ∈ (upperTriangularCongruenceSubgroup m I).map (GeneralLinearGroup.map (algebraMap R S)))
    (ha : a ∈ leviSubgroup ν S) (ha' : a' ∈ leviSubgroup ν S)
    (h : g * a * (GeneralLinearGroup.map σ g)⁻¹ = a') :
    ∃ d ∈ leviSubgroup ν S ⊓
        (upperTriangularCongruenceSubgroup m I).map (GeneralLinearGroup.map (algebraMap R S)),
      d * a * (GeneralLinearGroup.map σ d)⁻¹ = a' := by
  classical
  obtain ⟨g, hg, rfl⟩ := hg
  -- the element `d` is the block diagonal part of `g`
  obtain ⟨d, ⟨hdν, hdI⟩, hd⟩ := exists_mem_leviSubgroup_val_eq_blockDiagonalPart hI hg ν
  refine ⟨GeneralLinearGroup.map (algebraMap R S) d,
    ⟨map_mem_leviSubgroup _ hdν, Subgroup.mem_map_of_mem _ hdI⟩, ?_⟩
  rw [mul_inv_eq_iff_eq_mul] at h ⊢
  have hdS : (GeneralLinearGroup.map (algebraMap R S) d).val =
      (GeneralLinearGroup.map (algebraMap R S) g).val.blockDiagonalPart ν := by
    rw [GeneralLinearGroup.val_map_apply, GeneralLinearGroup.val_map_apply, hd,
      blockDiagonalPart_map _ _ (map_zero _)]
  have hσd : (GeneralLinearGroup.map σ (GeneralLinearGroup.map (algebraMap R S) d)).val =
      (GeneralLinearGroup.map σ (GeneralLinearGroup.map (algebraMap R S) g)).val.blockDiagonalPart
        ν := by
    rw [GeneralLinearGroup.val_map_apply, GeneralLinearGroup.val_map_apply σ, hdS,
      blockDiagonalPart_map _ _ (map_zero _)]
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, hdS, hσd,
    ← blockDiagonalPart_mul_of_blockDiagonalPart_eq_right
      (blockDiagonalPart_eq_of_mem_leviSubgroup ν ha),
    ← blockDiagonalPart_mul_of_blockDiagonalPart_eq_left
      (blockDiagonalPart_eq_of_mem_leviSubgroup ν ha'), ← Units.val_mul, h, Units.val_mul]

open OrderDual in
/-- **The Iwahori factorization along a labelling of the indices.** Let `I` lie in the Jacobson
radical, let `g` be an element of the upper-triangular congruence subgroup modulo `I`, and let `ν`
be any labelling of the indices by a linear order. Then `g = l * h` for elements `l` and `h` of the
same subgroup such that `l` is block lower unitriangular and `h` is block upper triangular for
`ν`: the entries of `l - 1` are zero at `(i, j)` unless `ν j < ν i`, and those of `h` are zero
unless `ν i ≤ ν j`. The labelling need not be monotone or injective. -/
theorem exists_eq_blockUnitriangular_mul_blockTriangular {α : Type*} [LinearOrder α]
    (hI : I ≤ Ring.jacobson R) {g : GL m R} (hg : g ∈ upperTriangularCongruenceSubgroup m I)
    (ν : m → α) :
    ∃ l ∈ upperTriangularCongruenceSubgroup m I, ∃ h ∈ upperTriangularCongruenceSubgroup m I,
      l.val.BlockUnitriangular (toDual ∘ ν) ∧ h.val.BlockTriangular ν ∧ g = l * h := by
  have hdiag := isUnit_diag_of_mem_upperTriangularCongruenceSubgroup hI hg
  have := isLocalHom_of_le_jacobson hI
  have hlow := mem_upperTriangularCongruenceSubgroup_iff.1 hg
  -- The principal blocks of `g` have unit determinants: modulo `I` they are upper triangular, with
  -- units on the diagonal.
  obtain ⟨P, hP, hPg⟩ := exists_blockUnitriangular_mul_blockTriangular (b := ν) g.val fun i ↦
    isUnit_det_of_isUpperTriangular_map (f := Ideal.Quotient.mk I) (fun a b hab ↦ by
      rw [map_apply, toBlock_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact hlow hab) fun a ↦ by
        rw [toBlock_apply]
        exact (hdiag a).map _
  obtain ⟨p, rfl⟩ : IsUnit P := (isUnit_iff_isUnit_det P).2 hP.isUnit_det
  have hp : p ∈ upperTriangularCongruenceSubgroup m I := by
    refine mem_upperTriangularCongruenceSubgroup_iff.2 fun i j hij ↦ ?_
    -- Induct on the column `j`. The entry of `p * g` at `(i, j)` vanishes, and all its summands
    -- except `p i j * g j j` lie in `I`.
    induction j using WellFoundedLT.induction with | ind j ih
    by_cases hν : ν j < ν i
    · have h := hPg hν
      rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h
      refine (Ideal.mul_unit_mem_iff_mem I (hdiag j)).1 ?_
      rw [eq_neg_of_add_eq_zero_left h]
      refine neg_mem (sum_mem fun k hk ↦ ?_)
      rcases (Finset.ne_of_mem_erase hk).lt_or_gt with hkj | hkj
      · exact Ideal.mul_mem_right _ _ (ih k hkj (hkj.trans hij))
      · exact Ideal.mul_mem_left _ _ (hlow hkj)
    · rw [blockUnitriangular_iff_forall_le.1 hP i j (toDual_le_toDual.2 (not_lt.1 hν)),
        one_apply_ne hij.ne']
      exact zero_mem I
  refine ⟨p⁻¹, inv_mem hp, p * g, mul_mem hp hg, ?_, by rwa [Units.val_mul],
    (inv_mul_cancel_left p g).symm⟩
  simpa [coe_units_inv] using hP.inv

open OrderDual in
/-- **The Iwahori factorization.** If `I` lies in the Jacobson radical, every element `g` of the
upper-triangular congruence subgroup modulo `I` is `u * l` with `u` upper unitriangular and
`l = u⁻¹ * g` lower triangular. For the Iwahori subgroup of `GL_m` over the valuation ring of a
nonarchimedean local field this writes it as the product of its upper-unitriangular and its
lower-triangular parts. -/
theorem exists_mem_upperUnitriangularGroup_isLowerTriangular_inv_mul (hI : I ≤ Ring.jacobson R)
    {g : GL m R} (hg : g ∈ upperTriangularCongruenceSubgroup m I) :
    ∃ u ∈ upperUnitriangularGroup m R, ((u⁻¹ * g : GL m R) : Matrix m m R).IsLowerTriangular := by
  -- This is the factorization along the reversed order of the indices.
  obtain ⟨u, -, l, -, hu, hl, rfl⟩ := exists_eq_blockUnitriangular_mul_blockTriangular hI hg toDual
  refine ⟨u, UpperUnitriangularGroup.mem_iff.2 <| (isUpperUnitriangular_iff _).2
    ⟨fun _ _ hji ↦ hu.blockTriangular (toDual_lt_toDual.2 (toDual_lt_toDual.2 hji)),
      fun i ↦ (hu.apply_of_eq rfl).trans (one_apply_eq i)⟩, ?_⟩
  rwa [inv_mul_cancel_left]

/-- **The Iwahori factorization of a principal congruence subgroup.** If `I` lies in the Jacobson
radical and `g` is congruent to `1` modulo `I`, then the upper unitriangular factor `u` of `g`, and
with it the lower triangular factor `u⁻¹ * g`, is congruent to `1` modulo `I`. -/
theorem exists_mem_ker_map_quotientMk_isLowerTriangular_inv_mul (hI : I ≤ Ring.jacobson R)
    {g : GL m R} (hg : g ∈ (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk I)).ker) :
    ∃ u ∈ upperUnitriangularGroup m R,
      u ∈ (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk I)).ker ∧
        ((u⁻¹ * g : GL m R) : Matrix m m R).IsLowerTriangular := by
  have hg' := GeneralLinearGroup.mem_ker_map_quotientMk_iff I |>.1 hg
  obtain ⟨u, hu, hl⟩ := exists_mem_upperUnitriangularGroup_isLowerTriangular_inv_mul hI
    (g := g) (mem_upperTriangularCongruenceSubgroup_iff.2 fun i j hji ↦ by
      simpa [one_apply_ne hji.ne'] using hg' i j)
  refine ⟨u, hu, ?_, hl⟩
  -- Modulo `I` the lower triangular matrix `u⁻¹ g` is the upper unitriangular matrix `u⁻¹`.
  have hmap (i j : m) : ((u⁻¹ * g : GL m R) : Matrix m m R) i j - (u⁻¹ : GL m R) i j ∈ I := by
    have h : GeneralLinearGroup.map (Ideal.Quotient.mk I) (u⁻¹ * g) =
        GeneralLinearGroup.map (Ideal.Quotient.mk I) u⁻¹ := by
      rw [map_mul, MonoidHom.mem_ker.1 hg, mul_one]
    have hij := congr_arg (fun x : GL m (R ⧸ I) ↦ (x : Matrix m m (R ⧸ I)) i j) h
    simp only [GeneralLinearGroup.map_apply] at hij
    exact Ideal.Quotient.eq.1 hij
  have hu' := (isUpperUnitriangular_iff _).1 (UpperUnitriangularGroup.mem_iff.1 (inv_mem hu))
  rw [← inv_mem_iff, GeneralLinearGroup.mem_ker_map_quotientMk_iff]
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · simpa [hl hij, one_apply_ne hij.ne, -coe_units_inv] using hmap i j
  · simp [hu'.2 i, -coe_units_inv]
  · simp [hu'.1 hji, one_apply_ne hji.ne', -coe_units_inv]

/-- Every diagonal matrix of units lies in the upper-triangular congruence subgroup modulo `I`. -/
theorem diagGL_mem_upperTriangularCongruenceSubgroup (d : m → Rˣ) :
    GeneralLinearGroup.diagonal d ∈ upperTriangularCongruenceSubgroup m I :=
  mem_upperTriangularCongruenceSubgroup_iff.mpr fun _ _ hji ↦ by simp [hji.ne']

/-- Every invertible scalar matrix is upper triangular modulo `I`. -/
theorem scalar_mem_upperTriangularCongruenceSubgroup (u : Rˣ) :
    GeneralLinearGroup.scalar m u ∈ upperTriangularCongruenceSubgroup m I := by
  rw [← diagGL_const]
  exact diagGL_mem_upperTriangularCongruenceSubgroup _

variable (m I) in
/-- The upper-triangular congruence subgroup contains the centre of `GL_m(R)`. -/
theorem center_le_upperTriangularCongruenceSubgroup :
    Subgroup.center (GL m R) ≤ upperTriangularCongruenceSubgroup m I := by
  rw [GeneralLinearGroup.center_eq_range_scalar]
  rintro _ ⟨u, rfl⟩
  exact scalar_mem_upperTriangularCongruenceSubgroup u

/-- The diagonal of a scalar matrix modulo `I` is constant at the reduced unit. -/
@[simp]
theorem UpperTriangularCongruenceSubgroup.diag_scalar (u : Rˣ) :
    diag I ⟨GeneralLinearGroup.scalar m u, scalar_mem_upperTriangularCongruenceSubgroup u⟩ =
      fun _ ↦ Units.map (Ideal.Quotient.mk I).toMonoidHom u := by
  ext i
  simp [GeneralLinearGroup.coe_scalar]

/-- Dividing an element `g` of the upper-triangular congruence subgroup modulo `I` on the left by
`GeneralLinearGroup.diagonal d` lands in the upper-unitriangular congruence subgroup modulo `I` iff
the diagonal of `g`
is congruent to `d` modulo `I`. -/
theorem inv_diagGL_mul_mem_upperUnitriangularCongruenceSubgroup_iff {g : GL m R}
    (hg : g ∈ upperTriangularCongruenceSubgroup m I) {d : m → Rˣ} :
    (GeneralLinearGroup.diagonal d)⁻¹ * g ∈ upperUnitriangularCongruenceSubgroup m I ↔
      ∀ i, (g : Matrix m m R) i i - (d i : R) ∈ I := by
  rw [mem_upperUnitriangularCongruenceSubgroup_iff]
  have hlow : ∀ ⦃i j : m⦄, j < i → (((GeneralLinearGroup.diagonal d)⁻¹ *
      g : GL m R) : Matrix m m R) i j ∈ I := by
    intro i j hji
    rw [Units.val_mul, ← map_inv, GeneralLinearGroup.coe_diagonal_apply, Matrix.diagonal_mul]
    exact Ideal.mul_mem_left _ _ (mem_upperTriangularCongruenceSubgroup_iff.mp hg hji)
  refine ⟨fun ⟨_, hdiag⟩ i ↦ ?_, fun hd ↦ ⟨hlow, fun i ↦ ?_⟩⟩
  · have h := Ideal.mul_mem_left I (d i : R) (hdiag i)
    simpa [← map_inv, Matrix.diagonal_mul, mul_sub, ← mul_assoc] using h
  · have h := Ideal.mul_mem_left I ((d i)⁻¹ : Rˣ) (hd i)
    simpa [← map_inv, Matrix.diagonal_mul, mul_sub] using h

/-- If `I` lies in the Jacobson radical, then every element of the upper-triangular congruence
subgroup modulo `I` is the product of an element of the upper-unitriangular congruence subgroup and
an invertible diagonal matrix. -/
theorem exists_eq_mul_diagGL_of_mem_upperTriangularCongruenceSubgroup (hI : I ≤ Ring.jacobson R)
    {g : GL m R} (hg : g ∈ upperTriangularCongruenceSubgroup m I) :
    ∃ u ∈ upperUnitriangularCongruenceSubgroup m I, ∃ d : m → Rˣ,
      g = u * GeneralLinearGroup.diagonal d := by
  -- Extract the diagonal of the inverse to put the unitriangular factor on the left.
  have hg' := inv_mem hg
  let d := fun i ↦ (isUnit_diag_of_mem_upperTriangularCongruenceSubgroup hI hg' i).unit
  have hu : (GeneralLinearGroup.diagonal d)⁻¹ * g⁻¹ ∈ upperUnitriangularCongruenceSubgroup m I := by
    refine (inv_diagGL_mul_mem_upperUnitriangularCongruenceSubgroup_iff hg').mpr fun i ↦ ?_
    simp [d, IsUnit.unit_spec]
  exact ⟨_, inv_mem hu, d⁻¹, by simp⟩

end TauCeti
