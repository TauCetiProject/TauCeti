/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `Matrix.GeneralLinearGroup.diagonal` supplies the diagonal section below.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
-- The upper-unitriangular subgroup is the kernel of the diagonal projection.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic

/-!
# Upper-triangular general linear groups

For a commutative ring `R` and a ranking `b : m → α` of the indices by a linear order, the
invertible matrices that are block upper triangular for `b` (`Matrix.BlockTriangular`) form a
subgroup of `GL m R`. The upper-triangular general linear group is the case `b = id`: it consists
of the invertible upper-triangular matrices over `R`. Reading off the diagonal defines a group
homomorphism

```text
B_m(R) → (m → Rˣ).
```

Its kernel is exactly the upper-unitriangular subgroup. The specialization to `m = Fin 2` is
`TauCeti.GL2Borel`; its pair-valued diagonal coordinates and its representation-theoretic API are
defined in `TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel`.

## Main declarations

* `TauCeti.blockTriangularGroup`: the subgroup of block upper triangular elements of `GL m R`
  for a ranking `b : m → α`.
* `TauCeti.upperTriangularGroup`: the subgroup of upper-triangular elements of `GL m R`, the
  block triangular group of the identity ranking.
* `TauCeti.val_inv_apply_self_of_mem_blockTriangularGroup`: for an injective ranking, the
  diagonal of the inverse is the inverse of the diagonal.
* `TauCeti.upperTriangularGroup_le_blockTriangularGroup`: for a monotone ranking, upper-triangular
  matrices are block upper triangular.
* `TauCeti.UpperTriangularGroup.mem_comap_toGL_iff`: its preimage in `SL m R` consists of the
  upper-triangular determinant-one matrices.
* `TauCeti.UpperTriangularGroup.diag`: the diagonal homomorphism to `m → Rˣ`.
* `TauCeti.UpperTriangularGroup.det_coe_eq_prod_diag`: the determinant is the product of the
  diagonal units.
* `TauCeti.diagGL_mem_upperTriangularGroup`: invertible diagonal matrices are upper triangular.
* `TauCeti.diagGL_mul_mem_upperTriangularGroup`: the product of an invertible diagonal matrix and an
  upper-unitriangular matrix is upper triangular.
* `TauCeti.UpperTriangularGroup.diagonalHom`: the section of `diag` by diagonal matrices.
* `TauCeti.UpperTriangularGroup.exists_det_eq_one_map_inv_mul_mul_map_mem`:
  a triangularizing basis can be rescaled to have determinant one.
* `TauCeti.UpperTriangularGroup.ker_diag`: identification of the diagonal kernel.
* `TauCeti.UpperTriangularGroup.le_normalizer_upperUnitriangularGroup`: the upper-triangular
  group normalizes the upper-unitriangular group.
* `Module.Basis.eq_one_of_toMatrix_mem_upperUnitriangularGroup_of_reindex_toDual`:
  an automorphism that is upper unitriangular in an ordered basis and upper triangular in the
  reversed order is the identity.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.
* T. A. Springer, *Linear Algebraic Groups*, §2.4.
-/

public section

namespace TauCeti

open Matrix

universe u v

section BlockTriangular

variable {m α : Type*} [Fintype m] [DecidableEq m] [LinearOrder α] (R : Type*) [CommRing R]

/-- The subgroup of `GL m R` of matrices that are block upper triangular for the ranking
`b : m → α`: the `(i, j)` entry vanishes whenever `b j < b i`. -/
def blockTriangularGroup (b : m → α) : Subgroup (GL m R) where
  carrier := {g | (g : Matrix m m R).BlockTriangular b}
  one_mem' := Matrix.blockTriangular_one
  mul_mem' hg hh := hg.mul hh
  inv_mem' {g} hg := by
    simpa only [Set.mem_ofPred_eq, Matrix.coe_units_inv] using
      Matrix.blockTriangular_inv_of_blockTriangular hg

variable {R} in
/-- Membership in the block triangular group: the matrix is block upper triangular. -/
@[simp]
theorem mem_blockTriangularGroup_iff {b : m → α} {g : GL m R} :
    g ∈ blockTriangularGroup R b ↔ (g : Matrix m m R).BlockTriangular b :=
  Iff.rfl

/-- A block triangular group element for an injective ranking has nonzero diagonal
entries: its determinant is the product of its diagonal entries
(`Matrix.BlockTriangular.det_eq_prod_diag`), and the determinant of a group element is
a unit. This is the bridge from `TauCeti.blockTriangularGroup` membership to the
nonvanishing hypothesis `hd` of `Matrix.BlockTriangular.principalMinorProd_eq_diagChar`. -/
theorem apply_self_ne_zero_of_mem_blockTriangularGroup [Nontrivial R] {b : m → α} {g : GL m R}
    (hg : g ∈ blockTriangularGroup R b) (ho : Function.Injective b) (a : m) :
    (g : Matrix m m R) a a ≠ 0 := by
  have hdet : (g : Matrix m m R).det = ∏ i, (g : Matrix m m R) i i :=
    (mem_blockTriangularGroup_iff.mp hg).det_eq_prod_diag ho
  intro ha
  apply (g.isUnit.map Matrix.detMonoidHom).ne_zero
  rw [Matrix.coe_detMonoidHom, hdet]
  exact Finset.prod_eq_zero (Finset.mem_univ a) ha

/-- For an injective ranking, the diagonal entries of the inverse of an element of the block
triangular group are the inverses of its diagonal entries. -/
theorem val_inv_apply_self_of_mem_blockTriangularGroup {K : Type*} [Field K] {b : m → α}
    (ho : Function.Injective b) {g : GL m K} (hg : g ∈ blockTriangularGroup K b) (a : m) :
    (↑g⁻¹ : Matrix m m K) a a = ((g : Matrix m m K) a a)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  simpa only [Matrix.coe_units_inv, Pi.mul_apply, Pi.one_apply, Matrix.diag_apply] using
    congrFun ((mem_blockTriangularGroup_iff.1 hg).diag_inv_mul_diag ho
      ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)) a

/-- Every invertible matrix is block upper triangular when all indices have the same rank. -/
@[simp]
theorem blockTriangularGroup_const (a : α) : blockTriangularGroup R (fun _ : m ↦ a) = ⊤ :=
  top_unique fun _ _ ↦ by
    rw [mem_blockTriangularGroup_iff, Matrix.BlockTriangular]
    exact fun _ _ h ↦ (lt_irrefl _ h).elim

variable {R} {τ : m → α}

/-- A transported triangular basis change preserves block triangularity. -/
theorem _root_.RingHom.blockTriangular_map_conj {S : Type*} [Semiring S]
    (f : R →+* S) {d : GL m R} (hd : d ∈ blockTriangularGroup R τ)
    {A : Matrix m m S} (hA : A.BlockTriangular τ) :
    (d.val.map f * A * d⁻¹.val.map f).BlockTriangular τ := by
  exact (((mem_blockTriangularGroup_iff.mp hd).map f).mul hA).mul
    ((mem_blockTriangularGroup_iff.mp ((blockTriangularGroup R τ).inv_mem hd)).map f)

end BlockTriangular

variable (m : Type*) [Fintype m] [LinearOrder m] (R : Type u) [CommRing R]

/-- The upper-triangular subgroup of `GL_m(R)` for a finite linearly ordered index type `m`: the
block triangular group of the identity ranking. -/
def upperTriangularGroup : Subgroup (GL m R) :=
  blockTriangularGroup R (id : m → m)

variable {m R} in
/-- For monotone `b : m → α`, every upper-triangular matrix in `GL m R` is block upper triangular
for `b`. -/
theorem upperTriangularGroup_le_blockTriangularGroup {α : Type*} [LinearOrder α] {b : m → α}
    (hb : Monotone b) :
    upperTriangularGroup m R ≤ blockTriangularGroup R b :=
  fun _ hg ↦ mem_blockTriangularGroup_iff.mpr fun _ _ hji ↦
    mem_blockTriangularGroup_iff.mp hg (hb.reflect_lt hji)

namespace UpperTriangularGroup

variable {m R}

/-- Membership in the upper-triangular group means that the underlying matrix is upper
triangular. -/
@[simp]
theorem mem_iff {g : GL m R} :
    g ∈ upperTriangularGroup m R ↔ (g : Matrix m m R).IsUpperTriangular :=
  Iff.rfl

end UpperTriangularGroup

variable {m R} in
/-- Strictly increasing rankings yield the ordinary upper-triangular group. -/
@[simp]
theorem blockTriangularGroup_eq_upperTriangularGroup_of_strictMono {α : Type*} [LinearOrder α]
    {b : m → α} (hb : StrictMono b) : blockTriangularGroup R b = upperTriangularGroup m R := by
  refine le_antisymm (fun g hg ↦ ?_) (upperTriangularGroup_le_blockTriangularGroup hb.monotone)
  rw [UpperTriangularGroup.mem_iff, Matrix.IsUpperTriangular, Matrix.BlockTriangular]
  rw [mem_blockTriangularGroup_iff, Matrix.BlockTriangular] at hg
  exact fun _ _ h ↦ hg (hb h)

namespace UpperTriangularGroup

variable {m R}

/-- The matrix underlying an element of the upper-triangular group is upper triangular. -/
theorem isUpperTriangular (g : upperTriangularGroup m R) :
    ((g : GL m R) : Matrix m m R).IsUpperTriangular :=
  g.property

/-- A determinant-one matrix lies in the preimage of the upper-triangular group exactly when it
is upper triangular. -/
theorem mem_comap_toGL_iff {s : Matrix.SpecialLinearGroup m R} :
    s ∈ (upperTriangularGroup m R).comap Matrix.SpecialLinearGroup.toGL ↔
      (s : Matrix m m R).IsUpperTriangular := by
  rw [Subgroup.mem_comap, mem_iff, Matrix.SpecialLinearGroup.coe_GL_coe_matrix]

/-- Apply a ring homomorphism entrywise to an invertible upper-triangular matrix. -/
def map {S : Type v} [CommRing S] (phi : R →+* S) :
    upperTriangularGroup m R →* upperTriangularGroup m S :=
  ((Matrix.GeneralLinearGroup.map phi).domRestrict (upperTriangularGroup m R)).codRestrict
    (upperTriangularGroup m S) fun g ↦ mem_iff.mpr ((isUpperTriangular g).map phi)

/-- The matrix underlying an entrywise-mapped upper-triangular element is the entrywise map of
its underlying matrix. -/
@[simp]
theorem coe_map {S : Type v} [CommRing S] (phi : R →+* S)
    (g : upperTriangularGroup m R) :
    ((map phi g : upperTriangularGroup m S) : GL m S) =
      Matrix.GeneralLinearGroup.map phi (g : GL m R) :=
  by rfl

/-- Entrywise application of a ring homomorphism to an upper-triangular matrix. -/
theorem map_apply {S : Type v} [CommRing S] (phi : R →+* S)
    (g : upperTriangularGroup m R) (i j : m) :
    ((map phi g : upperTriangularGroup m S) : GL m S) i j =
      phi (((g : upperTriangularGroup m R) : GL m R) i j) := by
  rw [coe_map, Matrix.GeneralLinearGroup.map_apply]

/-- Entrywise mapping along the identity ring homomorphism is the identity. -/
@[simp]
theorem map_id :
    map (m := m) (RingHom.id R) = MonoidHom.id (upperTriangularGroup m R) := by
  ext x i j
  simp only [map_apply, RingHom.id_apply, MonoidHom.id_apply]

/-- Successive entrywise maps agree with mapping along the composite ring homomorphism. -/
@[simp]
theorem map_comp {S T : Type*} [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) :
    map (m := m) (g.comp f) = (map (m := m) g).comp (map (m := m) f) := by
  ext x i j
  simp only [map_apply, RingHom.coe_comp, Function.comp_apply, MonoidHom.coe_comp]

/-- The diagonal projection from the upper-triangular group to the coordinatewise unit group.

Reading off the diagonal is multiplicative on upper-triangular matrices, so it is a homomorphism
to `m → R`; `MonoidHom.toHomUnits` lifts it to the units of that product ring because the source
is a group, and `MulEquiv.piUnits` distributes those units over the product. -/
def diag : upperTriangularGroup m R →* (m → Rˣ) :=
  MulEquiv.piUnits.toMonoidHom.comp <| MonoidHom.toHomUnits
    { toFun := fun g i ↦ ((g : GL m R) : Matrix m m R) i i
      map_one' := by
        funext i
        simp
      map_mul' := fun g h ↦ funext fun i ↦
        congrFun (Matrix.IsUpperTriangular.diag_mul (isUpperTriangular g) (isUpperTriangular h))
          i }

/-- The value in `R` of the `i`-th coordinate of `diag g` is the `i`-th diagonal entry of `g`. -/
@[simp]
theorem diag_apply_val (g : upperTriangularGroup m R) (i : m) :
    ((diag g i : Rˣ) : R) = ((g : GL m R) : Matrix m m R) i i := by
  simp [diag]

/-- The determinant of an invertible upper-triangular matrix is the product of its diagonal
units. -/
theorem det_coe_eq_prod_diag (g : upperTriangularGroup m R) :
    GeneralLinearGroup.det (g : GL m R) = ∏ i, diag g i := by
  ext
  rw [GeneralLinearGroup.val_det_apply, Units.coe_prod,
    Matrix.det_of_isUpperTriangular (isUpperTriangular g)]
  simp

/-- An invertible diagonal matrix is upper triangular. -/
theorem _root_.TauCeti.diagGL_mem_upperTriangularGroup (t : m → Rˣ) :
    GeneralLinearGroup.diagonal t ∈ upperTriangularGroup m R := by
  rw [mem_iff, GeneralLinearGroup.coe_diagonal_apply]
  exact blockTriangular_diagonal _

/-- The diagonal matrices give a homomorphic section of the diagonal projection. -/
def diagonalHom : (m → Rˣ) →* upperTriangularGroup m R :=
  (GeneralLinearGroup.diagonal (R := R) (n := m)).codRestrict (upperTriangularGroup m R)
      diagGL_mem_upperTriangularGroup

/-- The element of `GL` underlying `diagonalHom t` is `GeneralLinearGroup.diagonal t`. -/
@[simp]
theorem coe_diagonalHom (t : m → Rˣ) :
    ((diagonalHom t : upperTriangularGroup m R) : GL m R) = GeneralLinearGroup.diagonal t := by
  rw [diagonalHom, MonoidHom.codRestrict_apply]

/-- Diagonal matrices form a section of the diagonal projection. -/
@[simp]
theorem diag_diagonalHom (t : m → Rˣ) : diag (diagonalHom t) = t := by
  funext i
  apply Units.ext
  simp

/-- A triangularizing change of basis can be chosen with determinant one. Rescaling one
column by the inverse determinant preserves the upper-triangular subgroup. -/
theorem exists_det_eq_one_map_inv_mul_mul_map_mem {Q ι : Type*} [CommRing Q]
    [Fintype ι] [LinearOrder ι] (f : R →+* Q) (M : GL ι Q) (P : GL ι R)
    (h : (Matrix.GeneralLinearGroup.map f P)⁻¹ * M *
      Matrix.GeneralLinearGroup.map f P ∈ upperTriangularGroup ι Q) :
    ∃ P' : GL ι R, Matrix.GeneralLinearGroup.det P' = 1 ∧
      (Matrix.GeneralLinearGroup.map f P')⁻¹ * M *
        Matrix.GeneralLinearGroup.map f P' ∈ upperTriangularGroup ι Q := by
  obtain ⟨u, hu⟩ := exists_det_mul_diagGL_eq_one P
  let D : upperTriangularGroup ι R := diagonalHom u
  refine ⟨P * D, by simpa only [D, coe_diagonalHom] using hu, ?_⟩
  · have hD : Matrix.GeneralLinearGroup.map f (D : GL ι R) ∈
        upperTriangularGroup ι Q := (map f D).property
    rw [map_mul, _root_.mul_inv_rev]
    simpa only [mul_assoc] using
      (upperTriangularGroup ι Q).mul_mem
        ((upperTriangularGroup ι Q).mul_mem ((upperTriangularGroup ι Q).inv_mem hD) h) hD

/-- The diagonal projection is surjective. -/
theorem diag_surjective : Function.Surjective (diag (m := m) (R := R)) :=
  fun t ↦ ⟨diagonalHom t, diag_diagonalHom t⟩

/-- The upper-unitriangular group is a subgroup of the upper-triangular group. -/
theorem upperUnitriangularGroup_le_upperTriangularGroup :
    upperUnitriangularGroup m R ≤ upperTriangularGroup m R :=
  fun _ hg ↦ mem_iff.mpr (UpperUnitriangularGroup.mem_iff.mp hg).isUpperTriangular

/-- The product of an invertible diagonal matrix and an upper-unitriangular matrix is upper
triangular. -/
theorem _root_.TauCeti.diagGL_mul_mem_upperTriangularGroup (t : m → Rˣ) {u : GL m R}
    (hu : u ∈ upperUnitriangularGroup m R) :
    GeneralLinearGroup.diagonal t * u ∈ upperTriangularGroup m R :=
  mul_mem (diagGL_mem_upperTriangularGroup t) (upperUnitriangularGroup_le_upperTriangularGroup hu)

/-- The diagonal projection equals one exactly on elements whose underlying matrix is
upper-unitriangular. -/
@[simp]
theorem diag_eq_one_iff {g : upperTriangularGroup m R} :
    diag g = 1 ↔ (g : GL m R) ∈ upperUnitriangularGroup m R := by
  constructor
  · intro hg
    apply UpperUnitriangularGroup.mem_iff.mpr
    rw [Matrix.isUpperUnitriangular_def]
    refine ⟨isUpperTriangular g, fun i ↦ ?_⟩
    have hi := congrFun hg i
    simpa only [diag_apply_val, Pi.one_apply, Units.val_one] using congrArg Units.val hi
  · intro hg
    funext i
    apply Units.ext
    simpa only [diag_apply_val, Pi.one_apply, Units.val_one] using
      UpperUnitriangularGroup.apply_diag ⟨(g : GL m R), hg⟩ i

/-- The kernel of the diagonal projection is the upper-unitriangular subgroup, viewed inside the
upper-triangular group. -/
theorem ker_diag :
    (diag (m := m) (R := R)).ker =
      (upperUnitriangularGroup m R).subgroupOf (upperTriangularGroup m R) := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, diag_eq_one_iff]

variable (m R) in
/-- The upper-triangular group normalizes the upper-unitriangular group. -/
theorem le_normalizer_upperUnitriangularGroup :
    upperTriangularGroup m R ≤
      Subgroup.normalizer (upperUnitriangularGroup m R : Set (GL m R)) := by
  rw [← Subgroup.normal_subgroupOf_iff_le_normalizer
    upperUnitriangularGroup_le_upperTriangularGroup, ← ker_diag]
  exact MonoidHom.normal_ker _

/-- Removing an invertible diagonal factor on the right of an upper-triangular matrix gives an
upper-unitriangular matrix exactly when the factor equals its diagonal projection. -/
theorem mul_inv_diagGL_mem_upperUnitriangularGroup_iff (g : upperTriangularGroup m R)
    (d : m → Rˣ) :
    (g : GL m R) * (GeneralLinearGroup.diagonal d)⁻¹ ∈ upperUnitriangularGroup m R ↔ diag g =
        d := by
  simpa only [Subgroup.coe_mul, Subgroup.coe_inv, coe_diagonalHom, map_mul, map_inv,
    diag_diagonalHom, mul_inv_eq_one] using
    (diag_eq_one_iff (g := g * (diagonalHom d)⁻¹)).symm

end UpperTriangularGroup

end TauCeti

namespace Module.Basis

open TauCeti

variable {m : Type*} [Fintype m] [LinearOrder m] {R : Type*} [CommRing R]
  {N : Type*} [AddCommGroup N] [Module R N]

/-- A linear automorphism whose matrix is upper unitriangular in an ordered basis and upper
triangular in the reversed order is the identity. -/
theorem eq_one_of_toMatrix_mem_upperUnitriangularGroup_of_reindex_toDual
    (b : Module.Basis m R N) {g : LinearMap.GeneralLinearGroup R N}
    (hU : Units.map (LinearMap.toMatrixAlgEquiv b).toMulEquiv g ∈ upperUnitriangularGroup m R)
    (hT : Units.map (LinearMap.toMatrixAlgEquiv (b.reindex OrderDual.toDual)).toMulEquiv g ∈
      upperTriangularGroup mᵒᵈ R) :
    g = 1 := by
  rw [UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def] at hU
  rw [UpperTriangularGroup.mem_iff] at hT
  simp only [Units.coe_map, MonoidHom.coe_ofClass, MulEquiv.coe_mk, AlgEquiv.toEquiv_eq_coe,
    EquivLike.coe_coe] at hU hT
  have hmat : LinearMap.toMatrixAlgEquiv b (g : LinearMap.GeneralLinearGroup R N) = 1 := by
    ext r s
    rcases lt_trichotomy r s with hrs | rfl | hrs
    · have := @hT (OrderDual.toDual r) (OrderDual.toDual s) (OrderDual.toDual_lt_toDual.2 hrs)
      rw [LinearMap.toMatrixAlgEquiv_apply, reindex_apply, repr_reindex_apply] at this
      rw [LinearMap.toMatrixAlgEquiv_apply, Matrix.one_apply_ne hrs.ne]
      simpa using this
    · rw [hU.2 r, Matrix.one_apply_eq]
    · rw [hU.1 hrs, Matrix.one_apply_ne hrs.ne']
  refine Units.ext ?_
  rw [Units.val_one, ← (LinearMap.toMatrixAlgEquiv b).injective.eq_iff, hmat, map_one]

end Module.Basis
