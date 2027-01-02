/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `TauCeti.GL2Borel`, its normal form `TauCeti.GL2Borel.mk` and the Weyl element
-- `TauCeti.GL2WeylElement` occur in the statements below.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Bruhat
-- `Subgroup.center (GL (Fin 2) R)` occurs in the statements below, and
-- `Matrix.GeneralLinearGroup.center_eq_range_scalar` identifies it with the scalar matrices.
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
-- `TauCeti.leftCornerGL` and `TauCeti.columnRowFixingSubgroup` occur in the statements below.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Corner
-- `LinearMap.pairingChar` occurs in the definition of `TauCeti.mirabolicGL.unipotentChar`.
public import TauCeti.Algebra.Group.AddSubgroup.CharacterAnnihilator
-- `TauCeti.embRowStabilizer` occurs in the definition of `TauCeti.mirabolicGL.rowStabilizer`.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.EmbRowStabilizer
-- `TauCeti.AffineGroup` occurs in the statements below.
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MulVec
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonzeroVectors

/-!
# The mirabolic subgroup of the general linear group

The **mirabolic subgroup** `P` of `GL₂(R)` consists of the invertible matrices whose lower row is
`(0, 1)`, that is, the matrices `!![a, b; 0, 1]` with `a` a unit. It is the stabiliser of the
linear form `(x, y) ↦ y`, and `!![a, b; 0, 1]` acts on the column vectors `(x, 1)` by the affine
map `x ↦ a x + b`; this identifies `P` with the affine group `R ⋊ Rˣ` of the line. Over
`R = ℚ_p` it is the group through which Colmez's construction of the `p`-adic local Langlands
correspondence for `GL₂(ℚ_p)` starts: an étale `(φ, Γ)`-module is a module over a submonoid of
`P(ℚ_p)`. Since `P`, the centre `Z` and the Weyl element `w = !![0, 1; 1, 0]` generate `GL₂` over
a field, an action of `GL₂` is determined by its restriction to `P`, `Z` and `w`.

The subgroup, its normal form and its identification with the affine group are set up over an
arbitrary ring; the comparison with the Borel subgroup `B = TauCeti.GL2Borel R` and the centre `Z`
is proved over an arbitrary commutative ring. It only uses that `P` sits inside `B` and that every
element of `B` is a scalar matrix times an element of `P`, which gives `B = Z ⊔ P`; with the
Bruhat-cell generation `TauCeti.GL2Borel.closure_insert_gl2WeylElement_eq_top` this gives the
generation of `GL₂` over a field.

More generally, the mirabolic subgroup of `GL (n + 1)` (`TauCeti.mirabolicGL`) consists of the
invertible matrices `[[a, x], [0, 1]]` with `a` in `GL n` and `x` a column vector. It is the
semidirect product of `GL n` with its unipotent radical, the group of column vectors, and it acts
on the rows of length `n` through the block `a`. Over a division ring the nonzero rows form one
orbit. For `n = 1` it is the subgroup above.

## Main definitions

* `TauCeti.GL2Mirabolic R`: the subgroup of `GL (Fin 2) R` of matrices with lower row `(0, 1)`.
* `TauCeti.GL2Mirabolic.affineGroupMulEquiv`: the isomorphism `R ⋊ Rˣ ≃* P` sending the affine
  map `x ↦ a x + b` to `!![a, b; 0, 1]`.
* `TauCeti.mirabolicGL F n`: the mirabolic subgroup of `GL (n + 1)`.
* `TauCeti.mirabolicGL.mk a x`: the matrix `[[a, x], [0, 1]]`.
* `TauCeti.mirabolicGL.block F n`: the homomorphism `[[a, x], [0, 1]] ↦ a` to `GL n`.
* `TauCeti.mirabolicGL.unipotentEquiv F n`: the isomorphism of the column vectors with the
  unipotent radical, the kernel of the homomorphism above.
* `TauCeti.mirabolicGL.unipotentChar ψ y`: the character `[[1, x], [0, 1]] ↦ ψ (x ⬝ᵥ y)` of the
  unipotent radical attached to a row `y`.
* `TauCeti.mirabolicGL.rowStabilizer y`: the stabilizer `{[[a, x], [0, 1]] | y a = y}` of a row.
* `TauCeti.GL2MirabolicPlus O K`: the monoid `P⁺` of the matrices `!![a, b; 0, 1]` of `GL₂(K)`
  with `a` and `b` in the image of `O`, for an `O`-algebra `K`.

## Main results

* `TauCeti.GL2Mirabolic.mem_iff`: membership is the two entry conditions `g 1 0 = 0` and
  `g 1 1 = 1`.
* `TauCeti.GL2Mirabolic.mem_iff_exists_mk`: the elements of `P` are exactly the matrices
  `!![a, b; 0, 1]` with `a` a unit.
* `TauCeti.GL2Mirabolic.neg_one_mem_iff`: `-1 ∈ P` only when `-1 = 1`.
* `TauCeti.GL2Mirabolic.map_det`: over a commutative ring the determinant maps `P` onto the units.
* `TauCeti.GL2Mirabolic.le_gl2Borel`: `P` lies in the Borel subgroup.
* `TauCeti.GL2Mirabolic.inf_center_eq_bot`: `P ∩ Z = 1`.
* `TauCeti.GL2Mirabolic.center_sup_eq_gl2Borel`: `Z ⊔ P = B`.
* `TauCeti.GL2Mirabolic.closure_insert_gl2WeylElement_eq_top`: over a field, `GL₂` is generated
  by `P`, `Z` and `w`.
* `TauCeti.mem_mirabolicGL_iff`: membership means that the last row is the last standard row.
* `TauCeti.mirabolicGL_one_eq_gl2Mirabolic`: the two definitions agree for `n = 1`.
* `TauCeti.mirabolicGL.conjNormal_unipotentEquiv`: conjugation by `[[a, x], [0, 1]]` acts on the
  unipotent radical through `a`.
* `TauCeti.mirabolicGL.range_vecMul_block`: the orbit of a nonzero row consists of all nonzero
  rows.
* `TauCeti.mirabolicGL.unipotentChar_conjNormal`: conjugation by `[[a, x], [0, 1]]` replaces the row
  `y` of a character of the unipotent radical by `y a`.
* `TauCeti.mirabolicGL.rowStabilizer_single_last`: the stabilizer of the last standard row consists
  of the matrices whose block `a` is mirabolic.
* `TauCeti.mirabolicGL.rowStabilizer_fin_one_eq_ker_block`: for `n = 1`, the stabilizer of a nonzero
  row is the unipotent radical.
* `TauCeti.GL2MirabolicPlus.mem_iff`: a mirabolic matrix lies in `P⁺` exactly when its two upper
  entries come from `O`.

## References

* P. Colmez, *Représentations de `GL₂(ℚ_p)` et `(φ, Γ)`-modules*, Astérisque 330 (2010),
  Introduction §4 and §III.1.1.
-/

public section

namespace TauCeti

open Matrix Multiplicative

universe u

section Ring

variable (R : Type u) [Ring R]

/-- The **mirabolic subgroup** of `GL₂(R)`: the invertible matrices `!![a, b; 0, 1]` whose lower
row is `(0, 1)`. -/
def GL2Mirabolic : Subgroup (GL (Fin 2) R) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 ∧ (g : Matrix (Fin 2) (Fin 2) R) 1 1 = 1}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, hg.1, hg.2, hh.1, hh.2]
  inv_mem' {g} hg := by
    -- The lower row of `g g⁻¹ = 1` is the lower row of `g⁻¹`, since that of `g` is `(0, 1)`.
    have h := congrFun (congrFun g.mul_inv 1)
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hg.1, hg.2] using And.intro (h 0) (h 1)

namespace GL2Mirabolic

variable {R}

/-- Membership in the mirabolic subgroup is the pair of entry conditions defining it. -/
theorem mem_iff {g : GL (Fin 2) R} :
    g ∈ GL2Mirabolic R ↔
      (g : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 ∧ (g : Matrix (Fin 2) (Fin 2) R) 1 1 = 1 :=
  Iff.rfl

/-- The lower-left entry of an element of the mirabolic subgroup vanishes. -/
@[simp]
theorem apply_one_zero (g : GL2Mirabolic R) :
    ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 :=
  (mem_iff.mp g.property).1

/-- The lower-right entry of an element of the mirabolic subgroup is `1`. -/
@[simp]
theorem apply_one_one (g : GL2Mirabolic R) :
    ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 1 = 1 :=
  (mem_iff.mp g.property).2

/-- The upper-triangular matrix `!![a, b; 0, d]` is mirabolic exactly when `d = 1`. -/
@[simp]
theorem mk_mem_iff (a d : Rˣ) (b : R) : GL2Borel.mk a d b ∈ GL2Mirabolic R ↔ d = 1 := by
  simp only [mem_iff, GL2Borel.coe_mk]
  simp [Units.val_eq_one]

variable (R) in
/-- **The mirabolic subgroup is the affine group of the line**: the affine map `x ↦ a x + b`,
the element `(b, a)` of `R ⋊ Rˣ`, corresponds to the matrix `!![a, b; 0, 1]`. -/
def affineGroupMulEquiv : AffineGroup R ≃* GL2Mirabolic R where
  toFun g := ⟨GL2Borel.mk g.right 1 g.left.toAdd, (mk_mem_iff _ 1 _).mpr rfl⟩
  -- The upper-left entries of `g` and `g⁻¹` are inverse to each other, as `g` and `g⁻¹` are
  -- upper triangular.
  invFun g := ⟨Multiplicative.ofAdd (((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1),
    ⟨((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 0,
      (((g : GL (Fin 2) R)⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 0, by
        have h := congrFun (congrFun (g : GL (Fin 2) R).mul_inv 0) 0
        simpa [Matrix.mul_apply, Fin.sum_univ_two, (mem_iff.mp (inv_mem g.property)).1] using h, by
        have h := congrFun (congrFun (g : GL (Fin 2) R).inv_mul 0) 0
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using h⟩⟩
  left_inv g := by
    refine SemidirectProduct.ext ?_ (Units.ext ?_) <;> simp
  right_inv g := by
    refine Subtype.ext (Units.ext (Matrix.ext fun i j ↦ ?_))
    fin_cases i <;> fin_cases j <;> simp
  map_mul' g h := by
    refine Subtype.ext (Units.ext (Matrix.ext fun i j ↦ ?_))
    fin_cases i <;> fin_cases j <;>
      simp [add_comm]

@[simp]
theorem coe_affineGroupMulEquiv_apply (g : AffineGroup R) :
    ((affineGroupMulEquiv R g : GL2Mirabolic R) : GL (Fin 2) R) =
      GL2Borel.mk g.right 1 g.left.toAdd :=
  (rfl)

/-- The translation part of the affine map attached to a mirabolic matrix `!![a, b; 0, 1]` is its
upper-right entry `b`. -/
@[simp]
theorem toAdd_affineGroupMulEquiv_symm_apply_left (g : GL2Mirabolic R) :
    ((affineGroupMulEquiv R).symm g).left.toAdd =
      ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1 :=
  (rfl)

/-- The linear part of the affine map attached to a mirabolic matrix `!![a, b; 0, 1]` is its
upper-left entry `a`. -/
@[simp]
theorem coe_affineGroupMulEquiv_symm_apply_right (g : GL2Mirabolic R) :
    (((affineGroupMulEquiv R).symm g).right : R) =
      ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 0 :=
  (rfl)

/-- **Normal form**: the elements of the mirabolic subgroup are exactly the matrices
`!![a, b; 0, 1]` with `a` a unit. -/
theorem mem_iff_exists_mk {g : GL (Fin 2) R} :
    g ∈ GL2Mirabolic R ↔ ∃ (a : Rˣ) (b : R), g = GL2Borel.mk a 1 b := by
  refine ⟨fun hg ↦ ?_, ?_⟩
  · set x := (affineGroupMulEquiv R).symm ⟨g, hg⟩
    exact ⟨x.right, x.left.toAdd, by
      rw [← coe_affineGroupMulEquiv_apply, MulEquiv.apply_symm_apply]⟩
  · rintro ⟨a, b, rfl⟩
    exact (mk_mem_iff a 1 b).mpr rfl

variable (R) in
/-- The upper unipotent matrices `!![1, b; 0, 1]` are mirabolic. -/
theorem upperRightHom_mem (b : R) : GeneralLinearGroup.upperRightHom b ∈ GL2Mirabolic R := by
  simp [mem_iff, GeneralLinearGroup.upperRightHom]

/-- A scalar matrix is mirabolic only when it is the identity. -/
@[simp]
theorem scalar_mem_iff (u : Rˣ) :
    GeneralLinearGroup.scalar (Fin 2) u ∈ GL2Mirabolic R ↔ u = 1 := by
  simp only [mem_iff, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  simp [Units.val_eq_one]

/-- `-1` lies in the mirabolic subgroup exactly when `-1 = 1` in `R`. -/
theorem neg_one_mem_iff : (-1 : GL (Fin 2) R) ∈ GL2Mirabolic R ↔ (-1 : R) = 1 := by
  simp [mem_iff]

end GL2Mirabolic

end Ring

section CommRing

variable (R : Type u) [CommRing R]

namespace GL2Mirabolic

variable {R}

/-- The determinant of a mirabolic matrix `!![a, b; 0, 1]` is its upper-left entry `a`. -/
theorem det_eq {g : GL (Fin 2) R} (hg : g ∈ GL2Mirabolic R) :
    (g : Matrix (Fin 2) (Fin 2) R).det = (g : Matrix (Fin 2) (Fin 2) R) 0 0 := by
  rw [Matrix.det_fin_two, (mem_iff.mp hg).1, (mem_iff.mp hg).2, mul_one, mul_zero, sub_zero]

/-- The determinant maps the mirabolic subgroup onto the units: `!![u, 0; 0, 1]` has determinant
`u`. -/
theorem map_det : (GL2Mirabolic R).map Matrix.GeneralLinearGroup.det = ⊤ :=
  eq_top_iff.mpr fun u _ ↦ ⟨GL2Borel.mk u 1 0, (mk_mem_iff _ _ _).mpr rfl, by simp⟩

variable (R) in
/-- The mirabolic subgroup lies in the Borel subgroup. -/
theorem le_gl2Borel : GL2Mirabolic R ≤ GL2Borel R :=
  fun _ hg ↦ GL2Borel.mem_iff.mpr (mem_iff.mp hg).1

variable (R) in
/-- **`P ∩ Z = 1`**: the only central element of the mirabolic subgroup is the identity. -/
theorem inf_center_eq_bot : GL2Mirabolic R ⊓ Subgroup.center (GL (Fin 2) R) = ⊥ := by
  refine eq_bot_iff.mpr fun g ⟨hP, hZ⟩ ↦ ?_
  rw [GeneralLinearGroup.center_eq_range_scalar] at hZ
  obtain ⟨u, rfl⟩ := hZ
  rw [(scalar_mem_iff u).mp hP, map_one]
  exact Subgroup.one_mem _

variable (R) in
/-- **`B = Z P`**: the Borel subgroup is generated by the centre and the mirabolic subgroup. -/
theorem center_sup_eq_gl2Borel :
    Subgroup.center (GL (Fin 2) R) ⊔ GL2Mirabolic R = GL2Borel R := by
  refine le_antisymm (sup_le ?_ (le_gl2Borel R)) fun g hg ↦ ?_
  · rw [GeneralLinearGroup.center_eq_range_scalar]
    rintro _ ⟨u, rfl⟩
    exact GL2Borel.scalar_mem R u
  · -- Dividing `!![a, b; 0, d]` by the scalar `d` makes its lower-right entry `1`.
    obtain ⟨a, d, b, rfl⟩ := GL2Borel.mem_iff_exists_mk.mp hg
    have hd : GeneralLinearGroup.scalar (Fin 2) d ∈ Subgroup.center (GL (Fin 2) R) := by
      rw [GeneralLinearGroup.center_eq_range_scalar]
      exact ⟨d, rfl⟩
    have hmk : GL2Borel.mk a d b =
        GeneralLinearGroup.scalar (Fin 2) d * GL2Borel.mk (d⁻¹ * a) 1 ((d⁻¹ : Rˣ) * b) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ← mul_assoc]
    rw [hmk]
    exact Subgroup.mul_mem_sup hd ((mk_mem_iff _ 1 _).mpr rfl)

end GL2Mirabolic

end CommRing

namespace GL2Mirabolic

variable (F : Type u) [Field F]

/-- **`P`, `Z` and `w` generate `GL₂` over a field.** The centre and the mirabolic subgroup
generate the Borel subgroup, which together with the Weyl element generates `GL₂` by the Bruhat
decomposition. In particular an action of the mirabolic subgroup extends to at most one action of
`GL₂` with prescribed actions of the centre and of `w`. -/
theorem closure_insert_gl2WeylElement_eq_top :
    Subgroup.closure (insert (GL2WeylElement F)
      ((Subgroup.center (GL (Fin 2) F) : Set (GL (Fin 2) F)) ∪ GL2Mirabolic F)) = ⊤ := by
  rw [eq_top_iff, ← GL2Borel.closure_insert_gl2WeylElement_eq_top, Subgroup.closure_le]
  rintro g (rfl | hg)
  · exact Subgroup.subset_closure (Set.mem_insert _ _)
  · rw [SetLike.mem_coe, ← center_sup_eq_gl2Borel, Subgroup.sup_eq_closure] at hg
    exact Subgroup.closure_mono (Set.subset_insert _ _) hg

end GL2Mirabolic

section Corner

variable (F : Type*) [Ring F] (n : ℕ)

/-- The **mirabolic subgroup** of `GL (n + 1)`: the invertible matrices `[[a, x], [0, 1]]` whose
last row is the last standard row. -/
def mirabolicGL : Subgroup (GL (Fin (n + 1)) F) :=
  columnRowFixingSubgroup F ∅ {Fin.last n}

/-- The mirabolic subgroup as a subgroup fixing standard rows and columns. -/
theorem mirabolicGL_eq_columnRowFixingSubgroup :
    mirabolicGL F n = columnRowFixingSubgroup F ∅ {Fin.last n} :=
  (rfl)

variable {F n}

/-- An invertible matrix is mirabolic exactly when its last row is the last standard row. -/
theorem mem_mirabolicGL_iff {g : GL (Fin (n + 1)) F} :
    g ∈ mirabolicGL F n ↔ ∀ j, (g : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (Fin.last n) j =
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (Fin.last n) j := by
  rw [mirabolicGL_eq_columnRowFixingSubgroup, ← SetLike.mem_coe, ← range_uncurry_leftCornerGL,
    mem_range_uncurry_leftCornerGL_iff]

namespace mirabolicGL

/-- The matrix `[[a, x], [0, 1]]` as an element of the mirabolic subgroup. -/
def mk (a : GL (Fin n) F) (x : Fin n → F) : mirabolicGL F n :=
  ⟨leftCornerGL a x, by
    rw [mirabolicGL_eq_columnRowFixingSubgroup, ← SetLike.mem_coe, ← range_uncurry_leftCornerGL]
    exact ⟨(a, x), rfl⟩⟩

@[simp]
theorem coe_mk (a : GL (Fin n) F) (x : Fin n → F) :
    (mk a x : GL (Fin (n + 1)) F) = leftCornerGL a x :=
  (rfl)

/-- Every element of the mirabolic subgroup has the form `[[a, x], [0, 1]]`. -/
theorem exists_eq_mk (g : mirabolicGL F n) : ∃ a x, g = mk a x := by
  obtain ⟨g, hg⟩ := g
  rw [mirabolicGL_eq_columnRowFixingSubgroup, ← SetLike.mem_coe, ← range_uncurry_leftCornerGL] at hg
  obtain ⟨⟨a, x⟩, rfl⟩ := hg
  exact ⟨a, x, rfl⟩

/-- The product formula `[[a, x], [0, 1]] [[b, y], [0, 1]] = [[a b, a y + x], [0, 1]]`. -/
@[simp]
theorem mk_mul_mk (a b : GL (Fin n) F) (x y : Fin n → F) :
    mk a x * mk b y = mk (a * b) ((a : Matrix (Fin n) (Fin n) F) *ᵥ y + x) :=
  Subtype.ext (by simp)

@[simp]
theorem mk_one_zero : mk (1 : GL (Fin n) F) 0 = 1 :=
  Subtype.ext (by simp)

@[simp]
theorem inv_mk (a : GL (Fin n) F) (x : Fin n → F) :
    (mk a x)⁻¹ = mk a⁻¹ (-(((a⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) *ᵥ x)) :=
  Subtype.ext (by simp)

@[simp]
theorem mk_inj {a b : GL (Fin n) F} {x y : Fin n → F} : mk a x = mk b y ↔ a = b ∧ x = y := by
  rw [Subtype.ext_iff, coe_mk, coe_mk, leftCornerGL_inj]

variable (F n) in
/-- The block `a` of `[[a, x], [0, 1]]`, as a homomorphism to `GL n`. -/
def block : mirabolicGL F n →* GL (Fin n) F :=
  let e : Fin n ≃ ↥(∅ ∪ {Fin.last n} : Set (Fin (n + 1)))ᶜ :=
    (finSuccAboveEquiv (Fin.last n)).trans (Equiv.subtypeEquivRight (by simp))
  (e.symm.reindexGL F).toMonoidHom.comp <| (columnRowFixingBlock ∅ {Fin.last n}).comp <|
    Subgroup.inclusion (mirabolicGL_eq_columnRowFixingSubgroup F n).le

/-- The block of a matrix of the mirabolic subgroup consists of its first `n` rows and columns. -/
theorem coe_block_apply (g : mirabolicGL F n) :
    (block F n g : Matrix (Fin n) (Fin n) F) =
      ((g : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F).submatrix
        Fin.castSucc Fin.castSucc := by
  ext i j
  simp [block]

@[simp]
theorem block_mk (a : GL (Fin n) F) (x : Fin n → F) : block F n (mk a x) = a := by
  ext i j
  simp [coe_block_apply]

/-- Every element of `GL n` is the block `a` of a matrix `[[a, x], [0, 1]]`. -/
theorem block_surjective : Function.Surjective (block F n) := fun a ↦ ⟨mk a 0, block_mk a 0⟩

variable (F n) in
/-- The unipotent radical `{[[1, x], [0, 1]]}` of the mirabolic subgroup, the kernel of
`TauCeti.mirabolicGL.block`, is the additive group of column vectors `x`. -/
def unipotentEquiv : Multiplicative (Fin n → F) ≃* (block F n).ker where
  toFun x := ⟨mk 1 x.toAdd, by simp [MonoidHom.mem_ker]⟩
  invFun u := ofAdd fun i ↦
    (((u : mirabolicGL F n) : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
      i.castSucc (Fin.last n)
  left_inv x := by simp
  right_inv u := by
    obtain ⟨a, x, hu⟩ := exists_eq_mk (u : mirabolicGL F n)
    have ha := MonoidHom.mem_ker.1 u.property
    rw [hu, block_mk] at ha
    subst ha
    refine Subtype.ext ?_
    simp [hu]
  map_mul' x y := Subtype.ext <| by simp [add_comm]

@[simp]
theorem coe_unipotentEquiv_apply (x : Multiplicative (Fin n → F)) :
    (unipotentEquiv F n x : mirabolicGL F n) = mk 1 x.toAdd :=
  (rfl)

@[simp]
theorem unipotentEquiv_symm_apply (u : (block F n).ker) :
    (unipotentEquiv F n).symm u = ofAdd fun i ↦
      (((u : mirabolicGL F n) : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
        i.castSucc (Fin.last n) :=
  (rfl)

/-- Conjugation by `[[a, x], [0, 1]]` acts on the unipotent radical through `a`. -/
theorem conjNormal_unipotentEquiv (g : mirabolicGL F n) (x : Multiplicative (Fin n → F)) :
    MulAut.conjNormal g (unipotentEquiv F n x) =
      unipotentEquiv F n (ofAdd ((block F n g : Matrix (Fin n) (Fin n) F) *ᵥ x.toAdd)) := by
  refine Subtype.ext ?_
  rw [MulAut.conjNormal_apply, mul_inv_eq_iff_eq_mul]
  obtain ⟨a, y, rfl⟩ := exists_eq_mk g
  simp [add_comm]

/-- The stabilizer of a row `y` in the mirabolic subgroup, acting on rows through the block `a` of
`[[a, x], [0, 1]]`. -/
def rowStabilizer (y : Fin n → F) : Subgroup (mirabolicGL F n) :=
  (embRowStabilizer (RingHom.id F) (replicateRow Unit y) (Function.Embedding.refl _)).comap
    (block F n)

@[simp]
theorem mem_rowStabilizer_iff {y : Fin n → F} {g : mirabolicGL F n} :
    g ∈ rowStabilizer y ↔ y ᵥ* (block F n g : Matrix (Fin n) (Fin n) F) = y := by
  rw [rowStabilizer, Subgroup.mem_comap, mem_embRowStabilizer_iff]
  simp [mem_columnRowFixingSubgroup_iff, ← replicateRow_vecMul, replicateRow_inj]

/-- The stabilizer of the last standard row in the mirabolic subgroup of `GL (n + 2)` consists of
the matrices `[[a, x], [0, 1]]` whose block `a` lies in the mirabolic subgroup of `GL (n + 1)`. -/
theorem rowStabilizer_single_last :
    rowStabilizer (Pi.single (Fin.last n) (1 : F)) = (mirabolicGL F n).comap (block F (n + 1)) := by
  ext g
  rw [mem_rowStabilizer_iff, Subgroup.mem_comap, mem_mirabolicGL_iff, single_one_vecMul, funext_iff]
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]

end mirabolicGL

/-- The mirabolic subgroup of `GL (n + 1)` for `n = 1` is the mirabolic subgroup of `GL₂`. -/
theorem mirabolicGL_one_eq_gl2Mirabolic : mirabolicGL F 1 = GL2Mirabolic F := by
  ext g
  rw [mem_mirabolicGL_iff, GL2Mirabolic.mem_iff, Fin.forall_fin_two]
  simp [Matrix.one_apply]

end Corner

namespace mirabolicGL

section CommRing

variable {F : Type*} [CommRing F] {n : ℕ}

/-- The character `[[1, x], [0, 1]] ↦ ψ (x ⬝ᵥ y)` of the unipotent radical of the mirabolic
subgroup attached to a row `y`. -/
def unipotentChar {M : Type*} [Monoid M] (ψ : AddChar F M) (y : Fin n → F) :
    (block F n).ker →* M :=
  ((dotProductBilin F F).pairingChar ψ y).comp (unipotentEquiv F n).symm.toMonoidHom

@[simp]
theorem unipotentChar_unipotentEquiv {M : Type*} [Monoid M] (ψ : AddChar F M) (y : Fin n → F)
    (x : Multiplicative (Fin n → F)) :
    unipotentChar ψ y (unipotentEquiv F n x) = ψ (x.toAdd ⬝ᵥ y) := by
  simp [unipotentChar]

/-- The character attached to the zero row is trivial. -/
@[simp]
theorem unipotentChar_zero {M : Type*} [Monoid M] (ψ : AddChar F M) :
    unipotentChar ψ (0 : Fin n → F) = 1 := by
  simp [unipotentChar]

/-- The conjugate by `g = [[a, x], [0, 1]]` of the character attached to the row `y` is the
character attached to `y a`. -/
theorem unipotentChar_conjNormal {M : Type*} [Monoid M] (ψ : AddChar F M) (y : Fin n → F)
    (g : mirabolicGL F n) (u : (block F n).ker) :
    unipotentChar ψ y (MulAut.conjNormal g u) =
      unipotentChar ψ (y ᵥ* (block F n g : Matrix (Fin n) (Fin n) F)) u := by
  obtain ⟨x, rfl⟩ := (unipotentEquiv F n).surjective u
  rw [conjNormal_unipotentEquiv, unipotentChar_unipotentEquiv, unipotentChar_unipotentEquiv,
    toAdd_ofAdd, dotProduct_comm, dotProduct_mulVec, dotProduct_comm]

/-- The stabilizer of the row `y` fixes the character attached to `y`. -/
theorem unipotentChar_conjNormal_of_mem_rowStabilizer {M : Type*} [Monoid M] (ψ : AddChar F M)
    {y : Fin n → F} {g : mirabolicGL F n} (hg : g ∈ rowStabilizer y) (u : (block F n).ker) :
    unipotentChar ψ y (MulAut.conjNormal g u) = unipotentChar ψ y u := by
  rw [unipotentChar_conjNormal, mem_rowStabilizer_iff.1 hg]

end CommRing

variable {D : Type*} [DivisionRing D] {n : ℕ}

/-- The orbit of a nonzero row under the mirabolic subgroup consists of the nonzero rows. -/
theorem range_vecMul_block {y₀ : Fin n → D} (hy₀ : y₀ ≠ 0) :
    (Set.range fun g : mirabolicGL D n ↦ y₀ ᵥ* (block D n g : Matrix (Fin n) (Fin n) D)) =
      {0}ᶜ := by
  ext y
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨g, rfl⟩
    exact GeneralLinearGroup.vecMul_ne_zero _ hy₀
  · obtain ⟨a, ha⟩ := exists_vecMul_eq_of_ne_zero hy₀ hy
    exact ⟨mk a 0, by simpa using ha⟩

/-- For `GL₂` and a nonzero row `y`, the stabilizer of `y` is the unipotent radical. -/
theorem rowStabilizer_fin_one_eq_ker_block {y : Fin 1 → D} (hy : y ≠ 0) :
    rowStabilizer y = (block D 1).ker := by
  have hy0 : y 0 ≠ 0 := fun h ↦ hy (funext fun i ↦ by rwa [Subsingleton.elim i 0])
  ext g
  rw [mem_rowStabilizer_iff, MonoidHom.mem_ker, Units.ext_iff, ← Matrix.ext_iff, funext_iff]
  simp [vecMul, dotProduct, hy0]

end mirabolicGL

section Integral

variable (O K : Type*) [CommRing O] [CommRing K] [Algebra O K]

/-- The **mirabolic monoid** `P⁺`: the matrices `!![a, b; 0, 1]` of `GL₂(K)` with `a` and `b` in the
image of `O`. Unlike in the mirabolic subgroup of `GL₂(O)`, the entry `a` need not be a unit
of `O`. -/
def GL2MirabolicPlus : Submonoid (GL (Fin 2) K) :=
  (GL2Mirabolic K).toSubmonoid ⊓
    ((algebraMap O K).mapMatrix (m := Fin 2)).range.toSubmonoid.comap (Units.coeHom _)

theorem gl2MirabolicPlus_def :
    GL2MirabolicPlus O K = (GL2Mirabolic K).toSubmonoid ⊓
      ((algebraMap O K).mapMatrix (m := Fin 2)).range.toSubmonoid.comap (Units.coeHom _) :=
  (rfl)

namespace GL2MirabolicPlus

/-- `P⁺` is a submonoid of the mirabolic subgroup. -/
theorem le_gl2Mirabolic : GL2MirabolicPlus O K ≤ (GL2Mirabolic K).toSubmonoid :=
  inf_le_left

variable {O K}

/-- Membership in `P⁺`: a mirabolic matrix whose two upper entries come from `O`. -/
theorem mem_iff {g : GL (Fin 2) K} :
    g ∈ GL2MirabolicPlus O K ↔ g ∈ GL2Mirabolic K ∧
      g 0 0 ∈ (algebraMap O K).range ∧ g 0 1 ∈ (algebraMap O K).range := by
  constructor
  · rintro ⟨h, m, hm⟩
    exact ⟨h, ⟨m 0 0, congr_fun₂ hm 0 0⟩, ⟨m 0 1, congr_fun₂ hm 0 1⟩⟩
  · rintro ⟨h, ⟨a, ha⟩, ⟨b, hb⟩⟩
    obtain ⟨h10, h11⟩ := GL2Mirabolic.mem_iff.1 h
    refine ⟨h, !![a, b; 0, 1], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb, h10, h11]

end GL2MirabolicPlus

end Integral

end TauCeti
