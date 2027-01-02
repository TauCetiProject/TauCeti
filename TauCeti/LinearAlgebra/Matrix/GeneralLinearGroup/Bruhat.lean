/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `TauCeti.GL2Borel` and its normal form `TauCeti.GL2Borel.mk` are the subject of every statement
-- below, and this module re-exports the `GL` notation and the coercion of an element of `GL n R`
-- to a function on indices.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
-- `TauCeti.transvectionUnit` represents the classes modulo the Borel subgroup.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
-- `DoubleCoset.doubleCoset`, `DoubleCoset.mk` and `DoubleCoset.Quotient` occur in the statements
-- below.
public import Mathlib.GroupTheory.DoubleCoset
-- `unitriangularSubgroup`, for the unique factorization on the big cell.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
-- `Group.IsSolvable` occurs in the maximality statements below.
public import Mathlib.GroupTheory.Solvable
-- `MaximalSpectrum` occurs in the statement of the induction principle below.
public import Mathlib.RingTheory.Spectrum.Maximal.Defs
-- Non-public: the general double-coset identities — when two classes agree, and that the identity
-- double coset of a subgroup is the subgroup itself — are used only inside the proofs of the
-- double-coset results below, which are their specializations to the Borel subgroup of `GL₂`.
import TauCeti.GroupTheory.DoubleCoset.Identity
-- Non-public: the generic two-cell generation and maximal-solvability arguments are used only to
-- derive their `GL₂` specializations below.
import TauCeti.GroupTheory.DoubleCoset.Generation
-- Non-public: nonsolvability of `GL₂` is used only in the maximal-solvability results below.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Solvable
-- Non-public: the order of `GL₂` over a finite field is used only inside the proof of the size of
-- the big cell.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
-- Non-public: coprimality of the entries of a column is used only inside the proof of the induction
-- principle, to find a unit among the combinations of the first column over a semilocal ring.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Coprime
-- Non-public: `IsCoprime.exists_isUnit_add_mul` finds that unit from the coprimality.
import TauCeti.RingTheory.StableRange.Commutative

/-!
# The Bruhat decomposition of `GL₂`

The **Bruhat decomposition** of `GL₂` says that the Borel subgroup `B` of invertible upper
triangular matrices has exactly two double cosets in `GL₂`: the group `GL₂` is the disjoint union
of `B` itself and the **big cell** `B w B`, where `w = !![0, 1; 1, 0]` is the Weyl element. In the
Weyl-group language this is `GL₂ = ⨆_{σ ∈ S₂} B σ B`, the rank-one case of the general
decomposition.

Everything is cut out by a single matrix entry. The lower-left entry of `b₁ w b₂`, for
`b₁ = !![a₁, c₁; 0, d₁]` and `b₂ = !![a₂, c₂; 0, d₂]`, is `d₁ a₂`, a product of two units; and
conversely, for an invertible `g = !![a, b; c, d]` whose lower-left entry `c` is a unit, the
column operation `v = !![1, -d; 0, c]` clears the lower-right entry of `g` and swapping the two
columns of `g v` then makes it upper triangular, so that

`g = (g v w) * w * v⁻¹`

exhibits `g` in the big cell. So membership in the big cell is exactly invertibility of the
lower-left entry
(`TauCeti.GL2Borel.mem_doubleCoset_weyl_iff`), while membership in `B` is exactly its vanishing
(`TauCeti.GL2Borel.mem_iff`). Over a commutative ring those two conditions need not exhaust `GL₂`,
so the decomposition itself is stated over a field, where a scalar is either zero or a unit; the
cell description and the factorization hold over any commutative ring.

The counting form `TauCeti.GL2Borel.card_doubleCosetQuotient_eq_two` is what the Mackey
irreducibility criterion `TauCeti.simple_indFDRep_iff_doubleCoset` consumes: the criterion
quantifies over `B \ GL₂ / B` and, with this file in hand, collapses to the single Mackey term at
the Weyl element.

## Main definitions

* `TauCeti.GL2WeylElement`: the Weyl element `!![0, 1; 1, 0]` of `GL₂`, the nontrivial permutation
  matrix.

* `TauCeti.gl2BigCellEquiv`: the unique factorization `g = p * w * n` on the big cell, with `p`
  upper triangular and `n` upper unitriangular.

## Main results

* `TauCeti.GL2Borel.inv_weyl_mul_torusHom_mul_weyl`: conjugating a diagonal matrix by the Weyl
  element swaps its two entries.
* `TauCeti.GL2Borel.torusHom_mul_weyl`: the same fact, without the inverse of the Weyl element.
* `TauCeti.GL2Borel.weyl_mul_upperRightHom`: the factorization of `w !![1, x; 0, 1]`, for a unit
  `x`, as an upper triangular matrix times a lower unipotent one.
* `TauCeti.GL2Borel.weyl_mul_upperRightHom_mul_mk`: moving an upper triangular matrix past
  `w !![1, x; 0, 1]`.
* `TauCeti.GL2Borel.isUnit_apply_one_zero_of_apply_zero_zero_eq_zero`: if the upper-left entry of an
  element of `GL₂` vanishes, then its lower-left entry is a unit.
* `TauCeti.GL2Borel.quotientMk_eq_quotientMk_transvectionUnit`: a matrix whose upper-left entry
  is a unit has the class of a lower unitriangular matrix in `GL₂ ⧸ B`, and
  `TauCeti.GL2Borel.quotientMk_eq_quotientMk_transvectionUnit_mul_weyl`: one whose
  lower-left entry is a unit has the class of `n w`, for an upper unitriangular `n`.
* `TauCeti.GL2Borel.mem_doubleCoset_weyl_iff`: an element of `GL₂` lies in the big cell `B w B`
  exactly when its lower-left entry is a unit, and `TauCeti.GL2Borel.doubleCoset_one_eq`: the
  other cell, the identity double coset, is `B` itself.
* `TauCeti.GL2Borel.union_doubleCoset_weyl_eq_univ` and
  `TauCeti.GL2Borel.disjoint_doubleCoset_weyl`: **the Bruhat decomposition**, `GL₂ = B ⊔ B w B`
  over a field.
* `TauCeti.GL2Borel.doubleCosetMk_eq_one_or_eq_weyl` and
  `TauCeti.GL2Borel.doubleCosetMk_eq_weyl_of_ne_one`: every double coset of `B` is the identity one
  or the Weyl one, so a double coset other than the identity one is the Weyl one.
* `TauCeti.GL2Borel.card_doubleCosetQuotient_eq_two`: `B` has exactly two double cosets in `GL₂`.
* `TauCeti.GL2Borel.closure_insert_gl2WeylElement_eq_top`: the Borel subgroup and the Weyl element
  generate `GL₂`.
* `TauCeti.GL2Borel.bruhat_induction`: a multiplicative property holding for the unipotent and
  diagonal matrices and the Weyl element holds on all of `GL₂`, over a semilocal ring.
* `TauCeti.GL2Borel.le_of_isSolvable`: every solvable subgroup containing the Borel subgroup
  equals it when the field contains a nonzero element whose square is not one.
* `TauCeti.GL2Borel.ncard_doubleCoset_weyl`: the big cell of `GL₂(𝔽_q)` has `q² (q - 1)²`
  elements.

## Implementation notes

The big cell is spelled as Mathlib's `DoubleCoset.doubleCoset (GL2WeylElement F) B B` rather than
as a new definition for `B * {w} * B`: the two are definitionally the same set, and using
Mathlib's spelling is what lets the results be read directly as statements about
`DoubleCoset.Quotient`, which is the form the Mackey criterion asks for.

The `GL2` prefix on `TauCeti.GL2WeylElement` follows the naming shared by this family of objects
(`TauCeti.GL2Borel`, `TauCeti.GL2PrincipalSeries`, `TauCeti.GL2Steinberg`,
`TauCeti.GL2NonSplitTorus`), and matches `TauCeti.GL2Borel` in the file this one builds on.

## References

The irreducibility of the principal series `Ind_B^{GL₂}(α ⊗ β)` for `α ≠ β`
(`TauCeti.simple_GL2PrincipalSeries_iff`) is read off the Mackey criterion, whose double-coset sum
the decomposition `B \ GL₂ / B` evaluates. The decomposition is the rank-one case of the Bruhat
decomposition; the general statement is J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §28.3,
whose Theorem is `G = ⨆_{σ ∈ W} B σ B` with `B σ B = B τ B` only for `σ = τ`. See also W. Fulton
and J. Harris, *Representation Theory: A First Course*, GTM 129, §5.2, and J.-P. Serre, *Linear
Representations of Finite Groups*, GTM 42, §7.3.
-/

public section

namespace TauCeti

open _root_.Matrix

universe u

section Semiring

variable (R : Type u) [Semiring R]

/-- The **Weyl element** of `GL₂`: the permutation matrix `!![0, 1; 1, 0]` swapping the two basis
vectors. It is an involution, and together with the Borel subgroup it generates `GL₂`; its double
coset is the big cell of the Bruhat decomposition. -/
def GL2WeylElement : GL (Fin 2) R where
  val := !![0, 1; 1, 0]
  -- The matrix is its own inverse, so no invertibility side condition has to be discharged.
  inv := !![0, 1; 1, 0]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The underlying matrix of the Weyl element. -/
@[simp]
theorem coe_gl2WeylElement :
    ((GL2WeylElement R : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = !![0, 1; 1, 0] :=
  (rfl)

/-- The Weyl element is an involution. -/
@[simp]
theorem gl2WeylElement_mul_self : GL2WeylElement R * GL2WeylElement R = 1 :=
  Units.ext (GL2WeylElement R).val_inv

@[simp]
theorem gl2WeylElement_inv : (GL2WeylElement R)⁻¹ = GL2WeylElement R :=
  inv_eq_of_mul_eq_one_right (gl2WeylElement_mul_self R)

end Semiring

section CommRing

variable {R : Type u} [CommRing R]

/-- The Weyl element is not upper triangular: its lower-left entry is `1`. -/
theorem gl2WeylElement_notMem_gl2Borel [Nontrivial R] : GL2WeylElement R ∉ GL2Borel R := by
  rw [GL2Borel.mem_iff]
  simp

namespace GL2Borel

/-- **The big cell, entrywise.** Multiplying the Weyl element by upper-triangular matrices on both
sides produces the matrix `!![c₁ a₂, c₁ c₂ + a₁ d₂; d₁ a₂, d₁ c₂]`; the lower-left entry `d₁ a₂` is
the product of two units, which is the whole content of the Bruhat decomposition. -/
theorem coe_mk_mul_weyl_mul_mk (a₁ d₁ a₂ d₂ : Rˣ) (c₁ c₂ : R) :
    ((mk a₁ d₁ c₁ * GL2WeylElement R * mk a₂ d₂ c₂ : GL (Fin 2) R) :
        Matrix (Fin 2) (Fin 2) R)
      = !![c₁ * a₂, c₁ * c₂ + (a₁ : R) * d₂; (d₁ : R) * a₂, (d₁ : R) * c₂] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Conjugating a diagonal matrix by the Weyl element swaps its two entries.** This is the whole
geometric content of the Mackey condition for the principal series: the `w`-conjugate of the
character `α ⊗ β` is `β ⊗ α`. -/
theorem inv_weyl_mul_torusHom_mul_weyl (p : Rˣ × Rˣ) :
    (GL2WeylElement R)⁻¹ * ((torusHom p : GL2Borel R) : GL (Fin 2) R) * GL2WeylElement R
      = ((torusHom (p.2, p.1) : GL2Borel R) : GL (Fin 2) R) := by
  rw [gl2WeylElement_inv, coe_torusHom, coe_torusHom]
  refine Matrix.GeneralLinearGroup.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]

/-- Moving a diagonal matrix past the Weyl element swaps its two entries. -/
theorem torusHom_mul_weyl (p : Rˣ × Rˣ) :
    ((torusHom p : GL2Borel R) : GL (Fin 2) R) * GL2WeylElement R =
      GL2WeylElement R * ((torusHom (p.2, p.1) : GL2Borel R) : GL (Fin 2) R) := by
  rw [← inv_weyl_mul_torusHom_mul_weyl, mul_assoc, mul_inv_cancel_left]

/-- For a unit `x`, the element `w n(x)` of the big cell, where `n(x) = !![1, x; 0, 1]`, is the
product of the upper triangular matrix `!![-x⁻¹, 1; 0, x]` and the lower unipotent matrix
`w n(x⁻¹) w = !![1, 0; x⁻¹, 1]`. -/
theorem weyl_mul_upperRightHom (x : Rˣ) :
    GL2WeylElement R * Matrix.GeneralLinearGroup.upperRightHom (x : R) =
      mk (-x⁻¹) x 1 * (GL2WeylElement R *
        Matrix.GeneralLinearGroup.upperRightHom ((x⁻¹ : Rˣ) : R) * GL2WeylElement R) := by
  refine Matrix.GeneralLinearGroup.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.GeneralLinearGroup.upperRightHom]

/-- Moving an upper triangular matrix from the right of `w n(x)` to the left swaps its diagonal
entries and changes `x` by an affine map:
`w n(x) !![a, b; 0, d] = !![d, 0; 0, a] w n(a⁻¹ (b + x d))`, where `n(x) = !![1, x; 0, 1]`. -/
theorem weyl_mul_upperRightHom_mul_mk (a d : Rˣ) (b x : R) :
    GL2WeylElement R * Matrix.GeneralLinearGroup.upperRightHom x * mk a d b =
      mk d a 0 * (GL2WeylElement R *
        Matrix.GeneralLinearGroup.upperRightHom ((a⁻¹ : Rˣ) * (b + x * d))) := by
  refine Matrix.GeneralLinearGroup.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.GeneralLinearGroup.upperRightHom]

/-- The lower-left entry of an invertible matrix whose upper-left entry vanishes is a unit. -/
theorem isUnit_apply_one_zero_of_apply_zero_zero_eq_zero {g : GL (Fin 2) R} (h : g 0 0 = 0) :
    IsUnit (g 1 0) := by
  have hg := (Matrix.isUnit_iff_isUnit_det _).1 g.isUnit
  rw [Matrix.det_fin_two, h, zero_mul, zero_sub, IsUnit.neg_iff] at hg
  exact isUnit_of_mul_isUnit_right hg

/-- **The lower-left entry detects the big cell, one direction**: every element of `B w B` has an
invertible lower-left entry.  The public interface is the two-way
`TauCeti.GL2Borel.mem_doubleCoset_weyl_iff`. -/
private theorem isUnit_apply_one_zero_of_mem_doubleCoset_weyl {g : GL (Fin 2) R}
    (hg : g ∈ DoubleCoset.doubleCoset (GL2WeylElement R) (GL2Borel R : Set (GL (Fin 2) R))
      (GL2Borel R : Set (GL (Fin 2) R))) :
    IsUnit ((g : Matrix (Fin 2) (Fin 2) R) 1 0) := by
  obtain ⟨x, hx, y, hy, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg
  obtain ⟨a₁, d₁, c₁, rfl⟩ := mem_iff_exists_mk.mp hx
  obtain ⟨a₂, d₂, c₂, rfl⟩ := mem_iff_exists_mk.mp hy
  rw [coe_mk_mul_weyl_mul_mk]
  simp

/-- **The Bruhat factorization.** An invertible matrix `g = !![a, b; c, d]` whose lower-left entry
`c` is a unit lies in the big cell: the column operation `v = !![1, -d; 0, c]` clears the
lower-right entry of `g`, and swapping the two columns of `g v` then makes it upper triangular, so
that `g = (g v w) w v⁻¹` exhibits `g` as an element of `B w B`. This is the only computation in the
file; everything else reads it off.  The public interface is the two-way
`TauCeti.GL2Borel.mem_doubleCoset_weyl_iff`. -/
private theorem mem_doubleCoset_weyl_of_isUnit_apply_one_zero {g : GL (Fin 2) R}
    (hg : IsUnit ((g : Matrix (Fin 2) (Fin 2) R) 1 0)) :
    g ∈ DoubleCoset.doubleCoset (GL2WeylElement R) (GL2Borel R : Set (GL (Fin 2) R))
      (GL2Borel R : Set (GL (Fin 2) R)) := by
  obtain ⟨c, hc⟩ := hg
  obtain ⟨v, hv⟩ : ∃ v : GL (Fin 2) R,
      v = mk 1 c (-((g : Matrix (Fin 2) (Fin 2) R) 1 1)) := ⟨_, rfl⟩
  have hvmem : v ∈ GL2Borel R := hv ▸ mk_mem _ _ _
  -- The lower-left entry of `g v w` is the lower-right entry of `g v`, which the column operation
  -- was chosen to kill.
  have hb : g * v * GL2WeylElement R ∈ GL2Borel R := by
    rw [mem_iff, Units.val_mul, Units.val_mul, coe_gl2WeylElement, hv, coe_mk]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Units.val_one]
    linear_combination ((g : Matrix (Fin 2) (Fin 2) R) 1 1) * hc
  refine DoubleCoset.mem_doubleCoset.mpr ⟨_, hb, v⁻¹, inv_mem hvmem, ?_⟩
  rw [mul_assoc (g * v), gl2WeylElement_mul_self, mul_one, mul_assoc, mul_inv_cancel, mul_one]

/-- **The lower-left entry detects the big cell.** An element of `GL₂` lies in the double coset
`B w B` exactly when its lower-left entry is invertible — the condition complementary, over a
field, to the vanishing that defines `B`.

Not a `simp` lemma: `TauCeti.mem_doubleCoset_iff_mk_mem_orbit` is `simp` and rewrites any
double-coset membership into an orbit membership, so this left-hand side is not simp-normal. -/
theorem mem_doubleCoset_weyl_iff {g : GL (Fin 2) R} :
    g ∈ DoubleCoset.doubleCoset (GL2WeylElement R) (GL2Borel R : Set (GL (Fin 2) R))
        (GL2Borel R : Set (GL (Fin 2) R))
      ↔ IsUnit ((g : Matrix (Fin 2) (Fin 2) R) 1 0) :=
  ⟨isUnit_apply_one_zero_of_mem_doubleCoset_weyl, mem_doubleCoset_weyl_of_isUnit_apply_one_zero⟩

/-- **The Weyl double coset, in the quotient**: an element of `GL₂` has the same double coset as
the Weyl element exactly when it lies in the big cell. This is
`TauCeti.doubleCosetMk_eq_mk_iff_mem` at the Weyl element. -/
@[simp]
theorem doubleCosetMk_eq_weyl_iff_mem {g : GL (Fin 2) R} :
    DoubleCoset.mk (GL2Borel R) (GL2Borel R) g
        = DoubleCoset.mk (GL2Borel R) (GL2Borel R) (GL2WeylElement R)
      ↔ g ∈ DoubleCoset.doubleCoset (GL2WeylElement R) (GL2Borel R : Set (GL (Fin 2) R))
          (GL2Borel R : Set (GL (Fin 2) R)) :=
  doubleCosetMk_eq_mk_iff_mem _ _ _ _

/-- The identity double coset of the Borel subgroup is the Borel subgroup. This is
`TauCeti.doubleCoset_one_self` for `H = B`. -/
theorem doubleCoset_one_eq :
    DoubleCoset.doubleCoset (1 : GL (Fin 2) R) (GL2Borel R : Set (GL (Fin 2) R))
        (GL2Borel R : Set (GL (Fin 2) R))
      = (GL2Borel R : Set (GL (Fin 2) R)) :=
  doubleCoset_one_self _

/-- The Weyl double coset is not the identity one: the Weyl element is not upper triangular. -/
theorem doubleCosetMk_weyl_ne_one [Nontrivial R] :
    DoubleCoset.mk (GL2Borel R) (GL2Borel R) (GL2WeylElement R)
      ≠ DoubleCoset.mk (GL2Borel R) (GL2Borel R) 1 := by
  rw [Ne, doubleCosetMk_eq_mk_one_iff_mem]
  exact gl2WeylElement_notMem_gl2Borel

/-- A matrix `g` whose upper-left entry is a unit `u` has the class of the lower unitriangular
matrix `!![1, 0; g 1 0 * u⁻¹, 1]` in `GL₂ ⧸ B`. -/
theorem quotientMk_eq_quotientMk_transvectionUnit {g : GL (Fin 2) R} {u : Rˣ} (hu : g 0 0 = u) :
    (g : GL (Fin 2) R ⧸ GL2Borel R) =
      (transvectionUnit Fin.zero_ne_one.symm (g 1 0 * ↑u⁻¹) : GL (Fin 2) R) := by
  refine (QuotientGroup.eq.2 (mem_iff.2 ?_)).symm
  rw [transvectionUnit_inv]
  simp [Matrix.mul_apply, transvection, hu]

/-- A matrix `g` whose lower-left entry is a unit `u` has the class of the product of the upper
unitriangular matrix `!![1, g 0 0 * u⁻¹; 0, 1]` and the Weyl element in `GL₂ ⧸ B`. -/
theorem quotientMk_eq_quotientMk_transvectionUnit_mul_weyl {g : GL (Fin 2) R} {u : Rˣ}
    (hu : g 1 0 = u) :
    (g : GL (Fin 2) R ⧸ GL2Borel R) =
      (transvectionUnit Fin.zero_ne_one (g 0 0 * ↑u⁻¹) * GL2WeylElement R : GL (Fin 2) R) := by
  refine (QuotientGroup.eq.2 (mem_iff.2 ?_)).symm
  rw [_root_.mul_inv_rev, transvectionUnit_inv, gl2WeylElement_inv, mul_assoc]
  simp [Matrix.mul_apply, transvection, hu]

end GL2Borel

/-! ### The unique factorization on the big cell -/

/-- The lower left entry of `p * w * n` is the lower right entry of `p`. -/
private theorem mul_weyl_mul_apply_one_zero (p : blockTriangularGroup R (id : Fin 2 → Fin 2))
    (n : unitriangularSubgroup (id : Fin 2 → Fin 2) R) :
    (p * GL2WeylElement R * n : GL (Fin 2) R) 1 0 = (p : GL (Fin 2) R) 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two,
    blockTriangular_id_iff.1 (mem_blockTriangularGroup_iff.1 p.property),
    mem_unitriangularSubgroup_fin_two_iff.1 n.property]

/-- The lower right entry of `p * w * n`. -/
private theorem mul_weyl_mul_apply_one_one (p : blockTriangularGroup R (id : Fin 2 → Fin 2))
    (n : unitriangularSubgroup (id : Fin 2 → Fin 2) R) :
    (p * GL2WeylElement R * n : GL (Fin 2) R) 1 1 =
      (p : GL (Fin 2) R) 1 1 * (n : GL (Fin 2) R) 0 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two,
    blockTriangular_id_iff.1 (mem_blockTriangularGroup_iff.1 p.property),
    mem_unitriangularSubgroup_fin_two_iff.1 n.property]

/-- The lower left entry of `p * w * n` is a unit, since the diagonal entries of `p` are. -/
private theorem isUnit_mul_weyl_mul_apply_one_zero
    (p : blockTriangularGroup R (id : Fin 2 → Fin 2))
    (n : unitriangularSubgroup (id : Fin 2 → Fin 2) R) :
    IsUnit ((p * GL2WeylElement R * n : GL (Fin 2) R) 1 0) := by
  have hp : (p : GL (Fin 2) R) ∈ GL2Borel R :=
    GL2Borel.mem_iff.2 (blockTriangular_id_iff.1 (mem_blockTriangularGroup_iff.1 p.property))
  rw [mul_weyl_mul_apply_one_zero]
  exact (GL2Borel.diag_snd_val ⟨_, hp⟩).symm ▸ (GL2Borel.diag ⟨_, hp⟩).2.isUnit

private theorem upperRightHom_eq (p : blockTriangularGroup R (id : Fin 2 → Fin 2))
    (n : unitriangularSubgroup (id : Fin 2 → Fin 2) R) :
    GeneralLinearGroup.upperRightHom
      (Ring.inverse ((p * GL2WeylElement R * n : GL (Fin 2) R) 1 0) *
        (p * GL2WeylElement R * n : GL (Fin 2) R) 1 1) = (n : GL (Fin 2) R) := by
  have hn := mem_unitriangularSubgroup_fin_two_iff.1 n.property
  have hu := isUnit_mul_weyl_mul_apply_one_zero p n
  rw [mul_weyl_mul_apply_one_zero] at hu
  rw [mul_weyl_mul_apply_one_zero, mul_weyl_mul_apply_one_one,
    Ring.inverse_mul_cancel_left _ _ hu]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hn]

private theorem mul_inv_weyl_mul_upperRightHom_mem {g : GL (Fin 2) R} (hg : IsUnit (g 1 0)) :
    g * (GL2WeylElement R *
        (GeneralLinearGroup.upperRightHom (Ring.inverse (g 1 0) * g 1 1) : GL (Fin 2) R))⁻¹ ∈
      blockTriangularGroup R (id : Fin 2 → Fin 2) := by
  rw [_root_.mul_inv_rev, gl2WeylElement_inv, ← AddChar.map_neg_eq_inv,
    mem_blockTriangularGroup_iff, blockTriangular_id_iff]
  simp [Matrix.mul_apply, Fin.sum_univ_two, Ring.mul_inverse_cancel_left _ _ hg]

variable (R) in
/-- **The unique factorization on the big cell of `GL₂`**: `(p, n) ↦ p * w * n` is a bijection from
the product of the upper triangular and of the upper unitriangular matrices onto the matrices whose
lower left entry is a unit. The factor `n` of a matrix with second row `(c, d)` is
`!![1, c⁻¹ * d; 0, 1]`. -/
noncomputable def gl2BigCellEquiv :
    blockTriangularGroup R (id : Fin 2 → Fin 2) × unitriangularSubgroup (id : Fin 2 → Fin 2) R ≃
      {g : GL (Fin 2) R // IsUnit (g 1 0)} where
  toFun x := ⟨x.1 * GL2WeylElement R * x.2, isUnit_mul_weyl_mul_apply_one_zero x.1 x.2⟩
  invFun g := (⟨_, mul_inv_weyl_mul_upperRightHom_mem g.property⟩,
    ⟨GeneralLinearGroup.upperRightHom (Ring.inverse (g.val 1 0) * g.val 1 1),
      mem_unitriangularSubgroup_fin_two_iff.2 (by simp)⟩)
  left_inv x := Prod.ext
    (Subtype.ext <| by
      simp only [upperRightHom_eq]
      rw [mul_inv_eq_iff_eq_mul, mul_assoc])
    (Subtype.ext <| upperRightHom_eq x.1 x.2)
  right_inv g := Subtype.ext <| by simp only [mul_assoc, inv_mul_cancel, mul_one]

/-- The bijection `gl2BigCellEquiv` sends `(p, n)` to `p * w * n`. -/
@[simp]
theorem coe_gl2BigCellEquiv_apply (x : blockTriangularGroup R (id : Fin 2 → Fin 2) ×
      unitriangularSubgroup (id : Fin 2 → Fin 2) R) :
    (gl2BigCellEquiv R x : GL (Fin 2) R) = x.1 * GL2WeylElement R * x.2 :=
  (rfl)

/-- The unipotent factor of a matrix `g` in the big cell. -/
@[simp]
theorem coe_gl2BigCellEquiv_symm_apply_snd (g : {g : GL (Fin 2) R // IsUnit (g 1 0)}) :
    (((gl2BigCellEquiv R).symm g).2 : GL (Fin 2) R) =
      GeneralLinearGroup.upperRightHom (Ring.inverse (g.val 1 0) * g.val 1 1) :=
  (rfl)

/-- The upper triangular factor of a matrix `g` in the big cell, in terms of the unipotent one. -/
theorem coe_gl2BigCellEquiv_symm_apply_fst (g : {g : GL (Fin 2) R // IsUnit (g 1 0)}) :
    (((gl2BigCellEquiv R).symm g).1 : GL (Fin 2) R) =
      g * (GL2WeylElement R * ((gl2BigCellEquiv R).symm g).2)⁻¹ :=
  (rfl)

end CommRing

section Semilocal

variable {R : Type u} [CommRing R] [Finite (MaximalSpectrum R)]

namespace GL2Borel

/-- **Bruhat induction for `GL₂` over a semilocal ring**, that is, a commutative ring with finitely
many maximal ideals, for instance a local ring. A property that is closed under multiplication
and holds for the unipotent matrices `!![1, b; 0, 1]`, the diagonal matrices `!![a, 0; 0, d]` and
the Weyl element holds for every element of `GL₂`. No closure under inverses is needed. -/
@[elab_as_elim]
theorem bruhat_induction {P : GL (Fin 2) R → Prop}
    (upperRightHom : ∀ b, P (GeneralLinearGroup.upperRightHom b))
    (diagonal : ∀ a d : Rˣ, P (mk a d 0)) (weyl : P (GL2WeylElement R))
    (mul : ∀ g g', P g → P g' → P (g * g')) (g : GL (Fin 2) R) : P g := by
  -- The Borel subgroup is the product of the diagonal and the unipotent matrices.
  have hB (g : GL (Fin 2) R) (hg : g ∈ GL2Borel R) : P g := by
    have hTU := congrArg Subtype.val (eq_torusHom_mul_unipotentHom ⟨g, hg⟩)
    rw [Subgroup.coe_mul, coe_torusHom, coe_unipotentHom, Subgroup.coe_mk] at hTU
    rw [hTU]
    exact mul _ _ (diagonal _ _) (upperRightHom _)
  have hbig (g : GL (Fin 2) R) (hg : IsUnit (g 1 0)) : P g := by
    obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ :=
      DoubleCoset.mem_doubleCoset.1 (mem_doubleCoset_weyl_iff.2 hg)
    exact mul _ _ (mul _ _ (hB b₁ hb₁) weyl) (hB b₂ hb₂)
  -- The first column is coprime, so over a semilocal ring `g 0 0 + g 1 0 * t` is a unit for some
  -- `t`. It is the lower-left entry of `w * !![1, t; 0, 1] * g`.
  obtain ⟨t, ht⟩ := (GeneralLinearGroup.isCoprime_col g 0).exists_isUnit_add_mul
  have hg : g = GeneralLinearGroup.upperRightHom (-t) * (GL2WeylElement R *
      (GL2WeylElement R * (GeneralLinearGroup.upperRightHom t * g))) := by
    rw [← mul_assoc (GL2WeylElement R), gl2WeylElement_mul_self, one_mul, ← mul_assoc,
      ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, one_mul]
  rw [hg]
  refine mul _ _ (upperRightHom _) (mul _ _ weyl (hbig _ ?_))
  simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, mul_comm t] using ht

end GL2Borel

end Semilocal

section Field

variable (F : Type u) [Field F]

namespace GL2Borel

/-- **The Bruhat decomposition of `GL₂`, covering half**: every invertible `2 × 2` matrix over a
field is upper triangular or lies in the big cell `B w B`, according as its lower-left entry
vanishes or not. -/
theorem union_doubleCoset_weyl_eq_univ :
    (GL2Borel F : Set (GL (Fin 2) F)) ∪
        DoubleCoset.doubleCoset (GL2WeylElement F) (GL2Borel F : Set (GL (Fin 2) F))
          (GL2Borel F : Set (GL (Fin 2) F))
      = Set.univ := by
  ext g
  simp only [Set.mem_union, SetLike.mem_coe, mem_iff, mem_doubleCoset_weyl_iff, Set.mem_univ,
    iff_true, isUnit_iff_ne_zero]
  exact eq_or_ne _ _

/-- **The Bruhat decomposition of `GL₂`, disjointness half**: the Borel subgroup and the big cell
`B w B` are disjoint, the lower-left entry vanishing on the first and invertible on the second. -/
theorem disjoint_doubleCoset_weyl :
    Disjoint (GL2Borel F : Set (GL (Fin 2) F))
      (DoubleCoset.doubleCoset (GL2WeylElement F) (GL2Borel F : Set (GL (Fin 2) F))
        (GL2Borel F : Set (GL (Fin 2) F))) := by
  rw [Set.disjoint_left]
  intro g hg hg'
  rw [SetLike.mem_coe, mem_iff] at hg
  exact (mem_doubleCoset_weyl_iff.mp hg').ne_zero hg

variable {F}

/-- An element of `GL₂` outside the Borel subgroup lies in the big cell. -/
theorem mem_doubleCoset_weyl_of_notMem {g : GL (Fin 2) F} (hg : g ∉ GL2Borel F) :
    g ∈ DoubleCoset.doubleCoset (GL2WeylElement F) (GL2Borel F : Set (GL (Fin 2) F))
      (GL2Borel F : Set (GL (Fin 2) F)) := by
  rw [mem_iff, ← ne_eq, ← isUnit_iff_ne_zero] at hg
  exact mem_doubleCoset_weyl_iff.mpr hg

/-- **Bruhat, in the quotient.** Every double coset of the Borel subgroup in `GL₂` is either the
identity one or the one of the Weyl element. -/
theorem doubleCosetMk_eq_one_or_eq_weyl (g : GL (Fin 2) F) :
    DoubleCoset.mk (GL2Borel F) (GL2Borel F) g
        = DoubleCoset.mk (GL2Borel F) (GL2Borel F) 1 ∨
      DoubleCoset.mk (GL2Borel F) (GL2Borel F) g
        = DoubleCoset.mk (GL2Borel F) (GL2Borel F) (GL2WeylElement F) := by
  by_cases hg : g ∈ GL2Borel F
  · exact Or.inl ((doubleCosetMk_eq_mk_one_iff_mem (GL2Borel F) g).mpr hg)
  · exact Or.inr (doubleCosetMk_eq_weyl_iff_mem.mpr (mem_doubleCoset_weyl_of_notMem hg))

/-- **The form the Mackey criterion consumes**: a double coset of the Borel subgroup other than the
identity one is the Weyl one. -/
theorem doubleCosetMk_eq_weyl_of_ne_one {D : DoubleCoset.Quotient (GL2Borel F : Set (GL (Fin 2) F))
    (GL2Borel F : Set (GL (Fin 2) F))} (hD : D ≠ DoubleCoset.mk (GL2Borel F) (GL2Borel F) 1) :
    D = DoubleCoset.mk (GL2Borel F) (GL2Borel F) (GL2WeylElement F) := by
  obtain ⟨g, rfl⟩ := Quotient.exists_rep D
  exact (doubleCosetMk_eq_one_or_eq_weyl g).resolve_left hD

variable (F)

/-- **The Bruhat decomposition, counted**: the Borel subgroup of `GL₂` over a field has exactly two
double cosets, indexed by the Weyl group `S₂` of `GL₂`. This is the input to the Mackey
irreducibility criterion for the principal series. -/
theorem card_doubleCosetQuotient_eq_two :
    Nat.card (DoubleCoset.Quotient (GL2Borel F : Set (GL (Fin 2) F))
      (GL2Borel F : Set (GL (Fin 2) F))) = 2 := by
  refine Nat.card_eq_two_iff.mpr ⟨DoubleCoset.mk (GL2Borel F) (GL2Borel F) 1,
    DoubleCoset.mk (GL2Borel F) (GL2Borel F) (GL2WeylElement F),
    (doubleCosetMk_weyl_ne_one).symm, ?_⟩
  ext D
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  obtain ⟨g, rfl⟩ := Quotient.exists_rep D
  exact doubleCosetMk_eq_one_or_eq_weyl g

/-- **The Borel subgroup and the Weyl element generate `GL₂`.** Every element of `GL₂` is upper
triangular or a product `b₁ w b₂` of two upper-triangular matrices with the Weyl element, which is
the generation axiom of the `(B, N)`-pair of `GL₂`. -/
theorem closure_insert_gl2WeylElement_eq_top :
    Subgroup.closure (insert (GL2WeylElement F) (GL2Borel F : Set (GL (Fin 2) F))) = ⊤ := by
  exact Subgroup.closure_insert_eq_top_of_notMem_imp_mem_doubleCoset
    (GL2Borel F) (GL2WeylElement F) mem_doubleCoset_weyl_of_notMem

/-- Every solvable subgroup of `GL₂(F)` that contains the upper-triangular subgroup is contained
in it if `F` has a nonzero element whose square is not one. -/
theorem le_of_isSolvable (hF : ∃ a : F, a ≠ 0 ∧ a ^ 2 ≠ 1)
    (P : Subgroup (GL (Fin 2) F)) [Group.IsSolvable P]
    (hBP : GL2Borel F ≤ P) : P ≤ GL2Borel F := by
  exact (Subgroup.eq_of_isSolvable_of_not_isSolvable_of_notMem_imp_mem_doubleCoset
    (GL2Borel F) P (GL2WeylElement F) (Matrix.GeneralLinearGroup.not_isSolvable_fin_two F hF)
    mem_doubleCoset_weyl_of_notMem hBP).le

/-- Every solvable subgroup of `GL₂` over an infinite field that contains the upper-triangular
subgroup is contained in it. -/
theorem le_of_isSolvable_of_infinite [Infinite F]
    (P : Subgroup (GL (Fin 2) F)) [Group.IsSolvable P]
    (hBP : GL2Borel F ≤ P) : P ≤ GL2Borel F := by
  exact (Subgroup.eq_of_isSolvable_of_not_isSolvable_of_notMem_imp_mem_doubleCoset
    (GL2Borel F) P (GL2WeylElement F)
    (Matrix.GeneralLinearGroup.not_isSolvable_fin_two_of_infinite F)
    mem_doubleCoset_weyl_of_notMem hBP).le

end GL2Borel

end Field

section FiniteField

variable (F : Type u) [Field F] [Fintype F]

namespace GL2Borel

/-- **The size of the big cell** of `GL₂(𝔽_q)` is `q² (q - 1)²`: what is left of the group after
the Borel subgroup, whose order is `q (q - 1)²`. Equivalently `|B w B| = |B|²/|T|` for the split
torus `T`, the two double cosets accounting for `q (q - 1)² (q + 1) = |GL₂(𝔽_q)|`. -/
theorem ncard_doubleCoset_weyl :
    (DoubleCoset.doubleCoset (GL2WeylElement F) (GL2Borel F : Set (GL (Fin 2) F))
        (GL2Borel F : Set (GL (Fin 2) F))).ncard
      = Fintype.card F ^ 2 * (Fintype.card F - 1) ^ 2 := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card F = m + 1 :=
    ⟨Fintype.card F - 1, (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm⟩
  -- The two cells partition `GL₂`, so their sizes add up to the order of the group.
  have hsum := congrArg Set.ncard (union_doubleCoset_weyl_eq_univ F)
  rw [Set.ncard_union_eq (disjoint_doubleCoset_weyl F) (Set.toFinite _) (Set.toFinite _),
    Set.ncard_univ, ← Nat.card_coe_set_eq, SetLike.coe_sort_coe, card_eq,
    natCard_GL_fin_two, Nat.card_eq_fintype_card, hm] at hsum
  simp only [Nat.add_sub_cancel] at hsum
  rw [hm]
  simp only [Nat.add_sub_cancel]
  refine Nat.add_left_cancel (n := (m + 1) * m ^ 2) ?_
  rw [hsum]
  ring

end GL2Borel

end FiniteField

end TauCeti
