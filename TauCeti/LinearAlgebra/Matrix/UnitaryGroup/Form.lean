/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Unitary
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Algebra.Star.Basic
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# The unitary group of a sesquilinear form

Let `R` be a semiring with an involution `star`. For a square matrix `A` over `R`, the
**unitary group of `A`**, `Matrix.unitaryGroupOf A`, is the subgroup of `GL n R` of the
matrices `g` with `star g * A * g = A`: the invertible matrices preserving the sesquilinear form
`⟨z, w⟩ = star z ⬝ᵥ A *ᵥ w` of Gram matrix `A`, conjugate-linear in the first slot. For `A = 1` it
is Mathlib's unitary subgroup `unitarySubgroup (GL n R)` (`Matrix.unitaryGroupOf_one`).

A matrix `x` with `star x * A * x = B` pulls the form of `A` back to that of `B`. When `x` is
invertible, conjugation `g ↦ x⁻¹ * g * x` maps `unitaryGroupOf A` into `unitaryGroupOf B`, and
right multiplication by `unitaryGroupOf B` preserves the equation `star x * A * x = B`; a ring
homomorphism commuting with the involutions maps `unitaryGroupOf A` into `unitaryGroupOf (A.map f)`.
Over a commutative ring and for invertible `A`, the inverse of `g ∈ unitaryGroupOf A` is
`A⁻¹ * star g * A`, so every matrix preserving the form is invertible
(`Matrix.unitaryGroupOf.ofMatrix`).

For a hermitian Gram matrix `A`, skew-adjointness for its form is equivalent to
skew-hermiticity of `A * X`. Multiplication by `A⁻¹` sends skew-hermitian matrices
to skew-adjoint matrices, including for singular `A`, whose totalized inverse is zero.
These coordinates are used in Cayley charts and approximation of unitary groups.

These are the facts shared by the indefinite unitary groups `U(p, q)`
(`TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup`), the topology of the unitary groups
(`TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic`) and the adelic unitary groups of a CM field.

## Main definitions

* `Matrix.unitaryGroupOf A`: the group of invertible matrices preserving the sesquilinear form of
  Gram matrix `A`.
* `Matrix.unitaryGroupOf.ofMatrix`: the element of `unitaryGroupOf A` defined by a matrix
  preserving the form, for invertible `A`.
* `Matrix.unitaryGroupOf.negInvEquiv`: over a ring, the self-inverse bijection `ε ↦ -ε⁻¹` of
  `unitaryGroupOf A`, pairing `ε` with the `δ` such that `δ * ε = -1`.

## Main results

* `Matrix.mem_unitaryGroupOf_iff`: membership is the equation `star g * A * g = A`, and
  `Matrix.mem_unitaryGroupOf_iff_forall_dotProduct`: membership is preservation of the form,
  `⟨g x, g y⟩ = ⟨x, y⟩`.
* `Matrix.mul_val_inv_eq_star_mul_of_mem_unitaryGroupOf`: `A * g⁻¹ = star g * A`,
  `Matrix.mul_val_eq_star_val_inv_mul_of_mem_unitaryGroupOf`: `A * g = star g⁻¹ * A`, and
  `Matrix.conjTranspose_mul_mul_mulVec_of_mem_unitaryGroupOf`: `(A g P)ᴴ v = (A P)ᴴ g⁻¹ v`.
* `Matrix.mul_conjTranspose_val_inv_eq_val_mul_of_mem_unitaryGroupOf`: for `A * A = 1`,
  `A * (g⁻¹)ᴴ = g * A`.
* `Matrix.unitaryGroupOf.orbit_subset_gramFiber`: the frames in the orbit of `X` under
  `unitaryGroupOf A` have the Gram matrix `Xᴴ A X` of `X`.
* `Matrix.mulVec_mem_orthogonal_of_mul_eq_op_smul`: an element of `unitaryGroupOf A` with
  `g C = C c` for a unit `c` keeps the orthogonal of the columns of `C`, and over a field
  `Matrix.mulVec_mem_orthogonal_of_mem_unitaryGroupOf_of_mapsTo`: one keeping a subspace keeps its
  orthogonal.
* `Matrix.mul_val_apply_eq_apply_of_mem_unitaryGroupOf`: if `g` fixes the basis vector `x`, the
  row `x` of `A * g` is that of `A`.
* `Matrix.unitaryGroupOf_one`: `unitaryGroupOf 1` is the unitary subgroup of `GL n R`.
* `Matrix.unitaryGroupOf_neg`: the forms `A` and `-A` have the same unitary group, and
  `Matrix.neg_mem_unitaryGroupOf_iff`: `-g` preserves the form exactly when `g` does.
* `Matrix.conjTranspose_mul_eq_neg_mul_of_mem_unitaryGroupOf`: `δᴴ * A = -(A * ε)` for `δ` in
  `unitaryGroupOf A` and `δ * ε = -1`.
* `Matrix.mem_unitary_iff_commute_of_mem_unitaryGroupOf`: for invertible `A`, an element of
  `unitaryGroupOf A` is unitary exactly when it commutes with `A`.
* `Matrix.inv_mul_mul_mem_unitaryGroupOf`: conjugation by an invertible `x` pulling the form `A`
  back to `B` (`star x * A * x = B`) maps `unitaryGroupOf A` into `unitaryGroupOf B`, and
  `Matrix.star_mul_mul_mul_eq_of_mem_unitaryGroupOf`: such an `x` still pulls `A` back to `B` after
  right multiplication by `unitaryGroupOf B`.
* `Matrix.mem_unitaryGroupOf_star_inv_mul_mul_inv_iff_of_mul_eq_mul`: for invertible `P` with
  `P g = g' P`, `g'` preserves the transported form `star P⁻¹ * A * P⁻¹` exactly when `g` preserves
  `A`. Positivity of the transported form is Mathlib's
  `Matrix.IsUnit.posDef_star_left_conjugate_iff`.
* `Matrix.map_mem_unitaryGroupOf`: a ring homomorphism commuting with the involutions maps
  `unitaryGroupOf A` into `unitaryGroupOf (A.map f)`.
* `Matrix.inv_mul_map_mul_mem_unitaryGroupOf`: if `x` and `y` carry the images of the forms `A`
  and `B` to the same form `C`, and `star a * B * a = A`, then `y⁻¹ * a * x` is in
  `unitaryGroupOf C`.
* `Matrix.val_inv_of_mem_unitaryGroupOf`: the inverse of `g` is `A⁻¹ * star g * A`.
* `Matrix.star_inv_mem_unitaryGroupOf`: for `S * K = 1` over a commutative star semiring,
  `g ∈ unitaryGroupOf S` implies `star g⁻¹ ∈ unitaryGroupOf K`.
* `Matrix.star_dotProduct_mulVec_self_eq_zero_of_mem_unitaryGroupOf`: an eigenvector of
  `g ∈ unitaryGroupOf A` for an eigenvalue `c` with `star c * c ≠ 1` is null for the form.
* `Matrix.exists_mulVec_eq_inv_star_smul_of_mem_unitaryGroupOf`: over a field and for invertible
  `A`, if `c` is an eigenvalue of `g ∈ unitaryGroupOf A`, so is `(star c)⁻¹`.

Base change along a star-preserving ring map is bundled as `Matrix.unitaryGroupOf.map` (and
`Matrix.unitaryGroupOf.mapOfEq` when transporting the target form along an equality); they are
injective when the ring map is (`Matrix.unitaryGroupOf.map_injective`,
`Matrix.unitaryGroupOf.mapOfEq_injective`).
A change of frame is bundled as `Matrix.unitaryGroupOf.frameEquiv`, over any star semiring;
it does not require an algebra over a scalar field. Their coercion lemmas expose the underlying
maps on general linear groups.
-/

public section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

section Semiring

variable {R : Type*} [Semiring R] [StarRing R]

/-- The **unitary group of a sesquilinear form**: the invertible matrices `g` with
`star g * A * g = A`, that is the invertible matrices preserving the form
`⟨z, w⟩ = star z ⬝ᵥ A *ᵥ w` of Gram matrix `A`. For `A = 1` this is the unitary group, and for
`A = diag(1, …, 1, -1, …, -1)` it is the indefinite unitary group
`TauCeti.Matrix.indefiniteUnitaryGroup`. -/
def unitaryGroupOf (A : Matrix n n R) : Subgroup (GL n R) where
  carrier := {g | star (g : Matrix n n R) * A * g = A}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, star_mul] at *
    calc _ = star (b : Matrix n n R) * (star (a : Matrix n n R) * A * a) * b := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [ha, hb]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at *
    calc _ = star (↑a⁻¹ : Matrix n n R) * (star (a : Matrix n n R) * A * a) * ↑a⁻¹ := by
          rw [ha]
      _ = star ((a : Matrix n n R) * ↑a⁻¹) * A * ((a : Matrix n n R) * ↑a⁻¹) := by
          simp only [star_mul, Matrix.mul_assoc]
      _ = _ := by simp

variable {A : Matrix n n R}

/-- Membership in `unitaryGroupOf A` is the equation `star g * A * g = A`. -/
theorem mem_unitaryGroupOf_iff {g : GL n R} :
    g ∈ unitaryGroupOf A ↔ star (g : Matrix n n R) * A * g = A :=
  Iff.rfl

/-- Two elements of `unitaryGroupOf A` are equal when their matrices are. -/
@[ext]
theorem unitaryGroupOf.ext {g h : unitaryGroupOf A}
    (H : ((g : GL n R) : Matrix n n R) = ((h : GL n R) : Matrix n n R)) : g = h :=
  Subtype.ext <| Units.ext H

/-- **`unitaryGroupOf A` is the group of isometries of the form**: `g ∈ unitaryGroupOf A` exactly
when `⟨g x, g y⟩ = ⟨x, y⟩` for all `x` and `y`, where `⟨x, y⟩ = star x ⬝ᵥ A *ᵥ y`. -/
theorem mem_unitaryGroupOf_iff_forall_dotProduct {g : GL n R} :
    g ∈ unitaryGroupOf A ↔ ∀ x y : n → R,
      star ((g : Matrix n n R) *ᵥ x) ⬝ᵥ A *ᵥ (g *ᵥ y) = star x ⬝ᵥ A *ᵥ y := by
  -- `⟨g x, g y⟩` is the value at `(x, y)` of the form of `star g * A * g`.
  have key (x y : n → R) : star ((g : Matrix n n R) *ᵥ x) ⬝ᵥ A *ᵥ ((g : Matrix n n R) *ᵥ y) =
      star x ⬝ᵥ (star (g : Matrix n n R) * A * (g : Matrix n n R)) *ᵥ y := by
    rw [star_eq_conjTranspose, star_dotProduct_conjTranspose_mul_mul_mulVec]
  simp only [key, mem_unitaryGroupOf_iff]
  refine ⟨fun h x y ↦ by rw [h], fun h ↦ ?_⟩
  -- Evaluate both forms at pairs of standard basis vectors.
  ext i j
  simpa [mulVec_single_one, Pi.star_single] using h (Pi.single i 1) (Pi.single j 1)

/-- For an element `g` of `unitaryGroupOf A`, `A * g⁻¹ = star g * A`; no invertibility of `A` is
needed. -/
theorem mul_val_inv_eq_star_mul_of_mem_unitaryGroupOf {g : GL n R} (hg : g ∈ unitaryGroupOf A) :
    A * (↑g⁻¹ : Matrix n n R) = star (g : Matrix n n R) * A := by
  calc A * (↑g⁻¹ : Matrix n n R) = star (g : Matrix n n R) * A * g * (↑g⁻¹ : Matrix n n R) := by
        rw [mem_unitaryGroupOf_iff.mp hg]
    _ = star (g : Matrix n n R) * A := by
        rw [Matrix.mul_assoc _ (g : Matrix n n R), Units.mul_inv, Matrix.mul_one]

/-- For an element `g` of `unitaryGroupOf A`, `A * g = star g⁻¹ * A`. -/
theorem mul_val_eq_star_val_inv_mul_of_mem_unitaryGroupOf {g : GL n R}
    (hg : g ∈ unitaryGroupOf A) : A * (g : Matrix n n R) = star (↑g⁻¹ : Matrix n n R) * A := by
  simpa using mul_val_inv_eq_star_mul_of_mem_unitaryGroupOf (inv_mem hg)

/-- For an element `g` of `unitaryGroupOf A`, the `A`-pairing with `g⁻¹ w` is the `A`-pairing
with `w` after `g`: `star (g⁻¹ w) A = (star w A) g`. -/
theorem star_val_inv_mulVec_vecMul_of_mem_unitaryGroupOf {g : GL n R}
    (hg : g ∈ unitaryGroupOf A) (w : n → R) :
    star ((↑g⁻¹ : Matrix n n R) *ᵥ w) ᵥ* A = star w ᵥ* A ᵥ* (g : Matrix n n R) := by
  rw [star_mulVec, vecMul_vecMul, vecMul_vecMul, ← star_eq_conjTranspose,
    mul_val_eq_star_val_inv_mul_of_mem_unitaryGroupOf hg]

/-- For an involution `A` (`A * A = 1`) and an element `g` of `unitaryGroupOf A`,
`A * (g⁻¹)ᴴ = g * A`. -/
theorem mul_conjTranspose_val_inv_eq_val_mul_of_mem_unitaryGroupOf (hA : A * A = 1) {g : GL n R}
    (hg : g ∈ unitaryGroupOf A) : A * (↑g⁻¹ : Matrix n n R)ᴴ = (g : Matrix n n R) * A := by
  have h := mul_val_eq_star_val_inv_mul_of_mem_unitaryGroupOf hg
  rw [← star_eq_conjTranspose, ← Matrix.mul_one (A * _), ← hA, ← Matrix.mul_assoc,
    Matrix.mul_assoc A, ← h, ← Matrix.mul_assoc, hA, Matrix.one_mul]

/-- For an element `g` of `unitaryGroupOf A`, `(A g P)ᴴ v = (A P)ᴴ g⁻¹ v`. -/
theorem conjTranspose_mul_mul_mulVec_of_mem_unitaryGroupOf {κ : Type*} {g : GL n R}
    (hg : g ∈ unitaryGroupOf A) (P : Matrix n κ R) (v : n → R) :
    (A * ((g : Matrix n n R) * P))ᴴ *ᵥ v = (A * P)ᴴ *ᵥ ((↑g⁻¹ : Matrix n n R) *ᵥ v) := by
  -- `gᴴ Aᴴ = Aᴴ g⁻¹` is the conjugate transpose of `A g = star g⁻¹ A`.
  have h' := congrArg conjTranspose (mul_val_inv_eq_star_mul_of_mem_unitaryGroupOf (inv_mem hg))
  simp only [inv_inv, conjTranspose_mul, star_eq_conjTranspose, conjTranspose_conjTranspose] at h'
  rw [mulVec_mulVec, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, Matrix.mul_assoc,
    h', ← Matrix.mul_assoc]

/-- If an element `g` of `unitaryGroupOf A` fixes the basis vector `x`, then the row `x` of
`A * g` is that of `A`. -/
theorem mul_val_apply_eq_apply_of_mem_unitaryGroupOf {g : GL n R} (hg : g ∈ unitaryGroupOf A)
    {x : n} (hx : ∀ m, (g : Matrix n n R) m x = (1 : Matrix n n R) m x) (k : n) :
    (A * (g : Matrix n n R)) x k = A x k := by
  -- The row `x` of `star g` is that of `1`, and `star g * A * g = A`.
  have hrow (m : n) : star (g : Matrix n n R) x m = (1 : Matrix n n R) x m := by
    rw [star_apply, hx m]
    rcases eq_or_ne m x with rfl | h
    · simp
    · simp [h, h.symm]
  calc (A * (g : Matrix n n R)) x k = ((1 : Matrix n n R) * (A * (g : Matrix n n R))) x k := by
        rw [Matrix.one_mul]
    _ = (star (g : Matrix n n R) * (A * (g : Matrix n n R))) x k := by
        simp only [Matrix.mul_apply, hrow]
    _ = A x k := by rw [← Matrix.mul_assoc, mem_unitaryGroupOf_iff.1 hg]

/-- An element `g` of `unitaryGroupOf A` satisfies `gᴴ (A g) = A`, the right-associated form of
`star g * A * g = A`. -/
theorem unitaryGroupOf.conjTranspose_mul_mul_cancel (g : unitaryGroupOf A) :
    ((g : GL n R) : Matrix n n R)ᴴ * (A * ((g : GL n R) : Matrix n n R)) = A := by
  rw [← Matrix.mul_assoc, ← star_eq_conjTranspose, mem_unitaryGroupOf_iff.mp g.property]

/-- An element `g` of `unitaryGroupOf A` cancels against its conjugate transpose around `A`:
`gᴴ (A (g X)) = A X`. -/
theorem unitaryGroupOf.conjTranspose_mul_mul_mul_cancel (g : unitaryGroupOf A) {m : Type*}
    (X : Matrix n m R) :
    ((g : GL n R) : Matrix n n R)ᴴ * (A * (((g : GL n R) : Matrix n n R) * X)) = A * X := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ A,
    unitaryGroupOf.conjTranspose_mul_mul_cancel]

/-- An element `g` of `unitaryGroupOf A` preserves the Gram matrix of any family `X` for `A`:
`(g X)ᴴ A (g X) = Xᴴ A X`. -/
theorem unitaryGroupOf.conjTranspose_mul_mul_mul_self (g : unitaryGroupOf A) {m : Type*}
    (X : Matrix n m R) :
    (((g : GL n R) : Matrix n n R) * X)ᴴ * A * (((g : GL n R) : Matrix n n R) * X) =
      Xᴴ * A * X := by
  rw [conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    unitaryGroupOf.conjTranspose_mul_mul_mul_cancel, ← Matrix.mul_assoc]

/-- **The unitary group of the identity form is the unitary subgroup** of `GL n R`: both consist
of the invertible matrices `g` with `star g * g = 1`, which for an invertible `g` also gives
`g * star g = 1`. -/
theorem unitaryGroupOf_one : unitaryGroupOf (1 : Matrix n n R) = unitarySubgroup (GL n R) := by
  ext g
  rw [mem_unitaryGroupOf_iff, Matrix.mul_one, mem_unitarySubgroup_iff, Unitary.mem_iff,
    and_iff_left_of_imp fun h ↦ mul_eq_one_iff_inv_eq.2 (mul_eq_one_iff_eq_inv.1 h).symm,
    Units.ext_iff, Units.val_mul, Units.coe_star, Units.val_one]

/-- **Unitarity from commuting with the form.** For an invertible Gram matrix `A`, an element of
`unitaryGroupOf A` is unitary for the ordinary metric exactly when it commutes with `A`. -/
theorem mem_unitary_iff_commute_of_mem_unitaryGroupOf {g : GL n R} (hA : IsUnit A)
    (hg : g ∈ unitaryGroupOf A) :
    (g : Matrix n n R) ∈ unitary (Matrix n n R) ↔ Commute (g : Matrix n n R) A := by
  have hgA := mem_unitaryGroupOf_iff.mp hg
  refine ⟨fun hu ↦ (commute_unitary_iff_star_left_conjugate hu).2 hgA, fun h ↦ ?_⟩
  · have h₁ : star (g : Matrix n n R) * g = 1 := hA.mul_right_cancel (by
      rw [Matrix.one_mul, Matrix.mul_assoc, h.eq, ← Matrix.mul_assoc]
      exact hgA)
    -- a left inverse of the invertible `g` is its inverse
    exact Unitary.mem_iff.mpr ⟨h₁, by rw [Units.eq_inv_of_mul_eq_one_right h₁, Units.mul_inv]⟩

/-- **Conjugation by an invertible matrix pulling back the form.** If `x` pulls the form of Gram
matrix `A` back to the form of Gram matrix `B`, that is `star x * A * x = B`, then
`g ↦ x⁻¹ * g * x` maps `unitaryGroupOf A` into `unitaryGroupOf B`. -/
theorem inv_mul_mul_mem_unitaryGroupOf {B : Matrix n n R} {x : GL n R}
    (hx : star (x : Matrix n n R) * A * x = B) {g : GL n R} (hg : g ∈ unitaryGroupOf A) :
    x⁻¹ * g * x ∈ unitaryGroupOf B := by
  rw [mem_unitaryGroupOf_iff] at hg ⊢
  set y : Matrix n n R := ((x⁻¹ : GL n R) : Matrix n n R)
  -- `x⁻¹` pulls the form `B` back to the form `A`: this is the Gram identity for `F = x⁻¹`.
  have h : star y * B * y = A := by
    have h := conjTranspose_mul_mul_mul_of_star_mul_mul_eq hx y y
    rw [Units.mul_inv, conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at h
    rw [star_eq_conjTranspose, ← h]
  -- `(x⁻¹ (g x))ᴴ B (x⁻¹ (g x)) = (g x)ᴴ A (g x) = xᴴ A x = B`
  have h' := conjTranspose_mul_mul_mul_of_star_mul_mul_eq h ((g * x : GL n R) : Matrix n n R)
    ((g * x : GL n R) : Matrix n n R)
  rw [Units.val_mul, conjTranspose_mul_mul_mul_of_star_mul_mul_eq hg,
    ← star_eq_conjTranspose (x : Matrix n n R), hx] at h'
  simpa only [y, Units.val_mul, Matrix.mul_assoc, star_eq_conjTranspose] using h'

/-- **The transported form in new coordinates.** Let `P` be invertible with `P g = g' P`, so that
`g' = P g P⁻¹` is `g` written in the coordinates `x' = P x`. Then `g'` preserves the transported
form, of Gram matrix `star P⁻¹ * A * P⁻¹`, exactly when `g` preserves the form of `A`. -/
theorem mem_unitaryGroupOf_star_inv_mul_mul_inv_iff_of_mul_eq_mul {P g g' : GL n R}
    (h : (P : Matrix n n R) * g = g' * P) :
    g' ∈ unitaryGroupOf
        (star ((P⁻¹ : GL n R) : Matrix n n R) * A * ((P⁻¹ : GL n R) : Matrix n n R)) ↔
      g ∈ unitaryGroupOf A := by
  have hg' : g' = P * g * P⁻¹ := Units.ext <| by
    rw [Units.val_mul, Units.val_mul, h, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  -- `P` pulls the transported form back to the form of `A`.
  have hP : star (P : Matrix n n R) *
      (star ((P⁻¹ : GL n R) : Matrix n n R) * A * ((P⁻¹ : GL n R) : Matrix n n R)) * P = A := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← star_mul, Units.inv_mul, star_one,
      Matrix.one_mul, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  subst hg'
  refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · simpa [mul_assoc] using inv_mul_mul_mem_unitaryGroupOf hP hg
  · simpa using inv_mul_mul_mem_unitaryGroupOf (x := P⁻¹) rfl hg

/-- A matrix is self-adjoint for `J` if and only if it is Hermitian in a frame that pulls `J`
back to the identity form. -/
theorem GeneralLinearGroup.isHermitian_inv_mul_mul_iff (F : GL n R) {J P : Matrix n n R}
    (hF : (F : Matrix n n R)ᴴ * J * F = 1) :
    ((↑F⁻¹ : Matrix n n R) * P * (F : Matrix n n R)).IsHermitian ↔ Pᴴ * J = J * P := by
  have hF' : star (F : Matrix n n R) * J * F = 1 := by
    simpa only [star_eq_conjTranspose] using hF
  have hJ : J.IsHermitian := by
    apply isHermitian_iff_isSelfAdjoint.2
    apply (F.isUnit.isSelfAdjoint_conjugate_iff').1
    rw [hF']
    exact IsSelfAdjoint.one _
  have hinv := Units.eq_inv_of_mul_eq_one_right hF'
  -- The matrix in the new frame is the star-congruence of `J * P` by `F`.
  calc
    _ ↔ IsSelfAdjoint (star (F : Matrix n n R) * (J * P) * F) := by
      rw [← hinv, Matrix.mul_assoc _ J P, isHermitian_iff_isSelfAdjoint]
    _ ↔ IsSelfAdjoint (J * P) := F.isUnit.isSelfAdjoint_conjugate_iff'
    _ ↔ _ := by rw [isSelfAdjoint_iff, star_eq_conjTranspose, conjTranspose_mul, hJ.eq]

namespace unitaryGroupOf

/-- Change of frame for unitary groups over a star semiring. The forward map is
`g ↦ x⁻¹ g x`, where `star x * A * x = B`. -/
def frameEquiv {B : Matrix n n R} {x : GL n R}
    (hx : star (x : Matrix n n R) * A * x = B) : unitaryGroupOf A ≃* unitaryGroupOf B :=
  have hx' : star ((x⁻¹ : GL n R) : Matrix n n R) * B * (x⁻¹ : GL n R) = A := by
    have h := conjTranspose_mul_mul_mul_of_star_mul_mul_eq hx
      ((x⁻¹ : GL n R) : Matrix n n R) ((x⁻¹ : GL n R) : Matrix n n R)
    simpa only [Units.mul_inv, conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
      star_eq_conjTranspose] using h.symm
  { toFun g := ⟨x⁻¹ * g * x, inv_mul_mul_mem_unitaryGroupOf hx g.property⟩
    invFun g := ⟨x * g * x⁻¹, by
      simpa only [inv_inv] using inv_mul_mul_mem_unitaryGroupOf hx' g.property⟩
    left_inv g := Subtype.ext (by simp [mul_assoc])
    right_inv g := Subtype.ext (by simp [mul_assoc])
    map_mul' g h := Subtype.ext (by simp [mul_assoc]) }

@[simp]
theorem coe_frameEquiv {B : Matrix n n R} {x : GL n R}
    (hx : star (x : Matrix n n R) * A * x = B) (g : unitaryGroupOf A) :
    (frameEquiv hx g : GL n R) = x⁻¹ * g * x :=
  (rfl)

/-- The inverse change of frame sends `g` to `x * g * x⁻¹`. -/
@[simp]
theorem coe_frameEquiv_symm {B : Matrix n n R} {x : GL n R}
    (hx : star (x : Matrix n n R) * A * x = B) (g : unitaryGroupOf B) :
    ((frameEquiv hx).symm g : GL n R) = x * g * x⁻¹ :=
  (rfl)

end unitaryGroupOf

/-- If `x` pulls the form of Gram matrix `A` back to the form of Gram matrix `B`, that is
`star x * A * x = B`, then so does `x * g` for every `g ∈ unitaryGroupOf B`. -/
theorem star_mul_mul_mul_eq_of_mem_unitaryGroupOf {B x : Matrix n n R}
    (hx : star x * A * x = B) {g : GL n R} (hg : g ∈ unitaryGroupOf B) :
    star (x * (g : Matrix n n R)) * A * (x * (g : Matrix n n R)) = B := by
  rw [star_eq_conjTranspose, conjTranspose_mul_mul_mul_of_star_mul_mul_eq hx,
    ← star_eq_conjTranspose, mem_unitaryGroupOf_iff.1 hg]

/-- An element `g` of `unitaryGroupOf A` with `g C = C c` (written `MulOpposite.op c • C`) for a
unit `c` maps the orthogonal `{v | Cᴴ A v = 0}` of the columns of `C` into itself. The case
`c = 1` covers a `g` fixing the columns of `C`. -/
theorem mulVec_mem_orthogonal_of_mul_eq_op_smul {m : Type*} {C : Matrix n m R} {g : GL n R}
    (hg : g ∈ unitaryGroupOf A) {c : Rˣ}
    (hgC : (g : Matrix n n R) * C = MulOpposite.op (c : R) • C) {v : n → R}
    (hv : (Cᴴ * A) *ᵥ v = 0) : (Cᴴ * A) *ᵥ ((g : Matrix n n R) *ᵥ v) = 0 := by
  -- `(C c)ᴴ = star c • Cᴴ`, so `star c • Cᴴ A g = Cᴴ A` from `gᴴ A g = A`.
  have hC : (MulOpposite.op (c : R) • C)ᴴ = star (c : R) • Cᴴ := by
    ext i j
    simp [star_mul]
  have h := conjTranspose_mul_mul_mul_of_star_mul_mul_eq (A := A) (B := A)
    (x := (g : Matrix n n R)) (mem_unitaryGroupOf_iff.mp hg) C (1 : Matrix n n R)
  rw [hgC, Matrix.mul_one, Matrix.mul_one, hC, Matrix.smul_mul, Matrix.smul_mul] at h
  have h' : Cᴴ * A * (g : Matrix n n R) = star ((c⁻¹ : Rˣ) : R) • (Cᴴ * A) := calc
    _ = star ((c⁻¹ : Rˣ) : R) • (star (c : R) • (Cᴴ * A * (g : Matrix n n R))) := by
      rw [smul_smul, ← star_mul, Units.mul_inv, star_one, one_smul]
    _ = star ((c⁻¹ : Rˣ) : R) • (Cᴴ * A) := by rw [h]
  rw [mulVec_mulVec, h', smul_mulVec, hv, smul_zero]

end Semiring

section Field

variable {K : Type*} [Field K] [StarRing K]

/-- **A unitary matrix keeping a subspace keeps its orthogonal.** If `g` is unitary for `A` and
keeps the subspace `W`, it keeps the vectors `v` with `a* A v = 0` for all `a ∈ W`. -/
theorem mulVec_mem_orthogonal_of_mem_unitaryGroupOf_of_mapsTo {A : Matrix n n K} {g : GL n K}
    (hg : g ∈ unitaryGroupOf A) {W : Submodule K (n → K)}
    (hgW : ∀ a ∈ W, (g : Matrix n n K) *ᵥ a ∈ W) {v : n → K}
    (hv : ∀ a ∈ W, star a ⬝ᵥ A *ᵥ v = 0) (a : n → K) (ha : a ∈ W) :
    star a ⬝ᵥ A *ᵥ ((g : Matrix n n K) *ᵥ v) = 0 := by
  -- `g` is injective, hence maps `W` onto `W`.
  have hgW' (b : n → K) (hb : b ∈ W) : (g : Matrix n n K).mulVecLin b ∈ W := by
    rw [mulVecLin_apply]
    exact hgW b hb
  obtain ⟨b, hb, rfl⟩ := (LinearMap.injOn_iff_surjOn hgW').1
    (mulVec_injective_of_isUnit g.isUnit).injOn ha
  rw [mulVecLin_apply, mem_unitaryGroupOf_iff_forall_dotProduct.1 hg]
  exact hv b hb

end Field

/-- **Negating the form keeps the unitary group**: `unitaryGroupOf (-A) = unitaryGroupOf A`. -/
@[simp]
theorem unitaryGroupOf_neg {R : Type*} [Ring R] [StarRing R] (A : Matrix n n R) :
    unitaryGroupOf (-A) = unitaryGroupOf A := by
  ext g
  simp only [mem_unitaryGroupOf_iff, Matrix.mul_neg, Matrix.neg_mul, neg_inj]

section Ring

variable {R : Type*} [Ring R] [StarRing R] {A : Matrix n n R}

/-- The negative `-g` lies in `unitaryGroupOf A` exactly when `g` does. -/
@[simp]
theorem neg_mem_unitaryGroupOf_iff {g : GL n R} : -g ∈ unitaryGroupOf A ↔ g ∈ unitaryGroupOf A := by
  simp only [mem_unitaryGroupOf_iff, Units.val_neg, star_neg, Matrix.neg_mul, Matrix.mul_neg,
    neg_neg]

/-- For an element `δ` of `unitaryGroupOf A` and a matrix `ε` with `δ * ε = -1`,
`δᴴ * A = -(A * ε)`. -/
theorem conjTranspose_mul_eq_neg_mul_of_mem_unitaryGroupOf {δ : GL n R}
    (hδ : δ ∈ unitaryGroupOf A) {ε : Matrix n n R} (h : (δ : Matrix n n R) * ε = -1) :
    (δ : Matrix n n R)ᴴ * A = -(A * ε) := by
  have hinv : (↑δ⁻¹ : Matrix n n R) = -ε :=
    Units.inv_eq_of_mul_eq_one_right (by rw [Matrix.mul_neg, h, neg_neg])
  rw [← star_eq_conjTranspose, ← mul_val_inv_eq_star_mul_of_mem_unitaryGroupOf hδ, hinv,
    Matrix.mul_neg]

namespace unitaryGroupOf

/-- The bijection `ε ↦ -ε⁻¹` of the unitary group of a form over a ring, which is its own inverse.
It pairs `ε` with the element `δ` such that `δ * ε = -1`. -/
def negInvEquiv (A : Matrix n n R) : unitaryGroupOf A ≃ unitaryGroupOf A :=
  Function.Involutive.toPerm
    (fun ε ↦ ⟨-(ε : GL n R)⁻¹, neg_mem_unitaryGroupOf_iff.2 (inv_mem ε.property)⟩)
    fun ε ↦ Subtype.ext (by simp)

@[simp]
theorem coe_negInvEquiv (ε : unitaryGroupOf A) : (negInvEquiv A ε : GL n R) = -(ε : GL n R)⁻¹ :=
  (rfl)

/-- The bijection `ε ↦ -ε⁻¹` is its own inverse. -/
@[simp]
theorem negInvEquiv_symm : (negInvEquiv A).symm = negInvEquiv A :=
  Function.Involutive.toPerm_symm _

end unitaryGroupOf

end Ring

section CommSemiring

variable {R : Type*} [CommSemiring R] [StarRing R]

/-- If `S * K = 1` over a commutative star semiring, then `g ∈ unitaryGroupOf S` implies
`star g⁻¹ ∈ unitaryGroupOf K` (i.e. `g⁻¹ * K * (g⁻¹)ᴴ = K`). -/
theorem star_inv_mem_unitaryGroupOf {S K : Matrix n n R} (hSK : S * K = 1)
    {g : GL n R} (hg : g ∈ unitaryGroupOf S) :
    star g⁻¹ ∈ unitaryGroupOf K := by
  have hKS : K * S = 1 := mul_eq_one_comm.mp hSK
  have h1 : star ((g⁻¹ : GL n R) : Matrix n n R) * S = S * g := by
    have h := congrArg (star ((g⁻¹ : GL n R) : Matrix n n R) * ·) (mem_unitaryGroupOf_iff.mp hg)
    simpa only [← Matrix.mul_assoc, ← star_mul, Units.mul_inv, star_one, Matrix.one_mul] using
      h.symm
  rw [mem_unitaryGroupOf_iff, Units.coe_star, star_star]
  calc ((g⁻¹ : GL n R) : Matrix n n R) * K * star ((g⁻¹ : GL n R) : Matrix n n R)
      = ((g⁻¹ : GL n R) : Matrix n n R) * K *
          (star ((g⁻¹ : GL n R) : Matrix n n R) * S) * K := by
        rw [Matrix.mul_assoc _ _ K, Matrix.mul_assoc _ S K, hSK, Matrix.mul_one]
    _ = ((g⁻¹ : GL n R) : Matrix n n R) * (K * S) * g * K := by
        rw [h1]; simp only [Matrix.mul_assoc]
    _ = K := by rw [hKS, Matrix.mul_one, Units.inv_mul, Matrix.one_mul]

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R] [StarRing R] {A : Matrix n n R}

/-- **The inverse of an element of `unitaryGroupOf A`**, for invertible `A`, is
`A⁻¹ * star g * A`. -/
theorem val_inv_of_mem_unitaryGroupOf (hA : IsUnit A) {g : GL n R} (hg : g ∈ unitaryGroupOf A) :
    (↑g⁻¹ : Matrix n n R) = A⁻¹ * star (g : Matrix n n R) * A :=
  Units.inv_eq_of_mul_eq_one_left <| by
    have h := mem_unitaryGroupOf_iff.mp hg
    simp only [Matrix.mul_assoc] at h ⊢
    rw [h, nonsing_inv_mul _ ((isUnit_iff_isUnit_det A).mp hA)]

/-- A ring homomorphism commuting with the involutions maps `unitaryGroupOf A` into
`unitaryGroupOf (A.map f)`. -/
theorem map_mem_unitaryGroupOf {S : Type*} [CommRing S] [StarRing S] {f : R →+* S}
    (hf : ∀ r, f (star r) = star (f r)) {g : GL n R} (hg : g ∈ unitaryGroupOf A) :
    GeneralLinearGroup.map f g ∈ unitaryGroupOf (A.map f) := by
  -- Apply `f` entrywise to the equation `gᴴ A g = A`.
  have h := congrArg (fun M ↦ M.map f) (mem_unitaryGroupOf_iff.1 hg)
  simp only [Matrix.map_mul, star_eq_conjTranspose, conjTranspose_map f hf] at h
  rw [mem_unitaryGroupOf_iff, GeneralLinearGroup.val_map_apply, star_eq_conjTranspose, h]

/-- If `x` and `y` carry the images under `f` of the forms `A` and `B` to the same form `C`, and `a`
satisfies `star a * B * a = A`, then `y⁻¹ * a * x` preserves the form `C`. -/
theorem inv_mul_map_mul_mem_unitaryGroupOf {S : Type*} [CommRing S] [StarRing S] {f : R →+* S}
    (hf : ∀ r, f (star r) = star (f r)) {x y : GL n S} {a : GL n R} {B : Matrix n n R}
    {C : Matrix n n S} (hx : star (x : Matrix n n S) * A.map f * x = C)
    (hy : star (y : Matrix n n S) * B.map f * y = C)
    (ha : star (a : Matrix n n R) * B * a = A) :
    y⁻¹ * GeneralLinearGroup.map f a * x ∈ unitaryGroupOf C := by
  have hax : star (↑(GeneralLinearGroup.map f a * x) : Matrix n n S) * B.map f *
      (↑(GeneralLinearGroup.map f a * x) : Matrix n n S) = C := by
    rw [← hx, ← ha, star_eq_conjTranspose (a : Matrix n n R), ← conjTranspose_map_mul_mul hf]
    simp only [Units.val_mul, GeneralLinearGroup.val_map_apply, star_eq_conjTranspose,
      conjTranspose_mul, Matrix.mul_assoc]
  -- `y⁻¹ a x` is the conjugate by `y` of the isometry `a x y⁻¹` of the form `B`.
  have h := inv_mul_mul_mem_unitaryGroupOf hy
    (mem_unitaryGroupOf_iff.mpr (Units.star_mul_inv_mul_eq_of_star_mul_mul_eq hax hy))
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using h

namespace unitaryGroupOf

/-- Base change of unitary groups along a ring homomorphism commuting with star. -/
def map {S : Type*} [CommRing S] [StarRing S] {f : R →+* S}
    (hf : ∀ r, f (star r) = star (f r)) : unitaryGroupOf A →* unitaryGroupOf (A.map f) :=
  ((GeneralLinearGroup.map f).comp (unitaryGroupOf A).subtype).codRestrict _
    fun g ↦ map_mem_unitaryGroupOf hf g.property

@[simp]
theorem coe_map {S : Type*} [CommRing S] [StarRing S] {f : R →+* S}
    (hf : ∀ r, f (star r) = star (f r)) (g : unitaryGroupOf A) :
    (map hf g : GL n S) = GeneralLinearGroup.map f (g : GL n R) :=
  (rfl)

/-- Base change of unitary groups along an injective ring homomorphism is injective. -/
theorem map_injective {S : Type*} [CommRing S] [StarRing S] {f : R →+* S}
    (hf : ∀ r, f (star r) = star (f r)) (hinj : Function.Injective f) :
    Function.Injective (map (A := A) hf) := fun g h hgh ↦
  Subtype.ext <| Units.ext <| Matrix.map_injective hinj <| by
    simpa only [coe_map, GeneralLinearGroup.val_map_apply] using
      congrArg (fun u : unitaryGroupOf (A.map f) ↦ ((u : GL n S) : Matrix n n S)) hgh

/-- Base change of unitary groups along a star-preserving ring homomorphism, transporting the
target form `A.map f` along an equality `A.map f = B`. -/
def mapOfEq {S : Type*} [CommRing S] [StarRing S] {f : R →+* S}
    (hf : ∀ r, f (star r) = star (f r)) {B : Matrix n n S} (hAB : A.map f = B) :
    unitaryGroupOf A →* unitaryGroupOf B :=
  (MulEquiv.subgroupCongr (congrArg unitaryGroupOf hAB)).toMonoidHom.comp (map hf)

@[simp]
theorem coe_mapOfEq {S : Type*} [CommRing S] [StarRing S] {f : R →+* S}
    (hf : ∀ r, f (star r) = star (f r)) {B : Matrix n n S} (hAB : A.map f = B)
    (g : unitaryGroupOf A) :
    (mapOfEq hf hAB g : GL n S) = GeneralLinearGroup.map f (g : GL n R) := by
  cases hAB
  exact coe_map hf g

/-- Base change of unitary groups along an injective ring homomorphism with transported target form
is injective. -/
theorem mapOfEq_injective {S : Type*} [CommRing S] [StarRing S] {f : R →+* S}
    (hf : ∀ r, f (star r) = star (f r)) {B : Matrix n n S} (hAB : A.map f = B)
    (hinj : Function.Injective f) :
    Function.Injective (mapOfEq (A := A) hf hAB) := by
  rw [mapOfEq, MonoidHom.coe_comp]
  exact (MulEquiv.injective _).comp (map_injective hf hinj)

/-- A matrix preserving the form of an invertible Gram matrix `A` is invertible, with inverse
`A⁻¹ * star M * A`: this is the element of `unitaryGroupOf A` it defines. -/
noncomputable def ofMatrix (hA : IsUnit A) (M : Matrix n n R) (hM : star M * A * M = A) :
    unitaryGroupOf A :=
  have h : A⁻¹ * star M * A * M = 1 := by
    simp only [Matrix.mul_assoc] at hM ⊢
    rw [hM, nonsing_inv_mul _ ((isUnit_iff_isUnit_det A).mp hA)]
  ⟨⟨M, A⁻¹ * star M * A, mul_eq_one_comm.mp h, h⟩, hM⟩

@[simp]
theorem val_ofMatrix (hA : IsUnit A) (M : Matrix n n R) (hM : star M * A * M = A) :
    ((ofMatrix hA M hM : GL n R) : Matrix n n R) = M :=
  (rfl)

/-- The frames in the orbit of a frame `X` under `U(A)` have the Gram matrix `Xᴴ A X` of `X`. -/
theorem orbit_subset_gramFiber {m : Type*} (X : Matrix n m R) :
    MulAction.orbit (unitaryGroupOf A) X ⊆ {Y | Yᴴ * A * Y = Xᴴ * A * X} := by
  rintro _ ⟨γ, rfl⟩
  have hγ : star ((γ : GL n R) : Matrix n n R) * A * ((γ : GL n R) : Matrix n n R) = A :=
    mem_unitaryGroupOf_iff.1 γ.property
  rw [Set.mem_ofPred_eq]
  beta_reduce
  rw [MulAction.subgroup_smul_def, GeneralLinearGroup.smul_def]
  exact conjTranspose_mul_mul_mul_of_star_mul_mul_eq hγ X X

end unitaryGroupOf

end CommRing

section Eigenvector

/-- **An eigenvector is null unless its eigenvalue is unitary**: if `g ∈ unitaryGroupOf A` and
`g x = c • x` with `star c * c ≠ 1`, then `star x ⬝ᵥ A *ᵥ x = 0`. -/
theorem star_dotProduct_mulVec_self_eq_zero_of_mem_unitaryGroupOf {R : Type*} [CommRing R]
    [NoZeroDivisors R] [StarRing R] {A : Matrix n n R} {g : GL n R} (hg : g ∈ unitaryGroupOf A)
    {c : R} (hc : star c * c ≠ 1) {x : n → R} (hx : (g : Matrix n n R) *ᵥ x = c • x) :
    star x ⬝ᵥ A *ᵥ x = 0 := by
  have h := mem_unitaryGroupOf_iff_forall_dotProduct.1 hg x x
  rw [hx, star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
  have h0 : (star c * c - 1) * (star x ⬝ᵥ A *ᵥ x) = 0 := by
    rw [sub_mul, one_mul, mul_assoc, h, sub_self]
  exact (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hc)

/-- **The eigenvalues of an isometry are stable under `c ↦ (star c)⁻¹`**: if `A` is invertible and
`g ∈ unitaryGroupOf A` has an eigenvector for `c`, it has one for `(star c)⁻¹`. -/
theorem exists_mulVec_eq_inv_star_smul_of_mem_unitaryGroupOf {K : Type*} [Field K] [StarRing K]
    {A : Matrix n n K} (hA : IsUnit A) {g : GL n K} (hg : g ∈ unitaryGroupOf A) {c : K}
    {v : n → K} (hv : v ≠ 0) (h : (g : Matrix n n K) *ᵥ v = c • v) :
    ∃ x : n → K, x ≠ 0 ∧ (g : Matrix n n K) *ᵥ x = (star c)⁻¹ • x := by
  have hc : star c ≠ 0 := star_ne_zero.2 fun hc ↦ hv <| by
    rw [← one_mulVec v, ← Units.inv_mul g, ← mulVec_mulVec, h, hc, zero_smul, mulVec_zero]
  -- `star c` is an eigenvalue of `star g`, with eigenvector `u` say; take `x = A⁻¹ u`.
  have hdet : ((g : Matrix n n K) - c • 1).det = 0 :=
    exists_mulVec_eq_zero_iff.1 ⟨v, hv, by rw [sub_mulVec, h, smul_mulVec, one_mulVec, sub_self]⟩
  have hdet' : (star (g : Matrix n n K) - star c • 1).det = 0 := by
    rw [← star_one (Matrix n n K), ← star_smul, ← star_sub, star_eq_conjTranspose,
      det_conjTranspose, hdet, star_zero]
  obtain ⟨u, hu, hu'⟩ := exists_mulVec_eq_zero_iff.2 hdet'
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hu'
  have hAu : A *ᵥ (A⁻¹ *ᵥ u) = u := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).1 hA), one_mulVec]
  refine ⟨A⁻¹ *ᵥ u, fun h0 ↦ hu (by rw [← hAu, h0, mulVec_zero]), ?_⟩
  -- `A (g⁻¹ x) = star g (A x) = star c • A x`, and `A` is injective.
  have hinv : ((g⁻¹ : GL n K) : Matrix n n K) *ᵥ (A⁻¹ *ᵥ u) = star c • (A⁻¹ *ᵥ u) := by
    refine mulVec_injective_of_isUnit hA ?_
    rw [mulVec_mulVec, mul_val_inv_eq_star_mul_of_mem_unitaryGroupOf hg, ← mulVec_mulVec, hAu, hu',
      mulVec_smul, hAu]
  rw [eq_inv_smul_iff₀ hc, ← mulVec_smul, ← hinv, mulVec_mulVec, Units.mul_inv, one_mulVec]

end Eigenvector

section Skew

omit [DecidableEq n] in
/-- For a hermitian Gram matrix `A`, a matrix `X` is skew-adjoint for the form of `A`
exactly when `A * X` is skew-hermitian. -/
theorem star_mul_add_mul_eq_zero_iff {R : Type*} [Ring R] [StarRing R]
    {A X : Matrix n n R} (hA : A.IsHermitian) :
    star X * A + A * X = 0 ↔ star (A * X) = -(A * X) := by
  rw [star_mul, star_eq_conjTranspose A, hA.eq, add_eq_zero_iff_eq_neg]

/-- For hermitian `A` and skew-hermitian `Y`, `A⁻¹ * Y` is skew-adjoint for
its form. For singular `A`, the totalized inverse is zero. -/
theorem star_inv_mul_mul_add {R : Type*} [CommRing R] [StarRing R]
    {A Y : Matrix n n R} (hA : A.IsHermitian) (hY : star Y = -Y) :
    star (A⁻¹ * Y) * A + A * (A⁻¹ * Y) = 0 := by
  by_cases hA' : IsUnit A
  · rw [star_mul_add_mul_eq_zero_iff hA,
      mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 hA')]
    exact hY
  · rw [nonsing_inv_apply_not_isUnit A (mt (isUnit_iff_isUnit_det A).2 hA')]
    simp

end Skew

end Matrix
