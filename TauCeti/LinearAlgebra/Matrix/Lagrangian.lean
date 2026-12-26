/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm
import TauCeti.LinearAlgebra.SesquilinearForm.Orthogonal

/-!
# Lagrangians of a matrix

Let `A` be a square matrix on `n` over a commutative semiring with involution, and consider the
sesquilinear form `⟨x, y⟩ = star x ⬝ᵥ A *ᵥ y` (`Matrix.toLinearMap₂'Aux (starRingEnd R)
(RingHom.id R) A`). A **Lagrangian** of `A` (`Matrix.IsLagrangian A L`) is a submodule `L` of
`R^n` equal to its orthogonal for this form.

The orthogonal of the column span of a frame `k : Matrix n p R` is the kernel of `kᴴ A`
(`Matrix.orthogonalBilin_range_mulVecLin`), so the column span of `k` is a Lagrangian exactly when
it is that kernel.

This is the matrix counterpart of `TauCeti.SignedHermitianSpace.IsLagrangian`, which asks for a
left-separating hermitian form; here no assumption is made on `A`. The form is taken as
`Matrix.toLinearMap₂'Aux` rather than `Matrix.toLinearMapₛₗ₂'`, which is the same map but needs
`DecidableEq n` (as Mathlib does for `Matrix.toBilin'Aux`).

## Main definitions

* `Matrix.IsLagrangian A L`: `L` is equal to its orthogonal for the form of `A`.

## Main results

* `Matrix.orthogonalBilin_range_mulVecLin` and `Matrix.orthogonalBilin_span_range_col`: the
  orthogonal of the column span of `k` is the kernel of `kᴴ A`.
* `Matrix.mem_span_range_col_of_forall_dotProduct_eq_zero`: for invertible `A`, a vector
  orthogonal on the left to that kernel lies in the column span of `k`.
* `Matrix.IsLagrangian.mem_iff`: a vector lies in a Lagrangian `L` exactly when it is orthogonal
  to `L`.
* `Matrix.IsLagrangian.eq_of_le`: a Lagrangian contained in another Lagrangian is equal to it.
* `Matrix.IsLagrangian.smul`: the image of a Lagrangian under an element of the unitary group of
  `A` is a Lagrangian.
-/

public section

open Matrix

variable {R : Type*} [CommSemiring R] [StarRing R] {n p : Type*} [Fintype n] [Fintype p]

namespace Matrix

/-- **The orthogonal of the column span of a frame**: a vector `y` is orthogonal to the columns of
`k` for the form of `A` exactly when `kᴴ A y = 0`. -/
theorem orthogonalBilin_range_mulVecLin (A : Matrix n n R) (k : Matrix n p R) :
    (LinearMap.range k.mulVecLin).orthogonalBilin (toLinearMap₂'Aux (S₁ := R) (starRingEnd R)
      (RingHom.id R) A) = LinearMap.ker (kᴴ * A).mulVecLin := by
  ext y
  simp only [Submodule.mem_orthogonalBilin_range, mulVecLin_apply,
    toLinearMap₂'Aux_star_apply, star_mulVec_dotProduct, mulVec_mulVec, LinearMap.mem_ker]
  -- Test against `star w` for every `w`.
  exact ⟨fun h ↦ dotProduct_eq_zero_iff.1 fun w ↦ by rw [dotProduct_comm, ← h (star w), star_star],
    fun h a ↦ by rw [h, dotProduct_zero]⟩

omit [Fintype p] in
/-- **The orthogonal of the span of the columns of a frame**: the vectors orthogonal to the
columns of `k` for the form of `A` are the kernel of `kᴴ A`. -/
theorem orthogonalBilin_span_range_col [Finite p] (A : Matrix n n R) (k : Matrix n p R) :
    (Submodule.span R (Set.range k.col)).orthogonalBilin (toLinearMap₂'Aux (S₁ := R)
      (starRingEnd R) (RingHom.id R) A) = LinearMap.ker (kᴴ * A).mulVecLin := by
  have := Fintype.ofFinite p
  rw [← range_mulVecLin, orthogonalBilin_range_mulVecLin]

section Field

variable {K : Type*} [Field K] [StarRing K]

omit [Fintype p] in
/-- **The left orthogonal of the orthogonal of a column span.** For `A` invertible, a vector `x`
with `star x ⬝ᵥ A *ᵥ w = 0` for every `w` in the orthogonal `{w | kᴴ A w = 0}` of the columns of
`k` lies in their span. No symmetry of `A` is assumed. -/
theorem mem_span_range_col_of_forall_dotProduct_eq_zero [DecidableEq n] [Finite p]
    {A : Matrix n n K} (hA : IsUnit A.det) {k : Matrix n p K} {x : n → K}
    (hx : ∀ w, (kᴴ * A) *ᵥ w = 0 → star x ⬝ᵥ A *ᵥ w = 0) :
    x ∈ Submodule.span K (Set.range k.col) := by
  have := Fintype.ofFinite p
  -- By the Fredholm alternative, test against every `z` with `z ᵥ* k = 0`, using `w = A⁻¹ star z`.
  rw [← range_mulVecLin, mem_range_mulVecLin_iff_forall_vecMul_eq_zero]
  intro z hz
  have h := hx (A⁻¹ *ᵥ star z) (by
    rw [mulVec_mulVec, mul_nonsing_inv_cancel_right _ _ hA, ← star_vecMul, hz, star_zero])
  rwa [mulVec_mulVec, mul_nonsing_inv _ hA, one_mulVec, star_dotProduct_star, star_eq_zero] at h

end Field

/-- A **Lagrangian** of the matrix `A`: a submodule `L` of `R^n` equal to its orthogonal for the
form `⟨x, y⟩ = star x ⬝ᵥ A *ᵥ y`. -/
def IsLagrangian (A : Matrix n n R) (L : Submodule R (n → R)) : Prop :=
  L.orthogonalBilin (toLinearMap₂'Aux (S₁ := R) (starRingEnd R) (RingHom.id R) A) = L

variable {A : Matrix n n R} {L : Submodule R (n → R)}

/-- The defining self-orthogonality condition for a Lagrangian. -/
theorem isLagrangian_def :
    A.IsLagrangian L ↔
      L.orthogonalBilin (toLinearMap₂'Aux (S₁ := R) (starRingEnd R) (RingHom.id R) A) = L :=
  Iff.rfl

/-- `L` is a Lagrangian of `A` when `y ∈ L` exactly if `star x ⬝ᵥ A *ᵥ y = 0` for all `x ∈ L`. -/
theorem isLagrangian_iff :
    A.IsLagrangian L ↔ ∀ y, y ∈ L ↔ ∀ x ∈ L, star x ⬝ᵥ A *ᵥ y = 0 := by
  simp only [isLagrangian_def, SetLike.ext_iff, Submodule.mem_orthogonalBilin,
    toLinearMap₂'Aux_star_apply]
  exact forall_congr' fun _ ↦ Iff.comm

/-- A vector lies in a Lagrangian `L` exactly when it is orthogonal to `L`. -/
theorem IsLagrangian.mem_iff (hL : A.IsLagrangian L) {y : n → R} :
    y ∈ L ↔ ∀ x ∈ L, star x ⬝ᵥ A *ᵥ y = 0 :=
  isLagrangian_iff.1 hL y

/-- The form of `A` vanishes on pairs of vectors of a Lagrangian. -/
theorem IsLagrangian.dotProduct_eq_zero (hL : A.IsLagrangian L) {x y : n → R} (hx : x ∈ L)
    (hy : y ∈ L) : star x ⬝ᵥ A *ᵥ y = 0 :=
  hL.mem_iff.1 hy x hx

/-- **Lagrangians are maximal**: a Lagrangian contained in another Lagrangian is equal to it. -/
theorem IsLagrangian.eq_of_le {L' : Submodule R (n → R)} (hL : A.IsLagrangian L)
    (hL' : A.IsLagrangian L') (h : L ≤ L') : L = L' :=
  le_antisymm h fun _ hy ↦ hL.mem_iff.2 fun _ hx ↦ hL'.dotProduct_eq_zero (h hx) hy

section UnitaryGroup

open Pointwise

variable [DecidableEq n]

/-- **Isometries carry Lagrangians to Lagrangians**: for `g` in the unitary group of `A`, the image
`g • L` of a Lagrangian `L` of `A` is a Lagrangian of `A`. -/
theorem IsLagrangian.smul (hL : A.IsLagrangian L) (g : unitaryGroupOf A) :
    A.IsLagrangian (g • L) := by
  have hg := mem_unitaryGroupOf_iff_forall_dotProduct.1 g.property
  have pair (x y : n → R) : star (g • x) ⬝ᵥ A *ᵥ y = star x ⬝ᵥ A *ᵥ (g⁻¹ • y) := by
    conv_lhs => rw [← smul_inv_smul g y]
    simpa only [Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec] using hg x (g⁻¹ • y)
  refine isLagrangian_iff.2 fun y ↦
    (Submodule.mem_pointwise_smul_iff_inv_smul_mem.trans hL.mem_iff).trans ?_
  simp only [← pair]
  -- The action of `g` on submodules is that of its matrix, to which `coe_pointwise_smul` applies.
  simp only [Subgroup.smul_def, Units.smul_def, ← SetLike.mem_coe, Submodule.coe_pointwise_smul,
    Set.forall_mem_smul_set]

end UnitaryGroup

end Matrix
