/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.Hom.Opposite
public import TauCeti.Algebra.Homology.DG.Twisted.Complex
public import TauCeti.Algebra.Homology.DG.Twisted.Map
public import TauCeti.Algebra.Homology.DG.Module.Opposite

/-!
# The transpose of a twisting cocycle

Let `m` be a twisting cocycle on the generators `P`, graded by `ind`, with values in a
differential graded algebra `(A, d)`. Its **transpose** `mᵀ`
(`TauCeti.TwistingCocycle.transpose`) is the matrix

`mᵀ y x = -(-1) ^ (k choose 2) • op (m x y)`,  `k = ind x - ind y`,

with values in the Koszul-signed graded opposite `Aᵒᵖ` of `A`
(`TauCeti.GradedOpposite`), on the same generators graded by `-ind`. It is again a twisting
cocycle: the degree of `op (m x y)` is that of `m x y`, which is the degree the reversed grading
asks of the entry `mᵀ y x`, and the matrix is one-sided for `-ind` because `m` is for `ind`.
The twisting equation for `mᵀ y x` is that of `m x y` read in `Aᵒᵖ`, in which
`op (m z y) * op (m x z)` is `op (m x z * m z y)` up to the Koszul sign of the two degrees. The
sign `-(-1) ^ (k choose 2)` is what makes the signs of the two twisting equations agree: since
`(a + b choose 2) = (a choose 2) + (b choose 2) + a * b`, it absorbs the Koszul sign and turns the
sign `(-1) ^ (ind x - ind z)` of the twisting equation of `m` into the sign
`(-1) ^ (ind z - ind y)` of that of `mᵀ`. Without it, the summands through `z` of the two sides
would differ by `(-1) ^ (1 + a * b)` for `a = ind x - ind z` and `b = ind z - ind y`.

A differential graded left module `M` over `A` is a differential graded right module over `Aᵒᵖ`
(`TauCeti.IsDGLeftModule.gradedOppositeRight`), so the twisted differential of `mᵀ`
(`TauCeti.twistedDifferential`) acts on `P → M`, with the generator `y` in degree `ind y`. On a
homogeneous elementary tensor `α ⊗ y`, with `α` of degree `q`, it is

`δ (α ⊗ y) = d α ⊗ y - Σ_x (-1) ^ ((k choose 2) + q * k) • (m x y • α) ⊗ x`,  `k = ind x - ind y`

(`TauCeti.TwistingCocycle.twistedDifferential_transpose_single_apply`): the entries of `m` act on
the left, and the differential runs against the arrows of `m`, from `y` to every `x` whose
coefficient `m x y` is nonzero, raising the index. This is the cochain complex of `m` with
coefficients in a left module. In Morse theory, where `m x y` is the evaluation of the space of
trajectories from `x` down to `y`, it is the Morse coboundary with differential graded
coefficients, the cochain side of Poincaré duality; for coefficients in degree zero it is the
transpose of the Morse boundary, up to the signs above.

The matrix `-mᵀ` also appears, with values in `A` itself, as the twisting matrix
`TauCeti.TwistingCocycle.twistMatrix` of a one-sided twisted object over the one-object
differential graded category of `A`, whose composition is the Koszul-signed opposite product. The
transpose here is instead a twisting cocycle in its own right, so the twisted complexes and their
API apply to it.

Transposition is natural in the algebra (`TauCeti.TwistingCocycle.transpose_map`): it commutes
with the image of a twisting cocycle under a morphism of differential graded algebras and the
induced morphism of graded opposites.

## Main definitions

* `TauCeti.TwistingCocycle.transpose`: the transpose `mᵀ` over the graded opposite, on the
  reversed grading.

## Main results

* `TauCeti.TwistingCocycle.transpose_m`: the entries of the transpose.
* `TauCeti.TwistingCocycle.unop_unop_transpose_transpose_m`: transposing twice returns the original
  entries.
* `TauCeti.TwistingCocycle.transpose_map`: transposition commutes with morphisms of differential
  graded algebras.
* `TauCeti.TwistingCocycle.twistedDifferential_transpose_single_apply`: the twisted differential of
  the transpose with coefficients in a left module, on homogeneous elementary tensors.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 3.
* B. Keller, *Introduction to A-infinity algebras and modules*, Section 3.1, for the graded
  opposite.
-/

public section

namespace TauCeti

universe uR uA uB uP uM

namespace TwistingCocycle

open GradedOpposite InternalGrading

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {G : InternalGrading R A ℤ} [GradedAlgebra G.piece] {d : A →ₗ[R] A}
  {P : Type uP} [Fintype P] {ind : P → ℤ}

/-- The sign identity behind the twisting equation of the transpose, with `a = ind x - ind z` and
`b = ind z - ind y`: the sign of the twisting equation of `m` times the transpose sign of
`ind x - ind y` is the sign of the twisting equation of the transpose times the Koszul sign of the
two entries times the transpose signs of the two factors. -/
private theorem negOnePow_transposeSign (a b : ℤ) :
    -((quadraticExponent (a + b)).negOnePow * a.negOnePow) =
      b.negOnePow * ((quadraticExponent b).negOnePow * (quadraticExponent a).negOnePow) *
        ((1 - b) * (1 - a)).negOnePow := by
  rw [← neg_one_mul, ← Int.negOnePow_one]
  simp only [← Int.negOnePow_add, quadraticExponent_add, Int.negOnePow_eq_iff]
  exact ⟨a, by ring⟩

/-- **The transpose of a twisting cocycle.** For a twisting cocycle `m` on `P` graded by `ind`,
with values in `A`, the matrix `mᵀ y x = -(-1) ^ ((ind x - ind y) choose 2) • op (m x y)`, with
values in the Koszul-signed graded opposite of `A` and its unchanged differential, is a twisting
cocycle on `P` graded by `-ind`. -/
noncomputable def transpose (m : TwistingCocycle G.piece d P ind) :
    TwistingCocycle (grading G).piece (GradedOpposite.differential G d) P (fun x ↦ -ind x) where
  m y x := -((quadraticExponent (ind x - ind y)).negOnePow • op G (m.m x y))
  mem_graded y x := by
    rw [Units.smul_def]
    refine neg_mem (zsmul_mem ?_ _)
    rw [op_mem_piece_iff]
    convert m.mem_graded x y using 2
    ring
  twisting y x := by
    -- Expand the left side by the twisting equation of `m x y`, read through `op`.
    rw [map_neg, LinearMapClass.map_smul_of_tower, differential_op, m.twisting x y,
      ← opLinearEquiv_apply, map_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    -- Both summands through `z` are signs times `op (m x z * m z y)`; compare the signs.
    rw [neg_mul_neg, smul_mul_smul_comm, op_mul G (m.mem_graded z y) (m.mem_graded x z),
      LinearMapClass.map_smul_of_tower, opLinearEquiv_apply, smul_smul, smul_smul, smul_smul,
      ← Units.neg_smul]
    congr 1
    rw [show ind x - ind y = (ind x - ind z) + (ind z - ind y) by ring,
      show -ind y - -ind z = ind z - ind y by ring,
      show ind y - ind z + 1 = 1 - (ind z - ind y) by ring,
      show ind z - ind x + 1 = 1 - (ind x - ind z) by ring]
    exact negOnePow_transposeSign _ _
  one_sided y x h := by
    rw [m.one_sided x y (by omega), op_zero, smul_zero, neg_zero]

/-- The entries of the transpose. -/
@[simp]
theorem transpose_m (m : TwistingCocycle G.piece d P ind) (y x : P) :
    m.transpose.m y x = -((quadraticExponent (ind x - ind y)).negOnePow • op G (m.m x y)) :=
  (rfl)

/-- Transposing twice returns the original entries, read through the two graded opposites: the
two transpose signs cancel. -/
theorem unop_unop_transpose_transpose_m (m : TwistingCocycle G.piece d P ind) (x y : P) :
    unop G (unop (grading G) (m.transpose.transpose.m x y)) = m.m x y := by
  rw [transpose_m, transpose_m, neg_sub_neg, ← opLinearEquiv_apply, ← opLinearEquiv_apply,
    ← opLinearEquiv_symm_apply, ← opLinearEquiv_symm_apply]
  simp only [map_neg, LinearMapClass.map_smul_of_tower, neg_neg, smul_neg, smul_smul,
    Int.units_mul_self, one_smul, LinearEquiv.symm_apply_apply]

section Map

variable {B : Type uB} [Ring B] [Algebra R B] {G' : InternalGrading R B ℤ} [GradedAlgebra G'.piece]
  {d' : B →ₗ[R] B} {hA : IsDGAlgebra G.piece d} {hB : IsDGAlgebra G'.piece d'}

/-- **Transposition is natural** in the algebra: transposing the image of a twisting cocycle under
a morphism `f` of differential graded algebras gives the image of the transpose under the induced
morphism `f.gradedOpposite` of graded opposites. -/
theorem transpose_map (f : DGAlgHom hA hB) (m : TwistingCocycle G.piece d P ind) :
    (m.map f).transpose = m.transpose.map f.gradedOpposite := by
  refine TwistingCocycle.ext fun y x ↦ ?_
  rw [transpose_m, map_m, map_m, transpose_m, map_neg, map_zsmul_unit,
    DGAlgHom.gradedOpposite_apply, unop_op]

end Map

section LeftModule

variable {M : Type uM} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  {H : InternalGrading R M ℤ} [SetLike.GradedSMul G.piece H.piece]

/-- **The twisted differential of the transpose, with coefficients in a left module.** A graded
left `A`-module `M` is a right module over the graded opposite of `A`
(`TauCeti.GradedOpposite.leftToRightModule`). For the transpose of a twisting cocycle `m`, the
twisted differential of a homogeneous elementary tensor `α ⊗ y`, with `α` of degree `q`, has
`x`-component `(d α ⊗ y)_x - (-1) ^ ((k choose 2) + q * k) • (m x y • α)` for
`k = ind x - ind y`: the entry `m x y` of `m` acts on `α` on the left. -/
theorem twistedDifferential_transpose_single_apply [DecidableEq P]
    (m : TwistingCocycle G.piece d P ind) (dM : M →ₗ[R] M) (y x : P) {q : ℤ} {α : M}
    (hα : α ∈ H.piece q) :
    letI := leftToRightModule G H
    haveI := leftToRight_isScalarTower G H
    twistedDifferential m.transpose.m H.piece dM (Pi.single y α) x =
      (Pi.single y (dM α) : P → M) x -
        (quadraticExponent (ind x - ind y) + q * (ind x - ind y)).negOnePow • (m.m x y • α) := by
  let _ := leftToRightModule G H
  have _ := leftToRight_isScalarTower G H
  rw [twistedDifferential_single_apply (R := R) _ dM y x hα, sub_eq_add_neg, transpose_m]
  congr 1
  rw [MulOpposite.op_neg, neg_smul, MulOpposite.op_smul, Units.smul_def, smul_assoc,
    leftToRight_smul_of_mem G H (m.mem_graded x y) hα, Int.cast_smul_eq_zsmul R, ← Units.smul_def,
    ← Units.smul_def, smul_neg, smul_smul, smul_smul]
  congr 2
  rw [← Int.negOnePow_add, ← Int.negOnePow_add, Int.negOnePow_eq_iff]
  exact ⟨q - q * (ind x - ind y), by ring⟩

end LeftModule

end TwistingCocycle

end TauCeti
