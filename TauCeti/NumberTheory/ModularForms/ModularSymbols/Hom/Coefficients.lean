/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.NumberTheory.ModularForms.BinaryForms

/-!
# The polynomial coefficient modules `V_k` of modular symbols

For a commutative ring `R` and `k : ℕ`, let `V_k(R)` be the `R`-module of homogeneous
polynomials of degree `k` in `X = X 0` and `Y = X 1`, modelled as
`MvPolynomial.homogeneousSubmodule (Fin 2) R k`. An integral matrix `γ = !![a, b; c, d]` acts on it
on the right by
`(P ∣ γ)(X, Y) = P(dX - cY, -bX + aY) = P((X, Y) · γ*)`,
where `γ* = adj γ` is the adjugate. Since `(γ δ)* = δ* γ*`, this is a right action,
`P ∣ (γ δ) = (P ∣ γ) ∣ δ`. The adjugate keeps the entries integral, so the action is defined on all
integral matrices, not only on `GL(2, ℚ)`; on the monoid of integral matrices of nonzero
determinant it is the coefficient action of the Hecke operators on modular symbols of weight
`k + 2`, and on `SL(2, ℤ)` the adjugate is the inverse. Restricted to a subgroup `Γ ≤ SL(2, ℤ)` it
gives the left representation `ρ(γ) P = P ∣ γ⁻¹`, the coefficient module of the `V_k(R)`-valued
modular symbols `Symb_Γ(V_k(R))` and of the cohomology `H¹(Γ, V_k(R))` of the Eichler–Shimura
isomorphism.

The action is the binary-form action `TauCeti.binaryFormRep`, `(P ∣ M)(X, Y) = P(aX + bY, cX + dY)`,
evaluated at the transposed adjugate `(adj γ)ᵀ`, equivalently the adjugate action
`TauCeti.binaryFormAdjugateRep` composed with transposition. It is not `binaryFormRep` itself: for
`T = !![1, 1; 0, 1]` the action here fixes `X` and sends `Y` to `Y - X`, whereas `binaryFormRep`
sends `X` to `X + Y`.

On linear forms the action is the adjugate acting on coefficient vectors. In terms of the forms
`(xY - yX)ᵏ` of `TauCeti.linearFormPow`, `(xY - yX)ᵏ ∣ γ = (x'Y - y'X)ᵏ` with
`(x', y') = γᵀ (x, y)`; for `(x, y) = (1, -z)` this is the transformation rule of the
polynomial `(zX + Y)ᵏ` that appears in the period symbol of a cusp form.

## Main definitions

* `TauCeti.ModularSymbol.vkSlashRep R k`: the right action `P ↦ P ∣ γ` of integral matrices on
  `V_k(R)`, as a representation of the opposite matrix monoid.
* `TauCeti.ModularSymbol.vkRep R Γ k`: the left representation `γ ↦ (P ↦ P ∣ γ⁻¹)` of a
  subgroup `Γ ≤ SL(2, ℤ)` on `V_k(R)`.

## Main results

* `TauCeti.ModularSymbol.coe_vkSlashRep_apply`: `P ∣ γ` substitutes `X ↦ dX - cY` and
  `Y ↦ -bX + aY`.
* `TauCeti.ModularSymbol.eval_vkSlashRep_apply`: `(P ∣ γ)(x) = P(x · adj γ)`.
* `TauCeti.ModularSymbol.vkSlashRep_op_mul_apply`: `P ∣ (γ δ) = (P ∣ γ) ∣ δ`.
* `TauCeti.ModularSymbol.vkSlashRep_op_eq_binaryFormRep` and
  `TauCeti.ModularSymbol.vkSlashRep_op_eq_binaryFormAdjugateRep`: the dictionary with the
  binary-form actions.
* `TauCeti.ModularSymbol.vkSlashRep_op_scalar`: the scalar matrix `c · 1` acts by `cᵏ`.
* `TauCeti.ModularSymbol.vkSlashRep_op_neg`: `-γ` acts by `(-1)ᵏ` times the action of `γ`.
* `TauCeti.ModularSymbol.vkSlashRep_diagonal_binaryFormMonomialBasis`: `diag(a, d)` multiplies
  `Xʲ Yᵏ⁻ʲ` by `dʲ aᵏ⁻ʲ`.
* `TauCeti.ModularSymbol.vkSlashRep_linearFormPow`: the action on powers of linear forms.
* `TauCeti.ModularSymbol.coe_vkRep_apply` and
  `TauCeti.ModularSymbol.vkRep_apply_eq_binaryFormRep`: on `SL(2, ℤ)`,
  `ρ(γ) P = P(aX + cY, bX + dY)`.
* `TauCeti.ModularSymbol.vkRep_eq_neg_one_pow_smul_of_coe_eq_neg_one`: `-1` acts on `V_k(R)`
  by `(-1)ᵏ`.
* The representation `vkRep R Γ 0` is trivial.

## References

* R. Pollack and G. Stevens, *Overconvergent modular symbols and `p`-adic `L`-functions*,
  Ann. Sci. Éc. Norm. Supér. (4) **44** (2011), 1–42, §§2.1 and 3.4.
* G. Wiese, *Computational arithmetic of modular forms*, in *Notes from the International Autumn
  School on Computational Number Theory*, Tutor. Sch. Workshops Math. Sci., Birkhäuser, 2019,
  §1.2 (the modules `V_n(R)`).
-/

public section

open Matrix MulOpposite MvPolynomial
open scoped MatrixGroups

namespace TauCeti.ModularSymbol

/-! ### The right action of integral matrices -/

section Slash

variable (R : Type*) [CommRing R] (k : ℕ)

/-- **The coefficient module `V_k(R)` with its right action** `P ↦ P ∣ γ` of integral `2 × 2`
matrices, `(P ∣ γ)(X, Y) = P(dX - cY, -bX + aY)` for `γ = !![a, b; c, d]`, as a representation of
the opposite matrix monoid on the homogeneous polynomials of degree `k` in `X = X 0`, `Y = X 1`. It
is the adjugate action `TauCeti.binaryFormAdjugateRep` composed with transposition. -/
noncomputable def vkSlashRep :
    Representation R (Matrix (Fin 2) (Fin 2) ℤ)ᵐᵒᵖ (homogeneousSubmodule (Fin 2) R k) :=
  (binaryFormAdjugateRep R k).comp (transposeRingEquiv (Fin 2) ℤ).symm.toMonoidHom

variable {R k}

/-- The action of `γ` on `V_k(R)` is the adjugate binary-form action of `γᵀ`. -/
theorem vkSlashRep_op_eq_binaryFormAdjugateRep (M : Matrix (Fin 2) (Fin 2) ℤ) :
    vkSlashRep R k (op M) = binaryFormAdjugateRep R k Mᵀ :=
  (rfl)

/-- The action of `γ` on `V_k(R)` is the binary-form action `P ↦ P(aX + bY, cX + dY)` of the
transposed adjugate `(adj γ)ᵀ = !![d, -c; -b, a]`. -/
theorem vkSlashRep_op_eq_binaryFormRep (M : Matrix (Fin 2) (Fin 2) ℤ) :
    vkSlashRep R k (op M) = binaryFormRep R k (op (adjugate M)ᵀ) := by
  rw [vkSlashRep_op_eq_binaryFormAdjugateRep, adjugate_transpose]
  exact LinearMap.ext fun P ↦ binaryFormAdjugateRep_apply _ P

/-- `P ∣ γ` substitutes for the variables the images of the standard vectors under `adj γ`:
`X ↦ dX - cY` and `Y ↦ -bX + aY`, that is `(P ∣ γ)(X, Y) = P((X, Y) · adj γ)`. -/
@[simp]
theorem coe_vkSlashRep_apply (M : Matrix (Fin 2) (Fin 2) ℤ) (P : homogeneousSubmodule (Fin 2) R k) :
    (vkSlashRep R k (op M) P : MvPolynomial (Fin 2) R) =
      polynomialAction ((adjugate M).map (Int.cast : ℤ → R)) P := by
  rw [vkSlashRep_op_eq_binaryFormRep, coe_binaryFormRep_apply,
    polynomialAction_eq_linearSubst_transpose, transpose_map]

/-- The explicit form of the action: `(P ∣ !![a, b; c, d])(X, Y) = P(dX - cY, -bX + aY)`. -/
theorem coe_vkSlashRep_of_apply (a b c d : ℤ) (P : homogeneousSubmodule (Fin 2) R k) :
    (vkSlashRep R k (op !![a, b; c, d]) P : MvPolynomial (Fin 2) R) =
      aeval ![C (d : R) * X 0 - C (c : R) * X 1, C (a : R) * X 1 - C (b : R) * X 0]
        (P : MvPolynomial (Fin 2) R) := by
  rw [coe_vkSlashRep_apply, polynomialAction_eq_linearSubst_transpose, linearSubst_eq_aeval]
  refine congrArg (fun f ↦ aeval f (P : MvPolynomial (Fin 2) R)) (funext fun i ↦ ?_)
  fin_cases i <;> simp [adjugate_fin_two, Fin.sum_univ_two, sub_eq_add_neg, add_comm]

/-- The value of `P ∣ γ` at `x` is the value of `P` at the row vector `x · adj γ`. -/
theorem eval_vkSlashRep_apply (M : Matrix (Fin 2) (Fin 2) ℤ)
    (P : homogeneousSubmodule (Fin 2) R k) (x : Fin 2 → R) :
    eval x (vkSlashRep R k (op M) P : MvPolynomial (Fin 2) R) =
      eval (x ᵥ* (adjugate M).map (Int.cast : ℤ → R)) (P : MvPolynomial (Fin 2) R) := by
  rw [coe_vkSlashRep_apply, eval_polynomialAction, mulVec_transpose]

/-- The action is on the right: `P ∣ (γ δ) = (P ∣ γ) ∣ δ`. -/
theorem vkSlashRep_op_mul_apply (M N : Matrix (Fin 2) (Fin 2) ℤ)
    (P : homogeneousSubmodule (Fin 2) R k) :
    vkSlashRep R k (op (M * N)) P = vkSlashRep R k (op N) (vkSlashRep R k (op M) P) := by
  rw [op_mul, map_mul, mul_apply_eq_comp]

/-- The transposed adjugate of `diag(a, d)` is `diag(d, a)`. -/
private theorem transpose_adjugate_diagonal (a d : ℤ) :
    (adjugate !![a, 0; 0, d])ᵀ = !![d, 0; 0, a] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two_of]

/-- An integer scalar matrix `c · 1` acts on `V_k(R)` by `cᵏ`, its adjugate being `c · 1`. -/
@[simp]
theorem vkSlashRep_op_scalar (c : ℤ) :
    vkSlashRep R k (op !![c, 0; 0, c]) =
      (c : R) ^ k • (1 : Module.End R (homogeneousSubmodule (Fin 2) R k)) := by
  rw [vkSlashRep_op_eq_binaryFormRep, transpose_adjugate_diagonal, binaryFormRep_op_scalar]

/-- Negating the matrix multiplies the action on `V_k(R)` by `(-1)ᵏ`. -/
theorem vkSlashRep_op_neg (M : Matrix (Fin 2) (Fin 2) ℤ) :
    vkSlashRep R k (op (-M)) = (-1 : R) ^ k • vkSlashRep R k (op M) := by
  have h : (adjugate (-M))ᵀ = -(adjugate M)ᵀ := by
    rw [← neg_one_smul ℤ M, adjugate_smul, Fintype.card_fin, transpose_smul]
    simp
  rw [vkSlashRep_op_eq_binaryFormRep, h, binaryFormRep_op_neg, vkSlashRep_op_eq_binaryFormRep]

/-- The diagonal matrix `diag(a, d)` multiplies the monomial `Xʲ Yᵏ⁻ʲ` by `dʲ aᵏ⁻ʲ`: its
adjugate is `diag(d, a)`. -/
theorem vkSlashRep_diagonal_binaryFormMonomialBasis (a d : ℤ) (j : Fin (k + 1)) :
    vkSlashRep R k (op !![a, 0; 0, d]) (binaryFormMonomialBasis R k j) =
      ((d : R) ^ (j : ℕ) * (a : R) ^ (k - j)) • binaryFormMonomialBasis R k j := by
  rw [vkSlashRep_op_eq_binaryFormRep, transpose_adjugate_diagonal]
  exact binaryFormRep_diagonal_binaryFormMonomialBasis (R := R) d a j

/-- **The action on powers of linear forms.** `(xY - yX)ᵏ ∣ γ = (x'Y - y'X)ᵏ`, where
`(x', y') = γᵀ (x, y)`. For `(x, y) = (1, -z)` and `γ = !![a, b; c, d]` this reads
`(zX + Y)ᵏ ∣ γ = ((dz - b)X + (a - cz)Y)ᵏ`. -/
theorem vkSlashRep_linearFormPow (M : Matrix (Fin 2) (Fin 2) ℤ) (v : Fin 2 → R) :
    vkSlashRep R k (op M) (linearFormPow R k (v 0) (v 1)) =
      linearFormPow R k ((Mᵀ.map (Int.cast : ℤ → R) *ᵥ v) 0)
        ((Mᵀ.map (Int.cast : ℤ → R) *ᵥ v) 1) := by
  rw [vkSlashRep_op_eq_binaryFormAdjugateRep, binaryFormAdjugateRep_apply,
    binaryFormRep_adjugate_linearFormPow]

/-- Changing the coefficients along a ring homomorphism commutes with the action. -/
theorem mapHomogeneousSubmodule_vkSlashRep {S : Type*} [CommRing S] (f : S →+* R)
    (M : Matrix (Fin 2) (Fin 2) ℤ) (P : homogeneousSubmodule (Fin 2) S k) :
    mapHomogeneousSubmodule f k (vkSlashRep S k (op M) P) =
      vkSlashRep R k (op M) (mapHomogeneousSubmodule f k P) := by
  simp only [vkSlashRep_op_eq_binaryFormRep, mapHomogeneousSubmodule_binaryFormRep]

/-- Every integral matrix acts trivially on the constants `V_0(R) = R`. -/
@[simp]
theorem vkSlashRep_zero (M : (Matrix (Fin 2) (Fin 2) ℤ)ᵐᵒᵖ) :
    vkSlashRep R 0 M = 1 := by
  refine LinearMap.ext fun P ↦ Subtype.ext ?_
  obtain ⟨c, hc⟩ : ∃ c : R, (P : MvPolynomial (Fin 2) R) = C c :=
    ⟨_, totalDegree_eq_zero_iff_eq_C.mp
      (Nat.le_zero.mp ((mem_homogeneousSubmodule _ _).mp P.property).totalDegree_le)⟩
  rw [← op_unop M, coe_vkSlashRep_apply]
  simp [hc]

end Slash

/-! ### The left representation of a subgroup of `SL(2, ℤ)` -/

section Rep

variable (R : Type*) [CommRing R] (Γ : Subgroup SL(2, ℤ)) (k : ℕ)

/-- **The left representation of `Γ ≤ SL(2, ℤ)` on `V_k(R)`**, `ρ(γ) P = P ∣ γ⁻¹`, recording the
right action `TauCeti.ModularSymbol.vkSlashRep` restricted to `Γ`. On `SL(2, ℤ)` it is
`ρ(γ) P = P(aX + cY, bX + dY)` (`TauCeti.ModularSymbol.vkRep_apply_eq_binaryFormRep`). -/
noncomputable def vkRep : Representation R Γ (homogeneousSubmodule (Fin 2) R k) :=
  (vkSlashRep R k).comp
    { toFun := fun γ ↦ op ((((γ⁻¹ : Γ) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))
      map_one' := by simp
      map_mul' := fun γ δ ↦ by simp }

variable {R Γ k}

/-- `ρ(γ)` is the right action of `γ⁻¹`. -/
theorem vkRep_apply (γ : Γ) :
    vkRep R Γ k γ = vkSlashRep R k (op ((((γ⁻¹ : Γ) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))) :=
  (rfl)

/-- On `SL(2, ℤ)` the left representation is the binary-form action of the transpose,
`ρ(γ) P = P(aX + cY, bX + dY)` for `γ = !![a, b; c, d]`. -/
theorem vkRep_apply_eq_binaryFormRep (γ : Γ) :
    vkRep R Γ k γ = binaryFormRep R k (op ((γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)ᵀ) := by
  rw [vkRep_apply, vkSlashRep_op_eq_binaryFormRep, InvMemClass.coe_inv,
    Matrix.SpecialLinearGroup.coe_inv, adjugate_adjugate _ (by simp)]
  simp

/-- `ρ(γ) P` substitutes for the variables the images of the standard vectors under `γ`:
`X ↦ aX + cY` and `Y ↦ bX + dY` for `γ = !![a, b; c, d]`. -/
@[simp]
theorem coe_vkRep_apply (γ : Γ) (P : homogeneousSubmodule (Fin 2) R k) :
    (vkRep R Γ k γ P : MvPolynomial (Fin 2) R) =
      polynomialAction (((γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → R)) P := by
  rw [vkRep_apply_eq_binaryFormRep, coe_binaryFormRep_apply,
    polynomialAction_eq_linearSubst_transpose, transpose_map]

/-- The left representation of `Γ' ≤ Γ` is the restriction of that of `Γ`. -/
theorem vkRep_comp_inclusion {Γ' : Subgroup SL(2, ℤ)} (h : Γ' ≤ Γ) :
    (vkRep R Γ k).comp (Subgroup.inclusion h) = vkRep R Γ' k :=
  (rfl)

/-- An element of `Γ` that is `-1` in `SL(2, ℤ)` acts on `V_k(R)` by `(-1)ᵏ`. -/
theorem vkRep_eq_neg_one_pow_smul_of_coe_eq_neg_one {γ : Γ} (hγ : (γ : SL(2, ℤ)) = -1) :
    vkRep R Γ k γ = (-1 : R) ^ k • (1 : Module.End R (homogeneousSubmodule (Fin 2) R k)) := by
  rw [vkRep_apply, InvMemClass.coe_inv, hγ, inv_neg, inv_one,
    Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one, vkSlashRep_op_neg,
    op_one, map_one]

/-- The constants `V_0(R) = R` carry the trivial representation. -/
instance isTrivial_vkRep_zero : (vkRep R Γ 0).IsTrivial where
  out γ := by rw [vkRep_apply, vkSlashRep_zero, Module.End.one_eq_id]

end Rep

end TauCeti.ModularSymbol
