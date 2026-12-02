/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Torus.OuterAction

/-!
# Every outer automorphism of `π₁` of the torus comes from a matrix

An endomorphism `f` of `ℤ × ℤ`, written multiplicatively, is determined by the images of the
generators `(1, 0)` and `(0, 1)`: it is multiplication by the integral matrix
`TauCeti.torusEndMatrix f` whose columns are these images (`TauCeti.torusEndMatrix_apply`), and
`f ↦ torusEndMatrix f` is multiplicative. So an automorphism of `ℤ × ℤ` is multiplication by an
invertible integral matrix. Transporting through `π₁(S¹ × S¹, (1, 1)) ≃* ℤ × ℤ`
(`TauCeti.torusFundamentalGroupMulEquiv`), every automorphism of `π₁` of the torus is the action of
the linear homeomorphism `Matrix.GeneralLinearGroup.torusHomeomorph A` of some `A ∈ GL₂(ℤ)` along
any path (`TauCeti.torusFundamentalGroupMulEquiv_homeomorphMulAutOfPath`). Hence
`A ↦ Ψ(torusHomeomorph A)` is onto `Out(π₁(S¹ × S¹, (1, 1)))`
(`TauCeti.homeomorphOuterAction_torusHomeomorph_surjective`), and with its injectivity
(`TauCeti.homeomorphOuterAction_torusHomeomorph_injective`) it is an isomorphism
`GL₂(ℤ) ≃* Out(π₁(S¹ × S¹, (1, 1)))` (`TauCeti.torusOuterAutMulEquiv`): `Out(ℤ²) = GL₂(ℤ)`.

## Main definitions

* `TauCeti.torusEndMatrix`: the integral matrix of an endomorphism of `ℤ × ℤ`.
* `Matrix.GeneralLinearGroup.torusHomeomorphHom`: `A ↦ torusHomeomorph A` as a homomorphism
  `GL₂(ℤ) →* (S¹ × S¹ ≃ₜ S¹ × S¹)`.
* `TauCeti.torusOuterAutMulEquiv`: `GL₂(ℤ) ≃* Out(π₁(S¹ × S¹, (1, 1)))`.

## Main results

* `TauCeti.torusEndMatrix_apply`: an endomorphism of `ℤ × ℤ` is multiplication by its matrix.
* `TauCeti.homeomorphOuterAction_torusHomeomorph_surjective`: every outer automorphism of
  `π₁(S¹ × S¹, (1, 1))` is the outer action of a linear homeomorphism.
-/

public section

noncomputable section

open TauCeti FundamentalGroup Multiplicative

/-- **`A ↦ torusHomeomorph A` is a homomorphism** `GL₂(ℤ) →* (S¹ × S¹ ≃ₜ S¹ × S¹)`. -/
def Matrix.GeneralLinearGroup.torusHomeomorphHom :
    GL (Fin 2) ℤ →* (Circle × Circle ≃ₜ Circle × Circle) where
  toFun := torusHomeomorph
  map_one' := torusHomeomorph_one
  map_mul' A B := torusHomeomorph_mul A B

@[simp]
theorem Matrix.GeneralLinearGroup.torusHomeomorphHom_apply (A : GL (Fin 2) ℤ) :
    torusHomeomorphHom A = A.torusHomeomorph :=
  (rfl)

namespace TauCeti

/-- The **matrix of an endomorphism** `f` of `ℤ × ℤ`, written multiplicatively: its columns are
the images of the generators `(1, 0)` and `(0, 1)`. -/
def torusEndMatrix
    (f : Multiplicative ℤ × Multiplicative ℤ →* Multiplicative ℤ × Multiplicative ℤ) :
    Matrix (Fin 2) (Fin 2) ℤ :=
  !![toAdd (f (ofAdd 1, 1)).1, toAdd (f (1, ofAdd 1)).1;
    toAdd (f (ofAdd 1, 1)).2, toAdd (f (1, ofAdd 1)).2]

/-- **An endomorphism of `ℤ × ℤ` is multiplication by its matrix.** -/
theorem torusEndMatrix_apply
    (f : Multiplicative ℤ × Multiplicative ℤ →* Multiplicative ℤ × Multiplicative ℤ)
    (x : Multiplicative ℤ × Multiplicative ℤ) :
    f x = (ofAdd (torusEndMatrix f 0 0 * toAdd x.1 + torusEndMatrix f 0 1 * toAdd x.2),
      ofAdd (torusEndMatrix f 1 0 * toAdd x.1 + torusEndMatrix f 1 1 * toAdd x.2)) := by
  have hx : x = (ofAdd 1, 1) ^ toAdd x.1 * (1, ofAdd 1) ^ toAdd x.2 := by
    ext <;> simp [← ofAdd_zsmul]
  conv_lhs => rw [hx, map_mul, map_zpow, map_zpow]
  ext <;> simp [torusEndMatrix] <;> ring

/-- The matrix of the identity is `1`. -/
@[simp]
theorem torusEndMatrix_id : torusEndMatrix (MonoidHom.id _) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The matrix of a composite is the product of the matrices. -/
theorem torusEndMatrix_comp
    (f g : Multiplicative ℤ × Multiplicative ℤ →* Multiplicative ℤ × Multiplicative ℤ) :
    torusEndMatrix (f.comp g) = torusEndMatrix f * torusEndMatrix g := by
  have h₁ := torusEndMatrix_apply f (g (ofAdd 1, 1))
  have h₂ := torusEndMatrix_apply f (g (1, ofAdd 1))
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, torusEndMatrix, h₁, h₂]

/-- The invertible matrix of an automorphism of `ℤ × ℤ`. -/
def torusAutMatrix (ψ : MulAut (Multiplicative ℤ × Multiplicative ℤ)) : GL (Fin 2) ℤ where
  val := torusEndMatrix ψ.toMonoidHom
  inv := torusEndMatrix ψ.symm.toMonoidHom
  val_inv := by
    rw [← torusEndMatrix_comp, ← torusEndMatrix_id]
    exact congrArg torusEndMatrix (MonoidHom.ext ψ.apply_symm_apply)
  inv_val := by
    rw [← torusEndMatrix_comp, ← torusEndMatrix_id]
    exact congrArg torusEndMatrix (MonoidHom.ext ψ.symm_apply_apply)

theorem coe_torusAutMatrix (ψ : MulAut (Multiplicative ℤ × Multiplicative ℤ)) :
    (torusAutMatrix ψ : Matrix (Fin 2) (Fin 2) ℤ) = torusEndMatrix ψ.toMonoidHom :=
  (rfl)

/-- **Every automorphism of `π₁` of the torus is the action of a linear homeomorphism.** For an
automorphism `φ` of `π₁(S¹ × S¹, (1, 1))` there is `A ∈ GL₂(ℤ)` such that
`Matrix.GeneralLinearGroup.torusHomeomorph A` acts by `φ` along every path from the base point to
its image. -/
theorem exists_torusHomeomorph_homeomorphMulAutOfPath_eq
    (φ : MulAut (FundamentalGroup (Circle × Circle) (1, 1))) :
    ∃ A : GL (Fin 2) ℤ, ∀ δ : Path ((1 : Circle), (1 : Circle)) (A.torusHomeomorph (1, 1)),
      A.torusHomeomorph.homeomorphMulAutOfPath δ = φ := by
  let e := torusFundamentalGroupMulEquiv ((1 : Circle), (1 : Circle))
  let ψ : MulAut (Multiplicative ℤ × Multiplicative ℤ) := (e.symm.trans φ).trans e
  refine ⟨torusAutMatrix ψ, fun δ ↦ MulEquiv.ext fun g ↦ e.injective ?_⟩
  have h := torusEndMatrix_apply ψ.toMonoidHom (e g)
  simp only [MulEquiv.coe_toMonoidHom, ψ, MulEquiv.trans_apply, MulEquiv.symm_apply_apply] at h
  rw [torusFundamentalGroupMulEquiv_homeomorphMulAutOfPath, h]
  rfl

/-- **Every outer automorphism of `π₁(S¹ × S¹)` comes from a matrix**: `A ↦ Ψ(torusHomeomorph A)`
is onto `Out(π₁(S¹ × S¹, (1, 1)))`. -/
theorem homeomorphOuterAction_torusHomeomorph_surjective :
    Function.Surjective fun A : GL (Fin 2) ℤ ↦
      homeomorphOuterAction ((1 : Circle), (1 : Circle)) A.torusHomeomorph := by
  intro q
  obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨A, hA⟩ := exists_torusHomeomorph_homeomorphMulAutOfPath_eq φ
  let δ := PathConnectedSpace.somePath ((1 : Circle), (1 : Circle)) (A.torusHomeomorph (1, 1))
  refine ⟨A, ?_⟩
  dsimp only
  rw [Homeomorph.homeomorphOuterAction_apply _ δ, hA δ, QuotientGroup.mk'_apply]

/-- **`Out(ℤ²) = GL₂(ℤ)`**: `A ↦ Ψ(torusHomeomorph A)` is an isomorphism
`GL₂(ℤ) ≃* Out(π₁(S¹ × S¹, (1, 1)))`. -/
def torusOuterAutMulEquiv :
    GL (Fin 2) ℤ ≃* OuterAut (FundamentalGroup (Circle × Circle) (1, 1)) :=
  MulEquiv.ofBijective
    ((homeomorphOuterAction ((1 : Circle), (1 : Circle))).comp
      Matrix.GeneralLinearGroup.torusHomeomorphHom)
    ⟨homeomorphOuterAction_torusHomeomorph_injective,
      homeomorphOuterAction_torusHomeomorph_surjective⟩

@[simp]
theorem torusOuterAutMulEquiv_apply (A : GL (Fin 2) ℤ) :
    torusOuterAutMulEquiv A =
      homeomorphOuterAction ((1 : Circle), (1 : Circle)) A.torusHomeomorph :=
  (rfl)

end TauCeti
