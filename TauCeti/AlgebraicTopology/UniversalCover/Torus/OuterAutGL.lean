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
`TauCeti.prodIntEndMatrix f` whose columns are these images
(`TauCeti.apply_eq_prodIntEndMatrix_mul`), and `f ↦ prodIntEndMatrix f` is multiplicative. So an
automorphism of `ℤ × ℤ` is multiplication by an invertible integral matrix
(`TauCeti.prodIntAutGL`). Transporting through `π₁(S¹ × S¹, (1, 1)) ≃* ℤ × ℤ`
(`TauCeti.torusFundamentalGroupMulEquiv`), every automorphism of `π₁` of the torus is the action of
the linear homeomorphism `Matrix.GeneralLinearGroup.torusHomeomorph A` of some `A ∈ GL₂(ℤ)` along
any path (`TauCeti.torusFundamentalGroupMulEquiv_homeomorphMulAutOfPath`). Hence
`A ↦ Ψ(torusHomeomorph A)` is onto `Out(π₁(S¹ × S¹, (1, 1)))`
(`TauCeti.homeomorphOuterAction_torusHomeomorph_surjective`), and with its injectivity
(`TauCeti.homeomorphOuterAction_torusHomeomorph_injective`) it is an isomorphism
`GL₂(ℤ) ≃* Out(π₁(S¹ × S¹, (1, 1)))` (`TauCeti.torusOuterAutMulEquiv`): `Out(ℤ²) = GL₂(ℤ)`.

## Main definitions

* `TauCeti.prodIntEndMatrix`: the integral matrix of an endomorphism of `ℤ × ℤ`.
* `TauCeti.prodIntAutGL`: the invertible integral matrix of an automorphism of `ℤ × ℤ`.
* `TauCeti.torusOuterAutMulEquiv`: `GL₂(ℤ) ≃* Out(π₁(S¹ × S¹, (1, 1)))`.

## Main results

* `TauCeti.apply_eq_prodIntEndMatrix_mul`: an endomorphism of `ℤ × ℤ` is multiplication by its
  matrix.
* `TauCeti.homeomorphOuterAction_torusHomeomorph_surjective`: every outer automorphism of
  `π₁(S¹ × S¹, (1, 1))` is the outer action of a linear homeomorphism.
* `TauCeti.torusOuterAutMulEquiv_symm_mk`: the matrix of the class of an automorphism of `π₁`.
-/

public section

noncomputable section

open TauCeti FundamentalGroup Multiplicative

namespace TauCeti

/-- The **matrix of an endomorphism** `f` of `ℤ × ℤ`, written multiplicatively: its columns are
the images of the generators `(1, 0)` and `(0, 1)`. -/
def prodIntEndMatrix
    (f : Multiplicative ℤ × Multiplicative ℤ →* Multiplicative ℤ × Multiplicative ℤ) :
    Matrix (Fin 2) (Fin 2) ℤ :=
  !![toAdd (f (ofAdd 1, 1)).1, toAdd (f (1, ofAdd 1)).1;
    toAdd (f (ofAdd 1, 1)).2, toAdd (f (1, ofAdd 1)).2]

/-- **An endomorphism of `ℤ × ℤ` is multiplication by its matrix.** -/
theorem apply_eq_prodIntEndMatrix_mul
    (f : Multiplicative ℤ × Multiplicative ℤ →* Multiplicative ℤ × Multiplicative ℤ)
    (x : Multiplicative ℤ × Multiplicative ℤ) :
    f x = (ofAdd (prodIntEndMatrix f 0 0 * toAdd x.1 + prodIntEndMatrix f 0 1 * toAdd x.2),
      ofAdd (prodIntEndMatrix f 1 0 * toAdd x.1 + prodIntEndMatrix f 1 1 * toAdd x.2)) := by
  have hx : x = (ofAdd 1, 1) ^ toAdd x.1 * (1, ofAdd 1) ^ toAdd x.2 := by
    ext <;> simp [← ofAdd_zsmul]
  conv_lhs => rw [hx, map_mul, map_zpow, map_zpow]
  ext <;> simp [prodIntEndMatrix] <;> ring

/-- The matrix of the identity is `1`. -/
@[simp]
theorem prodIntEndMatrix_id : prodIntEndMatrix (MonoidHom.id _) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The matrix of a composite is the product of the matrices. -/
theorem prodIntEndMatrix_comp
    (f g : Multiplicative ℤ × Multiplicative ℤ →* Multiplicative ℤ × Multiplicative ℤ) :
    prodIntEndMatrix (f.comp g) = prodIntEndMatrix f * prodIntEndMatrix g := by
  have h₁ := apply_eq_prodIntEndMatrix_mul f (g (ofAdd 1, 1))
  have h₂ := apply_eq_prodIntEndMatrix_mul f (g (1, ofAdd 1))
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, prodIntEndMatrix, h₁, h₂]

/-- The invertible matrix of an automorphism of `ℤ × ℤ`. -/
def prodIntAutGL (ψ : MulAut (Multiplicative ℤ × Multiplicative ℤ)) : GL (Fin 2) ℤ where
  val := prodIntEndMatrix ψ.toMonoidHom
  inv := prodIntEndMatrix ψ.symm.toMonoidHom
  val_inv := by
    rw [← prodIntEndMatrix_comp, ← prodIntEndMatrix_id]
    exact congrArg prodIntEndMatrix (MonoidHom.ext ψ.apply_symm_apply)
  inv_val := by
    rw [← prodIntEndMatrix_comp, ← prodIntEndMatrix_id]
    exact congrArg prodIntEndMatrix (MonoidHom.ext ψ.symm_apply_apply)

@[simp]
theorem coe_prodIntAutGL (ψ : MulAut (Multiplicative ℤ × Multiplicative ℤ)) :
    (prodIntAutGL ψ : Matrix (Fin 2) (Fin 2) ℤ) = prodIntEndMatrix ψ.toMonoidHom :=
  (rfl)

/-- **The matrix of an automorphism of `π₁` of the torus acts by it.** For an automorphism `φ` of
`π₁(S¹ × S¹, (1, 1))`, transported to an automorphism `ψ` of `ℤ × ℤ` through
`TauCeti.torusFundamentalGroupMulEquiv`, the linear homeomorphism of the matrix `prodIntAutGL ψ`
acts by `φ` along every path from the base point to its image. -/
theorem homeomorphMulAutOfPath_torusHomeomorph_prodIntAutGL
    (φ : MulAut (FundamentalGroup (Circle × Circle) (1, 1)))
    (δ : Path ((1 : Circle), (1 : Circle))
      ((prodIntAutGL (((torusFundamentalGroupMulEquiv (1, 1)).symm.trans φ).trans
        (torusFundamentalGroupMulEquiv (1, 1)))).torusHomeomorph (1, 1))) :
    (prodIntAutGL (((torusFundamentalGroupMulEquiv (1, 1)).symm.trans φ).trans
      (torusFundamentalGroupMulEquiv (1, 1)))).torusHomeomorph.homeomorphMulAutOfPath δ = φ := by
  set e := torusFundamentalGroupMulEquiv ((1 : Circle), (1 : Circle))
  set ψ : MulAut (Multiplicative ℤ × Multiplicative ℤ) := (e.symm.trans φ).trans e
  refine MulEquiv.ext fun g ↦ e.injective ?_
  have h := apply_eq_prodIntEndMatrix_mul ψ.toMonoidHom (e g)
  simp only [MulEquiv.coe_toMonoidHom, ψ, MulEquiv.trans_apply, MulEquiv.symm_apply_apply] at h
  rw [torusFundamentalGroupMulEquiv_homeomorphMulAutOfPath, h, coe_prodIntAutGL]

/-- **Every automorphism of `π₁` of the torus is the action of a linear homeomorphism.** For an
automorphism `φ` of `π₁(S¹ × S¹, (1, 1))` there is `A ∈ GL₂(ℤ)` such that
`Matrix.GeneralLinearGroup.torusHomeomorph A` acts by `φ` along every path from the base point to
its image. -/
theorem exists_torusHomeomorph_homeomorphMulAutOfPath_eq
    (φ : MulAut (FundamentalGroup (Circle × Circle) (1, 1))) :
    ∃ A : GL (Fin 2) ℤ, ∀ δ : Path ((1 : Circle), (1 : Circle)) (A.torusHomeomorph (1, 1)),
      A.torusHomeomorph.homeomorphMulAutOfPath δ = φ :=
  ⟨_, homeomorphMulAutOfPath_torusHomeomorph_prodIntAutGL φ⟩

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
    ⟨by simpa [Function.comp_def] using homeomorphOuterAction_torusHomeomorph_injective,
      by simpa [Function.comp_def] using homeomorphOuterAction_torusHomeomorph_surjective⟩

@[simp]
theorem torusOuterAutMulEquiv_apply (A : GL (Fin 2) ℤ) :
    torusOuterAutMulEquiv A =
      homeomorphOuterAction ((1 : Circle), (1 : Circle)) A.torusHomeomorph := by
  rw [torusOuterAutMulEquiv]
  exact (MulEquiv.ofBijective_apply _ _ A).trans
    (congrArg _ (Matrix.GeneralLinearGroup.torusHomeomorphHom_apply A))

/-- The inverse of `torusOuterAutMulEquiv` sends the class of an automorphism `φ` of `π₁` to the
matrix of `φ` transported to `ℤ × ℤ`. -/
@[simp]
theorem torusOuterAutMulEquiv_symm_mk (φ : MulAut (FundamentalGroup (Circle × Circle) (1, 1))) :
    torusOuterAutMulEquiv.symm (φ : OuterAut (FundamentalGroup (Circle × Circle) (1, 1))) =
      prodIntAutGL (((torusFundamentalGroupMulEquiv (1, 1)).symm.trans φ).trans
        (torusFundamentalGroupMulEquiv (1, 1))) := by
  rw [MulEquiv.symm_apply_eq, torusOuterAutMulEquiv_apply,
    Homeomorph.homeomorphOuterAction_apply _ (PathConnectedSpace.somePath _ _),
    homeomorphMulAutOfPath_torusHomeomorph_prodIntAutGL, QuotientGroup.mk'_apply]

end TauCeti
