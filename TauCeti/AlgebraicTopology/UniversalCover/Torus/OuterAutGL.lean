/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Torus.OuterAction
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.IntProdAut

/-!
# Every outer automorphism of `π₁` of the torus comes from a matrix

An automorphism `ψ` of `ℤ × ℤ`, written multiplicatively, is multiplication by the invertible
integral matrix `TauCeti.prodIntAutGL ψ` whose columns are the images of the generators.
Transporting through `π₁(S¹ × S¹, (1, 1)) ≃* ℤ × ℤ`
(`TauCeti.torusFundamentalGroupMulEquiv`), every automorphism of `π₁` of the torus is the action of
the linear homeomorphism `Matrix.GeneralLinearGroup.torusHomeomorph A` of some `A ∈ GL₂(ℤ)` along
any path (`TauCeti.exists_torusHomeomorph_homeomorphMulAutOfPath_eq`, from the action of a given
matrix computed by `TauCeti.torusFundamentalGroupMulEquiv_homeomorphMulAutOfPath`). Hence
`A ↦ Ψ(torusHomeomorph A)` is onto `Out(π₁(S¹ × S¹, (1, 1)))`
(`TauCeti.homeomorphOuterAction_torusHomeomorph_surjective`), and with its injectivity
(`TauCeti.homeomorphOuterAction_torusHomeomorph_injective`) it is an isomorphism
`GL₂(ℤ) ≃* Out(π₁(S¹ × S¹, (1, 1)))` (`TauCeti.torusOuterAutMulEquiv`): `Out(ℤ²) = GL₂(ℤ)`.

## Main definitions

* `TauCeti.torusOuterAutMulEquiv`: `GL₂(ℤ) ≃* Out(π₁(S¹ × S¹, (1, 1)))`.

## Main results

* `TauCeti.exists_torusHomeomorph_homeomorphMulAutOfPath_eq`: every automorphism of
  `π₁(S¹ × S¹, (1, 1))` is the action of a linear homeomorphism along any path.
* `TauCeti.homeomorphOuterAction_torusHomeomorph_surjective`: every outer automorphism of
  `π₁(S¹ × S¹, (1, 1))` is the outer action of a linear homeomorphism.
* `TauCeti.torusOuterAutMulEquiv_symm_mk`: the matrix of the class of an automorphism of `π₁`.
-/

public section

noncomputable section

open TauCeti FundamentalGroup Multiplicative

namespace TauCeti

/-- **The matrix of an automorphism of `π₁` of the torus acts by it.** For an automorphism `φ` of
`π₁(S¹ × S¹, (1, 1))`, transported to an automorphism `ψ` of `ℤ × ℤ` by `MulAut.congr` through
`TauCeti.torusFundamentalGroupMulEquiv`, the linear homeomorphism of the matrix `prodIntAutGL ψ`
acts by `φ` along every path from the base point to its image. -/
theorem homeomorphMulAutOfPath_torusHomeomorph_prodIntAutGL
    (φ : MulAut (FundamentalGroup (Circle × Circle) (1, 1)))
    (δ : Path ((1 : Circle), (1 : Circle))
      ((prodIntAutGL (MulAut.congr (torusFundamentalGroupMulEquiv (1, 1)) φ)).torusHomeomorph
        (1, 1))) :
    Homeomorph.homeomorphMulAutOfPath
      (prodIntAutGL (MulAut.congr (torusFundamentalGroupMulEquiv (1, 1)) φ)).torusHomeomorph δ =
        φ := by
  set e := torusFundamentalGroupMulEquiv ((1 : Circle), (1 : Circle))
  refine MulEquiv.ext fun g ↦ e.injective ?_
  have h := apply_eq_prodIntEndMatrix_mul (MulAut.congr e φ).toMonoidHom (e g)
  have hφ : MulAut.congr e φ (e g) = e (φ g) := by simp
  rw [MulEquiv.coe_toMonoidHom, hφ] at h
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

private theorem coe_homeomorphOuterAction_comp_torusHomeomorphHom :
    ⇑((homeomorphOuterAction ((1 : Circle), (1 : Circle))).comp
      Matrix.GeneralLinearGroup.torusHomeomorphHom) =
      fun A : GL (Fin 2) ℤ ↦ homeomorphOuterAction ((1 : Circle), (1 : Circle)) A.torusHomeomorph :=
  funext fun A ↦ congrArg _ (Matrix.GeneralLinearGroup.torusHomeomorphHom_apply A)

/-- **`Out(ℤ²) = GL₂(ℤ)`**: `A ↦ Ψ(torusHomeomorph A)` is an isomorphism
`GL₂(ℤ) ≃* Out(π₁(S¹ × S¹, (1, 1)))`. -/
def torusOuterAutMulEquiv :
    GL (Fin 2) ℤ ≃* OuterAut (FundamentalGroup (Circle × Circle) (1, 1)) :=
  MulEquiv.ofBijective
    ((homeomorphOuterAction ((1 : Circle), (1 : Circle))).comp
      Matrix.GeneralLinearGroup.torusHomeomorphHom)
    (coe_homeomorphOuterAction_comp_torusHomeomorphHom ▸
      ⟨homeomorphOuterAction_torusHomeomorph_injective,
        homeomorphOuterAction_torusHomeomorph_surjective⟩)

@[simp]
theorem torusOuterAutMulEquiv_apply (A : GL (Fin 2) ℤ) :
    torusOuterAutMulEquiv A =
      homeomorphOuterAction ((1 : Circle), (1 : Circle)) A.torusHomeomorph :=
  (MulEquiv.ofBijective_apply _ _ A).trans
    (congrFun coe_homeomorphOuterAction_comp_torusHomeomorphHom A)

/-- The inverse of `torusOuterAutMulEquiv` sends the class of an automorphism `φ` of `π₁` to the
matrix of `φ` transported to `ℤ × ℤ`. -/
@[simp]
theorem torusOuterAutMulEquiv_symm_mk (φ : MulAut (FundamentalGroup (Circle × Circle) (1, 1))) :
    torusOuterAutMulEquiv.symm (φ : OuterAut (FundamentalGroup (Circle × Circle) (1, 1))) =
      prodIntAutGL (MulAut.congr (torusFundamentalGroupMulEquiv (1, 1)) φ) := by
  rw [MulEquiv.symm_apply_eq, torusOuterAutMulEquiv_apply,
    Homeomorph.homeomorphOuterAction_apply _ (PathConnectedSpace.somePath _ _),
    homeomorphMulAutOfPath_torusHomeomorph_prodIntAutGL, QuotientGroup.mk'_apply]

end TauCeti
