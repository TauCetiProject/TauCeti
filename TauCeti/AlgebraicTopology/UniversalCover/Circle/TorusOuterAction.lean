/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.Product
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.OuterAction
public import TauCeti.Topology.Circle.MatrixAction

/-!
# Linear homeomorphisms of the torus acting on its fundamental group

Identify `π₁(S¹ × S¹, (1, 1))` with `ℤ × ℤ` by the degrees of the two coordinate loops
(`TauCeti.torusFundamentalGroupMulEquiv`, through `FundamentalGroup.prodMulEquiv` and the degree
isomorphism `Circle.fundamentalGroupMulEquiv`). The homeomorphism
`Matrix.GeneralLinearGroup.torusHomeomorph A`, `(a, b) ↦ (a ^ A₀₀ b ^ A₀₁, a ^ A₁₀ b ^ A₁₁)`, of an
invertible integral matrix `A` then acts on `π₁` by `A` on column vectors, for any path from the
base point to its image (`TauCeti.torusFundamentalGroupMulEquiv_homeomorphMulAutOfPath`): the
degree of a loop `t ↦ x(t) ^ a * y(t) ^ b` is `a deg x + b deg y`
(`Circle.degree_eq_of_forall_eq_zpow_mul_zpow`), and conjugating a loop by a path does not change
its degree.

Since `π₁(S¹ × S¹)` is commutative, its outer automorphisms are its automorphisms, so distinct
matrices give distinct outer actions (`TauCeti.homeomorphOuterAction_torusHomeomorph_injective`).
For the shear `(u, v) ↦ (u, u + v)`, of matrix `[[1, 0], [1, 1]]`, the generator `(1, 0)` goes to
`(1, 1)` and `(0, 1)` is fixed; its transpose, the shear `(u, v) ↦ (u + v, v)`, has a different
outer action (`TauCeti.homeomorphOuterAction_torusHomeomorph_shear_ne`).

## Main results

* `Circle.degree_map_zpow`: the pointwise `n`-th power of a loop has `n` times its degree.
* `TauCeti.torusFundamentalGroupMulEquiv`: `π₁(S¹ × S¹, (1, 1)) ≃* ℤ × ℤ`.
* `TauCeti.torusFundamentalGroupMulEquiv_homeomorphMulAutOfPath`: `A` acts on `π₁` by `A`.
* `TauCeti.homeomorphOuterAction_torusHomeomorph_injective`: `A ↦ Ψ(A)` is injective on `GL₂(ℤ)`.
* `TauCeti.torusFundamentalGroupMulEquiv_homeomorphMulAutOfPath_shear` and
  `TauCeti.homeomorphOuterAction_torusHomeomorph_shear_ne`: the shear Check.
-/

public section

noncomputable section

open TauCeti FundamentalGroup Multiplicative

namespace Circle

/-- The pointwise `n`-th power of a loop has `n` times its degree, for an integer `n`. -/
@[simp]
theorem degree_map_zpow {x : Circle} (γ : Path x x) (n : ℤ) :
    degree (γ.map (continuous_zpow n)) = n * degree γ := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [degree_congr _ (γ.map (continuous_pow k)) fun t ↦ by simp, degree_map_pow]
  · rw [degree_congr _ (γ.map (continuous_pow k)).inv fun t ↦ by simp, degree_inv,
      degree_map_pow]
    ring

/-- **Degrees of monomials in the coordinates of a torus loop.** If a loop `γ'` of the circle is
`t ↦ x(t) ^ a * y(t) ^ b` for a loop `γ = (x, y)` of the torus, then
`deg γ' = a deg x + b deg y`. -/
theorem degree_eq_of_forall_eq_zpow_mul_zpow {x : Circle × Circle} {y : Circle} (γ : Path x x)
    (γ' : Path y y) (a b : ℤ) (h : ∀ t, γ' t = (γ t).1 ^ a * (γ t).2 ^ b) :
    degree γ' = a * degree (γ.map continuous_fst) + b * degree (γ.map continuous_snd) := by
  rw [degree_congr γ' (((γ.map continuous_fst).map (continuous_zpow a)).mul
      ((γ.map continuous_snd).map (continuous_zpow b))) fun t ↦ by simp [h],
    degree_mul, degree_map_zpow, degree_map_zpow]

end Circle

namespace TauCeti

/-- **The fundamental group of the torus** `π₁(S¹ × S¹, (1, 1)) ≃* ℤ × ℤ` (written
multiplicatively): a loop goes to the degrees of its two coordinate loops. -/
def torusFundamentalGroupMulEquiv :
    FundamentalGroup (Circle × Circle) (1, 1) ≃* Multiplicative ℤ × Multiplicative ℤ :=
  (prodMulEquiv (1 : Circle) (1 : Circle)).trans
    ((Circle.fundamentalGroupMulEquiv 1).prodCongr (Circle.fundamentalGroupMulEquiv 1))

/-- The class of a loop goes to the degrees of its coordinate loops. -/
theorem torusFundamentalGroupMulEquiv_fromPath (γ : Path ((1 : Circle), (1 : Circle)) (1, 1)) :
    torusFundamentalGroupMulEquiv (fromPath (Path.Homotopic.Quotient.mk γ)) =
      (ofAdd (Circle.degree (γ.map continuous_fst)),
        ofAdd (Circle.degree (γ.map continuous_snd))) := by
  rw [torusFundamentalGroupMulEquiv, MulEquiv.trans_apply, prodMulEquiv_apply,
    TauCeti.FundamentalGroup.map_fromPath, TauCeti.FundamentalGroup.map_fromPath]
  exact Prod.ext (Circle.fundamentalGroupMulEquiv_fromPath _)
    (Circle.fundamentalGroupMulEquiv_fromPath _)

/-- The fundamental group of the torus is commutative. -/
instance instIsMulCommutativeFundamentalGroupTorus :
    IsMulCommutative (FundamentalGroup (Circle × Circle) (1, 1)) :=
  torusFundamentalGroupMulEquiv.isMulCommutative.2 inferInstance

/-- **A linear homeomorphism of the torus acts on `π₁` by its matrix.** For `A ∈ GL₂(ℤ)` and any
path `δ` from `(1, 1)` to its image, the automorphism of `π₁(S¹ × S¹, (1, 1)) ≅ ℤ × ℤ` induced by
`Matrix.GeneralLinearGroup.torusHomeomorph A` sends `(p, q)` to `A (p, q)`. -/
theorem torusFundamentalGroupMulEquiv_homeomorphMulAutOfPath (A : GL (Fin 2) ℤ)
    (δ : Path ((1 : Circle), (1 : Circle)) (A.torusHomeomorph (1, 1)))
    (g : FundamentalGroup (Circle × Circle) (1, 1)) :
    torusFundamentalGroupMulEquiv (A.torusHomeomorph.homeomorphMulAutOfPath δ g) =
      (ofAdd (A 0 0 * toAdd (torusFundamentalGroupMulEquiv g).1 +
          A 0 1 * toAdd (torusFundamentalGroupMulEquiv g).2),
        ofAdd (A 1 0 * toAdd (torusFundamentalGroupMulEquiv g).1 +
          A 1 1 * toAdd (torusFundamentalGroupMulEquiv g).2)) := by
  obtain ⟨γ, rfl⟩ : ∃ γ : Path ((1 : Circle), (1 : Circle)) (1, 1),
      fromPath (Path.Homotopic.Quotient.mk γ) = g := ⟨_, fromPath_mk_out g⟩
  rw [Homeomorph.homeomorphMulAutOfPath_fromPath, torusFundamentalGroupMulEquiv_fromPath,
    torusFundamentalGroupMulEquiv_fromPath]
  simp only [toAdd_ofAdd, Path.map_trans]
  -- conjugating by the coordinates of `δ` does not change the degrees
  have h₁ := Circle.degree_symm_trans_trans
    ((γ.map A.torusHomeomorph.continuous).map continuous_fst) (δ.map continuous_fst).symm
  have h₂ := Circle.degree_symm_trans_trans
    ((γ.map A.torusHomeomorph.continuous).map continuous_snd) (δ.map continuous_snd).symm
  rw [Path.symm_symm, Path.map_symm] at h₁ h₂
  rw [h₁, h₂, Circle.degree_eq_of_forall_eq_zpow_mul_zpow γ
      ((γ.map A.torusHomeomorph.continuous).map continuous_fst) (A 0 0) (A 0 1) fun t ↦ by simp,
    Circle.degree_eq_of_forall_eq_zpow_mul_zpow γ
      ((γ.map A.torusHomeomorph.continuous).map continuous_snd) (A 1 0) (A 1 1) fun t ↦ by simp]

/-- **Distinct matrices act by distinct outer automorphisms.** The outer action of
`Matrix.GeneralLinearGroup.torusHomeomorph A` on `π₁(S¹ × S¹, (1, 1))` determines `A`. -/
theorem homeomorphOuterAction_torusHomeomorph_injective :
    Function.Injective fun A : GL (Fin 2) ℤ ↦
      homeomorphOuterAction ((1 : Circle), (1 : Circle)) A.torusHomeomorph := by
  intro A B hAB
  let δ := PathConnectedSpace.somePath ((1 : Circle), (1 : Circle)) (A.torusHomeomorph (1, 1))
  let ε := PathConnectedSpace.somePath ((1 : Circle), (1 : Circle)) (B.torusHomeomorph (1, 1))
  -- the fundamental group is commutative, so outer automorphisms are automorphisms
  have h : A.torusHomeomorph.homeomorphMulAutOfPath δ =
      B.torusHomeomorph.homeomorphMulAutOfPath ε := by
    have := congrArg OuterAut.mulEquivOfIsMulCommutative hAB
    simp only [Homeomorph.homeomorphOuterAction_apply _ δ,
      Homeomorph.homeomorphOuterAction_apply _ ε] at this
    rwa [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, OuterAut.mulEquivOfIsMulCommutative_mk,
      OuterAut.mulEquivOfIsMulCommutative_mk] at this
  -- evaluate on the two generators `(1, 0)` and `(0, 1)` to read off the columns
  have hcol (p q : ℤ) := congrArg torusFundamentalGroupMulEquiv
    (DFunLike.congr_fun h (torusFundamentalGroupMulEquiv.symm (ofAdd p, ofAdd q)))
  simp only [torusFundamentalGroupMulEquiv_homeomorphMulAutOfPath, MulEquiv.apply_symm_apply,
    toAdd_ofAdd, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at hcol
  have h₁ := hcol 1 0
  have h₂ := hcol 0 1
  simp only [mul_one, mul_zero, add_zero, zero_add] at h₁ h₂
  refine Units.ext (Matrix.ext fun i j ↦ ?_)
  fin_cases i <;> fin_cases j
  exacts [h₁.1, h₂.1, h₁.2, h₂.2]

/-- The matrix `[[1, 0], [1, 1]]` of the shear `(u, v) ↦ (u, u + v)` of the torus. -/
def torusShearLower : GL (Fin 2) ℤ :=
  ⟨!![1, 0; 1, 1], !![1, 0; -1, 1], by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num,
    by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num⟩

/-- The matrix `[[1, 1], [0, 1]]` of the shear `(u, v) ↦ (u + v, v)` of the torus, the transpose
of `TauCeti.torusShearLower`. -/
def torusShearUpper : GL (Fin 2) ℤ :=
  ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num,
    by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num⟩

/-- The shear `(u, v) ↦ (u, u + v)` is `(a, b) ↦ (a, a b)` on `S¹ × S¹`. -/
theorem torusHomeomorph_torusShearLower_apply (q : Circle × Circle) :
    torusShearLower.torusHomeomorph q = (q.1, q.1 * q.2) := by
  simp [torusShearLower]

/-- **The shear Check** (SurfaceGroupCharacterVarieties §3.3). The shear `(u, v) ↦ (u, u + v)`
sends the generator `(1, 0)` of `π₁(S¹ × S¹) ≅ ℤ²` to `(1, 1)` and fixes `(0, 1)`. -/
theorem torusFundamentalGroupMulEquiv_homeomorphMulAutOfPath_shear
    (δ : Path ((1 : Circle), (1 : Circle)) (torusShearLower.torusHomeomorph (1, 1))) :
    torusFundamentalGroupMulEquiv (torusShearLower.torusHomeomorph.homeomorphMulAutOfPath δ
        (torusFundamentalGroupMulEquiv.symm (ofAdd 1, ofAdd 0))) = (ofAdd 1, ofAdd 1) ∧
      torusFundamentalGroupMulEquiv (torusShearLower.torusHomeomorph.homeomorphMulAutOfPath δ
        (torusFundamentalGroupMulEquiv.symm (ofAdd 0, ofAdd 1))) = (ofAdd 0, ofAdd 1) := by
  refine ⟨?_, ?_⟩ <;> rw [torusFundamentalGroupMulEquiv_homeomorphMulAutOfPath] <;>
    simp [torusShearLower]

/-- **The two shears have different outer actions** (SurfaceGroupCharacterVarieties §3.3): the
images of `(u, v) ↦ (u, u + v)` and of its transpose `(u, v) ↦ (u + v, v)` in
`Out(π₁(S¹ × S¹))` differ. -/
theorem homeomorphOuterAction_torusHomeomorph_shear_ne :
    homeomorphOuterAction ((1 : Circle), (1 : Circle)) torusShearLower.torusHomeomorph ≠
      homeomorphOuterAction ((1 : Circle), (1 : Circle)) torusShearUpper.torusHomeomorph :=
  fun h ↦ by
    have := congrArg (fun A : GL (Fin 2) ℤ ↦ (A : Matrix (Fin 2) (Fin 2) ℤ) 0 1)
      (homeomorphOuterAction_torusHomeomorph_injective h)
    simp [torusShearLower, torusShearUpper] at this

end TauCeti
