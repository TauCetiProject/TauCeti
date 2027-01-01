/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.HermitianPlane
public import TauCeti.LinearAlgebra.ExteriorPower.Prod.ExteriorStar

import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
import TauCeti.LinearAlgebra.SesquilinearForm.Prod

/-!
# The orthogonal sum of two quaternionic Hermitian planes

Let `E = QuadraticAlgebra R a b` with its conjugation `σ`, and let `B₁ = ℍ[R,a,b,c₁]` and
`B₂ = ℍ[R,a,b,c₂]` be two quaternion algebras containing `E`. Each `Bᵢ = E ⊕ jᵢ E` is a right
`E`-plane with basis `1, jᵢ` and Hermitian form `Hᵢ = diag(1, -cᵢ)`
(`TauCeti.QuaternionAlgebra.hermitianForm`). This file studies their orthogonal sum
`U = B₁ ⊥ B₂`, the four-dimensional Hermitian space whose exterior square carries the exceptional
isomorphism of Ichino and Prasanna.

In the ordered basis `e₁, e₂, e₃, e₄ = (1, 0), (j₁, 0), (0, 1), (0, j₂)` the form of `U` is
`diag(1, -c₁, 1, -c₂)`. We trivialise `⋀⁴U` by `vol (e₁ ∧ e₂ ∧ e₃ ∧ e₄) = -1`, the normalisation of
Ichino–Prasanna; then `vol (x ∧ y) = -(vol₁ x * vol₂ y)` for `x ∈ ⋀²B₁` and `y ∈ ⋀²B₂`, where
`volᵢ (1 ∧ jᵢ) = 1`. With these choices:

* the volume of `U` is `J = c₁ c₂`, so the quaternion algebra acting on `⋀²U` is `ℍ[R,a,b,c₁ c₂]`;
* on the mixed summand `W = B₁ ⊗_E B₂` of `⋀²U`, embedded by `x ⊗ z ↦ (x, 0) ∧ (0, z)`, the
  exterior operator `L` is `x ⊗ z ↦ x j₁ ⊗ z j₂`: in the right action of `ℍ[R,a,b,c₁ c₂]` on `⋀²U`,
  `j` acts on `W` as `j₁ ⊗ j₂`;
* the Gram form of `U` on `W` is the tensor product `H₁ ⊗ H₂`, so in the basis
  `1 ⊗ 1, j₁ ⊗ 1, 1 ⊗ j₂, j₁ ⊗ j₂` of `W` it is `diag(1, -c₁, -c₂, c₁ c₂)`, and `L` sends these
  vectors to `j₁ ⊗ j₂, c₁ (1 ⊗ j₂), c₂ (j₁ ⊗ 1), c₁ c₂ (1 ⊗ 1)`.

This is the explicit quaternion tensor model of Ichino–Prasanna, Example 5.14. Over a field in
which `2` is invertible, with `b = 0` and `a, c₁, c₂` units, the Brauer class of `ℍ[K,a,0,c₁ c₂]` is
the product of those of `B₁` and `B₂` (`TauCeti.BrauerGroup.quaternionClass_mul`).

## Main definitions

* `TauCeti.QuaternionAlgebra.prodHermitianForm`: the Hermitian form `H₁ ⊥ H₂` on `B₁ × B₂`.
* `TauCeti.QuaternionAlgebra.prodPlaneBasis`: the basis `(1, 0), (j₁, 0), (0, 1), (0, j₂)`.
* `TauCeti.QuaternionAlgebra.prodPlaneVol`: the trivialisation of `⋀⁴(B₁ × B₂)` with
  `vol (e₁ ∧ e₂ ∧ e₃ ∧ e₄) = -1`.

## Main results

* `TauCeti.QuaternionAlgebra.prodHermitianForm_prodPlaneBasis`: the form is
  `diag(1, -c₁, 1, -c₂)`.
* `TauCeti.QuaternionAlgebra.sesqVolume_prodHermitianForm`: its volume is `c₁ c₂`.
* `TauCeti.QuaternionAlgebra.wedgePairing_prodPlaneVol_map_inl_map_inr`: the trivialisation is
  minus the product of the trivialisations of the two planes.
* `TauCeti.QuaternionAlgebra.exteriorStar_prodHermitianForm_prodSquareMixedEquiv_tmul`: the
  exterior operator on `W = B₁ ⊗ B₂` is `x ⊗ z ↦ x j₁ ⊗ z j₂`.
* `TauCeti.QuaternionAlgebra.exteriorStar_prodHermitianForm_prodSquareMixedEquiv_planeBasis_tmul`:
  the same on the basis of `W`.
* `TauCeti.QuaternionAlgebra.sesqExteriorPower_prodHermitianForm_prodSquareMixedEquiv_tmul`: the
  Gram form on `W` is `H₁ ⊗ H₂`.

## References

* A. Ichino and K. Prasanna, *Hodge classes and the Jacquet–Langlands correspondence*,
  Example 5.14 and §5.3.1.
-/

public section

open Module _root_.exteriorPower TauCeti.exteriorPower
open scoped Quaternion TensorProduct

namespace TauCeti

namespace QuaternionAlgebra

variable {R : Type*} [CommRing R] {a b : R} (c₁ c₂ : R)

local notation "E" => QuadraticAlgebra R a b

/-- The quaternionic Hermitian plane `ℍ[R,a,b,c₁]` over `R[ω]`. -/
local notation "U₁" => BaseChangeModule (ofQuadraticAlgebra (a := a) (b := b) c₁)

/-- The quaternionic Hermitian plane `ℍ[R,a,b,c₂]` over `R[ω]`. -/
local notation "U₂" => BaseChangeModule (ofQuadraticAlgebra (a := a) (b := b) c₂)

/-- The identification of `ℍ[R,a,b,c₁]` with the plane `U₁`. -/
local notation "of₁" => BaseChangeModule.of (ofQuadraticAlgebra (a := a) (b := b) c₁)

/-- The identification of `ℍ[R,a,b,c₂]` with the plane `U₂`. -/
local notation "of₂" => BaseChangeModule.of (ofQuadraticAlgebra (a := a) (b := b) c₂)

/-! ### The form and the basis -/

variable (a b) in
/-- The orthogonal sum `H₁ ⊥ H₂` of the Hermitian forms of the planes `ℍ[R,a,b,c₁]` and
`ℍ[R,a,b,c₂]`, on their product: `H ((x, z), (x', z')) = H₁ (x, x') + H₂ (z, z')`. -/
noncomputable def prodHermitianForm : U₁ × U₂ →ₗ⋆[E] U₁ × U₂ →ₗ[E] E :=
  (hermitianForm a b c₁).sesqProd (hermitianForm a b c₂)

@[simp]
theorem prodHermitianForm_apply (x y : U₁ × U₂) :
    prodHermitianForm a b c₁ c₂ x y =
      hermitianForm a b c₁ x.1 y.1 + hermitianForm a b c₂ x.2 y.2 :=
  LinearMap.sesqProd_apply _ _ x y

/-- The orthogonal sum of the two Hermitian forms is Hermitian. -/
theorem isSymm_prodHermitianForm : (prodHermitianForm a b c₁ c₂).IsSymm :=
  (isSymm_hermitianForm c₁).sesqProd (isSymm_hermitianForm c₂)

variable (a b) in
/-- The basis `(1, 0), (j₁, 0), (0, 1), (0, j₂)` of `ℍ[R,a,b,c₁] × ℍ[R,a,b,c₂]` over `R[ω]`. -/
noncomputable def prodPlaneBasis : Basis (Fin 4) E (U₁ × U₂) :=
  ((planeBasis a b c₁).prod (planeBasis a b c₂)).reindex finSumFinEquiv

@[simp]
theorem prodPlaneBasis_zero : prodPlaneBasis a b c₁ c₂ 0 = (of₁ 1, 0) := by
  simp [prodPlaneBasis, show (0 : Fin 4) = finSumFinEquiv (m := 2) (n := 2) (.inl 0) from rfl]

@[simp]
theorem prodPlaneBasis_one : prodPlaneBasis a b c₁ c₂ 1 = (of₁ ⟨0, 0, 1, 0⟩, 0) := by
  simp [prodPlaneBasis, show (1 : Fin 4) = finSumFinEquiv (m := 2) (n := 2) (.inl 1) from rfl]

@[simp]
theorem prodPlaneBasis_two : prodPlaneBasis a b c₁ c₂ 2 = (0, of₂ 1) := by
  simp [prodPlaneBasis, show (2 : Fin 4) = finSumFinEquiv (m := 2) (n := 2) (.inr 0) from rfl]

@[simp]
theorem prodPlaneBasis_three : prodPlaneBasis a b c₁ c₂ 3 = (0, of₂ ⟨0, 0, 1, 0⟩) := by
  simp [prodPlaneBasis, show (3 : Fin 4) = finSumFinEquiv (m := 2) (n := 2) (.inr 1) from rfl]

/-- The coordinates of `(x, z)` in the basis `(1, 0), (j₁, 0), (0, 1), (0, j₂)` are those of `x`
in the basis `1, j₁` followed by those of `z` in the basis `1, j₂`. -/
@[simp]
theorem prodPlaneBasis_repr (p : U₁ × U₂) :
    (prodPlaneBasis a b c₁ c₂).repr p = Finsupp.equivFunOnFinite.symm
      ![(planeBasis a b c₁).repr p.1 0, (planeBasis a b c₁).repr p.1 1,
        (planeBasis a b c₂).repr p.2 0, (planeBasis a b c₂).repr p.2 1] := by
  -- The four indices of `Fin 4` split as `Fin 2 ⊕ Fin 2`.
  have hi : ∀ i : Fin 4, (finSumFinEquiv (m := 2) (n := 2)).symm i =
      ![.inl 0, .inl 1, .inr 0, .inr 1] i := by decide
  ext i : 1
  fin_cases i <;> simp [prodPlaneBasis, hi]

/-- **The Gram matrix of `B₁ ⊥ B₂`** in the basis `(1, 0), (j₁, 0), (0, 1), (0, j₂)` is
`diag(1, -c₁, 1, -c₂)`. -/
theorem prodHermitianForm_prodPlaneBasis (i k : Fin 4) :
    prodHermitianForm a b c₁ c₂ (prodPlaneBasis a b c₁ c₂ i) (prodPlaneBasis a b c₁ c₂ k) =
      Matrix.diagonal ![1, -algebraMap R E c₁, 1, -algebraMap R E c₂] i k := by
  fin_cases i <;> fin_cases k <;> ext <;> simp [Matrix.diagonal]

/-- **The Gram form on the mixed summand** `W = B₁ ⊗ B₂` of `⋀²(B₁ ⊥ B₂)` is the tensor product
of the forms of the two planes: `h (x ⊗ z, x' ⊗ z') = H₁ (x, x') H₂ (z, z')`. In the basis
`1 ⊗ 1, j₁ ⊗ 1, 1 ⊗ j₂, j₁ ⊗ j₂` it is `diag(1, -c₁, -c₂, c₁ c₂)`, by
`TauCeti.QuaternionAlgebra.hermitianForm_planeBasis`. -/
theorem sesqExteriorPower_prodHermitianForm_prodSquareMixedEquiv_tmul (u u' : U₁) (v v' : U₂) :
    (prodHermitianForm a b c₁ c₂).sesqExteriorPower 2 (prodSquareMixedEquiv E U₁ U₂ (u ⊗ₜ v))
        (prodSquareMixedEquiv E U₁ U₂ (u' ⊗ₜ v')) =
      hermitianForm a b c₁ u u' * hermitianForm a b c₂ v v' := by
  rw [LinearMap.sesqExteriorPower_prodSquareMixedEquiv_tmul (by simp)]
  simp

/-! ### The trivialisation and the volume -/

variable [Nontrivial R]

variable (a b) in
/-- The product of two quaternionic planes has rank four over `R[ω]`. -/
theorem finrank_prodPlane : finrank E (U₁ × U₂) = 4 := by
  rw [finrank_eq_card_basis (prodPlaneBasis a b c₁ c₂), Fintype.card_fin]

variable (a b) in
/-- The trivialisation of `⋀⁴(ℍ[R,a,b,c₁] × ℍ[R,a,b,c₂])` sending
`(1, 0) ∧ (j₁, 0) ∧ (0, 1) ∧ (0, j₂)` to `-1`, the normalisation of Ichino–Prasanna
(`TauCeti.QuaternionAlgebra.prodPlaneVol_topVector`). -/
noncomputable def prodPlaneVol : ⋀[E]^(finrank E (U₁ × U₂)) (U₁ × U₂) ≃ₗ[E] E :=
  (prodPlaneBasis a b c₁ c₂).exteriorPowerFinrankEquiv.trans (LinearEquiv.neg E)

/-- The trivialisation `prodPlaneVol` sends `(1, 0) ∧ (j₁, 0) ∧ (0, 1) ∧ (0, j₂)` to `-1`. -/
@[simp]
theorem prodPlaneVol_topVector :
    prodPlaneVol a b c₁ c₂ (prodPlaneBasis a b c₁ c₂).topVector = -1 := by
  simp [prodPlaneVol]

/-- **The trivialisation of `⋀⁴(B₁ ⊥ B₂)` against those of the planes**: for `x ∈ ⋀²B₁` and
`y ∈ ⋀²B₂`, `vol (x ∧ y) = -(vol₁ x * vol₂ y)`, where `volᵢ` sends `1 ∧ jᵢ` to `1`. -/
theorem wedgePairing_prodPlaneVol_map_inl_map_inr (hkk : 2 + 2 = finrank E (U₁ × U₂))
    (x : ⋀[E]^2 U₁) (y : ⋀[E]^2 U₂) :
    wedgePairing (prodPlaneVol a b c₁ c₂) hkk (map 2 (LinearMap.inl E U₁ U₂) x)
        (map 2 (LinearMap.inr E U₁ U₂) y) =
      -((planeBasis a b c₁).exteriorPowerTopEquiv x *
        (planeBasis a b c₂).exteriorPowerTopEquiv y) := by
  have hfin := finrank_prodPlane a b c₁ c₂
  -- Write `x` and `y` as multiples of `1 ∧ j₁` and `1 ∧ j₂`, and expand in the exterior algebra.
  obtain ⟨r, rfl⟩ := (planeBasis a b c₁).exists_smul_ιMulti_eq x
  obtain ⟨s, rfl⟩ := (planeBasis a b c₂).exists_smul_ιMulti_eq y
  rw [wedgePairing_apply_eq_of_coe_mul_eq _ hkk _ _
    ((r * s) • (prodPlaneBasis a b c₁ c₂).topVector)]
  · simp [Module.Basis.det_self]
  · rw [Submodule.coe_smul, Module.Basis.coe_topVector_eq_ιMulti _ hfin]
    simp [map_apply_ιMulti, ExteriorAlgebra.ιMulti_apply, Matrix.vecTail, smul_smul, mul_comm s r,
      mul_assoc]

/-- **The volume of `B₁ ⊥ B₂`** relative to `prodPlaneVol` is `c₁ c₂`. So the quaternion algebra
acting on `⋀²(B₁ ⊥ B₂)`, with `j` acting by the exterior operator, is `ℍ[R,a,b,c₁ c₂]`. -/
theorem sesqVolume_prodHermitianForm :
    (prodHermitianForm a b c₁ c₂).sesqVolume (prodPlaneVol a b c₁ c₂) =
      algebraMap R E (c₁ * c₂) := by
  have hfin := finrank_prodPlane a b c₁ c₂
  -- The basis `prodPlaneBasis`, reindexed along `finrank = 4`, is orthogonal.
  set e := (prodPlaneBasis a b c₁ c₂).reindex (finCongr hfin).symm
  have he : ⇑e = prodPlaneBasis a b c₁ c₂ ∘ finCongr hfin := by
    rw [Module.Basis.coe_reindex, Equiv.symm_symm]
  have hb : (prodHermitianForm a b c₁ c₂).IsOrthoᵢ e := LinearMap.isOrthoᵢ_def.mpr fun i k hik ↦ by
    rw [he, Function.comp_apply, Function.comp_apply, prodHermitianForm_prodPlaneBasis,
      Matrix.diagonal_apply_ne _ ((finCongr hfin).injective.ne hik)]
  have h := (prodHermitianForm a b c₁ c₂).mul_sesqVolume_eq_prod (prodPlaneVol a b c₁ c₂) hb
  rw [he, ← Module.Basis.topVector_eq_ιMulti hfin, prodPlaneVol_topVector] at h
  simp only [Function.comp_apply] at h
  rw [(finCongr hfin).prod_comp fun i ↦ prodHermitianForm a b c₁ c₂ (prodPlaneBasis a b c₁ c₂ i)
      (prodPlaneBasis a b c₁ c₂ i), Fin.prod_univ_four] at h
  simpa [prodHermitianForm_prodPlaneBasis, map_mul] using h

/-! ### The exterior operator on the mixed summand -/

/-- **The exterior operator on `W = B₁ ⊗ B₂` is right multiplication by `j₁ ⊗ j₂`**: the exterior
operator of `B₁ ⊥ B₂` relative to `prodPlaneVol` sends `(x, 0) ∧ (0, z)` to
`(x j₁, 0) ∧ (0, z j₂)`. In the right action of `ℍ[R,a,b,c₁ c₂]` on `⋀²(B₁ ⊥ B₂)` in which `j`
acts by the exterior operator, `j` therefore acts on the mixed summand as `j₁ ⊗ j₂`. -/
theorem exteriorStar_prodHermitianForm_prodSquareMixedEquiv_tmul
    (hkk : 2 + 2 = finrank E (U₁ × U₂)) (x : ℍ[R,a,b,c₁]) (z : ℍ[R,a,b,c₂]) :
    (prodHermitianForm a b c₁ c₂).exteriorStar (prodPlaneVol a b c₁ c₂) hkk
        (prodSquareMixedEquiv E U₁ U₂ (of₁ x ⊗ₜ of₂ z)) =
      prodSquareMixedEquiv E U₁ U₂ (of₁ (x * ⟨0, 0, 1, 0⟩) ⊗ₜ of₂ (z * ⟨0, 0, 1, 0⟩)) := by
  -- The plane operators are right multiplication by `-j₁` and `-j₂`, and the signs cancel.
  rw [(LinearMap.isExteriorStar_exteriorStar _ _ hkk).apply_prodSquareMixedEquiv_tmul
    (by simp) (by simp) (H₁ := hermitianForm a b c₁) (H₂ := hermitianForm a b c₂) (by simp)
    (by simp) (finrank_plane a b c₁) (finrank_plane a b c₂)
    (wedgePairing_prodPlaneVol_map_inl_map_inr c₁ c₂ hkk),
    planeStar_hermitianForm_of, planeStar_hermitianForm_of, map_neg, map_neg,
    TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]

/-- **The exterior operator on the basis of `W = B₁ ⊗ B₂`**: it sends `bᵢ ⊗ bₖ` to
`(dᵢ d'ₖ) (b₁₋ᵢ ⊗ b₁₋ₖ)`, where `b₀, b₁ = 1, j` are the plane bases and `d = (1, c₁)`,
`d' = (1, c₂)`. So `1 ⊗ 1, j₁ ⊗ 1, 1 ⊗ j₂, j₁ ⊗ j₂` go to
`j₁ ⊗ j₂, c₁ (1 ⊗ j₂), c₂ (j₁ ⊗ 1), c₁ c₂ (1 ⊗ 1)`. -/
theorem exteriorStar_prodHermitianForm_prodSquareMixedEquiv_planeBasis_tmul
    (hkk : 2 + 2 = finrank E (U₁ × U₂)) (i k : Fin 2) :
    (prodHermitianForm a b c₁ c₂).exteriorStar (prodPlaneVol a b c₁ c₂) hkk
        (prodSquareMixedEquiv E U₁ U₂ (planeBasis a b c₁ i ⊗ₜ planeBasis a b c₂ k)) =
      algebraMap R E (![1, c₁] i * ![1, c₂] k) •
        prodSquareMixedEquiv E U₁ U₂ (planeBasis a b c₁ i.rev ⊗ₜ planeBasis a b c₂ k.rev) := by
  -- `j² = c` in each quaternion algebra, and a scalar of `R` leaves a plane as a scalar of `R[ω]`.
  have hj (c : R) : (⟨0, 0, 1, 0⟩ * ⟨0, 0, 1, 0⟩ : ℍ[R,a,b,c]) = c • 1 := by ext <;> simp
  have hof (c r : R) (x : ℍ[R,a,b,c]) : BaseChangeModule.of (ofQuadraticAlgebra c) (r • x) =
      algebraMap R E r • BaseChangeModule.of (ofQuadraticAlgebra c) x := by
    rw [BaseChangeModule.lsmul_of, AlgHom.commutes, ← Algebra.commutes, ← Algebra.smul_def]
  have h0 : (0 : Fin 2).rev = 1 := rfl
  have h1 : (1 : Fin 2).rev = 0 := rfl
  revert i k
  simp only [Fin.forall_fin_two, h0, h1, planeBasis_zero, planeBasis_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, exteriorStar_prodHermitianForm_prodSquareMixedEquiv_tmul, one_mul, hj, hof,
    map_one, map_mul, one_smul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', map_smul,
    Submodule.coe_smul, smul_smul, mul_comm, and_self]

end QuaternionAlgebra

end TauCeti
