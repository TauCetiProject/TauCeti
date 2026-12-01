/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.DirectSum

/-!
# Determinant lines of two subspaces, their intersection and their sum

Two subspaces `U` and `W` of a vector space `V` sit in the exact sequence

`0 → U ⊓ W → U × W → V → V ⧸ (U ⊔ W) → 0`,

whose maps are the diagonal `x ↦ (x, x)` (`Submodule.infToProd`), the difference
`(u, w) ↦ u - w` (`Submodule.prodSub`) and the quotient map. When `V` is finite-dimensional this
identifies determinant lines:

`det U ⊗ det W ⊗ (det V)^* ≃ det (U ⊓ W) ⊗ (det (V ⧸ (U ⊔ W)))^*`

(`Submodule.detLineInfSupEquiv`), through the four-term isomorphism
`TauCeti.detLineFourTermEquiv` and the product isomorphism `TauCeti.detLineProdEquiv`. When the
two subspaces are transverse, `U ⊔ W = ⊤`, the sequence is short exact and the identification
reads `det (U ⊓ W) ⊗ det V ≃ det U ⊗ det W` (`Submodule.detLineInfEquivOfSupEqTop`).

This is the linear algebra of orienting an intersection: at a point of the intersection of two
submanifolds, `U` and `W` are their tangent spaces and `V` the ambient tangent space. For the
linearization of a gradient trajectory, `U` and `W` are the initial values of the solutions
decaying in backward and in forward time, and the determinant line of the trajectory operator is
`det (U ⊓ W) ⊗ (det (V ⧸ (U ⊔ W)))^*`. The difference map follows the convention
`(ξ, η) ↦ α ξ - β η` of the transverse fibre products of `Orientation.fiberProduct`.

## Main definitions

* `Submodule.infToProd`, `Submodule.prodSub`: the first two maps of the sequence.
* `Submodule.detLineInfSupEquiv`: the isomorphism
  `det U ⊗ det W ⊗ (det V)^* ≃ det (U ⊓ W) ⊗ (det (V ⧸ (U ⊔ W)))^*`.
* `Submodule.detLineInfEquivOfSupEqTop`: for transverse subspaces, the isomorphism
  `det (U ⊓ W) ⊗ det V ≃ det U ⊗ det W`.

## Main results

* `Submodule.exact_infToProd_prodSub`, `Submodule.exact_prodSub_mkQ`: exactness of the sequence.
* `Submodule.range_prodSub`: the range of the difference map is `U ⊔ W`.
* `Submodule.coe_detLineProdEquiv_detLineInfEquivOfSupEqTop_tmul`: the value of the transverse
  isomorphism on exterior products.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Appendix A.2 (determinant lines of exact sequences).
-/

public section

noncomputable section

open Module TensorProduct TauCeti

namespace Submodule

section Ring

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] (U W : Submodule R V)

/-- The diagonal embedding `x ↦ (x, x)` of the intersection `U ⊓ W` into `U × W`. -/
def infToProd : ↥(U ⊓ W) →ₗ[R] ↥U × ↥W :=
  (inclusion inf_le_left).prod (inclusion inf_le_right)

@[simp]
theorem infToProd_apply (x : ↥(U ⊓ W)) :
    infToProd U W x = (inclusion inf_le_left x, inclusion inf_le_right x) :=
  (rfl)

/-- The difference map `(u, w) ↦ u - w` from `U × W` to the ambient space. -/
def prodSub : ↥U × ↥W →ₗ[R] V :=
  U.subtype.coprod (-W.subtype)

@[simp]
theorem prodSub_apply (x : ↥U × ↥W) : prodSub U W x = (x.1 : V) - x.2 := by
  simp [prodSub, sub_eq_add_neg]

theorem injective_infToProd : Function.Injective (infToProd U W) := fun _ _ h ↦
  Subtype.ext (congrArg (fun z : ↥U × ↥W ↦ (z.1 : V)) h)

/-- The kernel of the difference map is the diagonal copy of `U ⊓ W`. -/
theorem exact_infToProd_prodSub : Function.Exact (infToProd U W) (prodSub U W) := by
  rintro ⟨u, w⟩
  simp only [prodSub_apply, sub_eq_zero, Set.mem_range, infToProd_apply]
  constructor
  · intro h
    exact ⟨⟨u, u.property, h ▸ w.property⟩, Prod.ext (Subtype.ext rfl) (Subtype.ext h)⟩
  · rintro ⟨x, hx⟩
    simp only [Prod.ext_iff] at hx
    rw [← hx.1, ← hx.2]
    rfl

/-- The range of the difference map is `U ⊔ W`. -/
theorem range_prodSub : LinearMap.range (prodSub U W) = U ⊔ W := by
  rw [prodSub, LinearMap.range_coprod, range_subtype, LinearMap.range_neg, range_subtype]

/-- The cokernel of the difference map is the quotient by `U ⊔ W`. -/
theorem exact_prodSub_mkQ : Function.Exact (prodSub U W) (U ⊔ W).mkQ :=
  LinearMap.exact_iff.2 (by rw [ker_mkQ, range_prodSub])

/-- The difference map is onto when `U` and `W` span the whole space. -/
theorem surjective_prodSub_of_sup_eq_top (h : U ⊔ W = ⊤) : Function.Surjective (prodSub U W) :=
  LinearMap.range_eq_top.1 ((range_prodSub U W).trans h)

end Ring

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (U W : Submodule K V)

/-- **The determinant lines of two subspaces.** For subspaces `U` and `W` of a finite-dimensional
vector space `V`, the exact sequence `0 → U ⊓ W → U × W → V → V ⧸ (U ⊔ W) → 0` of
`Submodule.infToProd`, `Submodule.prodSub` and the quotient map identifies
`det U ⊗ det W ⊗ (det V)^*` with `det (U ⊓ W) ⊗ (det (V ⧸ (U ⊔ W)))^*`. This is the product
isomorphism `TauCeti.detLineProdEquiv` followed by the four-term isomorphism
`TauCeti.detLineFourTermEquiv` of that sequence. -/
def detLineInfSupEquiv :
    (detLine K U ⊗[K] detLine K W) ⊗[K] Dual K (detLine K V) ≃ₗ[K]
      detLine K ↥(U ⊓ W) ⊗[K] Dual K (detLine K (V ⧸ (U ⊔ W))) :=
  LinearEquiv.rTensor _ (detLineProdEquiv K U W) ≪≫ₗ
    detLineFourTermEquiv (injective_infToProd U W) (exact_infToProd_prodSub U W)
      (exact_prodSub_mkQ U W) (U ⊔ W).mkQ_surjective

/-- `Submodule.detLineInfSupEquiv` sends `(a ⊗ b) ⊗ φ` to the four-term isomorphism of the
exact sequence of `U` and `W` applied to the product of `a` and `b`, tensored with `φ`. -/
theorem detLineInfSupEquiv_tmul (a : detLine K U) (b : detLine K W)
    (φ : Dual K (detLine K V)) :
    detLineInfSupEquiv U W ((a ⊗ₜ b) ⊗ₜ φ) =
      detLineFourTermEquiv (injective_infToProd U W) (exact_infToProd_prodSub U W)
        (exact_prodSub_mkQ U W) (U ⊔ W).mkQ_surjective (detLineProdEquiv K U W (a ⊗ₜ b) ⊗ₜ φ) :=
  (rfl)

/-- **The determinant lines of two transverse subspaces.** For subspaces `U` and `W` of a
finite-dimensional vector space `V` with `U ⊔ W = V`, the short exact sequence
`0 → U ⊓ W → U × W → V → 0` of `Submodule.infToProd` and `Submodule.prodSub` identifies
`det (U ⊓ W) ⊗ det V` with `det (U × W)`, which is `det U ⊗ det W` by
`TauCeti.detLineProdEquiv`. -/
def detLineInfEquivOfSupEqTop (h : U ⊔ W = ⊤) :
    detLine K ↥(U ⊓ W) ⊗[K] detLine K V ≃ₗ[K] detLine K U ⊗[K] detLine K W :=
  detLineShortExactEquiv (injective_infToProd U W) (exact_infToProd_prodSub U W)
      (surjective_prodSub_of_sup_eq_top U W h) ≪≫ₗ
    (detLineProdEquiv K U W).symm

/-- **The value of `Submodule.detLineInfEquivOfSupEqTop` on exterior products.** For vectors
`x₁, …, xₐ` of `U ⊓ W` and pairs `v₁, …, v_c` of `U × W`, the product `det U ⊗ det W ≃ det (U × W)`
of the image of `(x₁ ∧ ⋯ ∧ xₐ) ⊗ ((v₁.1 - v₁.2) ∧ ⋯ ∧ (v_c.1 - v_c.2))` is
`(x₁, x₁) ∧ ⋯ ∧ (xₐ, xₐ) ∧ v₁ ∧ ⋯ ∧ v_c`, as an element of the exterior algebra of `U × W`. -/
theorem coe_detLineProdEquiv_detLineInfEquivOfSupEqTop_tmul (h : U ⊔ W = ⊤)
    (x : Fin (finrank K ↥(U ⊓ W)) → ↥(U ⊓ W)) (v : Fin (finrank K V) → ↥U × ↥W) :
    (detLineProdEquiv K U W (detLineInfEquivOfSupEqTop U W h
        (exteriorPower.ιMulti K _ x ⊗ₜ exteriorPower.ιMulti K _ (prodSub U W ∘ v))) :
        ExteriorAlgebra K (↥U × ↥W)) =
      ExteriorAlgebra.ιMulti K _ (Fin.append (infToProd U W ∘ x) v) := by
  rw [detLineInfEquivOfSupEqTop, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    coe_detLineShortExactEquiv_tmul]

end Field

end Submodule
