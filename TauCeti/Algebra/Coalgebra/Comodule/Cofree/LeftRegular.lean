/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Points
public import TauCeti.Algebra.Coalgebra.Comodule.LeftRegular

/-!
# The cofree comodule under left translation

Let `H` be a Hopf algebra over a commutative semiring `R` and `M` an `R`-module.
When `H` is commutative,
reading `M ⊗[R] H` as `M`-valued functions on the affine group of `H`, the cofree comodule
`TauCeti.Comodule.cofree` is right translation, `(a • F)(g) = F(g a)`. This file puts the other
translation action on the same module: with `H` coacting on the second factor by the left regular
coaction `f ↦ ∑ f₍₂₎ ⊗ S(f₍₁₎)`, the tensor product `M ⊗[R] H` is a right `H`-comodule
(`TauCeti.Comodule.leftCofree`), on which a point `a` acts by
`(a • F)(g) = F(a⁻¹ g)`.

Applying the antipode to the second factor, `F ↦ F' = (id ⊗ S) F` with `F'(g) = F(g⁻¹)`, carries
the left translation coaction to the cofree coaction for every Hopf algebra, and the cofree
coaction to the left translation coaction when `H` is commutative.

## Main declarations

* `TauCeti.Comodule.leftCofree`: the comodule `M ⊗[R] H` under left translation by the inverse,
  with coaction `m ⊗ f ↦ ∑ (m ⊗ f₍₂₎) ⊗ S f₍₁₎` (`TauCeti.Comodule.leftCofree_coact_tmul`).
* `TauCeti.Comodule.liftBaseChange_pointCochain_comp_endOfPoint_leftCofree`: on points,
  `(a • F)(g) = F(a⁻¹ g)`.
* `TauCeti.Comodule.cofreeCounit_lTensor_antipode`: the antipode on the second factor preserves
  evaluation at the identity.
* `TauCeti.Comodule.cofreeCoact_lTensor_antipode` and
  `TauCeti.Comodule.leftCofreeCoact_lTensor_antipode`: the antipode on the second factor
  exchanges the two coactions, the second for commutative `H`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.2.7–I.2.8.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

universe u v x

variable {R : Type u} {H : Type v}

/-! ### The cofree comodule under left translation -/

section LeftCofree

variable [CommSemiring R] [Semiring H] [HopfAlgebra R H]
variable {M : Type x} [AddCommMonoid M] [Module R M]

variable (R H M) in
/-- The coaction `m ⊗ f ↦ ∑ (m ⊗ f₍₂₎) ⊗ S f₍₁₎` on `M ⊗[R] H`: the left regular coaction
`TauCeti.Comodule.leftRegularCoact` on the second factor, followed by reassociation. -/
noncomputable def leftCofreeCoact : M ⊗[R] H →ₗ[R] (M ⊗[R] H) ⊗[R] H :=
  (TensorProduct.assoc R M H H).symm.toLinearMap ∘ₗ (leftRegularCoact R H).lTensor M

variable (R H M) in
/-- The defining composite of `leftCofreeCoact`: the left regular coaction on the second factor,
followed by reassociation. -/
theorem leftCofreeCoact_def :
    leftCofreeCoact R H M =
      (TensorProduct.assoc R M H H).symm.toLinearMap ∘ₗ (leftRegularCoact R H).lTensor M :=
  (rfl)

/-- The coaction `leftCofreeCoact` on a simple tensor. -/
@[simp]
theorem leftCofreeCoact_tmul (m : M) (f : H) :
    leftCofreeCoact R H M (m ⊗ₜ f) =
      (TensorProduct.assoc R M H H).symm (m ⊗ₜ leftRegularCoact R H f) := by
  simp [leftCofreeCoact]

/-- `leftCofreeCoact` is the diagonal coaction on the tensor product of `M`, with the trivial
coaction, and `H`, with the left regular coaction. -/
theorem leftCofreeCoact_eq_tensorCoact :
    leftCofreeCoact R H M =
      letI := trivial (R := R) (C := H) (M := M)
      letI := leftRegular R H
      tensorCoact (R := R) (C := H) (M := M) (N := H) := by
  let _ := trivial (R := R) (C := H) (M := M)
  let _ := leftRegular R H
  refine TensorProduct.ext' fun m f ↦ ?_
  rw [leftCofreeCoact_tmul, tensorCoact_tmul, trivial_coact_apply, leftRegular_coact]
  induction leftRegularCoact R H f using TensorProduct.inductionOn with
  | tmul a b => simp
  | add a b ha hb => rw [TensorProduct.tmul_add, TensorProduct.tmul_add, map_add, map_add, ha, hb]

variable (R H M) in
/-- **The cofree comodule under left translation.** The right `H`-comodule structure on
`M ⊗[R] H` with coaction `m ⊗ f ↦ ∑ (m ⊗ f₍₂₎) ⊗ S f₍₁₎`. When `H` is commutative,
reading `M ⊗[R] H` as `M`-valued functions on the affine group of `H`, a point `a` acts by
`(a • F)(g) = F(a⁻¹ g)`
(`TauCeti.Comodule.liftBaseChange_pointCochain_comp_endOfPoint_leftCofree`), whereas the cofree
comodule `TauCeti.Comodule.cofree` is right translation `(a • F)(g) = F(g a)`. It is the tensor
product of the trivial comodule `M` with the left regular comodule `H`.

This is not a global instance: `M ⊗[R] H` already carries the cofree coaction. -/
@[implicit_reducible]
noncomputable def leftCofree : Comodule R H (M ⊗[R] H) where
  coact := leftCofreeCoact R H M
  coassoc := by
    let _ := trivial (R := R) (C := H) (M := M)
    let _ := leftRegular R H
    rw [leftCofreeCoact_eq_tensorCoact]
    exact tensorCoact_coassoc
  lTensor_counit_comp_coact := by
    let _ := trivial (R := R) (C := H) (M := M)
    let _ := leftRegular R H
    rw [leftCofreeCoact_eq_tensorCoact]
    exact tensorCoact_counit

/-- The coaction of `leftCofree` is `leftCofreeCoact`. -/
@[simp]
theorem leftCofree_coact :
    letI := leftCofree R H M
    coact (R := R) (C := H) (M := M ⊗[R] H) = leftCofreeCoact R H M := (rfl)

/-- The coaction of `leftCofree` on a simple tensor: `m ⊗ f ↦ ∑ (m ⊗ f₍₂₎) ⊗ S f₍₁₎`. -/
theorem leftCofree_coact_tmul (m : M) (f : H) :
    letI := leftCofree R H M
    coact (R := R) (C := H) (M := M ⊗[R] H) (m ⊗ₜ f) =
      (TensorProduct.assoc R M H H).symm (m ⊗ₜ leftRegularCoact R H f) :=
  leftCofreeCoact_tmul m f

/-- Applying the antipode to the second factor does not change the counit projection: the
value of `F'(g) = F(g⁻¹)` at the identity is the value of `F` there. -/
@[simp]
theorem cofreeCounit_lTensor_antipode (t : M ⊗[R] H) :
    cofreeCounit R H M ((HopfAlgebra.antipode R (A := H)).lTensor M t) = cofreeCounit R H M t := by
  induction t using TensorProduct.inductionOn with
  | tmul m f => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]


end LeftCofree

/-! ### The antipode exchanges the two cofree coactions -/

section Antipode

variable [CommSemiring R] {M : Type x} [AddCommMonoid M] [Module R M]

/-- A square `φ ∘ σ = (σ ⊗ id) ∘ ψ` of maps out of `H` lifts through `M ⊗ -` and reassociation:
the coaction built from `φ`, after `id ⊗ σ`, is `(id ⊗ σ) ⊗ id` after the coaction built
from `ψ`. -/
private theorem assoc_symm_lTensor_lTensor_of_apply_eq {H : Type v} [AddCommMonoid H] [Module R H]
    {σ : H →ₗ[R] H} {φ ψ : H →ₗ[R] H ⊗[R] H} (h : ∀ f, φ (σ f) = σ.rTensor H (ψ f))
    (t : M ⊗[R] H) :
    (TensorProduct.assoc R M H H).symm (φ.lTensor M (σ.lTensor M t)) =
      (σ.lTensor M).rTensor H ((TensorProduct.assoc R M H H).symm (ψ.lTensor M t)) := by
  rw [← LinearMap.lTensor_comp_apply, show φ ∘ₗ σ = σ.rTensor H ∘ₗ ψ from LinearMap.ext h,
    LinearMap.lTensor_comp_apply]
  exact (LinearMap.congr_fun (LinearMap.rTensor_lTensor_comp_assoc_symm H σ) _).symm

/-- The antipode on the second factor turns the left translation coaction into the cofree
coaction. -/
theorem cofreeCoact_lTensor_antipode [Semiring H] [HopfAlgebra R H]
    (t : M ⊗[R] H) :
    cofreeCoact R H M ((HopfAlgebra.antipode R (A := H)).lTensor M t) =
      ((HopfAlgebra.antipode R (A := H)).lTensor M).rTensor H (leftCofreeCoact R H M t) := by
  rw [cofreeCoact_def, leftCofreeCoact_def, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]
  exact assoc_symm_lTensor_lTensor_of_apply_eq comul_antipode_eq_rTensor_leftRegularCoact t

/-- For commutative `H`, the antipode on the second factor turns the cofree coaction into the
left translation coaction: inversion of the argument turns right translation into left
translation by the inverse. -/
theorem leftCofreeCoact_lTensor_antipode [CommSemiring H] [HopfAlgebra R H]
    (t : M ⊗[R] H) :
    leftCofreeCoact R H M ((HopfAlgebra.antipode R (A := H)).lTensor M t) =
      ((HopfAlgebra.antipode R (A := H)).lTensor M).rTensor H (cofreeCoact R H M t) := by
  rw [leftCofreeCoact_def, cofreeCoact_def, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]
  exact assoc_symm_lTensor_lTensor_of_apply_eq leftRegularCoact_antipode t

end Antipode

section Points

variable [CommSemiring R] [Semiring H] [HopfAlgebra R H]
variable {M : Type x} [AddCommMonoid M] [Module R M]

/-- **Left translation.** A point `a` acts on the comodule `leftCofree R H M` of `M`-valued
functions by left translation by its inverse: evaluating at a point `g` after acting by `a` is
evaluating at the product `a⁻¹ * g`. -/
theorem liftBaseChange_pointCochain_comp_endOfPoint_leftCofree {A : Type*} [CommSemiring A]
    [Algebra R A] (g a : WithConv (H →ₐ[R] A)) :
    letI := leftCofree R H M
    (pointCochain M g.ofConv).liftBaseChange A ∘ₗ endOfPoint (M ⊗[R] H) a.ofConv =
      (pointCochain M (a⁻¹ * g).ofConv).liftBaseChange A := by
  -- The antipode on the second factor is the cofree lift `(ε ⊗ id) ∘ ρ` of the counit projection
  -- along the left translation coaction `ρ`.
  have hS : (cofreeCounit R H M).rTensor H ∘ₗ leftCofreeCoact R H M =
      (HopfAlgebra.antipode R (A := H)).lTensor M := by
    have hε : cofreeCounit R H M ∘ₗ (HopfAlgebra.antipode R (A := H)).lTensor M =
        cofreeCounit R H M :=
      LinearMap.ext cofreeCounit_lTensor_antipode
    refine (hε ▸ eq_rTensor_comp_of_coact_comp_eq (leftCofreeCoact R H M)
      (LinearMap.ext fun t ↦ ?_)).symm
    rw [cofree_coact, ← cofreeCoact_def, LinearMap.comp_apply, LinearMap.comp_apply,
      cofreeCoact_lTensor_antipode]
  have key (p : WithConv (H →ₐ[R] A)) :
      pointCochain M p.ofConv ∘ₗ (HopfAlgebra.antipode R (A := H)).lTensor M =
        pointCochain M (p⁻¹).ofConv :=
    LinearMap.ext (pointCochain_lTensor_antipode M p)
  let _ := leftCofree R H M
  have h := Hom.liftBaseChange_pointCochain_comp_endOfPoint (N := M ⊗[R] H)
    (Hom.cofreeLift (C := H) (cofreeCounit R H M)) g⁻¹ a
  rw [Hom.cofreeLift_toLinearMap, leftCofree_coact, hS, key, key, mul_inv_rev] at h
  simpa only [inv_inv] using h

end Points

end TauCeti.Comodule
