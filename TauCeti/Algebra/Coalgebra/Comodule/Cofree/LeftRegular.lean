/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.LeftRegular

/-!
# Functions under left translation

Let `H` be a Hopf algebra over a commutative semiring `R` and `M` an `R`-module. The cofree
comodule `TauCeti.Comodule.cofree R H M` on `M ⊗[R] H` reads a tensor as an `M`-valued function
on the group of points of `H`, acted on by right translation, `(a • F)(g) = F(g a)`. This file
puts on the same module the coaction for left translation by the inverse,
`(a • f)(g) = f(a⁻¹ g)`:

```text
m ⊗ h ↦ ∑ (m ⊗ h₍₂₎) ⊗ S(h₍₁₎),
```

the left regular coaction `TauCeti.Comodule.leftRegularCoact` on the second factor
(`TauCeti.Comodule.leftCofree`).

The antipode on the second factor, `F ↦ (id ⊗ S) F`, is inversion of the argument,
`F'(g) = F(g⁻¹)`. It intertwines the left translation coaction with the cofree coaction
(`TauCeti.Comodule.cofreeCoact_lTensor_antipode`), and for a commutative Hopf algebra, where the
antipode is an involution, also the cofree coaction with the left translation coaction
(`TauCeti.Comodule.leftCofreeCoact_lTensor_antipode`). It preserves evaluation at the identity,
the counit projection `TauCeti.Comodule.cofreeCounit`
(`TauCeti.Comodule.cofreeCounit_lTensor_antipode`).

Like `TauCeti.Comodule.cofree`, the structure is a named definition and not an instance: the
module `M ⊗[R] H` carries both coactions.

## Main declarations

* `TauCeti.Comodule.leftCofreeCoact`: the coaction `m ⊗ h ↦ ∑ (m ⊗ h₍₂₎) ⊗ S(h₍₁₎)`.
* `TauCeti.Comodule.leftCofree`: the comodule structure on `M ⊗[R] H` that it defines.
* `TauCeti.Comodule.cofreeCoact_lTensor_antipode` and
  `TauCeti.Comodule.leftCofreeCoact_lTensor_antipode`: the antipode exchanges the two coactions.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.2.7 and I.3.3.
-/

public section

open scoped TensorProduct
open TensorProduct LinearMap

namespace TauCeti.Comodule

universe u v w

noncomputable section

variable {R : Type u} {H : Type v} [CommSemiring R]
variable (M : Type w) [AddCommMonoid M] [Module R M]

/-- Applying `assoc⁻¹ ∘ (id ⊗ φ)` twice, for a map `φ : C → C ⊗ C`, is `id ⊗ ((φ ⊗ id) ∘ φ)`
up to reassociation. This is associator bookkeeping only. -/
private theorem assoc_comp_rTensor_comp_lTensor {C : Type*} [AddCommMonoid C] [Module R C]
    (φ : C →ₗ[R] C ⊗[R] C) :
    TensorProduct.assoc R (M ⊗[R] C) C C ∘ₗ
        ((TensorProduct.assoc R M C C).symm.toLinearMap ∘ₗ φ.lTensor M).rTensor C ∘ₗ
          (TensorProduct.assoc R M C C).symm.toLinearMap ∘ₗ φ.lTensor M =
      (TensorProduct.assoc R M C (C ⊗[R] C)).symm.toLinearMap ∘ₗ
        LinearMap.lTensor M (TensorProduct.assoc R C C C ∘ₗ φ.rTensor C ∘ₗ φ) := by
  refine TensorProduct.ext' fun m c ↦ ?_
  simp only [comp_apply, LinearEquiv.coe_toLinearMap, lTensor_tmul]
  induction φ c using TensorProduct.inductionOn with
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
  | tmul a b =>
    simp only [assoc_symm_tmul, rTensor_tmul, comp_apply, LinearEquiv.coe_toLinearMap,
      lTensor_tmul]
    induction φ a using TensorProduct.inductionOn with
    | add x y hx hy => simp only [tmul_add, map_add, add_tmul, hx, hy]
    | tmul p r => simp [assoc_symm_tmul, assoc_tmul]

section Coaction

variable [Semiring H] [HopfAlgebra R H]

variable (R H) in
/-- The coaction of left translation by the inverse on `M`-valued functions,
`m ⊗ h ↦ ∑ (m ⊗ h₍₂₎) ⊗ S(h₍₁₎)`: the left regular coaction on the second factor, followed by
reassociation. -/
@[expose] def leftCofreeCoact : M ⊗[R] H →ₗ[R] (M ⊗[R] H) ⊗[R] H :=
  (TensorProduct.assoc R M H H).symm.toLinearMap ∘ₗ (leftRegularCoact R H).lTensor M

/-- The left translation coaction on a simple tensor. -/
@[simp]
theorem leftCofreeCoact_tmul (m : M) (h : H) :
    leftCofreeCoact R H M (m ⊗ₜ h) =
      (TensorProduct.assoc R M H H).symm (m ⊗ₜ leftRegularCoact R H h) := by
  simp [leftCofreeCoact]

variable (R H) in
/-- The comodule structure on `M ⊗[R] H` for left translation by the inverse,
`(a • f)(g) = f(a⁻¹ g)`, with coaction `TauCeti.Comodule.leftCofreeCoact`.

It is not an instance: `M ⊗[R] H` also carries the cofree comodule structure
`TauCeti.Comodule.cofree`, for right translation. -/
@[instance_reducible, expose]
def leftCofree : Comodule R H (M ⊗[R] H) where
  coact := leftCofreeCoact R H M
  coassoc := by
    have h := TensorProduct.map_map_comp_assoc_symm_eq (LinearMap.id : M →ₗ[R] M)
      (LinearMap.id : H →ₗ[R] H) (Coalgebra.comul (R := R) (A := H))
    simp only [← lTensor_def, lTensor_id] at h
    rw [leftCofreeCoact, assoc_comp_rTensor_comp_lTensor, leftRegularCoact_coassoc,
      ← LinearMap.comp_assoc, h, LinearMap.comp_assoc, ← LinearMap.lTensor_comp]
  lTensor_counit_comp_coact := by
    have h := TensorProduct.map_map_comp_assoc_symm_eq (LinearMap.id : M →ₗ[R] M)
      (LinearMap.id : H →ₗ[R] H) (Coalgebra.counit (R := R) (A := H))
    simp only [← lTensor_def, lTensor_id] at h
    rw [leftCofreeCoact, ← LinearMap.comp_assoc, h, LinearMap.comp_assoc,
      ← LinearMap.lTensor_comp, lTensor_counit_comp_leftRegularCoact]
    refine TensorProduct.ext' fun m c ↦ ?_
    simp

/-- The coaction of `TauCeti.Comodule.leftCofree` is `TauCeti.Comodule.leftCofreeCoact`. -/
@[simp]
theorem leftCofree_coact :
    letI := leftCofree R H M
    coact (R := R) (C := H) (M := M ⊗[R] H) = leftCofreeCoact R H M := (rfl)

/-- **Inversion turns left into right translation.** The antipode on the second factor carries
the left translation coaction to the cofree coaction:
`Δ_cofree ((id ⊗ S) t) = ((id ⊗ S) ⊗ id) (ρ_left t)`. -/
theorem cofreeCoact_lTensor_antipode (t : M ⊗[R] H) :
    cofreeCoact R H M ((HopfAlgebra.antipode R).lTensor M t) =
      ((HopfAlgebra.antipode R).lTensor M).rTensor H (leftCofreeCoact R H M t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul m h =>
    rw [lTensor_tmul, cofreeCoact_tmul, leftCofreeCoact_tmul,
      comul_antipode_eq_rTensor_leftRegularCoact]
    induction leftRegularCoact R H h using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
    | tmul a b => simp

end Coaction

/-- The antipode on the second factor preserves the counit projection: inversion fixes the
identity point. -/
@[simp]
theorem cofreeCounit_lTensor_antipode [Semiring H] [HopfAlgebra R H] (t : M ⊗[R] H) :
    cofreeCounit R H M ((HopfAlgebra.antipode R).lTensor M t) = cofreeCounit R H M t := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul m h => simp

section Commutative

variable [CommSemiring H] [HopfAlgebra R H]

/-- **Inversion turns right into left translation.** For a commutative Hopf algebra, the
antipode on the second factor carries the cofree coaction to the left translation coaction:
`ρ_left ((id ⊗ S) t) = ((id ⊗ S) ⊗ id) (Δ_cofree t)`. -/
theorem leftCofreeCoact_lTensor_antipode (t : M ⊗[R] H) :
    leftCofreeCoact R H M ((HopfAlgebra.antipode R).lTensor M t) =
      ((HopfAlgebra.antipode R).lTensor M).rTensor H (cofreeCoact R H M t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul m h =>
    rw [lTensor_tmul, leftCofreeCoact_tmul, cofreeCoact_tmul, leftRegularCoact_antipode]
    induction Coalgebra.comul (R := R) h using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
    | tmul a b => simp

/-- For a commutative Hopf algebra, the antipode on the second factor is an involution. -/
@[simp]
theorem lTensor_antipode_lTensor_antipode (t : M ⊗[R] H) :
    (HopfAlgebra.antipode R).lTensor M ((HopfAlgebra.antipode R).lTensor M t) = t := by
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  have h : HopfAlgebra.antipode R ∘ₗ HopfAlgebra.antipode R = (LinearMap.id : H →ₗ[R] H) :=
    LinearMap.ext fun x ↦ TauCeti.HopfAlgebra.antipode_antipode x
  rw [h, LinearMap.lTensor_id, LinearMap.id_apply]

end Commutative

end

end TauCeti.Comodule
