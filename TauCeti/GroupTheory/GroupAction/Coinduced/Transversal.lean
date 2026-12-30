/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.Coinduced
public import TauCeti.GroupTheory.Perm.WreathProduct.Monomial
public import TauCeti.GroupTheory.Perm.WreathProduct.Naturality

/-!
# The coinduced group in coordinates

Let `H` be a subgroup of a group `W`, and let `H` act on a group `A` through `α : H →* MulAut A`.
Let `r t` be a representative of each coset `t` in `W ⧸ H`. An element `b` of the coinduced group
`MonoidHom.coindSubgroup α` is determined by its values at the elements `(r t)⁻¹`, and these values
can be prescribed. So the coinduced group is isomorphic to the group of all maps `W ⧸ H → A`. In
these coordinates `W` acts by

`(w • p) t = α (r t⁻¹ * w * r (w⁻¹ • t)) (p (w⁻¹ • t))`,

which is the action of the wreath product `MulAut A ≀ Sym(W ⧸ H)` through the monomial homomorphism
of `H`.

## Main definitions

* `MonoidHom.coindEquivPi α s`: the isomorphism from the coinduced group to `W ⧸ H → A` for a left
  transversal `s` of `H`.

## Main results

* `MonoidHom.coindEquivPi_coindAction`: the action of `W` in these coordinates.

## References

* A. Borel, *Automorphic L-functions*, §4.
-/

public section

open TauCeti Subgroup

/-- For the representative `r` of the coset of `x⁻¹`, the product `x * r` lies in the subgroup. -/
theorem Subgroup.mul_leftTransversalRep_inv_mem {W : Type*} [Group W] (H : Subgroup W)
    (s : H.LeftTransversal) (x : W) : x * leftTransversalRep H s (x⁻¹ : W) ∈ H := by
  simpa using QuotientGroup.eq.1 (leftTransversalRep_mk H s (x⁻¹ : W)).symm

namespace MonoidHom

variable {W A : Type*} [Group W] [Group A] {H : Subgroup W} (α : H →* MulAut A)
  (s : H.LeftTransversal)

/-- **The coinduced group in coordinates.** The element `b` of the coinduced group goes to the
tuple of its values at the inverses of the representatives of the cosets in `W ⧸ H`. -/
noncomputable def coindEquivPi : α.coindSubgroup ≃* (W ⧸ H → A) where
  toFun b t := (b : W → A) (leftTransversalRep H s t)⁻¹
  invFun p := ⟨fun x ↦ α ⟨_, mul_leftTransversalRep_inv_mem H s x⟩ (p (x⁻¹ : W)),
    mem_coindSubgroup.2 fun h x ↦ by
      have hx : (((h : W) * x)⁻¹ : W) = ((x⁻¹ : W) : W ⧸ H) := by
        rw [QuotientGroup.eq]
        simp
      rw [← MulAut.mul_apply, ← map_mul]
      exact congrArg₂ (fun (u : H) a ↦ α u a) (Subtype.ext (by simp [mul_assoc]))
        (congrArg p hx)⟩
  left_inv b := by
    ext x
    simp [← coindSubgroup_apply_mul]
  right_inv p := by
    ext t
    refine (congrArg₂ (fun (u : H) a ↦ α u a) (Subtype.ext (a2 := (1 : H)) ?_)
      (congrArg p ?_)).trans (DFunLike.congr_fun (map_one α) (p t)) <;> simp
  map_mul' b c := by
    ext t
    simp

@[simp]
theorem coindEquivPi_apply (b : α.coindSubgroup) (t : W ⧸ H) :
    α.coindEquivPi s b t = (b : W → A) (leftTransversalRep H s t)⁻¹ :=
  (rfl)

/-- The element of the coinduced group with the coordinates `p`. -/
@[simp]
theorem coindEquivPi_symm_apply_coe (p : W ⧸ H → A) (x : W) :
    ((α.coindEquivPi s).symm p : W → A) x =
      α ⟨x * leftTransversalRep H s (x⁻¹ : W), mul_leftTransversalRep_inv_mem H s x⟩
        (p (x⁻¹ : W)) :=
  (rfl)

/-- **The action on the coinduced group in coordinates** is the action of the wreath product
through the monomial homomorphism. -/
theorem coindEquivPi_coindAction (w : W) (b : α.coindSubgroup) :
    α.coindEquivPi s (α.coindAction w b) =
      WreathProduct.map α (H.monomialHom s w) • α.coindEquivPi s b := by
  ext t
  rw [WreathProduct.product_smul, WreathProduct.map_left, WreathProduct.map_right,
    monomialHom_right_inv, MulAut.smul_def, coindEquivPi_apply, coindEquivPi_apply,
    coindAction_apply_coe, ← coindSubgroup_apply_mul]
  simp [lWord_def]

end MonoidHom
