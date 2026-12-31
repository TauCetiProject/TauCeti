/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.Coinduced
public import TauCeti.GroupTheory.Perm.WreathProduct.Monomial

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

More generally, for any family `r : ι → W` such that every right coset `H x` contains exactly one
of the elements `r i`, an element `b` of the coinduced group is determined by its values `b (r i)`,
and these values can be prescribed. For example, `r i = w ^ i` with `i < m`, when every right coset
contains exactly one of `1, w, …, w ^ (m - 1)`.

## Main definitions

* `MonoidHom.coindEquivPi α s`: the isomorphism from the coinduced group to `W ⧸ H → A` for a left
  transversal `s` of `H`.

## Main results

* `MonoidHom.coindEquivPi_coindAction`: the action of `W` in these coordinates.
* `MonoidHom.bijective_coindSubgroup_apply_of_forall_existsUnique`: the coinduced group in the
  coordinates `b ↦ (b (r i))ᵢ` for a family `r` of representatives of the right cosets.

## References

* A. Borel, *Automorphic L-functions*, §4.
-/

public section

open TauCeti Subgroup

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
  simp [WreathProduct.product_smul, ← coindSubgroup_apply_mul, lWord_def]

variable {α} in
/-- **The coinduced group in the coordinates given by representatives of the right cosets.** If
every right coset of `H` contains exactly one of the elements `r i`, then an element `b` of the
coinduced group is determined by its values `b (r i)`, and these values can be prescribed. -/
theorem bijective_coindSubgroup_apply_of_forall_existsUnique {ι : Type*} {r : ι → W}
    (hr : ∀ x : W, ∃! i, x * (r i)⁻¹ ∈ H) :
    Function.Bijective fun (b : α.coindSubgroup) i ↦ (b : W → A) (r i) := by
  choose j hj hj' using hr
  -- The value at `x` is determined by the value at the representative `r (j x)` of `H x`.
  have hval (b : α.coindSubgroup) (x : W) :
      (b : W → A) x = α ⟨_, hj x⟩ ((b : W → A) (r (j x))) := by
    rw [← coindSubgroup_apply_mul, inv_mul_cancel_right]
  have hjr (i : ι) : j (r i) = i := (hj' _ i (by simp)).symm
  refine ⟨fun b c hbc ↦ Subtype.ext (funext fun x ↦ ?_), fun p ↦ ?_⟩
  · rw [hval b, hval c]
    exact congrArg _ (congrFun hbc (j x))
  · have hjmul (h : H) (x : W) : j (h * x) = j x := by
      refine (hj' _ _ ?_).symm
      simpa only [mul_assoc] using H.mul_mem h.property (hj x)
    refine ⟨⟨fun x ↦ α ⟨_, hj x⟩ (p (j x)), mem_coindSubgroup.2 fun h x ↦ ?_⟩,
      funext fun i ↦ ?_⟩
    · rw [← MulAut.mul_apply, ← map_mul]
      exact congrArg₂ (fun (u : H) a ↦ α u a)
        (Subtype.ext (by simp only [Subgroup.coe_mul, hjmul, mul_assoc]))
        (congrArg p (hjmul h x))
    · beta_reduce
      exact (congrArg₂ (fun (u : H) a ↦ α u a) (Subtype.ext (a2 := (1 : H)) (by simp [hjr]))
        (congrArg p (hjr i))).trans (by simp)

end MonoidHom
