/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.GroupTheory.Complement
import TauCeti.Algebra.GroupAction.CosetRepresentation
import TauCeti.GroupTheory.Complement.Basic

/-!
# Products over a right transversal

For a right transversal `S` of a subgroup `H` and a function `c` invariant under left translation
by `H`, the product `∏ᶠ s : S, c s` is the product of `c` over the right cosets `H\G`, so it does
not depend on `S` (`Subgroup.IsComplement.finprod_eq`, additively
`Subgroup.IsComplement.finsum_eq`). Since right multiplication by `g` permutes the right cosets
(`Subgroup.rightCosetPerm`), this product is invariant under right translation of the transversal
(`Subgroup.IsComplement.finprod_comp_mul_right`, additively
`Subgroup.IsComplement.finsum_comp_mul_right`).
-/

public section

namespace Subgroup.IsComplement

variable {G M : Type*} [Group G] [CommMonoid M] {H : Subgroup G} {S : Set G}

/-- **Products over a right transversal do not depend on the transversal.** For `c : G → M`
invariant under left translation by `H` and right transversals `S`, `T` of `H`,
`∏ᶠ s : S, c s = ∏ᶠ t : T, c t`: both are the product of `c` over the right cosets `H\G`. -/
@[to_additive (dont_translate := G) Subgroup.IsComplement.finsum_eq
/-- **Sums over a right transversal do not depend on the transversal.** For `c : G → M`
invariant under left translation by `H` and right transversals `S`, `T` of `H`,
`∑ᶠ s : S, c s = ∑ᶠ t : T, c t`: both are the sum of `c` over the right cosets `H\G`. -/]
theorem finprod_eq (hS : IsComplement (H : Set G) S) {T : Set G}
    (hT : IsComplement (H : Set G) T) (c : G → M) (hc : ∀ h ∈ H, ∀ x, c (h * x) = c x) :
    ∏ᶠ s : S, c s = ∏ᶠ t : T, c t := by
  -- Match `s ∈ S` with the element of `T` in its right coset.
  let e : S ≃ T := hS.rightQuotientEquiv.symm.trans hT.rightQuotientEquiv
  refine (finprod_congr fun s ↦ ?_).trans (finprod_comp_equiv e (f := fun t : T ↦ c t))
  have hrel : QuotientGroup.rightRel H (e s) s := Quotient.exact' <| by
    rw [Equiv.trans_apply, hT.mk''_rightQuotientEquiv, hS.rightQuotientEquiv_symm_apply]
  rw [QuotientGroup.rightRel_apply] at hrel
  rw [← hc _ hrel (e s), inv_mul_cancel_right]

/-- **Products over a right transversal are invariant under right translation.** For `c : G → M`
invariant under left translation by `H` and a right transversal `S` of `H`,
`∏ᶠ s : S, c (s * g) = ∏ᶠ s : S, c s`: both are the product of `c` over the right cosets `H\G`. -/
@[to_additive (dont_translate := G) Subgroup.IsComplement.finsum_comp_mul_right
/-- **Sums over a right transversal are invariant under right translation.** For `c : G → M`
invariant under left translation by `H` and a right transversal `S` of `H`,
`∑ᶠ s : S, c (s * g) = ∑ᶠ s : S, c s`: both are the sum of `c` over the right cosets `H\G`. -/]
theorem finprod_comp_mul_right (hS : IsComplement (H : Set G) S) (c : G → M)
    (hc : ∀ h ∈ H, ∀ x, c (h * x) = c x) (g : G) :
    ∏ᶠ s : S, c (s * g) = ∏ᶠ s : S, c s := by
  have hlift : ∀ x y, QuotientGroup.rightRel H x y → c x = c y := fun x y hxy ↦ by
    rw [QuotientGroup.rightRel_apply] at hxy
    rw [← hc _ hxy x, inv_mul_cancel_right]
  -- `c` descends to `cbar` on the right cosets.
  let cbar : Quotient (QuotientGroup.rightRel H) → M := Quotient.lift c hlift
  have hcbar (x : G) : cbar (Quotient.mk'' x) = c x := Quotient.lift_mk c hlift x
  calc ∏ᶠ s : S, c (s * g) = ∏ᶠ s : S, cbar (H.rightCosetPerm g (hS.rightQuotientEquiv.symm s)) :=
        finprod_congr fun s ↦ by
          rw [hS.rightQuotientEquiv_symm_apply, Subgroup.rightCosetPerm_mk, hcbar]
    _ = ∏ᶠ q, cbar (H.rightCosetPerm g q) :=
        finprod_comp_equiv (f := cbar ∘ H.rightCosetPerm g) hS.rightQuotientEquiv.symm
    _ = ∏ᶠ q, cbar q := finprod_comp_equiv (f := cbar) (H.rightCosetPerm g)
    _ = ∏ᶠ s : S, cbar (hS.rightQuotientEquiv.symm s) :=
        (finprod_comp_equiv (f := cbar) hS.rightQuotientEquiv.symm).symm
    _ = ∏ᶠ s : S, c s := finprod_congr fun s ↦ by rw [hS.rightQuotientEquiv_symm_apply, hcbar]

end Subgroup.IsComplement
