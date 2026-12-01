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
by `H`, the product `∏ᶠ s : S, c s` is the product of `c` over the right cosets `H\G`
(`Subgroup.IsComplement.finprod_eq_finprod_quotient`, additively
`Subgroup.IsComplement.finsum_eq_finsum_quotient`), so it does not depend on `S`
(`Subgroup.IsComplement.finprod_eq`, additively
`Subgroup.IsComplement.finsum_eq`). Since right multiplication by `g` permutes the right cosets
(`Subgroup.rightCosetPerm`), this product is invariant under right translation of the transversal
(`Subgroup.IsComplement.finprod_comp_mul_right`, additively
`Subgroup.IsComplement.finsum_comp_mul_right`).
-/

public section

namespace Subgroup.IsComplement

variable {G M : Type*} [Group G] [CommMonoid M] {H : Subgroup G} {S : Set G}

/-- A function invariant under left translation by `H` takes the same value at `x` and at the
chosen representative of the right coset `H x`. -/
private theorem apply_out_mk {α : Type*} {c : G → α} (hc : ∀ h ∈ H, ∀ x, c (h * x) = c x)
    (x : G) : c (Quotient.mk'' x : Quotient (QuotientGroup.rightRel H)).out = c x := by
  have hxy : QuotientGroup.rightRel H x (Quotient.mk'' x : Quotient _).out :=
    Quotient.exact' (Quotient.out_eq' _).symm
  rw [QuotientGroup.rightRel_apply] at hxy
  rw [← hc _ hxy x, inv_mul_cancel_right]

/-- **A product over a right transversal is a product over the right cosets.** For `c : G → M`
invariant under left translation by `H` and a right transversal `S` of `H`,
`∏ᶠ s : S, c s` is the product over the right cosets `H\G` of `c` at a representative. -/
@[to_additive (dont_translate := G) Subgroup.IsComplement.finsum_eq_finsum_quotient
/-- **A sum over a right transversal is a sum over the right cosets.** For `c : G → M`
invariant under left translation by `H` and a right transversal `S` of `H`,
`∑ᶠ s : S, c s` is the sum over the right cosets `H\G` of `c` at a representative. -/]
theorem finprod_eq_finprod_quotient (hS : IsComplement (H : Set G) S) (c : G → M)
    (hc : ∀ h ∈ H, ∀ x, c (h * x) = c x) :
    ∏ᶠ s : S, c s = ∏ᶠ q : Quotient (QuotientGroup.rightRel H), c q.out := by
  refine (finprod_congr fun s ↦ ?_).trans
    (finprod_comp_equiv hS.rightQuotientEquiv.symm (f := fun q ↦ c q.out))
  rw [hS.rightQuotientEquiv_symm_apply, apply_out_mk hc]

/-- **Products over a right transversal do not depend on the transversal.** For `c : G → M`
invariant under left translation by `H` and right transversals `S`, `T` of `H`,
`∏ᶠ s : S, c s = ∏ᶠ t : T, c t`: both are the product of `c` over the right cosets `H\G`. -/
@[to_additive (dont_translate := G) Subgroup.IsComplement.finsum_eq
/-- **Sums over a right transversal do not depend on the transversal.** For `c : G → M`
invariant under left translation by `H` and right transversals `S`, `T` of `H`,
`∑ᶠ s : S, c s = ∑ᶠ t : T, c t`: both are the sum of `c` over the right cosets `H\G`. -/]
theorem finprod_eq (hS : IsComplement (H : Set G) S) {T : Set G}
    (hT : IsComplement (H : Set G) T) (c : G → M) (hc : ∀ h ∈ H, ∀ x, c (h * x) = c x) :
    ∏ᶠ s : S, c s = ∏ᶠ t : T, c t :=
  (hS.finprod_eq_finprod_quotient c hc).trans (hT.finprod_eq_finprod_quotient c hc).symm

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
  have hcg : ∀ h ∈ H, ∀ x, c (h * x * g) = c (x * g) := fun h hh x ↦ by rw [mul_assoc, hc h hh]
  -- Right multiplication by `g` permutes the right cosets (`Subgroup.rightCosetPerm`).
  calc ∏ᶠ s : S, c (s * g) = ∏ᶠ q : Quotient (QuotientGroup.rightRel H), c (q.out * g) :=
        hS.finprod_eq_finprod_quotient (fun x ↦ c (x * g)) hcg
    _ = ∏ᶠ q, c (H.rightCosetPerm g q).out := finprod_congr fun q ↦ by
        obtain ⟨x, rfl⟩ := Quotient.mk''_surjective q
        rw [Subgroup.rightCosetPerm_mk, apply_out_mk hc]
        exact apply_out_mk (c := fun y ↦ c (y * g)) hcg x
    _ = ∏ᶠ q : Quotient (QuotientGroup.rightRel H), c q.out :=
        finprod_comp_equiv (H.rightCosetPerm g) (f := fun q ↦ c q.out)
    _ = ∏ᶠ s : S, c s := (hS.finprod_eq_finprod_quotient c hc).symm

end Subgroup.IsComplement
