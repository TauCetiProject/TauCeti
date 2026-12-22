/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic
import TauCeti.GroupTheory.Coset.Fiber

/-!
# Finiteness of character extensions through a quotient

The ratio of two homomorphisms to a commutative group which agree on `H` and kill `N`
factors through the quotient by the normal closure of `H ⊔ N`. Thus finiteness of the
homomorphisms out of that quotient bounds the number of extensions, without requiring the
quotient itself to be finite.

This abstracts the division-by-a-fixed-character argument in
[`New.AutChar.finite_setOf_hasWeight`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/HeckeCharacter/Basic.lean#L708-L724)
in lsernau/grh-lean (Apache 2.0).
-/

public section

namespace MonoidHom

/-- A character on `H` has finitely many extensions trivial on `N` if there are finitely many
characters on the quotient by the normal closure of `H ⊔ N`. -/
theorem finite_setOf_domRestrict_eq_of_finite_quotient_hom {G A : Type*} [Group G] [CommGroup A]
    {H N : Subgroup G} [Finite ((G ⧸ Subgroup.normalClosure (↑(H ⊔ N) : Set G)) →* A)]
    (χ : H →* A) : {ψ : G →* A | ψ.domRestrict H = χ ∧ N ≤ ψ.ker}.Finite := by
  set S := {ψ : G →* A | ψ.domRestrict H = χ ∧ N ≤ ψ.ker}
  by_cases he : S.Nonempty
  · obtain ⟨φ, hφ⟩ := he
    let K := Subgroup.normalClosure (↑(H ⊔ N) : Set G)
    let D := domRestrictHom K A
    have : Finite D.ker := Finite.of_equiv _ (domRestrictHomKerEquiv A K).symm.toEquiv
    have hf : {ψ : G →* A | D ψ = D φ}.Finite := Set.finite_coe_iff.mp (D.finite_fiber (D φ))
    refine hf.subset fun ψ hψ ↦ ?_
    have hle : H ⊔ N ≤ (ψ / φ).ker := by
      refine sup_le ?_ ?_
      · intro x hx
        rw [mem_ker, div_apply, div_eq_one]
        simpa only [domRestrict_apply] using
          DFunLike.congr_fun (hψ.1.trans hφ.1.symm) (⟨x, hx⟩ : H)
      · intro x hx
        rw [mem_ker, div_apply, div_eq_one, mem_ker.mp (hψ.2 hx), mem_ker.mp (hφ.2 hx)]
    have hdiff : K ≤ (ψ / φ).ker := Subgroup.normalClosure_le_normal hle
    exact ext fun x ↦ by
      simpa only [D, domRestrictHom_apply, domRestrict_apply, div_apply, div_eq_one] using
        mem_ker.mp (hdiff x.property)
  · rw [Set.not_nonempty_iff_eq_empty.mp he]
    exact Set.finite_empty

end MonoidHom
