/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
import Mathlib.GroupTheory.Index
import TauCeti.Analysis.Complex.Circle.Torsion

/-!
# Finiteness of circle-valued character extensions

For a fixed circle-valued character on a subgroup `H`, the extensions trivial on `N` are
finite in number when `H ⊔ N` has finite index. Only the *differences* of the extensions
factor through the quotient by its normal closure, so the original character may have infinite
image, as it does for nonzero archimedean weights of Hecke characters.

## References

* The proof abstracts the division-by-a-fixed-character argument in
  [`New.AutChar.finite_setOf_hasWeight`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/HeckeCharacter/Basic.lean#L708-L724)
  in lsernau/grh-lean (Apache 2.0).
* For the Hecke character background, see A. Raghuram,
  [*Notes on the Arithmetic of Hecke L-Functions*](https://arxiv.org/abs/2207.03399), §4.
-/

public section

/-- A prescribed circle-valued character on `H` has finitely many extensions trivial on `N`
if the coset space of `H ⊔ N` is finite. No continuity assumption is needed for finiteness. -/
theorem MonoidHom.finite_setOf_domRestrict_eq_of_finite_quotient {G : Type*} [Group G]
    {H N : Subgroup G} [Finite (G ⧸ (H ⊔ N))] (χ : H →* Circle) :
    {ψ : G →* Circle | ψ.domRestrict H = χ ∧ N ≤ ψ.ker}.Finite := by
  classical
  set S := {ψ : G →* Circle | ψ.domRestrict H = χ ∧ N ≤ ψ.ker}
  by_cases he : S.Nonempty
  · obtain ⟨φ, hφ⟩ := he
    let K := Subgroup.normalClosure (↑(H ⊔ N) : Set G)
    have hK : H ⊔ N ≤ K := Subgroup.le_normalClosure
    let D := domRestrictHom K Circle
    have : (H ⊔ N).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have : K.FiniteIndex := Subgroup.finiteIndex_of_le hK
    have hdiff (ψ : S) : K ≤ (ψ.val / φ).ker := by
      have hle : H ⊔ N ≤ (ψ.val / φ).ker := by
        refine sup_le ?_ ?_
        · intro x hx
          rw [mem_ker, div_apply, div_eq_one]
          simpa only [domRestrict_apply] using
            DFunLike.congr_fun (ψ.property.1.trans hφ.1.symm) (⟨x, hx⟩ : H)
        · intro x hx
          rw [mem_ker, div_apply, div_eq_one]
          exact (mem_ker.mp (ψ.property.2 hx)).trans (mem_ker.mp (hφ.2 hx)).symm
      exact Subgroup.normalClosure_le_normal hle
    let f : S → D.ker := fun ψ ↦
      ⟨ψ.val / φ, domRestrict_eq_one_iff.mpr fun _ hx ↦ mem_ker.mp (hdiff ψ hx)⟩
    let : Finite D.ker := Finite.of_equiv _ (domRestrictHomKerEquiv Circle K).symm.toEquiv
    exact Set.finite_coe_iff.mp <| Finite.of_injective f fun ψ ψ' hh ↦
      Subtype.ext (div_left_inj.mp (congrArg Subtype.val hh))
  · rw [Set.not_nonempty_iff_eq_empty.mp he]
    exact Set.finite_empty
