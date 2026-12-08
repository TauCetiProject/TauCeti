/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Analysis.Complex.Circle.Torsion
import TauCeti.GroupTheory.QuotientGroup.CharacterExtension

/-!
# Existence and finiteness of circle-valued character extensions

A circle-valued character on a subgroup `H` of a commutative group that is trivial on `H ⊓ N`
extends to a character trivial on the subgroup `N`, because the circle is a divisible group.

For a fixed circle-valued character on a subgroup `H`, there are finitely many extensions
trivial on `N` when the quotient by the normal closure of `H ⊔ N` is finite. For example,
this holds if `H ⊔ N` has finite index. The *ratios* of the extensions factor through that
quotient even when the original character has infinite image, as it does for nonzero
archimedean weights of Hecke characters.

## References

* The existence statement follows `New.exists_monoidHom_extend` in
  `src/Lib/General/Groups/ProfiniteCharacters.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0); the
  proof here applies Baer's criterion for the divisible group `Circle` directly.

* The proof abstracts the division-by-a-fixed-character argument in
  [`New.AutChar.finite_setOf_hasWeight`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/HeckeCharacter/Basic.lean#L708-L724)
  in lsernau/grh-lean (Apache 2.0).
* For the Hecke character background, see A. Raghuram,
  [*Notes on the Arithmetic of Hecke L-Functions*](https://arxiv.org/abs/2207.03399), §4.
-/

public section

/-- **Extension of circle-valued characters.** Let `H` and `N` be subgroups of a commutative group
`G`. A circle-valued character `χ` of `H` that is trivial on `H ⊓ N` is the restriction of a
character of `G` trivial on `N`. -/
theorem MonoidHom.exists_domRestrict_eq_and_le_ker {G : Type*} [CommGroup G]
    {H N : Subgroup G} (χ : H →* Circle) (hχ : ∀ x : H, (x : G) ∈ N → χ x = 1) :
    ∃ ψ : G →* Circle, ψ.domRestrict H = χ ∧ N ≤ ψ.ker := by
  -- `χ` factors through the image `H ⧸ (H ⊓ N)` of `H` in `G ⧸ N`, and the circle is divisible.
  let f : H →* G ⧸ N := (QuotientGroup.mk' N).comp H.subtype
  have hker : f.ker ≤ χ.ker := fun x hx ↦
    hχ x ((QuotientGroup.eq_one_iff (x : G)).mp hx)
  let χ' : H ⧸ f.ker →* Circle := QuotientGroup.lift _ χ hker
  let : DivisibleBy (Additive Circle) ℤ :=
    Circle.exp_surjective.divisibleBy Circle.expHom fun x n ↦ by simp
  obtain ⟨φ, hφ⟩ := (Module.Baer.of_divisible (Additive Circle)).extension_property_addMonoidHom
    (QuotientGroup.kerLift f).toAdditive (QuotientGroup.kerLift_injective f) χ'.toAdditive
  refine ⟨(MonoidHom.toAdditive.symm φ).comp (QuotientGroup.mk' N), MonoidHom.ext fun x ↦ ?_,
    fun x hx ↦ ?_⟩
  · exact DFunLike.congr_fun hφ (Additive.ofMul (x : H ⧸ f.ker))
  · simp [(QuotientGroup.eq_one_iff x).mpr hx]

/-- A prescribed circle-valued character on `H` has finitely many extensions trivial on `N`
if the quotient by the normal closure of `H ⊔ N` is finite. No continuity is required. -/
theorem MonoidHom.finite_setOf_domRestrict_eq_of_finite_quotient {G : Type*} [Group G]
    {H N : Subgroup G} [Finite (G ⧸ Subgroup.normalClosure (↑(H ⊔ N) : Set G))]
    (χ : H →* Circle) : {ψ : G →* Circle | ψ.domRestrict H = χ ∧ N ≤ ψ.ker}.Finite :=
  MonoidHom.finite_setOf_domRestrict_eq_of_finite_quotient_hom χ
