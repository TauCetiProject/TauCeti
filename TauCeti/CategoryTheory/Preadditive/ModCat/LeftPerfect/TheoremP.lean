/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.LeftPerfect.DescendingChain
public import TauCeti.CategoryTheory.Preadditive.ModCat.LeftPerfect.FlatDimension
public import TauCeti.CategoryTheory.Preadditive.ModCat.LeftPerfect.ProjectiveCover

import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.ProjectiveCover
import TauCeti.CategoryTheory.Preadditive.ModCat.LeftPerfect.MaximalSubobject
import TauCeti.CategoryTheory.Preadditive.ModCat.LeftPerfect.RightSocle
import TauCeti.CategoryTheory.Preadditive.ModCat.LeftPerfect.Semilocal

/-!
# Bass's Theorem P for preadditive categories

Let `C` be an essentially small preadditive category, with radical `J(C)`, and consider the left
modules `ModCat.{v} C`, the contravariant additive functors to abelian groups. This file proves that
the following conditions are equivalent (`TauCeti.isLeftPerfectCategory_tfae`):

1. `C` is left perfect: every endomorphism ring is semilocal and `J(C)` is T-nilpotent, so that
   `C ⧸ J(C)` is a semisimple category;
2. every module has a projective cover;
3. every semisimple module has a projective cover;
4. `C` is semilocal and every nonzero module has a maximal subobject;
5. every flat module is projective;
6. every `ℵ₁`-presentable flat module is projective;
7. for every object `X`, the principal right ideals at `X` satisfy the descending chain condition;
8. every sequence `c₀ ⟶ c₁ ⟶ ⋯` of arrows of `C` eventually factors from its initial stage: for
   some `n`, the composite `c₀ ⟶ cₙ` factors through `c₀ ⟶ cₘ` for every `m ≥ n`;
9. no endomorphism ring has an infinite family of nonzero orthogonal idempotents, and every
   nonzero right module `N : ModCat.{v} Cᵒᵖ` has a simple subobject;
10. every module has equal flat and projective dimensions;
11. for every `n : ℕ`, small filtered colimits of modules of projective dimension `≤ n` have
    projective dimension `≤ n`;
12. small filtered colimits of projective modules are projective.

For the one-object category `SingleObj Aᵐᵒᵖ` of a ring `A`, whose modules are the left
`A`-modules, these conditions specialize to those of Bass's Theorem P for `A`.

The individual implications are proved in the neighbouring files: 1 ⇒ 2 constructs projective
covers (`TauCeti.IsLeftPerfectCategory.hasProjectiveCover`); 3 ⇒ 1 recovers left perfectness
from covers of semisimple modules
(`TauCeti.IsLeftPerfectCategory.of_forall_isSemisimple_hasProjectiveCover`); 1 ⇔ 4 concerns
maximal subobjects (`TauCeti.IsLeftPerfectCategory.exists_isCoatom`,
`TauCeti.IsLeftPerfectCategory.of_forall_exists_isCoatom`); 2 ⇒ 5 holds because a flat module
with a projective cover is projective (`TauCeti.ModCat.Flat.projective_of_isEssentialEpi`); 6 ⇒ 7
applies 6 to Bass modules (`TauCeti.ModCat.wellFoundedLT_principalAt_of_flat_projective`); 7 ⇒ 8
takes the initial stage of factorizability
(`TauCeti.RightMorphismIdeal.wellFoundedLT_principalAt_iff`); 8 ⇒ 7 is
`TauCeti.RightMorphismIdeal.wellFoundedLT_principalAt_of_forall_exists_comp_eq`; and
5 ⇔ 10 ⇔ 11 ⇔ 12 is `TauCeti.ModCat.flat_projective_tfae`. This file adds 7 ⇒ 9 and 9 ⇒ 1
(`TauCeti.IsLeftPerfectCategory.of_forall_exists_simple`), which combines T-nilpotence of `J(C)`
(`TauCeti.isTNilpotent_jacobsonRadicalIdeal_of_forall_exists_simple`) with semilocality
(`TauCeti.isSemilocalCategory_of_forall_exists_simple`).

## Main results

* `TauCeti.IsLeftPerfectCategory.of_forall_exists_simple`: a category in which no endomorphism ring
  has an infinite family of nonzero orthogonal idempotents and every nonzero right module has a
  simple subobject is left perfect.
* `TauCeti.isLeftPerfectCategory_tfae`: the twelve conditions above are equivalent.

## References

* D. Simson, *On pure global dimension of locally finitely presented Grothendieck categories*,
  Fund. Math. 96 (1977), 91–116, Theorem 5.4, p. 108, for covariant functors, applied here to
  `Cᵒᵖ`.
* H. Bass, *Finitistic dimension and a homological generalization of semi-primary rings*,
  Trans. Amer. Math. Soc. 95 (1960), 466–488, Theorem P, pp. 467–468.
* F. W. Anderson, K. R. Fuller, *Rings and Categories of Modules*, 2nd ed., GTM 13, Springer
  (1992), Theorem 28.4, pp. 315–317.
-/

public section

open CategoryTheory Limits

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- **Left perfectness from simple subobjects of right modules.** If no endomorphism ring of `C`
has an infinite family of nonzero orthogonal idempotents and every nonzero right module
`N : ModCat.{v} Cᵒᵖ` has a simple subobject, then `C` is left perfect. -/
theorem IsLeftPerfectCategory.of_forall_exists_simple
    (hfin : ∀ (X : C) (e : ℕ → End X), OrthogonalIdempotents e → ∃ n, e n = 0)
    (h : ∀ N : ModCat.{v} Cᵒᵖ, ¬ IsZero N → ∃ S : Subobject N, Simple (S : ModCat.{v} Cᵒᵖ)) :
    IsLeftPerfectCategory C :=
  have hJ := isTNilpotent_jacobsonRadicalIdeal_of_forall_exists_simple h
  -- T-nilpotence of `J(C)` makes the radicals of the endomorphism rings nil.
  have : IsSemilocalCategory C := isSemilocalCategory_of_forall_exists_simple
    (fun _ _ ha ↦ hJ.isNilpotent <| by
      rw [MorphismIdeal.toLeftMorphismIdeal_hom, jacobsonRadicalIdeal_hom]
      exact mem_jacobsonRadical_self_iff_mem_jacobson.mpr ha) hfin h
  ⟨hJ⟩

variable (C) [EssentiallySmall.{v} C]

attribute [local instance] fact_isRegular_aleph_one in
/-- **Bass's Theorem P for preadditive categories.** For an essentially small preadditive category
`C` and modules in `ModCat.{v} C`, the following are equivalent: `C` is left perfect; every module
has a projective cover; every semisimple module has a projective cover; `C` is semilocal and every
nonzero module has a maximal subobject; every flat module is projective; every `ℵ₁`-presentable
flat module is projective; principal right ideals satisfy the descending chain condition at every
object; every sequence of arrows of `C` eventually factors from its initial stage; no
endomorphism ring has an infinite
family of nonzero orthogonal idempotents and every nonzero right module has a simple subobject;
flat and projective dimensions agree; small filtered colimits preserve projective dimension `≤ n`
for every `n`; and small filtered colimits of projective modules are projective. -/
theorem isLeftPerfectCategory_tfae :
    List.TFAE
      [IsLeftPerfectCategory C,
        ∀ M : ModCat.{v} C, HasProjectiveCover M,
        ∀ M : ModCat.{v} C, M.IsSemisimple → HasProjectiveCover M,
        IsSemilocalCategory C ∧ ∀ M : ModCat.{v} C, ¬ IsZero M → ∃ N : Subobject M, IsCoatom N,
        ∀ M : ModCat.{v} C, M.Flat → Projective M,
        ∀ M : ModCat.{v} C, M.Flat → IsCardinalPresentable M (Cardinal.aleph.{v} 1) →
          Projective M,
        ∀ X : C, WellFoundedLT {I : RightMorphismIdeal C // I.IsPrincipalAt X},
        ∀ (c : ℕ → C) (f : ∀ i, c i ⟶ c (i + 1)), ∃ n : ℕ, ∀ m : ℕ, n ≤ m →
          ∃ t : (Functor.ofSequence f).obj m ⟶ (Functor.ofSequence f).obj n,
            (Functor.ofSequence f).map (homOfLE (Nat.zero_le m)) ≫ t =
              (Functor.ofSequence f).map (homOfLE (Nat.zero_le n)),
        (∀ (X : C) (e : ℕ → End X), OrthogonalIdempotents e → ∃ n, e n = 0) ∧
          ∀ N : ModCat.{v} Cᵒᵖ, ¬ IsZero N → ∃ S : Subobject N, Simple (S : ModCat.{v} Cᵒᵖ),
        ∀ M : ModCat.{v} C, M.flatDimension = projectiveDimension M,
        ∀ (n : ℕ) (J : Type v) [SmallCategory J] [IsFiltered J] (D : J ⥤ ModCat.{v} C),
          (∀ j, HasProjectiveDimensionLE (D.obj j) n) → HasProjectiveDimensionLE (colimit D) n,
        ∀ (J : Type v) [SmallCategory J] [IsFiltered J] (D : J ⥤ ModCat.{v} C),
          (∀ j, Projective (D.obj j)) → Projective (colimit D)] := by
  tfae_have 1 → 2 := fun _ M ↦ IsLeftPerfectCategory.hasProjectiveCover M
  tfae_have 2 → 3 := fun h M _ ↦ h M
  tfae_have 3 → 1 := IsLeftPerfectCategory.of_forall_isSemisimple_hasProjectiveCover
  tfae_have 1 → 4 := fun _ ↦ ⟨inferInstance, fun _ hM ↦ IsLeftPerfectCategory.exists_isCoatom hM⟩
  tfae_have 4 → 1 := fun ⟨_, h⟩ ↦ IsLeftPerfectCategory.of_forall_exists_isCoatom h
  tfae_have 2 → 5 := fun h M (_ : M.Flat) ↦ by
    obtain ⟨P, q, _, hq⟩ := (hasProjectiveCover_iff M).1 (h M)
    exact ModCat.Flat.projective_of_isEssentialEpi hq
  tfae_have 5 → 6 := fun h M hM _ ↦ h M hM
  tfae_have 6 → 7 := ModCat.wellFoundedLT_principalAt_of_flat_projective
  tfae_have 7 → 8 := fun h c f ↦
    -- Factorizability from the initial stage `c₀`.
    have ⟨n, _, hn⟩ := Functor.isFactorizable_iff.1
      (RightMorphismIdeal.wellFoundedLT_principalAt_iff.1 h c f) 0
    ⟨n, hn⟩
  tfae_have 8 → 7 := RightMorphismIdeal.wellFoundedLT_principalAt_of_forall_exists_comp_eq
  tfae_have 7 → 9 := fun h ↦ by
    refine ⟨fun X e he ↦ ?_, ModCat.exists_simple_subobject_of_wellFoundedLT_principalAt h⟩
    -- A family of nonzero orthogonal idempotents of `End X` is finite, and `ℕ` is not.
    by_contra hne
    have := h X
    have := he.finite_of_wellFoundedLT_principalAt (not_exists.1 hne)
    exact not_finite ℕ
  tfae_have 9 → 1 := fun ⟨hfin, h⟩ ↦ IsLeftPerfectCategory.of_forall_exists_simple hfin h
  tfae_have 5 ↔ 10 := (ModCat.flat_projective_tfae (C := C)).out 1 2
  tfae_have 5 ↔ 11 := (ModCat.flat_projective_tfae (C := C)).out 1 3
  tfae_have 5 ↔ 12 := (ModCat.flat_projective_tfae (C := C)).out 1 4
  tfae_finish

end TauCeti
