/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import TauCeti.Algebra.Module.ProjectiveCover.ModuleCat
public import TauCeti.CategoryTheory.Preadditive.ModCat.LeftPerfect.DescendingChain
public import TauCeti.CategoryTheory.Preadditive.ModCat.LeftPerfect.TheoremP
public import TauCeti.RingTheory.Flat.Balanced.Basic

import TauCeti.Algebra.Category.ModuleCat.Equivalence
import TauCeti.Algebra.Homology.Ext.Equivalence
import TauCeti.CategoryTheory.ObjectProperty.ColimitsOfShape
import TauCeti.RingTheory.Flat.Balanced.SingleObj
import TauCeti.RingTheory.Idempotents.Primitive.Decomposition

/-!
# Bass's Theorem P for rings

A ring `A` is left perfect (`TauCeti.IsLeftPerfectRing A`) when it is semilocal and its Jacobson
radical is left T-nilpotent. Bass's Theorem P characterizes these rings homologically. This file
deduces it from the theorem for preadditive categories (`TauCeti.isLeftPerfectCategory_tfae`),
applied to the one-object category `SingleObj Aᵐᵒᵖ`, whose modules are the left `A`-modules
(`TauCeti.moduleCatEquivModCat`) and whose right modules are the right `A`-modules
(`TauCeti.moduleCatMulOppositeEquivModCatOp`).

For a ring `A` and left modules in the universe of `A`, the following are equivalent
(`TauCeti.isLeftPerfectRing_tfae`):

1. `A` is left perfect;
2. every left module `M` has a projective cover, written as a submodule `P` of the free module
   `M →₀ A` on which the canonical surjection `M →₀ A → M` restricts to a projective cover;
3. every semisimple left module has a projective cover;
4. `A` is semilocal and every nonzero left module has a maximal submodule;
5. every flat left module (`TauCeti.Module.BalancedFlat`) is projective;
6. every flat left module that is `ℵ₁`-presentable in `ModuleCat` is projective;
7. the principal right ideals of `A` satisfy the descending chain condition;
8. for every sequence `a₀, a₁, …` in `A`, the chain of principal right ideals
   `a₀ ⋯ aₙ₋₁ A` is eventually constant;
9. `A` has no infinite family of nonzero orthogonal idempotents, and every nonzero right
   `A`-module has a nonzero socle;
10. for every `n : ℕ`, small filtered colimits of left modules of projective dimension `≤ n` have
    projective dimension `≤ n`;
11. small filtered colimits of projective left modules are projective.

The categorical theorem also characterizes left perfectness by equality of flat and projective
dimensions; its ring form needs flat dimension of modules over a ring, which is not stated here.

The modules are taken in the universe of `A` because the categorical theorem concerns modules over
`SingleObj Aᵐᵒᵖ` with values in the universe of its morphisms. The implication from 1 to 2 holds
for left modules in any universe (`TauCeti.IsLeftPerfectRing.exists_isProjectiveCover`).

Each condition is translated across the equivalence `ModuleCat A ≌ ModCat (SingleObj Aᵐᵒᵖ)`:
projective covers by `CategoryTheory.Functor.hasProjectiveCover_obj_iff` and
`TauCeti.hasProjectiveCover_iff_exists_isProjectiveCover`, subobjects by
`CategoryTheory.Equivalence.submoduleOrderIsoSubobject` and
`CategoryTheory.Equivalence.subobjectOrderIsoSubmodule`, nonzero modules by
`OrderIso.nontrivial_iff_not_isZero`, flatness by `TauCeti.Module.balancedFlat_iff_flat_singleObj`
and `TauCeti.ModCat.balancedFlat_moduleCatEquivModCat_inverse_obj_iff`, projectivity by
`TauCeti.Module.projective_iff_projective_singleObj` and
`TauCeti.ModCat.projective_moduleCatEquivModCat_inverse_obj_iff`, principal right ideals by
`TauCeti.RightMorphismIdeal.wellFoundedLT_principal_singleObj_iff`, composites of sequences by
`CategoryTheory.SingleObj.unop_ofSequence_map_homOfLE_zero`, socles by
`TauCeti.socle_ne_bot_iff_exists_simple_subobject` and
`TauCeti.socle_inverse_obj_ne_bot_iff_exists_simple_subobject`, closure under filtered colimits by
`CategoryTheory.Equivalence.forall_prop_colimit_iff`, and projective dimension by
`CategoryTheory.Equivalence.hasProjectiveDimensionLT_functor_obj_iff`.

## Main results

* `TauCeti.isLeftPerfectRing_tfae`: Bass's Theorem P, the eleven conditions above are equivalent.

## References

* H. Bass, *Finitistic dimension and a homological generalization of semi-primary rings*,
  Trans. Amer. Math. Soc. 95 (1960), 466–488, Theorem P, pp. 467–468.
* F. W. Anderson, K. R. Fuller, *Rings and Categories of Modules*, 2nd ed., GTM 13, Springer
  (1992), Theorem 28.4, pp. 315–316, for the conditions on maximal submodules and flat modules.
* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., GTM 131, Springer (2001),
  Proposition (24.12), pp. 362–363, and Theorem (24.25), p. 369, stated there for right modules
  and applied here to `Aᵐᵒᵖ`.
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti

variable (A : Type u) [Ring A]

/-! ### The conditions of Theorem P, translated one at a time -/

/-- Projective covers of all modules. -/
private theorem forall_hasProjectiveCover_iff :
    (∀ F : ModCat.{u} (SingleObj Aᵐᵒᵖ), HasProjectiveCover F) ↔
      ∀ (M : Type u) [AddCommGroup M] [Module A M], ∃ P : Submodule A (M →₀ A),
        IsProjectiveCover (Finsupp.linearCombination A id ∘ₗ P.subtype) := by
  let E := moduleCatEquivModCat.{u} A
  refine ⟨fun h M _ _ ↦ ?_, fun h F ↦ ?_⟩
  · exact (hasProjectiveCover_iff_exists_isProjectiveCover (ModuleCat.of A M)).1
      ((E.functor.hasProjectiveCover_obj_iff _).1 (h _))
  · exact (E.inverse.hasProjectiveCover_obj_iff F).1
      ((hasProjectiveCover_iff_exists_isProjectiveCover _).2 (h _))

/-- Projective covers of semisimple modules. -/
private theorem forall_isSemisimple_hasProjectiveCover_iff :
    (∀ F : ModCat.{u} (SingleObj Aᵐᵒᵖ), F.IsSemisimple → HasProjectiveCover F) ↔
      ∀ (M : Type u) [AddCommGroup M] [Module A M], IsSemisimpleModule A M →
        ∃ P : Submodule A (M →₀ A),
          IsProjectiveCover (Finsupp.linearCombination A id ∘ₗ P.subtype) := by
  let E := moduleCatEquivModCat.{u} A
  refine ⟨fun h M _ _ hM ↦ ?_, fun h F hF ↦ ?_⟩
  · refine (hasProjectiveCover_iff_exists_isProjectiveCover (ModuleCat.of A M)).1
      ((E.functor.hasProjectiveCover_obj_iff _).1 (h _ ?_))
    exact (E.submoduleOrderIsoSubobject (ModuleCat.of A M)).complementedLattice_iff.1
      ((isSemisimpleModule_iff A M).1 hM)
  · refine (E.inverse.hasProjectiveCover_obj_iff F).1
      ((hasProjectiveCover_iff_exists_isProjectiveCover _).2 (h _ ?_))
    exact (isSemisimpleModule_iff A _).2
      ((E.subobjectOrderIsoSubmodule F).complementedLattice_iff.1 hF)

/-- Semilocality and maximal subobjects of nonzero modules. -/
private theorem isSemilocal_and_forall_exists_isCoatom_iff :
    (IsSemilocalCategory (SingleObj Aᵐᵒᵖ) ∧
        ∀ F : ModCat.{u} (SingleObj Aᵐᵒᵖ), ¬ IsZero F → ∃ N : Subobject F, IsCoatom N) ↔
      IsSemilocalRing A ∧ ∀ (M : Type u) [AddCommGroup M] [Module A M], Nontrivial M →
        ∃ N : Submodule A M, IsCoatom N := by
  let E := moduleCatEquivModCat.{u} A
  refine and_congr ((isSemilocalCategory_singleObj_iff Aᵐᵒᵖ).trans
    (isSemilocalRing_mulOpposite_iff A)) ⟨fun h M _ _ hM ↦ ?_, fun h F hF ↦ ?_⟩
  · let φ := (E.submoduleOrderIsoSubobject (ModuleCat.of A M)).symm
    obtain ⟨N, hN⟩ := h _ (φ.nontrivial_iff_not_isZero.1 hM)
    exact ⟨φ N, (φ.isCoatom_iff N).2 hN⟩
  · let φ := E.subobjectOrderIsoSubmodule F
    obtain ⟨N, hN⟩ := h _ (φ.nontrivial_iff_not_isZero.2 hF)
    exact ⟨φ.symm N, (φ.symm.isCoatom_iff N).2 hN⟩

/-- Projectivity of flat modules. -/
private theorem forall_flat_projective_iff :
    (∀ F : ModCat.{u} (SingleObj Aᵐᵒᵖ), F.Flat → Projective F) ↔
      ∀ (M : Type u) [AddCommGroup M] [Module A M], Module.BalancedFlat A M →
        Module.Projective A M :=
  ⟨fun h _ _ _ hM ↦ Module.projective_iff_projective_singleObj.2
      (h _ (Module.balancedFlat_iff_flat_singleObj.1 hM)),
    fun h F hF ↦ (ModCat.projective_moduleCatEquivModCat_inverse_obj_iff F).1
      (h _ ((ModCat.balancedFlat_moduleCatEquivModCat_inverse_obj_iff F).2 hF))⟩

attribute [local instance] fact_isRegular_aleph_one in
/-- Projectivity of `ℵ₁`-presentable flat modules. -/
private theorem forall_flat_isCardinalPresentable_projective_iff :
    (∀ F : ModCat.{u} (SingleObj Aᵐᵒᵖ), F.Flat →
        IsCardinalPresentable F (Cardinal.aleph.{u} 1) → Projective F) ↔
      ∀ (M : Type u) [AddCommGroup M] [Module A M], Module.BalancedFlat A M →
        IsCardinalPresentable (ModuleCat.of A M) (Cardinal.aleph.{u} 1) →
          Module.Projective A M := by
  let E := moduleCatEquivModCat.{u} A
  refine ⟨fun h _ _ _ hM hp ↦ ?_, fun h F hF hp ↦ ?_⟩
  · exact Module.projective_iff_projective_singleObj.2
      (h _ (Module.balancedFlat_iff_flat_singleObj.1 hM)
        ((isCardinalPresentable_iff_of_isEquivalence _ _ E.functor).2 hp))
  · exact (ModCat.projective_moduleCatEquivModCat_inverse_obj_iff F).1
      (h _ ((ModCat.balancedFlat_moduleCatEquivModCat_inverse_obj_iff F).2 hF)
        ((isCardinalPresentable_iff_of_isEquivalence _ _ E.inverse).2 hp))

/-- The descending chain condition on principal right ideals. -/
private theorem forall_wellFoundedLT_principalAt_iff :
    (∀ X : SingleObj Aᵐᵒᵖ,
        WellFoundedLT {I : RightMorphismIdeal (SingleObj Aᵐᵒᵖ) // I.IsPrincipalAt X}) ↔
      WellFoundedLT {I : Submodule Aᵐᵒᵖ A // I.IsPrincipal} :=
  ⟨fun h ↦ (RightMorphismIdeal.wellFoundedLT_principal_singleObj_iff A).2 (h _),
    fun h ⟨⟩ ↦ (RightMorphismIdeal.wellFoundedLT_principal_singleObj_iff A).1 h⟩

/-- Sequences of arrows eventually factor from their initial stage. -/
private theorem forall_exists_comp_eq_iff :
    (∀ (c : ℕ → SingleObj Aᵐᵒᵖ) (f : ∀ i, c i ⟶ c (i + 1)), ∃ n : ℕ, ∀ m : ℕ, n ≤ m →
        ∃ t : (Functor.ofSequence f).obj m ⟶ (Functor.ofSequence f).obj n,
          (Functor.ofSequence f).map (homOfLE (Nat.zero_le m)) ≫ t =
            (Functor.ofSequence f).map (homOfLE (Nat.zero_le n))) ↔
      ∀ a : ℕ → A, ∃ n : ℕ, ∀ m : ℕ, n ≤ m → ∃ t : A,
        ((List.range m).map a).prod * t = ((List.range n).map a).prod := by
  -- Composition in `SingleObj Aᵐᵒᵖ` is multiplication in `A` in the written order.
  have key {c : ℕ → SingleObj Aᵐᵒᵖ} (f : ∀ i, c i ⟶ c (i + 1)) (m n : ℕ)
      (t : (Functor.ofSequence f).obj m ⟶ (Functor.ofSequence f).obj n) :
      MulOpposite.unop ((Functor.ofSequence f).map (homOfLE (Nat.zero_le m)) ≫ t) =
        ((List.range m).map fun i ↦ MulOpposite.unop (f i)).prod * MulOpposite.unop t := by
    rw [SingleObj.comp_as_mul, MulOpposite.unop_mul, SingleObj.unop_ofSequence_map_homOfLE_zero]
  refine ⟨fun h a ↦ ?_, fun h c f ↦ ?_⟩
  · obtain ⟨n, hn⟩ := h (fun _ ↦ SingleObj.star _) fun i ↦ MulOpposite.op (a i)
    refine ⟨n, fun m hm ↦ ?_⟩
    obtain ⟨t, ht⟩ := hn m hm
    refine ⟨MulOpposite.unop t, ?_⟩
    simpa [key, SingleObj.unop_ofSequence_map_homOfLE_zero] using congrArg MulOpposite.unop ht
  · obtain ⟨n, hn⟩ := h fun i ↦ MulOpposite.unop (f i)
    refine ⟨n, fun m hm ↦ ?_⟩
    obtain ⟨t, ht⟩ := hn m hm
    refine ⟨MulOpposite.op t, MulOpposite.unop_injective ?_⟩
    rw [key, SingleObj.unop_ofSequence_map_homOfLE_zero]
    exact ht

/-- Finiteness of orthogonal idempotents and simple subobjects of nonzero right modules. -/
private theorem orthogonalIdempotents_and_socle_iff :
    ((∀ (X : SingleObj Aᵐᵒᵖ) (e : ℕ → End X), OrthogonalIdempotents e → ∃ n, e n = 0) ∧
        ∀ N : ModCat.{u} (SingleObj Aᵐᵒᵖ)ᵒᵖ, ¬ IsZero N →
          ∃ S : Subobject N, Simple (S : ModCat.{u} (SingleObj Aᵐᵒᵖ)ᵒᵖ)) ↔
      (∀ e : ℕ → A, OrthogonalIdempotents e → ∃ n, e n = 0) ∧
        ∀ (N : Type u) [AddCommGroup N] [Module Aᵐᵒᵖ N], Nontrivial N → socle Aᵐᵒᵖ N ≠ ⊥ := by
  let T := SingleObj.toEndRingEquiv Aᵐᵒᵖ
  let E := moduleCatMulOppositeEquivModCatOp.{u} A
  refine and_congr ⟨fun h e he ↦ ?_, fun h ⟨⟩ e he ↦ ?_⟩ ⟨fun h N _ _ hN ↦ ?_, fun h F hF ↦ ?_⟩
  · obtain ⟨n, hn⟩ := h _ _ (he.op.map T.toRingHom)
    exact ⟨n, by simpa using hn⟩
  · -- Transport the family to `A` through `Aᵐᵒᵖ` and `Aᵐᵒᵖᵐᵒᵖ ≃+* A`.
    obtain ⟨n, hn⟩ := h _ ((he.map T.symm.toRingHom).op.map (RingEquiv.opOp A).symm.toRingHom)
    exact ⟨n, by simpa using hn⟩
  · exact (socle_ne_bot_iff_exists_simple_subobject N).2 (h _
      ((E.submoduleOrderIsoSubobject (ModuleCat.of Aᵐᵒᵖ N)).symm.nontrivial_iff_not_isZero.1 hN))
  · exact (socle_inverse_obj_ne_bot_iff_exists_simple_subobject F).1
      (h _ ((E.subobjectOrderIsoSubmodule F).nontrivial_iff_not_isZero.2 hF))

/-- Closure of projective dimension `≤ n` under small filtered colimits. -/
private theorem forall_hasProjectiveDimensionLE_colimit_iff (n : ℕ) :
    (∀ (J : Type u) [SmallCategory J] [IsFiltered J] (D : J ⥤ ModCat.{u} (SingleObj Aᵐᵒᵖ)),
        (∀ j, HasProjectiveDimensionLE (D.obj j) n) → HasProjectiveDimensionLE (colimit D) n) ↔
      ∀ (J : Type u) [SmallCategory J] [IsFiltered J] (D : J ⥤ ModuleCat.{u} A),
        (∀ j, HasProjectiveDimensionLE (D.obj j) n) → HasProjectiveDimensionLE (colimit D) n :=
  have : ObjectProperty.IsClosedUnderIsomorphisms
      fun F : ModCat.{u} (SingleObj Aᵐᵒᵖ) ↦ HasProjectiveDimensionLT F (n + 1) :=
    ⟨fun i (_ : HasProjectiveDimensionLT _ (n + 1)) ↦ hasProjectiveDimensionLT_of_iso i _⟩
  forall_congr' fun J ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    ((moduleCatEquivModCat.{u} A).forall_prop_colimit_iff J
      (Q := fun F ↦ HasProjectiveDimensionLT F (n + 1))
      fun X ↦ (moduleCatEquivModCat.{u} A).hasProjectiveDimensionLT_functor_obj_iff X (n + 1)).symm

/-- Projectivity of small filtered colimits of projective modules. -/
private theorem forall_projective_colimit_iff :
    (∀ (J : Type u) [SmallCategory J] [IsFiltered J] (D : J ⥤ ModCat.{u} (SingleObj Aᵐᵒᵖ)),
        (∀ j, Projective (D.obj j)) → Projective (colimit D)) ↔
      ∀ (J : Type u) [SmallCategory J] [IsFiltered J] (D : J ⥤ ModuleCat.{u} A),
        (∀ j, Projective (D.obj j)) → Projective (colimit D) :=
  have : ObjectProperty.IsClosedUnderIsomorphisms
      fun F : ModCat.{u} (SingleObj Aᵐᵒᵖ) ↦ Projective F :=
    ⟨fun i h ↦ have := h; Projective.of_iso i h⟩
  forall_congr' fun J ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    ((moduleCatEquivModCat.{u} A).forall_prop_colimit_iff J
      (moduleCatEquivModCat.{u} A).map_projective_iff).symm

attribute [local instance] fact_isRegular_aleph_one in
/-- **Bass's Theorem P.** For a ring `A` and left modules in the universe of `A`, the following are
equivalent: `A` is left perfect; every left module has a projective cover; every semisimple left
module has a projective cover; `A` is semilocal and every nonzero left module has a maximal
submodule; every flat left module is projective; every `ℵ₁`-presentable flat left module is
projective; principal right ideals satisfy the descending chain condition; for every sequence
`a₀, a₁, …` in `A` the principal right ideals `a₀ ⋯ aₙ₋₁ A` eventually stabilize; `A` has no
infinite family of nonzero orthogonal idempotents and every nonzero right module has a nonzero
socle; small filtered colimits preserve projective dimension `≤ n` for every `n`; and small
filtered colimits of projective left modules are projective.

A projective cover of `M` is written as a submodule `P` of the free module `M →₀ A` on which the
canonical surjection onto `M` restricts to a projective cover. -/
theorem isLeftPerfectRing_tfae :
    List.TFAE
      [IsLeftPerfectRing A,
        ∀ (M : Type u) [AddCommGroup M] [Module A M], ∃ P : Submodule A (M →₀ A),
          IsProjectiveCover (Finsupp.linearCombination A id ∘ₗ P.subtype),
        ∀ (M : Type u) [AddCommGroup M] [Module A M], IsSemisimpleModule A M →
          ∃ P : Submodule A (M →₀ A),
            IsProjectiveCover (Finsupp.linearCombination A id ∘ₗ P.subtype),
        IsSemilocalRing A ∧ ∀ (M : Type u) [AddCommGroup M] [Module A M], Nontrivial M →
          ∃ N : Submodule A M, IsCoatom N,
        ∀ (M : Type u) [AddCommGroup M] [Module A M], Module.BalancedFlat A M →
          Module.Projective A M,
        ∀ (M : Type u) [AddCommGroup M] [Module A M], Module.BalancedFlat A M →
          IsCardinalPresentable (ModuleCat.of A M) (Cardinal.aleph.{u} 1) →
            Module.Projective A M,
        WellFoundedLT {I : Submodule Aᵐᵒᵖ A // I.IsPrincipal},
        ∀ a : ℕ → A, ∃ n : ℕ, ∀ m : ℕ, n ≤ m → ∃ t : A,
          ((List.range m).map a).prod * t = ((List.range n).map a).prod,
        (∀ e : ℕ → A, OrthogonalIdempotents e → ∃ n, e n = 0) ∧
          ∀ (N : Type u) [AddCommGroup N] [Module Aᵐᵒᵖ N], Nontrivial N → socle Aᵐᵒᵖ N ≠ ⊥,
        ∀ (n : ℕ) (J : Type u) [SmallCategory J] [IsFiltered J] (D : J ⥤ ModuleCat.{u} A),
          (∀ j, HasProjectiveDimensionLE (D.obj j) n) → HasProjectiveDimensionLE (colimit D) n,
        ∀ (J : Type u) [SmallCategory J] [IsFiltered J] (D : J ⥤ ModuleCat.{u} A),
          (∀ j, Projective (D.obj j)) → Projective (colimit D)] := by
  -- Each condition is the corresponding condition of the categorical Theorem P for
  -- `SingleObj Aᵐᵒᵖ`, whose condition on flat and projective dimensions has no ring form here.
  have T := isLeftPerfectCategory_tfae (SingleObj Aᵐᵒᵖ)
  have h1 := (isLeftPerfectCategory_singleObj_iff A).symm
  tfae_have 1 ↔ 2 := h1.trans ((T.out 1 2).trans (forall_hasProjectiveCover_iff A))
  tfae_have 1 ↔ 3 := h1.trans ((T.out 1 3).trans (forall_isSemisimple_hasProjectiveCover_iff A))
  tfae_have 1 ↔ 4 := h1.trans ((T.out 1 4).trans (isSemilocal_and_forall_exists_isCoatom_iff A))
  tfae_have 1 ↔ 5 := h1.trans ((T.out 1 5).trans (forall_flat_projective_iff A))
  tfae_have 1 ↔ 6 :=
    h1.trans ((T.out 1 6).trans (forall_flat_isCardinalPresentable_projective_iff A))
  tfae_have 1 ↔ 7 := h1.trans ((T.out 1 7).trans (forall_wellFoundedLT_principalAt_iff A))
  tfae_have 1 ↔ 8 := h1.trans ((T.out 1 8).trans (forall_exists_comp_eq_iff A))
  tfae_have 1 ↔ 9 := h1.trans ((T.out 1 9).trans (orthogonalIdempotents_and_socle_iff A))
  tfae_have 1 ↔ 10 :=
    h1.trans ((T.out 1 11).trans (forall_congr' (forall_hasProjectiveDimensionLE_colimit_iff A)))
  tfae_have 1 ↔ 11 := h1.trans ((T.out 1 12).trans (forall_projective_colimit_iff A))
  tfae_finish

end TauCeti
