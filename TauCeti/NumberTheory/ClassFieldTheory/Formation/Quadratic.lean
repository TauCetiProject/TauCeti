/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Formation.ArtinMap
import TauCeti.NumberTheory.ClassFieldTheory.Formation.PrimeDegree
import Mathlib.GroupTheory.PGroup

/-!
# Artin symbols of non-norms

For a finite normal layer of a class formation, the Artin symbols of the elements outside the
norm subgroup fill the complement of zero in the abelianized Galois group. Thus a single nonzero
symbol detects all non-norms exactly when the abelianization has order two.

In particular, `artinMap_quadratic_eq_nontrivial_iff_not_norm` gives the quadratic norm test.
In degree four, both for a cyclic group and for the Klein four group, there are three possible
symbols on non-norms, so any proposed single symbol misses some non-norm.

## References

* E. Artin and J. Tate, *Class Field Theory*, Chapter XIV, §4, Theorem 1.
-/

public section

namespace TauCeti.ClassFieldTheory.ClassFormation

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {F : Formation G} (cf : ClassFormation F) (L : NormalLayer G)

/-- The Artin symbols of non-norms are precisely the nonzero symbols. -/
theorem image_artinMap_compl_normSubgroup :
    cf.artinMap L '' {a | a ∉ L.normSubgroup F} = {0}ᶜ := by
  have h : {a | a ∉ L.normSubgroup F} = cf.artinMap L ⁻¹' {0}ᶜ := by
    ext a
    exact (cf.artinMap_eq_zero_iff L a).not.symm
  rw [h, Set.image_preimage_eq _ (cf.surjective_artinMap L)]

/-- A fixed nonzero symbol detects non-norms exactly when the abelianization has order two.
This criterion also applies to nonabelian layers. -/
theorem forall_artinMap_eq_iff_not_norm_iff
    {σ : Additive (Group.Abelianization L.Gal)} (hσ : σ ≠ 0) :
    (∀ a, cf.artinMap L a = σ ↔ a ∉ L.normSubgroup F) ↔
      Nat.card (Group.Abelianization L.Gal) = 2 := by
  -- Transfer the test to the additive copy of the abelianization by surjectivity.
  simp only [← cf.artinMap_eq_zero_iff L]
  rw [← (cf.surjective_artinMap L).forall (p := fun τ ↦ τ = σ ↔ ¬ τ = 0)]
  rw [Nat.card_congr (Additive.ofMul : Group.Abelianization L.Gal ≃ _),
    Nat.card_eq_two_iff' 0]
  exact ⟨fun h ↦ ⟨σ, hσ, fun τ hτ ↦ (h τ).2 hτ⟩,
    fun h τ ↦ ⟨fun e ↦ e ▸ hσ, fun hτ ↦ h.unique hτ hσ⟩⟩

/-- In a quadratic layer the Artin symbol of a ground element equals the unique nonzero
symbol precisely when the element is not a norm. -/
theorem artinMap_quadratic_eq_nontrivial_iff_not_norm (hdegree : L.degree = 2)
    {σ : Additive (Group.Abelianization L.Gal)} (hσ : σ ≠ 0) (a : F.level L.ground) :
    cf.artinMap L a = σ ↔ a ∉ L.normSubgroup F := by
  have : IsCyclic L.Gal := NormalLayer.isCyclic_gal_of_prime_degree (by
    rw [hdegree]
    exact Nat.prime_two)
  refine (cf.forall_artinMap_eq_iff_not_norm_iff L hσ).2 ?_ a
  rw [← cf.natCard_normQuotient_eq_natCard_abelianization L, cf.natCard_normQuotient, hdegree]

open scoped IsMulCommutative in
/-- In an abelian layer of degree `n`, exactly `n - 1` symbols occur on non-norms. -/
theorem ncard_image_artinMap_compl_normSubgroup [IsMulCommutative L.Gal] :
    (cf.artinMap L '' {a | a ∉ L.normSubgroup F}).ncard = L.degree - 1 := by
  rw [cf.image_artinMap_compl_normSubgroup, Set.ncard_compl _ (Set.finite_singleton _),
    Set.ncard_singleton,
    L.degree_eq_natCard_gal]
  exact congrArg (· - 1) (Nat.card_congr
    (Additive.toMul.trans Group.Abelianization.equivOfComm.symm.toEquiv))

/-- In degree four, for any prescribed symbol there is a non-norm with a different symbol. -/
theorem exists_not_norm_and_artinMap_ne_of_degree_eq_four (hdegree : L.degree = 4)
    (σ : Additive (Group.Abelianization L.Gal)) :
    ∃ a, a ∉ L.normSubgroup F ∧ cf.artinMap L a ≠ σ := by
  have : IsMulCommutative L.Gal := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2)
    (by rw [← L.degree_eq_natCard_gal, hdegree]; norm_num)
  have h : ({σ} : Set _).ncard < (cf.artinMap L '' {a | a ∉ L.normSubgroup F}).ncard := by
    rw [Set.ncard_singleton, cf.ncard_image_artinMap_compl_normSubgroup, hdegree]
    decide
  obtain ⟨_, ⟨a, ha, rfl⟩, hne⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard h
  exact ⟨a, ha, hne⟩

end TauCeti.ClassFieldTheory.ClassFormation
