/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FreeAbelianGroup.Finsupp
public import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Finitely supported abelianization coordinates for free groups

This file identifies `FreeCommGroup ι` with `Multiplicative (ι →₀ ℤ)` (`freeCommEquivFinsupp`),
defines the abelianized word-displacement homomorphism `wordDisp : FreeGroup ι →* Multiplicative
(ι →₀ ℤ)` with kernel `commutator (FreeGroup ι)` (`wordDisp_ker`), and proves that a homomorphism
from `FreeGroup ι` whose generator values pairwise commute factors through the abelianization
(`commutator_le_ker_of_commute`).
-/

public section

namespace TauCeti

/-- Equivalence between `FreeCommGroup ι` and `Multiplicative (ι →₀ ℤ)`. -/
noncomputable def freeCommEquivFinsupp (ι : Type*) : FreeCommGroup ι ≃* Multiplicative (ι →₀ ℤ) :=
  FreeCommGroup.freeCommGroupEquivMultiplicative.trans
    (AddEquiv.toMultiplicative (FreeAddCommGroup.equivFinsupp ι))

@[simp]
theorem freeCommEquivFinsupp_of {ι : Type*} (i : ι) :
    freeCommEquivFinsupp ι (FreeCommGroup.of i) = Multiplicative.ofAdd (Finsupp.single i 1) := by
  simp [freeCommEquivFinsupp]

/-- The displacement vector in `Multiplicative (ι →₀ ℤ)` of a word in `FreeGroup ι`. -/
noncomputable def wordDisp {ι : Type*} : FreeGroup ι →* Multiplicative (ι →₀ ℤ) :=
  (freeCommEquivFinsupp ι).toMonoidHom.comp Group.Abelianization.of

@[simp]
theorem wordDisp_of {ι : Type*} (i : ι) :
    wordDisp (FreeGroup.of i) = Multiplicative.ofAdd (Finsupp.single i 1) :=
  freeCommEquivFinsupp_of i

/-- The displacement homomorphism `wordDisp` is surjective. -/
theorem wordDisp_surjective {ι : Type*} : Function.Surjective (wordDisp (ι := ι)) :=
  (freeCommEquivFinsupp ι).surjective.comp (QuotientGroup.mk'_surjective (commutator (FreeGroup ι)))

/-- The kernel of `wordDisp` is the commutator subgroup of `FreeGroup ι`. -/
theorem wordDisp_ker {ι : Type*} : (wordDisp (ι := ι)).ker = commutator (FreeGroup ι) := by
  ext w
  rw [MonoidHom.mem_ker, ← Group.Abelianization.ker_of (G := FreeGroup ι), MonoidHom.mem_ker]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 : (freeCommEquivFinsupp ι).symm (wordDisp w) = 1 := by rw [h, map_one]
    exact (@MulEquiv.symm_apply_apply (FreeCommGroup ι) _ _ _
      (freeCommEquivFinsupp ι) (Group.Abelianization.of w)).symm.trans h1
  · exact (congrArg (freeCommEquivFinsupp ι)
      (h : (Group.Abelianization.of w : FreeCommGroup ι) = 1)).trans (map_one _)

/-- If a homomorphism out of `FreeGroup ι` sends generators to pairwise commuting elements, then
its kernel contains the commutator subgroup. -/
theorem commutator_le_ker_of_commute {ι K : Type*} [Group K] (φ : FreeGroup ι →* K)
    (hφ : ∀ i j, Commute (φ (FreeGroup.of i)) (φ (FreeGroup.of j))) :
    commutator (FreeGroup ι) ≤ φ.ker := by
  have hrange : φ.range = Subgroup.closure (φ '' Set.range FreeGroup.of) := by
    rw [← MonoidHom.map_closure, FreeGroup.closure_range_of, MonoidHom.range_eq_map]
  have : IsMulCommutative φ.range :=
    hrange ▸ Subgroup.isMulCommutative_closure (by
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩ _ ⟨_, ⟨j, rfl⟩, rfl⟩ _
      exact hφ i j)
  exact (MonoidHom.ker_rangeRestrict φ).symm ▸
    Group.Abelianization.commutator_le_ker φ.rangeRestrict

end TauCeti
