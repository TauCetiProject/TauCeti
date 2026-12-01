/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block
import TauCeti.GroupTheory.Index.Pi

/-!
# Indices of adelic residue levels with block flags

At mutually distinct split places, with at most one place of each conjugate pair selected,
the relative index of an adelic residue level is a product of local indices. For the last
level of a theta-lift chain, the chosen places impose identity reduction while the twist
places impose preservation of a flag. The index multiplied by the orders of the local flag
subgroups is the product of the full residue group orders.

The mixed principal and flag level is the one used in `New.Data.exists_stdLevelIndex_lastLevel_eq`
in [`New/Determinant/Chain/ChainNorms.lean` of grh-lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Chain/ChainNorms.lean).
-/

public section

open IsDedekindDomain Matrix NumberField IsLocalRing

namespace TauCeti

/-- The relative index of a coordinatewise adelic residue level is the product of its local
indices when simultaneous reduction is surjective at the selected split places. -/
theorem relIndex_residueLevel_pi {E : Type*} [Field E] [NumberField E] [IsCMField E]
    (ι : Type*) [Fintype ι] [DecidableEq ι] {σ : Type*} [Fintype σ]
    {w : σ → HeightOneSpectrum (𝓞 E)} (hw : Function.Injective w)
    (hconj : ∀ i j, (w i).conjPlace ≠ w j)
    (H : ∀ i, Subgroup (GL ι (ResidueField ((w i).adicCompletionIntegers E)))) :
    (residueLevel E ι w (Subgroup.pi Set.univ H)).relIndex (integralAdelicUnitaryGroup E ι) =
      ∏ i, (H i).index :=
  (relIndex_residueLevel hw hconj).trans (subgroup_index_pi_univ H)

/-- The weighted relative index of the last-level flag with one initial block of size `r`
and `m` subsequent blocks of size `t`. At the chosen places the reduction is the identity;
at the twist places it is block upper triangular. Multiplying the index by the diagonal
block group orders and the free upper-block entries at the twist places gives the full
simultaneous residue group order. No residue factor from the chosen places occurs in the
multiplier, since the identity subgroup there has order one. -/
theorem relIndex_residueLevel_principal_flag {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {S T : Type*} [Fintype S] [Fintype T] {w : S ⊕ T → HeightOneSpectrum (𝓞 E)}
    (hw : Function.Injective w) (hconj : ∀ i j, (w i).conjPlace ≠ w j) (r t m : ℕ) :
    let ι := Fin r ⊕ Fin m × Fin t
    let k (i : S ⊕ T) := ResidueField ((w i).adicCompletionIntegers E)
    let b : ι → Fin (m + 1) := Sum.elim (fun _ ↦ 0) (·.1.succ)
    let H : ∀ i, Subgroup (GL ι (k i)) :=
      Sum.rec (fun _ ↦ ⊥) (fun j ↦ blockTriangularGroup (k (.inr j)) b)
    (residueLevel E ι w (Subgroup.pi Set.univ H)).relIndex (integralAdelicUnitaryGroup E ι) *
      (∏ j : T, Nat.card (GL (Fin r) (k (.inr j))) * Nat.card (GL (Fin t) (k (.inr j))) ^ m *
        Nat.card (k (.inr j)) ^ (r * m * t + m.choose 2 * t ^ 2)) =
      ∏ i : S ⊕ T, Nat.card (GL ι (k i)) := by
  intro ι k b H
  rw [relIndex_residueLevel_pi ι hw hconj H, Fintype.prod_sum_type, Fintype.prod_sum_type,
    mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  · exact Finset.prod_congr rfl fun _ _ ↦ Subgroup.index_bot
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have h := (blockTriangularGroup (k (.inr j)) b).index_mul_card
    dsimp only [b, ι] at h
    rw [natCard_blockTriangularGroup_sum] at h
    simpa only [Nat.card_fin] using h

end TauCeti
