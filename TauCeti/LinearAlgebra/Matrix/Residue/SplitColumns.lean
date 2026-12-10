/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.LinearAlgebra.Matrix.KernelExtension

/-!
# Residue dimension of a split inclusion together with kernel columns

Let `Q` be a split inclusion over a local ring, with retraction `L`, and let `U` be an invertible
matrix. The reductions of the columns of `Q`, together with the reductions of any columns of `U`
annihilated by `L`, are linearly independent over the residue field. So whenever all of these
reductions lie in a residue subspace `S`, their number is at most `dim S`.

## Main results

* `Matrix.card_add_card_le_finrank`: the dimension bound.

Adapted from Tau Ceti PR #50400 by sqrt-of-2, where this count appears inside the generator bound
for the edge pairing in lsernau/grh-lean,
`grh/src/New/UpperBound/ElementaryDivisors/ElementaryDivisorTheorem.lean` (revision `72fead1`;
Copyright 2026 Anthropic, PBC; Apache 2.0).
-/

public section

open IsLocalRing Module Submodule

namespace Matrix

variable {O ι κ : Type*} [CommRing O] [IsLocalRing O] [Fintype ι] [Fintype κ] [DecidableEq ι]
  [DecidableEq κ]

/-- If `L * Q = 1`, the columns of `Q` and the columns of an invertible `U` indexed by `J` that
are annihilated by `L` have independent reductions. If all of these reductions lie in `S`, then
`card ι + card J ≤ dim S`. Adapted from Tau Ceti PR #50400 by sqrt-of-2. -/
theorem card_add_card_le_finrank (Q : Matrix κ ι O) {L : Matrix ι κ O} (hL : L * Q = 1)
    (U : GL κ O) {J : Finset κ} (hker : ∀ j ∈ J, L *ᵥ (U : Matrix κ κ O).col j = 0)
    {S : Submodule (ResidueField O) (κ → ResidueField O)}
    (hQS : ∀ i, (Q.map (residue O)).col i ∈ S)
    (hUS : ∀ j ∈ J, ((U : Matrix κ κ O).map (residue O)).col j ∈ S) :
    Fintype.card ι + J.card ≤ finrank (ResidueField O) S := by
  classical
  let Qbar := Q.map (residue O)
  let Lbar := L.map (residue O)
  let Ubar := (U : Matrix κ κ O).map (residue O)
  have hLQ : Lbar * Qbar = 1 := by
    simpa only [Qbar, Lbar, Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] using
      congrArg (·.map (residue O)) hL
  have hLU (j : J) : Lbar *ᵥ Ubar.col j = 0 := by
    funext i
    rw [col_map]
    exact ((residue O).map_mulVec L ((U : Matrix κ κ O).col j) i).symm.trans
      (by simp [hker j j.property])
  let v : ι ⊕ J → κ → ResidueField O := Sum.elim Qbar.col fun j : J ↦ Ubar.col j
  have hQli : LinearIndependent (ResidueField O) Qbar.col :=
    mulVec_injective_iff.mp (mulVec_injective_of_mul_eq_one hLQ)
  have hUli : LinearIndependent (ResidueField O) Ubar.col :=
    linearIndependent_col_iff_isUnit.mpr (U.isUnit.map (RingHom.mapMatrix (residue O)))
  have hli : LinearIndependent (ResidueField O) v := by
    apply linearIndependent_sum.mpr
    refine ⟨hQli, hUli.comp _ Subtype.val_injective, ?_⟩
    -- The `Q`-columns span the range of `Qbar`, and the chosen `U`-columns lie in `ker Lbar`.
    have hsU : span (ResidueField O) (Set.range (v ∘ Sum.inr)) ≤ Lbar.mulVecLin.ker := by
      refine span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply]
      exact hLU j
    have hrange : span (ResidueField O) (Set.range (v ∘ Sum.inl)) = Qbar.mulVecLin.range := by
      rw [range_mulVecLin]
      rfl
    rw [hrange]
    exact (disjoint_range_mulVecLin_ker_of_mul_eq_one (u := 1) (by simpa using hLQ)).mono_right hsU
  have hv (j : ι ⊕ J) : v j ∈ S := by
    cases j with
    | inl i => exact hQS i
    | inr j => exact hUS j j.property
  have : Module.Finite (ResidueField O) S := FiniteDimensional.finiteDimensional_submodule S
  have hdim := (hli.codRestrict S hv).fintype_card_le_finrank
  rwa [Fintype.card_sum, Fintype.card_coe] at hdim

end Matrix
