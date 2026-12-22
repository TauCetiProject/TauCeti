/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.Block.Defect.Cyclic
public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.Block.Defect.Symmetric
public import TauCeti.RepresentationTheory.GroupAlgebra.Brauer.Pair.PGroup
import TauCeti.RepresentationTheory.GroupAlgebra.Block.PGroup

/-!
# Brauer pairs of `S₃` and `C_p`

The Checks of `TauCeti.BrauerPair`. When the centralizer `C_G(Q)` of a `p`-subgroup `Q` is a
`p`-group, `1` is the only block of `k[C_G(Q)]`, so `(Q, 1)` is the only Brauer pair over `Q`
(`TauCeti.BrauerPair.eq_ofIsPGroupCentralizer`). This covers the three examples:

* `G = S₃`, `p = 2`, `Q = ⟨s⟩` for a transposition `s`: the pair `(⟨s⟩, 1)` is attached to the
  principal block `1 + ρ + ρ²` of `𝔽₂[S₃]`, where it is maximal, and not to the block `ρ + ρ²`,
  whose only Brauer pair is `(1, ρ + ρ²)`;
* `G = S₃`, `p = 3`: `(A₃, 1)` is a maximal pair for the single block `1` of `𝔽₃[S₃]`, and the only
  one;
* `G = C_p`: `(C_p, 1)` is the only maximal pair for the single block `1` of `k[C_p]`.
-/

public section

namespace TauCeti.Examples.BrauerPairs

open _root_.MonoidAlgebra TauCeti.GroupAlgebraBlockExamples TauCeti.PrincipalBlockDefectExamples
  TauCeti.Examples.BlockDefectSymmetric

/-! ### `S₃` at `p = 2` -/

/-- `C_{S₃}(⟨s⟩) = ⟨s⟩` is a `2`-group. -/
theorem isPGroup_centralizer_zpowers_s :
    IsPGroup 2 (Subgroup.centralizer (Subgroup.zpowers s : Set S₃)) := fun g =>
  ⟨1, Subtype.ext <| (by decide : ∀ g : S₃, s * g = g * s → g ^ 2 ^ 1 = 1) g
    (Subgroup.mem_centralizer_iff.1 g.property _ (Subgroup.mem_zpowers s))⟩

/-- **Check.** `(⟨s⟩, 1)` is a maximal Brauer pair for the principal block `1 + ρ + ρ²` of
`𝔽₂[S₃]`. -/
theorem maximal_zpowers_s_one :
    Maximal (fun P : BrauerPair (ZMod 2) S₃ 2 => .ofBlock 2 isBlockIdempotent_blockOneS₃ ≤ P)
      (.ofIsPGroupCentralizer (by rw [CharP.cast_eq_zero]; simp)
        isDefectGroup_blockOneS₃_zpowers_s.isPGroup isPGroup_centralizer_zpowers_s) :=
  BrauerPair.maximal_ofIsPGroupCentralizer _ isDefectGroup_blockOneS₃_zpowers_s _ _

/-- **Check.** The only Brauer pair for the block `ρ + ρ²` of `𝔽₂[S₃]`, which has defect `0`, is
`(1, ρ + ρ²)`. -/
theorem ofBlock_blockTwoS₃_le_iff {P : BrauerPair (ZMod 2) S₃ 2} :
    .ofBlock 2 isBlockIdempotent_blockTwoS₃ ≤ P ↔
      P = .ofBlock 2 isBlockIdempotent_blockTwoS₃ := by
  have h := (BrauerPair.maximal_iff_isDefectGroup isBlockIdempotent_blockTwoS₃ le_rfl).2
    (by simpa using isDefectGroup_blockTwoS₃_bot)
  exact ⟨fun hP => (h.eq_of_le hP hP).symm, fun hP => hP.ge⟩

/-- **Check.** `(⟨s⟩, 1)` is not a Brauer pair for the block `ρ + ρ²` of `𝔽₂[S₃]`. -/
theorem not_ofBlock_blockTwoS₃_le_zpowers_s_one (hQ : IsPGroup 2 (Subgroup.zpowers s)) :
    ¬ .ofBlock 2 isBlockIdempotent_blockTwoS₃ ≤
      BrauerPair.ofIsPGroupCentralizer (by rw [CharP.cast_eq_zero]; simp) hQ
        isPGroup_centralizer_zpowers_s := fun h => by
  have h1 := congrArg BrauerPair.subgroup (ofBlock_blockTwoS₃_le_iff.1 h)
  rw [BrauerPair.subgroup_ofIsPGroupCentralizer, BrauerPair.subgroup_ofBlock,
    Subgroup.zpowers_eq_bot] at h1
  exact absurd h1 (by decide)

/-! ### `S₃` at `p = 3` -/

/-- `C_{S₃}(A₃) = A₃` is a `3`-group. -/
theorem isPGroup_centralizer_alternatingGroup :
    IsPGroup 3 (Subgroup.centralizer (alternatingGroup (Fin 3) : Set S₃)) := fun g =>
  ⟨1, Subtype.ext <| (by decide : ∀ g : S₃, finRotate 3 * g = g * finRotate 3 → g ^ 3 ^ 1 = 1) g
    (Subgroup.mem_centralizer_iff.1 g.property _ (by
      rw [SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup]; decide))⟩

/-- **Check.** `(A₃, 1)`, with `A₃ ≅ C₃`, is the only maximal Brauer pair for the block `1` of
`𝔽₃[S₃]`. -/
theorem maximal_one_zmod_three_iff {P : BrauerPair (ZMod 3) S₃ 3} :
    Maximal (fun P : BrauerPair (ZMod 3) S₃ 3 =>
      .ofBlock 3 isBlockIdempotent_one_zmod_three ≤ P) P ↔
      P = .ofIsPGroupCentralizer (by rw [CharP.cast_eq_zero]; simp)
        isPGroup_three_alternatingGroup_fin_three isPGroup_centralizer_alternatingGroup := by
  refine ⟨fun hP => BrauerPair.eq_ofIsPGroupCentralizer _ _ _
    (isDefectGroup_one_zmod_three_iff.1 ?_), ?_⟩
  · simpa using (BrauerPair.maximal_iff_isDefectGroup _ hP.prop).1 hP
  · rintro rfl
    exact BrauerPair.maximal_ofIsPGroupCentralizer _
      (by simpa using isDefectGroup_one_zmod_three_iff.2 rfl) _ _

/-! ### `C_p` at `p` -/

section Cyclic

variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]

/-- `C_p` is a `p`-group. -/
theorem isPGroup_multiplicative_zmod : IsPGroup p (Multiplicative (ZMod p)) :=
  IsPGroup.of_card (n := 1) (by simp [Nat.card_eq_fintype_card])

/-- `1` is a block idempotent of `k[C_p]`. -/
theorem isBlockIdempotent_one_multiplicative_zmod : IsBlockIdempotent
    (1 : Subalgebra.center k (MonoidAlgebra k (Multiplicative (ZMod p)))) :=
  isBlockIdempotent_one_of_isPGroup (p := p) (by simp) (isPGroup_multiplicative_zmod p)

/-- **Check.** `(C_p, 1)` is the only maximal Brauer pair for the block `1` of `k[C_p]`. -/
theorem maximal_one_cyclic_iff {P : BrauerPair k (Multiplicative (ZMod p)) p} :
    Maximal (fun P : BrauerPair k (Multiplicative (ZMod p)) p =>
      .ofBlock p (isBlockIdempotent_one_multiplicative_zmod p k) ≤ P) P ↔
      P = .ofIsPGroupCentralizer (Q := ⊤) (by simp) ((isPGroup_multiplicative_zmod p).to_subgroup _)
        ((isPGroup_multiplicative_zmod p).to_subgroup _) := by
  have hD : IsDefectGroup k p ((1 : Subalgebra.center k (MonoidAlgebra k
      (Multiplicative (ZMod p)))) : MonoidAlgebra k (Multiplicative (ZMod p))) ⊤ := by
    simpa using BlockDefectCyclic.isDefectGroup_top p k
  refine ⟨fun hP => BrauerPair.eq_ofIsPGroupCentralizer _ _ _ ?_, ?_⟩
  · have hP' := (BrauerPair.maximal_iff_isDefectGroup _ hP.prop).1 hP
    exact ((isDefectGroup_iff.1 hP').2.2 _ hD.isPGroup hD.brauerProjection_ne_zero le_top).symm
  · rintro rfl
    exact BrauerPair.maximal_ofIsPGroupCentralizer _ hD _ _

end Cyclic

end TauCeti.Examples.BrauerPairs
