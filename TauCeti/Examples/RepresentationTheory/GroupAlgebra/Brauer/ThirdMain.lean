/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.Block.Defect.Symmetric
public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.Block.Induction
public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.PrincipalBlock
public import TauCeti.RepresentationTheory.GroupAlgebra.Brauer.ThirdMain

/-!
# Brauer's third main theorem on `S₃`

The Checks of Brauer's third main theorem, with `S₃ = Equiv.Perm (Fin 3)` and `ρ` a `3`-cycle.

* At `p = 2`, let `D = ⟨s⟩` for a transposition `s`, so `C_{S₃}(D) = N_{S₃}(D) = D`. The single
  block `1` of `𝔽₂[D]` is principal, `Br_D(1 + ρ + ρ²) = 1`, and `1` induces the principal block
  `1 + ρ + ρ²` of `𝔽₂[S₃]` and not the other block `ρ + ρ²`.
* At `P = 1`, over any field of characteristic `p`, `e_{B₀(G)} e_b ≠ 0` exactly when `b` is
  principal.
* At `p = 3`, with `P = A₃` and `H = S₃`, `Br_P(1) = 1`: the single block `1` of `𝔽₃[S₃]` is
  principal on both sides.
-/

public section

namespace TauCeti.Examples.BrauerThirdMain

open _root_.MonoidAlgebra TauCeti.GroupAlgebraBlockExamples TauCeti.BlockInductionExamples
  TauCeti.PrincipalBlockExamples

/-! ### `S₃` at `p = 2` -/

/-- The single block `1` of `𝔽₂[D]` is principal. -/
theorem principalBlockIdempotent_D : principalBlockIdempotent (ZMod 2) D = 1 :=
  isBlockIdempotent_iff_eq_one_D.1 (isBlockIdempotent_principalBlockIdempotent _ _)

/-- **Check.** The local form at `P = H = D`: `Br_D(e_{B₀}) = 1`, in agreement with the computation
`Br_D(1 + ρ + ρ²) = 1` of `TauCeti.BlockInductionExamples.centerBrauerCorrespondent_blockOneS₃`. -/
example : centerBrauerCorrespondent centralizer_D.le Subgroup.le_normalizer
    (principalBlockIdempotent (ZMod 2) S₃) = 1 :=
  (centerBrauerCorrespondent_principalBlockIdempotent isPGroup_D le_rfl _ _).trans
    principalBlockIdempotent_D

/-- **Check.** The principal block `1` of `𝔽₂[D]` induces the principal block `1 + ρ + ρ²` of
`𝔽₂[S₃]`, and does not induce the other block `ρ + ρ²`. -/
example : IsInducedBlock (ZMod 2) D.subtype D.subtype_injective 1 blockOneS₃ ∧
    ¬ IsInducedBlock (ZMod 2) D.subtype D.subtype_injective 1 blockTwoS₃ := by
  have h : IsInducedBlock (ZMod 2) D.subtype D.subtype_injective 1 blockOneS₃ := by
    rw [← principalBlockIdempotent_D, blockOneS₃_eq_principalBlockIdempotent]
    refine isInducedBlock_principalBlockIdempotent (D := ⊤) (isPGroup_D.to_subgroup _) ?_
    rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
    exact centralizer_D.le
  exact ⟨h, fun h' => blockTwoS₃_ne_principalBlockIdempotent <|
    (h'.unique h).trans blockOneS₃_eq_principalBlockIdempotent⟩

/-! ### The trivial subgroup -/

/-- **Check.** At `P = 1`, where `H = G` and `Br_1` is the identity: `e_{B₀} e_b ≠ 0` exactly when
`b` is the principal block. -/
example {k G : Type*} [Field k] [Group G] [Finite G] {p : ℕ} [Fact p.Prime] [CharP k p]
    {b : Subalgebra.center k (MonoidAlgebra k (⊤ : Subgroup G))} (hb : IsBlockIdempotent b) :
    centerBrauerCorrespondent (D := (⊥ : Subgroup G)) le_top
        (Subgroup.normalizer_eq_top ⊥).ge (principalBlockIdempotent k G) * b ≠ 0 ↔
      b = principalBlockIdempotent k (⊤ : Subgroup G) :=
  hb.centerBrauerCorrespondent_principalBlockIdempotent_mul_ne_zero_iff (p := p) .of_bot bot_le _ _

/-! ### `S₃` at `p = 3` -/

/-- The single block `1` of `𝔽₃[S₃]` is principal. -/
theorem principalBlockIdempotent_zmod_three : principalBlockIdempotent (ZMod 3) S₃ = 1 :=
  (isBlockIdempotent_iff_eq_one_zmod_three_s₃ _).1 (isBlockIdempotent_principalBlockIdempotent _ _)

/-- **Check.** The local form at `P = A₃` and `H = S₃`: `Br_{A₃}(1) = 1` is the principal block of
`H`. -/
example : principalBlockIdempotent (ZMod 3) (⊤ : Subgroup S₃) = 1 := by
  rw [← centerBrauerCorrespondent_principalBlockIdempotent (G := S₃) (p := 3)
    isPGroup_three_alternatingGroup_fin_three le_top le_top (Subgroup.normalizer_eq_top _).ge,
    principalBlockIdempotent_zmod_three, centerBrauerCorrespondent_one]

end TauCeti.Examples.BrauerThirdMain
