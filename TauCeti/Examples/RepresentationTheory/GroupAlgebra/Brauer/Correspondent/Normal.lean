/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.Block.Defect.Symmetric
public import TauCeti.RepresentationTheory.GroupAlgebra.Brauer.Correspondent
public import TauCeti.RepresentationTheory.GroupAlgebra.Brauer.FirstMain
public import TauCeti.RepresentationTheory.GroupAlgebra.Split.NormalPSubgroup

/-!
# Examples: the Brauer correspondent of `𝔽₃[S₃]` at `A₃`

For `S₃` at `p = 3` and `D = A₃ ≅ C₃`, the defect group of the single block `1` of `𝔽₃[S₃]`:
`N_{S₃}(D) = S₃`, the Brauer correspondent of `1` is `1`, which is the single block of
`𝔽₃[N_{S₃}(D)]`, and its defect groups are exactly the image of `D` under `S₃ ≃* N_{S₃}(D)`. This
is what Brauer's first main theorem predicts: the identity on the single block. Tau Ceti proves it
as `TauCeti.brauerCorrespondence` over every field splitting `N_G(D)`. The field `𝔽₃` is not
algebraically closed but splits `S₃` and `N_{S₃}(A₃)`: `A₃` is a normal `3`-subgroup with
quotient of exponent `2`, and `-1` is a primitive square root of unity in `𝔽₃`
(`TauCeti.finrank_end_eq_one_of_isPGroup_of_normal`). So `TauCeti.brauerCorrespondence` applies
over `𝔽₃`, and it sends the block `1` to the block `1`.
-/

public section

namespace TauCeti.Examples.BrauerCorrespondentNormal

open CategoryTheory _root_.MonoidAlgebra TauCeti.GroupAlgebraBlockExamples
  TauCeti.Examples.BlockDefectSymmetric

/-- `N_{S₃}(A₃)`, the normalizer of the defect group `A₃` of the block of `𝔽₃[S₃]`. -/
abbrev N : Subgroup S₃ := Subgroup.normalizer ((alternatingGroup (Fin 3) : Subgroup S₃) : Set S₃)

/-- The isomorphism `S₃ ≃* N_{S₃}(A₃)`, `A₃` being normal. -/
noncomputable abbrev σ : S₃ ≃* N := Subgroup.normalizerEquivOfNormal (alternatingGroup (Fin 3))

-- `N_{S₃}(A₃) = S₃`.
example : N = ⊤ :=
  Subgroup.normalizer_eq_top _

-- The Brauer correspondent of the block `1` of `𝔽₃[S₃]` at `A₃` is `1`.
example : brauerCorrespondent (Subgroup.centralizer_le_normalizer
      ((alternatingGroup (Fin 3) : Subgroup S₃) : Set S₃)) (1 : MonoidAlgebra (ZMod 3) S₃) = 1 :=
  brauerCorrespondent_one _

/-- `1` is a block of `𝔽₃[N_{S₃}(A₃)]`. -/
theorem isBlockIdempotent_one_normalizer :
    IsBlockIdempotent (1 : Subalgebra.center (ZMod 3) (MonoidAlgebra (ZMod 3) N)) := by
  simpa using isBlockIdempotent_one_zmod_three.domCongr σ

/-- It is the only block of `𝔽₃[N_{S₃}(A₃)]`. -/
theorem eq_one_of_isBlockIdempotent_normalizer
    (b : Subalgebra.center (ZMod 3) (MonoidAlgebra (ZMod 3) N)) (hb : IsBlockIdempotent b) :
    b = 1 := by
  have h := (isBlockIdempotent_iff_eq_one_zmod_three_s₃ _).1 (hb.domCongr σ.symm)
  exact (Subalgebra.centerCongr (MonoidAlgebra.domCongr (ZMod 3) (ZMod 3) σ.symm)).injective
    (h.trans (map_one _).symm)

-- The block `1` is the only block of `𝔽₃[N_{S₃}(A₃)]`.
example (b : Subalgebra.center (ZMod 3) (MonoidAlgebra (ZMod 3) N)) :
    IsBlockIdempotent b ↔ b = 1 :=
  ⟨eq_one_of_isBlockIdempotent_normalizer b, fun h ↦ h ▸ isBlockIdempotent_one_normalizer⟩

-- Its defect groups are exactly the image of `A₃` under `S₃ ≃* N_{S₃}(A₃)`.
example {P : Subgroup N} : IsDefectGroup (ZMod 3) 3 (1 : MonoidAlgebra (ZMod 3) N) P ↔
    P = (alternatingGroup (Fin 3)).map σ.toMonoidHom := by
  have h1 : MonoidAlgebra.domCongr (ZMod 3) (ZMod 3) σ (1 : MonoidAlgebra (ZMod 3) S₃) = 1 :=
    map_one _
  refine ⟨fun hP ↦ ?_, ?_⟩
  · have h := hP.domCongr_map σ.symm
    rw [map_one, isDefectGroup_one_zmod_three_iff] at h
    exact ((Subgroup.map_symm_eq_iff_map_eq _).1 h).symm
  · rintro rfl
    simpa [h1] using (isDefectGroup_domCongr_map_iff σ).2 (isDefectGroup_one_zmod_three_iff.2 rfl)

/-- The commutator subgroup of `S₃` lies in `A₃`. -/
theorem commutator_le_alternatingGroup : commutator S₃ ≤ alternatingGroup (Fin 3) := by
  rw [commutator_def, Subgroup.commutator_le]
  intro g _ h _
  simp [Equiv.Perm.mem_alternatingGroup, commutatorElement_def,
    mul_right_comm _ (Equiv.Perm.sign h)]

/-- Squares of permutations are even. -/
theorem sq_mem_alternatingGroup (g : S₃) : g ^ 2 ∈ alternatingGroup (Fin 3) := by
  simp [Equiv.Perm.mem_alternatingGroup, Int.units_sq]

/-- **`𝔽₃` splits `S₃`**: every simple finite-dimensional representation of `S₃` over `𝔽₃` has a
one-dimensional endomorphism space. -/
theorem finrank_end_eq_one_s₃ (V : FDRep (ZMod 3) S₃) (hV : Simple V) :
    Module.finrank (ZMod 3) (V ⟶ V) = 1 :=
  finrank_end_eq_one_of_isPGroup_of_normal isPGroup_three_alternatingGroup_fin_three
    commutator_le_alternatingGroup (IsPrimitiveRoot.neg_one 3 (by decide)) sq_mem_alternatingGroup V
    hV

/-- **`𝔽₃` splits `N_{S₃}(A₃)`**, with the normal `3`-subgroup `A₃ ∩ N_{S₃}(A₃)`. -/
theorem finrank_end_eq_one_normalizer (V : FDRep (ZMod 3) N) (hV : Simple V) :
    Module.finrank (ZMod 3) (V ⟶ V) = 1 := by
  refine finrank_end_eq_one_of_isPGroup_of_normal
    (isPGroup_three_alternatingGroup_fin_three.comap_subtype (K := N)) ?_
    (IsPrimitiveRoot.neg_one 3 (by decide)) (fun g ↦ sq_mem_alternatingGroup (g : S₃)) V hV
  intro x hx
  have h := Subgroup.mem_map_of_mem N.subtype hx
  rw [commutator_def, Subgroup.map_commutator] at h
  exact commutator_le_alternatingGroup (Subgroup.commutator_mono le_top le_top h)

/-- The block `1` of `𝔽₃[S₃]` with its defect group `A₃`. -/
noncomputable abbrev blockOne : {B : Subalgebra.center (ZMod 3) (MonoidAlgebra (ZMod 3) S₃) //
    IsBlockIdempotent B ∧ IsDefectGroup (ZMod 3) 3 (B : MonoidAlgebra (ZMod 3) S₃)
      (alternatingGroup (Fin 3))} :=
  ⟨1, isBlockIdempotent_one_zmod_three, isDefectGroup_one_zmod_three_iff.2 rfl⟩

-- **Brauer's first main theorem over `𝔽₃` is the identity on the single block**: the Brauer
-- correspondence sends the block `1` of `𝔽₃[S₃]` to the block `1` of `𝔽₃[N_{S₃}(A₃)]`.
example : ((brauerCorrespondence (ZMod 3) 3 (alternatingGroup (Fin 3))
      finrank_end_eq_one_normalizer blockOne : Subalgebra.center (ZMod 3)
        (MonoidAlgebra (ZMod 3) N)) : MonoidAlgebra (ZMod 3) N) = 1 := by
  rw [coe_brauerCorrespondence_apply]
  exact brauerCorrespondent_one _

-- The inverse, block induction from `N_{S₃}(A₃)`, sends the block `1` back to the block `1`.
example (b : {b : Subalgebra.center (ZMod 3) (MonoidAlgebra (ZMod 3) N) //
      IsBlockIdempotent b ∧ IsDefectGroup (ZMod 3) 3 (b : MonoidAlgebra (ZMod 3) N)
        ((alternatingGroup (Fin 3)).subgroupOf N)}) :
    (brauerCorrespondence (ZMod 3) 3 (alternatingGroup (Fin 3))
      finrank_end_eq_one_normalizer).symm b = blockOne :=
  (Equiv.symm_apply_eq _).2 <| Subtype.ext <| by
    rw [eq_one_of_isBlockIdempotent_normalizer _ b.property.1]
    apply Subtype.ext
    rw [coe_brauerCorrespondence_apply]
    exact (brauerCorrespondent_one _).symm

end TauCeti.Examples.BrauerCorrespondentNormal
