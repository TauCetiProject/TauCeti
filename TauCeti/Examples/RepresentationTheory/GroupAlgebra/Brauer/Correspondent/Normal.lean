/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.Block.Defect.Symmetric
public import TauCeti.RepresentationTheory.GroupAlgebra.Brauer.Correspondent

/-!
# Examples: the Brauer correspondent of `𝔽₃[S₃]` at `A₃`

For `S₃` at `p = 3` and `D = A₃ ≅ C₃`, the defect group of the single block `1` of `𝔽₃[S₃]`:
`N_{S₃}(D) = S₃`, the Brauer correspondent of `1` is `1`, which is the single block of
`𝔽₃[N_{S₃}(D)]`, and its defect groups are exactly the image of `D` under `S₃ ≃* N_{S₃}(D)`. This
is what Brauer's first main theorem predicts: the identity on the single block. Tau Ceti proves it
as `TauCeti.brauerCorrespondence` over an algebraically closed field; `𝔽₃` is not algebraically
closed but splits `S₃` and its subgroups, so this is the prediction of the theorem's split-field
form.
-/

public section

namespace TauCeti.Examples.BrauerCorrespondentNormal

open _root_.MonoidAlgebra TauCeti.GroupAlgebraBlockExamples TauCeti.Examples.BlockDefectSymmetric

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

-- It is the only block of `𝔽₃[N_{S₃}(A₃)]`.
example (b : Subalgebra.center (ZMod 3) (MonoidAlgebra (ZMod 3) N)) :
    IsBlockIdempotent b ↔ b = 1 := by
  refine ⟨fun hb ↦ ?_, fun h ↦ h ▸ isBlockIdempotent_one_normalizer⟩
  have h := (isBlockIdempotent_iff_eq_one_zmod_three_s₃ _).1 (hb.domCongr σ.symm)
  exact (Subalgebra.centerCongr (MonoidAlgebra.domCongr (ZMod 3) (ZMod 3) σ.symm)).injective
    (h.trans (map_one _).symm)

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

end TauCeti.Examples.BrauerCorrespondentNormal
