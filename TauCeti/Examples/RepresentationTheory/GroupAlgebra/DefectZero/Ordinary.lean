/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.Block.Basic
public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.DefectGroup.Principal
public import TauCeti.NumberTheory.Padics.RingHoms
public import TauCeti.RepresentationTheory.GroupAlgebra.DefectGroup.DefectZero.Ordinary
public import TauCeti.RepresentationTheory.Symmetric.Standard
import TauCeti.RepresentationTheory.Symmetric.Three.Character
import TauCeti.RepresentationTheory.Symmetric.Three.Endomorphism

/-!
# The ordinary character of the defect-zero block of `S₃` at `p = 2`

The Check of the character-degree criterion for defect zero on `S₃ = Equiv.Perm (Fin 3)` over
`ℤ₂`, with `ρ` a `3`-cycle and `u = 1/3 ∈ ℤ₂`. The block `(2 - ρ - ρ²)/3` of `ℤ₂[S₃]`, the lift of
the block `ρ + ρ²` of `𝔽₂[S₃]`, acts nontrivially on the standard representation over `ℚ₂`, of
degree `2`, and `|S₃|₂ = 2 ∣ 2`: the block has defect group `1`, and the standard representation is
its only irreducible representation over `ℚ₂`. The block `(1 + ρ + ρ²)/3`, the lift of
`1 + ρ + ρ²`, acts nontrivially on the trivial representation, of degree `1`, and `2 ∤ 1`: its
defect groups are nontrivial.
-/

public section

open _root_.MonoidAlgebra Module TauCeti.GroupAlgebraBlockExamples
open _root_.IsLocalRing (ResidueField residue)

namespace TauCeti.Examples.DefectZeroOrdinary

variable {u : ℤ_[2]}

/-- `|S₃|₂ = 2`. -/
theorem ordProj_card_S₃ : ordProj[2] (Nat.card S₃) = 2 := by
  rw [PrincipalBlockDefectExamples.factorization_card_two, pow_one]

/-- The standard representation of `S₃` over `ℚ₂` is absolutely irreducible. -/
theorem isAbsolutelyIrreducible_standardRepresentation_fin_three :
    (standardRepresentation ℚ_[2] (Fin 3)).IsAbsolutelyIrreducible :=
  (isIrreducible_standardRepresentation_fin_three
    (by norm_num)).isAbsolutelyIrreducible_of_algebraMap_intertwiningMap_surjective
      bijective_algebraMap_intertwiningMap_standardRepresentation_fin_three.2

/-- `u (1 + ρ + ρ²)` acts on a representation `σ` over `ℚ₂` as `u (1 + σ(ρ) + σ(ρ²))`. -/
theorem asAlgebraHom_smulRotationSumS₃ {W : Type*} [AddCommGroup W] [Module ℚ_[2] W]
    (σ : Representation ℚ_[2] S₃ W) (u : ℤ_[2]) :
    σ.asAlgebraHom (centerMapRingHom S₃ (algebraMap ℤ_[2] ℚ_[2]) (smulRotationSumS₃ u)) =
      algebraMap ℤ_[2] ℚ_[2] u • (1 + σ ρ + σ (ρ ^ 2)) := by
  rw [coe_centerMapRingHom, mapRingHom_smulRotationSumS₃]
  simp

/-- `1 - u (1 + ρ + ρ²)`, for `u = 1/3` the block `(2 - ρ - ρ²)/3`, acts nontrivially on the
standard representation. -/
theorem asAlgebraHom_one_sub_smulRotationSumS₃_ne_zero (u : ℤ_[2]) :
    (standardRepresentation ℚ_[2] (Fin 3)).asAlgebraHom
      (centerMapRingHom S₃ (algebraMap ℤ_[2] ℚ_[2]) (1 - smulRotationSumS₃ u)) ≠ 0 := by
  intro h
  have h1 : (standardRepresentation ℚ_[2] (Fin 3)).character 1 = 2 :=
    char_standardRepresentation_fin_three_one _
  have hr : (standardRepresentation ℚ_[2] (Fin 3)).character ρ = -1 :=
    char_standardRepresentation_fin_three_finRotate _
  have hr2 : (standardRepresentation ℚ_[2] (Fin 3)).character (ρ ^ 2) = -1 := by
    rw [char_standardRepresentation_fin_three]
    simp +decide
  simp only [map_sub, map_one, Subalgebra.coe_sub, Subalgebra.coe_one,
    asAlgebraHom_smulRotationSumS₃] at h
  have ht := congrArg (LinearMap.trace ℚ_[2] _) h
  simp only [Representation.character, map_one] at h1 hr hr2
  simp only [map_sub, map_smul, map_add, map_zero, h1, hr, hr2] at ht
  norm_num at ht

/-- **Check.** The block `(2 - ρ - ρ²)/3` of `ℤ₂[S₃]` has defect group `1`, since it contains the
standard representation, whose degree `2` is divisible by `|S₃|₂ = 2`. -/
theorem isDefectGroup_one_sub_smulRotationSumS₃_bot (hu : 3 * u = 1) :
    IsDefectGroup (ResidueField ℤ_[2]) 2
      (centerMapRingHom S₃ (residue ℤ_[2]) (1 - smulRotationSumS₃ u) :
        MonoidAlgebra (ResidueField ℤ_[2]) S₃) ⊥ := by
  rw [(isBlockIdempotent_one_sub_smulRotationSumS₃
    hu).isDefectGroup_centerMapRingHom_bot_iff_ordProj_dvd_finrank_of_isAbsolutelyIrreducible
      isAbsolutelyIrreducible_standardRepresentation_fin_three
      (asAlgebraHom_one_sub_smulRotationSumS₃_ne_zero u),
    ordProj_card_S₃, finrank_augmentationSubrepresentation, Fintype.card_fin]

/-- **Check.** The standard representation is the only irreducible representation over `ℚ₂` in the
block `(2 - ρ - ρ²)/3`. -/
theorem nonempty_equiv_standardRepresentation (hu : 3 * u = 1) {W : Type*} [AddCommGroup W]
    [Module ℚ_[2] W] {ψ : Representation ℚ_[2] S₃ W} (hψ : ψ.IsIrreducible)
    (h : ψ.asAlgebraHom
      (centerMapRingHom S₃ (algebraMap ℤ_[2] ℚ_[2]) (1 - smulRotationSumS₃ u)) ≠ 0) :
    Nonempty (ψ.Equiv (standardRepresentation ℚ_[2] (Fin 3))) :=
  (isBlockIdempotent_one_sub_smulRotationSumS₃
    hu).nonempty_equiv_of_isAbsolutelyIrreducible_of_isDefectGroup_centerMapRingHom_bot
    isAbsolutelyIrreducible_standardRepresentation_fin_three
    (asAlgebraHom_one_sub_smulRotationSumS₃_ne_zero u)
    (isDefectGroup_one_sub_smulRotationSumS₃_bot hu) hψ h

/-- **Check.** The standard character is the only character over `ℚ₂` of the block
`(2 - ρ - ρ²)/3`. -/
theorem blockCharacters_one_sub_smulRotationSumS₃ (hu : 3 * u = 1) :
    blockCharacters ℚ_[2] ((1 - smulRotationSumS₃ u : Subalgebra.center ℤ_[2] _) :
      MonoidAlgebra ℤ_[2] S₃) = {(standardRepresentation ℚ_[2] (Fin 3)).character} :=
  IsBlockIdempotent.blockCharacters_eq_singleton_of_isAbsolutelyIrreducible_of_ordProj_dvd_finrank
    (p := 2) (isBlockIdempotent_one_sub_smulRotationSumS₃ hu)
    isAbsolutelyIrreducible_standardRepresentation_fin_three
    (asAlgebraHom_one_sub_smulRotationSumS₃_ne_zero u)
    (by rw [ordProj_card_S₃, finrank_augmentationSubrepresentation, Fintype.card_fin])

/-- **Check.** The trivial subgroup is not a defect group of the block `(1 + ρ + ρ²)/3` of
`ℤ₂[S₃]`, since it contains the trivial representation, whose degree `1` is not divisible by
`|S₃|₂ = 2`. -/
theorem not_isDefectGroup_smulRotationSumS₃_bot (hu : 3 * u = 1) :
    ¬ IsDefectGroup (ResidueField ℤ_[2]) 2
      (centerMapRingHom S₃ (residue ℤ_[2]) (smulRotationSumS₃ u) :
        MonoidAlgebra (ResidueField ℤ_[2]) S₃) ⊥ := by
  have hu' : (3 : ℚ_[2]) * algebraMap ℤ_[2] ℚ_[2] u = 1 := by
    rw [← map_ofNat (algebraMap ℤ_[2] ℚ_[2]), ← map_mul, hu, map_one]
  rw [(isBlockIdempotent_smulRotationSumS₃
    hu).isDefectGroup_centerMapRingHom_bot_iff_ordProj_dvd_finrank_of_isAbsolutelyIrreducible
      (K := ℚ_[2]) (χ := Representation.trivial ℚ_[2] S₃ ℚ_[2])
      (Representation.isAbsolutelyIrreducible_of_finrank_eq_one _ (finrank_self _)) ?_,
    ordProj_card_S₃, finrank_self]
  · decide
  · intro h
    rw [asAlgebraHom_smulRotationSumS₃] at h
    have h1 := congrArg (fun T ↦ T (1 : ℚ_[2])) h
    simp only [Representation.trivial_apply, LinearMap.smul_apply, LinearMap.add_apply,
      one_apply_eq_self, LinearMap.zero_apply, smul_eq_mul] at h1
    exact one_ne_zero (hu'.symm.trans (by linear_combination h1))

end TauCeti.Examples.DefectZeroOrdinary
