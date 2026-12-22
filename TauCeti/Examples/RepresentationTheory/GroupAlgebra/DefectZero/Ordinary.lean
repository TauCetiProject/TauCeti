/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex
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

/-- The element `1 + ρ + ρ²` of `ℤ₂[S₃]` is central. -/
theorem one_add_of_ρ_add_of_ρ_sq_mem_center_padicInt :
    1 + of ℤ_[2] S₃ ρ + of ℤ_[2] S₃ (ρ ^ 2) ∈
      Subalgebra.center ℤ_[2] (MonoidAlgebra ℤ_[2] S₃) := by
  have h : 1 + of ℤ S₃ ρ + of ℤ S₃ (ρ ^ 2) ∈ Subalgebra.center ℤ (MonoidAlgebra ℤ S₃) := by
    rw [← conjInvariants_top, mem_conjInvariants_iff_coeff]
    simp only [Subgroup.mem_top, forall_const, coeff_add, add_apply, of_apply,
      one_def, coeff_single, Finsupp.single_apply]
    decide +kernel
  simpa using mapRingHom_mem_center S₃ (Int.castRingHom ℤ_[2]) h

/-- The central element `u (1 + ρ + ρ²)` of `ℤ₂[S₃]`, for `u = 1/3` the lift of the block
`1 + ρ + ρ²` of `𝔽₂[S₃]`. -/
noncomputable def principalS₃ (u : ℤ_[2]) : Subalgebra.center ℤ_[2] (MonoidAlgebra ℤ_[2] S₃) :=
  u • ⟨_, one_add_of_ρ_add_of_ρ_sq_mem_center_padicInt⟩

/-- `principalS₃ u` is `u (1 + ρ + ρ²)`. -/
theorem coe_principalS₃ (u : ℤ_[2]) : (principalS₃ u : MonoidAlgebra ℤ_[2] S₃) =
    u • (1 + of ℤ_[2] S₃ ρ + of ℤ_[2] S₃ (ρ ^ 2)) := by
  rw [principalS₃, Subalgebra.coe_smul]

/-- `(1 + ρ + ρ²)/3` is idempotent. -/
theorem isIdempotentElem_principalS₃ (hu : 3 * u = 1) : IsIdempotentElem (principalS₃ u) := by
  have h3 : (ρ : S₃) ^ 3 = 1 := by decide
  have h4 : (ρ : S₃) ^ 4 = ρ := by decide
  refine Subtype.ext ?_
  rw [Subalgebra.coe_mul, coe_principalS₃, smul_mul_smul_comm, map_pow]
  have hx : (1 + of ℤ_[2] S₃ ρ + of ℤ_[2] S₃ ρ ^ 2) * (1 + of ℤ_[2] S₃ ρ + of ℤ_[2] S₃ ρ ^ 2) =
      (3 : ℤ_[2]) • (1 + of ℤ_[2] S₃ ρ + of ℤ_[2] S₃ ρ ^ 2) := by
    have h3' : of ℤ_[2] S₃ ρ ^ 3 = 1 := by rw [← map_pow, h3, map_one]
    have h4' : of ℤ_[2] S₃ ρ ^ 4 = of ℤ_[2] S₃ ρ := by rw [← map_pow, h4]
    generalize of ℤ_[2] S₃ ρ = x at h3' h4'
    have : (1 + x + x ^ 2) * (1 + x + x ^ 2) = 1 + 2 * x + 3 * x ^ 2 + 2 * x ^ 3 + x ^ 4 := by
      noncomm_ring
    rw [this, h3', h4', Algebra.smul_def, map_ofNat]
    noncomm_ring
  rw [hx, smul_smul]
  congr 1
  linear_combination u * hu

/-- The reduction of `(1 + ρ + ρ²)/3` in `𝔽₂[S₃]` is the block `1 + ρ + ρ²`. -/
theorem centerMapRingHom_toZMod_principalS₃ (hu : 3 * u = 1) :
    centerMapRingHom S₃ PadicInt.toZMod (principalS₃ u) = blockOneS₃ := by
  have hu' : PadicInt.toZMod u = 1 := by
    have := congr_arg PadicInt.toZMod hu
    rw [map_mul, map_one, map_ofNat] at this
    revert this
    generalize PadicInt.toZMod u = a
    revert a
    decide
  refine Subtype.ext ?_
  rw [coe_centerMapRingHom, coe_principalS₃, coe_blockOneS₃]
  rw [Algebra.smul_def, map_mul, map_add, map_add, map_one, coe_algebraMap, Function.comp_apply]
  simp [hu', of_apply, ← one_def]

/-- `(1 + ρ + ρ²)/3` is a block idempotent of `ℤ₂[S₃]`. -/
theorem isBlockIdempotent_principalS₃ (hu : 3 * u = 1) : IsBlockIdempotent (principalS₃ u) := by
  rw [← isBlockIdempotent_centerMapRingHom_toZMod_iff (isIdempotentElem_principalS₃ hu),
    centerMapRingHom_toZMod_principalS₃ hu]
  exact isBlockIdempotent_blockOneS₃

/-- `(2 - ρ - ρ²)/3 = 1 - (1 + ρ + ρ²)/3` in `ℤ₂[S₃]`. -/
theorem smul_two_sub_ρ_sub_ρ_sq (hu : 3 * u = 1) :
    u • (2 - of ℤ_[2] S₃ ρ - of ℤ_[2] S₃ (ρ ^ 2)) =
      ((1 - principalS₃ u : Subalgebra.center ℤ_[2] (MonoidAlgebra ℤ_[2] S₃)) :
        MonoidAlgebra ℤ_[2] S₃) := by
  have h : u • (3 : MonoidAlgebra ℤ_[2] S₃) = 1 := by
    rw [Algebra.smul_def, ← map_ofNat (algebraMap ℤ_[2] (MonoidAlgebra ℤ_[2] S₃)), ← map_mul,
      mul_comm, hu, map_one]
  rw [Subalgebra.coe_sub, Subalgebra.coe_one, coe_principalS₃]
  refine eq_sub_of_add_eq ?_
  rw [← smul_add]
  refine Eq.trans (congrArg (u • ·) ?_) h
  noncomm_ring
  norm_num

/-- `1 - (1 + ρ + ρ²)/3 = (2 - ρ - ρ²)/3` is a block idempotent of `ℤ₂[S₃]`. -/
theorem isBlockIdempotent_one_sub_principalS₃ (hu : 3 * u = 1) :
    IsBlockIdempotent (1 - principalS₃ u) := by
  refine (isBlockIdempotent_centerMapRingHom_toZMod_iff
    (isIdempotentElem_principalS₃ hu).one_sub).1 ?_
  convert isBlockIdempotent_blockTwoS₃
  refine Subtype.ext ?_
  have h2 := congrArg Subtype.val blockOneS₃_add_blockTwoS₃
  rw [Subalgebra.coe_add, Subalgebra.coe_one] at h2
  have h3 : ((1 - principalS₃ u : Subalgebra.center ℤ_[2] (MonoidAlgebra ℤ_[2] S₃)) :
      MonoidAlgebra ℤ_[2] S₃) = 1 - principalS₃ u := Subalgebra.coe_sub _ _
  refine (coe_centerMapRingHom _ _ _).trans ((congrArg (mapRingHom S₃ PadicInt.toZMod) h3).trans ?_)
  rw [map_sub, map_one, ← coe_centerMapRingHom, centerMapRingHom_toZMod_principalS₃ hu]
  exact sub_eq_of_eq_add' h2.symm

/-- `|S₃|₂ = 2`. -/
theorem ordProj_card_S₃ : ordProj[2] (Nat.card S₃) = 2 := by
  rw [PrincipalBlockDefectExamples.factorization_card_two, pow_one]

/-- The standard representation of `S₃` over `ℚ₂` is absolutely irreducible. -/
theorem isAbsolutelyIrreducible_standardRepresentation :
    (standardRepresentation ℚ_[2] (Fin 3)).IsAbsolutelyIrreducible :=
  (isIrreducible_standardRepresentation_fin_three
    (by norm_num)).isAbsolutelyIrreducible_of_algebraMap_intertwiningMap_surjective
      bijective_algebraMap_intertwiningMap_standardRepresentation_fin_three.2

/-- `(1 + ρ + ρ²)/3` acts on a representation over `ℚ₂` as `(1 + σ(ρ) + σ(ρ²))/3`. -/
theorem asAlgebraHom_principalS₃ {W : Type*} [AddCommGroup W] [Module ℚ_[2] W]
    (σ : Representation ℚ_[2] S₃ W) (u : ℤ_[2]) :
    σ.asAlgebraHom (centerMapRingHom S₃ (algebraMap ℤ_[2] ℚ_[2]) (principalS₃ u)) =
      algebraMap ℤ_[2] ℚ_[2] u • (1 + σ ρ + σ (ρ ^ 2)) := by
  rw [coe_centerMapRingHom, coe_principalS₃, Algebra.smul_def, map_mul, map_add, map_add, map_one,
    coe_algebraMap, Function.comp_apply]
  simp [one_def, mul_add, single_mul_single, Representation.asAlgebraHom_single, smul_add]

/-- `(2 - ρ - ρ²)/3` acts nontrivially on the standard representation, with trace `2`. -/
theorem asAlgebraHom_standardRepresentation_ne_zero (u : ℤ_[2]) :
    (standardRepresentation ℚ_[2] (Fin 3)).asAlgebraHom
      (centerMapRingHom S₃ (algebraMap ℤ_[2] ℚ_[2]) (1 - principalS₃ u)) ≠ 0 := by
  intro h
  have h1 : (standardRepresentation ℚ_[2] (Fin 3)).character 1 = 2 :=
    char_standardRepresentation_fin_three_one _
  have hr : (standardRepresentation ℚ_[2] (Fin 3)).character ρ = -1 :=
    char_standardRepresentation_fin_three_finRotate _
  have hr2 : (standardRepresentation ℚ_[2] (Fin 3)).character (ρ ^ 2) = -1 := by
    rw [char_standardRepresentation_fin_three]
    simp +decide
  rw [coe_centerMapRingHom, Subalgebra.coe_sub, Subalgebra.coe_one, map_sub, map_one,
    ← coe_centerMapRingHom, map_sub, map_one, asAlgebraHom_principalS₃] at h
  have ht := congrArg (LinearMap.trace ℚ_[2] _) h
  rw [Representation.character, map_one] at h1
  rw [Representation.character] at hr hr2
  rw [map_sub, map_smul, map_add, map_add, h1, hr, hr2, map_zero] at ht
  norm_num at ht

/-- **Check.** The block `(2 - ρ - ρ²)/3` of `ℤ₂[S₃]` has defect group `1`, since it contains the
standard representation, whose degree `2` is divisible by `|S₃|₂ = 2`. -/
theorem isDefectGroup_one_sub_principalS₃_bot (hu : 3 * u = 1) :
    IsDefectGroup (ResidueField ℤ_[2]) 2
      (centerMapRingHom S₃ (residue ℤ_[2]) (1 - principalS₃ u) :
        MonoidAlgebra (ResidueField ℤ_[2]) S₃) ⊥ := by
  rw [(isBlockIdempotent_one_sub_principalS₃
    hu).isDefectGroup_bot_iff_ordProj_dvd_finrank_of_isAbsolutelyIrreducible
      isAbsolutelyIrreducible_standardRepresentation
      (asAlgebraHom_standardRepresentation_ne_zero u),
    ordProj_card_S₃, finrank_augmentationSubrepresentation, Fintype.card_fin]

/-- **Check.** The standard representation is the only irreducible representation over `ℚ₂` in the
block `(2 - ρ - ρ²)/3`. -/
theorem nonempty_equiv_standardRepresentation (hu : 3 * u = 1) {W : Type*} [AddCommGroup W]
    [Module ℚ_[2] W] {ψ : Representation ℚ_[2] S₃ W} (hψ : ψ.IsIrreducible)
    (h : ψ.asAlgebraHom (centerMapRingHom S₃ (algebraMap ℤ_[2] ℚ_[2]) (1 - principalS₃ u)) ≠ 0) :
    Nonempty (ψ.Equiv (standardRepresentation ℚ_[2] (Fin 3))) :=
  (isBlockIdempotent_one_sub_principalS₃ hu).nonempty_equiv_of_isDefectGroup_bot
    isAbsolutelyIrreducible_standardRepresentation (asAlgebraHom_standardRepresentation_ne_zero u)
    (isDefectGroup_one_sub_principalS₃_bot hu) hψ h

/-- **Check.** The trivial subgroup is not a defect group of the block `(1 + ρ + ρ²)/3` of
`ℤ₂[S₃]`, since it contains the trivial representation, whose degree `1` is not divisible by
`|S₃|₂ = 2`. -/
theorem not_isDefectGroup_principalS₃_bot (hu : 3 * u = 1) :
    ¬ IsDefectGroup (ResidueField ℤ_[2]) 2
      (centerMapRingHom S₃ (residue ℤ_[2]) (principalS₃ u) :
        MonoidAlgebra (ResidueField ℤ_[2]) S₃) ⊥ := by
  have hu' : (3 : ℚ_[2]) * algebraMap ℤ_[2] ℚ_[2] u = 1 := by
    rw [← map_ofNat (algebraMap ℤ_[2] ℚ_[2]), ← map_mul, hu, map_one]
  rw [(isBlockIdempotent_principalS₃
    hu).isDefectGroup_bot_iff_ordProj_dvd_finrank_of_isAbsolutelyIrreducible (K := ℚ_[2])
      (χ := Representation.trivial ℚ_[2] S₃ ℚ_[2])
      (Representation.isAbsolutelyIrreducible_of_finrank_eq_one _ (finrank_self _)) ?_,
    ordProj_card_S₃, finrank_self]
  · decide
  · intro h
    rw [asAlgebraHom_principalS₃] at h
    have h1 := congrArg (fun T ↦ T (1 : ℚ_[2])) h
    simp only [Representation.trivial_apply, LinearMap.smul_apply, LinearMap.add_apply,
      one_apply_eq_self, LinearMap.zero_apply, smul_eq_mul] at h1
    exact one_ne_zero (hu'.symm.trans (by linear_combination h1))

end TauCeti.Examples.DefectZeroOrdinary
