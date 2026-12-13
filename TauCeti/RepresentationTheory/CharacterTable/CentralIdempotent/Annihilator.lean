/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.SubgroupCharSum
public import TauCeti.RepresentationTheory.CharacterTable.CentralIdempotent

import TauCeti.RepresentationTheory.SubgroupCharSum

/-!
# Annihilators of character sums and primitive central idempotents

For a representation `ρ` of a finite group `G` over a field `k`, this file characterizes the
elements `a : k[G]` annihilating `TauCeti.Representation.characterSum ρ` or
`TauCeti.Representation.primitiveCentralIdempotent ρ`, and specializes the criterion to subgroup
character sums `TauCeti.subgroupCharSum χ H`:

* `Representation.mul_characterSum_eq_zero_of_asAlgebraHom_eq_zero` and
  `Representation.mul_primitiveCentralIdempotent_eq_zero_of_asAlgebraHom_eq_zero`: any element
  acting as zero on `ρ` annihilates `characterSum ρ` and `primitiveCentralIdempotent ρ`.
* `Representation.mul_primitiveCentralIdempotent_eq_zero_iff` and
  `Representation.mul_characterSum_eq_zero_iff`: for irreducible `ρ` over an algebraically closed
  field with `|G|` invertible, annihilating `primitiveCentralIdempotent ρ` or `characterSum ρ` is
  equivalent to `ρ.asAlgebraHom a = 0`.
* `Representation.subgroupCharSum_mul_characterSum_eq_zero`,
  `Representation.subgroupCharSum_mul_primitiveCentralIdempotent_eq_zero`, and
  `Representation.subgroupCharSum_mul_primitiveCentralIdempotent_eq_zero_iff`: vanishing criteria
  for multiplying a subgroup character sum with `characterSum ρ` or
  `primitiveCentralIdempotent ρ`.

## References

* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  file `src/Lib/LocalGL/Green/LabelCharacters.lean` (`New.hyperplaneSum_mul_labelIdem`),
  generalized from hyperplane fixer sums and Green's label idempotents on `GL_n(𝔽_q)` over `ℂ` to
  arbitrary finite groups, subgroups, multiplicative characters, and representations over a field.
-/

public section

open scoped MonoidAlgebra

namespace Representation

section Annihilator

variable {k G V : Type*} [Field k] [Group G] [Fintype G]
  [AddCommGroup V] [Module k V] (ρ : Representation k G V)

/-- Any group-algebra element acting as zero on `ρ` annihilates
`TauCeti.Representation.characterSum ρ`. -/
theorem mul_characterSum_eq_zero_of_asAlgebraHom_eq_zero {a : k[G]}
    (ha : ρ.asAlgebraHom a = 0) : a * TauCeti.Representation.characterSum ρ = 0 := by
  ext g
  simp [ρ.mul_characterSum_coeff, ha]

/-- Any group-algebra element acting as zero on `ρ` annihilates
`TauCeti.Representation.primitiveCentralIdempotent ρ`. -/
theorem mul_primitiveCentralIdempotent_eq_zero_of_asAlgebraHom_eq_zero {a : k[G]}
    (ha : ρ.asAlgebraHom a = 0) :
    a * TauCeti.Representation.primitiveCentralIdempotent ρ = 0 := by
  rw [ρ.primitiveCentralIdempotent_eq_smul, mul_smul_comm,
    ρ.mul_characterSum_eq_zero_of_asAlgebraHom_eq_zero ha, smul_zero]

end Annihilator

section Irreducible

variable {k G V : Type*} [Field k] [Group G] [Fintype G]
  [AddCommGroup V] [Module k V] [IsAlgClosed k] [Invertible (Nat.card G : k)]
  (ρ : Representation k G V) [ρ.IsIrreducible]

/-- Over an algebraically closed field with `|G|` invertible, `a : k[G]` annihilates
`TauCeti.Representation.primitiveCentralIdempotent ρ` iff it acts as zero on the irreducible
`ρ`. -/
theorem mul_primitiveCentralIdempotent_eq_zero_iff {a : k[G]} :
    a * TauCeti.Representation.primitiveCentralIdempotent ρ = 0 ↔ ρ.asAlgebraHom a = 0 := by
  refine ⟨fun h ↦ ?_, ρ.mul_primitiveCentralIdempotent_eq_zero_of_asAlgebraHom_eq_zero⟩
  have hmap := congrArg ρ.asAlgebraHom h
  simp only [map_mul, TauCeti.Representation.asAlgebraHom_primitiveCentralIdempotent,
    Nonempty.intro (Equiv.refl ρ), ↓reduceIte, ← Module.End.one_eq_id,
    mul_one, map_zero] at hmap
  exact hmap

/-- Over an algebraically closed field with `|G|` invertible, `a : k[G]` annihilates
`TauCeti.Representation.characterSum ρ` iff it acts as zero on the irreducible `ρ`. -/
theorem mul_characterSum_eq_zero_iff {a : k[G]} :
    a * TauCeti.Representation.characterSum ρ = 0 ↔ ρ.asAlgebraHom a = 0 := by
  refine ⟨fun h ↦ ρ.mul_primitiveCentralIdempotent_eq_zero_iff.mp ?_,
    ρ.mul_characterSum_eq_zero_of_asAlgebraHom_eq_zero⟩
  rw [ρ.primitiveCentralIdempotent_eq_smul, mul_smul_comm, h, smul_zero]

end Irreducible

section SubgroupCharSum

variable {k G V : Type*} [Field k] [Group G] [Fintype G]
  [AddCommGroup V] [Module k V] (ρ : Representation k G V)

/-- In characteristic zero, for finite-dimensional `ρ`, `∑ h : H, χ h * ρ.character h = 0` implies
`TauCeti.subgroupCharSum χ H * TauCeti.Representation.characterSum ρ = 0` in `k[G]`. -/
theorem subgroupCharSum_mul_characterSum_eq_zero [CharZero k] [FiniteDimensional k V]
    (χ : G →* k) (H : Subgroup G) [Fintype H]
    (hsum : ∑ h : H, χ (h : G) * ρ.character (h : G) = 0) :
    TauCeti.subgroupCharSum χ H * TauCeti.Representation.characterSum ρ = 0 :=
  ρ.mul_characterSum_eq_zero_of_asAlgebraHom_eq_zero
    ((TauCeti.asAlgebraHom_subgroupCharSum_eq_zero_iff χ H ρ).mpr hsum)

/-- In characteristic zero, for finite-dimensional `ρ`, `∑ h : H, χ h * ρ.character h = 0` implies
`TauCeti.subgroupCharSum χ H * TauCeti.Representation.primitiveCentralIdempotent ρ = 0` in
`k[G]`. -/
theorem subgroupCharSum_mul_primitiveCentralIdempotent_eq_zero [CharZero k]
    [FiniteDimensional k V] (χ : G →* k) (H : Subgroup G) [Fintype H]
    (hsum : ∑ h : H, χ (h : G) * ρ.character (h : G) = 0) :
    TauCeti.subgroupCharSum χ H * TauCeti.Representation.primitiveCentralIdempotent ρ = 0 :=
  ρ.mul_primitiveCentralIdempotent_eq_zero_of_asAlgebraHom_eq_zero
    ((TauCeti.asAlgebraHom_subgroupCharSum_eq_zero_iff χ H ρ).mpr hsum)

/-- Over an algebraically closed field of characteristic zero, for irreducible `ρ`,
`TauCeti.subgroupCharSum χ H` annihilates `TauCeti.Representation.primitiveCentralIdempotent ρ` iff
`∑ h : H, χ h * ρ.character h = 0`. -/
theorem subgroupCharSum_mul_primitiveCentralIdempotent_eq_zero_iff [CharZero k] [IsAlgClosed k]
    [ρ.IsIrreducible] (χ : G →* k) (H : Subgroup G) [Fintype H] :
    TauCeti.subgroupCharSum χ H * TauCeti.Representation.primitiveCentralIdempotent ρ = 0 ↔
      ∑ h : H, χ (h : G) * ρ.character (h : G) = 0 := by
  have : Invertible (Nat.card G : k) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have : FiniteDimensional k V := ρ.asModuleEquiv.finiteDimensional
  rw [ρ.mul_primitiveCentralIdempotent_eq_zero_iff,
    TauCeti.asAlgebraHom_subgroupCharSum_eq_zero_iff]

end SubgroupCharSum

end Representation
