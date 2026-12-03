/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.SubgroupCharSum
public import TauCeti.RepresentationTheory.CharacterTable.CentralIdempotent

import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Annihilators of character sums and primitive central idempotents

For a representation `ρ` of a finite group `G` over a field `k`, this file gives a trace formula
for `(a * characterSum ρ).coeff g`, characterizes the elements `a : k[G]` annihilating
`characterSum ρ` or `primitiveCentralIdempotent ρ` when `ρ` is irreducible, and specializes to
subgroup character sums `TauCeti.subgroupCharSum χ H`:

* `Representation.mul_characterSum_coeff`: `(a * characterSum ρ).coeff g = Tr(ρ(g⁻¹) ∘ ρ(a))`.
* `Representation.mul_primitiveCentralIdempotent_eq_zero_iff` and
  `Representation.mul_characterSum_eq_zero_iff`: for irreducible `ρ` over an algebraically closed
  field with `|G|` invertible, annihilating `primitiveCentralIdempotent ρ` or `characterSum ρ` is
  equivalent to `ρ.asAlgebraHom a = 0`.
* `Representation.asAlgebraHom_subgroupCharSum_eq_zero_iff`: in characteristic zero,
  `ρ.asAlgebraHom (subgroupCharSum χ H) = 0` iff `∑ h : H, χ h * ρ.character h = 0`.
* `Representation.subgroupCharSum_mul_characterSum_eq_zero`,
  `Representation.subgroupCharSum_mul_primitiveCentralIdempotent_eq_zero`, and
  `Representation.subgroupCharSum_mul_primitiveCentralIdempotent_eq_zero_iff`: vanishing criteria
  for multiplying a subgroup character sum with `characterSum ρ` or `primitiveCentralIdempotent ρ`.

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

open TauCeti TauCeti.Representation

section TraceCoeff

variable {k G V : Type*} [Field k] [Group G] [Fintype G]
  [AddCommGroup V] [Module k V] (ρ : Representation k G V)

/-- **Trace formula for multiplication by a character sum.** For any `a : k[G]` and `g : G`, the
coefficient of `g` in `a * characterSum ρ` is `Tr(ρ(g⁻¹) ∘ ρ(a))`. -/
theorem mul_characterSum_coeff (a : k[G]) (g : G) :
    (a * characterSum ρ).coeff g = LinearMap.trace k V (ρ g⁻¹ * ρ.asAlgebraHom a) := by
  classical
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ fun _ ↦ by simp,
    ρ.trace_mul_asAlgebraHom_eq_sum a g⁻¹]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_eq_mul, characterSum_coeff, mul_inv_rev, inv_inv]

/-- Any group-algebra element acting as zero on `ρ` annihilates `characterSum ρ`. -/
theorem mul_characterSum_eq_zero_of_asAlgebraHom_eq_zero {a : k[G]}
    (ha : ρ.asAlgebraHom a = 0) : a * characterSum ρ = 0 := by
  ext g
  simp [mul_characterSum_coeff, ha]

/-- Any group-algebra element acting as zero on `ρ` annihilates `primitiveCentralIdempotent ρ`. -/
theorem mul_primitiveCentralIdempotent_eq_zero_of_asAlgebraHom_eq_zero {a : k[G]}
    (ha : ρ.asAlgebraHom a = 0) : a * primitiveCentralIdempotent ρ = 0 := by
  rw [← primitiveCentralIdempotentCenter_coe, primitiveCentralIdempotentCenter_eq_smul,
    SetLike.val_smul, characterSumCenter_coe, mul_smul_comm,
    mul_characterSum_eq_zero_of_asAlgebraHom_eq_zero ρ ha, smul_zero]

end TraceCoeff

section Irreducible

variable {k G V : Type*} [Field k] [Group G] [Fintype G]
  [AddCommGroup V] [Module k V] [IsAlgClosed k] [Invertible (Nat.card G : k)]
  (ρ : Representation k G V) [ρ.IsIrreducible]

/-- Over an algebraically closed field with `|G|` invertible, `a : k[G]` annihilates
`primitiveCentralIdempotent ρ` iff it acts as zero on the irreducible `ρ`. -/
theorem mul_primitiveCentralIdempotent_eq_zero_iff {a : k[G]} :
    a * primitiveCentralIdempotent ρ = 0 ↔ ρ.asAlgebraHom a = 0 := by
  refine ⟨fun h ↦ ?_, mul_primitiveCentralIdempotent_eq_zero_of_asAlgebraHom_eq_zero ρ⟩
  have hmap := congrArg ρ.asAlgebraHom h
  simp only [map_mul, asAlgebraHom_primitiveCentralIdempotent,
    Nonempty.intro (Representation.Equiv.refl ρ), ↓reduceIte, ← Module.End.one_eq_id, mul_one,
    map_zero] at hmap
  exact hmap

/-- Over an algebraically closed field with `|G|` invertible, `a : k[G]` annihilates
`characterSum ρ` iff it acts as zero on the irreducible `ρ`. -/
theorem mul_characterSum_eq_zero_iff {a : k[G]} :
    a * characterSum ρ = 0 ↔ ρ.asAlgebraHom a = 0 := by
  refine ⟨fun h ↦ (mul_primitiveCentralIdempotent_eq_zero_iff ρ).mp ?_,
    mul_characterSum_eq_zero_of_asAlgebraHom_eq_zero ρ⟩
  rw [← primitiveCentralIdempotentCenter_coe, primitiveCentralIdempotentCenter_eq_smul,
    SetLike.val_smul, characterSumCenter_coe, mul_smul_comm, h, smul_zero]

end Irreducible

section SubgroupCharSum

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V)

/-- Dividing `ρ.asAlgebraHom (subgroupCharSum χ H)` by `|H|` yields an idempotent endomorphism
(when `|H| = 0` in `k`, the scalar is `0⁻¹ = 0`, which is also idempotent). -/
theorem isIdempotentElem_inv_natCard_smul_asAlgebraHom_subgroupCharSum
    (χ : G →* k) (H : Subgroup G) [Fintype H] :
    IsIdempotentElem ((Nat.card H : k)⁻¹ • ρ.asAlgebraHom (subgroupCharSum χ H)) := by
  by_cases hH : (Nat.card H : k) = 0
  · simpa only [hH, inv_zero, zero_smul] using IsIdempotentElem.zero
  · rw [IsIdempotentElem, smul_mul_smul_comm, ← map_mul, subgroupCharSum_mul_self, map_nsmul,
      ← Nat.cast_smul_eq_nsmul k, smul_smul, mul_assoc, inv_mul_cancel₀ hH, mul_one]

/-- The trace of `subgroupCharSum χ H` acting on `ρ` is `∑ h : H, χ h * ρ.character h`. -/
theorem trace_asAlgebraHom_subgroupCharSum (χ : G →* k) (H : Subgroup G) [Fintype H] :
    LinearMap.trace k V (ρ.asAlgebraHom (subgroupCharSum χ H)) =
      ∑ h : H, χ (h : G) * ρ.character (h : G) := by
  rw [subgroupCharSum_def, map_sum, map_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [map_smul, map_smul, MonoidAlgebra.of_apply, _root_.Representation.asAlgebraHom_single_one,
    smul_eq_mul]
  rfl

/-- Over a field of characteristic zero, `subgroupCharSum χ H` acts as zero on a finite-dimensional
representation `ρ` iff `∑ h : H, χ h * ρ.character h = 0`. -/
theorem asAlgebraHom_subgroupCharSum_eq_zero_iff [CharZero k] [FiniteDimensional k V]
    (χ : G →* k) (H : Subgroup G) [Fintype H] :
    ρ.asAlgebraHom (subgroupCharSum χ H) = 0 ↔
      ∑ h : H, χ (h : G) * ρ.character (h : G) = 0 := by
  have hH : (Nat.card H : k) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  refine ⟨fun h ↦ by rw [← trace_asAlgebraHom_subgroupCharSum, h, map_zero], fun hsum ↦ ?_⟩
  set P : Module.End k V := (Nat.card H : k)⁻¹ • ρ.asAlgebraHom (subgroupCharSum χ H)
  have hP : IsIdempotentElem P :=
    isIdempotentElem_inv_natCard_smul_asAlgebraHom_subgroupCharSum ρ χ H
  have htr : LinearMap.trace k V P = 0 := by
    rw [map_smul, trace_asAlgebraHom_subgroupCharSum, hsum, smul_zero]
  rw [LinearMap.trace_eq_finrank_range_of_isIdempotentElem hP, Nat.cast_eq_zero] at htr
  have hP0 : P = 0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp htr)
  exact (smul_eq_zero.mp hP0).resolve_left (inv_ne_zero hH)

/-- In characteristic zero, `∑ h : H, χ h * ρ.character h = 0` implies
`subgroupCharSum χ H * characterSum ρ = 0` in `k[G]`. -/
theorem subgroupCharSum_mul_characterSum_eq_zero [CharZero k] [Fintype G] [FiniteDimensional k V]
    (χ : G →* k) (H : Subgroup G) [Fintype H]
    (hsum : ∑ h : H, χ (h : G) * ρ.character (h : G) = 0) :
    subgroupCharSum χ H * characterSum ρ = 0 :=
  mul_characterSum_eq_zero_of_asAlgebraHom_eq_zero ρ
    ((asAlgebraHom_subgroupCharSum_eq_zero_iff ρ χ H).mpr hsum)

/-- In characteristic zero, `∑ h : H, χ h * ρ.character h = 0` implies
`subgroupCharSum χ H * primitiveCentralIdempotent ρ = 0` in `k[G]`. -/
theorem subgroupCharSum_mul_primitiveCentralIdempotent_eq_zero [CharZero k] [Fintype G]
    [FiniteDimensional k V] (χ : G →* k) (H : Subgroup G) [Fintype H]
    (hsum : ∑ h : H, χ (h : G) * ρ.character (h : G) = 0) :
    subgroupCharSum χ H * primitiveCentralIdempotent ρ = 0 :=
  mul_primitiveCentralIdempotent_eq_zero_of_asAlgebraHom_eq_zero ρ
    ((asAlgebraHom_subgroupCharSum_eq_zero_iff ρ χ H).mpr hsum)

/-- Over an algebraically closed field of characteristic zero, `subgroupCharSum χ H` annihilates
`primitiveCentralIdempotent ρ` iff `∑ h : H, χ h * ρ.character h = 0`. -/
theorem subgroupCharSum_mul_primitiveCentralIdempotent_eq_zero_iff [CharZero k] [IsAlgClosed k]
    [Fintype G] [ρ.IsIrreducible] (χ : G →* k) (H : Subgroup G) [Fintype H] :
    subgroupCharSum χ H * primitiveCentralIdempotent ρ = 0 ↔
      ∑ h : H, χ (h : G) * ρ.character (h : G) = 0 := by
  have : Invertible (Nat.card G : k) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have : FiniteDimensional k V := ρ.asModuleEquiv.finiteDimensional
  rw [mul_primitiveCentralIdempotent_eq_zero_iff, asAlgebraHom_subgroupCharSum_eq_zero_iff]

end SubgroupCharSum

end Representation
