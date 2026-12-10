/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.BCHGroup
public import TauCeti.Algebra.Lie.Graded.RestrictScalars

/-!
# BCH groups of positive-degree truncations

`TauCeti.BCHGroup.truncationMap` lifts the Lie transition
`TauCeti.PositiveDegrees.truncationMap` between nilpotent degree truncations via
`TauCeti.BCHGroup.map`. The laws `TauCeti.BCHGroup.truncationMap_refl` and
`TauCeti.BCHGroup.truncationMap_comp` give the identity and composition of these transitions.
-/

public section

namespace TauCeti.BCHGroup

variable {N R L : Type*} [AddCommMonoid N] [DecidableEq N] [CommRing R] [LieRing L]
  [LieAlgebra R L] [LieAlgebra ℚ L] [SMul ℚ R] [IsScalarTower ℚ R L]
  (d : PositiveDegrees N) (ℒ : N → Submodule R L) [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]

/-- The transition from the BCH group of the order-`l` Lie truncation to that of order
`k ≤ l`, induced by `PositiveDegrees.truncationMap`. -/
noncomputable def truncationMap {k l : ℕ} (h : k ≤ l) :
    BCHGroup (d.truncatedLie ℒ l) →* BCHGroup (d.truncatedLie ℒ k) :=
  map ((d.truncationMap ℒ h).restrictScalars ℚ)

/-- The BCH transition is induced by the rational restriction of the Lie algebra truncation map. -/
theorem truncationMap_eq_map {k l : ℕ} (h : k ≤ l) :
    truncationMap d ℒ h = map ((d.truncationMap ℒ h).restrictScalars ℚ) := (rfl)

/-- The BCH transition sends an exponential to the exponential of its Lie truncation. -/
@[simp]
theorem truncationMap_exp {k l : ℕ} (h : k ≤ l) (x : d.truncatedLie ℒ l) :
    truncationMap d ℒ h (exp x) = exp (d.truncationMap ℒ h x) := by
  simp [truncationMap]

/-- The logarithm of a BCH transition is the Lie truncation of the logarithm. -/
@[simp]
theorem log_truncationMap {k l : ℕ} (h : k ≤ l) (a : BCHGroup (d.truncatedLie ℒ l)) :
    log (truncationMap d ℒ h a) = d.truncationMap ℒ h (log a) := by
  simp [truncationMap]

/-- The kernel of a BCH transition is the subgroup of exponentials of the kernel of the Lie
transition. -/
theorem ker_truncationMap {k l : ℕ} (h : k ≤ l) :
    (truncationMap d ℒ h).ker =
      ((d.truncationMap ℒ h).ker.restrictScalars ℚ : LieSubalgebra ℚ _).bchSubgroup := by
  rw [truncationMap, ker_map]
  congr 1
  ext x
  simp

/-- An element is in the kernel of a BCH transition exactly when its logarithm is in the
kernel of the corresponding Lie transition. -/
theorem mem_ker_truncationMap_iff {k l : ℕ} (h : k ≤ l) {b : BCHGroup (d.truncatedLie ℒ l)} :
    b ∈ (truncationMap d ℒ h).ker ↔ log b ∈ (d.truncationMap ℒ h).ker := by
  rw [ker_truncationMap, LieSubalgebra.mem_bchSubgroup, LieIdeal.mem_toLieSubalgebra,
    LieSubmodule.mem_restrictScalars]

/-- On the successive Lie truncation kernel, exponential sends addition to multiplication. -/
noncomputable def expTruncationKernel (k : ℕ) :
    Multiplicative (d.truncationMap ℒ (Nat.le_succ k)).ker →*
      BCHGroup (d.truncatedLie ℒ (k + 1)) where
  toFun a := exp (a.toAdd : d.truncatedLie ℒ (k + 1))
  map_one' := exp_zero
  map_mul' a b := exp_add_of_lie_eq_zero
    (d.lie_eq_zero_of_mem_ker_truncationMap_succ ℒ k b.toAdd.property a.toAdd)

/-- The kernel homomorphism is the exponential of the underlying Lie element. -/
@[simp]
theorem expTruncationKernel_apply (k : ℕ)
    (a : Multiplicative (d.truncationMap ℒ (Nat.le_succ k)).ker) :
    expTruncationKernel d ℒ k a = exp (a.toAdd : d.truncatedLie ℒ (k + 1)) := (rfl)

/-- The image of the successive Lie truncation kernel under exponential is central. -/
theorem expTruncationKernel_commute (k : ℕ)
    (a : Multiplicative (d.truncationMap ℒ (Nat.le_succ k)).ker)
    (g : BCHGroup (d.truncatedLie ℒ (k + 1))) :
    Commute (expTruncationKernel d ℒ k a) g := by
  simpa only [expTruncationKernel_apply, exp_log] using
    (commute_exp_of_lie_eq_zero
      (d.lie_eq_zero_of_mem_ker_truncationMap_succ ℒ k a.toAdd.property (log g))).symm

/-- The logarithm of an element of the successive truncation kernel lies in the Lie center. -/
theorem log_mem_center_of_mem_truncationMap_ker_succ (k : ℕ)
    {b : BCHGroup (d.truncatedLie ℒ (k + 1))}
    (hb : b ∈ (truncationMap d ℒ (Nat.le_succ k)).ker) :
    log b ∈ LieAlgebra.center R (d.truncatedLie ℒ (k + 1)) :=
  d.ker_truncationMap_succ_le_center ℒ k ((mem_ker_truncationMap_iff d ℒ (Nat.le_succ k)).mp hb)

/-- Right multiplication by an element of the successive truncation kernel adds its logarithm. -/
theorem log_mul_of_right_mem_truncationMap_ker_succ (k : ℕ)
    (a : BCHGroup (d.truncatedLie ℒ (k + 1))) {b : BCHGroup (d.truncatedLie ℒ (k + 1))}
    (hb : b ∈ (truncationMap d ℒ (Nat.le_succ k)).ker) :
    log (a * b) = log a + log b := by
  have hz := d.lie_eq_zero_of_mem_ker_truncationMap_succ ℒ k
    ((mem_ker_truncationMap_iff d ℒ (Nat.le_succ k)).mp hb) (log a)
  apply exp.injective
  simp only [exp_log, exp_add_of_lie_eq_zero hz]

/-- BCH transitions are surjective. -/
theorem truncationMap_surjective {k l : ℕ} (h : k ≤ l) :
    Function.Surjective (truncationMap d ℒ h) := by
  apply map_surjective
  simpa only [Function.Surjective, LieHom.restrictScalars_apply] using
    d.truncationMap_surjective ℒ h

/-- The BCH transition at equal orders is the identity. -/
@[simp]
theorem truncationMap_refl (k : ℕ) :
    truncationMap d ℒ (le_refl k) = MonoidHom.id (BCHGroup (d.truncatedLie ℒ k)) := by
  rw [truncationMap, PositiveDegrees.truncationMap_refl, LieHom.restrictScalars_id, map_id]

/-- Two successive BCH transitions compose to the direct transition. -/
@[simp]
theorem truncationMap_comp {k l m : ℕ} (hkl : k ≤ l) (hlm : l ≤ m) :
    (truncationMap d ℒ hkl).comp (truncationMap d ℒ hlm) =
      truncationMap d ℒ (hkl.trans hlm) := by
  rw [truncationMap, truncationMap, truncationMap, ← map_comp, ← LieHom.restrictScalars_comp,
    PositiveDegrees.truncationMap_comp]

variable {L' : Type*} [LieRing L'] [LieAlgebra ℚ L']

/-- Over `ℚ`, the Lie truncation itself induces the BCH transition. -/
theorem truncationMap_eq_map_rat (ℒ' : N → Submodule ℚ L')
    [GradedLieAlgebra ℒ'] [IsPositiveGrading d ℒ'] {k l : ℕ} (h : k ≤ l) :
    truncationMap d ℒ' h = map (d.truncationMap ℒ' h) := by
  rw [truncationMap_eq_map, LieHom.restrictScalars_self]

end TauCeti.BCHGroup

namespace TauCeti.PositiveDegrees

variable {N R L : Type*} [AddCommMonoid N] [DecidableEq N] [CommRing R] [SMul ℚ R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  (d : PositiveDegrees N) (ℒ : N → Submodule R L) [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]

/-- The logarithm of a BCH element over `ℚ`, compared with the Lie truncation over `R`,
commutes with transitions to lower orders. -/
theorem truncationMap_bchLog {k l : ℕ} (h : k ≤ l)
    (g : BCHGroup (d.truncatedLie (fun n => (ℒ n).restrictScalars ℚ) l)) :
    d.truncationMap ℒ h (d.truncatedRestrictScalarsEquiv (R := ℚ) ℒ l (BCHGroup.log g)) =
      d.truncatedRestrictScalarsEquiv (R := ℚ) ℒ k
        (BCHGroup.log (BCHGroup.truncationMap d (fun n => (ℒ n).restrictScalars ℚ) h g)) := by
  simpa only [BCHGroup.log_truncationMap, LieHom.comp_apply, LieHom.restrictScalars_apply,
    LieEquiv.coe_toLieHom] using
    (LieHom.congr_fun (d.truncatedRestrictScalarsEquiv_comp_truncationMap ℒ h)
      (BCHGroup.log g)).symm

end TauCeti.PositiveDegrees
