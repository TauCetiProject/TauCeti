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
    log (a * b) = log a + log b :=
  log_mul_of_right_log_mem_center (log_mem_center_of_mem_truncationMap_ker_succ d ℒ k hb)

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

/-- The finite-order BCH map of the graded degree quotient factors through the source
truncation at the quotient order. -/
theorem map_truncation_factor (k l a : ℕ) (hka : k ≤ a) (hla : l ≤ a) :
    map (((GradedLieHom.truncation d ℒ k).restrictScalars ℚ).truncatedMap l
        (PositiveDegreeMap.id_modulus l).le) ∘
        truncationMap d (fun n => (ℒ n).restrictScalars ℚ) hla =
      map
        ((d.truncatedRestrictScalarsEquiv (R := ℚ) (d.truncatedGrading ℒ k) l).symm.toLieHom.comp
          (((d.degreeIdeal (d.truncatedGrading ℒ k) l).mkQ.restrictScalars ℚ).comp
            (d.truncatedRestrictScalarsEquiv (R := ℚ) ℒ k).toLieHom)) ∘
        truncationMap d (fun n => (ℒ n).restrictScalars ℚ) hka := by
  funext g
  apply log.injective
  obtain ⟨x, hx⟩ := (d.degreeIdeal (fun n => (ℒ n).restrictScalars ℚ) a).surjective_mkQ
    (log g)
  simp only [Function.comp_apply, log_map, log_truncationMap,
    ← hx, PositiveDegrees.truncationMap_mk, LieIdeal.mkQ_apply, GradedLieHom.truncatedMap_mk,
    GradedLieHom.restrictScalars_apply, GradedLieHom.truncation_apply, LieHom.comp_apply,
    PositiveDegrees.truncatedRestrictScalarsEquiv_mk,
    PositiveDegrees.truncatedRestrictScalarsEquiv_symm_mk, LieHom.restrictScalars_apply,
    LieEquiv.coe_toLieHom]

/-- At the retained order, the finite-order BCH map of the graded degree quotient
is injective. -/
theorem map_truncation_injective (k : ℕ) :
    Function.Injective (map (((GradedLieHom.truncation d ℒ k).restrictScalars ℚ).truncatedMap
      k (a := k) (PositiveDegreeMap.id_modulus k).le)) := by
  have hbot : d.degreeIdeal (d.truncatedGrading ℒ k) k = ⊥ := by
    apply LieSubmodule.toSubmodule_injective
    simpa [PositiveDegrees.degreeSubmodule_def] using
      fun n hn => d.truncatedGrading_eq_bot ℒ (n := n) (k := k) hn
  have hmk : Function.Injective (d.degreeIdeal (d.truncatedGrading ℒ k) k).mkQ :=
    (LieHom.ker_eq_bot _).mp (by rw [LieIdeal.mkQ_ker, hbot])
  have hfactor := map_truncation_factor d ℒ k k k le_rfl le_rfl
  intro x y he
  have hf := fun z => congrFun hfactor z
  simp only [truncationMap_refl, Function.comp_apply, MonoidHom.id_apply] at hf
  rw [hf, hf] at he
  apply log.injective
  exact (d.truncatedRestrictScalarsEquiv (R := ℚ) ℒ k).injective
    (hmk ((d.truncatedRestrictScalarsEquiv (R := ℚ) (d.truncatedGrading ℒ k) k).symm.injective
      (by simpa only [log_map, LieHom.comp_apply, LieHom.restrictScalars_apply,
        LieEquiv.coe_toLieHom] using congrArg log he)))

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

omit [SMul ℚ R] [LieAlgebra ℚ L] [IsScalarTower ℚ R L] in
/-- A nonidentity element of the truncated group requires a surviving nonzero degree. -/
theorem nonempty_cutoff_sdiff_zero_of_ne_one {k : ℕ} {a : BCHGroup (d.truncatedLie ℒ k)}
    (ha : a ≠ 1) :
    (d.cutoff k \ {0}).Nonempty := by
  have hlog : BCHGroup.log a ≠ 0 := fun hz => ha <| by
    rw [← BCHGroup.exp_log a, hz, BCHGroup.exp_zero]
  have hdec : DirectSum.decompose (d.truncatedGrading ℒ k) (BCHGroup.log a) ≠ 0 := fun hz =>
    hlog <| (DirectSum.decompose (d.truncatedGrading ℒ k)).injective <|
      hz.trans (DirectSum.decompose_zero _).symm
  obtain ⟨n, hn⟩ := DFinsupp.ne_iff.mp hdec
  refine ⟨n, d.mem_cutoff_sdiff_zero_of_truncatedGrading_ne_bot ℒ fun hbot => hn ?_⟩
  exact Subtype.ext <| (Submodule.mem_bot R).mp
    (hbot ▸ (DirectSum.decompose (d.truncatedGrading ℒ k) (BCHGroup.log a) n).property)

end TauCeti.PositiveDegrees
