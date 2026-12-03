/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.PositiveMonoid.Levi

/-!
# Checks: the Levi positive monoid, its extension and the Levi character

Let `O` be a discrete valuation ring with fraction field `L`, `ϖ` the image of a uniformizer `π`,
and `K` the maximal ideal. Take for `G` the Levi `GL₂ × GL₂ ⊆ GL₄` of the Siegel parabolic, the
block diagonal matrices for the two blocks of size two, embedded by inclusion, and for `z` the
central Siegel element `u₂ = ν(ϖ) = diag(ϖ, ϖ, 1, 1)`.

* For `Q` the Siegel parabolic itself and `λ = (1, 1, 0, 0)`, reversed within each block of size
  two, the Levi character sends `u₂` to `ϖ ^ 2` and `u₂⁻¹` to `ϖ ^ (-2)`.
* For `Q` with the three blocks `{0, 1}`, `{2}`, `{3}`, the monoid `Δ^Q` contains `u₂⁻¹` but not
  the inverse of the positive partial cocharacter `ν(ϖ) = diag(ϖ, ϖ, ϖ, 1)`: inverting `u₂` does
  not invert every positive element. Indeed `u₂ ^ k ν(ϖ)⁻¹ = diag(ϖ ^ (k - 1), ϖ ^ (k - 1), ϖ⁻¹, 1)`
  would lie in the positive parahoric monoid, so that by
  `TauCeti.exists_eq_zpow_smul_map_of_mem_positiveParahoricMonoid` it is `ϖ ^ c • h` with `h`
  integral and `h 3 3` a unit modulo `K`; but the last two diagonal entries give
  `h 3 3 = π * h 2 2`.
-/

public section

open Matrix IsLocalRing Submonoid

namespace TauCeti.Examples.PositiveParahoricLevi

/-- The ranking of `Fin 4` into the two blocks of size two of the Siegel parabolic. -/
abbrev siegel (i : Fin 4) : ℕ := (i : ℕ) / 2

/-- The Siegel cocharacter `(1, 1, 0, 0)`, with exponent `1` on the first block of size two. -/
abbrev siegelExponent (c : ℕ) : ℤ := if c = 0 then 1 else 0

theorem antitone_siegelExponent : Antitone siegelExponent := fun c d hcd ↦ by
  unfold siegelExponent
  split_ifs <;> omega

variable {O L : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field L]
  [Algebra O L] [IsFractionRing O L] {π : O} (hπ : Irreducible π) {ϖ : Lˣ}
  (hϖ : algebraMap O L π = ϖ)

variable (ϖ) in
/-- The central Siegel element `u₂ = diag(ϖ, ϖ, 1, 1)` of the Levi `GL₂ × GL₂`. -/
abbrev siegelElement : leviSubgroup siegel L :=
  ⟨blockCocharacter siegel ϖ siegelExponent, by
    rw [blockCocharacter_def]
    exact diagGL_mem_leviSubgroup _ _⟩

/-- The Siegel element is central in the Levi. -/
theorem commute_siegelElement (g : leviSubgroup siegel L) : Commute (siegelElement ϖ) g :=
  Subtype.ext (commute_blockCocharacter g.property ϖ siegelExponent).eq

/-! ### The Levi character for the Siegel parabolic -/

omit [IsFractionRing O L] in
theorem siegelElement_mem :
    siegelElement ϖ ∈
      (positiveParahoricMonoid siegel (maximalIdeal O) ϖ).comap (leviSubgroup siegel L).subtype :=
  blockCocharacter_mem_positiveParahoricMonoid ϖ antitone_siegelExponent

include hπ hϖ

/-- For `λ = (1, 1, 0, 0)` reversed within each block of size two, the Levi character sends the
Siegel element `u₂` to `ϖ ^ 2`. -/
example :
    positiveParahoricLeviCharacter siegel (maximalIdeal O) (ringJacobson_eq_maximalIdeal O).ge hπ
        hϖ (leviSubgroup siegel L).subtype siegelElement_mem (fun g _ ↦ commute_siegelElement g)
        (fun _ : Unit ↦ ϖ) (fun _ i ↦ ![1, 1, 0, 0] (finAddFlip (m := 2) (n := 2) (Fin.rev i)))
        (inclusion le_adjoinInv ⟨siegelElement ϖ, siegelElement_mem⟩) = ϖ ^ 2 := by
  -- The block exchange sends `3` to `1` and `2` to `0`.
  have h₃ : finAddFlip (m := 2) (n := 2) 3 = 1 := by decide
  have h₂ : finAddFlip (m := 2) (n := 2) 2 = 0 := by decide
  simp [antitone_siegelExponent, dotProduct, Fin.sum_univ_four, h₃, h₂]

/-- For `λ = (1, 1, 0, 0)` reversed within each block of size two, the Levi character sends the
inverse `u₂⁻¹` of the Siegel element to `ϖ ^ (-2)`. -/
example :
    positiveParahoricLeviCharacter siegel (maximalIdeal O) (ringJacobson_eq_maximalIdeal O).ge hπ
        hϖ (leviSubgroup siegel L).subtype siegelElement_mem (fun g _ ↦ commute_siegelElement g)
        (fun _ : Unit ↦ ϖ) (fun _ i ↦ ![1, 1, 0, 0] (finAddFlip (m := 2) (n := 2) (Fin.rev i)))
        ⟨(siegelElement ϖ)⁻¹, inv_mem_adjoinInv⟩ = ϖ ^ (-2 : ℤ) := by
  have h₃ : finAddFlip (m := 2) (n := 2) 3 = 1 := by decide
  have h₂ : finAddFlip (m := 2) (n := 2) 2 = 0 := by decide
  simp [antitone_siegelExponent, dotProduct, Fin.sum_univ_four, h₃, h₂]

omit hπ hϖ

/-! ### Inverting `u₂` does not invert the other positive elements -/

/-- The ranking of `Fin 4` into the three blocks `{0, 1}`, `{2}` and `{3}`. -/
abbrev threeBlocks : Fin 4 → Fin 3 := ![0, 0, 1, 2]

theorem antitone_siegel_threeBlocks : Antitone ![(1 : ℤ), 0, 0] := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp_all

theorem antitone_partial_threeBlocks : Antitone ![(1 : ℤ), 1, 0] := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp_all

/-- In the blocks of `threeBlocks`, the Siegel element is `ν(ϖ)` for the cocharacter `(1, 0, 0)`. -/
theorem coe_siegelElement_eq :
    ((siegelElement ϖ : leviSubgroup siegel L) : GL (Fin 4) L) =
      blockCocharacter threeBlocks ϖ ![1, 0, 0] := by
  rw [blockCocharacter_def]
  exact (blockCocharacter_def ϖ siegelExponent).trans
    (congrArg diagGL (funext fun i ↦ by fin_cases i <;> rfl))

omit [IsFractionRing O L] in
theorem siegelElement_mem_threeBlocks :
    siegelElement ϖ ∈
      (positiveParahoricMonoid threeBlocks (maximalIdeal O) ϖ).comap
        (leviSubgroup siegel L).subtype := by
  rw [mem_comap, Subgroup.coe_subtype, coe_siegelElement_eq]
  exact blockCocharacter_mem_positiveParahoricMonoid ϖ antitone_siegel_threeBlocks

variable (ϖ) in
/-- The value `diag(ϖ, ϖ, ϖ, 1)` of the positive partial cocharacter `(1, 1, 0)`, in the Levi. -/
abbrev partialElement : leviSubgroup siegel L :=
  ⟨blockCocharacter threeBlocks ϖ ![1, 1, 0], by
    rw [blockCocharacter_def]
    exact diagGL_mem_leviSubgroup _ _⟩

theorem coe_partialElement :
    ((partialElement ϖ : leviSubgroup siegel L) : GL (Fin 4) L) =
      blockCocharacter threeBlocks ϖ ![1, 1, 0] :=
  (rfl)

include hπ hϖ

/-- The inverse of the Siegel element lies in `Δ^Q`, but the inverse of the positive partial
element `diag(ϖ, ϖ, ϖ, 1)`, which lies in `Δ^{Q,+}`, does not. -/
example :
    (siegelElement ϖ)⁻¹ ∈
        ((positiveParahoricMonoid threeBlocks (maximalIdeal O) ϖ).comap
          (leviSubgroup siegel L).subtype).adjoinInv (siegelElement ϖ) ∧
      partialElement ϖ ∈
        (positiveParahoricMonoid threeBlocks (maximalIdeal O) ϖ).comap
          (leviSubgroup siegel L).subtype ∧
      (partialElement ϖ)⁻¹ ∉
        ((positiveParahoricMonoid threeBlocks (maximalIdeal O) ϖ).comap
          (leviSubgroup siegel L).subtype).adjoinInv (siegelElement ϖ) := by
  refine ⟨inv_mem_adjoinInv,
    blockCocharacter_mem_positiveParahoricMonoid ϖ antitone_partial_threeBlocks, fun hx ↦ ?_⟩
  obtain ⟨k, hk⟩ :=
    (mem_adjoinInv_iff_exists_pow_mul_mem fun g _ ↦ commute_siegelElement g).mp hx
  -- `u₂ ^ k ν(ϖ)⁻¹` is `ν(ϖ)` for the cocharacter `(k - 1, -1, 0)`.
  have hpow (s : Fin 3 → ℤ) (k : ℕ) :
      blockCocharacter threeBlocks ϖ s ^ k = blockCocharacter threeBlocks ϖ (k • s) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, succ_nsmul, blockCocharacter_add]
  rw [mem_comap, map_mul, map_pow, map_inv, Subgroup.coe_subtype, coe_siegelElement_eq,
    coe_partialElement, hpow, ← blockCocharacter_neg, ← blockCocharacter_add] at hk
  obtain ⟨c, h, heq, hunit⟩ := exists_eq_zpow_smul_map_of_mem_positiveParahoricMonoid
    (ringJacobson_eq_maximalIdeal O).ge hϖ hk (i₀ := 3) fun i ↦ by fin_cases i <;> decide
  have h₂ : (ϖ : L)⁻¹ = (ϖ : L) ^ c * algebraMap O L (h 2 2) := by
    simpa using congrFun (congrFun heq 2) 2
  have h₃ : 1 = (ϖ : L) ^ c * algebraMap O L (h 3 3) := by
    simpa using congrFun (congrFun heq 3) 3
  -- The last two diagonal entries give `h 3 3 = π * h 2 2`.
  have h₃₂ : h 3 3 = π * h 2 2 := by
    refine IsFractionRing.injective O L ?_
    apply mul_left_cancel₀ (zpow_ne_zero c (Units.ne_zero ϖ))
    rw [← h₃, map_mul, hϖ, mul_left_comm, ← h₂, mul_inv_cancel₀ (Units.ne_zero ϖ)]
  -- The last block is the single entry `h 3 3`, which is not a unit modulo the maximal ideal.
  let : Unique {i : Fin 4 // threeBlocks i = threeBlocks 3} :=
    ⟨⟨⟨3, rfl⟩⟩, fun ⟨i, hi⟩ ↦ Subtype.ext <| by fin_cases i <;> revert hi <;> decide⟩
  rw [det_unique] at hunit
  have hπK : Ideal.Quotient.mk (maximalIdeal O) π = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_maximalIdeal π).mpr hπ.not_isUnit)
  simp only [toBlock_apply, map_apply] at hunit
  rw [show ((default : {i // threeBlocks i = threeBlocks 3}) : Fin 4) = 3 from rfl, h₃₂, map_mul,
    hπK, zero_mul] at hunit
  exact not_isUnit_zero hunit

end TauCeti.Examples.PositiveParahoricLevi
