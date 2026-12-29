/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.LevelModulus
public import TauCeti.NumberTheory.ModularForms.ThetaLift.LastLevel.Index
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
import TauCeti.GroupTheory.Index.Pi
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.FrameIndex
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Gram, chosen, and twist factors of a descent pair

For a descent pair `O` (`TauCeti.ThetaLift.DescentPair`) of ranks `r = card r` and `n` with
`t = n - r`, chosen places `C` and twist places `Q`, the Rallis inner product formula for a
single theta lift involves the mass `c_Ψ` (`blockMass`) of the block datum modulo
`M · Q = O.levelModulus 1`, multiplied by the index `[K₀ : K_O]` of the level `K_O` of `O` in the
integral adelic unitary group `K₀`. This product is `O.gramFactor / #M_{n × r}(Ô / M Q Ô)`
(`relIndex_levelGroup_mul_blockMass`).

Computing `[K₀ : K_O]` times `∏_{w ∈ Q} |GL_r(k_w)|` as the product over `C ⊕ Q` of the indices
of the column-frame stabilizers (`relIndex_levelGroup_mul_natCard`) splits the normalized Gram
factor into a product `O.chosenFactor * O.twistFactor` (`gramFactor_div_natCard`), where:

* `O.chosenFactor = ∏_{w ∈ C} (∏_{i = t + 1}^{n} (1 - q_w ^ (-i))) / |GL_r(k_w)|` depends
  only on the chosen places (and `r`, `n`) and is nonzero (`chosenFactor_ne_zero`);
* `O.twistFactor = (Nm Q) ^ (r t) ∏_{w ∈ Q} ∏_{i = t + 1}^{n} (1 - q_w ^ (-i))` is the
  product of `TauCeti.ThetaLift.rallisResidueFactor` over the twist places
  (`twistFactor_eq_prod_rallisResidueFactor`), depends only on the twist places (and `r`, `n`),
  is nonzero (`twistFactor_ne_zero`), and equals `1` when `Q` is empty
  (`twistFactor_eq_one_of_twist_eq_empty`).

## Main definitions

In the namespace `TauCeti.ThetaLift.DescentPair`:

* `blockMass`: the mass `c_Ψ` of the block datum modulo `O.levelModulus 1`.
* `gramFactor`: the unnormalized Gram factor `[K₀ : K_O] · c_Ψ · #M_{n × r}(Ô / M Q Ô)`.
* `twistFactor`: the twist-place factor `c_Q`.
* `chosenFactor`: the chosen-place factor.

## Main results

In the namespace `TauCeti.ThetaLift.DescentPair`:

* `natCard_quotient_completedIdeal_levelModulus`: the cardinality of the residue ring of
  `O.levelModulus c`.
* `relIndex_levelGroup_mul_blockMass`: `[K₀ : K_O] · c_Ψ = O.gramFactor / #M_{n × r}(Ô / M Q Ô)`.
* `relIndex_levelGroup_mul_natCard`: `[K₀ : K_O] · |∏_{w ∈ Q} GL_r(k_w)|` as the product of
  column-frame stabilizer indices over `C ⊕ Q`.
* `gramFactor_div_natCard`: `O.gramFactor / #M_{n × r}(Ô / M Q Ô) = O.chosenFactor * O.twistFactor`.
* `twistFactor_eq_prod_rallisResidueFactor`: `O.twistFactor` as the product of
  `TauCeti.ThetaLift.rallisResidueFactor` over `O.twist`.
* `chosenFactor_ne_zero`, `twistFactor_ne_zero`: both factors are nonzero.
* `chosenFactor_congr`, `twistFactor_congr`: dependence only on `O.chosen`, resp. `O.twist`.

## Provenance

Adapted from `New.DescentPair.blockMass`, `New.DescentPair.gramFactor`,
`New.DescentPair.twistFactor`, `New.DescentPair.chosenFactor`,
`New.DescentPair.chosenFactor_ne_zero`, `New.DescentPair.stdLevelIndex_mul_blockMass`,
`New.DescentPair.stdLevelIndex_levelGroup_mul_card`, and `New.DescentPair.gramFactor_div_card` in
`src/New/Determinant/Norms/AdjointThetaLift.lean` of
`leanprover-community/riemann-hypothesis` (`bc0e48a9c6`, Apache 2.0, descended from
`lsernau/grh-lean`, Copyright 2026 Anthropic, PBC).
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField
open TauCeti.GlobalNumberFields

namespace TauCeti.ThetaLift

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- The residue field of `E` at a finite place `w`. -/
local notation "𝔽" w => IsLocalRing.ResidueField (HeightOneSpectrum.adicCompletionIntegers E w)

namespace DescentPair

variable {Φ : CMType E} {r : Type*} [Fintype r] [DecidableEq r] {n : ℕ} (O : DescentPair Φ r n)

/-- The cardinality of the residue ring of the level modulus `O.levelModulus c` is
`(∏_{w ∈ C} q_w) ^ c · ∏_{w ∈ Q} q_w`. -/
theorem natCard_quotient_completedIdeal_levelModulus (c : ℕ) :
    Nat.card (integralAdeles (𝓞 E) E ⧸ completedIdeal E (O.levelModulus c).finitePart) =
      (∏ w ∈ O.chosen, Nat.card (𝔽 w)) ^ c * ∏ w ∈ O.twist, Nat.card (𝔽 w) := by
  rw [natCard_quotient_completedIdeal E (O.levelModulus c).finitePart_ne_bot,
    finitePart_levelModulus, map_mul, map_pow, map_prod, map_prod]
  simp only [HeightOneSpectrum.natCard_residueField_adicCompletionIntegers_eq_absNorm]

/-- At `c = 1`, the cardinality of the residue ring of `O.levelModulus 1` is the product of the
residue field sizes over the chosen and twist places. -/
theorem natCard_quotient_completedIdeal_levelModulus_one :
    Nat.card (integralAdeles (𝓞 E) E ⧸ completedIdeal E (O.levelModulus 1).finitePart) =
      ∏ i : O.chosen ⊕ O.twist, Nat.card (𝔽 (columnFixingPlaces O.chosen O.twist i)) := by
  rw [natCard_quotient_completedIdeal_levelModulus, pow_one, Fintype.prod_sum_type,
    ← Finset.prod_coe_sort O.chosen (fun w ↦ Nat.card (𝔽 w)),
    ← Finset.prod_coe_sort O.twist (fun w ↦ Nat.card (𝔽 w))]
  rfl

/-- The mass `c_Ψ` of the block datum modulo `M · Q = O.levelModulus 1`: the sum of squared norms
of the block datum, divided by `#M_{n × r}(Ô / M Q Ô)` and by `|∏_{w ∈ C} GL_r(k_w)|`. -/
def blockMass : ℂ :=
  (Nat.card ((w : O.twist) → GL r (𝔽 w.val)) : ℂ) *
    (∏ w ∈ O.twist, (Nat.card (𝔽 w) : ℂ)) ^ ((n - Fintype.card r) * Fintype.card r) /
    (Nat.card (Fin n × r → integralAdeles (𝓞 E) E ⧸
      completedIdeal E (O.levelModulus 1).finitePart) : ℂ) /
    (Nat.card ((w : O.chosen) → GL r (𝔽 w.val)) : ℂ)

/-- Unfolding lemma for `blockMass`. -/
theorem blockMass_def :
    O.blockMass =
      (Nat.card ((w : O.twist) → GL r (𝔽 w.val)) : ℂ) *
        (∏ w ∈ O.twist, (Nat.card (𝔽 w) : ℂ)) ^ ((n - Fintype.card r) * Fintype.card r) /
        (Nat.card (Fin n × r → integralAdeles (𝓞 E) E ⧸
          completedIdeal E (O.levelModulus 1).finitePart) : ℂ) /
        (Nat.card ((w : O.chosen) → GL r (𝔽 w.val)) : ℂ) :=
  (rfl)

/-- The unnormalized Gram factor `[K₀ : K_O] · c_Ψ · #M_{n × r}(Ô / M Q Ô)` of the descent pair
`O`. Divided by `#M_{n × r}(Ô / M Q Ô)`, it equals `O.chosenFactor * O.twistFactor`
(`gramFactor_div_natCard`). -/
def gramFactor : ℂ :=
  (O.levelGroup.relIndex (integralAdelicUnitaryGroup E (Fin n)) : ℂ) *
    (Nat.card ((w : O.twist) → GL r (𝔽 w.val)) : ℂ) *
    (∏ w ∈ O.twist, (Nat.card (𝔽 w) : ℂ)) ^ ((n - Fintype.card r) * Fintype.card r) /
    (Nat.card ((w : O.chosen) → GL r (𝔽 w.val)) : ℂ)

/-- Unfolding lemma for `gramFactor`. -/
theorem gramFactor_def :
    O.gramFactor =
      (O.levelGroup.relIndex (integralAdelicUnitaryGroup E (Fin n)) : ℂ) *
        (Nat.card ((w : O.twist) → GL r (𝔽 w.val)) : ℂ) *
        (∏ w ∈ O.twist, (Nat.card (𝔽 w) : ℂ)) ^ ((n - Fintype.card r) * Fintype.card r) /
        (Nat.card ((w : O.chosen) → GL r (𝔽 w.val)) : ℂ) :=
  (rfl)

/-- The index `[K₀ : K_O]` times the block mass `c_Ψ` is `O.gramFactor` divided by the number of
`n × r` matrices modulo `M · Q`. -/
theorem relIndex_levelGroup_mul_blockMass :
    (O.levelGroup.relIndex (integralAdelicUnitaryGroup E (Fin n)) : ℂ) * O.blockMass =
      O.gramFactor / (Nat.card (Fin n × r → integralAdeles (𝓞 E) E ⧸
        completedIdeal E (O.levelModulus 1).finitePart) : ℂ) := by
  rw [blockMass, gramFactor]
  ring

/-- The twist factor `c_Q = (Nm Q) ^ (r t) ∏_{w ∈ Q} ∏_{i = t + 1}^{n} (1 - q_w ^ (-i))` of
the descent pair `O`, where `t = n - card r`. -/
def twistFactor : ℂ :=
  (∏ w ∈ O.twist, (Nat.card (𝔽 w) : ℂ)) ^ (Fintype.card r * (n - Fintype.card r)) *
    ∏ w ∈ O.twist, ∏ i ∈ Finset.Icc (n - Fintype.card r + 1) n,
      (1 - (Nat.card (𝔽 w) : ℂ)⁻¹ ^ i)

/-- Unfolding lemma for `twistFactor`. -/
theorem twistFactor_def :
    O.twistFactor =
      (∏ w ∈ O.twist, (Nat.card (𝔽 w) : ℂ)) ^ (Fintype.card r * (n - Fintype.card r)) *
        ∏ w ∈ O.twist, ∏ i ∈ Finset.Icc (n - Fintype.card r + 1) n,
          (1 - (Nat.card (𝔽 w) : ℂ)⁻¹ ^ i) :=
  (rfl)

/-- The chosen-place factor `∏_{w ∈ C} (∏_{i = t + 1}^{n} (1 - q_w ^ (-i))) / |GL_r(k_w)|`
of the descent pair `O`, where `t = n - card r`. -/
def chosenFactor : ℂ :=
  ∏ w ∈ O.chosen,
    (∏ i ∈ Finset.Icc (n - Fintype.card r + 1) n,
      (1 - (Nat.card (𝔽 w) : ℂ)⁻¹ ^ i)) /
      (Nat.card (GL r (𝔽 w)) : ℂ)

/-- Unfolding lemma for `chosenFactor`. -/
theorem chosenFactor_def :
    O.chosenFactor =
      ∏ w ∈ O.chosen,
        (∏ i ∈ Finset.Icc (n - Fintype.card r + 1) n,
          (1 - (Nat.card (𝔽 w) : ℂ)⁻¹ ^ i)) /
          (Nat.card (GL r (𝔽 w)) : ℂ) :=
  (rfl)

/-- The chosen-place factor is nonzero, since `q_w ^ i > 1` for every `i ≥ 1`. -/
theorem chosenFactor_ne_zero : O.chosenFactor ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun w _ ↦
    div_ne_zero (Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_)
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [sub_ne_zero, inv_pow, ne_comm, Ne, inv_eq_one]
  exact_mod_cast (one_lt_pow₀ (Finite.one_lt_card (α := 𝔽 w)) (by grind)).ne'

/-- The twist factor is nonzero, since `q_w > 1` and `q_w ^ i > 1` for every `i ≥ 1`. -/
theorem twistFactor_ne_zero : O.twistFactor ≠ 0 := by
  refine mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun w _ ↦
      Nat.cast_ne_zero.mpr Nat.card_pos.ne'))
    (Finset.prod_ne_zero_iff.mpr fun w _ ↦ Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_)
  rw [sub_ne_zero, inv_pow, ne_comm, Ne, inv_eq_one]
  exact_mod_cast (one_lt_pow₀ (Finite.one_lt_card (α := 𝔽 w)) (by grind)).ne'

/-- With no twist places, the twist factor is `1`. -/
theorem twistFactor_eq_one_of_twist_eq_empty (h : O.twist = ∅) : O.twistFactor = 1 := by
  simp [twistFactor, h]

/-- Two descent pairs of the same ranks with the same chosen places have the same chosen factor. -/
theorem chosenFactor_congr {O₁ O₂ : DescentPair Φ r n} (h : O₁.chosen = O₂.chosen) :
    O₁.chosenFactor = O₂.chosenFactor := by
  simp only [chosenFactor, h]

/-- Two descent pairs of the same ranks with the same twist places have the same twist factor. -/
theorem twistFactor_congr {O₁ O₂ : DescentPair Φ r n} (h : O₁.twist = O₂.twist) :
    O₁.twistFactor = O₂.twistFactor := by
  simp only [twistFactor, h]

/-- The twist factor is the product over the twist places of
`TauCeti.ThetaLift.rallisResidueFactor`. -/
theorem twistFactor_eq_prod_rallisResidueFactor :
    O.twistFactor =
      ∏ w ∈ O.twist,
        (rallisResidueFactor (Fintype.card r) (n - Fintype.card r) (Nat.card (𝔽 w)) : ℂ) := by
  rw [twistFactor, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [rallisResidueFactor_eq_prod]
  push_cast
  congr 1
  have htop : Fintype.card r + (n - Fintype.card r + 1) = n + 1 := by
    have := O.card_lt
    omega
  rw [← Finset.Ico_add_one_right_eq_Icc, ← htop]
  simpa only [add_zero, Nat.Ico_zero_eq_range, add_comm _ (n - Fintype.card r + 1)] using
    (Finset.prod_Ico_add' (fun i ↦ (1 - (Nat.card (𝔽 w) : ℂ)⁻¹ ^ i)) 0 (Fintype.card r)
      (n - Fintype.card r + 1)).symm

/-- The index of `O.levelGroup` in `K₀` times `|∏_{w ∈ Q} GL_r(k_w)|` is the product over all
level places `C ⊕ Q` of the index in `GL_n(k_w)` of the column-frame stabilizer of `O.embedding`. -/
theorem relIndex_levelGroup_mul_natCard :
    O.levelGroup.relIndex (integralAdelicUnitaryGroup E (Fin n)) *
        Nat.card ((w : O.twist) → GL r (𝔽 w.val)) =
      ∏ i : O.chosen ⊕ O.twist,
        (MulAction.stabilizer (GL (Fin n) (𝔽 (columnFixingPlaces O.chosen O.twist i)))
          ((1 : Matrix (Fin n) (Fin n) (𝔽 (columnFixingPlaces O.chosen O.twist i))).submatrix
            id O.embedding)).index := by
  classical
  let H : ∀ i : O.chosen ⊕ O.twist, Subgroup (O.residueGL i)
    | .inl w => columnRowFixingSubgroup (𝔽 w.val) (Set.range O.embedding) ∅
    | .inr w => blockTriangularGroup (𝔽 w.val) (descentLabel (Set.range O.embedding))
  have hsub : O.residueLevelGroup = Subgroup.pi Set.univ H := by
    ext h
    rw [mem_columnFixingResidueSubgroup_iff, Subgroup.mem_pi]
    simp only [Set.mem_univ, true_implies, Sum.forall, H]
    exact Iff.rfl
  rw [levelGroup_eq_residueLevel,
    relIndex_residueLevel (columnFixingPlaces_injective O.disjoint)
      (fun i j h ↦ O.conjPlace_notMem_levelPlaces (O.columnFixingPlaces_mem_levelPlaces i)
        (h ▸ O.columnFixingPlaces_mem_levelPlaces j)),
    hsub, subgroup_index_pi_univ, Nat.card_pi,
    Fintype.prod_sum_type, Fintype.prod_sum_type, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    exact congrArg Subgroup.index (stabilizer_submatrix_one (𝔽 w.val) O.embedding).symm
  · have hdl : descentLabel (Set.range O.embedding) =
        fun i : Fin n ↦ decide (i ∈ Set.range O.embedding) :=
      funext fun i ↦ Bool.eq_iff_iff.mpr (by simp)
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    have hH : H (.inr w) =
        blockTriangularGroup (𝔽 w.val) (fun i : Fin n ↦ decide (i ∈ Set.range O.embedding)) :=
      congrArg (blockTriangularGroup (𝔽 w.val)) hdl
    rw [hH]
    exact index_blockTriangularGroup_mem_range_mul_card (𝔽 w.val) O.embedding

/-- **Factorization of the normalized Gram factor.** Dividing `O.gramFactor` by the number of
`n × r` matrices modulo `M · Q = O.levelModulus 1` yields `O.chosenFactor * O.twistFactor`. -/
theorem gramFactor_div_natCard :
    O.gramFactor / (Nat.card (Fin n × r → integralAdeles (𝓞 E) E ⧸
      completedIdeal E (O.levelModulus 1).finitePart) : ℂ) =
      O.chosenFactor * O.twistFactor := by
  let q (w : HeightOneSpectrum (𝓞 E)) : ℂ := Nat.card (𝔽 w)
  let fullRank (w : HeightOneSpectrum (𝓞 E)) : ℂ :=
    ∏ i ∈ Finset.Icc (n - Fintype.card r + 1) n, (1 - (q w)⁻¹ ^ i)
  have hq_ne (w : HeightOneSpectrum (𝓞 E)) : q w ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hcount (w : HeightOneSpectrum (𝓞 E)) :
      ((MulAction.stabilizer (GL (Fin n) (𝔽 w))
        ((1 : Matrix (Fin n) (Fin n) (𝔽 w)).submatrix id O.embedding)).index : ℂ) =
        q w ^ (n * Fintype.card r) * fullRank w := by
    simpa only [Fintype.card_fin, q, fullRank] using
      cast_index_stabilizer_submatrix_one (𝔽 w) (K := ℂ) (hq_ne w) O.embedding
  have hcard : (Nat.card (Fin n × r → integralAdeles (𝓞 E) E ⧸
      completedIdeal E (O.levelModulus 1).finitePart) : ℂ) =
      ∏ i : O.chosen ⊕ O.twist,
        q (columnFixingPlaces O.chosen O.twist i) ^ (n * Fintype.card r) := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin n × r), Fintype.card_prod,
      Fintype.card_fin, natCard_quotient_completedIdeal_levelModulus_one]
    push_cast
    rw [Finset.prod_pow]
  have hcard_ne :
      (∏ i : O.chosen ⊕ O.twist,
        q (columnFixingPlaces O.chosen O.twist i) ^ (n * Fintype.card r)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hq_ne _)
  calc O.gramFactor / (Nat.card (Fin n × r → integralAdeles (𝓞 E) E ⧸
        completedIdeal E (O.levelModulus 1).finitePart) : ℂ)
      = (∏ i : O.chosen ⊕ O.twist, fullRank (columnFixingPlaces O.chosen O.twist i)) *
          (∏ w ∈ O.twist, q w) ^ ((n - Fintype.card r) * Fintype.card r) /
          (Nat.card ((w : O.chosen) → GL r (𝔽 w.val)) : ℂ) := by
        rw [gramFactor, ← Nat.cast_mul, relIndex_levelGroup_mul_natCard, hcard]
        push_cast [hcount, Finset.prod_mul_distrib]
        field_simp [hcard_ne]
        rfl
    _ = O.chosenFactor * O.twistFactor := by
        rw [chosenFactor, twistFactor, Fintype.prod_sum_type, Nat.card_pi, Nat.cast_prod,
          Finset.prod_div_distrib, mul_comm (n - Fintype.card r)]
        simp only [fullRank, q, columnFixingPlaces_inl, columnFixingPlaces_inr]
        rw [← Finset.prod_coe_sort O.chosen (fun w ↦ ∏ i ∈ Finset.Icc (n - Fintype.card r + 1) n,
            (1 - (Nat.card (𝔽 w) : ℂ)⁻¹ ^ i)),
          ← Finset.prod_coe_sort O.chosen (fun w ↦ (Nat.card (GL r (𝔽 w)) : ℂ)),
          ← Finset.prod_coe_sort O.twist (fun w ↦ ∏ i ∈ Finset.Icc (n - Fintype.card r + 1) n,
            (1 - (Nat.card (𝔽 w) : ℂ)⁻¹ ^ i))]
        ring

end DescentPair

end TauCeti.ThetaLift
