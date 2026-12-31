/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Defect.Cone
public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Forms
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Analysis.Convex.Measure
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.ParahoricIndex
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Congruence
import TauCeti.MeasureTheory.Measure.Lebesgue.DegreeSlab
import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Defect.Detection
import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Defect.PowerPacking

/-!
# Dimension bounds for bounded-defect forms

Let `T` be a Frobenius cycle from a local ring `W` with finite residue field to a field `K` of
characteristic `T.p`, and let `a' = a + 1` in `Fin k`. For `t ≥ 2 * (k + 1)`, this file bounds the
dimension of `T.defectConditions k n a a' ⊥ (3 * t)`, the space of forms of degree `n` in each
letter whose two-block Levi translates vanish at every exponent of defect above `3 * t` along
`(a, a')`.

Packing `m ^ (k * N)` forms (`m = T.q ^ j`) via `powerPacking` and testing their least-height
coefficients at lower-Iwahori coset representatives of the two-block Levi subgroup
(`finrank_le_card_mul_card_of_defect_support`) counts occurring exponents inside a shifted copy of
the Pieri defect cone `T.defectCone a 0` cut by a degree slab
(`finrank_defectConditions_mul_pow_le`).
Letting `j → ∞` turns the lattice-point count into the Lebesgue volume of the convex intersection
(`exists_finrank_defectConditions_le_volume`). Combining the parahoric-Levi index bound with the
Pieri share formula (`index_iwahori_mul_volume_real_defectCone_inter_degreeSlab`) and the slab
volume estimate (`volume_real_degreeSlab_le_choose_pow`) shows that the parahoric index times the
dimension is at most `(1 + θ) * Fintype.card (Exponent N k n)` whenever
`8 * N * k * t * T.P ^ (2 * a') ≤ θ * n` (`index_mul_finrank_defectConditions_le`).

## Main results

* `TauCeti.FrobeniusCycle.isClosed_defectCone`: the defect cone `T.defectCone a h` is closed.
* `TauCeti.FrobeniusCycle.finrank_defectConditions_mul_pow_le`: lattice-point bound for
  `finrank K (T.defectConditions k n a a' ⊥ (3 * t)) * m ^ (k * N)` at `m = T.q ^ j`.
* `TauCeti.FrobeniusCycle.exists_finrank_defectConditions_le_volume`: volume bound for
  `finrank K (T.defectConditions k n a a' ⊥ (3 * t))` in terms of the Levi flag index and the
  volume of `T.defectCone a 0 ∩ degreeSlab k D`.
* `TauCeti.FrobeniusCycle.index_mul_finrank_defectConditions_le`: the two-block parahoric index
  times `finrank K (T.defectConditions k n a a' ⊥ (3 * t))` is at most
  `(1 + θ) * Fintype.card (Exponent N k n)`.

## Provenance

Adapted from `New.FrobeniusCycle.finrank_defectConditions_mul_pow_le`,
`New.FrobeniusCycle.exists_finrank_defectConditions_le_volume`, and
`New.FrobeniusCycle.index_mul_finrank_defectConditions_le` in
`New/UpperBound/ElementaryDivisors/DefectCount.lean` of [lsernau/grh-lean][short-proof]
(Apache 2.0, Copyright 2026 Anthropic, PBC, commit `72fead1`).

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/ElementaryDivisors/DefectCount.lean
-/

public section

open Filter Finset Finsupp IsLocalRing MeasureTheory Module Set TauCeti.GeneralLinear
open scoped Pointwise

namespace TauCeti.FrobeniusCycle

/-- The defect cone `T.defectCone a h` is closed in `Fin k × ZMod N → ℝ`, being a finite
intersection of closed half-spaces. -/
theorem isClosed_defectCone {W R : Type*} [CommRing W] [IsLocalRing W] [CommRing R] {N k : ℕ}
    (T : FrobeniusCycle W R N) (a : Fin k) (h : ℝ) : IsClosed (T.defectCone a h) := by
  let := T.neZero
  have heq : T.defectCone a h =
      ⋂ (i : ZMod N) (b : Fin k) (b' : Fin k) (_ : b.val + 1 = b'.val),
        {β | T.defectWeight b b' i ⬝ᵥ β ≤ if b = a then h else 0} := by
    ext β
    simp [T.mem_defectCone]
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun b ↦ isClosed_iInter fun b' ↦
    isClosed_iInter fun _ ↦ isClosed_le ?_ continuous_const
  unfold dotProduct
  fun_prop

section CharacteristicP

variable {W K : Type*} [CommRing W] [IsLocalRing W] [Field K] {N k : ℕ}
  (T : FrobeniusCycle W K N)

private theorem shift_div_mem_lattice_of_coeff_powerPacking [CharP K T.p]
    {a a' : Fin k} (ha : a.val + 1 = a'.val) {n m j t : ℕ} (ht : 2 * (k + 1) ≤ t)
    (hm : m = T.q ^ j)
    {σ : Fin k × ZMod N → ℝ} (hσ_cone : σ ∈ T.defectCone a (-1)) (hσ_nonneg : 0 ≤ σ)
    (hσ_int : ∀ x : Fin k × ZMod N, ∃ z : ℤ, σ x = z)
    {F : (Fin k × ZMod N → Fin m) → Exponent N k n → K}
    (hF : ∀ u, F u ∈ T.defectConditions k n a a' ⊥ (3 * t))
    {g : GL (Fin k) W} (hg : g ∈ leviSubgroup (twoBlockLabel (k := k) a') W)
    {α : Fin k × ZMod N →₀ ℕ}
    (hα : (letI := T.neZero; T.twistedAction g (powerPacking a n m F)).coeff α ≠ 0)
    (hnonpos : ∀ (b b' : Fin k), b'.val = b.val + 1 →
      twoBlockLabel (k := k) a' b = twoBlockLabel (k := k) a' b' → ∀ s, T.defect b b' s α ≤ 0) :
    letI := T.neZero
    let D : ZMod N → ℝ := fun s ↦ (n + k + 1 : ℝ) + ∑ b : Fin k, ((4 * t : ℝ) • σ) (b, s)
    (4 * t : ℝ) • σ + (fun y : Fin k × ZMod N ↦ (α y : ℝ) / m) ∈
      (T.defectCone a 0 ∩ degreeSlab k D) ∩ (m : ℝ)⁻¹ •
        (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin k × ZMod N))) :
          Set (Fin k × ZMod N → ℝ)) := by
  let := T.neZero
  have hm_pos : 0 < m := by
    rw [hm]
    exact pow_pos (zero_lt_one.trans T.one_lt_q) j
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hcone := T.div_mem_defectCone_inter_degreeSlab_of_coeff_twistedAction_powerPacking_ne_zero
    ha hm hF hg hα hnonpos
  have hcone' : (fun y : Fin k × ZMod N ↦ (α y : ℝ) / m) ∈
      T.defectCone a (4 * t) ∩ degreeSlab k fun _ : ZMod N ↦ n + k + 1 := by
    refine ⟨T.mem_defectCone.mpr fun i b b' hb ↦ (T.mem_defectCone.mp hcone.1 i b b' hb).trans ?_,
      hcone.2⟩
    split_ifs
    · have ht' : (2 * (k + 1) : ℝ) ≤ t := by exact_mod_cast ht
      linarith
    · exact le_rfl
  refine ⟨T.smul_add_mem_defectCone_inter_degreeSlab (by positivity) hσ_cone hσ_nonneg hcone',
    BoxIntegral.unitPartition.mem_smul_span_iff.mpr fun y ↦ ?_⟩
  obtain ⟨z, hz⟩ := hσ_int y
  exact ⟨m * (4 * t * z) + α y, by simp [hz]; field_simp⟩

/-- Packing `m ^ (k * N)` forms of `T.defectConditions k n a a' ⊥ (3 * t)` at `m = T.q ^ j`
bounds `finrank K (T.defectConditions k n a a' ⊥ (3 * t)) * m ^ (k * N)` by the Levi flag index
times the number of `m⁻¹ ℤ`-lattice points in `T.defectCone a 0 ∩ degreeSlab k D`, where `D` adds
the per-letter degree of `4 * t • σ` to `n + k + 1`. -/
theorem finrank_defectConditions_mul_pow_le [CharP K T.p]
    {a a' : Fin k} (ha : a.val + 1 = a'.val) (n : ℕ) {t : ℕ} (ht : 2 * (k + 1) ≤ t)
    {m j : ℕ} (hm : m = T.q ^ j)
    {σ : Fin k × ZMod N → ℝ} (hσ_cone : σ ∈ T.defectCone a (-1)) (hσ_nonneg : 0 ≤ σ)
    (hσ_int : ∀ x : Fin k × ZMod N, ∃ z : ℤ, σ x = z) :
    letI := T.neZero
    let D : ZMod N → ℝ := fun s ↦ (n + k + 1 : ℝ) + ∑ b : Fin k, ((4 * t : ℝ) • σ) (b, s)
    finrank K (T.defectConditions k n a a' ⊥ (3 * t)) *
        m ^ Fintype.card (Fin k × ZMod N) ≤
      (parahoricSubgroup (id : Fin k → Fin k) (maximalIdeal W)).relIndex
          (leviSubgroup (twoBlockLabel (k := k) a') W) *
        Nat.card ↥((T.defectCone a 0 ∩ degreeSlab k D) ∩ (m : ℝ)⁻¹ •
          (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin k × ZMod N))) :
            Set (Fin k × ZMod N → ℝ))) := by
  classical
  let := T.neZero
  have : Finite (W ⧸ maximalIdeal W) := T.finite_residueField
  have hm_ne : (m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by rw [hm]; exact (pow_pos (zero_lt_one.trans T.one_lt_q) j).ne')
  set D : ZMod N → ℝ := fun s ↦ (n + k + 1 : ℝ) + ∑ b : Fin k, ((4 * t : ℝ) • σ) (b, s)
  set Λ : Set (Fin k × ZMod N → ℝ) := (T.defectCone a 0 ∩ degreeSlab k D) ∩ (m : ℝ)⁻¹ •
    (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin k × ZMod N))) : Set (Fin k × ZMod N → ℝ))
  set S : Submodule K (Exponent N k n → K) := T.defectConditions k n a a' ⊥ (3 * t)
  let : Fintype Λ :=
    ((ZSpan.setFinite_inter _ ((isBounded_degreeSlab k D).subset Set.inter_subset_right)).subset
      (Set.inter_subset_inter_right _ (ZSpan.smul _ (inv_ne_zero hm_ne)).le)).fintype
  obtain ⟨R, hR, -⟩ :=
    ((parahoricSubgroup (id : Fin k → Fin k) (maximalIdeal W)).subgroupOf
      (leviSubgroup (twoBlockLabel (k := k) a') W)).exists_isComplement_right 1
  let : Fintype R := hR.finite_right.fintype
  let pack : ((Fin k × ZMod N → Fin m) → S) →ₗ[K] MvPolynomial (Fin k × ZMod N) K :=
    (powerPacking a n m).comp (S.subtype.compLeft (Fin k × ZMod N → Fin m))
  let expAt (y : Λ) : Fin k × ZMod N →₀ ℕ :=
    equivFunOnFinite.symm fun z ↦ ⌊(y.val z - 4 * t * σ z) * m⌋₊
  have hw : T.w = 0 := (pow_eq_zero_iff two_ne_zero).mp (T.w_sq.trans (CharP.cast_eq_zero K T.p))
  have hbound := T.finrank_le_card_mul_card_of_defect_support hw
    (twoBlockLabel (k := k) a') (fun r : R ↦ r.val)
    (fun g ↦
      let ⟨⟨b, r⟩, hbr⟩ := hR.2 g
      ⟨r, b.val.val, b.property, congrArg Subtype.val hbr.symm⟩)
    pack ((powerPacking_injective a n m).comp fun _ _ h ↦ by
      ext u β
      exact congrFun (congrFun h u) β)
    (Finset.univ.image expAt) fun F r α hα _ hnonpos ↦ by
      have hlat := T.shift_div_mem_lattice_of_coeff_powerPacking ha ht hm hσ_cone hσ_nonneg hσ_int
        (fun u ↦ (F u).property) r.val.property hα hnonpos
      refine Finset.mem_image.mpr ⟨⟨_, hlat⟩, Finset.mem_univ _, ?_⟩
      ext z
      simp only [expAt, equivFunOnFinite_symm_apply_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        add_sub_cancel_left, div_mul_cancel₀ _ hm_ne, Nat.floor_natCast]
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Fintype.card_fun, Fintype.card_fin, mul_comm,
    show Fintype.card R = (parahoricSubgroup (id : Fin k → Fin k) (maximalIdeal W)).relIndex
      (leviSubgroup (twoBlockLabel (k := k) a') W) by
      rw [Subgroup.relIndex, ← hR.card_right, Nat.card_eq_fintype_card]] at hbound
  exact hbound.trans (Nat.mul_le_mul_left _ <| by
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_image_le.trans_eq Finset.card_univ)

/-- In characteristic `T.p`, for `a' = a + 1` and `t ≥ 2 * (k + 1)`, there are letter degrees
`D s ∈ [1, n + 4 * t * T.P ^ (2 * a')]` such that
`finrank K (T.defectConditions k n a a' ⊥ (3 * t))` is at most the Levi flag index times the
volume of `T.defectCone a 0 ∩ degreeSlab k D`. -/
theorem exists_finrank_defectConditions_le_volume [CharP K T.p]
    {a a' : Fin k} (ha : a.val + 1 = a'.val) (n : ℕ) {t : ℕ} (ht : 2 * (k + 1) ≤ t) :
    letI := T.neZero
    ∃ D : ZMod N → ℝ,
      (∀ s : ZMod N, D s ∈ Set.Icc (1 : ℝ) (n + 4 * t * (T.P : ℝ) ^ (2 * a'.val))) ∧
      (finrank K (T.defectConditions k n a a' ⊥ (3 * t)) : ℝ) ≤
        ((parahoricSubgroup (id : Fin k → Fin k) (maximalIdeal W)).relIndex
            (leviSubgroup (twoBlockLabel (k := k) a') W) : ℝ) *
          volume.real (T.defectCone a 0 ∩ degreeSlab k D) := by
  let := T.neZero
  obtain ⟨σ, hσ_cone, hσ_nonneg, hσ_int, hσ_le⟩ := T.exists_mem_defectCone_sum_le a
  let D (s : ZMod N) : ℝ := (n + k + 1 : ℝ) + ∑ b : Fin k, ((4 * t : ℝ) • σ) (b, s)
  refine ⟨D, fun s ↦ ?_, ?_⟩
  · have hshift : 4 * (t : ℝ) * ∑ b : Fin k, σ (b, s) ≤
        4 * (t : ℝ) * ((T.P : ℝ) ^ (2 * a'.val) - 1) := by
      have hle := hσ_le s
      rw [ha] at hle
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    have hnonneg : 0 ≤ 4 * (t : ℝ) * ∑ b : Fin k, σ (b, s) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun b _ ↦ hσ_nonneg (b, s))
    have htR : (2 * (k + 1) : ℝ) ≤ t := by exact_mod_cast ht
    simp only [D, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, Set.mem_Icc]
    constructor <;> linarith
  set Y : Set (Fin k × ZMod N → ℝ) := T.defectCone a 0 ∩ degreeSlab k D
  have hmeas : MeasurableSet Y :=
    (T.isClosed_defectCone a 0).measurableSet.inter (isClosed_degreeSlab k D).measurableSet
  have hfront : volume (frontier Y) = 0 :=
    ((T.convex_defectCone a 0).inter (convex_degreeSlab k D)).addHaar_frontier volume
  have hlim := Filter.Tendsto.const_mul
    ((parahoricSubgroup (id : Fin k → Fin k) (maximalIdeal W)).relIndex
      (leviSubgroup (twoBlockLabel (k := k) a') W) : ℝ)
    (tendsto_card_div_pow_atTop_volume Y ((isBounded_degreeSlab k D).subset Set.inter_subset_right)
      hmeas hfront)
  refine ge_of_tendsto_of_frequently hlim
    (Filter.frequently_atTop'.mpr fun j ↦ ⟨T.q ^ j, Nat.lt_pow_self T.one_lt_q, ?_⟩)
  have hq_pos : (0 : ℝ) < (T.q ^ j : ℕ) := by
    exact_mod_cast pow_pos (zero_lt_one.trans T.one_lt_q) j
  rw [← mul_div_assoc, le_div_iff₀ (pow_pos hq_pos _), ← Nat.cast_pow, ← Nat.cast_mul,
    ← Nat.cast_mul, Nat.cast_le]
  exact T.finrank_defectConditions_mul_pow_le ha n ht rfl hσ_cone hσ_nonneg hσ_int

private theorem index_twoBlock_mul_relIndex_le_index_iwahori (r : ℕ) :
    ((parahoricSubgroup (twoBlockLabel (k := k) r) (maximalIdeal W)).index : ℝ) *
        ((parahoricSubgroup (id : Fin k → Fin k) (maximalIdeal W)).relIndex
          (leviSubgroup (twoBlockLabel (k := k) r) W) : ℝ) ≤
      ((iwahori (Fin k)ᵒᵈ W).index : ℝ) := by
  have hmono : Monotone (twoBlockLabel (k := k) r) := fun i j hij ↦ by
    by_contra hlt
    have h := (twoBlockLabel_lt_iff r j i).mp (not_le.mp hlt)
    have := Fin.le_def.mp hij
    omega
  have hiw : (parahoricSubgroup (id : Fin k → Fin k) (maximalIdeal W)).index =
      (iwahori (Fin k)ᵒᵈ W).index := by
    let e : GL (Fin k) W ≃* GL (Fin k)ᵒᵈ W :=
      Units.mapEquiv (Matrix.reindexAlgEquiv W W OrderDual.toDual).toMulEquiv
    have hcomap : parahoricSubgroup (id : Fin k → Fin k) (maximalIdeal W) =
        (iwahori (Fin k)ᵒᵈ W).comap e.toMonoidHom := by
      ext g
      rw [Subgroup.mem_comap, iwahori,
        ← parahoricSubgroup_toDual_eq_upperTriangularCongruenceSubgroup,
        mem_parahoricSubgroup, mem_parahoricSubgroup]
      exact ⟨fun hg i j hij ↦ hg (OrderDual.ofDual i) (OrderDual.ofDual j) hij,
        fun hg i j hij ↦ hg (OrderDual.toDual i) (OrderDual.toDual j) hij⟩
    rw [hcomap]
    exact Subgroup.index_comap_of_surjective _ e.surjective
  rw [← Nat.cast_mul, ← hiw]
  exact_mod_cast index_parahoricSubgroup_mul_relIndex_leviSubgroup_le hmono (maximalIdeal W)

/-- Few forms have bounded defect. In characteristic `T.p`, for `a' = a + 1`, `t ≥ 2 * (k + 1)`,
`θ ≤ 1`, and `8 * N * k * t * T.P ^ (2 * a') ≤ θ * n`, the index of the two-block parahoric
subgroup times `finrank K (T.defectConditions k n a a' ⊥ (3 * t))` is at most
`(1 + θ) * Fintype.card (Exponent N k n)`. -/
theorem index_mul_finrank_defectConditions_le [CharP K T.p]
    {a a' : Fin k} (ha : a.val + 1 = a'.val) {n t : ℕ} {θ : ℝ}
    (ht : 2 * (k + 1) ≤ t) (hθ : θ ≤ 1)
    (hlarge : 8 * (N : ℝ) * k * t * (T.P : ℝ) ^ (2 * a'.val) ≤ θ * n) :
    letI := T.neZero
    ((parahoricSubgroup (twoBlockLabel (k := k) a'.val) (maximalIdeal W)).index : ℝ) *
        finrank K (T.defectConditions k n a a' ⊥ (3 * t)) ≤
      (1 + θ) * Fintype.card (Exponent N k n) := by
  let := T.neZero
  obtain ⟨D, hD, hvol⟩ := T.exists_finrank_defectConditions_le_volume ha n ht
  obtain _ | k' := k
  · exact a.elim0
  have hn : 0 < n := by
    have hpos : 0 < 8 * (N : ℝ) * (k' + 1 : ℕ) * t * (T.P : ℝ) ^ (2 * a'.val) := by
      have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero T.neZero.ne)
      have ht0 : 0 < (t : ℝ) := Nat.cast_pos.mpr (by omega)
      have hP : 0 < (T.P : ℝ) := Nat.cast_pos.mpr T.P_pos
      positivity
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, mul_zero] at hlarge
      linarith
    · exact hn
  have hidx := index_twoBlock_mul_relIndex_le_index_iwahori (W := W) (k := k' + 1) a'.val
  set A : ℝ := 4 * (t : ℝ) * (T.P : ℝ) ^ (2 * a'.val)
  have hsmall : 2 * (Fintype.card (ZMod N) : ℝ) * k' * A ≤ θ * n := by
    have hk' : (k' : ℝ) ≤ (k' + 1 : ℕ) := by exact_mod_cast k'.le_succ
    calc
      2 * (Fintype.card (ZMod N) : ℝ) * k' * A =
          8 * (N : ℝ) * k' * t * (T.P : ℝ) ^ (2 * a'.val) := by
        simp only [ZMod.card, A]; ring
      _ ≤ 8 * (N : ℝ) * (k' + 1 : ℕ) * t * (T.P : ℝ) ^ (2 * a'.val) := by gcongr
      _ ≤ θ * n := hlarge
  calc
    ((parahoricSubgroup (twoBlockLabel (k := k' + 1) a'.val) (maximalIdeal W)).index : ℝ) *
        finrank K (T.defectConditions (k' + 1) n a a' ⊥ (3 * t)) ≤
        ((parahoricSubgroup (twoBlockLabel (k := k' + 1) a'.val) (maximalIdeal W)).index : ℝ) *
          (((parahoricSubgroup (id : Fin (k' + 1) → Fin (k' + 1)) (maximalIdeal W)).relIndex
            (leviSubgroup (twoBlockLabel (k := k' + 1) a'.val) W) : ℝ) *
            volume.real (T.defectCone a 0 ∩ degreeSlab (k' + 1) D)) := by gcongr
    _ = (((parahoricSubgroup (twoBlockLabel (k := k' + 1) a'.val) (maximalIdeal W)).index : ℝ) *
          ((parahoricSubgroup (id : Fin (k' + 1) → Fin (k' + 1)) (maximalIdeal W)).relIndex
            (leviSubgroup (twoBlockLabel (k := k' + 1) a'.val) W) : ℝ)) *
          volume.real (T.defectCone a 0 ∩ degreeSlab (k' + 1) D) := by ring
    _ ≤ ((iwahori (Fin (k' + 1))ᵒᵈ W).index : ℝ) *
          volume.real (T.defectCone a 0 ∩ degreeSlab (k' + 1) D) := by gcongr
    _ = volume.real (degreeSlab (k' + 1) D) :=
        T.index_iwahori_mul_volume_real_defectCone_inter_degreeSlab a D
    _ ≤ (1 + θ) * ((n + k').choose k' : ℝ) ^ Fintype.card (ZMod N) :=
        volume_real_degreeSlab_le_choose_pow hn (by positivity) hθ (fun s ↦ (hD s).2) hsmall
    _ = (1 + θ) * Fintype.card (Exponent N (k' + 1) n) := by
        rw [ZMod.card, card_exponent, Nat.cast_pow]

end CharacteristicP

end TauCeti.FrobeniusCycle
