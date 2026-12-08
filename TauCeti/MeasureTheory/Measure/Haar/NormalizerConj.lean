/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar

/-!
# Conjugations preserving the Haar measure of a closed subgroup

Let `U` be a closed subgroup of a locally compact group `G` and `μ` a regular Haar measure on `U`.
Conjugation `u ↦ t u t⁻¹` by an element `t` of the normaliser of `U` is a continuous automorphism
of `U` (`Subgroup.normalizerConj`), so it scales `μ` by a positive factor `χ(t)`
(`MeasureTheory.mulEquivHaarChar`), and `t ↦ χ(t)` is multiplicative on the normaliser.

Let `T` be a subgroup of the normaliser and `S ⊆ G` a compact set, and suppose that every `t ∈ T`
is conjugate, by an element of the normaliser, into `S`. As `χ` takes values in a commutative
group, `χ(t) = χ(d⁻¹ t d)`, and the factors `χ(s)` for `s ∈ S` are bounded, since conjugation by
`s ∈ S` maps a compact neighbourhood of `1` in `U` into one fixed compact set. A bounded subgroup
of the positive reals is trivial, so `χ = 1` on `T`: conjugation by every `t ∈ T` preserves `μ`
(`MeasureTheory.Measure.measurePreserving_normalizerConj_of_forall_exists_conj_mem`). For
`T = U` this says that `μ` is right invariant
(`MeasureTheory.Measure.isMulRightInvariant_of_forall_exists_conj_mem`).

Typical applications are to unipotent groups, which are conjugated into a compact set by
dilations, and to compact groups normalising `U`.

## Main definitions

* `Subgroup.normalizerConj`: conjugation by an element of the normaliser of a subgroup, as a
  continuous automorphism of the subgroup.

## Main results

* `MeasureTheory.Measure.measurePreserving_normalizerConj_of_forall_exists_conj_mem`: conjugation
  by the elements of `T` preserves every regular Haar measure of `U`.
* `MeasureTheory.Measure.isMulRightInvariant_of_forall_exists_conj_mem`: if every element of `U`
  is conjugate into a compact set by an element of the normaliser, every regular Haar measure of
  `U` is right invariant.

## References

* The argument is adapted from the Lean project grh-lean, in the community repository
  https://github.com/leanprover-community/riemann-hypothesis (Apache 2.0, descended from
  https://github.com/lsernau/grh-lean) at revision `bc0e48a9c6`, file
  `src/Lib/DiscreteSeries/Bessel/UnipotentHaarMeasure.lean`, declarations
  `New.RealPlace.exists_normalizer_norm_le_and_map_eq` and
  `New.RealPlace.measurePreserving_conj_bessel`. There it is stated for the Bessel subgroup of a
  real unitary group, with the norm of matrices bounding the conjugates; here `G`, `U` and `T`
  are arbitrary and the bound is a compact set.
-/

public section

open MeasureTheory Set Subgroup Topology
open scoped NNReal ENNReal

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (U : Subgroup G)

/-- Conjugation `u ↦ g u g⁻¹` by an element `g` of the normaliser of `U`, as a continuous
automorphism of `U`. -/
def normalizerConj (g : G) (hg : g ∈ normalizer (U : Set G)) : U ≃ₜ* U where
  toFun u := ⟨g * u * g⁻¹, (mem_normalizer_iff.1 hg u).1 u.property⟩
  invFun u := ⟨g⁻¹ * u * g, (mem_normalizer_iff''.1 hg u).1 u.property⟩
  left_inv u := Subtype.ext (by simp [mul_assoc])
  right_inv u := Subtype.ext (by simp [mul_assoc])
  map_mul' u v := Subtype.ext (by simp [mul_assoc])
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable {U}

@[simp]
theorem coe_normalizerConj_apply {g : G} (hg : g ∈ normalizer (U : Set G)) (u : U) :
    (U.normalizerConj g hg u : G) = g * u * g⁻¹ :=
  (rfl)

/-- Conjugation by a product is the composite of the conjugations. -/
theorem normalizerConj_mul {a b : G} (ha : a ∈ normalizer (U : Set G))
    (hb : b ∈ normalizer (U : Set G)) :
    U.normalizerConj (a * b) (mul_mem ha hb) =
      (U.normalizerConj b hb).trans (U.normalizerConj a ha) := by
  ext u
  simp [mul_assoc]

/-- Conjugation by `1` is the identity. -/
@[simp]
theorem normalizerConj_one :
    U.normalizerConj 1 (one_mem _) = ContinuousMulEquiv.refl U := by
  ext u
  simp

end Subgroup

namespace MeasureTheory.Measure

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  {U : Subgroup G} [IsClosed (U : Set G)] [MeasurableSpace U] [BorelSpace U]

/-- **Conjugations that move into a compact set preserve Haar measure.** Let `U` be a closed
subgroup of a locally compact group `G`, `T` a subgroup of `G` normalising `U` and `S ⊆ G` a
compact set such that every `t ∈ T` has a conjugate `d⁻¹ t d ∈ S` by some `d` normalising `U`.
Then conjugation by every `t ∈ T` preserves every regular Haar measure `μ` of `U`. -/
theorem measurePreserving_normalizerConj_of_forall_exists_conj_mem (μ : Measure U)
    [μ.IsHaarMeasure] [μ.Regular] {T : Subgroup G} (hT : T ≤ normalizer (U : Set G)) {S : Set G}
    (hS : IsCompact S) (hTS : ∀ t ∈ T, ∃ d ∈ normalizer (U : Set G), d⁻¹ * t * d ∈ S) {t : G}
    (ht : t ∈ T) : MeasurePreserving (U.normalizerConj t (hT ht)) μ μ := by
  have hU : IsClosed (U : Set G) := ‹_›
  have : LocallyCompactSpace U := hU.isClosedEmbedding_subtypeVal.locallyCompactSpace
  -- `χ g` is the factor by which conjugation by `g` scales Haar measures of `U`.
  let χ : normalizer (U : Set G) →* ℝ≥0 :=
    { toFun g := mulEquivHaarChar (U.normalizerConj g g.property)
      map_one' := by simp
      map_mul' a b := by
        rw [mul_comm]
        exact (congrArg mulEquivHaarChar (Subgroup.normalizerConj_mul a.property b.property)).trans
          mulEquivHaarChar_trans }
  -- Conjugation by `s ∈ S` maps a compact neighbourhood `K` of `1` into the compact set `K'`, so
  -- `χ s * μ K ≤ μ K'`.
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : U)
  let C : Set G := (fun p : G × G ↦ p.1 * p.2 * p.1⁻¹) '' (S ×ˢ (Subtype.val '' K))
  have hK' : IsCompact (Subtype.val ⁻¹' C : Set U) :=
    hU.isClosedEmbedding_subtypeVal.isCompact_preimage
      ((hS.prod (hK.image continuous_subtypeVal)).image (by fun_prop))
  have hμK : μ K ≠ 0 := (measure_pos_of_mem_nhds μ hK1).ne'
  have h_bound (s : normalizer (U : Set G)) (hs : (s : G) ∈ S) :
      (χ s : ℝ≥0∞) * μ K ≤ μ (Subtype.val ⁻¹' C) := by
    have h := mulEquivHaarChar_smul_preimage μ (U.normalizerConj s s.property)
      (X := Subtype.val ⁻¹' C)
    rw [ENNReal.smul_def, smul_eq_mul] at h
    calc (χ s : ℝ≥0∞) * μ K
        ≤ χ s * μ (U.normalizerConj s s.property ⁻¹' (Subtype.val ⁻¹' C)) := by
          gcongr
          exact fun u hu ↦ ⟨(s, u), ⟨hs, u, hu, rfl⟩, rfl⟩
      _ = μ (Subtype.val ⁻¹' C) := h
  -- So `χ t ^ n * μ K ≤ μ K'` for every `t ∈ T` and `n`, which forces `χ t ≤ 1`.
  have h_le (t : G) (ht : t ∈ T) : χ ⟨t, hT ht⟩ ≤ 1 := by
    by_contra! h_gt
    have h_pow (n : ℕ) : ((χ ⟨t, hT ht⟩ ^ n : ℝ≥0) : ℝ≥0∞) * μ K ≤ μ (Subtype.val ⁻¹' C) := by
      obtain ⟨d, hd, hdS⟩ := hTS (t ^ n) (pow_mem ht n)
      have h_conj : χ ⟨t, hT ht⟩ ^ n = χ (⟨d, hd⟩⁻¹ * ⟨t, hT ht⟩ ^ n * ⟨d, hd⟩) := by
        rw [map_mul, map_mul, mul_right_comm, ← map_mul, inv_mul_cancel, map_one, one_mul,
          map_pow]
      rw [h_conj]
      exact h_bound _ hdS
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((μ (Subtype.val ⁻¹' C)).toNNReal / (μ K).toNNReal)
      h_gt
    have hK_top : μ K ≠ ∞ := hK.measure_ne_top
    have hK'_top : μ (Subtype.val ⁻¹' C) ≠ ∞ := hK'.measure_ne_top
    have hμK_pos : 0 < (μ K).toNNReal := ENNReal.toNNReal_pos hμK hK_top
    have h := h_pow n
    rw [← ENNReal.coe_toNNReal hK_top, ← ENNReal.coe_toNNReal hK'_top, ← ENNReal.coe_mul,
      ENNReal.coe_le_coe] at h
    exact (h.trans_lt ((div_lt_iff₀ hμK_pos).1 hn)).false
  -- `χ t * χ t⁻¹ = 1` and both are at most `1`.
  have h_one : χ ⟨t, hT ht⟩ = 1 := by
    have h_mul : χ ⟨t, hT ht⟩ * χ ⟨t⁻¹, hT (inv_mem ht)⟩ = 1 := by
      rw [← map_mul]
      convert map_one χ
      exact Subtype.ext (mul_inv_cancel t)
    refine le_antisymm (h_le t ht) ?_
    calc 1 = χ ⟨t, hT ht⟩ * χ ⟨t⁻¹, hT (inv_mem ht)⟩ := h_mul.symm
      _ ≤ χ ⟨t, hT ht⟩ * 1 := by gcongr; exact h_le t⁻¹ (inv_mem ht)
      _ = χ ⟨t, hT ht⟩ := mul_one _
  refine ⟨by fun_prop, ?_⟩
  have h_map := mulEquivHaarChar_smul_map μ (U.normalizerConj t (hT ht))
  rwa [show mulEquivHaarChar (U.normalizerConj t (hT ht)) = 1 from h_one, one_smul] at h_map

/-- **A subgroup conjugated into a compact set is unimodular.** Let `U` be a closed subgroup of a
locally compact group `G` and `S ⊆ G` a compact set such that every `u ∈ U` has a conjugate
`d⁻¹ u d ∈ S` by some `d` normalising `U`. Then every regular Haar measure of `U` is right
invariant. -/
theorem isMulRightInvariant_of_forall_exists_conj_mem (μ : Measure U) [μ.IsHaarMeasure]
    [μ.Regular] {S : Set G} (hS : IsCompact S)
    (hUS : ∀ u ∈ U, ∃ d ∈ normalizer (U : Set G), d⁻¹ * u * d ∈ S) : μ.IsMulRightInvariant := by
  refine ⟨fun g ↦ ?_⟩
  -- `x * g = g * (g⁻¹ x g)`: conjugation by `g⁻¹` followed by left multiplication by `g`.
  have h := (measurePreserving_normalizerConj_of_forall_exists_conj_mem μ le_normalizer hS hUS
    (inv_mem g.property)).mul_left μ g
  convert h.map_eq using 2
  ext x
  simp [mul_assoc]

end MeasureTheory.Measure
