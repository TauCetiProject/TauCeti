/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.ModularCharacter
public import TauCeti.MeasureTheory.Measure.Haar.IndexRatio
public import TauCeti.Topology.Algebra.Group.Conjugacy
public import TauCeti.Topology.Instances.NNReal
import TauCeti.MeasureTheory.Measure.Haar.InnerAutomorphism

/-!
# Haar measures of a subgroup under conjugation by its normaliser

Let `U` be a closed locally compact subgroup of a topological group `G` and `μ` a regular Haar
measure on `U`.
Conjugation `u ↦ t u t⁻¹` by an element `t` of the normaliser of `U` is a continuous automorphism
of `U` (`Subgroup.normalizerConj`), so it scales `μ` by a positive factor `χ(t)`
(`MeasureTheory.mulEquivHaarChar`), and `t ↦ χ(t)` is a homomorphism on the normaliser
(`Subgroup.conjHaarChar`).

Let `T` be a subgroup of the normaliser and `S ⊆ G` a compact set, and suppose that every `t ∈ T`
is conjugate, by an element of the normaliser, into `S`. As `χ` takes values in a commutative
group, `χ(t) = χ(d⁻¹ t d)`, and the factors `χ(s)` for `s ∈ S` are bounded, since conjugation by
`s ∈ S` maps a compact neighbourhood of `1` in `U` into one fixed compact set. A bounded subgroup
of the positive reals is trivial, so `χ = 1` on `T`: conjugation by every `t ∈ T` preserves `μ`
(`MeasureTheory.Measure.measurePreserving_normalizerConj_of_forall_exists_conj_mem`). For
`T = U` this says that `μ` is right invariant
(`MeasureTheory.Measure.isMulRightInvariant_of_forall_exists_conj_mem`).

Typical applications of this are to unipotent groups, which are conjugated into a compact set by
dilations, and to compact groups normalising `U`.

If instead `U` is a locally profinite subgroup, then `χ(t)` is the conjugation modulus
`Subgroup.conjModulus`, a ratio of indices of compact open subgroups of `U`
(`Subgroup.conjHaarChar_eq_conjModulus`).

## Main definitions

* `Subgroup.conjHaarChar`: the homomorphism `χ` from the normaliser to the nonnegative reals.

## Main results

* `Subgroup.conjHaarChar_inclusion_eq_modularCharacter`: on `U` itself `χ` is the modular
  character of `U`.
* `Subgroup.conjHaarChar_subgroupOf`: `χ` does not change when `U` is read inside an intermediate
  group.
* `MeasureTheory.Measure.measure_preimage_mul_normalizerConj` computes the measure of a
  preimage under a conjugation followed by a left translation.
* `MeasureTheory.Measure.measure_image_normalizerConj_eq_conjHaarChar_mul`,
  `MeasureTheory.Measure.map_normalizerConj_eq_inv_conjHaarChar_smul`: `μ (t X t⁻¹) = χ(t) μ(X)`,
  and the image of `μ` under conjugation by `t` is `χ(t)⁻¹ • μ`.
* `MeasureTheory.Measure.measure_image_normalizerConj`: for `U` locally profinite,
  `μ (t X t⁻¹) = mod_U(t) μ(X)` for the conjugation modulus `mod_U`.
* `MeasureTheory.Measure.exists_forall_conjHaarChar_le`: the factors by which
  conjugations by the elements of a compact set scale Haar measures of `U` are bounded.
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

namespace MeasureTheory.Measure

section Character

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] {U : Subgroup G}
  [IsTopologicalGroup U] [LocallyCompactSpace U]

variable (U) in
/-- **The Haar character of conjugation.** For a locally compact subgroup `U` of a topological
group, the homomorphism sending an element `g` of the normaliser of `U` to the factor by which the
conjugation `u ↦ g u g⁻¹` scales Haar measures of `U`: `μ (g X g⁻¹) = χ(g) μ X` for a regular Haar
measure `μ` on `U` (`MeasureTheory.Measure.measure_image_normalizerConj_eq_conjHaarChar_mul`). For
`U` locally profinite this is `Subgroup.conjModulus` (`Subgroup.conjHaarChar_eq_conjModulus`). -/
noncomputable def _root_.Subgroup.conjHaarChar : normalizer (U : Set G) →* ℝ≥0 where
  toFun g :=
    letI : MeasurableSpace U := borel U
    haveI : BorelSpace U := ⟨rfl⟩
    mulEquivHaarChar (U.normalizerConj g)
  map_one' := by
    borelize ↥U
    rw [normalizerConj_one, mulEquivHaarChar_refl]
  map_mul' a b := by
    borelize ↥U
    rw [normalizerConj_mul, mulEquivHaarChar_trans, mul_comm]

/-- The value of the Haar character of conjugation at `g` is the Haar factor of the automorphism
`u ↦ g u g⁻¹` of `U`, for every Borel measurable structure on `U`. -/
theorem _root_.Subgroup.conjHaarChar_eq_mulEquivHaarChar [MeasurableSpace U] [BorelSpace U]
    (g : normalizer (U : Set G)) :
    U.conjHaarChar g = mulEquivHaarChar (U.normalizerConj g) := by
  borelize ↥U
  rfl

/-- The Haar character of conjugation takes positive values. -/
theorem _root_.Subgroup.conjHaarChar_pos (g : normalizer (U : Set G)) : 0 < U.conjHaarChar g := by
  borelize ↥U
  exact conjHaarChar_eq_mulEquivHaarChar g ▸ mulEquivHaarChar_pos _

/-- On `U` itself the Haar character of conjugation is the modular character of `U`. -/
@[simp]
theorem _root_.Subgroup.conjHaarChar_inclusion_eq_modularCharacter (u : U) :
    U.conjHaarChar (Subgroup.inclusion le_normalizer u) = modularCharacter u := by
  borelize ↥U
  rw [conjHaarChar_eq_mulEquivHaarChar, ← mulEquivHaarChar_conj]
  congr 1
  ext x
  simp

variable [MeasurableSpace U] [BorelSpace U]

/-- Left translation after conjugation scales the measure of a preimage by
the reciprocal of the Haar character of conjugation. -/
theorem measure_preimage_mul_normalizerConj (μ : Measure U) [μ.IsHaarMeasure] [μ.Regular]
    (a : U) (g : normalizer (U : Set G)) (S : Set U) :
    μ (((a * ·) ∘ U.normalizerConj g) ⁻¹' S) = (U.conjHaarChar g : ℝ≥0∞)⁻¹ * μ S := by
  rw [Set.preimage_comp]
  have he := mulEquivHaarChar_smul_preimage μ (X := (a * ·) ⁻¹' S) (U.normalizerConj g)
  rw [← conjHaarChar_eq_mulEquivHaarChar, ENNReal.smul_def, smul_eq_mul, measure_preimage_mul] at he
  rw [← he, ENNReal.inv_mul_cancel_left (by exact_mod_cast (conjHaarChar_pos g).ne')
    ENNReal.coe_ne_top]

/-- **Conjugation by `g` scales measures of images by the Haar character of conjugation**:
`μ (g X g⁻¹) = χ(g) μ X` for a regular Haar measure `μ` of `U`. -/
theorem measure_image_normalizerConj_eq_conjHaarChar_mul (μ : Measure U) [μ.IsHaarMeasure]
    [μ.Regular] (g : normalizer (U : Set G)) (X : Set U) :
    μ (U.normalizerConj g '' X) = U.conjHaarChar g * μ X := by
  rw [measure_image_eq_mulEquivHaarChar_mul, conjHaarChar_eq_mulEquivHaarChar]

/-- The image of a regular Haar measure `μ` of `U` under the conjugation `u ↦ g u g⁻¹` is
`χ(g)⁻¹ • μ`, for the Haar character `χ` of conjugation. -/
theorem map_normalizerConj_eq_inv_conjHaarChar_smul (μ : Measure U) [μ.IsHaarMeasure] [μ.Regular]
    (g : normalizer (U : Set G)) :
    μ.map (U.normalizerConj g) = (U.conjHaarChar g)⁻¹ • μ := by
  rw [eq_inv_smul_iff₀ (conjHaarChar_pos g).ne', conjHaarChar_eq_mulEquivHaarChar,
    mulEquivHaarChar_smul_map]

end Character

/-- **The Haar character of conjugation in an intermediate group.** For `U ≤ P`, conjugation by
`g ∈ P` scales the Haar measures of `U` by the same factor whether `U` is read inside `P`, as
`U.subgroupOf P`, or inside `G`. -/
theorem _root_.Subgroup.conjHaarChar_subgroupOf {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {U P : Subgroup G} [LocallyCompactSpace U] (h : U ≤ P)
    (g : normalizer (U.subgroupOf P : Set P)) (hg : ((g : P) : G) ∈ normalizer (U : Set G)) :
    haveI := Subgroup.locallyCompactSpace_subgroupOf h
    (U.subgroupOf P).conjHaarChar g = U.conjHaarChar ⟨(g : P), hg⟩ := by
  have := Subgroup.locallyCompactSpace_subgroupOf h
  borelize ↥U ↥(U.subgroupOf P)
  rw [conjHaarChar_eq_mulEquivHaarChar, conjHaarChar_eq_mulEquivHaarChar]
  refine mulEquivHaarChar_eq_of_semiconj (subgroupOfContinuousMulEquivOfLe h) fun u ↦ ?_
  ext
  simp

section LocallyProfinite

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] (N : Subgroup G)
  [NonarchimedeanGroup N] [LocallyCompactSpace N]

/-- **Conjugation by `m` scales the regular Haar measures of a locally profinite subgroup `N` by the
conjugation modulus** `mod_N(m)`. -/
theorem _root_.Subgroup.conjHaarChar_eq_conjModulus (m : normalizer (N : Set G)) :
    N.conjHaarChar m = (N.conjModulus m : ℝ≥0) := by
  borelize ↥N
  rw [conjHaarChar_eq_mulEquivHaarChar, mulEquivHaarChar_eq_modulus, conjModulus_apply]

/-- The volume of `m X m⁻¹` for a regular Haar measure `μ` of a locally profinite subgroup `N` is
`mod_N(m)` times the volume of `X`. -/
theorem measure_image_normalizerConj [MeasurableSpace N] [BorelSpace N] (μ : Measure N)
    [μ.IsHaarMeasure] [μ.Regular] (m : normalizer (N : Set G)) (X : Set N) :
    μ (N.normalizerConj m '' X) = ((N.conjModulus m : ℝ≥0) : ℝ≥0∞) * μ X := by
  rw [measure_image_normalizerConj_eq_conjHaarChar_mul, conjHaarChar_eq_conjModulus]

end LocallyProfinite

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {U : Subgroup G}
  [IsClosed (U : Set G)] [LocallyCompactSpace U]

/-- **Conjugation factors are bounded on compact sets.** Let `U` be a closed locally compact
subgroup of a topological group `G` and `S ⊆ G` a compact set. The factors by which conjugations by
the elements of `S` normalising `U` scale Haar measures of `U` are bounded. -/
theorem exists_forall_conjHaarChar_le {S : Set G} (hS : IsCompact S) :
    ∃ M : ℝ≥0, ∀ s : normalizer (U : Set G), (s : G) ∈ S → U.conjHaarChar s ≤ M := by
  borelize ↥U
  have hU : IsClosed (U : Set G) := ‹_›
  -- Conjugation by `s ∈ S` maps a compact neighbourhood `K` of `1` into the compact set `K'`, so
  -- it scales Haar measure by at most `μ K' / μ K`.
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : U)
  let C : Set G := (fun p : G × G ↦ p.1 * p.2 * p.1⁻¹) '' (S ×ˢ (Subtype.val '' K))
  have hK' : IsCompact (Subtype.val ⁻¹' C : Set U) :=
    hU.isClosedEmbedding_subtypeVal.isCompact_preimage
      ((hS.prod (hK.image continuous_subtypeVal)).image (by fun_prop))
  let μ : Measure U := haar
  have hμK : 0 < (μ K).toNNReal :=
    ENNReal.toNNReal_pos (measure_pos_of_mem_nhds μ hK1).ne' hK.measure_ne_top
  refine ⟨(μ (Subtype.val ⁻¹' C)).toNNReal / (μ K).toNNReal, fun s hsS ↦ ?_⟩
  have h := mulEquivHaarChar_smul_preimage μ (U.normalizerConj s) (X := Subtype.val ⁻¹' C)
  rw [← conjHaarChar_eq_mulEquivHaarChar, ENNReal.smul_def, smul_eq_mul] at h
  have h_le : (U.conjHaarChar s : ℝ≥0∞) * μ K ≤ μ (Subtype.val ⁻¹' C) := by
    rw [← h]
    gcongr
    exact fun u hu ↦ ⟨(s, u), ⟨hsS, u, hu, rfl⟩, (coe_normalizerConj_apply U s u).symm⟩
  rw [← ENNReal.coe_toNNReal hK.measure_ne_top, ← ENNReal.coe_toNNReal hK'.measure_ne_top,
    ← ENNReal.coe_mul, ENNReal.coe_le_coe] at h_le
  exact (le_div_iff₀ hμK).2 h_le

variable [MeasurableSpace U] [BorelSpace U]

/-- **Conjugations that move into a compact set preserve Haar measure.** Let `U` be a closed locally
compact subgroup of a topological group `G`, `T` a subgroup of `G` normalising `U` and `S ⊆ G` a
compact set such that every `t ∈ T` has a conjugate `d⁻¹ t d ∈ S` by some `d` normalising `U`. Then
conjugation by every `t ∈ T` preserves every regular Haar measure `μ` of `U`. -/
theorem measurePreserving_normalizerConj_of_forall_exists_conj_mem (μ : Measure U)
    [μ.IsHaarMeasure] [μ.Regular] {T : Subgroup G} (hT : T ≤ normalizer (U : Set G)) {S : Set G}
    (hS : IsCompact S) (hTS : ∀ t ∈ T, ∃ d ∈ normalizer (U : Set G), d⁻¹ * t * d ∈ S) {t : G}
    (ht : t ∈ T) : MeasurePreserving (U.normalizerConj ⟨t, hT ht⟩) μ μ := by
  -- `χ g` is the factor by which conjugation by `g` scales Haar measures of `U`.
  let χ := U.conjHaarChar
  obtain ⟨M, hM⟩ := exists_forall_conjHaarChar_le (U := U) hS
  -- `χ x = χ (d⁻¹ x d) ≤ M` for `x ∈ T`, as `χ` takes values in a commutative monoid.
  have hχM : ∀ x ∈ T.subgroupOf (normalizer (U : Set G)), χ x ≤ M := fun x hx ↦ by
    obtain ⟨d, hd, hdS⟩ := hTS x (mem_subgroupOf.1 hx)
    have h_conj : χ x = χ (⟨d, hd⟩⁻¹ * x * ⟨d, hd⟩) :=
      isConj_iff_eq.1 (χ.map_isConj (isConj_iff.2 ⟨⟨d, hd⟩⁻¹, by rw [inv_inv]⟩))
    exact h_conj ▸ hM _ hdS
  have h_one : χ ⟨t, hT ht⟩ = 1 :=
    χ.eq_one_of_mem_of_forall_le hχM (mem_subgroupOf.2 ht)
  refine ⟨by fun_prop, ?_⟩
  rw [map_normalizerConj_eq_inv_conjHaarChar_smul, h_one, inv_one, one_smul]

/-- **A subgroup conjugated into a compact set is unimodular.** Let `U` be a closed locally compact
subgroup of a topological group `G` and `S ⊆ G` a compact set such that every `u ∈ U` has a
conjugate `d⁻¹ u d ∈ S` by some `d` normalising `U`. Then every regular Haar measure of `U` is right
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
