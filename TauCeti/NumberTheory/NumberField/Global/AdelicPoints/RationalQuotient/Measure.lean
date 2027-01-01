/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Finite
public import TauCeti.Algebra.AlgebraicGroup.RealCharacterSpace.IntegralLattice
public import TauCeti.MeasureTheory.Group.QuotientMeasure.Discrete
public import TauCeti.MeasureTheory.Group.TypeTags
public import TauCeti.MeasureTheory.Measure.Haar.Prod.Factor
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.RationalQuotient.SplitComponent
import TauCeti.MeasureTheory.Constructions.BorelSpace.OrbitQuotient
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Measure.Count.Basic
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Modulus.ModularCharacter
import TauCeti.NumberTheory.NumberField.Countable

/-!
# The measure on the automorphic quotient

Let `G = Spec H` be a connected reductive group over a number field `K`, and let `μ` be a Haar
measure on `G(𝔸_K)`. This file defines the invariant measure on the automorphic quotient
`G(K) \ G(𝔸_K)^1` attached to `μ`, with a normalization that depends on no choice.

The Harish-Chandra map identifies `G(𝔸_K)` with `G(𝔸_K)^1 × a_G`. The space `a_G` has the Haar
measure `λ` that gives the fundamental domains of the lattice `Hom_ℤ(X*_K(G), ℤ)` measure one
(`TauCeti.RealCharacterSpace.integralLatticeHaar`). So there is exactly one measure on `G(𝔸_K)^1`
whose product with `λ` is `μ`. Its quotient by the discrete subgroup `G(K)`, with counting measure,
is the measure on `G(K) \ G(𝔸_K)^1`. The homeomorphism with `G(K) A_G(ℝ)^0 \ G(𝔸_K)` transports it
to the other form of the automorphic quotient, where it is invariant under all of `G(𝔸_K)`.

The constructions are defined for every left invariant measure `μ` that is finite on compact sets,
not only for Haar measures. Scaling `μ` by `c : ℝ≥0` scales the measures attached to it by `c`.

## Main declarations

* `TauCeti.AdelicPoints.normOneMeasure`: the measure on `G(𝔸_K)^1`, with
  `TauCeti.AdelicPoints.measurePreserving_normOneMeasure_prod` and
  `TauCeti.AdelicPoints.eq_normOneMeasure`, which characterize it.
* `TauCeti.AdelicPoints.automorphicMeasure`: the measure on `G(K) \ G(𝔸_K)^1`. It is finite on
  compact sets, nonzero if `μ` is, and invariant under right translation by `G(𝔸_K)^1`.
* `TauCeti.AdelicPoints.measure_mul_eq_automorphicMeasure_mul`: the normalization
  `μ(A · exp E) = vol([A]) λ(E)`, for a measurable set `A` in `G(𝔸_K)^1` that embeds
  in the quotient.
* `TauCeti.AdelicPoints.splitAutomorphicMeasure`: the measure on `G(K) A_G(ℝ)^0 \ G(𝔸_K)`. It is
  invariant under right translation by `G(𝔸_K)`. If `G` has no nontrivial rational character, it is
  the quotient of `μ` by `G(K)` (`TauCeti.AdelicPoints.splitAutomorphicMeasure_of_subsingleton`).

## References

* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §3, p. 16.
* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), Theorem 5.8, p. 22.
-/

public section

noncomputable section

open MeasureTheory Measure MulAction NumberField TauCeti.CommHopfAlgCat
open TauCeti.RealCharacterSpace (integralLatticeHaar)
open scoped NNReal Pointwise

universe u

namespace TauCeti.AdelicPoints

variable {K : Type u} [Field K] [NumberField K] {H : FiniteTypeCommHopfAlgCat.{u, u} K}
  (hH : reductiveCommHopfAlgProperty K H)
  [MeasurableSpace (AdelicPoints (𝓞 K) K H)] [BorelSpace (AdelicPoints (𝓞 K) K H)]
  (μ : Measure (AdelicPoints (𝓞 K) K H)) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]

/-! ### The measure on the norm-one subgroup -/

private instance isFiniteMeasureOnCompacts_map_symm : IsFiniteMeasureOnCompacts
    (μ.map (normOneProdRealCharacterSpaceEquiv hH).symm) :=
  Measure.IsFiniteMeasureOnCompacts.map μ (normOneProdRealCharacterSpaceEquiv hH).symm.toHomeomorph

private instance isMulLeftInvariant_map_symm :
    (μ.map (normOneProdRealCharacterSpaceEquiv hH).symm).IsMulLeftInvariant :=
  isMulLeftInvariant_map (normOneProdRealCharacterSpaceEquiv hH).symm.toMulEquiv.toMulHom
    (normOneProdRealCharacterSpaceEquiv hH).symm.continuous.measurable
    (normOneProdRealCharacterSpaceEquiv hH).symm.surjective

variable (K H) in
/-- The Haar measure on `a_G`, as a measure on the multiplicative type tag of `a_G`. -/
private def integralLatticeHaarMul : Measure (Multiplicative (RealCharacterSpace K H)) :=
  integralLatticeHaar K H

private instance isHaarMeasure_integralLatticeHaarMul :
    IsHaarMeasure (integralLatticeHaarMul K H) :=
  instIsHaarMeasureMultiplicative (integralLatticeHaar K H)

/-- **The measure on `G(𝔸_K)^1` attached to a Haar measure on `G(𝔸_K)`**: the measure whose product
with the Haar measure `integralLatticeHaar` on `a_G` is `μ`, for the decomposition
`G(𝔸_K) = G(𝔸_K)^1 × a_G` (`TauCeti.AdelicPoints.measurePreserving_normOneMeasure_prod`). -/
def normOneMeasure : Measure (normOne K H) :=
  haarFstFactor (μ.map (normOneProdRealCharacterSpaceEquiv hH).symm) (integralLatticeHaarMul K H)

/-- The multiplication `G(𝔸_K)^1 × a_G → G(𝔸_K)` as a measurable equivalence. -/
private def mulMeasurableEquiv :
    normOne K H × RealCharacterSpace K H ≃ᵐ AdelicPoints (𝓞 K) K H :=
  (((Homeomorph.refl (normOne K H)).prodCongr Homeomorph.ofAdd).trans
    (normOneProdRealCharacterSpaceEquiv hH).toHomeomorph).toMeasurableEquiv

private theorem coe_mulMeasurableEquiv :
    ⇑(mulMeasurableEquiv hH) = fun p : normOne K H × RealCharacterSpace K H ↦
      (p.1 * splitComponentSection hH (.ofAdd p.2) : AdelicPoints (𝓞 K) K H) :=
  funext fun p ↦ by simp [mulMeasurableEquiv]

/-- The defining property of `normOneMeasure`, with the type tag on `a_G` removed. -/
private theorem normOneMeasure_prod : (normOneMeasure hH μ).prod (integralLatticeHaar K H) =
    μ.map (mulMeasurableEquiv hH).symm := by
  have h_meas : Measurable (Multiplicative.toAdd : Multiplicative (RealCharacterSpace K H) → _) :=
    continuous_toAdd.measurable
  have h_symm : Measurable (normOneProdRealCharacterSpaceEquiv hH).symm :=
    (normOneProdRealCharacterSpaceEquiv hH).symm.continuous.measurable
  -- `Multiplicative.toAdd` is the identity map, and the tagged measure is the same measure.
  have h_tag : (integralLatticeHaarMul K H).map Multiplicative.toAdd = integralLatticeHaar K H :=
    Measure.map_id
  have h := congrArg (Measure.map (Prod.map id Multiplicative.toAdd)) <| haarFstFactor_prod
    (μ.map (normOneProdRealCharacterSpaceEquiv hH).symm) (integralLatticeHaarMul K H)
  rw [← map_prod_map _ _ measurable_id h_meas, Measure.map_id, h_tag,
    Measure.map_map (measurable_id.prodMap h_meas) h_symm] at h
  refine h.trans (congrArg μ.map (funext fun x ↦ (mulMeasurableEquiv hH).injective ?_))
  rw [MeasurableEquiv.apply_symm_apply, coe_mulMeasurableEquiv]
  exact (normOneProdRealCharacterSpaceEquiv_apply hH _).symm.trans
    ((normOneProdRealCharacterSpaceEquiv hH).apply_symm_apply x)

/-- **The normalization of the measure on `G(𝔸_K)^1`**: multiplication `G(𝔸_K)^1 × a_G → G(𝔸_K)`,
with `a_G` identified with `A_G(ℝ)^0`, carries the product of `normOneMeasure hH μ` and the Haar
measure on `a_G` to `μ`. -/
theorem measurePreserving_normOneMeasure_prod :
    MeasurePreserving (fun p : normOne K H × RealCharacterSpace K H ↦
        (p.1 * splitComponentSection hH (.ofAdd p.2) : AdelicPoints (𝓞 K) K H))
      ((normOneMeasure hH μ).prod (integralLatticeHaar K H)) μ := by
  rw [← coe_mulMeasurableEquiv]
  exact ⟨(mulMeasurableEquiv hH).measurable,
    (mulMeasurableEquiv hH).map_apply_eq_iff_map_symm_apply_eq.2 (normOneMeasure_prod hH μ)⟩

variable {μ} in
/-- **Uniqueness of the measure on `G(𝔸_K)^1`**: a measure on `G(𝔸_K)^1` whose product with the Haar
measure on `a_G` is carried to `μ` by multiplication is the measure `normOneMeasure hH μ`. -/
theorem eq_normOneMeasure {ρ : Measure (normOne K H)}
    (hρ : MeasurePreserving (fun p : normOne K H × RealCharacterSpace K H ↦
        (p.1 * splitComponentSection hH (.ofAdd p.2) : AdelicPoints (𝓞 K) K H))
      (ρ.prod (integralLatticeHaar K H)) μ) :
    ρ = normOneMeasure hH μ := by
  rw [← coe_mulMeasurableEquiv] at hρ
  obtain ⟨C, hC, hC0⟩ :=
    (integralLatticeHaar K H).exists_isCompact_measure_ne_zero (NeZero.ne _)
  exact eq_of_prod_eq_right ⟨C, hC0, hC.measure_ne_top⟩ <|
    ((mulMeasurableEquiv hH).map_apply_eq_iff_map_symm_apply_eq.1 hρ.map_eq).trans
      (normOneMeasure_prod hH μ).symm

instance isFiniteMeasureOnCompacts_normOneMeasure :
    IsFiniteMeasureOnCompacts (normOneMeasure hH μ) :=
  isFiniteMeasureOnCompacts_haarFstFactor _ _

instance isMulLeftInvariant_normOneMeasure : (normOneMeasure hH μ).IsMulLeftInvariant :=
  isMulLeftInvariant_haarFstFactor _ _

instance isHaarMeasure_normOneMeasure (μ : Measure (AdelicPoints (𝓞 K) K H)) [μ.IsHaarMeasure] :
    (normOneMeasure hH μ).IsHaarMeasure :=
  isHaarMeasure_haarFstFactor _ _

/-- The measure on `G(𝔸_K)^1` is not zero if `μ` is not zero. -/
instance neZero_normOneMeasure [NeZero μ] : NeZero (normOneMeasure hH μ) where
  out h := NeZero.ne μ <| by
    rw [← (measurePreserving_normOneMeasure_prod hH μ).map_eq, h, Measure.zero_prod,
      Measure.map_zero]

/-- The measure on `G(𝔸_K)^1` is right invariant, as the group `G(𝔸_K)` is unimodular. -/
instance isMulRightInvariant_normOneMeasure : (normOneMeasure hH μ).IsMulRightInvariant := by
  have : (haar : Measure (AdelicPoints (𝓞 K) K H)).IsMulRightInvariant :=
    isMulRightInvariant_of_modularCharacter_eq_one _ <|
      DFunLike.congr_fun (modularCharacter_adelicPoints_eq_one hH)
  have : μ.IsMulRightInvariant := by
    rw [isMulLeftInvariant_eq_smul μ haar]
    infer_instance
  have : (μ.map (normOneProdRealCharacterSpaceEquiv hH).symm).IsMulRightInvariant :=
    isMulRightInvariant_map (normOneProdRealCharacterSpaceEquiv hH).symm.toMulEquiv.toMulHom
      (normOneProdRealCharacterSpaceEquiv hH).symm.continuous.measurable
      (normOneProdRealCharacterSpaceEquiv hH).symm.surjective
  exact isMulRightInvariant_haarFstFactor

/-- Scaling the measure on `G(𝔸_K)` scales the measure on `G(𝔸_K)^1`. -/
@[simp]
theorem normOneMeasure_smul (c : ℝ≥0) :
    normOneMeasure hH (c • μ) = c • normOneMeasure hH μ := by
  have h := measurePreserving_normOneMeasure_prod hH μ
  refine (eq_normOneMeasure hH ⟨h.measurable, ?_⟩).symm
  rw [prod_smul_left, Measure.map_smul _ h.measurable.aemeasurable, h.map_eq]

/-- **The measure of a product set**: `μ(A · exp E)` is the product of the measure of `A` in
`G(𝔸_K)^1` and the measure of `E` in `a_G`. Here `exp E` is the set of `a ∈ A_G(ℝ)^0` with
`H_G(a) ∈ E`. -/
theorem measure_mul_eq_normOneMeasure_mul (A : Set (normOne K H))
    (E : Set (RealCharacterSpace K H)) :
    μ ((↑) '' A * {a ∈ (splitComponent H : Set (AdelicPoints (𝓞 K) K H)) |
      (harishChandra K H a).toAdd ∈ E}) = normOneMeasure hH μ A * integralLatticeHaar K H E := by
  have h := (mulMeasurableEquiv hH).measurableEmbedding
  rw [coe_mulMeasurableEquiv] at h
  conv_lhs => rw [← (measurePreserving_normOneMeasure_prod hH μ).map_eq, h.map_apply]
  rw [← Measure.prod_prod]
  congr 1
  ext p
  refine ⟨?_, fun hp ↦ Set.mul_mem_mul ⟨p.1, hp.1, rfl⟩ ⟨splitComponentSection_mem hH _, ?_⟩⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, b, ⟨hb, hbE⟩, hab⟩
    have hp : (a, (harishChandra K H b).toAdd) = p := h.injective <| by
      simpa [splitComponentSection_harishChandra hH hb] using hab
    exact hp ▸ ⟨ha, hbE⟩
  · simpa using hp.2

/-- **Groups without rational characters.** If `G` has no nontrivial rational character, then
`G(𝔸_K)^1` is all of `G(𝔸_K)`, and the measure on it is `μ`. -/
theorem map_normOneMeasure_of_subsingleton [Subsingleton (GroupLike K H)] :
    (normOneMeasure hH μ).map (↑) = μ := by
  have h := measurePreserving_normOneMeasure_prod hH μ
  rw [RealCharacterSpace.integralLatticeHaar_eq_dirac, Measure.prod_dirac] at h
  have h_map := h.map_eq
  rw [Measure.map_map h.measurable (by fun_prop)] at h_map
  simpa [Function.comp_def] using h_map

/-! ### The measure on the quotient of the norm-one subgroup -/

/-- **The measure on the automorphic quotient `G(K) \ G(𝔸_K)^1`** attached to a Haar measure `μ` on
`G(𝔸_K)`: the quotient, by `G(K)` with counting measure, of the measure `normOneMeasure hH μ` on
`G(𝔸_K)^1`. Its normalization is `TauCeti.AdelicPoints.measure_mul_eq_automorphicMeasure_mul`. -/
def automorphicMeasure :
    Measure (orbitRel.Quotient (rationalSubgroupOfNormOne K H) (normOne K H)) :=
  (count : Measure (rationalSubgroupOfNormOne K H)).quotientMeasure (normOneMeasure hH μ)

theorem automorphicMeasure_def : automorphicMeasure hH μ =
    (count : Measure (rationalSubgroupOfNormOne K H)).quotientMeasure (normOneMeasure hH μ) := by
  rw [automorphicMeasure]

/-- The measure on `G(K) \ G(𝔸_K)^1` of a set is the measure of the part of a fundamental domain
over it. -/
instance quotientMeasureEqMeasurePreimage_automorphicMeasure :
    QuotientMeasureEqMeasurePreimage (normOneMeasure hH μ) (automorphicMeasure hH μ) :=
  Subgroup.quotientMeasureEqMeasurePreimage_quotientMeasure_count _ _

/-- The measure on `G(K) \ G(𝔸_K)^1` is finite on compact sets. -/
instance isFiniteMeasureOnCompacts_automorphicMeasure :
    IsFiniteMeasureOnCompacts (automorphicMeasure hH μ) :=
  isFiniteMeasureOnCompacts_quotientMeasure measurePreserving_cutoffMeasure

/-- The measure on `G(K) \ G(𝔸_K)^1` is not zero if `μ` is not zero. -/
instance neZero_automorphicMeasure [NeZero μ] : NeZero (automorphicMeasure hH μ) where
  out h := NeZero.ne (normOneMeasure hH μ) <| by
    rw [← orbitUnfold_quotientMeasure (ν := (count : Measure (rationalSubgroupOfNormOne K H)))
      (μ := normOneMeasure hH μ) measurePreserving_cutoffMeasure, ← automorphicMeasure_def, h,
      orbitUnfold_zero]

/-- **Invariance**: the measure on `G(K) \ G(𝔸_K)^1` is invariant under the right translations
`[x] ↦ [x g]` by the elements `g` of `G(𝔸_K)^1`, that is under the left action of the opposite
group. -/
instance smulInvariantMeasure_automorphicMeasure :
    SMulInvariantMeasure (normOne K H)ᵐᵒᵖ
      (orbitRel.Quotient (rationalSubgroupOfNormOne K H) (normOne K H))
      (automorphicMeasure hH μ) :=
  smulInvariantMeasure_quotientMeasure measurePreserving_cutoffMeasure _

/-- Scaling the Haar measure on `G(𝔸_K)` by `c` scales the measure on
`G(K) \ G(𝔸_K)^1` by `c`. -/
@[simp]
theorem automorphicMeasure_smul (c : ℝ≥0) :
    automorphicMeasure hH (c • μ) = c • automorphicMeasure hH μ := by
  rw [automorphicMeasure_def, normOneMeasure_smul, quotientMeasure_smul_right,
    automorphicMeasure_def]

/-- **The normalization of the measure on the automorphic quotient**: let `A` be a measurable set in
`G(𝔸_K)^1` that contains at most one element of each coset `G(K) x`, and let `E` be a set in `a_G`.
Then `μ(A · exp E) = vol([A]) λ(E)`, where `vol` is the measure on `G(K) \ G(𝔸_K)^1`, `λ` is the
Haar measure on `a_G` that gives the fundamental domains of the lattice `Hom_ℤ(X*_K(G), ℤ)` measure
one, and `exp E` is the set of `a ∈ A_G(ℝ)^0` with `H_G(a) ∈ E`. -/
theorem measure_mul_eq_automorphicMeasure_mul {A : Set (normOne K H)} (hA : MeasurableSet A)
    (h : A.InjOn (Quotient.mk (orbitRel (rationalSubgroupOfNormOne K H) (normOne K H))))
    (E : Set (RealCharacterSpace K H)) :
    μ ((↑) '' A * {a ∈ (splitComponent H : Set (AdelicPoints (𝓞 K) K H)) |
      (harishChandra K H a).toAdd ∈ E}) =
      automorphicMeasure hH μ (Quotient.mk _ '' A) * integralLatticeHaar K H E := by
  rw [measure_mul_eq_normOneMeasure_mul hH, automorphicMeasure_def,
    Subgroup.quotientMeasure_count_image_mk _ _ hA h]

/-! ### The measure on the quotient by the split component

The proofs in this section use that `G(K) A_G(ℝ)^0` is closed
(`TauCeti.AdelicPoints.isClosed_rationalSplitSubgroup`). With this fact in the context, instance
search finds that its action on `G(𝔸_K)` is proper, and so that the quotient σ-algebra on
`G(K) A_G(ℝ)^0 \ G(𝔸_K)` is the Borel σ-algebra (`MulAction.borelSpace_orbitRel_quotient`). -/

/-- **The measure on the automorphic quotient `G(K) A_G(ℝ)^0 \ G(𝔸_K)`** attached to a Haar measure
on `G(𝔸_K)`: the image of `automorphicMeasure hH μ` under the homeomorphism
`TauCeti.AdelicPoints.normOneQuotientHomeomorph`. -/
def splitAutomorphicMeasure :
    Measure (orbitRel.Quotient (rationalSplitSubgroup H) (AdelicPoints (𝓞 K) K H)) :=
  (automorphicMeasure hH μ).map (normOneQuotientHomeomorph hH)

/-- The homeomorphism `G(K) \ G(𝔸_K)^1 ≃ₜ G(K) A_G(ℝ)^0 \ G(𝔸_K)` preserves the measures. -/
theorem measurePreserving_normOneQuotientHomeomorph :
    MeasurePreserving (normOneQuotientHomeomorph hH) (automorphicMeasure hH μ)
      (splitAutomorphicMeasure hH μ) :=
  have := isClosed_rationalSplitSubgroup hH
  ⟨(normOneQuotientHomeomorph hH).measurable, rfl⟩

/-- The measure on `G(K) A_G(ℝ)^0 \ G(𝔸_K)` is finite on compact sets. -/
instance isFiniteMeasureOnCompacts_splitAutomorphicMeasure :
    IsFiniteMeasureOnCompacts (splitAutomorphicMeasure hH μ) :=
  have := isClosed_rationalSplitSubgroup hH
  Measure.IsFiniteMeasureOnCompacts.map _ (normOneQuotientHomeomorph hH)

/-- The measure on `G(K) A_G(ℝ)^0 \ G(𝔸_K)` is not zero if `μ` is not zero. -/
instance neZero_splitAutomorphicMeasure [NeZero μ] : NeZero (splitAutomorphicMeasure hH μ) where
  out h := NeZero.ne (automorphicMeasure hH μ) <|
    (Measure.map_eq_zero_iff
      (measurePreserving_normOneQuotientHomeomorph hH μ).measurable.aemeasurable).1 h

/-- **Invariance**: the measure on `G(K) A_G(ℝ)^0 \ G(𝔸_K)` is invariant under right translation by
all of `G(𝔸_K)`. The elements of `A_G(ℝ)^0` act trivially, since they are central. -/
instance smulInvariantMeasure_splitAutomorphicMeasure :
    SMulInvariantMeasure (AdelicPoints (𝓞 K) K H)ᵐᵒᵖ
      (orbitRel.Quotient (rationalSplitSubgroup H) (AdelicPoints (𝓞 K) K H))
      (splitAutomorphicMeasure hH μ) := by
  have := isClosed_rationalSplitSubgroup hH
  refine ⟨fun g s hs ↦ ?_⟩
  have h_semiconj : Function.Semiconj (normOneQuotientHomeomorph hH)
      (MulOpposite.op (normOneProj hH g.unop) • ·) (g • ·) :=
    Function.Semiconj.inverse_left (normOneQuotientHomeomorph_symm_op_smul hH g.unop)
      (normOneQuotientHomeomorph hH).apply_symm_apply
      (normOneQuotientHomeomorph hH).symm_apply_apply
  exact ((measurePreserving_normOneQuotientHomeomorph hH μ).of_semiconj
    (measurePreserving_smul _ _) h_semiconj
    (continuous_const_smul g).measurable).measure_preimage hs.nullMeasurableSet

/-- Scaling the Haar measure on `G(𝔸_K)` by `c` scales the measure on `G(K) A_G(ℝ)^0 \ G(𝔸_K)`
by `c`. -/
@[simp]
theorem splitAutomorphicMeasure_smul (c : ℝ≥0) :
    splitAutomorphicMeasure hH (c • μ) = c • splitAutomorphicMeasure hH μ := by
  have := isClosed_rationalSplitSubgroup hH
  rw [splitAutomorphicMeasure, automorphicMeasure_smul,
    Measure.map_smul _ (normOneQuotientHomeomorph hH).measurable.aemeasurable,
    splitAutomorphicMeasure]

/-- **The normalization of the measure on `G(K) A_G(ℝ)^0 \ G(𝔸_K)`**: if a measurable set `A` in
`G(𝔸_K)^1` contains at most one element of each coset `G(K) x`, then `μ(A · exp E) = vol([A]) λ(E)`
for every set `E` in `a_G`, as in `TauCeti.AdelicPoints.measure_mul_eq_automorphicMeasure_mul`. -/
theorem measure_mul_eq_splitAutomorphicMeasure_mul {A : Set (normOne K H)} (hA : MeasurableSet A)
    (h : A.InjOn (Quotient.mk (orbitRel (rationalSubgroupOfNormOne K H) (normOne K H))))
    (E : Set (RealCharacterSpace K H)) :
    μ ((↑) '' A * {a ∈ (splitComponent H : Set (AdelicPoints (𝓞 K) K H)) |
      (harishChandra K H a).toAdd ∈ E}) =
      splitAutomorphicMeasure hH μ (Quotient.mk _ '' ((↑) '' A)) * integralLatticeHaar K H E := by
  have := isClosed_rationalSplitSubgroup hH
  have h_image : normOneQuotientHomeomorph hH '' (Quotient.mk _ '' A) =
      Quotient.mk _ '' ((↑) '' A) := by
    simp only [Set.image_image, normOneQuotientHomeomorph_mk]
  rw [measure_mul_eq_automorphicMeasure_mul hH μ hA h, ← h_image, splitAutomorphicMeasure,
    (normOneQuotientHomeomorph hH).measurableEmbedding.map_apply,
    (normOneQuotientHomeomorph hH).preimage_image]

/-- **Groups without rational characters.** If `G` has no nontrivial rational character, then the
measure on `G(K) A_G(ℝ)^0 \ G(𝔸_K) = G(K) \ G(𝔸_K)` is the quotient of `μ` by counting measure. -/
theorem splitAutomorphicMeasure_of_subsingleton [Subsingleton (GroupLike K H)] :
    splitAutomorphicMeasure hH μ =
      (count : Measure (rationalSplitSubgroup H)).quotientMeasure μ := by
  have h_range := rationalSplitSubgroup_eq_range H
  have : DiscreteTopology (rationalSplitSubgroup H) := h_range ▸ inferInstance
  have : Countable (rationalSplitSubgroup H) := Subgroup.countable_of_discreteTopology _
  have := isClosed_rationalSplitSubgroup hH
  have : MeasurableSMul₂ (rationalSplitSubgroup H) (AdelicPoints (𝓞 K) K H) :=
    measurableSMul₂_of_countable
  -- The inclusion of `G(𝔸_K)^1` is equivariant for the isomorphism of the two copies of `G(K)`.
  let e : rationalSubgroupOfNormOne K H ≃* rationalSplitSubgroup H :=
    (Subgroup.subgroupOfEquivOfLe (range_diagonal_le_normOne K H)).trans
      (MulEquiv.subgroupCongr h_range.symm)
  let φ : normOne K H →ₑ[e] AdelicPoints (𝓞 K) K H :=
    ⟨(↑), fun γ x ↦ by simp [e, Subgroup.smul_def]⟩
  have h := measurePreserving_orbitRelQuotientMap_quotientMeasure (μ' := μ)
    e.toEquiv.measurePreserving_count measurePreserving_cutoffMeasure φ
    ⟨measurable_subtypeVal, map_normOneMeasure_of_subsingleton hH μ⟩
  rw [splitAutomorphicMeasure, automorphicMeasure_def, ← h.map_eq]
  congr 1
  ext q
  induction q using Quotient.inductionOn with
  | h x => exact (normOneQuotientHomeomorph_mk hH x).trans (φ.orbitRelQuotientMap_mk x).symm

end TauCeti.AdelicPoints
