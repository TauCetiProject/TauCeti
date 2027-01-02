/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Finite
public import TauCeti.Algebra.AlgebraicGroup.RealCharacterSpace.IntegralLattice
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.SplitCenter
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Group.Prod
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Modulus.ModularCharacter

/-!
# The measure on the norm-one subgroup of the adelic points

Let `G = Spec H` be a connected reductive group over a number field `K`, and let `μ` be a Haar
measure on `G(𝔸_K)`. This file defines the Haar measure on `G(𝔸_K)^1` attached to `μ`, with a
normalization that depends on no choice.

The Harish-Chandra map identifies `G(𝔸_K)` with `G(𝔸_K)^1 × a_G`. The space `a_G` has the Haar
measure `λ` that gives the fundamental domains of the lattice `Hom_ℤ(X*_K(G), ℤ)` measure one
(`TauCeti.RealCharacterSpace.integralLatticeHaar`). So there is exactly one measure on `G(𝔸_K)^1`
whose product with `λ` is `μ`.

The measure is defined for every left invariant measure `μ` that is finite on compact sets, not only
for Haar measures. Scaling `μ` by `c : ℝ≥0` scales it by `c`.

## Main declarations

* `TauCeti.AdelicPoints.normOneMeasure`: the measure on `G(𝔸_K)^1`. It is left and right invariant,
  and a Haar measure if `μ` is one.
* `TauCeti.AdelicPoints.measurePreserving_normOneMeasure_prod`,
  `TauCeti.AdelicPoints.eq_normOneMeasure`: its product with `λ` is `μ`, and this determines it.
* `TauCeti.AdelicPoints.measure_mul_eq_normOneMeasure_mul`: the measure of a product set.
* `TauCeti.AdelicPoints.map_normOneMeasure_of_subsingleton`: if `G` has no nontrivial rational
  character, the measure is `μ` itself.

## References

* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §3, p. 16.
-/

public section

noncomputable section

open MeasureTheory Measure NumberField TauCeti.CommHopfAlgCat
open TauCeti.RealCharacterSpace (integralLatticeHaar)
open scoped NNReal Pointwise

universe u

namespace TauCeti.AdelicPoints

variable {K : Type u} [Field K] [NumberField K] {H : FiniteTypeCommHopfAlgCat.{u, u} K}
  (hH : reductiveCommHopfAlgProperty K H)
  [MeasurableSpace (AdelicPoints (𝓞 K) K H)] [BorelSpace (AdelicPoints (𝓞 K) K H)]
  (μ : Measure (AdelicPoints (𝓞 K) K H)) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]

/-- The multiplication `G(𝔸_K)^1 × a_G → G(𝔸_K)` as a homeomorphism. -/
private def mulHomeomorph : normOne K H × RealCharacterSpace K H ≃ₜ AdelicPoints (𝓞 K) K H :=
  ((Homeomorph.refl (normOne K H)).prodCongr Homeomorph.ofAdd).trans
    (normOneProdRealCharacterSpaceEquiv hH).toHomeomorph

omit [MeasurableSpace (AdelicPoints (𝓞 K) K H)] [BorelSpace (AdelicPoints (𝓞 K) K H)] in
private theorem coe_mulHomeomorph :
    ⇑(mulHomeomorph hH) = fun p : normOne K H × RealCharacterSpace K H ↦
      (p.1 * splitComponentSection hH (.ofAdd p.2) : AdelicPoints (𝓞 K) K H) :=
  funext fun p ↦ by simp [mulHomeomorph]

/-- The measure `μ` is invariant under the translations of the component in `a_G`, so it is a
product with the Haar measure on `a_G`. -/
private theorem exists_prod_integralLatticeHaar_eq :
    ∃ ρ : Measure (normOne K H), IsFiniteMeasureOnCompacts ρ ∧
      ρ.prod (integralLatticeHaar K H) = μ.map (mulHomeomorph hH).symm := by
  let ν := μ.map (mulHomeomorph hH).symm
  have h_symm (a : RealCharacterSpace K H) (x : AdelicPoints (𝓞 K) K H) :
      (mulHomeomorph hH).symm (splitComponentSection hH (.ofAdd a) * x) =
        (((mulHomeomorph hH).symm x).1, a + ((mulHomeomorph hH).symm x).2) := by
    obtain ⟨p, rfl⟩ := (mulHomeomorph hH).surjective x
    -- The values of the section are central.
    have hc := Subgroup.mem_center_iff.1
      (splitComponent_le_center H (splitComponentSection_mem hH (.ofAdd a))) p.1
    rw [Homeomorph.symm_apply_eq, Homeomorph.symm_apply_apply]
    simp [coe_mulHomeomorph, ofAdd_add, ← mul_assoc, hc]
  have : IsFiniteMeasureOnCompacts (ν.map Prod.swap) :=
    have := Measure.IsFiniteMeasureOnCompacts.map μ (mulHomeomorph hH).symm
    Measure.IsFiniteMeasureOnCompacts.map ν (Homeomorph.prodComm _ _)
  obtain ⟨ρ, hρ, h⟩ := exists_eq_prod_of_map_add_fst_eq (integralLatticeHaar K H)
    (ν.map Prod.swap) fun a ↦ by
      have h_comp : (fun p ↦ (a + p.1, p.2)) ∘ Prod.swap ∘ (mulHomeomorph hH).symm =
          (Prod.swap ∘ (mulHomeomorph hH).symm) ∘ (splitComponentSection hH (.ofAdd a) * ·) :=
        funext fun x ↦ by simp [h_symm]
      have h_meas := measurable_swap.comp (mulHomeomorph hH).symm.measurable
      rw [Measure.map_map measurable_swap (mulHomeomorph hH).symm.measurable,
        Measure.map_map (by fun_prop) h_meas, h_comp, ← Measure.map_map h_meas (by fun_prop),
        map_mul_left_eq_self]
  refine ⟨ρ, hρ, ?_⟩
  rw [← Measure.prod_swap, ← h, Measure.map_map measurable_swap measurable_swap,
    Prod.swap_swap_eq, Measure.map_id]

/-- **The measure on `G(𝔸_K)^1` attached to a Haar measure on `G(𝔸_K)`**: the measure whose product
with the Haar measure `integralLatticeHaar` on `a_G` is `μ`, for the decomposition
`G(𝔸_K) = G(𝔸_K)^1 × a_G` (`TauCeti.AdelicPoints.measurePreserving_normOneMeasure_prod`). -/
def normOneMeasure : Measure (normOne K H) :=
  (exists_prod_integralLatticeHaar_eq hH μ).choose

/-- The measure on `G(𝔸_K)^1` is finite on compact sets. -/
instance isFiniteMeasureOnCompacts_normOneMeasure :
    IsFiniteMeasureOnCompacts (normOneMeasure hH μ) :=
  (exists_prod_integralLatticeHaar_eq hH μ).choose_spec.1

private theorem normOneMeasure_prod : (normOneMeasure hH μ).prod (integralLatticeHaar K H) =
    μ.map (mulHomeomorph hH).symm :=
  (exists_prod_integralLatticeHaar_eq hH μ).choose_spec.2

/-- **The normalization of the measure on `G(𝔸_K)^1`**: multiplication `G(𝔸_K)^1 × a_G → G(𝔸_K)`,
with `a_G` identified with `A_G(ℝ)^0`, carries the product of `normOneMeasure hH μ` and the Haar
measure on `a_G` to `μ`. -/
theorem measurePreserving_normOneMeasure_prod :
    MeasurePreserving (fun p : normOne K H × RealCharacterSpace K H ↦
        (p.1 * splitComponentSection hH (.ofAdd p.2) : AdelicPoints (𝓞 K) K H))
      ((normOneMeasure hH μ).prod (integralLatticeHaar K H)) μ := by
  rw [← coe_mulHomeomorph]
  exact ⟨(mulHomeomorph hH).measurable, (mulHomeomorph hH).toMeasurableEquiv
    |>.map_apply_eq_iff_map_symm_apply_eq.2 (normOneMeasure_prod hH μ)⟩

variable {μ} in
/-- **Uniqueness of the measure on `G(𝔸_K)^1`**: a measure on `G(𝔸_K)^1` whose product with the Haar
measure on `a_G` is carried to `μ` by multiplication is the measure `normOneMeasure hH μ`. -/
theorem eq_normOneMeasure {ρ : Measure (normOne K H)}
    (hρ : MeasurePreserving (fun p : normOne K H × RealCharacterSpace K H ↦
        (p.1 * splitComponentSection hH (.ofAdd p.2) : AdelicPoints (𝓞 K) K H))
      (ρ.prod (integralLatticeHaar K H)) μ) :
    ρ = normOneMeasure hH μ := by
  rw [← coe_mulHomeomorph] at hρ
  obtain ⟨C, hC, hC0⟩ :=
    (integralLatticeHaar K H).exists_isCompact_measure_ne_zero (NeZero.ne _)
  exact eq_of_prod_eq_right ⟨C, hC0, hC.measure_ne_top⟩ <|
    ((mulHomeomorph hH).toMeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq.1 hρ.map_eq).trans
      (normOneMeasure_prod hH μ).symm

/-- A map `f` of `G(𝔸_K)^1` preserves `normOneMeasure hH μ` if a map of `G(𝔸_K)` which acts as `f`
on the component in `G(𝔸_K)^1` preserves `μ`. -/
private theorem map_normOneMeasure_eq_self {f : normOne K H → normOne K H} (hf : Measurable f)
    {g : AdelicPoints (𝓞 K) K H → AdelicPoints (𝓞 K) K H} (hg : MeasurePreserving g μ μ)
    (hfg : ∀ x a, (f x * splitComponentSection hH a : AdelicPoints (𝓞 K) K H) =
      g (x * splitComponentSection hH a)) :
    (normOneMeasure hH μ).map f = normOneMeasure hH μ := by
  have h := hg.comp (measurePreserving_normOneMeasure_prod hH μ)
  refine eq_normOneMeasure hH ⟨(measurePreserving_normOneMeasure_prod hH μ).measurable, ?_⟩
  have h_prod := map_prod_map (normOneMeasure hH μ) (integralLatticeHaar K H) hf measurable_id
  rw [Measure.map_id] at h_prod
  rw [h_prod, Measure.map_map (measurePreserving_normOneMeasure_prod hH μ).measurable
    (hf.prodMap measurable_id)]
  simpa only [Function.comp_def, Prod.map, hfg, id] using h.map_eq

/-- The measure on `G(𝔸_K)^1` is left invariant. -/
instance isMulLeftInvariant_normOneMeasure : (normOneMeasure hH μ).IsMulLeftInvariant where
  map_mul_left_eq_self g := map_normOneMeasure_eq_self hH μ (measurable_const_mul g)
    (measurePreserving_mul_left μ (g : AdelicPoints (𝓞 K) K H)) fun x a ↦ by simp [mul_assoc]

/-- The measure on `G(𝔸_K)^1` is not zero if `μ` is not zero. -/
instance neZero_normOneMeasure [NeZero μ] : NeZero (normOneMeasure hH μ) where
  out h := NeZero.ne μ <| by
    rw [← (measurePreserving_normOneMeasure_prod hH μ).map_eq, h, Measure.zero_prod,
      Measure.map_zero]

/-- The measure on `G(𝔸_K)^1` is a Haar measure if `μ` is one. -/
instance isHaarMeasure_normOneMeasure (μ : Measure (AdelicPoints (𝓞 K) K H)) [μ.IsHaarMeasure] :
    (normOneMeasure hH μ).IsHaarMeasure where

/-- The measure on `G(𝔸_K)^1` is right invariant, as the group `G(𝔸_K)` is unimodular. -/
instance isMulRightInvariant_normOneMeasure : (normOneMeasure hH μ).IsMulRightInvariant where
  map_mul_right_eq_self g := by
    have : (haar : Measure (AdelicPoints (𝓞 K) K H)).IsMulRightInvariant :=
      isMulRightInvariant_of_modularCharacter_eq_one _ <|
        DFunLike.congr_fun (modularCharacter_adelicPoints_eq_one hH)
    have : μ.IsMulRightInvariant := by
      rw [isMulLeftInvariant_eq_smul μ haar]
      infer_instance
    refine map_normOneMeasure_eq_self hH μ (measurable_mul_const g)
      (measurePreserving_mul_right μ (g : AdelicPoints (𝓞 K) K H)) fun x a ↦ ?_
    -- The values of the section are central.
    have ha := Subgroup.mem_center_iff.1
      (splitComponent_le_center H (splitComponentSection_mem hH a)) g
    simp [mul_assoc, ha]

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
  have h := (mulHomeomorph hH).measurableEmbedding
  rw [coe_mulHomeomorph] at h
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

end TauCeti.AdelicPoints
