/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Coset.CoverMultiplicity
public import TauCeti.MeasureTheory.Group.OrbitCutoff.CosetMeasure
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Stages
import TauCeti.MeasureTheory.Group.OpenSubgroup.Quotient
import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete

/-!
# Integrals over a quotient as weighted sums over a cut

Let `G₁`, `G₂` be second countable locally compact groups with left Haar measures `μ₁`, `μ₂`, let
`R₁ ≤ G₁`, `R₂ ≤ G₂` be closed subgroups with left and right invariant Haar measures `ν₁`, `ν₂`,
and let `Λ` be a discrete subgroup of `R₁ × R₂`. Let `A` be a compact open subgroup of `G₂`. For an
open compact subgroup `J` of `G₂` and a finite set `T` of cosets of `J` stable under `R₂ ∩ A`, the
cover multiplicity `mult(t)` counts the classes of `r ∈ R₂` modulo `R₂ ∩ A` with `r⁻¹ t ∈ T`.

There is one constant `κ`, depending on `a`, `A` and the measures, such that every left
`Λ`-invariant integrable `f` on `G₁ × G₂` whose periods over `Λ \ (R₁ × R₂)` factor over `T`,
`∫_{Λ \ (R₁ × R₂)} f (r t) dr = μ₂(J)⁻¹ a(t₁) b(t₂ J)` for `t₂ J ∈ T`, and which vanishes where the
multiplicity of `t₂ J` is `0`, has `∫_{Λ \ (G₁ × G₂)} f = κ ∑_{t ∈ T} mult(t)⁻¹ b(t)`.

The weight `w(g) = α(g₁) 1_T(g₂ J) / mult(g₂ J)`, for an orbit cutoff `α` of `R₁` on `G₁`, has
orbit integrals equal to `1` where the multiplicity is not `0`
(`Subgroup.lintegral_indicator_inv_coverMultiplicity`). So the integral over `Λ \ (G₁ × G₂)`,
unfolded along `R₁ × R₂`, is the integral of the periods against `w`
(`MeasureTheory.Measure.integral_withDensity_eq_setIntegral_cosetMeasure`), and this factors.

## Main results

* `Subgroup.exists_integral_cutoffMeasure_prod_eq_mul_sum_coverMultiplicity`: the statement above.

## References

Adapted from `New.Grading.exists_integral_eq_sum_over_cut` and the lemmas before it in
`src/New/UpperBound/Seesaw/IntegralAsCosetSum.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean). There
`G₁ × G₂` is the adelic unitary group of a hermitian space, `R₁ × R₂` its Bessel subgroup, `Λ` the
rational points of the Bessel subgroup, and `μ₂` gives the integral points mass one; here the
groups and measures are arbitrary.
-/

public section

open MeasureTheory Measure Set
open scoped ENNReal NNReal Pointwise

namespace Subgroup

variable {G₁ G₂ : Type*} [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
  [LocallyCompactSpace G₁] [SecondCountableTopology G₁] [T2Space G₁] [MeasurableSpace G₁]
  [BorelSpace G₁] [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
  [LocallyCompactSpace G₂] [SecondCountableTopology G₂] [T2Space G₂] [MeasurableSpace G₂]
  [BorelSpace G₂] (μ₁ : Measure G₁) [μ₁.IsHaarMeasure] (μ₂ : Measure G₂) [μ₂.IsHaarMeasure]
  {R₁ : Subgroup G₁} {R₂ : Subgroup G₂} (ν₁ : Measure R₁) [ν₁.IsHaarMeasure]
  [ν₁.IsMulRightInvariant] (ν₂ : Measure R₂) [ν₂.IsHaarMeasure] [ν₂.IsMulRightInvariant]

/-- **An integral over a quotient as a weighted sum over a cut.** Let `R₁ ≤ G₁` and `R₂ ≤ G₂` be
closed subgroups, `Λ` a discrete subgroup of `R₁ × R₂` and `A` a compact open subgroup of `G₂`.
For every `a` on `G₁` there is `κ` such that the following holds for every compact open subgroup
`J` of `G₂`, every finite set `T` of cosets of `J` stable under `R₂ ∩ A`, every `b` on the cosets
of `J` and every measurable left `Λ`-invariant `f` on `G₁ × G₂`, integrable over
`Λ \ (G₁ × G₂)`: if `f g ≠ 0` only where the cover multiplicity `mult(g₂ J)` is not `0`, and the
period `∫_{Λ \ (R₁ × R₂)} f (r t) dr` is `μ₂(J)⁻¹ a(t₁) b(t₂ J)` whenever `t₂ J ∈ T`, then
`∫_{Λ \ (G₁ × G₂)} f = κ ∑_{t ∈ T} mult(t)⁻¹ b(t)`. -/
theorem exists_integral_cutoffMeasure_prod_eq_mul_sum_coverMultiplicity
    (hR₁ : IsClosed (R₁ : Set G₁)) (hR₂ : IsClosed (R₂ : Set G₂)) (Λ : Subgroup (R₁ × R₂))
    [DiscreteTopology Λ] {A : Subgroup G₂} (hA : IsOpen (A : Set G₂))
    (hA' : IsCompact (A : Set G₂)) (a : G₁ → ℂ) :
    ∃ κ : ℂ, ∀ {J : Subgroup G₂} (_hJ : IsOpen (J : Set G₂)) (_hJ' : IsCompact (J : Set G₂))
      {T : Finset (G₂ ⧸ J)} (_hT : ∀ g ∈ R₂ ⊓ A, ∀ y ∈ (T : Set (G₂ ⧸ J)), g • y ∈ T)
      (b : G₂ ⧸ J → ℂ) {f : G₁ × G₂ → ℂ} (_hf : Measurable f)
      (_hf_inv : ∀ γ ∈ Λ, ∀ g, f (((γ.1 : G₁), (γ.2 : G₂)) * g) = f g)
      (_hf_int : Integrable f ((Λ.map (R₁.subtype.prodMap R₂.subtype)).cutoffMeasure (μ₁.prod μ₂)))
      (_hf_supp : ∀ g, f g ≠ 0 → R₂.coverMultiplicity A T (g.2 : G₂ ⧸ J) ≠ 0)
      (_h_period : ∀ t : G₁ × G₂, (t.2 : G₂ ⧸ J) ∈ T →
        ∫ r, f (((r.1 : G₁), (r.2 : G₂)) * t) ∂Λ.cutoffMeasure (ν₁.prod ν₂) =
          ((μ₂.real J)⁻¹ : ℂ) * (a t.1 * b t.2)),
      ∫ g, f g ∂(Λ.map (R₁.subtype.prodMap R₂.subtype)).cutoffMeasure (μ₁.prod μ₂) =
        κ * ∑ t ∈ T, (R₂.coverMultiplicity A T t : ℂ)⁻¹ * b t := by
  have : LocallyCompactSpace R₁ := hR₁.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : LocallyCompactSpace R₂ := hR₂.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology R₁ := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology R₂ := TopologicalSpace.Subtype.secondCountableTopology _
  have : BorelSpace R₁ := Subtype.borelSpace _
  have : BorelSpace R₂ := Subtype.borelSpace _
  have : SFinite ν₁ := inferInstance
  have : SFinite ν₂ := inferInstance
  have : MeasurableInv R₁ := ⟨measurable_subtypeVal.inv.subtype_mk⟩
  have : MeasurableInv R₂ := ⟨measurable_subtypeVal.inv.subtype_mk⟩
  have : MeasurableInv Λ := ⟨measurable_subtypeVal.inv.subtype_mk⟩
  set i : R₁ × R₂ →* G₁ × G₂ := R₁.subtype.prodMap R₂.subtype
  have hi : Topology.IsClosedEmbedding i :=
    hR₁.isClosedEmbedding_subtypeVal.prodMap hR₂.isClosedEmbedding_subtypeVal
  have hi_mul (r : R₁ × R₂) (g : G₁ × G₂) : i r * g = ((r.1 : G₁) * g.1, (r.2 : G₂) * g.2) := rfl
  -- An orbit cutoff `α` for the action of `R₁` on `G₁` by left multiplication.
  have : ProperSMul R₁ G₁ :=
    properSMul_of_isClosedEmbedding R₁.subtype hR₁.isClosedEmbedding_subtypeVal fun _ _ ↦ rfl
  have : MeasurableMul₂ R₁ := ⟨((measurable_subtypeVal.comp measurable_fst).mul
    (measurable_subtypeVal.comp measurable_snd)).subtype_mk⟩
  have : MeasurableMul₂ R₂ := ⟨((measurable_subtypeVal.comp measurable_fst).mul
    (measurable_subtypeVal.comp measurable_snd)).subtype_mk⟩
  have : MeasurableSMul₂ R₁ G₁ :=
    ⟨(measurable_subtypeVal.comp measurable_fst).mul measurable_snd⟩
  have : HasOrbitCutoff ν₁ G₁ := hasOrbitCutoff_of_properSMul
  have hα := isOrbitCutoff_orbitCutoff ν₁ (X := G₁)
  set α : G₁ → ℝ≥0∞ := ν₁.orbitCutoff
  -- The mass `c` of `R₂ ∩ A` is positive and finite.
  set c : ℝ≥0∞ := ν₂ (A.subgroupOf R₂)
  have hAo : IsOpen (A.subgroupOf R₂ : Set R₂) := hA.preimage continuous_subtypeVal
  have hc0 : c ≠ 0 := (hAo.measure_pos ν₂ ⟨1, (A.subgroupOf R₂).one_mem⟩).ne'
  have hctop : c ≠ ∞ :=
    (hR₂.isClosedEmbedding_subtypeVal.isCompact_preimage hA').measure_lt_top.ne
  have : ν₂.IsInvInvariant := isInvInvariant_of_isMulRightInvariant ν₂
  refine ⟨∫ x, a x ∂μ₁.withDensity fun x ↦ c⁻¹ * α x,
    fun {J} hJ hJ' {T} hT b f hf hf_inv hf_int hf_supp h_period ↦ ?_⟩
  let : MeasurableSpace (G₂ ⧸ J) := ⊤
  have hmk : Measurable (QuotientGroup.mk : G₂ → G₂ ⧸ J) :=
    measurable_quotientGroup_mk_of_isOpen hJ
  set m : G₂ ⧸ J → ℕ := R₂.coverMultiplicity A T
  -- The weight `ψ(x) = 1_T(x J) / mult(x J)` at `G₂`, and the weight `w` on `G₁ × G₂`.
  set ψq : G₂ ⧸ J → ℝ≥0 := (T : Set (G₂ ⧸ J)).indicator fun q ↦ (m q : ℝ≥0)⁻¹
  set ψ : G₂ → ℝ≥0 := fun x ↦ ψq x
  have hψq : Measurable ψq := fun _ _ ↦ MeasurableSpace.measurableSet_top
  have hψ : Measurable ψ := hψq.comp hmk
  set w : G₁ × G₂ → ℝ≥0∞ := fun z ↦ (c⁻¹ * α z.1) * (ψ z.2 : ℝ≥0∞)
  have hα' : Measurable fun x ↦ c⁻¹ * α x := hα.measurable.const_mul _
  have hw : Measurable w :=
    (hα'.comp measurable_fst).mul (hψ.coe_nnreal_ennreal.comp measurable_snd)
  set U : Set (G₁ × G₂) := {g | m (g.2 : G₂ ⧸ J) ≠ 0}
  have hU : MeasurableSet U :=
    (hmk.comp measurable_snd) (MeasurableSpace.measurableSet_top (s := {q | m q ≠ 0}))
  -- The orbit integrals of `w` are the indicator of `U`.
  have hwU (g : G₁ × G₂) : ∫⁻ r, w (i r * g) ∂ν₁.prod ν₂ = U.indicator 1 g := by
    simp only [w, hi_mul]
    have hα₁ : Measurable fun x : R₁ ↦ α (x * g.1) :=
      hα.measurable.comp (measurable_subtypeVal.mul_const g.1)
    rw [lintegral_prod_mul (f := fun r : R₁ ↦ c⁻¹ * α (r * g.1))
      (g := fun r : R₂ ↦ (ψ (r * g.2) : ℝ≥0∞)) (hα₁.const_mul _).aemeasurable
      (hψ.coe_nnreal_ennreal.comp (measurable_subtypeVal.mul_const g.2)).aemeasurable,
      lintegral_const_mul _ hα₁]
    have h1 : ∫⁻ r : R₁, α ((r : G₁) * g.1) ∂ν₁ = 1 := hα.lintegral_smul g.1
    -- the inverse multiplicity integrates over `R₂` to `c` on `U`
    have h2 : ∫⁻ r : R₂, (ψ ((r : G₂) * g.2) : ℝ≥0∞) ∂ν₂ = c * U.indicator 1 g := by
      rw [← lintegral_inv_eq_self]
      refine (lintegral_indicator_inv_coverMultiplicity ν₂ (A := A) (T := (T : Set (G₂ ⧸ J)))
        hAo.measurableSet hT (g.2 : G₂ ⧸ J)).trans ?_
      by_cases hg : m (g.2 : G₂ ⧸ J) = 0 <;> simp [U, hg, m, c]
    rw [h1, mul_one, h2, ← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]
  -- The period `P` of `f`, a left `R₁ × R₂`-invariant function that vanishes off `U`.
  set P : G₁ × G₂ → ℂ := fun g ↦ ∫ r, f (i r * g) ∂Λ.cutoffMeasure (ν₁.prod ν₂)
  have hP : Measurable P := by
    have hF : StronglyMeasurable
        (Function.uncurry fun (g : G₁ × G₂) (r : R₁ × R₂) ↦ f (i r * g)) :=
      (hf.comp ((hi.continuous.measurable.comp measurable_snd).mul
        measurable_fst)).stronglyMeasurable
    exact hF.integral_prod_right.measurable
  have hfΛ (l : Λ) (r : R₁ × R₂) (g : G₁ × G₂) : f (i (l • r) * g) = f (i r * g) := by
    rw [Subgroup.smul_def, smul_eq_mul, map_mul, mul_assoc]
    exact hf_inv _ l.property _
  have : HasOrbitCutoff (count : Measure Λ) (R₁ × R₂) := hasOrbitCutoff_of_properSMul
  have hP_inv (r : R₁ × R₂) (g : G₁ × G₂) : P (i r * g) = P g := by
    have h := identDistrib_cutoffMeasure_mul_right (ν := (count : Measure Λ))
      (μ := ν₁.prod ν₂) r (F := fun x ↦ f (i x * g))
      (hf.comp (hi.continuous.measurable.mul_const g)) fun l x ↦ hfΛ l x g
    simp only [P, ← mul_assoc, ← map_mul]
    exact h.integral_eq
  have hP_supp (g : G₁ × G₂) (hg : g ∉ U) : P g = 0 := by
    simp only [P]
    rw [integral_congr_ae (g := fun _ ↦ (0 : ℂ)) (.of_forall fun r ↦ ?_), integral_zero]
    by_contra h
    have h' := hf_supp _ h
    rw [hi_mul] at h'
    change m ((r.2 : G₂) • (g.2 : G₂ ⧸ J)) ≠ 0 at h'
    rw [show m ((r.2 : G₂) • (g.2 : G₂ ⧸ J)) = m g.2 from
      coverMultiplicity_smul r.2.property _] at h'
    exact hg h'
  -- Unfold along `R₁ × R₂`, and integrate the periods against `w`.
  have hstage := (integral_cutoffMeasure_eq_integral_cosetMeasure Λ (μ₁.prod μ₂) (ν₁.prod ν₂) hi
    hf (by rintro γ ⟨l, hl, rfl⟩ g; exact hf_inv l hl g) hf_int).2
  rw [hstage, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) hP_supp,
    ← integral_withDensity_eq_setIntegral_cosetMeasure (μ₁.prod μ₂) (ν₁.prod ν₂) hi hw hU hwU hP
      hP_inv]
  -- `w` vanishes unless `t₂ J ∈ T`, where the period is given.
  have hcongr : ∫ g, P g ∂(μ₁.prod μ₂).withDensity w =
      ∫ g, ((μ₂.real J)⁻¹ : ℂ) * (a g.1 * b g.2) ∂(μ₁.prod μ₂).withDensity w := by
    refine integral_congr_ae ((ae_withDensity_iff hw).2 (.of_forall fun g hg ↦ ?_))
    refine h_period g (by_contra fun h ↦ hg ?_)
    simp only [w, ψ, ψq, indicator_of_notMem h, ENNReal.coe_zero, mul_zero]
  -- The weighted integral factors, and its finite part is a sum over `T`.
  have hfin : ∫ y, b y ∂μ₂.withDensity (fun x ↦ (ψ x : ℝ≥0∞)) =
      μ₂.real J • ∑ t ∈ T, (m t : ℂ)⁻¹ * b t := by
    rw [integral_withDensity_eq_integral_smul hψ,
      integral_comp_quotientGroup_mk_of_isOpen (f := fun q ↦ ψq q • b q) hJ,
      tsum_eq_sum (s := T) fun q hq ↦ by simp [ψq, indicator_of_notMem hq]]
    congr 1
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    simp [ψq, indicator_of_mem (Finset.mem_coe.2 hq), NNReal.smul_def]
  have hJ0 : (μ₂.real J : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 <| by
    rw [measureReal_def]
    exact ENNReal.toReal_ne_zero.2
      ⟨(hJ.measure_pos μ₂ ⟨1, J.one_mem⟩).ne', hJ'.measure_lt_top.ne⟩
  rw [hcongr, ← prod_withDensity hα' hψ.coe_nnreal_ennreal, integral_const_mul,
    integral_prod_mul a fun y : G₂ ↦ b y, hfin, Complex.real_smul]
  field_simp

end Subgroup
