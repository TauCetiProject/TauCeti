/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Coset.CoverMultiplicity
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Stages
import TauCeti.MeasureTheory.Group.Arithmetic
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

The weight `w(g) = ν₂(R₂ ∩ A)⁻¹ α(g₁) 1_T(g₂ J) / mult(g₂ J)`, for an orbit cutoff `α` of `R₁` on
`G₁`, has orbit integrals equal to `1` where the multiplicity is not `0`
(`Subgroup.lintegral_indicator_inv_coverMultiplicity`), and the constant is
`κ = ν₂(R₂ ∩ A)⁻¹ ∫ a α dμ₁`. So the integral over `Λ \ (G₁ × G₂)`,
unfolded along `R₁ × R₂`, is the integral of the periods against `w`
(`MeasureTheory.Measure.integral_withDensity_eq_setIntegral_cosetMeasure`), and this factors.

## Main results

* `Subgroup.integral_cutoffMeasure_map_eq_integral_withDensity`: for a closed embedding `H → G`
  and a weight whose orbit integrals are `1_U`, the integral over `Λ \ G` of a function whose
  periods vanish off `U` is the integral of the periods against the weight.
* `Subgroup.exists_integral_cutoffMeasure_prod_eq_mul_sum_inv_coverMultiplicity_mul`: the statement
  above.

## References

* B. H. Gross, *Algebraic modular forms*, Israel J. Math. 113 (1999), 61-93: the class set of a
  group compact at infinity, with each class weighted by the inverse order of its stabiliser. The
  sum over `T` weighted by inverse cover multiplicities is the general form used here.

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

omit [LocallyCompactSpace G₁] [SecondCountableTopology G₁] [T2Space G₁] [LocallyCompactSpace G₂]
  [T2Space G₂] [ν₁.IsHaarMeasure] [ν₁.IsMulRightInvariant] in
/-- The orbit integrals over `R₁ × R₂` of the weight `c⁻¹ α(g₁) ψ(g₂ J)`, where `α` is an orbit
cutoff of `R₁` on `G₁`, `c = ν₂ (R₂ ∩ A)` and `ψ = 1_T / mult` on the cosets of `J`, are the
indicator of the points whose coset `g₂ J` has nonzero cover multiplicity. -/
private theorem lintegral_orbitCutoff_mul_indicator_inv_coverMultiplicity [SFinite ν₂]
    {α : G₁ → ℝ≥0∞} (hα : IsOrbitCutoff ν₁ α) {A : Subgroup G₂}
    (hAo : IsOpen (A.subgroupOf R₂ : Set R₂))
    (hctop : ν₂ (A.subgroupOf R₂) ≠ ∞) {J : Subgroup G₂}
    {T : Set (G₂ ⧸ J)} (hT : ∀ g ∈ R₂ ⊓ A, ∀ y ∈ T, g • y ∈ T)
    (hψ : Measurable fun x : G₂ ↦
      T.indicator (fun q ↦ (R₂.coverMultiplicity A T q : ℝ≥0)⁻¹) (x : G₂ ⧸ J))
    (g : G₁ × G₂) :
    ∫⁻ r : R₁ × R₂, (ν₂ (A.subgroupOf R₂))⁻¹ * α ((r.1 : G₁) * g.1) *
      ((T.indicator (fun q ↦ (R₂.coverMultiplicity A T q : ℝ≥0)⁻¹)
        (((r.2 : G₂) * g.2 : G₂) : G₂ ⧸ J) : ℝ≥0) : ℝ≥0∞) ∂ν₁.prod ν₂ =
      {g : G₁ × G₂ | R₂.coverMultiplicity A T (g.2 : G₂ ⧸ J) ≠ 0}.indicator 1 g := by
  set c := ν₂ (A.subgroupOf R₂)
  set m := R₂.coverMultiplicity A T
  have : ν₂.IsInvInvariant := isInvInvariant_of_isMulRightInvariant ν₂
  have hα₁ : Measurable fun x : R₁ ↦ α (x * g.1) :=
    hα.measurable.comp (measurable_subtypeVal.mul_const g.1)
  rw [lintegral_prod_mul (f := fun r : R₁ ↦ c⁻¹ * α (r * g.1))
    (g := fun r : R₂ ↦ ((T.indicator (fun q ↦ (m q : ℝ≥0)⁻¹) (((r : G₂) * g.2 : G₂) : G₂ ⧸ J) :
      ℝ≥0) : ℝ≥0∞)) (hα₁.const_mul _).aemeasurable
    (hψ.coe_nnreal_ennreal.comp (measurable_subtypeVal.mul_const g.2)).aemeasurable,
    lintegral_const_mul _ hα₁, show ∫⁻ r : R₁, α ((r : G₁) * g.1) ∂ν₁ = 1 by
      simpa only [Subgroup.smul_def, smul_eq_mul] using hα.lintegral_smul g.1, mul_one]
  -- the inverse multiplicity integrates over `R₂` to `c` where the multiplicity is not `0`
  have h2 : ∫⁻ r : R₂, ((T.indicator (fun q ↦ (m q : ℝ≥0)⁻¹)
      (((r : G₂) * g.2 : G₂) : G₂ ⧸ J) : ℝ≥0) : ℝ≥0∞) ∂ν₂ =
        c * {g : G₁ × G₂ | m (g.2 : G₂ ⧸ J) ≠ 0}.indicator 1 g := by
    rw [← lintegral_inv_eq_self]
    -- the coset of `r⁻¹ g₂` is the translate of the coset of `g₂` by `r⁻¹`
    have hsmul (r : R₂) : (((r⁻¹ : R₂) : G₂) * g.2 : G₂ ⧸ J) = r⁻¹ • (g.2 : G₂ ⧸ J) := by
      rw [← smul_eq_mul, ← MulAction.Quotient.smul_mk, Subgroup.smul_def]
    simp only [hsmul]
    refine (lintegral_indicator_inv_coverMultiplicity ν₂ (A := A) (T := T)
      hAo.measurableSet hT (g.2 : G₂ ⧸ J)).trans ?_
    by_cases hg : m (g.2 : G₂ ⧸ J) = 0 <;> simp [hg, m, c]
  have hc0 : c ≠ 0 := (hAo.measure_pos ν₂ ⟨1, (A.subgroupOf R₂).one_mem⟩).ne'
  rw [h2, ← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]

omit [TopologicalSpace G₁] [IsTopologicalGroup G₁] [LocallyCompactSpace G₁]
  [SecondCountableTopology G₁] [T2Space G₁] [BorelSpace G₁] [TopologicalSpace G₂]
  [IsTopologicalGroup G₂] [LocallyCompactSpace G₂] [SecondCountableTopology G₂] [T2Space G₂]
  [BorelSpace G₂] [μ₁.IsHaarMeasure] [μ₂.IsHaarMeasure] [ν₁.IsHaarMeasure]
  [ν₁.IsMulRightInvariant] [ν₂.IsHaarMeasure] [ν₂.IsMulRightInvariant] in
/-- If `f` vanishes where the cover multiplicity of `g₂ J` is `0`, so does its period over
`Λ \ (R₁ × R₂)`, since the multiplicity is constant on `R₂`-orbits. -/
private theorem integral_cutoffMeasure_eq_zero_of_coverMultiplicity_eq_zero
    (Λ : Subgroup (R₁ × R₂)) {A J : Subgroup G₂} {T : Set (G₂ ⧸ J)} {f : G₁ × G₂ → ℂ}
    (hf_supp : ∀ g, f g ≠ 0 → R₂.coverMultiplicity A T (g.2 : G₂ ⧸ J) ≠ 0) {g : G₁ × G₂}
    (hg : R₂.coverMultiplicity A T (g.2 : G₂ ⧸ J) = 0) :
    ∫ r, f (((r.1 : G₁), (r.2 : G₂)) * g) ∂Λ.cutoffMeasure (ν₁.prod ν₂) = 0 := by
  refine (integral_congr_ae (g := fun _ ↦ (0 : ℂ)) (.of_forall fun r ↦ ?_)).trans
    (integral_zero _ _)
  by_contra h
  refine hf_supp _ h ?_
  rw [Prod.snd_mul, ← smul_eq_mul, ← MulAction.Quotient.smul_mk,
    coverMultiplicity_smul r.2.property]
  exact hg

omit [T2Space G₁] [BorelSpace G₁] [T2Space G₂] in
/-- Against the weight `β(g₁) ψ(g₂ J)`, with `ψ` vanishing off a finite set `T` of cosets of an
open subgroup `J`, the integral of `a(g₁) b(g₂ J)` is `(∫ a β dμ₁) μ₂(J) ∑_{t ∈ T} ψ(t) b(t)`. -/
private theorem integral_mul_withDensity_prod_eq_mul_smul_sum {J : Subgroup G₂}
    (hJ : IsOpen (J : Set G₂)) {β : G₁ → ℝ≥0∞} (hβ : Measurable β) {T : Finset (G₂ ⧸ J)}
    {ψ : G₂ ⧸ J → ℝ≥0} (hψ : ∀ q ∉ T, ψ q = 0) (a : G₁ → ℂ) (b : G₂ ⧸ J → ℂ) :
    ∫ g, a g.1 * b g.2 ∂(μ₁.prod μ₂).withDensity
        (fun g ↦ β g.1 * (ψ (g.2 : G₂ ⧸ J) : ℝ≥0∞)) =
      (∫ x, a x ∂μ₁.withDensity β) * (μ₂.real J • ∑ t ∈ T, ψ t • b t) := by
  let _ : MeasurableSpace (G₂ ⧸ J) := ⊤
  have hψm : Measurable fun x : G₂ ↦ (ψ (x : G₂ ⧸ J) : ℝ≥0∞) :=
    (show Measurable ψ from fun _ _ ↦ MeasurableSpace.measurableSet_top).coe_nnreal_ennreal.comp
      (measurable_quotientGroup_mk_of_isOpen hJ)
  rw [← prod_withDensity hβ hψm, integral_prod_mul a fun y : G₂ ↦ b y,
    integral_withDensity_comp_quotientGroup_mk_eq_smul_sum hJ hψ b]

/-- **An integral over a quotient as a weighted sum over a cut.** Let `R₁ ≤ G₁` and `R₂ ≤ G₂` be
closed subgroups, `Λ` a discrete subgroup of `R₁ × R₂` and `A` a compact open subgroup of `G₂`.
For every `a` on `G₁` there is `κ` such that the following holds for every compact open subgroup
`J` of `G₂`, every finite set `T` of cosets of `J` stable under `R₂ ∩ A`, every `b` on the cosets
of `J` and every measurable left `Λ`-invariant `f` on `G₁ × G₂`, integrable over
`Λ \ (G₁ × G₂)`: if `f g ≠ 0` only where the cover multiplicity `mult(g₂ J)` is not `0`, and the
period `∫_{Λ \ (R₁ × R₂)} f (r t) dr` is `μ₂(J)⁻¹ a(t₁) b(t₂ J)` whenever `t₂ J ∈ T`, then
`∫_{Λ \ (G₁ × G₂)} f = κ ∑_{t ∈ T} mult(t)⁻¹ b(t)`. -/
theorem exists_integral_cutoffMeasure_prod_eq_mul_sum_inv_coverMultiplicity_mul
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
  -- `ν₁` and `ν₂` are σ-finite, as Haar measures on second countable locally compact groups
  have : LocallyCompactSpace R₁ := hR₁.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : LocallyCompactSpace R₂ := hR₂.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology R₁ := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology R₂ := TopologicalSpace.Subtype.secondCountableTopology _
  have : BorelSpace R₁ := Subtype.borelSpace _
  have : BorelSpace R₂ := Subtype.borelSpace _
  set i : R₁ × R₂ →* G₁ × G₂ := R₁.subtype.prodMap R₂.subtype
  have hi : Topology.IsClosedEmbedding i :=
    hR₁.isClosedEmbedding_subtypeVal.prodMap hR₂.isClosedEmbedding_subtypeVal
  -- by the definition of `MonoidHom.prodMap` and `Subgroup.subtype`
  have hi_apply (r : R₁ × R₂) : i r = ((r.1 : G₁), (r.2 : G₂)) := rfl
  -- An orbit cutoff `α` for the action of `R₁` on `G₁` by left multiplication.
  have : IsClosed (R₁ : Set G₁) := hR₁
  have := MeasureTheory.Subgroup.hasOrbitCutoff_of_isClosed ν₁
  have hα := isOrbitCutoff_orbitCutoff ν₁ (X := G₁)
  set α : G₁ → ℝ≥0∞ := ν₁.orbitCutoff
  -- The mass `c` of `R₂ ∩ A` is finite.
  set c : ℝ≥0∞ := ν₂ (A.subgroupOf R₂)
  have hAo : IsOpen (A.subgroupOf R₂ : Set R₂) := hA.preimage continuous_subtypeVal
  have hctop : c ≠ ∞ :=
    (hR₂.isClosedEmbedding_subtypeVal.isCompact_preimage hA').measure_lt_top.ne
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
    simpa only [w, ψ, ψq, c, m, U, hi_apply, Prod.fst_mul, Prod.snd_mul] using
      lintegral_orbitCutoff_mul_indicator_inv_coverMultiplicity ν₁ ν₂ hα hAo hctop hT hψ g
  -- The period `P` of `f`, a left `R₁ × R₂`-invariant function that vanishes off `U`.
  set P : G₁ × G₂ → ℂ := fun g ↦ ∫ r, f (i r * g) ∂Λ.cutoffMeasure (ν₁.prod ν₂)
  have hP_supp (g : G₁ × G₂) (hg : g ∉ U) : P g = 0 := by
    simp only [P, hi_apply]
    exact integral_cutoffMeasure_eq_zero_of_coverMultiplicity_eq_zero ν₁ ν₂ Λ hf_supp
      (by simpa [U] using hg)
  -- Unfold along `R₁ × R₂`, and integrate the periods against `w`.
  rw [integral_cutoffMeasure_map_eq_integral_withDensity Λ (μ₁.prod μ₂) (ν₁.prod ν₂) hi hw hU hwU hf
    (fun l hl g ↦ by rw [hi_apply]; exact hf_inv l hl g) hf_int hP_supp]
  -- the integrand is the period `P` by definition
  change ∫ g, P g ∂_ = _
  -- `w` vanishes unless `t₂ J ∈ T`, where the period is given.
  have hcongr : ∫ g, P g ∂(μ₁.prod μ₂).withDensity w =
      ∫ g, ((μ₂.real J)⁻¹ : ℂ) * (a g.1 * b g.2) ∂(μ₁.prod μ₂).withDensity w := by
    refine integral_congr_ae ((ae_withDensity_iff hw).2 (.of_forall fun g hg ↦ ?_))
    simp only [P, hi_apply]
    refine h_period g (by_contra fun h ↦ hg ?_)
    simp only [w, ψ, ψq, indicator_of_notMem h, ENNReal.coe_zero, mul_zero]
  have hJ0 : (μ₂.real J : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 <| by
    rw [measureReal_def]
    exact ENNReal.toReal_ne_zero.2
      ⟨(hJ.measure_pos μ₂ ⟨1, J.one_mem⟩).ne', hJ'.measure_lt_top.ne⟩
  -- The weighted integral factors, and its finite part is a sum over `T`; `w` is by definition
  -- the product weight `c⁻¹ α(g₁) ψq(g₂ J)`.
  rw [hcongr, integral_const_mul, show ∫ g, a g.1 * b g.2 ∂(μ₁.prod μ₂).withDensity w = _ from
    integral_mul_withDensity_prod_eq_mul_smul_sum μ₁ μ₂ hJ hα' (T := T) (ψ := ψq)
      (fun q hq ↦ indicator_of_notMem hq _) a b, Complex.real_smul,
    Finset.sum_congr rfl fun q hq ↦ by
      rw [show ψq q = (m q : ℝ≥0)⁻¹ from indicator_of_mem (Finset.mem_coe.2 hq) _,
        NNReal.smul_def, Complex.real_smul]]
  push_cast
  field_simp

end Subgroup
