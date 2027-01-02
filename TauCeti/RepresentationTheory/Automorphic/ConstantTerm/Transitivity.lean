/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.ConstantTerm.Basic
import TauCeti.MeasureTheory.Group.Action
import TauCeti.MeasureTheory.Group.QuotientMeasure.Discrete
import TauCeti.Topology.Algebra.Group.Quotient.Basic

/-!
# Transitivity of constant terms

Let `M ≤ N` be subgroups of a topological group `𝒢` and `Γ` a subgroup of `𝒢` such that `Γ ∩ N` is
discrete and cocompact in `N`, `Γ ∩ M` is cocompact in `M`, and `Γ ∩ N` normalises `M`. For a
continuous left `Γ ∩ N`-invariant function `f`,

  `(f_M)_N = f_N`

(`Subgroup.constantTerm_constantTerm_of_le`). For Borel measurable `f` this holds at every point `g`
such that `n ↦ f(n g)` is integrable over `(Γ ∩ N) \ N`, without cocompactness of `Γ ∩ N`
(`Subgroup.constantTerm_constantTerm_apply_of_integrable`). In particular `f_N` vanishes if `f_M`
does (`Subgroup.constantTerm_eq_zero_of_le`). For parabolic subgroups `P ⊆ Q` of a reductive group,
the unipotent radical of `Q` is a normal subgroup of that of `P`. So the constant term along `P` can
be computed from the constant term along `Q`, and an automorphic form is cuspidal as soon as its
constant terms along the maximal proper parabolic subgroups vanish.

The cocompactness of `Γ ∩ M` in `M` is needed even for constant `f`. If `Γ = ℤ²`, `N = ℝ²` and `M`
is a line of irrational slope, then `Γ ∩ M` is trivial and `M` has infinite volume, so `f_M = 0` by
convention, while `f_N = f`.

## The proof

The integral of `f(m n g)` over `m` and `n` cannot be computed by Fubini's theorem on
`(Γ ∩ N) \ N`, because `n ↦ f(m n g)` is not left `Γ ∩ N`-invariant for fixed `m`. Instead, take
the orbit cutoff measures on `M` and `N`, which compute integrals over `(Γ ∩ M) \ M` and
`(Γ ∩ N) \ N`, the first one normalised to mass one. Let `κ` be the image on `(Γ ∩ N) \ N` of their
product under `(m, n) ↦ m n`. The mean over `m` is `Γ ∩ N`-invariant, since conjugation by `Γ ∩ N`
preserves `(Γ ∩ M) \ M`. So `κ` is invariant under right translation, and it is the invariant
measure of `(Γ ∩ N) \ N` by uniqueness of the latter
(`Subgroup.measurePreserving_quotientMk_mul`).

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.4, p. 196.
* C. Mœglin and J.-L. Waldspurger, *Spectral decomposition and Eisenstein series* (1995), I.2.6.
-/

public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set MulAction
open scoped ENNReal Pointwise

namespace Subgroup

section WholeGroup

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] (Λ M : Subgroup G) [DiscreteTopology Λ]

variable [LocallyCompactSpace M]

omit [LocallyCompactSpace G] in
/-- The mass of the `m` with `Λ m x` in a measurable set `s`, for the probability measure on `M`
computing constant terms along `M`, is left `Λ`-invariant in `x`: it is the constant term of an
indicator function. -/
private theorem measure_quotientMk_mul_mem_eq (hM : Λ ≤ normalizer (M : Set G)) {ρ : Measure M}
    [IsProbabilityMeasure ρ] (hρ : ρ = ((Λ.subgroupOf M).cutoffMeasure haar univ)⁻¹ •
      (Λ.subgroupOf M).cutoffMeasure haar)
    {s : Set (orbitRel.Quotient Λ G)} (hs : MeasurableSet s) {γ : G} (hγ : γ ∈ Λ) (x : G) :
    ρ {m | Quotient.mk (orbitRel Λ G) (m * (γ * x)) ∈ s} =
      ρ {m | Quotient.mk (orbitRel Λ G) (m * x) ∈ s} := by
  let q : G → orbitRel.Quotient Λ G := Quotient.mk (orbitRel Λ G)
  let f : G → ℝ := (q ⁻¹' s).indicator fun _ ↦ 1
  have hf : Measurable[borel G, borel ℝ] f := by
    rw [← BorelSpace.measurable_eq (X := G), ← BorelSpace.measurable_eq (X := ℝ)]
    exact measurable_const.indicator (measurable_quotient_mk'' hs)
  have hfγ (δ) (hδ : δ ∈ Λ) (x) : f (δ * x) = f x := by
    have : q (δ * x) = q x := Quotient.sound (mem_orbit x (⟨δ, hδ⟩ : Λ))
    exact indicator_const_eq_indicator_const (by simp only [mem_preimage, this])
  have hfρ (x : G) : Λ.constantTerm M f x = (ρ {m | q (m * x) ∈ s}).toReal := by
    have hsx : MeasurableSet {m : M | q (m * x) ∈ s} :=
      (measurable_quotient_mk''.comp (by fun_prop : Measurable fun m : M ↦ (m : G) * x)) hs
    have h := integral_indicator_const (μ := ρ) (1 : ℝ) hsx
    rw [smul_eq_mul, mul_one, measureReal_def] at h
    rw [constantTerm_def, average_eq', ← hρ, ← h]
    exact integral_congr_ae (.of_forall fun m ↦
      indicator_const_eq_indicator_const (by simp only [mem_preimage, mem_ofPred_eq]))
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), ← hfρ, ← hfρ]
  exact constantTerm_mul_left_of_mem_normalizer Λ M (le_normalizer hγ) (hM hγ) hf (hfγ γ hγ)
    (fun δ hδ ↦ hfγ δ hδ.1) x

/-- Transitivity of means for the whole group: if `Λ \ G` has finite volume, the mean of an
integrable function `F` over `Λ \ G` is the mean over `Λ \ G` of its means over `(Λ ∩ M) \ M`. -/
private theorem average_constantTerm [CompactSpace (M ⧸ Λ.subgroupOf M)]
    (hM : Λ ≤ normalizer (M : Set G)) (μ : Measure G) [μ.IsHaarMeasure]
    [IsFiniteMeasure (Λ.cutoffMeasure μ)] {F : G → V}
    (hF : Measurable[_, borel V] F) (hint : Integrable F (Λ.cutoffMeasure μ))
    (hinv : ∀ γ ∈ Λ, ∀ x, F (γ * x) = F x) :
    ⨍ x, Λ.constantTerm M F x ∂Λ.cutoffMeasure μ = ⨍ x, F x ∂Λ.cutoffMeasure μ := by
  borelize V
  have : Countable Λ := Λ.countable_of_discreteTopology
  let σ := Λ.cutoffMeasure μ
  let κ := (count : Measure Λ).quotientMeasure μ
  let q : G → orbitRel.Quotient Λ G := Quotient.mk (orbitRel Λ G)
  let σM : Measure M := (Λ.subgroupOf M).cutoffMeasure haar
  let ρ : Measure M := (σM univ)⁻¹ • σM
  have : IsProbabilityMeasure ρ := isProbabilityMeasureSMul
  have hκ : MeasurePreserving (fun p : M × G ↦ q (p.1 * p.2)) (ρ.prod σ) κ :=
    Λ.measurePreserving_quotientMk_mul μ measurable_subtypeVal ρ fun _ hs _ hγ ↦
      Λ.measure_quotientMk_mul_mem_eq M hM rfl hs hγ
  have hσ : MeasurePreserving q σ κ := measurePreserving_quotient_mk_quotientMeasure (ν := count) μ
  -- `F` defines a function `F'` on `Λ \ G`, which we integrate in two ways
  obtain ⟨F', hF'm, hF'q⟩ := exists_measurable_quotient_mk_eq (H := Λ) hF
    fun γ x ↦ hinv γ γ.property x
  have hid : IdentDistrib F F' σ κ := by
    refine ⟨hF.aemeasurable, hF'm.aemeasurable, ?_⟩
    rw [← hσ.map_eq, Measure.map_map hF'm hσ.measurable]
    exact congrArg σ.map (funext fun x ↦ (hF'q x).symm)
  have hint' : Integrable F' κ := hid.integrable_snd hint
  rw [average_eq, average_eq]
  congr 1
  calc
    ∫ x, Λ.constantTerm M F x ∂σ = ∫ x, ∫ m, F' (q (m * x)) ∂ρ ∂σ :=
      integral_congr_ae (.of_forall fun x ↦ by
        simp only [constantTerm_def, average_eq', q, hF'q, ρ, σM])
    _ = ∫ p : M × G, F' (q (p.1 * p.2)) ∂ρ.prod σ :=
      (integral_prod_symm _ (hκ.integrable_comp_of_integrable hint')).symm
    _ = ∫ y, F' y ∂κ := by
      rw [← hκ.map_eq, integral_map hκ.measurable.aemeasurable (hκ.map_eq ▸ hint'.1)]
    _ = ∫ x, F x ∂σ := hid.integral_eq.symm

end WholeGroup

variable {𝒢 V : Type*} [Group 𝒢] [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢]
  [NormedAddCommGroup V] [NormedSpace ℝ V] (Γ : Subgroup 𝒢) {M N : Subgroup 𝒢}
  [LocallyCompactSpace M] [LocallyCompactSpace N] [SecondCountableTopology N] [T2Space N]
  [DiscreteTopology (Γ.subgroupOf N)] [CompactSpace (M ⧸ Γ.subgroupOf M)]

/-- **Transitivity of constant terms at a point**: `(f_M)_N(g) = f_N(g)` for `M ≤ N` normalised by
`Γ ∩ N`, with `(Γ ∩ M) \ M` compact, if `f` is Borel measurable and left invariant under `Γ ∩ N` and
`n ↦ f (n * g)` is integrable over `(Γ ∩ N) \ N` for some Haar measure `μ` of `N`. If `(Γ ∩ N) \ N`
has infinite volume, both sides are zero. -/
theorem constantTerm_constantTerm_apply_of_integrable [MeasurableSpace N] [BorelSpace N]
    {μ : Measure N} [μ.IsHaarMeasure] (hMN : M ≤ N) (hM : Γ ⊓ N ≤ normalizer (M : Set 𝒢))
    {f : 𝒢 → V} (hf : Measurable[borel 𝒢, borel V] f)
    (hinv : ∀ γ ∈ Γ ⊓ N, ∀ x, f (γ * x) = f x) (g : 𝒢)
    (hint : Integrable (fun n : N ↦ f (n * g)) ((Γ.subgroupOf N).cutoffMeasure μ)) :
    Γ.constantTerm N (Γ.constantTerm M f) g = Γ.constantTerm N f g := by
  borelize 𝒢 V
  by_cases hfin : IsFiniteMeasure ((Γ.subgroupOf N).cutoffMeasure μ)
  swap
  · simp [constantTerm_eq_average Γ N μ, average_eq, measureReal_def,
      not_isFiniteMeasure_iff.mp hfin]
  -- transfer the hypotheses on `M` to `M` as a subgroup of `N`
  let e : M.subgroupOf N ≃ₜ* M := subgroupOfContinuousMulEquivOfLe hMN
  have := e.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have := (Topology.IsEmbedding.inclusion hMN).secondCountableTopology
  have := (Topology.IsEmbedding.inclusion hMN).t2Space
  have : DiscreteTopology (Γ.subgroupOf M) := .of_continuous_injective
    (f := fun γ ↦ (⟨inclusion hMN γ, γ.property⟩ : Γ.subgroupOf N)) (by fun_prop) fun _ _ h ↦
      Subtype.ext (inclusion_injective hMN (Subtype.ext_iff.mp h))
  have : CompactSpace (M.subgroupOf N ⧸ (Γ.subgroupOf N).subgroupOf (M.subgroupOf N)) := by
    have := (Γ.subgroupOf M).compactSpace_quotient_map
      (f := (e.symm : M →* M.subgroupOf N)) e.symm.continuous e.symm.surjective
    refine compactSpace_quotient_of_le (map_le_iff_le_comap.mpr fun m hm ↦ ?_)
      (H := (Γ.subgroupOf M).map (e.symm : M →* M.subgroupOf N))
    simpa [e, mem_subgroupOf] using hm
  have hM' : Γ.subgroupOf N ≤ normalizer (M.subgroupOf N : Set N) := by
    rw [← subgroupOf_normalizer_eq hMN]
    exact fun γ hγ ↦ hM ⟨hγ, γ.property⟩
  have h := average_constantTerm (Γ.subgroupOf N) (M.subgroupOf N) hM' μ
    (hf.comp (by fun_prop : Continuous fun n : N ↦ (n : 𝒢) * g).measurable) hint
    fun _ hγ ↦ apply_coe_mul_mul hinv g hγ
  rw [constantTerm_eq_average Γ N μ, constantTerm_eq_average Γ N μ]
  simpa only [Function.comp_def, constantTerm_subgroupOf Γ N hMN hf
    (fun γ hγ ↦ hinv γ ⟨hγ.1, hMN hγ.2⟩)] using h

/-- **Transitivity of constant terms**: `(f_M)_N = f_N` for `M ≤ N` normalised by `Γ ∩ N`, if `f` is
continuous and left invariant under `Γ ∩ N`. The quotients `(Γ ∩ N) \ N` and `(Γ ∩ M) \ M` are
assumed compact. -/
theorem constantTerm_constantTerm_of_le [CompactSpace (N ⧸ Γ.subgroupOf N)] (hMN : M ≤ N)
    (hM : Γ ⊓ N ≤ normalizer (M : Set 𝒢)) {f : 𝒢 → V} (hf : Continuous f)
    (hinv : ∀ γ ∈ Γ ⊓ N, ∀ x, f (γ * x) = f x) :
    Γ.constantTerm N (Γ.constantTerm M f) = Γ.constantTerm N f := by
  borelize ↥N
  ext g
  exact constantTerm_constantTerm_apply_of_integrable Γ hMN hM hf.borel_measurable hinv g
    (integrable_cutoffMeasure_subgroupOf (μ := haar) hf hinv g)

/-- **Vanishing of constant terms passes to larger subgroups.** Let `M ≤ N` be normalised by
`Γ ∩ N`, with `(Γ ∩ M) \ M` compact, and let `f` be Borel measurable and left invariant under
`Γ ∩ N`. If the constant term of `f` along `M` vanishes, so does the constant term along `N`. No
integrability is needed, as the mean of a function that is not integrable is zero by convention. -/
theorem constantTerm_eq_zero_of_le (hMN : M ≤ N) (hM : Γ ⊓ N ≤ normalizer (M : Set 𝒢))
    {f : 𝒢 → V} (hf : Measurable[borel 𝒢, borel V] f)
    (hinv : ∀ γ ∈ Γ ⊓ N, ∀ x, f (γ * x) = f x) (h : Γ.constantTerm M f = 0) :
    Γ.constantTerm N f = 0 := by
  borelize ↥N
  ext g
  by_cases hint : Integrable (fun n : N ↦ f (n * g)) ((Γ.subgroupOf N).cutoffMeasure haar)
  · rw [← constantTerm_constantTerm_apply_of_integrable Γ hMN hM hf hinv g hint, h,
      constantTerm_zero]
  · rw [constantTerm_def, average_eq, integral_undef hint, smul_zero, Pi.zero_apply]

end Subgroup
