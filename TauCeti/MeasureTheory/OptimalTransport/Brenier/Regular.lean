/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.SingularSet.DifferenceOfConvex
public import TauCeti.MeasureTheory.OptimalTransport.Brenier

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.MeasureTheory.Measure.Module
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.StrictConvexSpace
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Regular transport sources and the sharp quadratic Brenier equivalence

A Borel measure `μ` on a finite-dimensional real inner product space `E` is a **regular transport
source** (`TauCeti.IsRegularTransportSource μ`, Ambrosio–Gigli Definition 1.25) if it gives mass
`0` to every `c - c` hypersurface (`TauCeti.IsDifferenceOfConvexHypersurface`). Every measure
vanishing on globally Lipschitz graphs over hyperplanes (in particular every measure vanishing on
Borel sets of Hausdorff dimension at most `finrank ℝ E - 1`, and every measure absolutely
continuous with respect to an additive Haar measure) is a regular transport source; in dimension
one, the regular sources are precisely the measures assigning zero mass to singletons.

By `TauCeti.ae_eventually_ne_top_and_differentiableAt_of_null_isDifferenceOfConvexHypersurface`,
any convex extended-real function `u : E → EReal` (never `⊥`) is finite near `μ`-almost every point
of `{x | u x ≠ ⊤}` and differentiable there whenever `μ` is a regular transport source. All
forward conclusions of Brenier's theorem—gradient representation of subdifferential plans, gradient
representation and uniqueness of optimal quadratic plans, existence and uniqueness of the gradient
Kantorovich optimal transport map, and graph representation of optimal `edist ^ 2` plans—therefore
hold for regular transport sources.

Conversely (**Ambrosio–Gigli, Theorem 1.26**), regularity in this `c - c`-null sense is **sharp**
for Brenier's theorem among probability measures with finite second moment: if `μ` gives positive
mass to some `c - c` hypersurface `S`, Zajíček's structure theorem produces a globally convex
function `u` non-differentiable everywhere on `S`. Truncating `u` on a large ball `closedBall 0 R`
with `μ (S ∩ ball 0 R) > 0` via the subgradient envelope gives a globally convex, globally
Lipschitz `u'` agreeing with `u` near every point of `S ∩ ball 0 R`. Kuratowski–Ryll–Nardzewski
measurable selection extracts two Borel subgradient selectors `T₁, T₂` of `∂u'` differing on a
measurable subset of `S ∩ ball 0 R` of positive `μ`-measure. Setting `φ x = u' x + ‖x‖² / 2` and
`Sᵢ x = Tᵢ x + x ∈ ∂φ(x)`, the strictly convex Legendre conjugate `φ⋆` is everywhere
differentiable, so `π = ½ (id, S₁)_# μ + ½ (id, S₂)_# μ` is the **unique** optimal quadratic plan
between `μ` and its second marginal `ν ∈ P₂(E)`—yet `π` is not induced by any transport map.

## Main definitions

* `TauCeti.IsRegularTransportSource μ` — a measure `μ` vanishing on every `c - c` hypersurface.

## Main statements

* `TauCeti.IsRegularTransportSource.of_null_lipschitz_graphs`, `.of_dimH_add_one_le`,
  `.of_dimH_le`, `.of_isAddHaarMeasure`, `.of_absolutelyContinuous_haar`,
  `TauCeti.isRegularTransportSource_real_iff_nullSingletonClass`, and
  `TauCeti.IsRegularTransportSource.of_noAtoms_real`: sufficient conditions and the 1D
  null-singleton equivalence.
* `TauCeti.eq_graphPlan_gradient_of_ae_mem_subdifferential_of_isRegularTransportSource`,
  `TauCeti.IsOptimalCoupling.exists_eq_graphPlan_gradient_of_isRegularTransportSource`,
  `TauCeti.IsOptimalCoupling.unique_of_isRegularTransportSource`,
  `TauCeti.exists_isKantorovichOptimalTransportMap_gradient_of_isRegularTransportSource`, and
  `TauCeti.IsOptimalCoupling.exists_eq_graphPlan_of_isRegularTransportSource`: forward Brenier
  theory for regular sources.
* `TauCeti.isRegularTransportSource_iff_forall_isOptimalCoupling_graphPlan`,
  `TauCeti.isRegularTransportSource_iff_forall_isKantorovichOptimalTransportMap`,
  `TauCeti.isRegularTransportSource_iff_forall_wassersteinSpace_isOptimalCoupling_graphPlan`, and
  `TauCeti.isRegularTransportSource_iff_forall_wassersteinSpace_isKantorovichOptimalTransportMap`:
  **Ambrosio–Gigli's sharp quadratic source equivalence** (Theorem 1.26).

## References

* L. Ambrosio and N. Gigli, *A user's guide to optimal transport*, in *Modelling and Optimisation
  of Flows on Networks*, Lecture Notes in Math. 2062, Springer, 2013, Definitions 1.23 and 1.25,
  Theorems 1.24 and 1.26.
* N. Gigli, *On the inverse implication of Brenier–McCann theorems and the structure of
  `(P₂(M), W₂)`*, Methods Appl. Anal. 18 (2011), 127–158.
-/

public section

noncomputable section

open Filter MeasureTheory Module ProbabilityTheory Set
open scoped ENNReal NNReal Topology Gradient RealInnerProductSpace

namespace TauCeti

section Definition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {μ ν : Measure E}

/-- A measure `μ` on a real inner product space `E` is a **regular transport source**
(Ambrosio–Gigli, Definition 1.25) if it gives mass `0` to every `c - c` hypersurface
(`TauCeti.IsDifferenceOfConvexHypersurface`). -/
def IsRegularTransportSource (μ : Measure E) : Prop :=
  ∀ S : Set E, IsDifferenceOfConvexHypersurface S → μ S = 0

/-- Definitional characterization of a regular transport source. -/
theorem isRegularTransportSource_iff :
    IsRegularTransportSource μ ↔ ∀ S : Set E, IsDifferenceOfConvexHypersurface S → μ S = 0 :=
  Iff.rfl

/-- A regular transport source assigns measure zero to every `c - c` hypersurface. -/
theorem IsRegularTransportSource.measure_eq_zero (hμ : IsRegularTransportSource μ)
    {S : Set E} (hS : IsDifferenceOfConvexHypersurface S) : μ S = 0 :=
  hμ S hS

/-- The zero measure is a regular transport source. -/
@[simp]
theorem isRegularTransportSource_zero : IsRegularTransportSource (0 : Measure E) :=
  fun _ _ => rfl

/-- The sum of two regular transport sources is a regular transport source. -/
theorem IsRegularTransportSource.add (hμ : IsRegularTransportSource μ)
    (hν : IsRegularTransportSource ν) : IsRegularTransportSource (μ + ν) :=
  fun S hS => by simp [hμ S hS, hν S hS]

/-- Scalar multiples of a regular transport source remain regular transport sources. -/
theorem IsRegularTransportSource.smul (hμ : IsRegularTransportSource μ) (c : ℝ≥0∞) :
    IsRegularTransportSource (c • μ) :=
  fun S hS => by simp [hμ S hS]

/-- Restricting a regular transport source preserves regularity. -/
theorem IsRegularTransportSource.restrict (hμ : IsRegularTransportSource μ) (T : Set E) :
    IsRegularTransportSource (μ.restrict T) :=
  fun S hS => nonpos_iff_eq_zero.1 ((Measure.restrict_le_self S).trans_eq (hμ S hS))

/-- Any measure absolutely continuous with respect to a regular transport source is regular. -/
theorem IsRegularTransportSource.mono_ac (hμν : μ ≪ ν) (hν : IsRegularTransportSource ν) :
    IsRegularTransportSource μ :=
  fun S hS => hμν (hν S hS)

/-- On a `0`-dimensional (`Subsingleton`) inner product space, every measure is a regular
transport source, as there are no unit vectors and hence no `c - c` hypersurfaces. -/
theorem IsRegularTransportSource.of_subsingleton [Subsingleton E] (μ : Measure E) :
    IsRegularTransportSource μ := fun S hS =>
  absurd hS (not_isDifferenceOfConvexHypersurface_of_subsingleton S)

/-- On `ℝ`, regular transport sources are precisely measures assigning zero mass to singletons. -/
@[simp]
theorem isRegularTransportSource_real_iff_nullSingletonClass {μ : Measure ℝ} :
    IsRegularTransportSource μ ↔ NullSingletonClass μ := by
  constructor
  · intro h
    refine ⟨fun x => ?_⟩
    exact h {x} ((isDifferenceOfConvexHypersurface_real_iff (S := {x})).2 ⟨x, rfl⟩)
  · intro h S hS
    obtain ⟨a, rfl⟩ := isDifferenceOfConvexHypersurface_real_iff.1 hS
    exact h.measure_singleton a

/-- On `ℝ`, every atomless measure is a regular transport source. -/
theorem IsRegularTransportSource.of_noAtoms_real {μ : Measure ℝ} [NoAtoms μ] :
    IsRegularTransportSource μ := by
  refine isRegularTransportSource_real_iff_nullSingletonClass.2 ⟨fun x => by_contra fun hx => ?_⟩
  obtain ⟨t, ht, _, ht0, htx⟩ :=
    NoAtoms.exists_measurable_subset_lt (measurableSet_singleton x) (pos_iff_ne_zero.2 hx)
  rcases subset_singleton_iff_eq.1 ht with rfl | rfl
  · simp at ht0
  · exact lt_irrefl _ htx

/-- In any nontrivial real inner product space, a Dirac measure is never a regular transport
source. -/
theorem not_isRegularTransportSource_dirac [OpensMeasurableSpace E] [Nontrivial E] (x : E) :
    ¬ IsRegularTransportSource (Measure.dirac x) := by
  intro h
  obtain ⟨y, hy⟩ := exists_ne (0 : E)
  let v : E := ‖y‖⁻¹ • y
  have hv : ‖v‖ = 1 := norm_smul_inv_norm hy
  have hS := h {z : E | ⟪z, v⟫ = ⟪x, v⟫} (isDifferenceOfConvexHypersurface_hyperplane hv ⟪x, v⟫)
  have hm : MeasurableSet {z : E | ⟪z, v⟫ = ⟪x, v⟫} :=
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
  rw [Measure.dirac_apply' x hm] at hS
  simp at hS

end Definition

section SufficientConditions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {μ ν : Measure E}

/-- Any measure vanishing on globally Lipschitz graphs over hyperplanes is a regular transport
source, since every `c - c` hypersurface is covered by countably many Lipschitz graphs. -/
theorem IsRegularTransportSource.of_null_lipschitz_graphs
    (hμ : ∀ (v : E), ‖v‖ = 1 → ∀ (K : ℝ≥0) (g : (ℝ ∙ v)ᗮ → ℝ), LipschitzWith K g →
      μ (range fun w : (ℝ ∙ v)ᗮ => (w : E) + g w • v) = 0) :
    IsRegularTransportSource μ := fun _ hS => by
  obtain ⟨v, K, g, hv, hg, hcov⟩ := hS.exists_lipschitzWith_graphs_cover
  exact measure_mono_null hcov (measure_iUnion_null fun n => hμ v hv (K n) (g n) (hg n))

/-- Any Borel measure vanishing on all Borel sets with `dimH A + 1 ≤ finrank ℝ E` is a regular
transport source. -/
theorem IsRegularTransportSource.of_dimH_add_one_le [BorelSpace E]
    (hμ : ∀ A : Set E, MeasurableSet A → dimH A + 1 ≤ (finrank ℝ E : ℝ≥0∞) → μ A = 0) :
    IsRegularTransportSource μ :=
  fun S hS => hμ S hS.measurableSet hS.dimH_add_one_le

/-- Any Borel measure vanishing on all Borel small sets (`dimH A ≤ finrank ℝ E - 1`) is a
regular transport source. -/
theorem IsRegularTransportSource.of_dimH_le [BorelSpace E]
    (hμ : ∀ A : Set E, MeasurableSet A → dimH A ≤ ((finrank ℝ E - 1 : ℕ) : ℝ≥0∞) → μ A = 0) :
    IsRegularTransportSource μ :=
  fun S hS => hμ S hS.measurableSet hS.dimH_le

/-- Every additive Haar measure on a finite-dimensional real inner product space is a regular
transport source. -/
theorem IsRegularTransportSource.of_isAddHaarMeasure [BorelSpace E] (ρ : Measure E)
    [ρ.IsAddHaarMeasure] : IsRegularTransportSource ρ :=
  fun _ hS => hS.measure_eq_zero_of_isAddHaarMeasure

/-- Every measure absolutely continuous with respect to an additive Haar measure is a regular
transport source. -/
theorem IsRegularTransportSource.of_absolutelyContinuous_haar [BorelSpace E] {ρ : Measure E}
    [ρ.IsAddHaarMeasure] (hμρ : μ ≪ ρ) : IsRegularTransportSource μ :=
  (of_isAddHaarMeasure ρ).mono_ac hμρ

end SufficientConditions

section ForwardBrenier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E} {π : Measure (E × E)}

/-- **A plan on a subdifferential graph out of a regular source is the graph plan of the
gradient.** -/
theorem eq_graphPlan_gradient_of_ae_mem_subdifferential_of_isRegularTransportSource
    (hπ : π.fst = μ) (hμ : IsRegularTransportSource μ)
    {u : E → EReal} (hconv : Convex ℝ {p : E × ℝ | u p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous u) (hsub : ∀ᵐ z ∂π, z.2 ∈ subdifferential (innerₗ E) u z.1) :
    (∀ᵐ x ∂μ, (∀ᶠ x' in 𝓝 x, u x' ≠ ⊤) ∧ DifferentiableAt ℝ (fun x' => (u x').toReal) x) ∧
      π = graphPlan (∇ fun x => (u x).toReal) μ :=
  eq_graphPlan_gradient_of_ae_mem_subdifferential_of_ae_differentiableAt hπ hlsc
    (fun hbot =>
      ae_eventually_ne_top_and_differentiableAt_of_null_isDifferenceOfConvexHypersurface
        hconv hbot hμ) hsub

/-- **An optimal quadratic plan out of a regular source is induced by the gradient of a convex
function.** -/
theorem IsOptimalCoupling.exists_eq_graphPlan_gradient_of_isRegularTransportSource
    [IsFiniteMeasure μ] (hμ : IsRegularTransportSource μ)
    (h : IsOptimalCoupling (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) π μ ν)
    (hfin : transportCost (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν ≠ ∞) :
    ∃ u : E → EReal, Convex ℝ {p : E × ℝ | u p.1 ≤ p.2} ∧ LowerSemicontinuous u ∧
      (∀ x, u x ≠ ⊥) ∧
      (∀ᵐ x ∂μ, (∀ᶠ x' in 𝓝 x, u x' ≠ ⊤) ∧ DifferentiableAt ℝ (fun x' => (u x').toReal) x) ∧
      π = graphPlan (∇ fun x => (u x).toReal) μ :=
  h.exists_eq_graphPlan_gradient_of_forall_convex_ae_differentiableAt
    (fun _ hu hbot =>
      ae_eventually_ne_top_and_differentiableAt_of_null_isDifferenceOfConvexHypersurface
        hu hbot hμ) hfin

/-- **Uniqueness of the optimal quadratic plan** when the finite source `μ` is regular. -/
theorem IsOptimalCoupling.unique_of_isRegularTransportSource [IsFiniteMeasure μ]
    (hμ : IsRegularTransportSource μ) {π' : Measure (E × E)}
    (h : IsOptimalCoupling (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) π μ ν)
    (h' : IsOptimalCoupling (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) π' μ ν)
    (hfin : transportCost (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν ≠ ∞) :
    π = π' :=
  h.unique_of_forall_convex_ae_differentiableAt
    (fun _ hu hbot =>
      ae_eventually_ne_top_and_differentiableAt_of_null_isDifferenceOfConvexHypersurface
        hu hbot hμ) h' hfin

/-- **Brenier's theorem for regular sources** (Ambrosio–Gigli, Theorem 1.26 forward
implication). Let `μ` be a regular probability measure on a finite-dimensional real inner product
space `E`, and let `ν` be at finite transport cost from `μ` for `‖x - y‖ ^ 2 / 2`. Then there
is a convex, lower semicontinuous `u : E → EReal`, never `⊥`, finite near and differentiable at
`μ`-almost every point, whose gradient `T = ∇ (fun x => (u x).toReal)` is the `μ`-almost
everywhere unique Kantorovich optimal transport map from `μ` to `ν` and induces the unique
optimal plan. -/
theorem exists_isKantorovichOptimalTransportMap_gradient_of_isRegularTransportSource
    [IsProbabilityMeasure μ] (hμ : IsRegularTransportSource μ)
    (hfin : transportCost (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν ≠ ∞) :
    ∃ u : E → EReal, Convex ℝ {p : E × ℝ | u p.1 ≤ p.2} ∧ LowerSemicontinuous u ∧
      (∀ x, u x ≠ ⊥) ∧
      (∀ᵐ x ∂μ, (∀ᶠ x' in 𝓝 x, u x' ≠ ⊤) ∧ DifferentiableAt ℝ (fun x' => (u x').toReal) x) ∧
      IsKantorovichOptimalTransportMap (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        μ ν (∇ fun x => (u x).toReal) ∧
      (∀ π, IsOptimalCoupling (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) π μ ν ↔
        π = graphPlan (∇ fun x => (u x).toReal) μ) ∧
      ∀ S : E → E,
        IsKantorovichOptimalTransportMap (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
          μ ν S → S =ᵐ[μ] ∇ fun x => (u x).toReal :=
  exists_isKantorovichOptimalTransportMap_gradient_of_forall_convex_ae_differentiableAt
    (fun _ hu hbot =>
      ae_eventually_ne_top_and_differentiableAt_of_null_isDifferenceOfConvexHypersurface
        hu hbot hμ) hfin

/-- **Brenier's theorem for the cost `edist ^ 2` out of a regular source.** -/
theorem IsOptimalCoupling.exists_eq_graphPlan_of_isRegularTransportSource [IsFiniteMeasure μ]
    (hμ : IsRegularTransportSource μ)
    (h : IsOptimalCoupling (fun z : E × E => edist z.1 z.2 ^ (2 : ℝ)) π μ ν)
    (hfin : wassersteinEDist 2 μ ν ≠ ∞) :
    ∃ T : E → E, Measurable T ∧ π = graphPlan T μ :=
  h.exists_eq_graphPlan_of_forall_convex_ae_differentiableAt
    (fun _ hu hbot =>
      ae_eventually_ne_top_and_differentiableAt_of_null_isDifferenceOfConvexHypersurface
        hu hbot hμ) hfin

end ForwardBrenier

section SharpEquivalence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For a globally convex `u' : E → ℝ` and an open set `U`, the locus where `∂u'(x)` meets
`K ∩ U` (`K` compact) is Borel measurable. -/
private theorem measurableSet_subdifferential_inter_compact_inter_open
    {u' : E → ℝ} (hu' : ConvexOn ℝ univ u') {K U : Set E} (hKc : IsCompact K) (hU : IsOpen U) :
    MeasurableSet
      {x : E | (subdifferential (innerₗ E) (fun z => (u' z : EReal)) x ∩ (K ∩ U)).Nonempty} := by
  obtain ⟨C, hCc, -, hCU, -⟩ := hU.exists_iUnion_isClosed
  have hcov : {x : E |
        (subdifferential (innerₗ E) (fun z => (u' z : EReal)) x ∩ (K ∩ U)).Nonempty} =
      ⋃ n : ℕ, {x : E |
        (subdifferential (innerₗ E) (fun z => (u' z : EReal)) x ∩ (K ∩ C n)).Nonempty} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, ← nonempty_iUnion, ← inter_iUnion, hCU]
  rw [hcov]
  exact .iUnion fun n => (hu'.isClosed_setOf_subdifferential_inter_nonempty
    (hKc.inter_right (hCc n))).measurableSet

/-- Borel measurable selection of a subgradient field of `u'` constrained to lie in a compact set
`K` on a measurable set `A`. -/
private theorem exists_measurable_mem_subdifferential_inter_compact_on_set {u' : E → ℝ}
    (hu' : ConvexOn ℝ univ u') {A K : Set E} (hAm : MeasurableSet A) (hKc : IsCompact K)
    {T₁ : E → E} (hT₁m : Measurable T₁)
    (hT₁ : ∀ x, T₁ x ∈ subdifferential (innerₗ E) (fun z => (u' z : EReal)) x)
    (hA : ∀ x ∈ A, (subdifferential (innerₗ E) (fun z => (u' z : EReal)) x ∩ K).Nonempty) :
    ∃ T₂ : E → E, Measurable T₂ ∧
      (∀ x, T₂ x ∈ subdifferential (innerₗ E) (fun z => (u' z : EReal)) x) ∧
      ∀ x ∈ A, T₂ x ∈ K := by
  classical
  let u'E : E → EReal := fun z => (u' z : EReal)
  let M : E → Set E := fun x => if x ∈ A then subdifferential (innerₗ E) u'E x ∩ K else {T₁ x}
  have hMc (x : E) : IsClosed (M x) := by
    dsimp only [M]; split_ifs
    · exact (isClosed_subdifferential (innerₗ E)
        (fun _ => continuous_inner.comp (continuous_const.prodMk continuous_id)) u'E x).inter
        hKc.isClosed
    · exact isClosed_singleton
  have hMne (x : E) : (M x).Nonempty := by
    dsimp only [M]; split_ifs with hx
    · exact hA x hx
    · exact singleton_nonempty _
  have hMmeas (U : Set E) (hU : IsOpen U) : MeasurableSet {x | (M x ∩ U).Nonempty} := by
    have heq : {x | (M x ∩ U).Nonempty} =
        (A ∩ {x | (subdifferential (innerₗ E) u'E x ∩ (K ∩ U)).Nonempty}) ∪
          (Aᶜ ∩ T₁ ⁻¹' U) := by
      ext x; by_cases hx : x ∈ A <;> simp [M, hx, Set.Nonempty, and_left_comm, and_assoc]
    rw [heq]
    exact (hAm.inter (measurableSet_subdifferential_inter_compact_inter_open hu' hKc hU)).union
      (hAm.compl.inter (hT₁m hU.measurableSet))
  obtain ⟨T₂, hT₂m, hT₂⟩ := exists_measurable_forall_mem hMc hMne hMmeas
  refine ⟨T₂, hT₂m, fun x => ?_, fun x hx => ?_⟩
  · have hx := hT₂ x; dsimp only [M] at hx; split_ifs at hx
    · exact hx.1
    · rw [mem_singleton_iff.1 hx]; exact hT₁ x
  · have hx2 := hT₂ x; dsimp only [M] at hx2; split_ifs at hx2; exact hx2.2

/-- If a convex function `u' : E → ℝ` fails to be differentiable at every point of a measurable
set `B` of positive measure `μ B ≠ 0`, there exist two Borel measurable subgradient selectors
`T₁, T₂` of `∂u'` differing on a set of positive measure. -/
private theorem exists_two_measurable_mem_subdifferential_ne_of_pos_measure
    {μ : Measure E} {u' : E → ℝ} (hu' : ConvexOn ℝ univ u') {B : Set E} (hBm : MeasurableSet B)
    (hBpos : μ B ≠ 0) (hBdiff : ∀ x ∈ B, ¬ DifferentiableAt ℝ u' x) :
    ∃ T₁ T₂ : E → E, Measurable T₁ ∧ Measurable T₂ ∧
      (∀ x, T₁ x ∈ subdifferential (innerₗ E) (fun z => (u' z : EReal)) x) ∧
      (∀ x, T₂ x ∈ subdifferential (innerₗ E) (fun z => (u' z : EReal)) x) ∧
      μ {x : E | T₁ x ≠ T₂ x} ≠ 0 := by
  classical
  let u'E : E → EReal := fun z => (u' z : EReal)
  have hu'E : Convex ℝ {p : E × ℝ | u'E p.1 ≤ p.2} := by
    simpa only [u'E, EReal.coe_le_coe_iff, mem_univ, true_and] using
      convexOn_iff_convex_epigraph.1 hu'
  obtain ⟨T₁, hT₁m, hT₁⟩ := hu'.exists_measurable_mem_subdifferential
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq E
  let I := ℕ × {q : ℚ // 0 < q}
  let K : I → Set E := fun i => Metric.closedBall (d i.1) (i.2 : ℝ)
  let A : I → Set E := fun i =>
    {x ∈ B | T₁ x ∉ K i ∧ (subdifferential (innerₗ E) u'E x ∩ K i).Nonempty}
  have hAm (i : I) : MeasurableSet (A i) :=
    hBm.inter ((hT₁m Metric.isClosed_closedBall.measurableSet).compl.inter
      (hu'.isClosed_setOf_subdifferential_inter_nonempty
        (isCompact_closedBall (d i.1) (i.2 : ℝ))).measurableSet)
  have hBcov : B ⊆ ⋃ i : I, A i := fun x hx => by
    have hnot : ¬ (subdifferential (innerₗ E) u'E x).Subsingleton := fun hsub =>
      hBdiff x hx ((differentiableAt_toReal_iff_subsingleton_subdifferential hu'E
        (fun _ => EReal.coe_ne_bot _) (by simp [u'E])).2 hsub)
    obtain ⟨p, hp, hne⟩ : ∃ p ∈ subdifferential (innerₗ E) u'E x, p ≠ T₁ x := by
      by_contra hall; apply hnot; intro y₁ hy₁ y₂ hy₂; push Not at hall
      rw [hall y₁ hy₁, hall y₂ hy₂]
    obtain ⟨q, hq0, hqr⟩ := exists_rat_btwn (half_pos (dist_pos.2 hne.symm))
    obtain ⟨n, hn⟩ := hd.exists_dist_lt p (Rat.cast_pos.2 (Rat.cast_pos.1 hq0))
    have hpK : p ∈ K (n, ⟨q, Rat.cast_pos.1 hq0⟩) := by
      simpa only [K, Metric.mem_closedBall, dist_comm] using hn.le
    have hT₁K : T₁ x ∉ K (n, ⟨q, Rat.cast_pos.1 hq0⟩) := fun hmem => by
      have hd1 : dist (T₁ x) (d n) ≤ (q : ℝ) := hmem
      have hd2 : dist (d n) p < (q : ℝ) := by rw [dist_comm]; exact hn
      linarith [dist_triangle (T₁ x) (d n) p]
    exact mem_iUnion.2 ⟨(n, ⟨q, Rat.cast_pos.1 hq0⟩), hx, hT₁K, ⟨p, hp, hpK⟩⟩
  have hex_pos : ∃ i₀ : I, μ (A i₀) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hBpos (measure_mono_null hBcov (measure_iUnion_null hall))
  obtain ⟨i₀, hi₀⟩ := hex_pos
  obtain ⟨T₂, hT₂m, hT₂, hK₂⟩ := exists_measurable_mem_subdifferential_inter_compact_on_set hu'
    (hAm i₀) (isCompact_closedBall _ _) hT₁m hT₁ fun _ hx => hx.2.2
  exact ⟨T₁, T₂, hT₁m, hT₂m, hT₁, hT₂, fun hz =>
    hi₀ (measure_mono_null (fun x hx => by by_contra h; exact hx.2.1 (not_not.1 h ▸ hK₂ x hx))
      hz)⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem convexOn_add_half_norm_sq_props
    {u' : E → ℝ} (hu' : ConvexOn ℝ univ u') {K : ℝ≥0} (hK : LipschitzWith K u') :
    let φ : E → ℝ := fun x => u' x + ‖x‖ ^ 2 / 2
    StrictConvexOn ℝ univ φ ∧ Continuous φ ∧
      (∀ y : E, fenchelConjugate (innerₗ E) (fun x => (φ x : EReal)) y ≠ ⊤) ∧
      (∀ y : E, -φ 0 ≤ legendreTransformToReal φ y ∧
        legendreTransformToReal φ y ≤ (‖y‖ + K) ^ 2 / 2 - u' 0) := by
  intro φ
  have hsq_sc : StrictConvexOn ℝ univ (fun x : E => ‖x‖ ^ 2 / 2) := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
    have hpow := (strictConvexOn_norm_rpow (E := E) one_lt_two).2 (mem_univ x) (mem_univ y)
      hxy ha hb hab
    simp only [Real.rpow_two, smul_eq_mul] at hpow
    calc ‖a • x + b • y‖ ^ 2 / 2
        < (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) / 2 := div_lt_div_of_pos_right hpow two_pos
      _ = a * (‖x‖ ^ 2 / 2) + b * (‖y‖ ^ 2 / 2) := by ring
  have hφ_sc : StrictConvexOn ℝ univ φ := hu'.add_strictConvexOn hsq_sc
  have hφ_cont : Continuous φ := hK.continuous.add ((continuous_norm.pow 2).div_const 2)
  have hbound (x y : E) : ⟪x, y⟫ - φ x ≤ (‖y‖ + K) ^ 2 / 2 - u' 0 := by
    have hlip : u' 0 - u' x ≤ (K : ℝ) * ‖x‖ := by
      have h1 := hK.dist_le_mul 0 x
      rw [Real.dist_eq, dist_zero_left] at h1
      exact (le_abs_self _).trans h1
    have hin : ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
    dsimp only [φ]
    nlinarith [sq_nonneg (‖x‖ - (‖y‖ + K))]
  have hfin (y : E) : fenchelConjugate (innerₗ E) (fun x => (φ x : EReal)) y ≠ ⊤ := by
    have hle : fenchelConjugate (innerₗ E) (fun x => (φ x : EReal)) y ≤
        (((‖y‖ + K) ^ 2 / 2 - u' 0 : ℝ) : EReal) :=
      fenchelConjugate_le (innerₗ E) fun x => by
        rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        exact hbound x y
    exact (hle.trans_lt (EReal.coe_lt_top _)).ne
  exact ⟨hφ_sc, hφ_cont, hfin, fun y => ⟨neg_apply_zero_le_legendreTransformToReal (hfin y),
    (legendreTransformToReal_le_iff (hfin y)).2 fun x => hbound x y⟩⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- Adding `‖x‖ ^ 2 / 2` to a globally convex, globally Lipschitz `u' : E → ℝ` produces a strictly
convex function `φ` whose Legendre conjugate `ψ = legendreTransformToReal φ` satisfies global
quadratic bounds and is everywhere Fréchet differentiable. -/
private theorem differentiableAt_legendreTransformToReal_add_half_norm_sq
    {u' : E → ℝ} (hu' : ConvexOn ℝ univ u') {K : ℝ≥0} (hK : LipschitzWith K u') :
    let φ : E → ℝ := fun x => u' x + ‖x‖ ^ 2 / 2
    ConvexOn ℝ univ φ ∧ Continuous φ ∧
      (∀ y : E, fenchelConjugate (innerₗ E) (fun x => (φ x : EReal)) y ≠ ⊤) ∧
      (∀ y : E, -φ 0 ≤ legendreTransformToReal φ y ∧
        legendreTransformToReal φ y ≤ (‖y‖ + K) ^ 2 / 2 - u' 0) ∧
      (∀ y : E, DifferentiableAt ℝ (legendreTransformToReal φ) y) := by
  intro φ
  obtain ⟨hφ_sc, hφ_cont, hfin, hquad⟩ := convexOn_add_half_norm_sq_props hu' hK
  have hφ_conv : ConvexOn ℝ univ φ := hφ_sc.convexOn
  refine ⟨hφ_conv, hφ_cont, hfin, hquad, fun y => ?_⟩
  let ψE : E → EReal := fun z => (legendreTransformToReal φ z : EReal)
  have hψE_conv : Convex ℝ {p : E × ℝ | ψE p.1 ≤ p.2} := by
    have hcoe : ψE = fenchelConjugate (innerₗ E) (fun x => (φ x : EReal)) :=
      funext fun z => coe_legendreTransformToReal (hfin z)
    rw [hcoe]
    exact convex_epigraph_fenchelConjugate (innerₗ E) _
  refine (differentiableAt_toReal_iff_subsingleton_subdifferential hψE_conv
    (fun _ => EReal.coe_ne_bot _) (by simp [ψE])).2 fun x₁ hx₁ x₂ hx₂ => ?_
  have hm₁ :=
    (ConvexOn.add_legendreTransformToReal_eq_inner_iff_mem_subdifferential_legendreTransformToReal
      hφ_conv hφ_cont.lowerSemicontinuous hfin x₁ y).2 hx₁
  have hm₂ :=
    (ConvexOn.add_legendreTransformToReal_eq_inner_iff_mem_subdifferential_legendreTransformToReal
      hφ_conv hφ_cont.lowerSemicontinuous hfin x₂ y).2 hx₂
  exact hφ_sc.eq_of_mem_subdifferential (B := innerₗ E) (mem_univ x₁) (mem_univ x₂)
    ((add_legendreTransformToReal_eq_inner_iff_mem_subdifferential (hfin y)).1 hm₁)
    ((add_legendreTransformToReal_eq_inner_iff_mem_subdifferential (hfin y)).1 hm₂)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem integrable_add_half_norm_sq [OpensMeasurableSpace E] {μ : Measure E}
    [IsFiniteMeasure μ] (hμ : MemLp id 2 μ) {u' : E → ℝ}
    (hφ_cont : Continuous fun x => u' x + ‖x‖ ^ 2 / 2) {K : ℝ≥0} (hK : LipschitzWith K u') :
    Integrable (fun x => u' x + ‖x‖ ^ 2 / 2) μ := by
  have hμ2 := (memLp_two_iff_integrable_sq_norm hμ.aestronglyMeasurable).1 hμ
  refine ((integrable_const (|u' 0| + (K : ℝ) ^ 2 / 2)).add hμ2).mono'
    hφ_cont.aestronglyMeasurable (.of_forall fun x => ?_)
  have h1 := hK.dist_le_mul x 0
  rw [Real.dist_eq, dist_zero_right] at h1
  have h2 : |u' x| ≤ |u' 0| + (K : ℝ) * ‖x‖ := by
    linarith [(abs_sub_abs_le_abs_sub (u' x) (u' 0)).trans h1]
  dsimp only [Pi.add_apply, id_eq]
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [abs_le.1 h2, sq_nonneg ((K : ℝ) - ‖x‖), norm_nonneg x]

omit [BorelSpace E] in
private theorem continuous_and_integrable_legendreTransformToReal_add_half_norm_sq
    [OpensMeasurableSpace E] {ν : Measure E} [IsFiniteMeasure ν] (hν : MemLp id 2 ν)
    {u' : E → ℝ} {K : ℝ≥0}
    (hfin : ∀ y : E,
      fenchelConjugate (innerₗ E) (fun x => ((u' x + ‖x‖ ^ 2 / 2 : ℝ) : EReal)) y ≠ ⊤)
    (hquad : ∀ y : E, -(u' 0 + ‖(0 : E)‖ ^ 2 / 2) ≤
        legendreTransformToReal (fun x => u' x + ‖x‖ ^ 2 / 2) y ∧
      legendreTransformToReal (fun x => u' x + ‖x‖ ^ 2 / 2) y ≤ (‖y‖ + K) ^ 2 / 2 - u' 0) :
    Continuous (legendreTransformToReal fun x => u' x + ‖x‖ ^ 2 / 2) ∧
      Integrable (legendreTransformToReal fun x => u' x + ‖x‖ ^ 2 / 2) ν := by
  let φ : E → ℝ := fun x => u' x + ‖x‖ ^ 2 / 2
  let ψ : E → ℝ := legendreTransformToReal φ
  have hψ_cont : Continuous ψ := by
    have hψ_conv : ConvexOn ℝ univ ψ :=
      convexOn_iff_convex_epigraph.2 (by
        have hcoe : (fun z => (ψ z : EReal)) =
            fenchelConjugate (innerₗ E) (fun x => (φ x : EReal)) :=
          funext fun z => coe_legendreTransformToReal (hfin z)
        have hconv := convex_epigraph_fenchelConjugate (innerₗ E) (fun x => (φ x : EReal))
        simpa only [← hcoe, EReal.coe_le_coe_iff, mem_univ, true_and] using hconv)
    exact continuousOn_univ.1 (hψ_conv.continuousOn isOpen_univ)
  refine ⟨hψ_cont, ?_⟩
  have hν2 := (memLp_two_iff_integrable_sq_norm hν.aestronglyMeasurable).1 hν
  refine ((integrable_const (|u' 0| + (K : ℝ) ^ 2)).add hν2).mono'
    hψ_cont.aestronglyMeasurable (.of_forall fun y => ?_)
  dsimp only [Pi.add_apply, id_eq]
  rw [Real.norm_eq_abs, abs_le]
  obtain ⟨hl, hu⟩ := hquad y
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero] at hl
  have h1 : (‖y‖ + (K : ℝ)) ^ 2 ≤ 2 * (‖y‖ ^ 2 + (K : ℝ) ^ 2) := by
    nlinarith [sq_nonneg (‖y‖ - (K : ℝ))]
  constructor <;>
    linarith [le_abs_self (u' 0), neg_le_abs (u' 0), sq_nonneg (K : ℝ), sq_nonneg ‖y‖, h1]

private theorem map_swap_eq_graphPlan_of_ae_duality_zero
    {μ ν : Measure E} {π : Measure (E × E)}
    (hσ : IsCoupling π μ ν) {u' : E → ℝ}
    (hφ_conv : ConvexOn ℝ univ fun x => u' x + ‖x‖ ^ 2 / 2)
    (hφ_cont : Continuous fun x => u' x + ‖x‖ ^ 2 / 2)
    (hfin : ∀ y : E,
      fenchelConjugate (innerₗ E) (fun x => ((u' x + ‖x‖ ^ 2 / 2 : ℝ) : EReal)) y ≠ ⊤)
    (hψ_cont : Continuous (legendreTransformToReal fun x => u' x + ‖x‖ ^ 2 / 2))
    (hψ_diff : ∀ y : E, DifferentiableAt ℝ (legendreTransformToReal fun x => u' x + ‖x‖ ^ 2 / 2) y)
    (hσ_ae : ∀ᵐ z ∂π, (u' z.1 + ‖z.1‖ ^ 2 / 2) +
      legendreTransformToReal (fun x => u' x + ‖x‖ ^ 2 / 2) z.2 - ⟪z.1, z.2⟫ = 0) :
    π.map Prod.swap =
      graphPlan (∇ fun y => (((legendreTransformToReal (fun x => u' x + ‖x‖ ^ 2 / 2) y : ℝ) :
        EReal)).toReal) ν := by
  let ψ := legendreTransformToReal fun x => u' x + ‖x‖ ^ 2 / 2
  refine (eq_graphPlan_gradient_of_ae_mem_subdifferential_of_ae_differentiableAt
    (Measure.fst_map_swap.trans hσ.snd_eq)
    (continuous_coe_real_ereal.comp_lowerSemicontinuous hψ_cont.lowerSemicontinuous
      fun _ _ h => EReal.coe_le_coe_iff.2 h)
    (fun _ => ae_of_all _ fun y _ => ⟨Filter.Eventually.of_forall fun _ => EReal.coe_ne_top _, by
      simpa only [Function.comp_apply, EReal.toReal_coe] using hψ_diff y⟩) ?_).2
  have hswap_eq : (π.map Prod.swap).map Prod.swap = π :=
    MeasurableEquiv.map_map_symm (ν := π) MeasurableEquiv.prodComm
  rw [← hswap_eq] at hσ_ae
  have h1 := ae_of_ae_map measurable_swap.aemeasurable hσ_ae
  refine h1.mono fun z hz => ?_
  simp only [Prod.fst_swap, Prod.snd_swap] at hz
  have hz' : (u' z.2 + ‖z.2‖ ^ 2 / 2) + ψ z.1 = ⟪z.2, z.1⟫ := by
    dsimp only [ψ] at hz ⊢; linarith
  exact
    (ConvexOn.add_legendreTransformToReal_eq_inner_iff_mem_subdifferential_legendreTransformToReal
      hφ_conv hφ_cont.lowerSemicontinuous hfin z.2 z.1).1 hz'

private theorem ae_duality_zero_of_isOptimalCoupling_add_half_norm_sq
    {μ ν : Measure E} {π π' : Measure (E × E)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) (hπ : IsCoupling π μ ν) (hπ' : IsCoupling π' μ ν)
    (hcor : ∫ z, ⟪z.1, z.2⟫ ∂π' = ∫ z, ⟪z.1, z.2⟫ ∂π) {u' : E → ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K u') (hφ_cont : Continuous fun x => u' x + ‖x‖ ^ 2 / 2)
    (hfin : ∀ y : E,
      fenchelConjugate (innerₗ E) (fun x => ((u' x + ‖x‖ ^ 2 / 2 : ℝ) : EReal)) y ≠ ⊤)
    (hquad : ∀ y : E, -(u' 0 + ‖(0 : E)‖ ^ 2 / 2) ≤
        legendreTransformToReal (fun x => u' x + ‖x‖ ^ 2 / 2) y ∧
      legendreTransformToReal (fun x => u' x + ‖x‖ ^ 2 / 2) y ≤ (‖y‖ + K) ^ 2 / 2 - u' 0)
    (hsub : ∀ᵐ z ∂π,
      z.2 ∈ subdifferential (innerₗ E) (fun x => ((u' x + ‖x‖ ^ 2 / 2 : ℝ) : EReal)) z.1) :
    (∀ᵐ z ∂π, (u' z.1 + ‖z.1‖ ^ 2 / 2) +
        legendreTransformToReal (fun x => u' x + ‖x‖ ^ 2 / 2) z.2 - ⟪z.1, z.2⟫ = 0) ∧
      (∀ᵐ z ∂π', (u' z.1 + ‖z.1‖ ^ 2 / 2) +
        legendreTransformToReal (fun x => u' x + ‖x‖ ^ 2 / 2) z.2 - ⟪z.1, z.2⟫ = 0) := by
  let φ : E → ℝ := fun x => u' x + ‖x‖ ^ 2 / 2
  let ψ : E → ℝ := legendreTransformToReal φ
  have hφ_int : Integrable φ μ := integrable_add_half_norm_sq hμ hφ_cont hK
  obtain ⟨hψ_cont, hψ_int⟩ :=
    continuous_and_integrable_legendreTransformToReal_add_half_norm_sq hν hfin hquad
  let Δ : E × E → ℝ := fun z => φ z.1 + ψ z.2 - ⟪z.1, z.2⟫
  have hΔ_π_ae : ∀ᵐ z ∂π, Δ z = 0 := hsub.mono fun z hz => by
    dsimp only [Δ, φ, ψ]
    linarith [(add_legendreTransformToReal_eq_inner_iff_mem_subdifferential (hfin z.2)).2 hz]
  have hint (σ : Measure (E × E)) (hσ : IsCoupling σ μ ν) :
      ∫ z, Δ z ∂σ = (∫ x, φ x ∂μ + ∫ y, ψ y ∂ν) - ∫ z, ⟪z.1, z.2⟫ ∂σ := by
    have h12 : Integrable (fun z : E × E => φ z.1 + ψ z.2) σ :=
      (hσ.integrable_comp_fst hφ_int).add (hσ.integrable_comp_snd hψ_int)
    rw [integral_sub h12 (hσ.integrable_inner hμ hν),
      integral_add (hσ.integrable_comp_fst hφ_int) (hσ.integrable_comp_snd hψ_int),
      hσ.integral_comp_fst hφ_cont.aestronglyMeasurable,
      hσ.integral_comp_snd hψ_cont.aestronglyMeasurable]
  have hΔ_π'_int : ∫ z, Δ z ∂π' = 0 := by
    rw [hint π' hπ', hcor, ← hint π hπ, integral_congr_ae hΔ_π_ae, integral_zero]
  have hnn : 0 ≤ᵐ[π'] Δ := .of_forall fun z =>
    sub_nonneg.2 (inner_le_add_legendreTransformToReal (hfin z.2) z.1)
  have hint_Δ : Integrable Δ π' :=
    ((hπ'.integrable_comp_fst hφ_int).add (hπ'.integrable_comp_snd hψ_int)).sub
      (hπ'.integrable_inner hμ hν)
  exact ⟨hΔ_π_ae, (integral_eq_zero_iff_of_nonneg_ae hnn hint_Δ).1 hΔ_π'_int⟩

/-- Any coupling `π` of finite-second-moment measures concentrated on the subdifferential graph of
`φ x = u' x + ‖x‖ ^ 2 / 2` (with `u'` convex and globally Lipschitz) is the **unique** optimal
quadratic plan between its marginals. -/
private theorem unique_isOptimalCoupling_of_ae_mem_subdifferential_add_half_norm_sq
    {μ ν : Measure E} {π : Measure (E × E)} [IsFiniteMeasure μ] (hμ : MemLp id 2 μ)
    (hν : MemLp id 2 ν) (hπ : IsCoupling π μ ν) {u' : E → ℝ} (hu' : ConvexOn ℝ univ u')
    {K : ℝ≥0} (hK : LipschitzWith K u')
    (hsub : ∀ᵐ z ∂π,
      z.2 ∈ subdifferential (innerₗ E) (fun x => ((u' x + ‖x‖ ^ 2 / 2 : ℝ) : EReal)) z.1) :
    IsOptimalCoupling (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) π μ ν ∧
      ∀ π' : Measure (E × E),
        IsOptimalCoupling (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) π' μ ν →
          π' = π := by
  obtain ⟨hφ_conv, hφ_cont, hfin, hquad, hψ_diff⟩ :=
    differentiableAt_legendreTransformToReal_add_half_norm_sq hu' hK
  have hπ_opt := hπ.isOptimalCoupling_of_ae_mem_subdifferential hμ hν hsub
  refine ⟨hπ_opt, fun π' hπ' => ?_⟩
  have := hπ.isFiniteMeasure
  have : IsFiniteMeasure ν := hπ.snd_eq ▸ inferInstance
  have hcor : ∫ z, ⟪z.1, z.2⟫ ∂π' = ∫ z, ⟪z.1, z.2⟫ ∂π := by
    have heq := hπ'.lintegral_eq.trans hπ_opt.lintegral_eq.symm
    rw [hπ'.toIsCoupling.lintegral_norm_sub_sq_div_two hμ hν,
      hπ.lintegral_norm_sub_sq_div_two hμ hν,
      ENNReal.ofReal_eq_ofReal_iff (sub_nonneg.2 (hπ'.toIsCoupling.integral_inner_le hμ hν))
        (sub_nonneg.2 (hπ.integral_inner_le hμ hν))] at heq
    linarith
  obtain ⟨hΔ_π_ae, hΔ_π'_ae⟩ := ae_duality_zero_of_isOptimalCoupling_add_half_norm_sq
    hμ hν hπ hπ'.toIsCoupling hcor hK hφ_cont hfin hquad hsub
  have hψ_cont :=
    (continuous_and_integrable_legendreTransformToReal_add_half_norm_sq hν hfin hquad).1
  have heq_swap :=
    (map_swap_eq_graphPlan_of_ae_duality_zero hπ'.toIsCoupling hφ_conv hφ_cont hfin hψ_cont hψ_diff
      hΔ_π'_ae).trans (map_swap_eq_graphPlan_of_ae_duality_zero hπ hφ_conv hφ_cont hfin hψ_cont
      hψ_diff hΔ_π_ae).symm
  have hsπ' : (π'.map Prod.swap).map Prod.swap = π' :=
    MeasurableEquiv.map_map_symm MeasurableEquiv.prodComm
  have hsπ : (π.map Prod.swap).map Prod.swap = π :=
    MeasurableEquiv.map_map_symm MeasurableEquiv.prodComm
  exact hsπ'.symm.trans ((congrArg (Measure.map Prod.swap) heq_swap).trans hsπ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Adding `id` turns a subgradient of `u'` into a subgradient of `x ↦ u' x + ‖x‖ ^ 2 / 2`. -/
private theorem add_self_mem_subdifferential_add_half_norm_sq {u' : E → ℝ} {x p : E}
    (hp : p ∈ subdifferential (innerₗ E) (fun z => (u' z : EReal)) x) :
    p + x ∈ subdifferential (innerₗ E) (fun z => ((u' z + ‖z‖ ^ 2 / 2 : ℝ) : EReal)) x := by
  refine (mem_subdifferential_coe_iff (innerₗ E) _).2 fun z => ?_
  have h1 := (mem_subdifferential_coe_iff (innerₗ E) u').1 hp z
  simp only [innerₗ_apply_apply] at h1
  simp only [innerₗ_apply_apply, inner_add_right]
  have hin : ⟪z - x, x⟫ = ⟪z, x⟫ - ‖x‖ ^ 2 := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
  have hsq : ‖x‖ ^ 2 / 2 + ⟪z - x, x⟫ - ‖z‖ ^ 2 / 2 = -(‖z - x‖ ^ 2 / 2) := by
    rw [hin, norm_sub_sq_real]; ring
  linarith [sq_nonneg ‖z - x‖]

/-- Extract a globally convex, globally Lipschitz `u' : E → ℝ` and two Borel subgradient selectors
differing on a set of positive `μ`-measure whenever `μ` fails to be a regular transport source. -/
private theorem exists_lipschitz_two_selectors_of_not_isRegularTransportSource
    {μ : Measure E} (hreg : ¬ IsRegularTransportSource μ) :
    ∃ (K : ℝ≥0) (u' : E → ℝ) (T₁ T₂ : E → E),
      ConvexOn ℝ univ u' ∧ LipschitzWith K u' ∧ Measurable T₁ ∧ Measurable T₂ ∧
        (∀ x, T₁ x ∈ subdifferential (innerₗ E) (fun z => (u' z : EReal)) x) ∧
        (∀ x, T₂ x ∈ subdifferential (innerₗ E) (fun z => (u' z : EReal)) x) ∧
        μ {x : E | T₁ x ≠ T₂ x} ≠ 0 := by
  classical
  have hnot_all : ¬ ∀ S, IsDifferenceOfConvexHypersurface S → μ S = 0 := hreg
  obtain ⟨S, hS⟩ := not_forall.1 hnot_all
  obtain ⟨hS, hSpos⟩ := Classical.not_imp.1 hS
  obtain ⟨u, hu, hSsub⟩ :=
    (exists_convexOn_not_differentiableAt_iff_countable_isDifferenceOfConvexHypersurface S).2
      ⟨{S}, countable_singleton S, fun _ h => h ▸ hS, by simp⟩
  have hball_pos : ∃ R : ℕ, μ (S ∩ Metric.ball 0 R) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hcov : S ⊆ ⋃ R : ℕ, S ∩ Metric.ball (0 : E) R := fun x hx => by
      obtain ⟨R, hR⟩ := exists_nat_gt ‖x‖
      exact mem_iUnion.2 ⟨R, hx, mem_ball_zero_iff.2 hR⟩
    exact hSpos (measure_mono_null hcov (measure_iUnion_null hall))
  obtain ⟨R, hRpos⟩ := hball_pos
  obtain ⟨K, u', hu', hKu', hu'eq⟩ := hu.exists_lipschitzWith_eqOn_closedBall (Nat.cast_nonneg R)
  let B : Set E := S ∩ Metric.ball (0 : E) R
  have hBm : MeasurableSet B := hS.measurableSet.inter Metric.isOpen_ball.measurableSet
  have hBdiff : ∀ x ∈ B, ¬ DifferentiableAt ℝ u' x := fun x ⟨hxS, hxB⟩ hd => by
    have heq : ∀ᶠ z in 𝓝 x, u' z = u z := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hxB] with z hz
      exact hu'eq (Metric.ball_subset_closedBall hz)
    exact hSsub hxS (hd.congr_of_eventuallyEq (heq.mono fun _ h => h.symm))
  obtain ⟨T₁, T₂, hT₁m, hT₂m, hT₁, hT₂, hnepos⟩ :=
    exists_two_measurable_mem_subdifferential_ne_of_pos_measure hu' hBm hRpos hBdiff
  exact ⟨K, u', T₁, T₂, hu', hKu', hT₁m, hT₂m, hT₁, hT₂, hnepos⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem convexOn_lipschitzWith_mem_subdifferential_norm_le
    {u' : E → ℝ} {K : ℝ≥0} (hK : LipschitzWith K u') {x p : E}
    (hp : p ∈ subdifferential (innerₗ E) (fun z => (u' z : EReal)) x) : ‖p‖ ≤ K := by
  have h1 := (mem_subdifferential_coe_iff (innerₗ E) u').1 hp (x + p)
  simp only [innerₗ_apply_apply] at h1
  rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at h1
  have h2 : u' (x + p) - u' x ≤ (K : ℝ) * ‖p‖ := by
    have hd := hK.dist_le_mul (x + p) x
    rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at hd
    exact (le_abs_self _).trans hd
  rcases eq_or_lt_of_le (norm_nonneg p) with h0 | hpos
  · rw [← h0]; exact K.coe_nonneg
  · exact le_of_mul_le_mul_right (by linarith) hpos

private theorem memLp_two_map_add_id_of_lipschitzWith {μ : Measure E} [IsFiniteMeasure μ]
    (hμ2 : MemLp id 2 μ) {u' : E → ℝ} {K : ℝ≥0} (hK : LipschitzWith K u') {T : E → E}
    (hTm : Measurable T) (hT : ∀ x, T x ∈ subdifferential (innerₗ E) (fun z => (u' z : EReal)) x) :
    MemLp id 2 (μ.map fun x => T x + x) := by
  refine (memLp_map_measure_iff aestronglyMeasurable_id (hTm.add measurable_id).aemeasurable).2 ?_
  refine (hμ2.norm.add (memLp_const (K : ℝ))).mono'
    (hTm.add measurable_id).aestronglyMeasurable (.of_forall fun x => ?_)
  simp only [Function.comp_apply, id_eq]
  calc ‖T x + x‖ ≤ ‖T x‖ + ‖x‖ := norm_add_le _ _
    _ ≤ ‖x‖ + K := by linarith [convexOn_lipschitzWith_mem_subdifferential_norm_le hK (hT x)]

private theorem half_graphPlan_add_half_graphPlan_ne_dirac {μ : Measure E} [IsProbabilityMeasure μ]
    {S₁ S₂ : E → E} (hS₁m : Measurable S₁) (hS₂m : Measurable S₂)
    (hne : μ {x : E | S₁ x ≠ S₂ x} ≠ 0) (T : E → E)
    (hTm : ¬ AEMeasurable (fun x : E => (x, T x)) μ) :
    (2⁻¹ : ℝ≥0∞) • graphPlan S₁ μ + (2⁻¹ : ℝ≥0∞) • graphPlan S₂ μ ≠ graphPlan T μ := by
  intro hπT
  let B : Set E := {x : E | S₁ x ≠ S₂ x}
  have hBm : MeasurableSet B := by
    rw [show B = ((fun x : E => S₁ x - S₂ x) ⁻¹' {0})ᶜ by ext x; simp [B, sub_eq_zero]]
    exact ((hS₁m.sub hS₂m) (measurableSet_singleton (0 : E))).compl
  have hdir : graphPlan T μ = Measure.dirac Classical.ofNonempty := by
    rw [graphPlan_def]
    exact Measure.map_of_not_aemeasurable_of_ne_zero hTm (IsProbabilityMeasure.ne_zero μ)
  let G₁ : Set (E × E) := {z : E × E | z.1 ∈ B ∧ z.2 = S₁ z.1}
  let G₂ : Set (E × E) := {z : E × E | z.1 ∈ B ∧ z.2 = S₂ z.1}
  have hGm (f : E → E) (hfm : Measurable f) :
      MeasurableSet {z : E × E | z.1 ∈ B ∧ z.2 = f z.1} := by
    rw [show {z : E × E | z.1 ∈ B ∧ z.2 = f z.1} =
        Prod.fst ⁻¹' B ∩ (fun z : E × E => z.2 - f z.1) ⁻¹' {0} by ext z; simp [sub_eq_zero]]
    exact (measurable_fst hBm).inter
      ((measurable_snd.sub (hfm.comp measurable_fst)) (measurableSet_singleton (0 : E)))
  have hpos (f : E → E) (hfm : Measurable f) : graphPlan f μ {z | z.1 ∈ B ∧ z.2 = f z.1} = μ B := by
    have hm : Measurable (fun x : E => (x, f x)) := measurable_id.prodMk hfm
    rw [graphPlan_def, Measure.map_apply hm (hGm f hfm)]
    congr 1; ext x; simp
  have hp₁ : ((2⁻¹ : ℝ≥0∞) • graphPlan S₁ μ + (2⁻¹ : ℝ≥0∞) • graphPlan S₂ μ) G₁ ≠ 0 := by
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ne_eq,
      add_eq_zero, not_and]
    intro h1 _
    rw [hpos S₁ hS₁m] at h1
    exact hne ((mul_eq_zero.1 h1).resolve_left (by simp))
  have hp₂ : ((2⁻¹ : ℝ≥0∞) • graphPlan S₁ μ + (2⁻¹ : ℝ≥0∞) • graphPlan S₂ μ) G₂ ≠ 0 := by
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ne_eq,
      add_eq_zero, not_and]
    intro _ h2
    rw [hpos S₂ hS₂m] at h2
    exact hne ((mul_eq_zero.1 h2).resolve_left (by simp))
  have hdisj : Disjoint G₁ G₂ := Set.disjoint_left.2 fun ⟨_, _⟩ ⟨hx, hy1⟩ ⟨_, hy2⟩ =>
    hx (hy1.symm.trans hy2)
  have hnot : (Classical.ofNonempty : E × E) ∉ G₁ ∨ (Classical.ofNonempty : E × E) ∉ G₂ :=
    not_and_or.1 fun ⟨h1, h2⟩ => hdisj.notMem_of_mem_left h1 h2
  rcases hnot with h1 | h2
  · rw [hπT, hdir, Measure.dirac_apply' _ (hGm S₁ hS₁m), Set.indicator_of_notMem h1] at hp₁
    exact hp₁ rfl
  · rw [hπT, hdir, Measure.dirac_apply' _ (hGm S₂ hS₂m), Set.indicator_of_notMem h2] at hp₂
    exact hp₂ rfl

/-- An equal convex combination of two graph plans of measurable maps differing on a set of
positive `μ`-measure is never the graph plan of any map `T : E → E`. -/
private theorem half_graphPlan_add_half_graphPlan_ne_graphPlan {μ : Measure E}
    [IsProbabilityMeasure μ] {S₁ S₂ : E → E} (hS₁m : Measurable S₁) (hS₂m : Measurable S₂)
    (hne : μ {x : E | S₁ x ≠ S₂ x} ≠ 0) (T : E → E) :
    (2⁻¹ : ℝ≥0∞) • graphPlan S₁ μ + (2⁻¹ : ℝ≥0∞) • graphPlan S₂ μ ≠ graphPlan T μ := by
  by_cases hTm : AEMeasurable (fun x : E => (x, T x)) μ
  · intro hπT
    let B : Set E := {x : E | S₁ x ≠ S₂ x}
    have hTm' : AEMeasurable T μ := measurable_snd.comp_aemeasurable hTm
    let T' : E → E := hTm'.mk T
    let G : Set (E × E) := {z : E × E | z.2 ≠ T' z.1}
    have hGm : MeasurableSet G := by
      rw [show G = ((fun z : E × E => z.2 - T' z.1) ⁻¹' {0})ᶜ by ext z; simp [G, sub_eq_zero]]
      exact ((measurable_snd.sub (hTm'.measurable_mk.comp measurable_fst))
        (measurableSet_singleton (0 : E))).compl
    have hT0 : graphPlan T μ G = 0 := by
      rw [graphPlan_def, Measure.map_apply₀ hTm hGm.nullMeasurableSet]
      refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hTm'.ae_eq_mk)
      simpa [G] using hx
    have hS0 (f : E → E) (hfm : Measurable f) (hfG : graphPlan f μ G = 0) :
        μ {x : E | f x ≠ T' x} = 0 := by
      have hm : Measurable (fun x : E => (x, f x)) := measurable_id.prodMk hfm
      rw [graphPlan_def, Measure.map_apply hm hGm] at hfG
      simpa [G] using hfG
    have hπG : ((2⁻¹ : ℝ≥0∞) • graphPlan S₁ μ + (2⁻¹ : ℝ≥0∞) • graphPlan S₂ μ) G = 0 := by
      rw [hπT, hT0]
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      add_eq_zero, mul_eq_zero, ENNReal.inv_eq_zero, ENNReal.ofNat_ne_top, false_or] at hπG
    have hBsub : B ⊆ {x | S₁ x ≠ T' x} ∪ {x | S₂ x ≠ T' x} := fun x hx => by
      by_contra h
      simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h
      exact hx (h.1.trans h.2.symm)
    exact hne (measure_mono_null hBsub (measure_union_null (hS0 S₁ hS₁m hπG.1) (hS0 S₂ hS₂m hπG.2)))
  · exact half_graphPlan_add_half_graphPlan_ne_dirac hS₁m hS₂m hne T hTm

private theorem ae_mem_subdifferential_graphPlan_add_id {μ : Measure E} {u' : E → ℝ}
    (hu' : ConvexOn ℝ univ u') {f : E → E} (hfm : Measurable f)
    (hf : ∀ x, f x ∈ subdifferential (innerₗ E) (fun z => (u' z : EReal)) x) :
    ∀ᵐ z ∂graphPlan (fun x => f x + x) μ,
      z.2 ∈ subdifferential (innerₗ E) (fun x => ((u' x + ‖x‖ ^ 2 / 2 : ℝ) : EReal)) z.1 := by
  have hsub_meas : MeasurableSet
      {z : E × E | z.2 ∈ subdifferential (innerₗ E)
        (fun x => ((u' x + ‖x‖ ^ 2 / 2 : ℝ) : EReal)) z.1} := by
    have hcont : ContinuousOn
        (fun x => (((u' x + ‖x‖ ^ 2 / 2 : ℝ) : EReal)).toReal) univ := by
      simpa only [EReal.toReal_coe, Pi.add_def, Pi.pow_apply] using
        (hu'.continuousOn isOpen_univ).add ((continuous_norm.pow 2).div_const 2).continuousOn
    have hcl := isClosed_setOf_mem_subdifferential
      (f := fun x => ((u' x + ‖x‖ ^ 2 / 2 : ℝ) : EReal))
      (fun _ => EReal.coe_ne_bot _) isClosed_univ (K := univ)
      (fun _ _ => EReal.coe_ne_top _) hcont
    simpa only [mem_univ, true_and] using hcl.measurableSet
  have hm : Measurable (fun x : E => (x, f x + x)) := measurable_id.prodMk (hfm.add measurable_id)
  rw [graphPlan_def, ae_map_iff hm.aemeasurable hsub_meas]
  exact .of_forall fun x => add_self_mem_subdifferential_add_half_norm_sq (hf x)

/-- **Converse of Ambrosio–Gigli Theorem 1.26.** If a probability measure `μ` with finite second
moment on a finite-dimensional real inner product space `E` is *not* a regular transport source,
then there exist a probability measure `ν` with finite second moment and a plan `π` coupling `μ`
and `ν` such that `π` is the **unique** optimal plan for `‖x - y‖ ^ 2 / 2` between `μ` and `ν`,
yet `π` is not induced by any transport map (so no Kantorovich optimal transport map exists). -/
theorem exists_unique_isOptimalCoupling_not_graphPlan_of_not_isRegularTransportSource
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ2 : MemLp id 2 μ)
    (hreg : ¬ IsRegularTransportSource μ) :
    ∃ (ν : Measure E) (π : Measure (E × E)),
      IsProbabilityMeasure ν ∧ MemLp id 2 ν ∧
        IsOptimalCoupling (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) π μ ν ∧
        (∀ π', IsOptimalCoupling (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) π' μ ν →
          π' = π) ∧
        (∀ T : E → E, π ≠ graphPlan T μ) ∧
        (∀ T : E → E,
          ¬ IsKantorovichOptimalTransportMap
              (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν T) := by
  obtain ⟨K, u', T₁, T₂, hu', hKu', hT₁m, hT₂m, hT₁, hT₂, hnepos⟩ :=
    exists_lipschitz_two_selectors_of_not_isRegularTransportSource hreg
  let S₁ : E → E := fun x => T₁ x + x
  let S₂ : E → E := fun x => T₂ x + x
  have hS₁m : Measurable S₁ := hT₁m.add measurable_id
  have hS₂m : Measurable S₂ := hT₂m.add measurable_id
  let ν : Measure E := (2⁻¹ : ℝ≥0∞) • μ.map S₁ + (2⁻¹ : ℝ≥0∞) • μ.map S₂
  let π : Measure (E × E) := (2⁻¹ : ℝ≥0∞) • graphPlan S₁ μ + (2⁻¹ : ℝ≥0∞) • graphPlan S₂ μ
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by simp [ν, Measure.map_apply hS₁m MeasurableSet.univ,
      Measure.map_apply hS₂m MeasurableSet.univ, ENNReal.inv_two_add_inv_two]⟩
  have hν_memLp : MemLp id 2 ν :=
    ((memLp_two_map_add_id_of_lipschitzWith hμ2 hKu' hT₁m hT₁).smul_measure (by simp)).add_measure
      ((memLp_two_map_add_id_of_lipschitzWith hμ2 hKu' hT₂m hT₂).smul_measure (by simp))
  have hπ_coup : IsCoupling π μ ν :=
    (isCoupling_graphPlan ⟨hS₁m.aemeasurable, rfl⟩).smul_add_smul_right
      (isCoupling_graphPlan ⟨hS₂m.aemeasurable, rfl⟩) ENNReal.inv_two_add_inv_two
  have hπ_sub : ∀ᵐ z ∂π,
      z.2 ∈ subdifferential (innerₗ E) (fun x => ((u' x + ‖x‖ ^ 2 / 2 : ℝ) : EReal)) z.1 :=
    ae_add_measure_iff.2
      ⟨Measure.ae_smul_measure (ae_mem_subdifferential_graphPlan_add_id hu' hT₁m hT₁) (2⁻¹ : ℝ≥0∞),
       Measure.ae_smul_measure (ae_mem_subdifferential_graphPlan_add_id hu' hT₂m hT₂) (2⁻¹ : ℝ≥0∞)⟩
  obtain ⟨hπ_opt, hπ_uniq⟩ :=
    unique_isOptimalCoupling_of_ae_mem_subdifferential_add_half_norm_sq hμ2 hν_memLp hπ_coup hu'
      hKu' hπ_sub
  have hneS : μ {x : E | S₁ x ≠ S₂ x} ≠ 0 := by simpa [S₁, S₂, add_left_inj] using hnepos
  have hno_gp : ∀ T : E → E, π ≠ graphPlan T μ :=
    half_graphPlan_add_half_graphPlan_ne_graphPlan hS₁m hS₂m hneS
  refine ⟨ν, π, hν_prob, hν_memLp, hπ_opt, hπ_uniq, hno_gp, fun T hT => ?_⟩
  have hopt_T := (isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan
    hT.toHasLaw continuous_ofReal_norm_sub_sq_div_two.measurable.aemeasurable).1 hT
  exact hno_gp T (hπ_uniq _ hopt_T).symm

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem hasFiniteMoment_two_of_memLp_id {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : MemLp id 2 μ) : HasFiniteMoment 2 μ :=
  (hasFiniteMoment_iff_memLp_edist (x := (0 : E))
    measurable_edist_right.aestronglyMeasurable).2
    (memLp_dist_iff_memLp_edist.1 (by simpa [dist_zero_left] using hμ.norm))

private theorem transportCost_norm_sub_sq_div_two_ne_top_of_memLp {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : MemLp id 2 μ)
    (hν : MemLp id 2 ν) :
    transportCost (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν ≠ ∞ := by
  let μP : ProbabilityMeasure E := ⟨μ, inferInstance⟩
  let νP : ProbabilityMeasure E := ⟨ν, inferInstance⟩
  have hμ' : MemLp id 2 (μP : Measure E) := by simpa only [μP, ProbabilityMeasure.coe_mk] using hμ
  have hν' : MemLp id 2 (νP : Measure E) := by simpa only [νP, ProbabilityMeasure.coe_mk] using hν
  have hfin := transportCost_norm_sub_sq_div_two_ne_top
    (WassersteinSpace.mk μP (hasFiniteMoment_two_of_memLp_id hμ'))
    (WassersteinSpace.mk νP (hasFiniteMoment_two_of_memLp_id hν'))
  rwa [WassersteinSpace.coe_mk, WassersteinSpace.coe_mk,
    ProbabilityMeasure.coe_mk, ProbabilityMeasure.coe_mk] at hfin

/-- **Ambrosio–Gigli's sharp quadratic source equivalence (Theorem 1.26), unbundled plan form.**
For a probability measure `μ` with finite second moment on a finite-dimensional real inner product
space `E`, `μ` is a regular transport source if and only if for every probability measure `ν` with
finite second moment, there is a unique optimal quadratic plan between `μ` and `ν`, and that plan
is induced by a measurable transport map. -/
theorem isRegularTransportSource_iff_forall_isOptimalCoupling_graphPlan
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ2 : MemLp id 2 μ) :
    IsRegularTransportSource μ ↔
      ∀ ν : Measure E, IsProbabilityMeasure ν → MemLp id 2 ν →
        ∃ π : Measure (E × E),
          (∀ π', IsOptimalCoupling (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) π' μ ν ↔
            π' = π) ∧
          ∃ T : E → E, Measurable T ∧ π = graphPlan T μ := by
  refine ⟨fun hreg ν _ hν2 => ?_, fun hall => ?_⟩
  · have hfin := transportCost_norm_sub_sq_div_two_ne_top_of_memLp hμ2 hν2
    obtain ⟨u, -, -, -, -, -, huniq, -⟩ :=
      exists_isKantorovichOptimalTransportMap_gradient_of_isRegularTransportSource hreg hfin
    exact ⟨graphPlan (∇ fun x => (u x).toReal) μ, huniq, _, measurable_gradient _, rfl⟩
  · by_contra hreg
    obtain ⟨ν, π, hνp, hν2, _, hπ_uniq, hno_gp, -⟩ :=
      exists_unique_isOptimalCoupling_not_graphPlan_of_not_isRegularTransportSource hμ2 hreg
    obtain ⟨π', hπ'_uniq, T, -, hπ'_eq⟩ := hall ν hνp hν2
    have h1 : π' = π := hπ_uniq π' ((hπ'_uniq π').2 rfl)
    exact hno_gp T (h1.symm.trans hπ'_eq)

/-- **Ambrosio–Gigli's sharp quadratic source equivalence (Theorem 1.26), Kantorovich map form.**
For a probability measure `μ` with finite second moment on a finite-dimensional real inner product
space `E`, `μ` is a regular transport source if and only if for every probability measure `ν` with
finite second moment, there exists a Kantorovich optimal transport map from `μ` to `ν` for
`‖x - y‖ ^ 2 / 2` inducing the unique optimal plan. -/
theorem isRegularTransportSource_iff_forall_isKantorovichOptimalTransportMap
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ2 : MemLp id 2 μ) :
    IsRegularTransportSource μ ↔
      ∀ ν : Measure E, IsProbabilityMeasure ν → MemLp id 2 ν →
        (∃ T : E → E,
          IsKantorovichOptimalTransportMap
            (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν T) ∧
        (∀ π π',
          IsOptimalCoupling (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) π μ ν →
          IsOptimalCoupling (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) π' μ ν →
          π = π') := by
  refine ⟨fun hreg ν _ hν2 => ?_, fun hall => ?_⟩
  · have hfin := transportCost_norm_sub_sq_div_two_ne_top_of_memLp hμ2 hν2
    obtain ⟨u, -, -, -, -, hT, -, -⟩ :=
      exists_isKantorovichOptimalTransportMap_gradient_of_isRegularTransportSource hreg hfin
    exact ⟨⟨_, hT⟩, fun _ _ h h' => h.unique_of_isRegularTransportSource hreg h' hfin⟩
  · by_contra hreg
    obtain ⟨ν, -, hνp, hν2, -, -, -, hno_map⟩ :=
      exists_unique_isOptimalCoupling_not_graphPlan_of_not_isRegularTransportSource hμ2 hreg
    obtain ⟨⟨T, hT⟩, -⟩ := hall ν hνp hν2
    exact hno_map T hT

/-- **Ambrosio–Gigli Theorem 1.26 on `P₂(E)`, plan form.** A law `μ ∈ P₂(E)` is a regular
transport source if and only if for every `ν ∈ P₂(E)` the optimal quadratic transport plan from
`μ` to `ν` is unique and is induced by a measurable transport map. -/
theorem isRegularTransportSource_iff_forall_wassersteinSpace_isOptimalCoupling_graphPlan
    (μ : WassersteinSpace 2 E) :
    IsRegularTransportSource ((μ : ProbabilityMeasure E) : Measure E) ↔
      ∀ ν : WassersteinSpace 2 E,
        ∃ π : Measure (E × E),
          (∀ π', IsOptimalCoupling (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) π'
            ((μ : ProbabilityMeasure E) : Measure E)
            ((ν : ProbabilityMeasure E) : Measure E) ↔ π' = π) ∧
          ∃ T : E → E, Measurable T ∧
            π = graphPlan T ((μ : ProbabilityMeasure E) : Measure E) := by
  have hμ2 : MemLp id 2 ((μ : ProbabilityMeasure E) : Measure E) := μ.hasFiniteMoment.memLp_id
  rw [isRegularTransportSource_iff_forall_isOptimalCoupling_graphPlan hμ2]
  refine ⟨fun h ν => h _ inferInstance ν.hasFiniteMoment.memLp_id, fun h ν hνp hν2 => ?_⟩
  let νP : ProbabilityMeasure E := ⟨ν, hνp⟩
  have hν2' : MemLp id 2 (νP : Measure E) := by simpa only [νP, ProbabilityMeasure.coe_mk] using hν2
  have hνeq : (((WassersteinSpace.mk νP (hasFiniteMoment_two_of_memLp_id hν2') :
      WassersteinSpace 2 E) : ProbabilityMeasure E) : Measure E) = ν :=
    (congrArg ProbabilityMeasure.toMeasure (WassersteinSpace.coe_mk _ _)).trans
      (ProbabilityMeasure.coe_mk _ _)
  simpa only [hνeq] using h (WassersteinSpace.mk νP (hasFiniteMoment_two_of_memLp_id hν2'))

/-- **Ambrosio–Gigli Theorem 1.26 on `P₂(E)`, Kantorovich map form.** A law `μ ∈ P₂(E)` is a
regular transport source if and only if for every `ν ∈ P₂(E)` there exists a Kantorovich optimal
transport map from `μ` to `ν` for `‖x - y‖ ^ 2 / 2` and the optimal quadratic plan is unique. -/
theorem isRegularTransportSource_iff_forall_wassersteinSpace_isKantorovichOptimalTransportMap
    (μ : WassersteinSpace 2 E) :
    IsRegularTransportSource ((μ : ProbabilityMeasure E) : Measure E) ↔
      ∀ ν : WassersteinSpace 2 E,
        (∃ T : E → E,
          IsKantorovichOptimalTransportMap
            (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
            ((μ : ProbabilityMeasure E) : Measure E)
            ((ν : ProbabilityMeasure E) : Measure E) T) ∧
        (∀ π π',
          IsOptimalCoupling (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) π
            ((μ : ProbabilityMeasure E) : Measure E)
            ((ν : ProbabilityMeasure E) : Measure E) →
          IsOptimalCoupling (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) π'
            ((μ : ProbabilityMeasure E) : Measure E)
            ((ν : ProbabilityMeasure E) : Measure E) →
          π = π') := by
  have hμ2 : MemLp id 2 ((μ : ProbabilityMeasure E) : Measure E) := μ.hasFiniteMoment.memLp_id
  rw [isRegularTransportSource_iff_forall_isKantorovichOptimalTransportMap hμ2]
  refine ⟨fun h ν => h _ inferInstance ν.hasFiniteMoment.memLp_id, fun h ν hνp hν2 => ?_⟩
  let νP : ProbabilityMeasure E := ⟨ν, hνp⟩
  have hν2' : MemLp id 2 (νP : Measure E) := by simpa only [νP, ProbabilityMeasure.coe_mk] using hν2
  have hνeq : (((WassersteinSpace.mk νP (hasFiniteMoment_two_of_memLp_id hν2') :
      WassersteinSpace 2 E) : ProbabilityMeasure E) : Measure E) = ν :=
    (congrArg ProbabilityMeasure.toMeasure (WassersteinSpace.coe_mk _ _)).trans
      (ProbabilityMeasure.coe_mk _ _)
  simpa only [hνeq] using h (WassersteinSpace.mk νP (hasFiniteMoment_two_of_memLp_id hν2'))

end SharpEquivalence

end TauCeti
