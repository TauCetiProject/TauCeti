/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Fredholm.Basic
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.UniformChart.ZeroSet
import TauCeti.Analysis.Fredholm.LevelSet.Compact
import TauCeti.Analysis.Sobolev.Conformal.Decay
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import TauCeti.Topology.OpenPartialHomeomorph.Embedding

/-!
# Spaces of solutions of the Floer equation are manifolds at regular solutions

Let `M` be a manifold with a nondegenerate two-form `σ`, let `(K, J)` be Floer data over an open set
`U` of the plane, with values in `M`, and let `ρ` be a conformal weight of bounded geometry on `U`
with a height function, such as the cylindrical weight of a pair of pants. A solution `u : U → M` of
the Floer equation is **regular of index `n`** if its linearized Floer operator
`D : W^{1,p}_0(U, F) → Lᵖ(U, F)`, `2 < p < ∞`, in a chart along `u` with uniform coefficients
(`TauCeti.SmoothTwoForm.IsFloerChart`) is onto and Fredholm of index `n`.

Let `Z` be a set of solutions, with the topology of `C(U, M)`, that is, of locally uniform
convergence. This file shows that `Z` is homeomorphic to an open subset of `ℝⁿ` near a regular
solution `u` of index `n`, if

* the solutions in `Z` which are near `u` in `C(U, M)` are near `u` uniformly on `U`, and
* the solutions `Φ(·, ξ)`, for small `ξ ∈ W^{1,p}_0(U, F)` and the chart `Φ` along `u`, lie in `Z`.

These are the two properties to be checked for a moduli space. The first one says that no energy is
lost at the ends of `U`, and the second one that `Z` contains all solutions with the same asymptotic
behaviour as `u`.

## The proof

The solutions `Φ(·, ξ)` are the zeros `ξ` of a map `W^{1,p}_0(U, F) → Lᵖ(U, F)` with derivative `D`
at `0` (`TauCeti.SmoothTwoForm.IsFloerChart.exists_hasStrictFDerivAt_forall_eq_zero_iff`). By the
implicit function theorem, the zeros in a small closed ball form a compact set, and those in the
open ball an open subset of `ℝⁿ`. The map `ξ ↦ Φ(·, ξ)` is continuous and injective, so it embeds
the compact set into `Z`. Solutions uniformly near `u` are small in `W^{1,p}`
(`TauCeti.SmoothTwoForm.IsFloerChart.exists_isOpen_forall_exists_eq_continuousValue`), so the image
of the open ball is a neighbourhood of `u`.

## Main definitions

* `TauCeti.SmoothTwoForm.HasSurjectiveFloerLinearization`: the linearized Floer operator is onto and
  Fredholm of index `n`.

## Main results

* `TauCeti.SmoothTwoForm.IsFloerChart.exists_openPartialHomeomorph`: the chart of `Z` at a regular
  solution.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 3.1 and Appendix A.3, on moduli spaces of regular
  solutions as manifolds.
* A. Floer, *Morse theory for Lagrangian intersections*, J. Differential Geom. **28** (1988),
  513–547, on the manifolds of trajectories.
-/

public section

noncomputable section

open Bundle Complex CovariantDerivative Filter Function MeasureTheory Metric Set Topology
  TauCeti.ConformalSobolev TauCeti.Floer
open scoped ENNReal Manifold

namespace TauCeti.SmoothTwoForm

attribute [local instance] InnerProductSpace.complexToReal

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M]

section Definition

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- **Regular solutions.** The map `u` has a surjective linearized Floer operator of index `n` if
there are a chart along `u` with uniform coefficients, a torsion-free connection and an exponent
`2 < p < ∞` such that the linearized Floer operator `W^{1,p}_0(U, F) → Lᵖ(U, F)` in this chart is
Fredholm of index `n` and onto. A solution `u` of the Floer equation with this property is *regular
of index `n`*; the definition constrains the linearization only, and does not imply that `u` solves
the Floer equation. -/
def HasSurjectiveFloerLinearization (σ : SmoothTwoForm I M) (U : Set (ℝ × ℝ)) (ρ : ℝ × ℝ → ℝ)
    (K : ℂ → M → ℂ →L[ℝ] ℝ) (J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x))
    (u : ℝ × ℝ → M) (n : ℕ) : Prop :=
  ∃ (Φ : ℝ × ℝ → F → M) (r : ℝ), IsFloerChart σ U ρ K J u Φ r ∧
    ∃ cov : CovariantDerivative I E (TangentSpace I : M → Type _), cov.IsTorsionFree ∧
      ∃ (p : ℝ≥0∞) (_ : Fact (1 ≤ p)), 2 < p ∧ p ≠ ∞ ∧
        let D := (jetOperator p (areaMeasure U ρ) (σ.floerFrameConformalJetCoeff cov ρ
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
              (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I) (fun z ↦ Φ z 0)
              fun z ↦ fiberChartFrame I Φ z 0)).comp
          (ConformalSobolev.W1p F U ρ p).subtypeL
        Surjective D ∧ D.IsFredholm ∧ D.index = n

end Definition

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {σ : SmoothTwoForm I M} {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {K : ℂ → M → ℂ →L[ℝ] ℝ}
  {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)} {u u' : ℝ × ℝ → M} {n : ℕ}

/-- The defining property of maps with surjective linearized Floer operator of index `n`. -/
theorem hasSurjectiveFloerLinearization_iff : HasSurjectiveFloerLinearization F σ U ρ K J u n ↔
  ∃ (Φ : ℝ × ℝ → F → M) (r : ℝ), IsFloerChart σ U ρ K J u Φ r ∧
    ∃ cov : CovariantDerivative I E (TangentSpace I : M → Type _), cov.IsTorsionFree ∧
      ∃ (p : ℝ≥0∞) (_ : Fact (1 ≤ p)), 2 < p ∧ p ≠ ∞ ∧
        let D := (jetOperator p (areaMeasure U ρ) (σ.floerFrameConformalJetCoeff cov ρ
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
              (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I) (fun z ↦ Φ z 0)
              fun z ↦ fiberChartFrame I Φ z 0)).comp
          (ConformalSobolev.W1p F U ρ p).subtypeL
        Surjective D ∧ D.IsFredholm ∧ D.index = n :=
  Iff.rfl

/-- Whether the linearized Floer operator along `u` is onto of index `n` depends only on the values
of `u` on `U`. -/
theorem HasSurjectiveFloerLinearization.congr
    (hu : HasSurjectiveFloerLinearization F σ U ρ K J u n) (h : EqOn u u' U) :
    HasSurjectiveFloerLinearization F σ U ρ K J u' n :=
  let ⟨Φ, r, hΦ, h'⟩ := hu
  ⟨Φ, r, hΦ.congr h, h'⟩

/-- **A chart embeds compact subsets of `W^{1,p}` into `C(U, M)`.** Let `2 < p < ∞`, and let `A` be
a compact subset of `W^{1,p}_0(U, F)` whose elements have continuous representatives `ξ` with values
in the ball of the chart. Then `x ↦ Φ(·, ξ)` is an embedding of `A` into every subset `Z` of
`C(U, M)` which contains these maps. -/
private theorem IsFloerChart.exists_isEmbedding_apply_continuousValue [T2Space M]
    (hρ : HasBoundedGeometry U ρ) {Φ : ℝ × ℝ → F → M} {r : ℝ} (hΦ : IsFloerChart σ U ρ K J u Φ r)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞) {A : Set (ConformalSobolev.W1p F U ρ p)}
    (hA : IsCompact A) (hAr : ∀ x ∈ A, ∀ z, ‖continuousValue p hρ x z‖ < r) {Z : Set C(U, M)}
    (hAZ : ∀ x ∈ A, ∀ g : C(U, M), (∀ z : U, g z = Φ z (continuousValue p hρ x z)) → g ∈ Z) :
    ∃ g : A → Z, IsEmbedding g ∧
      ∀ x, ∀ z : U, (g x : C(U, M)) z = Φ z (continuousValue p hρ x z) := by
  have : LocallyCompactSpace U := hρ.isWeight.isOpen.locallyCompactSpace
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  have hball (x : A) (z : ℝ × ℝ) : continuousValue p hρ x.val z ∈ ball (0 : F) r :=
    mem_ball_zero_iff.2 (hAr x x.property z)
  have hcont : Continuous fun q : A × U ↦ Φ q.2 (continuousValue p hρ q.1 q.2) := by
    refine hΦ.contMDiffOn.continuousOn.comp_continuous (f := fun q : A × U ↦
      ((q.2 : ℝ × ℝ), continuousValue p hρ q.1 q.2)) ?_ fun q ↦ ⟨q.2.property, hball q.1 _⟩
    exact continuous_subtypeVal.snd'.prodMk <|
      ((continuousValue p hρ).continuous.comp continuous_subtypeVal.fst').eval
        continuous_subtypeVal.snd'
  let g₀ : C(A, C(U, M)) := ContinuousMap.curry ⟨_, hcont⟩
  have hg₀ (x : A) : g₀ x ∈ Z := hAZ x x.property _ fun _ ↦ rfl
  have hinj : Injective fun x ↦ (⟨g₀ x, hg₀ x⟩ : Z) := fun x y hxy ↦ Subtype.ext <|
    eq_of_eqOn_continuousValue hρ hp hpt fun z hz ↦ hΦ.injOn z hz (hball x z) (hball y z)
      (DFunLike.congr_fun (congrArg Subtype.val hxy) ⟨z, hz⟩)
  exact ⟨_, ((g₀.continuous.subtype_mk hg₀).isClosedEmbedding hinj).isEmbedding, fun _ _ ↦ rfl⟩

/-- **Spaces of solutions are manifolds at regular solutions.** Let `σ` be a nondegenerate two-form
on a Hausdorff manifold `M`, and let `ρ` be a weight of bounded geometry on the open set `U` which
has a height function. Let `Φ` be a chart with uniform coefficients along a solution `u` of the
Floer equation, for data with `K` of class `C²` and `J` of class `C¹`, whose linearized operator
`W^{1,p}_0(U, F) → Lᵖ(U, F)`, for a torsion-free connection and `2 < p < ∞`, is onto and Fredholm of
index `n`.

Let `Z` be a subset of `C(U, M)` which contains the restriction `f` of `u`. Suppose that, for every
neighbourhood `D` of the diagonal of `M`, every point of `Z` near `f` is the restriction of a `C¹`
solution `v` with `(u z, v z) ∈ D` for all `z ∈ U`. Suppose also that `Z` contains the restrictions
of the `C¹` solutions `Φ(·, ξ)`, for the continuous representatives `ξ` with values in the ball of
the chart of elements of `W^{1,p}_0(U, F)`. Then a neighbourhood of `f` in `Z` is homeomorphic to an
open subset of `ℝⁿ`. -/
theorem IsFloerChart.exists_openPartialHomeomorph [T2Space M]
    (hρ : HasBoundedGeometry U ρ) {τ : ℝ × ℝ → ℝ} (hτ : IsHeight U ρ τ)
    (hu : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (σ.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hσ : σ.IsNondegenerate)
    (hK : ∀ z ∈ U, ∀ (x : M) (v : ℂ), ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2
      (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hJ : ∀ α, ContDiffOn ℝ 1 (almostComplexInChartAt I α J) (U ×ˢ (extChartAt I α).target))
    {Φ : ℝ × ℝ → F → M} {r : ℝ} (hΦ : IsFloerChart σ U ρ K J u Φ r)
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} (htor : cov.IsTorsionFree)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    (hD :
      let D := (jetOperator p (areaMeasure U ρ) (σ.floerFrameConformalJetCoeff cov ρ
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
            (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I) (fun z ↦ Φ z 0)
            fun z ↦ fiberChartFrame I Φ z 0)).comp (ConformalSobolev.W1p F U ρ p).subtypeL
      Surjective D ∧ D.IsFredholm ∧ D.index = n)
    {Z : Set C(U, M)} {f : C(U, M)} (hfZ : f ∈ Z) (hf : ∀ z, f z = u z)
    (hnear : ∀ D : Set (M × M), IsOpen D → (∀ y, (y, y) ∈ D) → ∀ᶠ g in 𝓝 f, g ∈ Z →
      ∃ v : ℝ × ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v U ∧
        (∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
          (σ.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z).toLinearMap) ∧
        (∀ z, g z = v z) ∧ ∀ z ∈ U, (u z, v z) ∈ D)
    (hmem : ∀ x : ConformalSobolev.W1p F U ρ p, (∀ z, ‖continuousValue p hρ x z‖ < r) →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (fun z ↦ Φ z (continuousValue p hρ x z)) U →
      (∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z (Φ z (continuousValue p hρ x z)))
        (σ.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I)
          (fun z ↦ Φ z (continuousValue p hρ x z)) z).toLinearMap) →
      ∀ g : C(U, M), (∀ z : U, g z = Φ z (continuousValue p hρ x z)) → g ∈ Z) :
    ∃ φ : OpenPartialHomeomorph Z (EuclideanSpace ℝ (Fin n)), ⟨f, hfZ⟩ ∈ φ.source := by
  have hU := hρ.isWeight.isOpen
  obtain ⟨S, hS0, hS, δ, hδ, hδr, hSiff⟩ :=
    hΦ.exists_hasStrictFDerivAt_forall_eq_zero_iff hρ hu hσ hK hJ htor hp hpt
  obtain ⟨r₀, hr₀, hsmall⟩ := Metric.eventually_nhds_iff.1
    (eventually_norm_continuousValue_lt (V := F) (p := p) hρ hδ)
  -- The zeros of `S` in a small closed ball are compact, those in the open ball are a manifold.
  obtain ⟨R, ⟨hcpt, e, he⟩, hR⟩ :=
    ((hS.eventually_isCompact_and_exists_isOpenEmbedding_levelSet hD.1 hD.2.1
      (((ContinuousLinearMap.finrank_ker_eq_iff_index_eq _) hD.1).2 hD.2.2)).and
        (Ioo_mem_nhdsGT hr₀)).exists
  have hlt {x : ConformalSobolev.W1p F U ρ p} (hx : ‖x‖ ≤ R) (z : ℝ × ℝ) :
      ‖continuousValue p hρ x z‖ < δ :=
    (BoundedContinuousFunction.norm_coe_le_norm _ z).trans_lt
      (hsmall (by simpa using hx.trans_lt hR.2))
  have hltr {x : ConformalSobolev.W1p F U ρ p} (hx : ‖x‖ ≤ R) (z : ℝ × ℝ) :=
    (hlt hx z).trans_le hδr
  obtain ⟨g, hg, hgΦ⟩ := hΦ.exists_isEmbedding_apply_continuousValue hρ hp hpt hcpt
    (fun x hx ↦ hltr (mem_closedBall_zero_iff.1 hx.1)) (Z := Z) fun x hx ↦
      have hxR := mem_closedBall_zero_iff.1 hx.1
      have h := (hSiff x (hlt hxR)).1 (hx.2.trans hS0)
      hmem x (hltr hxR) h.1 h.2
  -- Restrict to the open ball.
  have hsub : ball 0 R ∩ {x | S x = S 0} ⊆ closedBall 0 R ∩ {x | S x = S 0} :=
    inter_subset_inter_left _ ball_subset_closedBall
  let x₀ : ↥(ball 0 R ∩ {x | S x = S 0}) := ⟨0, mem_ball_self hR.1, rfl⟩
  have hx₀ : (g ∘ inclusion hsub) x₀ = ⟨f, hfZ⟩ := Subtype.ext <| ContinuousMap.ext fun z ↦ by
    rw [comp_apply, hgΦ]
    simp [x₀, hΦ.apply_zero z z.property, hf]
  have hrange : range (g ∘ inclusion hsub) ∈ 𝓝 (⟨f, hfZ⟩ : Z) := by
    obtain ⟨D, hDo, hdiag, hDx⟩ := hΦ.exists_isOpen_forall_exists_eq_continuousValue hρ hu hσ hK hJ
      hτ htor hp hpt ⟨hD.2.1.finite_ker, hD.2.1.isClosed_range⟩ (half_pos hR.1)
    filter_upwards [(continuous_subtypeVal.tendsto (⟨f, hfZ⟩ : Z)).eventually (hnear D hDo hdiag)]
      with h hh
    obtain ⟨v, hv, hvfl, hhv, hvD⟩ := hh h.property
    obtain ⟨x, hx, hxv⟩ := hDx hv hvfl hvD
    have hxR : ‖x‖ < R := hx.trans_lt (half_lt_self hR.1)
    have hvx : EqOn (fun z ↦ Φ z (continuousValue p hρ x z)) v U := fun z hz ↦ (hxv z hz).symm
    have hSx := (hSiff x (hlt hxR.le)).2 ⟨hv.congr hvx, fun z hz ↦
      σ.isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq _ _
        (hvx.eventuallyEq_of_mem (hU.mem_nhds hz)) (hvfl z hz)⟩
    exact ⟨⟨x, mem_ball_zero_iff.2 hxR, hSx.trans hS0.symm⟩, Subtype.ext <| ContinuousMap.ext
      fun z ↦ (hgΦ _ z).trans ((hvx z.property).trans (hhv z).symm)⟩
  have : Nonempty ↥(ball 0 R ∩ {x | S x = S 0}) := ⟨x₀⟩
  have he' := (EuclideanSpace.equiv (Fin n) ℝ).symm.toHomeomorph.isOpenEmbedding.comp he
  obtain ⟨φ, hφ, -⟩ := (hg.comp (.inclusion hsub)).exists_openPartialHomeomorph_apply_mem_source
    (x := x₀) (by rwa [hx₀]) (he'.toOpenPartialHomeomorph _) (mem_univ _)
  exact ⟨φ, by rwa [hx₀] at hφ⟩

end TauCeti.SmoothTwoForm
