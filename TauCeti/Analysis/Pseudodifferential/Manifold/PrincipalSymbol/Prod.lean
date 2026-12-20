/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.ExternalProduct
public import TauCeti.Analysis.Pseudodifferential.Manifold.PrincipalSymbol
public import TauCeti.Geometry.Manifold.Instances.EuclideanProd
import TauCeti.Analysis.Pseudodifferential.Manifold.PrincipalSymbol.Continuous
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# Homogeneous symbols lifted from a factor to a product, cut off near an axis

Let `M₁` and `M₂` be manifolds modelled on `ℝⁿ¹` and `ℝⁿ²`, and chart `M₁ × M₂` on `ℝⁿ¹⁺ⁿ²` by
products of charts (`TauCeti.prodEuclideanChartedSpace`), as the theory of pseudodifferential
operators between bundles over a manifold modelled on a Euclidean space requires. A covector `ζ`
at `(x, y)` has the components `ξ = ζ ∘ dι₁` on `T_xM₁` and `η = ζ ∘ dι₂` on `T_yM₂`, for the
inclusions `ι₁ = (·, y)` and `ι₂ = (x, ·)` of the factors (`TauCeti.prodCotangentFst`,
`TauCeti.prodCotangentSnd`), and `ζ = 0` exactly when `ξ = 0` and `η = 0`
(`TauCeti.prodCotangentFst_eq_zero_and_prodCotangentSnd_eq_zero_iff`).
The components are natural under products of diffeomorphisms
(`Diffeomorph.prodCongrProdEuclidean`): pulling `ζ` back along `(h₁, h₂)` pulls back `ξ` along
`h₁` and `η` along `h₂` (`TauCeti.prodCotangentFst_comp_mfderiv_prodCongrProdEuclidean`,
`TauCeti.prodCotangentSnd_comp_mfderiv_prodCongrProdEuclidean`).

A smooth positively homogeneous function `s(x, ξ)` of degree `m` on the cotangent bundle of `M₁`
(`TauCeti.homogeneousCotangentSymbols`), such as the principal symbol of an operator on `M₁`, lifts
to `((x, y), ζ) ↦ s(x, ξ)` on the cotangent bundle of `M₁ × M₂`. The lift need not be smooth
along the covectors with `ξ = 0` and `η ≠ 0`, where `s` is evaluated at its zero covector. The
remedy, as for the external product of two homogeneous symbols on Euclidean spaces
(`TauCeti.HomogeneousSymbol.externalProduct`), is a conic cutoff. Fix smooth positively
homogeneous functions `q₁` on `T*M₁` and `q₂` on `T*M₂` of a common degree `k > 0`, positive at
nonzero covectors, such as the squared norms `|ξ|²` and `|η|²` of Riemannian metrics, and a conic
cutoff `χ` (`TauCeti.ConicCutoff`), vanishing on `t ≤ 1/4` and equal to `1` on `t ≥ 1/2`. The
**cut-off lift**

`((x, y), ζ) ↦ χ(q₁(x, ξ) / (q₁(x, ξ) + q₂(y, η))) s(x, ξ)`

(`TauCeti.conicCutoffFstCotangentSymbol`) is a smooth positively homogeneous function of degree
`m` on the cotangent bundle of `M₁ × M₂`
(`TauCeti.conicCutoffFstCotangentSymbol_mem_homogeneousCotangentSymbols`): the cutoff is `0` near
the nonzero covectors with `ξ = 0`, and smooth at the other nonzero covectors. It agrees with the
lift of `s` on the cone `q₂(y, η) ≤ q₁(x, ξ)` minus the zero covector
(`TauCeti.conicCutoffFstCotangentSymbol_of_le`). The same holds for a
function on `T*M₂` lifted with the cutoff `χ(q₂ / (q₁ + q₂))`
(`TauCeti.conicCutoffSndCotangentSymbol`,
`TauCeti.conicCutoffSndCotangentSymbol_mem_homogeneousCotangentSymbols`,
`TauCeti.conicCutoffSndCotangentSymbol_of_le`). Since `q₁ / (q₁ + q₂) + q₂ / (q₁ + q₂) = 1`, at
every nonzero covector one of the two cutoffs is `1`. These are the manifold counterparts of the
cutoffs `TauCeti.HomogeneousSymbol.conicCutoffFst` and `TauCeti.HomogeneousSymbol.conicCutoffSnd`
of homogeneous symbols on Euclidean spaces, which use `q₁ = ‖ξ‖²` and `q₂ = ‖η‖²`.

## Smoothness in a covering family of charts

Membership in `TauCeti.homogeneousCotangentSymbols` asks for smoothness of the reading
`(z, η) ↦ s(e⁻¹ z, ⟪η, ·⟫ ∘ de)` in every chart `e` of the maximal atlas
(`TauCeti.chartCotangentSymbol`). In two charts `e`, `e'` the readings differ by the change of
variables `(z, η) ↦ (τ z, (dτ_z⁻¹)† η)` for the transition `τ = e' ∘ e⁻¹`
(`TauCeti.chartCotangentSymbol_eq_chartCotangentSymbol_trans`), which is smooth. So it suffices to
check smoothness in one chart around each point
(`TauCeti.mem_homogeneousCotangentSymbols_of_forall_exists`); for the cut-off lifts these are the
product charts, in which `ξ` and `η` are read as the two blocks of the frequency
(`TauCeti.prodCotangentFst_innerSL_comp_mvfderiv`,
`TauCeti.prodCotangentSnd_innerSL_comp_mvfderiv`).
A homogeneous function of positive degree is moreover continuous up to the zero covector in every
chart (`TauCeti.continuousOn_chartCotangentSymbol_of_pos`), which makes the cutoff vanish near the
nonzero covectors with `ξ = 0`.

## Continuity of the uncut lifts

For `s` of positive degree the lift `((x, y), ζ) ↦ s(x, ξ)` itself
(`TauCeti.liftFstCotangentSymbol`), extended by the value `s(x, 0) = 0` along the covectors with
`ξ = 0`, is continuous on the whole cotangent bundle of `M₁ × M₂`
(`TauCeti.continuousOn_chartCotangentSymbol_liftFstCotangentSymbol`), though it need not be smooth
along the covectors with `ξ = 0`: in a product chart it reads as `s` on the first blocks of the
point and the frequency, which is continuous up to the zero covector, and continuity in one chart
around each point gives continuity in every chart
(`TauCeti.continuousOn_chartCotangentSymbol_of_forall_exists`). The cut-off lift is the lift
multiplied by its cutoff (`TauCeti.conicCutoffFstCotangentSymbol_eq_mul`). Straight lines
from the uncut lifts to the cut-off lifts are therefore continuous homotopies of homogeneous
functions, which is the regularity under which the index of an elliptic operator is invariant
along a homotopy of principal symbols
(`TauCeti.index_sectionChartSobolevExtension_eq_of_continuous_homotopy`). The same holds for the
second factor (`TauCeti.liftSndCotangentSymbol`,
`TauCeti.continuousOn_chartCotangentSymbol_liftSndCotangentSymbol`).

## Main definitions

* `TauCeti.prodCotangentFst`, `TauCeti.prodCotangentSnd`: the components of a covector of
  `M₁ × M₂` on the two factors.
* `TauCeti.liftFstCotangentSymbol s`, `TauCeti.liftSndCotangentSymbol s`: the lifts of a function
  on the cotangent bundle of a factor.
* `TauCeti.conicCutoffFstCotangentSymbol χ q₁ q₂ s`,
  `TauCeti.conicCutoffSndCotangentSymbol χ q₁ q₂ s`:
  the cut-off lifts of a function on the cotangent bundle of a factor.

## Main results

* `TauCeti.prodCotangentFst_innerSL_comp_mvfderiv`,
  `TauCeti.prodCotangentSnd_innerSL_comp_mvfderiv`: the components of a covector read in a product
  chart `e₁.prodEuclidean e₂` are the blocks of its frequency; equivalently, the blocks of the
  frequency of a covector in a product chart are the frequencies of its components
  (`TauCeti.fst_finAddEquivProd_toDual_symm_comp_inverse_mvfderiv`,
  `TauCeti.snd_finAddEquivProd_toDual_symm_comp_inverse_mvfderiv`).
* `TauCeti.prodCotangentFst_comp_mfderiv_prodCongrProdEuclidean`,
  `TauCeti.prodCotangentSnd_comp_mfderiv_prodCongrProdEuclidean`: the components of a covector
  pulled back along a product of diffeomorphisms are the pullbacks of its components.
* `TauCeti.conicCutoffFstCotangentSymbol_mem_homogeneousCotangentSymbols`,
  `TauCeti.conicCutoffSndCotangentSymbol_mem_homogeneousCotangentSymbols`: the cut-off lifts are
  smooth positively homogeneous functions on the cotangent bundle of `M₁ × M₂`.
* `TauCeti.continuousOn_chartCotangentSymbol_liftFstCotangentSymbol`,
  `TauCeti.continuousOn_chartCotangentSymbol_liftSndCotangentSymbol`: the lifts of smooth
  homogeneous functions of positive degree are continuous on the cotangent bundle of `M₁ × M₂`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §2 (the external product of symbols) and §9 (the external product of elliptic operators).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1 (principal
  symbols as functions on the cotangent bundle).
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti

/-! ### Readings of the factors' functions in charts -/

section Chart

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]

/-- The reading in a chart of a real-valued smooth positively homogeneous function `q` of positive
degree, positive at the nonzero covectors: it is continuous on the chart target times all
frequencies, smooth at the nonzero frequencies, nonnegative, and positive exactly at the nonzero
frequencies. -/
private theorem chartCotangentSymbol_re_facts {k : ℝ} (hk : 0 < k)
    {q : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℝ}
    (hq : (fun x ξ ↦ (q x ξ : ℂ)) ∈ homogeneousCotangentSymbols n M k)
    (hqpos : ∀ x ξ, ξ ≠ 0 → 0 < q x ξ) {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {r : CoordinateSpace n × CoordinateSpace n}
    (hr : r.1 ∈ e.target) :
    ContinuousAt (fun r ↦ (chartCotangentSymbol (fun x ξ ↦ (q x ξ : ℂ)) e r).re) r ∧
      (r.2 ≠ 0 → ContDiffAt ℝ ∞ (fun r ↦ (chartCotangentSymbol (fun x ξ ↦ (q x ξ : ℂ)) e r).re) r) ∧
      0 ≤ (chartCotangentSymbol (fun x ξ ↦ (q x ξ : ℂ)) e r).re ∧
      (0 < (chartCotangentSymbol (fun x ξ ↦ (q x ξ : ℂ)) e r).re ↔ r.2 ≠ 0) := by
  have h0 := (mem_homogeneousCotangentSymbols_iff.1 hq).1
  have he₁ : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) he
  have hval : (chartCotangentSymbol (fun x ξ ↦ (q x ξ : ℂ)) e r).re =
      q (e.symm r.1) ((innerSL ℝ r.2).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e (e.symm r.1))) := by
    simp [chartCotangentSymbol_apply]
  have hiff := innerSL_comp_mvfderiv_eq_zero_iff he₁ (e.map_target hr) (η := r.2)
  refine ⟨Complex.continuous_re.continuousAt.comp ((continuousOn_chartCotangentSymbol_of_pos hk hq
    he).continuousAt ((e.open_target.prod isOpen_univ).mem_nhds ⟨hr, mem_univ _⟩)),
    fun hr2 ↦ Complex.reCLM.contDiff.contDiffAt.comp r (((mem_homogeneousCotangentSymbols_iff.1
      hq).2.2 e he).contDiffAt ((e.open_target.prod isOpen_ne).mem_nhds ⟨hr, hr2⟩)), ?_, ?_⟩
  · rw [hval]
    rcases eq_or_ne r.2 0 with h | h
    · simpa [h] using (Complex.ofReal_eq_zero.1 (h0 (e.symm r.1))).ge
    · exact (hqpos _ _ (hiff.not.2 h)).le
  · rw [hval]
    refine ⟨fun h hr2 ↦ ?_, fun hr2 ↦ hqpos _ _ (hiff.not.2 hr2)⟩
    rw [hr2, map_zero, ContinuousLinearMap.zero_comp,
      Complex.ofReal_eq_zero.1 (h0 (e.symm r.1))] at h
    exact lt_irrefl _ h

/-- **The cutoff `χ(Q / (Q + Q')) S` read in charts is smooth.** Let `Q`, `Q'` and `S` be the
readings in charts `c`, `c'` of the maximal atlases of `M`, `M'` of real-valued homogeneous
functions `q`, `q'` of degree `k > 0`, positive at nonzero covectors, and of a smooth homogeneous
function `s` on the cotangent bundle of `M`. For smooth maps `π`, `π'` into the chart coordinates
of `M` and `M'`, the function `v ↦ χ(Q(π v) / (Q(π v) + Q'(π' v))) S(π v)` is smooth at every `w`
over the chart targets where one of the frequencies `(π w).2`, `(π' w).2` is nonzero. -/
private theorem contDiffAt_conicCutoff_mul_chartCotangentSymbol (χ : ConicCutoff) {k m : ℝ}
    (hk : 0 < k) {n' : ℕ} {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (CoordinateSpace n') M']
    {q : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℝ}
    {q' : (y : M') → (TangentSpace 𝓘(ℝ, CoordinateSpace n') y →L[ℝ] ℝ) → ℝ}
    (hq : (fun x ξ ↦ (q x ξ : ℂ)) ∈ homogeneousCotangentSymbols n M k)
    (hq' : (fun y η ↦ (q' y η : ℂ)) ∈ homogeneousCotangentSymbols n' M' k)
    (hqpos : ∀ x ξ, ξ ≠ 0 → 0 < q x ξ) (hq'pos : ∀ y η, η ≠ 0 → 0 < q' y η)
    {s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℂ}
    (hs : s ∈ homogeneousCotangentSymbols n M m) {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {c' : OpenPartialHomeomorph M' (CoordinateSpace n')}
    (hc' : c' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ M')
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {π : X → CoordinateSpace n × CoordinateSpace n}
    {π' : X → CoordinateSpace n' × CoordinateSpace n'} (hπ : ContDiff ℝ ∞ π)
    (hπ' : ContDiff ℝ ∞ π') {w : X} (hw : (π w).1 ∈ c.target) (hw' : (π' w).1 ∈ c'.target)
    (hne : (π w).2 ≠ 0 ∨ (π' w).2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun v ↦
      (χ ((chartCotangentSymbol (fun x ξ ↦ (q x ξ : ℂ)) c (π v)).re /
        ((chartCotangentSymbol (fun x ξ ↦ (q x ξ : ℂ)) c (π v)).re +
          (chartCotangentSymbol (fun y η ↦ (q' y η : ℂ)) c' (π' v)).re)) : ℂ) *
        chartCotangentSymbol s c (π v)) w := by
  obtain ⟨hA, hAsm, hA0, hApos⟩ := chartCotangentSymbol_re_facts hk hq hqpos hc hw
  obtain ⟨hB, hBsm, hB0, hBpos⟩ := chartCotangentSymbol_re_facts hk hq' hq'pos hc' hw'
  simp_rw [← Complex.real_smul]
  refine χ.contDiffAt_smul_div_add (c := chartCotangentSymbol s c ∘ π)
    (hA.comp hπ.continuous.continuousAt) (hB.comp hπ'.continuous.continuousAt) hA0 hB0 ?_
    (fun h ↦ ?_) (fun ha hb ↦
      ⟨(hAsm (hApos.1 ha)).comp w hπ.contDiffAt, (hBsm (hBpos.1 hb)).comp w hπ'.contDiffAt⟩)
  · rcases hne with h | h
    · exact add_pos_of_pos_of_nonneg (hApos.2 h) hB0
    · exact add_pos_of_nonneg_of_pos hA0 (hBpos.2 h)
  · exact (((mem_homogeneousCotangentSymbols_iff.1 hs).2.2 c hc).contDiffAt
      ((c.open_target.prod isOpen_ne).mem_nhds ⟨hw, hApos.1 h⟩)).comp w hπ.contDiffAt

end Chart

/-! ### Covectors of a product -/

section Prod

variable {n₁ n₂ : ℕ} {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace (CoordinateSpace n₁) M₁]
  [TopologicalSpace M₂] [ChartedSpace (CoordinateSpace n₂) M₂]

attribute [local instance] prodEuclideanChartedSpace

/-- The **component on the first factor** of a covector `ζ` of `M₁ × M₂` at `p`: its restriction
`ζ ∘ dι₁` to the tangent vectors of `M₁`, along the inclusion `ι₁ = (·, p.2)`. -/
def prodCotangentFst (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    TangentSpace 𝓘(ℝ, CoordinateSpace n₁) p.1 →L[ℝ] ℝ :=
  ζ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₁) 𝓘(ℝ, CoordinateSpace (n₁ + n₂))
    (fun y : M₁ ↦ (y, p.2)) p.1)

/-- The **component on the second factor** of a covector `ζ` of `M₁ × M₂` at `p`: its
restriction `ζ ∘ dι₂` to the tangent vectors of `M₂`, along the inclusion `ι₂ = (p.1, ·)`. -/
def prodCotangentSnd (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    TangentSpace 𝓘(ℝ, CoordinateSpace n₂) p.2 →L[ℝ] ℝ :=
  ζ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₂) 𝓘(ℝ, CoordinateSpace (n₁ + n₂))
    (fun y : M₂ ↦ (p.1, y)) p.2)

theorem prodCotangentFst_apply (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    prodCotangentFst p ζ = ζ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₁)
      𝓘(ℝ, CoordinateSpace (n₁ + n₂)) (fun y : M₁ ↦ (y, p.2)) p.1) :=
  (rfl)

theorem prodCotangentSnd_apply (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    prodCotangentSnd p ζ = ζ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₂)
      𝓘(ℝ, CoordinateSpace (n₁ + n₂)) (fun y : M₂ ↦ (p.1, y)) p.2) :=
  (rfl)

@[simp]
theorem prodCotangentFst_zero (p : M₁ × M₂) : prodCotangentFst (n₁ := n₁) (n₂ := n₂) p 0 = 0 :=
  ContinuousLinearMap.zero_comp _

@[simp]
theorem prodCotangentSnd_zero (p : M₁ × M₂) : prodCotangentSnd (n₁ := n₁) (n₂ := n₂) p 0 = 0 :=
  ContinuousLinearMap.zero_comp _

@[simp]
theorem prodCotangentFst_smul (p : M₁ × M₂) (t : ℝ)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    prodCotangentFst p (t • ζ) = t • prodCotangentFst p ζ :=
  ContinuousLinearMap.smul_comp _ _ _

@[simp]
theorem prodCotangentSnd_smul (p : M₁ × M₂) (t : ℝ)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    prodCotangentSnd p (t • ζ) = t • prodCotangentSnd p ζ :=
  ContinuousLinearMap.smul_comp _ _ _

section Diffeomorph

variable {M₁' M₂' : Type*} [TopologicalSpace M₁'] [ChartedSpace (CoordinateSpace n₁) M₁']
  [TopologicalSpace M₂'] [ChartedSpace (CoordinateSpace n₂) M₂']
  (h₁ : M₁ ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n₁), 𝓘(ℝ, CoordinateSpace n₁)⟯ M₁')
  (h₂ : M₂ ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n₂), 𝓘(ℝ, CoordinateSpace n₂)⟯ M₂')

/-- **The first component of a pulled-back covector.** Pull a covector `ζ` at `(h₁ x, h₂ y)` back
along the product `(h₁, h₂)` of diffeomorphisms. Its component on the first factor is the pullback
`ξ ∘ dh₁` of the component `ξ` of `ζ` on the first factor. -/
theorem prodCotangentFst_comp_mfderiv_prodCongrProdEuclidean (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) (h₁.prodCongrProdEuclidean h₂ p) →L[ℝ] ℝ) :
    prodCotangentFst p (ζ.comp (mfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂))
        𝓘(ℝ, CoordinateSpace (n₁ + n₂)) (h₁.prodCongrProdEuclidean h₂) p)) =
      (prodCotangentFst (h₁.prodCongrProdEuclidean h₂ p) ζ).comp
        (mfderiv 𝓘(ℝ, CoordinateSpace n₁) 𝓘(ℝ, CoordinateSpace n₁) h₁ p.1) := by
  simp only [prodCotangentFst_apply, ContinuousLinearMap.comp_assoc]
  exact congrArg ζ.comp
    (Diffeomorph.mfderiv_prodCongrProdEuclidean_comp_mfderiv_prodMk_left h₁ h₂ (by simp) p)

/-- **The second component of a pulled-back covector.** Pull a covector `ζ` at `(h₁ x, h₂ y)` back
along the product `(h₁, h₂)` of diffeomorphisms. Its component on the second factor is the
pullback `η ∘ dh₂` of the component `η` of `ζ` on the second factor. -/
theorem prodCotangentSnd_comp_mfderiv_prodCongrProdEuclidean (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) (h₁.prodCongrProdEuclidean h₂ p) →L[ℝ] ℝ) :
    prodCotangentSnd p (ζ.comp (mfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂))
        𝓘(ℝ, CoordinateSpace (n₁ + n₂)) (h₁.prodCongrProdEuclidean h₂) p)) =
      (prodCotangentSnd (h₁.prodCongrProdEuclidean h₂ p) ζ).comp
        (mfderiv 𝓘(ℝ, CoordinateSpace n₂) 𝓘(ℝ, CoordinateSpace n₂) h₂ p.2) := by
  simp only [prodCotangentSnd_apply, ContinuousLinearMap.comp_assoc]
  exact congrArg ζ.comp
    (Diffeomorph.mfderiv_prodCongrProdEuclidean_comp_mfderiv_prodMk_right h₁ h₂ (by simp) p)

end Diffeomorph

/-- For positively homogeneous `q`, `q'` of a common degree `k` on the cotangent bundles of two
manifolds, the ratio `q / (q + q')` is homogeneous of degree `0`: scaling both covectors by `c > 0`
does not change `q(x, ξ) / (q(x, ξ) + q'(y, η))`. -/
theorem div_add_apply_smul_of_mem_homogeneousCotangentSymbols {n n' : ℕ} {N N' : Type*}
    [TopologicalSpace N] [ChartedSpace (CoordinateSpace n) N] [TopologicalSpace N']
    [ChartedSpace (CoordinateSpace n') N'] {k : ℝ}
    {q : (x : N) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℝ}
    {q' : (y : N') → (TangentSpace 𝓘(ℝ, CoordinateSpace n') y →L[ℝ] ℝ) → ℝ}
    (hq : (fun x ξ ↦ (q x ξ : ℂ)) ∈ homogeneousCotangentSymbols n N k)
    (hq' : (fun y η ↦ (q' y η : ℂ)) ∈ homogeneousCotangentSymbols n' N' k)
    {c : ℝ} (hc : 0 < c) (x : N) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (y : N')
    (η : TangentSpace 𝓘(ℝ, CoordinateSpace n') y →L[ℝ] ℝ) :
    q x (c • ξ) / (q x (c • ξ) + q' y (c • η)) = q x ξ / (q x ξ + q' y η) := by
  rw [apply_smul_of_mem_homogeneousCotangentSymbols hq _ _ hc,
    apply_smul_of_mem_homogeneousCotangentSymbols hq' _ _ hc, ← mul_add,
    mul_div_mul_left _ _ (Real.rpow_pos_of_pos hc k).ne']

/-! ### The lifts -/

/-- The **lift** of a function `s` on the cotangent bundle of the first factor `M₁` to the
cotangent bundle of `M₁ × M₂`: at a covector `ζ` with component `ξ` on `M₁`, it is `s(x, ξ)`.
For a smooth homogeneous `s` of positive degree it is continuous
(`TauCeti.continuousOn_chartCotangentSymbol_liftFstCotangentSymbol`), but it need not be smooth
along the nonzero covectors with `ξ = 0`. -/
def liftFstCotangentSymbol
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℂ) (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) : ℂ :=
  s p.1 (prodCotangentFst p ζ)

/-- The **lift** of a function `s` on the cotangent bundle of the second factor `M₂` to the
cotangent bundle of `M₁ × M₂`: at a covector `ζ` with component `η` on `M₂`, it is `s(y, η)`.
For a smooth homogeneous `s` of positive degree it is continuous
(`TauCeti.continuousOn_chartCotangentSymbol_liftSndCotangentSymbol`), but it need not be smooth
along the nonzero covectors with `η = 0`. -/
def liftSndCotangentSymbol
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℂ) (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) : ℂ :=
  s p.2 (prodCotangentSnd p ζ)

@[simp]
theorem liftFstCotangentSymbol_apply
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℂ) (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    liftFstCotangentSymbol s p ζ = s p.1 (prodCotangentFst p ζ) :=
  (rfl)

@[simp]
theorem liftSndCotangentSymbol_apply
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℂ) (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    liftSndCotangentSymbol s p ζ = s p.2 (prodCotangentSnd p ζ) :=
  (rfl)

/-! ### The cut-off lifts -/

variable (χ : ConicCutoff) (q₁ : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℝ)
  (q₂ : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℝ)

/-- The **cut-off lift** of a function `s` on the cotangent bundle of the first factor `M₁` to the
cotangent bundle of `M₁ × M₂`: at a covector `ζ` with components `ξ` on `M₁` and `η` on `M₂`, it is
`χ(q₁(x, ξ) / (q₁(x, ξ) + q₂(y, η))) s(x, ξ)`. For homogeneous `q₁`, `q₂` of a common positive
degree, positive at nonzero covectors, the cutoff vanishes near the nonzero covectors with `ξ = 0`,
where the lift `s(x, ξ)` of `s` need not be smooth, and it is `1` where `q₁(x, ξ) > 0` and
`q₂(y, η) ≤ q₁(x, ξ)`. At the zero covector the ratio is `0 / 0 = 0`, so the cutoff is `0`. -/
def conicCutoffFstCotangentSymbol
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℂ) (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) : ℂ :=
  (χ (q₁ p.1 (prodCotangentFst p ζ) /
    (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) : ℂ) *
    s p.1 (prodCotangentFst p ζ)

/-- The **cut-off lift** of a function `s` on the cotangent bundle of the second factor `M₂` to
the cotangent bundle of `M₁ × M₂`: at a covector `ζ` with components `ξ` on `M₁` and `η` on `M₂`,
it is `χ(q₂(y, η) / (q₁(x, ξ) + q₂(y, η))) s(y, η)`. For homogeneous `q₁`, `q₂` of a common positive
degree, positive at nonzero covectors, the cutoff vanishes near the nonzero covectors with `η = 0`,
and it is `1` where `q₂(y, η) > 0` and `q₁(x, ξ) ≤ q₂(y, η)`. At the zero covector the ratio is
`0 / 0 = 0`, so the cutoff is `0`. -/
def conicCutoffSndCotangentSymbol
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℂ) (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) : ℂ :=
  (χ (q₂ p.2 (prodCotangentSnd p ζ) /
    (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) : ℂ) *
    s p.2 (prodCotangentSnd p ζ)

theorem conicCutoffFstCotangentSymbol_apply
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℂ) (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    conicCutoffFstCotangentSymbol χ q₁ q₂ s p ζ =
      (χ (q₁ p.1 (prodCotangentFst p ζ) /
        (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) : ℂ) *
        s p.1 (prodCotangentFst p ζ) :=
  (rfl)

theorem conicCutoffSndCotangentSymbol_apply
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℂ) (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    conicCutoffSndCotangentSymbol χ q₁ q₂ s p ζ =
      (χ (q₂ p.2 (prodCotangentSnd p ζ) /
        (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) : ℂ) *
        s p.2 (prodCotangentSnd p ζ) :=
  (rfl)

/-- The cut-off lift from the first factor is the lift multiplied by the cutoff
`χ(q₁(x, ξ) / (q₁(x, ξ) + q₂(y, η)))`. -/
theorem conicCutoffFstCotangentSymbol_eq_mul
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℂ) (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    conicCutoffFstCotangentSymbol χ q₁ q₂ s p ζ =
      (χ (q₁ p.1 (prodCotangentFst p ζ) /
        (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) : ℂ) *
        liftFstCotangentSymbol s p ζ :=
  (rfl)

/-- The cut-off lift from the second factor is the lift multiplied by the cutoff
`χ(q₂(y, η) / (q₁(x, ξ) + q₂(y, η)))`. -/
theorem conicCutoffSndCotangentSymbol_eq_mul
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℂ) (p : M₁ × M₂)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    conicCutoffSndCotangentSymbol χ q₁ q₂ s p ζ =
      (χ (q₂ p.2 (prodCotangentSnd p ζ) /
        (q₁ p.1 (prodCotangentFst p ζ) + q₂ p.2 (prodCotangentSnd p ζ))) : ℂ) *
        liftSndCotangentSymbol s p ζ :=
  (rfl)

/-- On the cone `0 ≤ q₂(y, η) ≤ q₁(x, ξ)` with `q₁(x, ξ) > 0`, the cut-off lift of `s` from the
first factor is `s(x, ξ)`. -/
theorem conicCutoffFstCotangentSymbol_of_le
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℂ) {p : M₁ × M₂}
    {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ}
    (hpos : 0 < q₁ p.1 (prodCotangentFst p ζ)) (hnonneg : 0 ≤ q₂ p.2 (prodCotangentSnd p ζ))
    (hle : q₂ p.2 (prodCotangentSnd p ζ) ≤ q₁ p.1 (prodCotangentFst p ζ)) :
    conicCutoffFstCotangentSymbol χ q₁ q₂ s p ζ = s p.1 (prodCotangentFst p ζ) := by
  rw [conicCutoffFstCotangentSymbol_apply, χ.apply_eq_one_of_one_div_two_le, Complex.ofReal_one,
    one_mul]
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- On the cone `0 ≤ q₁(x, ξ) ≤ q₂(y, η)` with `q₂(y, η) > 0`, the cut-off lift of `s` from the
second factor is `s(y, η)`. -/
theorem conicCutoffSndCotangentSymbol_of_le
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℂ) {p : M₁ × M₂}
    {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ}
    (hpos : 0 < q₂ p.2 (prodCotangentSnd p ζ)) (hnonneg : 0 ≤ q₁ p.1 (prodCotangentFst p ζ))
    (hle : q₁ p.1 (prodCotangentFst p ζ) ≤ q₂ p.2 (prodCotangentSnd p ζ)) :
    conicCutoffSndCotangentSymbol χ q₁ q₂ s p ζ = s p.2 (prodCotangentSnd p ζ) := by
  rw [conicCutoffSndCotangentSymbol_apply, χ.apply_eq_one_of_one_div_two_le, Complex.ofReal_one,
    one_mul]
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- **The first component of a covector read in a product chart.** In the product chart
`c = e₁.prodEuclidean e₂` of charts `e₁` of `M₁` and `e₂` of `M₂`, the covector `⟪ζ, ·⟫ ∘ dc` at a
point `x` of its source has the first component `⟪ζ₁, ·⟫ ∘ de₁`, where `ζ₁` is the first block of
`ζ`. -/
theorem prodCotangentFst_innerSL_comp_mvfderiv [IsManifold 𝓘(ℝ, CoordinateSpace n₁) 1 M₁]
    [IsManifold 𝓘(ℝ, CoordinateSpace n₂) 1 M₂] {e₁ : OpenPartialHomeomorph M₁ (CoordinateSpace n₁)}
    {e₂ : OpenPartialHomeomorph M₂ (CoordinateSpace n₂)}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n₁) 1 M₁)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n₂) 1 M₂) {x : M₁ × M₂}
    (hx : x ∈ (e₁.prodEuclidean e₂).source) (ζ : CoordinateSpace (n₁ + n₂)) :
    prodCotangentFst x ((innerSL ℝ ζ).comp
      (mvfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) (e₁.prodEuclidean e₂) x)) =
      (innerSL ℝ (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) ζ).1).comp
        (mvfderiv 𝓘(ℝ, CoordinateSpace n₁) e₁ x.1) := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n₁) (m := n₂) (M := M₁) (N := M₂) 1
  obtain ⟨x₁, x₂⟩ := x
  set F := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n₁) (m := n₂)
  have hx' : x₁ ∈ e₁.source ∧ x₂ ∈ e₂.source := by simpa using hx
  -- Along the first factor the product chart is `y ↦ F⁻¹ (e₁ y, e₂ x₂)`, so its derivative there
  -- is `w ↦ F⁻¹ (w, 0)` after `de₁`.
  have hG : HasFDerivAt (fun z ↦ F.symm (z, e₂ x₂))
      ((F.symm : CoordinateSpace n₁ × CoordinateSpace n₂ →L[ℝ] CoordinateSpace (n₁ + n₂)).comp
        ((ContinuousLinearMap.id ℝ _).prod 0)) (e₁ x₁) :=
    F.symm.hasFDerivAt.comp _ ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _))
  ext v
  simp only [prodCotangentFst, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rw [mvfderiv_mfderiv_apply_of_eqOn (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he₁ he₂)
    he₁ hx'.1 hx
    ((contMDiff_prodMk_left_prodEuclideanChartedSpace (r := 1) x₂).mdifferentiable
      one_ne_zero x₁) hG fun y _ ↦ by simp [F]]
  exact EuclideanSpace.inner_finAddEquivProd_symm_mk_zero ζ _

/-- **The second component of a covector read in a product chart.** In the product chart
`c = e₁.prodEuclidean e₂` of charts `e₁` of `M₁` and `e₂` of `M₂`, the covector `⟪ζ, ·⟫ ∘ dc` at a
point `x` of its source has the second component `⟪ζ₂, ·⟫ ∘ de₂`, where `ζ₂` is the second block
of `ζ`. -/
theorem prodCotangentSnd_innerSL_comp_mvfderiv [IsManifold 𝓘(ℝ, CoordinateSpace n₁) 1 M₁]
    [IsManifold 𝓘(ℝ, CoordinateSpace n₂) 1 M₂] {e₁ : OpenPartialHomeomorph M₁ (CoordinateSpace n₁)}
    {e₂ : OpenPartialHomeomorph M₂ (CoordinateSpace n₂)}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n₁) 1 M₁)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n₂) 1 M₂) {x : M₁ × M₂}
    (hx : x ∈ (e₁.prodEuclidean e₂).source) (ζ : CoordinateSpace (n₁ + n₂)) :
    prodCotangentSnd x ((innerSL ℝ ζ).comp
      (mvfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) (e₁.prodEuclidean e₂) x)) =
      (innerSL ℝ (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) ζ).2).comp
        (mvfderiv 𝓘(ℝ, CoordinateSpace n₂) e₂ x.2) := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n₁) (m := n₂) (M := M₁) (N := M₂) 1
  obtain ⟨x₁, x₂⟩ := x
  set F := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n₁) (m := n₂)
  have hx' : x₁ ∈ e₁.source ∧ x₂ ∈ e₂.source := by simpa using hx
  -- Along the second factor the product chart is `y ↦ F⁻¹ (e₁ x₁, e₂ y)`, so its derivative there
  -- is `w ↦ F⁻¹ (0, w)` after `de₂`.
  have hG : HasFDerivAt (fun z ↦ F.symm (e₁ x₁, z))
      ((F.symm : CoordinateSpace n₁ × CoordinateSpace n₂ →L[ℝ] CoordinateSpace (n₁ + n₂)).comp
        ((0 : _ →L[ℝ] CoordinateSpace n₁).prod (ContinuousLinearMap.id ℝ _))) (e₂ x₂) :=
    F.symm.hasFDerivAt.comp _ ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
  ext v
  simp only [prodCotangentSnd, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rw [mvfderiv_mfderiv_apply_of_eqOn (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he₁ he₂)
    he₂ hx'.2 hx
    ((contMDiff_prodMk_right_prodEuclideanChartedSpace (r := 1) x₁).mdifferentiable
      one_ne_zero x₂) hG fun y _ ↦ by simp [F]]
  exact EuclideanSpace.inner_finAddEquivProd_symm_zero_mk ζ _

/-- The first component of a covector read in the product chart at `p`, the chart of
`TauCeti.prodEuclideanChartedSpace` at `p`: the case `e₁ = chartAt p.1`, `e₂ = chartAt p.2` of
`TauCeti.prodCotangentFst_innerSL_comp_mvfderiv`. -/
theorem prodCotangentFst_innerSL_comp_mvfderiv_chartAt [IsManifold 𝓘(ℝ, CoordinateSpace n₁) 1 M₁]
    [IsManifold 𝓘(ℝ, CoordinateSpace n₂) 1 M₂] {p x : M₁ × M₂}
    (hx : x ∈ (chartAt (CoordinateSpace (n₁ + n₂)) p).source) (ζ : CoordinateSpace (n₁ + n₂)) :
    prodCotangentFst x ((innerSL ℝ ζ).comp
      (mvfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) (chartAt (CoordinateSpace (n₁ + n₂)) p) x)) =
      (innerSL ℝ (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) ζ).1).comp
        (mvfderiv 𝓘(ℝ, CoordinateSpace n₁) (chartAt (CoordinateSpace n₁) p.1) x.1) := by
  rw [prodEuclideanChartedSpace_chartAt] at hx ⊢
  exact prodCotangentFst_innerSL_comp_mvfderiv (IsManifold.chart_mem_maximalAtlas p.1)
    (IsManifold.chart_mem_maximalAtlas p.2) hx ζ

/-- The second component of a covector read in the product chart at `p`, the chart of
`TauCeti.prodEuclideanChartedSpace` at `p`: the case `e₁ = chartAt p.1`, `e₂ = chartAt p.2` of
`TauCeti.prodCotangentSnd_innerSL_comp_mvfderiv`. -/
theorem prodCotangentSnd_innerSL_comp_mvfderiv_chartAt [IsManifold 𝓘(ℝ, CoordinateSpace n₁) 1 M₁]
    [IsManifold 𝓘(ℝ, CoordinateSpace n₂) 1 M₂] {p x : M₁ × M₂}
    (hx : x ∈ (chartAt (CoordinateSpace (n₁ + n₂)) p).source) (ζ : CoordinateSpace (n₁ + n₂)) :
    prodCotangentSnd x ((innerSL ℝ ζ).comp
      (mvfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) (chartAt (CoordinateSpace (n₁ + n₂)) p) x)) =
      (innerSL ℝ (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) ζ).2).comp
        (mvfderiv 𝓘(ℝ, CoordinateSpace n₂) (chartAt (CoordinateSpace n₂) p.2) x.2) := by
  rw [prodEuclideanChartedSpace_chartAt] at hx ⊢
  exact prodCotangentSnd_innerSL_comp_mvfderiv (IsManifold.chart_mem_maximalAtlas p.1)
    (IsManifold.chart_mem_maximalAtlas p.2) hx ζ

/-- **The first block of the frequency of a covector in a product chart.** Let `η` be the frequency
of a covector `ζ` of `M₁ × M₂` at `p` in the product chart `e₁.prodEuclidean e₂`, the vector dual
to `ζ ∘ (dc_p)⁻¹`. Then the first block of `η` is the frequency of the component of `ζ` on `M₁` in
the chart `e₁`. -/
theorem fst_finAddEquivProd_toDual_symm_comp_inverse_mvfderiv
    [IsManifold 𝓘(ℝ, CoordinateSpace n₁) 1 M₁] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) 1 M₂]
    {e₁ : OpenPartialHomeomorph M₁ (CoordinateSpace n₁)}
    {e₂ : OpenPartialHomeomorph M₂ (CoordinateSpace n₂)}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n₁) 1 M₁)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n₂) 1 M₂) {p : M₁ × M₂}
    (hp : p ∈ (e₁.prodEuclidean e₂).source)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    (EuclideanSpace.finAddEquivProd ((InnerProductSpace.toDual ℝ (CoordinateSpace (n₁ + n₂))).symm
      (ζ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) (e₁.prodEuclidean e₂) p).inverse))).1 =
      (InnerProductSpace.toDual ℝ (CoordinateSpace n₁)).symm
        ((prodCotangentFst p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n₁) e₁ p.1).inverse) := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n₁) (m := n₂) (M := M₁) (N := M₂) 1
  conv_rhs => rw [← innerSL_toDual_symm_comp_inverse_mvfderiv
    (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he₁ he₂) hp ζ,
    prodCotangentFst_innerSL_comp_mvfderiv he₁ he₂ hp]
  rw [toDual_symm_innerSL_comp_mvfderiv_comp_inverse he₁ (by simpa using hp : _ ∧ _).1]

/-- **The second block of the frequency of a covector in a product chart.** Let `η` be the
frequency of a covector `ζ` of `M₁ × M₂` at `p` in the product chart `e₁.prodEuclidean e₂`, the
vector dual to `ζ ∘ (dc_p)⁻¹`. Then the second block of `η` is the frequency of the component of
`ζ` on `M₂` in the chart `e₂`. -/
theorem snd_finAddEquivProd_toDual_symm_comp_inverse_mvfderiv
    [IsManifold 𝓘(ℝ, CoordinateSpace n₁) 1 M₁] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) 1 M₂]
    {e₁ : OpenPartialHomeomorph M₁ (CoordinateSpace n₁)}
    {e₂ : OpenPartialHomeomorph M₂ (CoordinateSpace n₂)}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n₁) 1 M₁)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n₂) 1 M₂) {p : M₁ × M₂}
    (hp : p ∈ (e₁.prodEuclidean e₂).source)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) :
    (EuclideanSpace.finAddEquivProd ((InnerProductSpace.toDual ℝ (CoordinateSpace (n₁ + n₂))).symm
      (ζ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) (e₁.prodEuclidean e₂) p).inverse))).2 =
      (InnerProductSpace.toDual ℝ (CoordinateSpace n₂)).symm
        ((prodCotangentSnd p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n₂) e₂ p.2).inverse) := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n₁) (m := n₂) (M := M₁) (N := M₂) 1
  conv_rhs => rw [← innerSL_toDual_symm_comp_inverse_mvfderiv
    (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he₁ he₂) hp ζ,
    prodCotangentSnd_innerSL_comp_mvfderiv he₁ he₂ hp]
  rw [toDual_symm_innerSL_comp_mvfderiv_comp_inverse he₂ (by simpa using hp : _ ∧ _).2]

/-- A covector of `M₁ × M₂` vanishes exactly when both of its components on the factors vanish. -/
theorem prodCotangentFst_eq_zero_and_prodCotangentSnd_eq_zero_iff
    [IsManifold 𝓘(ℝ, CoordinateSpace n₁) 1 M₁]
    [IsManifold 𝓘(ℝ, CoordinateSpace n₂) 1 M₂] {p : M₁ × M₂}
    {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ} :
    prodCotangentFst p ζ = 0 ∧ prodCotangentSnd p ζ = 0 ↔ ζ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n₁) (m := n₂) (M := M₁) (N := M₂) 1
  set e := chartAt (CoordinateSpace (n₁ + n₂)) p
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) 1 (M₁ × M₂) :=
    IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ e.source := mem_chart_source _ p
  -- Write `ζ = ⟪η, ·⟫ ∘ de`; its components are `⟪ηᵢ, ·⟫ ∘ dcᵢ` for the blocks `ηᵢ` of `η`.
  set η := (InnerProductSpace.toDual ℝ (CoordinateSpace (n₁ + n₂))).symm
    (ζ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) e p).inverse)
  have hζ : (innerSL ℝ η).comp (mvfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) e p) = ζ :=
    innerSL_toDual_symm_comp_inverse_mvfderiv he hp ζ
  rw [← hζ, prodCotangentFst_innerSL_comp_mvfderiv_chartAt hp,
    prodCotangentSnd_innerSL_comp_mvfderiv_chartAt hp,
    innerSL_comp_mvfderiv_eq_zero_iff (IsManifold.chart_mem_maximalAtlas p.1)
      (mem_chart_source _ p.1),
    innerSL_comp_mvfderiv_eq_zero_iff (IsManifold.chart_mem_maximalAtlas p.2)
      (mem_chart_source _ p.2)] at h
  rw [← hζ, (EuclideanSpace.finAddEquivProd (𝕜 := ℝ)).map_eq_zero_iff.1 (Prod.ext h.1 h.2),
    map_zero, ContinuousLinearMap.zero_comp]

/-! ### The cut-off lifts are homogeneous symbols -/

variable [IsManifold 𝓘(ℝ, CoordinateSpace n₁) ∞ M₁] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ M₂]

/-- The cut-off lift of `s` from the first factor, read in the product chart at `p`: at `(z, ζ)`
it is `χ(Q₁ / (Q₁ + Q₂)) S`, where `Q₁`, `S` are the readings of `q₁`, `s` in the chart of `M₁` at
`p.1` at the first blocks of `z` and `ζ`, and `Q₂` that of `q₂` in the chart of `M₂` at `p.2` at the
second blocks. -/
private theorem chartCotangentSymbol_conicCutoffFstCotangentSymbol
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℂ) (p : M₁ × M₂)
    {w : CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂)}
    (hw : w.1 ∈ (chartAt (CoordinateSpace (n₁ + n₂)) p).target) :
    chartCotangentSymbol (conicCutoffFstCotangentSymbol χ q₁ q₂ s)
        (chartAt (CoordinateSpace (n₁ + n₂)) p) w =
      (χ ((chartCotangentSymbol (fun x ξ ↦ (q₁ x ξ : ℂ)) (chartAt (CoordinateSpace n₁) p.1)
        ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.1).1,
          (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.2).1)).re /
        ((chartCotangentSymbol (fun x ξ ↦ (q₁ x ξ : ℂ)) (chartAt (CoordinateSpace n₁) p.1)
          ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.1).1,
            (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.2).1)).re +
          (chartCotangentSymbol (fun y η ↦ (q₂ y η : ℂ)) (chartAt (CoordinateSpace n₂) p.2)
            ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.1).2,
              (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.2).2)).re)) : ℂ) *
        chartCotangentSymbol s (chartAt (CoordinateSpace n₁) p.1)
          ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.1).1,
            (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.2).1) := by
  have hx := (chartAt (CoordinateSpace (n₁ + n₂)) p).map_target hw
  simp only [chartCotangentSymbol_apply, conicCutoffFstCotangentSymbol_apply,
    prodCotangentFst_innerSL_comp_mvfderiv_chartAt hx,
    prodCotangentSnd_innerSL_comp_mvfderiv_chartAt hx, Complex.ofReal_re]
  rw [prodEuclideanChartedSpace_chartAt, OpenPartialHomeomorph.prodEuclidean_symm_apply]

/-- **The cut-off lift from the first factor is a homogeneous symbol.** Let `q₁` and `q₂` be
smooth positively homogeneous functions of a common degree `k > 0` on the cotangent bundles of
`M₁` and `M₂`, positive at nonzero covectors, such as the squared norms of covectors for
Riemannian metrics. If `s` is a smooth positively homogeneous function of degree `m` on the
cotangent bundle of `M₁`, then its cut-off lift
`((x, y), ζ) ↦ χ(q₁(x, ξ) / (q₁(x, ξ) + q₂(y, η))) s(x, ξ)` is a smooth positively homogeneous
function of degree `m` on the cotangent bundle of `M₁ × M₂`. -/
theorem conicCutoffFstCotangentSymbol_mem_homogeneousCotangentSymbols {k m : ℝ} (hk : 0 < k)
    (hq₁ : (fun x ξ ↦ (q₁ x ξ : ℂ)) ∈ homogeneousCotangentSymbols n₁ M₁ k)
    (hq₂ : (fun y η ↦ (q₂ y η : ℂ)) ∈ homogeneousCotangentSymbols n₂ M₂ k)
    (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ) (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η)
    {s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℂ}
    (hs : s ∈ homogeneousCotangentSymbols n₁ M₁ m) :
    conicCutoffFstCotangentSymbol χ q₁ q₂ s ∈
      homogeneousCotangentSymbols (n₁ + n₂) (M₁ × M₂) m := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n₁) (m := n₂) (M := M₁) (N := M₂) ∞
  obtain ⟨h0, hhom, -⟩ := mem_homogeneousCotangentSymbols_iff.1 hs
  refine mem_homogeneousCotangentSymbols_of_forall_exists (fun p ↦ by
    simp [conicCutoffFstCotangentSymbol_apply, h0]) (fun p ζ t ht ↦ ?_) (fun p ↦
    ⟨_, IsManifold.chart_mem_maximalAtlas p, mem_chart_source _ p, fun w hw ↦ ?_⟩)
  · -- The ratio `q₁ / (q₁ + q₂)` is homogeneous of degree `0`.
    rw [conicCutoffFstCotangentSymbol_apply, conicCutoffFstCotangentSymbol_apply,
      prodCotangentFst_smul, prodCotangentSnd_smul,
      div_add_apply_smul_of_mem_homogeneousCotangentSymbols hq₁ hq₂ ht, hhom _ _ _ ht]
    ring
  set e := chartAt (CoordinateSpace (n₁ + n₂)) p
  -- In the product chart at `p`, the lift reads as `χ(Q₁ / (Q₁ + Q₂)) S` on the blocks.
  set F := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n₁) (m := n₂)
  have hwt := hw.1
  simp only [e, prodEuclideanChartedSpace_chartAt, OpenPartialHomeomorph.prodEuclidean_target,
    Set.mem_preimage, Set.mem_prod] at hwt
  refine ((contDiffAt_conicCutoff_mul_chartCotangentSymbol χ hk hq₁ hq₂ hq₁pos hq₂pos hs
    (IsManifold.chart_mem_maximalAtlas p.1) (IsManifold.chart_mem_maximalAtlas p.2)
    (π := fun w ↦ ((F w.1).1, (F w.2).1)) (π' := fun w ↦ ((F w.1).2, (F w.2).2))
    (by fun_prop) (by fun_prop) hwt.1 hwt.2 ?_).congr_of_eventuallyEq ?_).contDiffWithinAt
  · -- The covector is nonzero, so one of its blocks is.
    by_contra! h
    exact hw.2 (F.map_eq_zero_iff.1 (Prod.ext h.1 h.2))
  · filter_upwards [(e.open_target.prod isOpen_univ).mem_nhds ⟨hw.1, mem_univ w.2⟩] with v hv
    exact chartCotangentSymbol_conicCutoffFstCotangentSymbol χ q₁ q₂ s p hv.1

/-- The cut-off lift of `s` from the second factor, read in the product chart at `p`: at `(z, ζ)`
it is `χ(Q₂ / (Q₁ + Q₂)) S`, where `Q₂`, `S` are the readings of `q₂`, `s` in the chart of `M₂` at
`p.2` at the second blocks of `z` and `ζ`, and `Q₁` that of `q₁` in the chart of `M₁` at `p.1` at
the first blocks. -/
private theorem chartCotangentSymbol_conicCutoffSndCotangentSymbol
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℂ) (p : M₁ × M₂)
    {w : CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂)}
    (hw : w.1 ∈ (chartAt (CoordinateSpace (n₁ + n₂)) p).target) :
    chartCotangentSymbol (conicCutoffSndCotangentSymbol χ q₁ q₂ s)
        (chartAt (CoordinateSpace (n₁ + n₂)) p) w =
      (χ ((chartCotangentSymbol (fun y η ↦ (q₂ y η : ℂ)) (chartAt (CoordinateSpace n₂) p.2)
        ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.1).2,
          (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.2).2)).re /
        ((chartCotangentSymbol (fun y η ↦ (q₂ y η : ℂ)) (chartAt (CoordinateSpace n₂) p.2)
          ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.1).2,
            (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.2).2)).re +
          (chartCotangentSymbol (fun x ξ ↦ (q₁ x ξ : ℂ)) (chartAt (CoordinateSpace n₁) p.1)
            ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.1).1,
              (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.2).1)).re)) : ℂ) *
        chartCotangentSymbol s (chartAt (CoordinateSpace n₂) p.2)
          ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.1).2,
            (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.2).2) := by
  have hx := (chartAt (CoordinateSpace (n₁ + n₂)) p).map_target hw
  simp only [chartCotangentSymbol_apply, conicCutoffSndCotangentSymbol_apply,
    prodCotangentFst_innerSL_comp_mvfderiv_chartAt hx,
    prodCotangentSnd_innerSL_comp_mvfderiv_chartAt hx, Complex.ofReal_re]
  rw [prodEuclideanChartedSpace_chartAt, OpenPartialHomeomorph.prodEuclidean_symm_apply,
    add_comm (q₁ _ _)]

/-- **The cut-off lift from the second factor is a homogeneous symbol.** Let `q₁` and `q₂` be
smooth positively homogeneous functions of a common degree `k > 0` on the cotangent bundles of
`M₁` and `M₂`, positive at nonzero covectors. If `s` is a smooth positively homogeneous function of
degree `m` on the cotangent bundle of `M₂`, then its cut-off lift
`((x, y), ζ) ↦ χ(q₂(y, η) / (q₁(x, ξ) + q₂(y, η))) s(y, η)` is a smooth positively homogeneous
function of degree `m` on the cotangent bundle of `M₁ × M₂`. -/
theorem conicCutoffSndCotangentSymbol_mem_homogeneousCotangentSymbols {k m : ℝ} (hk : 0 < k)
    (hq₁ : (fun x ξ ↦ (q₁ x ξ : ℂ)) ∈ homogeneousCotangentSymbols n₁ M₁ k)
    (hq₂ : (fun y η ↦ (q₂ y η : ℂ)) ∈ homogeneousCotangentSymbols n₂ M₂ k)
    (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ) (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η)
    {s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℂ}
    (hs : s ∈ homogeneousCotangentSymbols n₂ M₂ m) :
    conicCutoffSndCotangentSymbol χ q₁ q₂ s ∈
      homogeneousCotangentSymbols (n₁ + n₂) (M₁ × M₂) m := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n₁) (m := n₂) (M := M₁) (N := M₂) ∞
  obtain ⟨h0, hhom, -⟩ := mem_homogeneousCotangentSymbols_iff.1 hs
  refine mem_homogeneousCotangentSymbols_of_forall_exists (fun p ↦ by
    simp [conicCutoffSndCotangentSymbol_apply, h0]) (fun p ζ t ht ↦ ?_) (fun p ↦
    ⟨_, IsManifold.chart_mem_maximalAtlas p, mem_chart_source _ p, fun w hw ↦ ?_⟩)
  · -- The ratio `q₂ / (q₁ + q₂)` is homogeneous of degree `0`.
    simp only [conicCutoffSndCotangentSymbol_apply, prodCotangentFst_smul, prodCotangentSnd_smul,
      add_comm (q₁ _ _), div_add_apply_smul_of_mem_homogeneousCotangentSymbols hq₂ hq₁ ht,
      hhom _ _ _ ht]
    ring
  set e := chartAt (CoordinateSpace (n₁ + n₂)) p
  -- In the product chart at `p`, the lift reads as `χ(Q₂ / (Q₂ + Q₁)) S` on the blocks.
  set F := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n₁) (m := n₂)
  have hwt := hw.1
  simp only [e, prodEuclideanChartedSpace_chartAt, OpenPartialHomeomorph.prodEuclidean_target,
    Set.mem_preimage, Set.mem_prod] at hwt
  refine ((contDiffAt_conicCutoff_mul_chartCotangentSymbol χ hk hq₂ hq₁ hq₂pos hq₁pos hs
    (IsManifold.chart_mem_maximalAtlas p.2) (IsManifold.chart_mem_maximalAtlas p.1)
    (π := fun w ↦ ((F w.1).2, (F w.2).2)) (π' := fun w ↦ ((F w.1).1, (F w.2).1))
    (by fun_prop) (by fun_prop) hwt.2 hwt.1 ?_).congr_of_eventuallyEq ?_).contDiffWithinAt
  · -- The covector is nonzero, so one of its blocks is.
    by_contra! h
    exact hw.2 (F.map_eq_zero_iff.1 (Prod.ext h.2 h.1))
  · filter_upwards [(e.open_target.prod isOpen_univ).mem_nhds ⟨hw.1, mem_univ w.2⟩] with v hv
    exact chartCotangentSymbol_conicCutoffSndCotangentSymbol χ q₁ q₂ s p hv.1

/-! ### The lifts are continuous -/

/-- The lift of `s` from the first factor, read in the product chart at `p`: at `(z, ζ)` it is the
reading of `s` in the chart of `M₁` at `p.1` at the first blocks of `z` and `ζ`. -/
private theorem chartCotangentSymbol_liftFstCotangentSymbol
    (s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℂ) (p : M₁ × M₂)
    {w : CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂)}
    (hw : w.1 ∈ (chartAt (CoordinateSpace (n₁ + n₂)) p).target) :
    chartCotangentSymbol (liftFstCotangentSymbol s) (chartAt (CoordinateSpace (n₁ + n₂)) p) w =
      chartCotangentSymbol s (chartAt (CoordinateSpace n₁) p.1)
        ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.1).1,
          (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.2).1) := by
  have hx := (chartAt (CoordinateSpace (n₁ + n₂)) p).map_target hw
  simp only [chartCotangentSymbol_apply, liftFstCotangentSymbol_apply,
    prodCotangentFst_innerSL_comp_mvfderiv_chartAt hx]
  rw [prodEuclideanChartedSpace_chartAt, OpenPartialHomeomorph.prodEuclidean_symm_apply]

/-- The lift of `s` from the second factor, read in the product chart at `p`: at `(z, ζ)` it is
the reading of `s` in the chart of `M₂` at `p.2` at the second blocks of `z` and `ζ`. -/
private theorem chartCotangentSymbol_liftSndCotangentSymbol
    (s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℂ) (p : M₁ × M₂)
    {w : CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂)}
    (hw : w.1 ∈ (chartAt (CoordinateSpace (n₁ + n₂)) p).target) :
    chartCotangentSymbol (liftSndCotangentSymbol s) (chartAt (CoordinateSpace (n₁ + n₂)) p) w =
      chartCotangentSymbol s (chartAt (CoordinateSpace n₂) p.2)
        ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.1).2,
          (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) w.2).2) := by
  have hx := (chartAt (CoordinateSpace (n₁ + n₂)) p).map_target hw
  simp only [chartCotangentSymbol_apply, liftSndCotangentSymbol_apply,
    prodCotangentSnd_innerSL_comp_mvfderiv_chartAt hx]
  rw [prodEuclideanChartedSpace_chartAt, OpenPartialHomeomorph.prodEuclidean_symm_apply]

/-- **The lift from the first factor is continuous.** If `s` is a smooth positively homogeneous
function of positive degree `k` on the cotangent bundle of `M₁`, its lift
`((x, y), ζ) ↦ s(x, ξ)` to the cotangent bundle of `M₁ × M₂` is continuous: its reading in every
chart of the maximal atlas is continuous on the chart target times all frequencies, including the
covectors with `ξ = 0`, where `s` is continuous up to its zero covector
(`TauCeti.continuousOn_chartCotangentSymbol_of_pos`). -/
theorem continuousOn_chartCotangentSymbol_liftFstCotangentSymbol {k : ℝ} (hk : 0 < k)
    {s : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℂ}
    (hs : s ∈ homogeneousCotangentSymbols n₁ M₁ k)
    {e : OpenPartialHomeomorph (M₁ × M₂) (CoordinateSpace (n₁ + n₂))}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞ (M₁ × M₂)) :
    ContinuousOn (chartCotangentSymbol (liftFstCotangentSymbol s) e) (e.target ×ˢ univ) := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n₁) (m := n₂) (M := M₁) (N := M₂) ∞
  refine continuousOn_chartCotangentSymbol_of_forall_exists (fun p ↦
    ⟨_, IsManifold.chart_mem_maximalAtlas p, mem_chart_source _ p, ?_⟩) he
  -- In the product chart at `p`, the lift reads as the reading of `s` on the first blocks.
  set F := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n₁) (m := n₂)
  refine ((continuousOn_chartCotangentSymbol_of_pos hk hs
    (IsManifold.chart_mem_maximalAtlas p.1)).comp (by fun_prop : Continuous fun w :
      CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂) ↦ ((F w.1).1, (F w.2).1)).continuousOn
    fun w hw ↦ ⟨?_, mem_univ _⟩).congr fun w hw ↦
      chartCotangentSymbol_liftFstCotangentSymbol s p hw.1
  have hwt := hw.1
  simp only [prodEuclideanChartedSpace_chartAt, OpenPartialHomeomorph.prodEuclidean_target,
    Set.mem_preimage, Set.mem_prod] at hwt
  exact hwt.1

/-- **The lift from the second factor is continuous.** If `s` is a smooth positively homogeneous
function of positive degree `k` on the cotangent bundle of `M₂`, its lift
`((x, y), ζ) ↦ s(y, η)` to the cotangent bundle of `M₁ × M₂` is continuous: its reading in every
chart of the maximal atlas is continuous on the chart target times all frequencies, including the
covectors with `η = 0`. -/
theorem continuousOn_chartCotangentSymbol_liftSndCotangentSymbol {k : ℝ} (hk : 0 < k)
    {s : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℂ}
    (hs : s ∈ homogeneousCotangentSymbols n₂ M₂ k)
    {e : OpenPartialHomeomorph (M₁ × M₂) (CoordinateSpace (n₁ + n₂))}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞ (M₁ × M₂)) :
    ContinuousOn (chartCotangentSymbol (liftSndCotangentSymbol s) e) (e.target ×ˢ univ) := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n₁) (m := n₂) (M := M₁) (N := M₂) ∞
  refine continuousOn_chartCotangentSymbol_of_forall_exists (fun p ↦
    ⟨_, IsManifold.chart_mem_maximalAtlas p, mem_chart_source _ p, ?_⟩) he
  -- In the product chart at `p`, the lift reads as the reading of `s` on the second blocks.
  set F := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n₁) (m := n₂)
  refine ((continuousOn_chartCotangentSymbol_of_pos hk hs
    (IsManifold.chart_mem_maximalAtlas p.2)).comp (by fun_prop : Continuous fun w :
      CoordinateSpace (n₁ + n₂) × CoordinateSpace (n₁ + n₂) ↦ ((F w.1).2, (F w.2).2)).continuousOn
    fun w hw ↦ ⟨?_, mem_univ _⟩).congr fun w hw ↦
      chartCotangentSymbol_liftSndCotangentSymbol s p hw.1
  have hwt := hw.1
  simp only [prodEuclideanChartedSpace_chartAt, OpenPartialHomeomorph.prodEuclidean_target,
    Set.mem_preimage, Set.mem_prod] at hwt
  exact hwt.2

end Prod

end TauCeti
