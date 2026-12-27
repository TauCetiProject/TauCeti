/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.Inclusion
public import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Intrinsic
public import TauCeti.Analysis.Sobolev.W1p.SupercriticalMultiplication
public import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Sobolev.LipschitzDomain.SobolevEmbedding
import TauCeti.Analysis.Sobolev.W1p.BoundedContinuous
import TauCeti.Analysis.Sobolev.W1p.Exponent
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Morrey's embedding on bounded Lipschitz domains

Let `Ω ⊆ ℝ × E` be a bounded Lipschitz domain of dimension `n` and let `n < p < ∞`. Every
`u ∈ W^{1,p}(Ω)` has a representative which extends continuously to the closure of `Ω` and is
Hölder there of exponent `1 - n/p`, and the resulting map `W^{1,p}(Ω) → C^{0,1-n/p}(closure Ω)` is
a bounded linear map. Unlike the interior statements, the estimate reaches the boundary. At
`p = ∞` the exponent is `1` and the representative is Lipschitz: there is a bounded linear map
`W^{1,∞}(Ω) → C^{0,1}(closure Ω)`. Composed with the compact inclusion of Hölder spaces, the
embedding into `C^{0,β}(closure Ω)` is a compact operator for every `n < p ≤ ∞` and every
`β < 1 - n/p`, that is, every `β < 1` at `p = ∞`; this is the Hölder range of the
Rellich–Kondrachov theorem on Lipschitz domains. For `n < p < ∞` the restriction of the
representative to the frontier is the trace `TauCeti.W1p.frontierTrace u` almost everywhere for
surface measure, so the boundary values of `u` are pointwise values. Finally, for `n < p < ∞`,
`W^{1,p}(Ω)` is a Banach algebra under pointwise multiplication: the product is a bounded
bilinear map `W^{1,p}(Ω) × W^{1,p}(Ω) → W^{1,p}(Ω)`.

The boundary regularity enters only through the extension operator
`TauCeti.W1p.exists_extensionL_of_isLipschitzDomainWith`: each map factors as extension to
`W^{1,p}(ℝ × E)`, the whole-space theorem (Morrey's embedding `TauCeti.W1p.morreyEmbedding`, the
Lipschitz representative `TauCeti.W1p.lipschitzRepresentativeL` at `p = ∞`, or the product
`TauCeti.W1p.mulL`), and restriction to `closure Ω` or to `Ω`. For every extension operator `T`
the embedding of `W^{1,p}(Ω)` has norm at most `‖T‖` times a constant that does not depend on `Ω`
(`TauCeti.W1p.exists_morreyEmbeddingL_of_restrictL_comp_eq_id` and, at `p = ∞`,
`TauCeti.W1p.exists_lipschitzRepresentativeL_of_restrictL_comp_eq_id`). The representative is
unique (`IsOpen.ext_closure_of_ae_eq`): a continuous function on `closure Ω` is determined by its
values at almost every point of `Ω`, so the maps below do not depend on the extension chosen.

The embedding, its compactness, the continuous representative and its boundary values also hold on
a bounded Lipschitz domain `Ω` of a finite-dimensional real inner product space `F`, such as
`EuclideanSpace ℝ (Fin n)`, in the sense of the intrinsic predicate `Set.IsLipschitzDomain`, for
every additive Haar measure `μ` on `F`, through the extension operator
`TauCeti.W1p.exists_extensionL_of_isLipschitzDomain`; the trace is
`TauCeti.W1p.frontierTraceOfIsLipschitzDomain`, for nontrivial `F`.

## Main declarations

* `TauCeti.W1p.exists_morreyEmbeddingL_of_isLipschitzDomainWith`: Morrey's embedding
  `W^{1,p}(Ω) →L[ℝ] C^{0,1-n/p}(closure Ω)`.
* `TauCeti.W1p.exists_isCompactOperator_holder_of_isLipschitzDomainWith`: the embedding into
  `C^{0,β}(closure Ω)` is compact for `β < 1 - n/p` and `p ≤ ∞`.
* `TauCeti.W1p.exists_continuousOn_closure_ae_eq_of_isLipschitzDomainWith`: a representative
  continuous on `closure Ω`, for `n < p ≤ ∞`.
* `TauCeti.W1p.exists_continuousOn_frontierTrace_ae_eq`: the trace is the boundary restriction of
  the continuous representative.
* `TauCeti.W1p.exists_mulL_of_isLipschitzDomainWith`: multiplication on `W^{1,p}(Ω)` as a bounded
  bilinear map.
* `TauCeti.W1p.exists_morreyEmbeddingL_of_isLipschitzDomain`,
  `TauCeti.W1p.exists_isCompactOperator_holder_of_isLipschitzDomain`,
  `TauCeti.W1p.exists_continuousOn_closure_ae_eq_of_isLipschitzDomain` and
  `TauCeti.W1p.exists_continuousOn_frontierTraceOfIsLipschitzDomain_ae_eq`: the same on bounded
  Lipschitz domains of a Euclidean space, for every additive Haar measure.
* `TauCeti.W1p.exists_lipschitzRepresentativeL_of_isLipschitzDomain`: on such a domain, the
  embedding at `p = ∞`, `W^{1,∞}(Ω) →L[ℝ] C^{0,1}(closure Ω)`.
* `TauCeti.W1p.memLp_value_top_of_memLp_gradient_top_of_isLipschitzDomain`: on such a domain, a
  function of `W^{1,p}(Ω)` with essentially bounded gradient is essentially bounded. This is the
  case `q = ∞` of `TauCeti.W1p.memLp_value_of_memLp_gradient_of_isLipschitzDomain`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.6.2, Theorem 5, and §5.7.
* R. A. Adams, J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Theorem 4.12, Part II, and
  Theorems 4.39 and 6.3.
-/

public section

noncomputable section

open Bornology MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

section Representative

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F]
  [BorelSpace F]
  {Ω : Opens F} {mu : Measure F} [mu.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)] {γ : ℝ≥0}

/-- A bounded linear map into `C^{0,γ}(closure Ω)` whose values agree almost everywhere on `Ω`
with those of `W1p.value` gives a compact operator into `C^{0,β}(closure Ω)` for every `β < γ`,
when `closure Ω` is compact. -/
private theorem W1p.exists_isCompactOperator_holder_of_ae_eq
    (hc : IsCompact (closure (Ω : Set F)))
    {T : W1p mu Ω p →L[ℝ] HolderSpace γ (closure (Ω : Set F)) ℝ}
    (hT : ∀ u, ∀ᵐ x ∂mu, ∀ hx : x ∈ Ω, T u ⟨x, subset_closure hx⟩ = W1p.value u x)
    {β : ℝ≥0} (hβ : β < γ) :
    ∃ T : W1p mu Ω p →L[ℝ] HolderSpace β (closure (Ω : Set F)) ℝ,
      IsCompactOperator T ∧
        ∀ u, ∀ᵐ x ∂mu, ∀ hx : x ∈ Ω, T u ⟨x, subset_closure hx⟩ = W1p.value u x := by
  have : CompactSpace (closure (Ω : Set F)) := isCompact_iff_compactSpace.1 hc
  refine ⟨(HolderSpace.inclusionL hβ.le).comp T,
    (HolderSpace.isCompactOperator_inclusionL hβ).comp_clm T, fun u => ?_⟩
  filter_upwards [hT u] with x hx hxΩ
  rw [ContinuousLinearMap.comp_apply, HolderSpace.inclusionL_apply, hx hxΩ]

/-- A bounded linear map into `C^{0,γ}(closure Ω)` whose values agree almost everywhere on `Ω`
with those of `W1p.value` gives every `u ∈ W^{1,p}(Ω)` a representative continuous on
`closure Ω`. -/
private theorem W1p.exists_continuousOn_closure_ae_eq_of_ae_eq
    {T : W1p mu Ω p →L[ℝ] HolderSpace γ (closure (Ω : Set F)) ℝ}
    (hT : ∀ u, ∀ᵐ x ∂mu, ∀ hx : x ∈ Ω, T u ⟨x, subset_closure hx⟩ = W1p.value u x)
    (u : W1p mu Ω p) :
    ∃ f : F → ℝ, ContinuousOn f (closure (Ω : Set F)) ∧
      W1p.value u =ᵐ[mu.restrict (Ω : Set F)] f := by
  classical
  refine ⟨fun x => if hx : x ∈ closure (Ω : Set F) then T u ⟨x, hx⟩ else 0, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert (T u).continuous using 1
    ext x
    exact dite_eq_left x.property
  · refine (ae_restrict_iff' Ω.isOpen.measurableSet).2 ?_
    filter_upwards [hT u] with x hx hxΩ
    rw [dite_eq_left (subset_closure hxΩ)]
    exact (hx hxΩ).symm

variable [FiniteDimensional ℝ F] {X : W1p mu Ω p →L[ℝ] W1p mu (⊤ : Opens F) p}

/-- **Hölder compactness on an extension domain.** If `closure Ω` is compact and
`X : W^{1,p}(Ω) → W^{1,p}(F)` is a bounded linear extension operator, then for every `β < 1 - n/p`
the Hölder representative gives a compact operator `W^{1,p}(Ω) → C^{0,β}(closure Ω)`. At `p = ∞`
the bound on `β` reads `β < 1`. -/
private theorem W1p.exists_isCompactOperator_holder_of_restrictL_comp_eq_id
    (hc : IsCompact (closure (Ω : Set F)))
    (hX : (W1p.restrictL le_top).comp X = ContinuousLinearMap.id ℝ (W1p mu Ω p))
    {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < 1 - finrank ℝ F / p) :
    ∃ T : W1p mu Ω p →L[ℝ] HolderSpace β (closure (Ω : Set F)) ℝ,
      IsCompactOperator T ∧
        ∀ u, ∀ᵐ x ∂mu, ∀ hx : x ∈ Ω, T u ⟨x, subset_closure hx⟩ = W1p.value u x := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · obtain ⟨S, -, hS⟩ := W1p.exists_lipschitzRepresentativeL_of_restrictL_comp_eq_id hX
    exact W1p.exists_isCompactOperator_holder_of_ae_eq hc hS (by simpa using hβ)
  · lift p to ℝ≥0 using hp_top
    have hp0 : p ≠ 0 := by
      rintro rfl
      exact absurd (Fact.out : (1 : ℝ≥0∞) ≤ (0 : ℝ≥0)) (by simp)
    have hβ' : β < 1 - finrank ℝ F / p := by
      rw [← ENNReal.coe_natCast, ← ENNReal.coe_div hp0] at hβ
      exact_mod_cast hβ
    have hp : (finrank ℝ F : ℝ≥0) < p :=
      (div_lt_one (pos_of_ne_zero hp0)).1 (tsub_pos_iff_lt.1 (zero_le.trans_lt hβ'))
    obtain ⟨S, -, hS⟩ := W1p.exists_morreyEmbeddingL_of_restrictL_comp_eq_id hp hX
    exact W1p.exists_isCompactOperator_holder_of_ae_eq hc hS hβ'

/-- **Continuous representatives on an extension domain.** If `n < p ≤ ∞` and
`X : W^{1,p}(Ω) → W^{1,p}(F)` is a bounded linear extension operator, then every `u ∈ W^{1,p}(Ω)`
has a representative continuous on `closure Ω`. -/
private theorem W1p.exists_continuousOn_closure_ae_eq_of_restrictL_comp_eq_id
    (hX : (W1p.restrictL le_top).comp X = ContinuousLinearMap.id ℝ (W1p mu Ω p))
    (hp : (finrank ℝ F : ℝ≥0∞) < p) (u : W1p mu Ω p) :
    ∃ f : F → ℝ, ContinuousOn f (closure (Ω : Set F)) ∧
      W1p.value u =ᵐ[mu.restrict (Ω : Set F)] f := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · obtain ⟨S, -, hS⟩ := W1p.exists_lipschitzRepresentativeL_of_restrictL_comp_eq_id hX
    exact W1p.exists_continuousOn_closure_ae_eq_of_ae_eq hS u
  · lift p to ℝ≥0 using hp_top
    obtain ⟨S, -, hS⟩ :=
      W1p.exists_morreyEmbeddingL_of_restrictL_comp_eq_id (by exact_mod_cast hp) hX
    exact W1p.exists_continuousOn_closure_ae_eq_of_ae_eq hS u

end Representative

section ModelSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

/-- The value of a Sobolev function on a Lipschitz domain agrees almost everywhere on the domain
with the value of any extension. -/
private theorem W1p.value_ae_eq_of_restrictL_eq {u : W1p volume Ω p}
    {w : W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) p} (hw : W1p.restrictL le_top w = u) :
    W1p.value u =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] W1p.value w := by
  rw [← hw]
  exact W1p.value_restrictL_ae le_top w

/-- **Morrey's embedding on bounded Lipschitz domains.** If `Ω ⊆ ℝ × E` is a bounded Lipschitz
domain of dimension `n` and `n < p < ∞`, then every `u ∈ W^{1,p}(Ω)` agrees almost everywhere on
`Ω` with a function on `closure Ω` which is Hölder of exponent `1 - n/p`, and this representative
depends linearly and boundedly on `u`. By `IsOpen.ext_closure_of_ae_eq` the representative is
unique. -/
theorem W1p.exists_morreyEmbeddingL_of_isLipschitzDomainWith
    (hp : (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0) < p)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    ∃ T : W1p volume Ω p →L[ℝ] HolderSpace (1 - finrank ℝ (WithLp 2 (ℝ × E)) / p)
        (closure (Ω : Set (WithLp 2 (ℝ × E)))) ℝ,
      ∀ u, ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω, T u ⟨x, subset_closure hx⟩ = W1p.value u x := by
  obtain ⟨X, hX, _⟩ := W1p.exists_extensionL_of_isLipschitzDomainWith (p := p) hΩ hb
  obtain ⟨S, -, hS⟩ := W1p.exists_morreyEmbeddingL_of_restrictL_comp_eq_id hp hX
  exact ⟨S, hS⟩

/-- **Hölder compactness on bounded Lipschitz domains.** If `Ω ⊆ ℝ × E` is a bounded Lipschitz
domain of dimension `n` and `1 ≤ p ≤ ∞`, then for every `β < 1 - n/p` the Hölder representative
gives a compact operator `W^{1,p}(Ω) → C^{0,β}(closure Ω)`. The bound on `β` forces `n < p`, and at
`p = ∞` it reads `β < 1`. -/
theorem W1p.exists_isCompactOperator_holder_of_isLipschitzDomainWith {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < 1 - finrank ℝ (WithLp 2 (ℝ × E)) / p) :
    ∃ T : W1p volume Ω p →L[ℝ] HolderSpace β (closure (Ω : Set (WithLp 2 (ℝ × E)))) ℝ,
      IsCompactOperator T ∧
        ∀ u, ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω, T u ⟨x, subset_closure hx⟩ = W1p.value u x := by
  obtain ⟨X, hX, _⟩ := W1p.exists_extensionL_of_isLipschitzDomainWith (p := p) hΩ hb
  exact W1p.exists_isCompactOperator_holder_of_restrictL_comp_eq_id hb.isCompact_closure hX hβ

/-- **Continuous representatives up to the boundary.** If `Ω ⊆ ℝ × E` is a bounded Lipschitz
domain of dimension `n` and `n < p ≤ ∞`, then every `u ∈ W^{1,p}(Ω)` agrees almost everywhere on
`Ω` with a function continuous on `closure Ω`. -/
theorem W1p.exists_continuousOn_closure_ae_eq_of_isLipschitzDomainWith {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞) < p)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (u : W1p volume Ω p) :
    ∃ f : WithLp 2 (ℝ × E) → ℝ, ContinuousOn f (closure (Ω : Set (WithLp 2 (ℝ × E)))) ∧
      W1p.value u =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] f := by
  obtain ⟨X, hX, _⟩ := W1p.exists_extensionL_of_isLipschitzDomainWith (p := p) hΩ hb
  exact W1p.exists_continuousOn_closure_ae_eq_of_restrictL_comp_eq_id hX hp u

/-- **The trace is the boundary value of the continuous representative.** If `Ω ⊆ ℝ × E` is a
bounded Lipschitz domain of dimension `n` and `n < p < ∞`, then every `u ∈ W^{1,p}(Ω)` agrees
almost everywhere on `Ω` with a function continuous on `closure Ω` whose restriction to the
frontier is the trace `W1p.frontierTrace u`, almost everywhere for surface measure. -/
theorem W1p.exists_continuousOn_frontierTrace_ae_eq
    (hp : (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0) < p)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (u : W1p volume Ω p) :
    ∃ f : WithLp 2 (ℝ × E) → ℝ, ContinuousOn f (closure (Ω : Set (WithLp 2 (ℝ × E)))) ∧
      W1p.value u =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] f ∧
      W1p.frontierTrace ENNReal.coe_ne_top hΩ hb u
        =ᵐ[(μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
          (frontier (Ω : Set (WithLp 2 (ℝ × E))))] f := by
  obtain ⟨f, hf, hu⟩ := W1p.exists_continuousOn_closure_ae_eq_of_isLipschitzDomainWith
    (by exact_mod_cast hp) hΩ hb u
  exact ⟨f, hf, hu, W1p.frontierTrace_ae_eq_of_continuousOn ENNReal.coe_ne_top hΩ hb hf hu⟩

/-- **Supercritical multiplication on bounded Lipschitz domains.** If `Ω ⊆ ℝ × E` is a bounded
Lipschitz domain of dimension `n` and `n < p < ∞`, then the pointwise product of two functions in
`W^{1,p}(Ω)` lies in `W^{1,p}(Ω)` and depends on them through a bounded bilinear map, so that
`‖u v‖ ≤ C ‖u‖ ‖v‖`: `W^{1,p}(Ω)` is a Banach algebra up to the boundary. -/
theorem W1p.exists_mulL_of_isLipschitzDomainWith
    (hp : (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0) < p)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    ∃ M : W1p volume Ω p →L[ℝ] W1p volume Ω p →L[ℝ] W1p volume Ω p,
      ∀ u v, W1p.value (M u v) =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
        fun x => W1p.value u x * W1p.value v x := by
  have hext := W1p.exists_extensionL_of_isLipschitzDomainWith (p := (p : ℝ≥0∞)) hΩ hb
  obtain ⟨X, hX, _⟩ := hext
  refine ⟨(ContinuousLinearMap.compL ℝ _ _ _
    (W1p.restrictL (mu := volume) (p := (p : ℝ≥0∞)) (le_top : Ω ≤ ⊤))).comp
      ((W1p.mulL (mu := volume) hp).bilinearComp X X), fun u v => ?_⟩
  have hu : W1p.restrictL le_top (X u) = u := by
    simpa using congrArg (· u) hX
  have hv : W1p.restrictL le_top (X v) = v := by
    simpa using congrArg (· v) hX
  have hmul := W1p.value_mul_ae (mu := volume) hp (X u) (X v)
  have hru := W1p.value_ae_eq_morreyRepresentative (mu := volume) (X u) hp
  have hrv := W1p.value_ae_eq_morreyRepresentative (mu := volume) (X v) hp
  filter_upwards [W1p.value_restrictL_ae le_top (W1p.mulL hp (X u) (X v)),
    ae_restrict_of_ae hmul, ae_restrict_of_ae hru, ae_restrict_of_ae hrv,
    W1p.value_ae_eq_of_restrictL_eq hu, W1p.value_ae_eq_of_restrictL_eq hv]
    with x h₀ h₁ h₂ h₃ h₄ h₅
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.bilinearComp_apply]
  rw [W1p.mulL_apply] at h₀ ⊢
  rw [h₀, h₁, ← h₂, ← h₃, ← h₄, ← h₅]

end ModelSpace

/-! ### Bounded Lipschitz domains of a Euclidean space -/

section Intrinsic

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {Ω : Opens F} {mu : Measure F} [mu.IsAddHaarMeasure]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Morrey's embedding on bounded Lipschitz domains of a Euclidean space.** Let `Ω` be a bounded
Lipschitz domain in a finite-dimensional real inner product space `F` of dimension `n`, such as
`EuclideanSpace ℝ (Fin n)`, and let `μ` be an additive Haar measure on `F`. If `n < p < ∞`, every
`u ∈ W^{1,p}(Ω)` agrees `μ`-almost everywhere on `Ω` with a function on `closure Ω` which is
Hölder of exponent `1 - n/p`, and this representative depends linearly and boundedly on `u`. By
`IsOpen.ext_closure_of_ae_eq` the representative is unique. The case `p = ∞` is
`TauCeti.W1p.exists_lipschitzRepresentativeL_of_isLipschitzDomain`. -/
theorem W1p.exists_morreyEmbeddingL_of_isLipschitzDomain {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : (finrank ℝ F : ℝ≥0) < p) (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) :
    ∃ T : W1p mu Ω p →L[ℝ] HolderSpace (1 - finrank ℝ F / p) (closure (Ω : Set F)) ℝ,
      ∀ u, ∀ᵐ x ∂mu, ∀ hx : x ∈ Ω, T u ⟨x, subset_closure hx⟩ = W1p.value u x := by
  obtain ⟨X, hX, _⟩ := W1p.exists_extensionL_of_isLipschitzDomain (mu := mu) (p := p) hΩ hb
  obtain ⟨S, -, hS⟩ := W1p.exists_morreyEmbeddingL_of_restrictL_comp_eq_id hp hX
  exact ⟨S, hS⟩

/-- **The Lipschitz representative on bounded Lipschitz domains of a Euclidean space.** Let `Ω` be a
bounded Lipschitz domain in a finite-dimensional real inner product space `F` with an additive
Haar measure `μ`. Every `u ∈ W^{1,∞}(Ω)` agrees `μ`-almost everywhere on `Ω` with a bounded
Lipschitz function on `closure Ω`, and this representative depends linearly and boundedly on `u`.
This is Morrey's embedding `TauCeti.W1p.exists_morreyEmbeddingL_of_isLipschitzDomain` at `p = ∞`,
where the exponent `1 - n/p` is `1`. On a convex domain, bounded or not, the map is
`TauCeti.W1p.lipschitzRepresentativeL`. -/
theorem W1p.exists_lipschitzRepresentativeL_of_isLipschitzDomain
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F)) :
    ∃ T : W1p mu Ω ∞ →L[ℝ] HolderSpace 1 (closure (Ω : Set F)) ℝ,
      ∀ u, ∀ᵐ x ∂mu, ∀ hx : x ∈ Ω, T u ⟨x, subset_closure hx⟩ = W1p.value u x := by
  obtain ⟨X, hX, _⟩ := W1p.exists_extensionL_of_isLipschitzDomain (mu := mu) (p := ∞) hΩ hb
  obtain ⟨S, -, hS⟩ := W1p.exists_lipschitzRepresentativeL_of_restrictL_comp_eq_id hX
  exact ⟨S, hS⟩

/-- **Hölder compactness on bounded Lipschitz domains of a Euclidean space.** If `Ω` is a bounded
Lipschitz domain in a finite-dimensional real inner product space `F` of dimension `n` with an
additive Haar measure and `1 ≤ p ≤ ∞`, then for every `β < 1 - n/p` the Hölder representative gives
a compact operator `W^{1,p}(Ω) → C^{0,β}(closure Ω)`. The bound on `β` forces `n < p`, and at
`p = ∞` it reads `β < 1`. -/
theorem W1p.exists_isCompactOperator_holder_of_isLipschitzDomain {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F)) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < 1 - finrank ℝ F / p) :
    ∃ T : W1p mu Ω p →L[ℝ] HolderSpace β (closure (Ω : Set F)) ℝ,
      IsCompactOperator T ∧
        ∀ u, ∀ᵐ x ∂mu, ∀ hx : x ∈ Ω, T u ⟨x, subset_closure hx⟩ = W1p.value u x := by
  obtain ⟨X, hX, _⟩ := W1p.exists_extensionL_of_isLipschitzDomain (mu := mu) (p := p) hΩ hb
  exact W1p.exists_isCompactOperator_holder_of_restrictL_comp_eq_id hb.isCompact_closure hX hβ

/-- **Continuous representatives up to the boundary of a Euclidean Lipschitz domain.** If `Ω` is a
bounded Lipschitz domain in a finite-dimensional real inner product space of dimension `n` with an
additive Haar measure `μ` and `n < p ≤ ∞`, then every `u ∈ W^{1,p}(Ω)` agrees `μ`-almost
everywhere on `Ω` with a function continuous on `closure Ω`. -/
theorem W1p.exists_continuousOn_closure_ae_eq_of_isLipschitzDomain {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : (finrank ℝ F : ℝ≥0∞) < p) (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) (u : W1p mu Ω p) :
    ∃ f : F → ℝ, ContinuousOn f (closure (Ω : Set F)) ∧
      W1p.value u =ᵐ[mu.restrict (Ω : Set F)] f := by
  obtain ⟨X, hX, _⟩ := W1p.exists_extensionL_of_isLipschitzDomain (mu := mu) (p := p) hΩ hb
  exact W1p.exists_continuousOn_closure_ae_eq_of_restrictL_comp_eq_id hX hp u

/-- **The trace on a Euclidean Lipschitz domain is the boundary value of the continuous
representative.** If `Ω` is a bounded Lipschitz domain in a nontrivial finite-dimensional real
inner product space `F` of dimension `n` with an additive Haar measure `μ` and `n < p < ∞`, then
every `u ∈ W^{1,p}(Ω)` agrees `μ`-almost everywhere on `Ω` with a function continuous on
`closure Ω` whose restriction to the frontier is the trace
`TauCeti.W1p.frontierTraceOfIsLipschitzDomain u`, almost everywhere for surface measure. -/
theorem W1p.exists_continuousOn_frontierTraceOfIsLipschitzDomain_ae_eq [Nontrivial F] {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : (finrank ℝ F : ℝ≥0) < p) (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) (u : W1p mu Ω p) :
    ∃ f : F → ℝ, ContinuousOn f (closure (Ω : Set F)) ∧
      W1p.value u =ᵐ[mu.restrict (Ω : Set F)] f ∧
      W1p.frontierTraceOfIsLipschitzDomain ENNReal.coe_ne_top hΩ hb u
        =ᵐ[(μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (Ω : Set F))] f := by
  obtain ⟨f, hf, hu⟩ := W1p.exists_continuousOn_closure_ae_eq_of_isLipschitzDomain
    (by exact_mod_cast hp) hΩ hb u
  exact ⟨f, hf, hu,
    W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_continuousOn ENNReal.coe_ne_top hΩ hb hf hu⟩

end Intrinsic

section BoundedGradient

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {Ω : Opens F} {mu : Measure F} [mu.IsAddHaarMeasure]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **An essentially bounded gradient gives an essentially bounded function on a bounded
Lipschitz domain.** Let `Ω` be a bounded Lipschitz domain in a finite-dimensional real inner
product space `F`, let `μ` be an additive Haar measure on `F` and let `1 ≤ p`. If `u ∈ W^{1,p}(Ω)`
has its weak gradient in `L^∞(Ω)`, then its value lies in `L^∞(Ω)`. This is the case `q = ∞` of
`TauCeti.W1p.memLp_value_of_memLp_gradient_of_isLipschitzDomain`. -/
theorem W1p.memLp_value_top_of_memLp_gradient_top_of_isLipschitzDomain
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F)) {u : W1p mu Ω p}
    (hu : MemLp (W1p.gradient u) ⊤ (mu.restrict (Ω : Set F))) :
    MemLp (W1p.value u) ⊤ (mu.restrict (Ω : Set F)) := by
  have : IsFiniteMeasure (mu.restrict (Ω : Set F)) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  -- With `r = n + 1 > n`, the gradient lies in `L^r(Ω)`, hence so does the value, and `u` has a
  -- representative in `W^{1,r}(Ω)`. Morrey's embedding makes it continuous on the compact set
  -- `closure Ω`, hence bounded.
  have : Fact (1 ≤ ((finrank ℝ F + 1 : ℝ≥0) : ℝ≥0∞)) := ⟨by simp⟩
  have hgr : MemLp (W1p.gradient u) (finrank ℝ F + 1 : ℝ≥0) (mu.restrict (Ω : Set F)) :=
    hu.mono_exponent le_top
  obtain ⟨w, hwv, -⟩ := W1p.exists_value_gradient_ae_eq_of_memLp u
    (W1p.memLp_value_of_memLp_gradient_of_isLipschitzDomain ENNReal.coe_ne_top hΩ hb hgr) hgr
  obtain ⟨f, hf, hwf⟩ :=
    W1p.exists_continuousOn_closure_ae_eq_of_isLipschitzDomain
      (by exact_mod_cast lt_add_one (finrank ℝ F)) hΩ hb w
  exact (hf.memLp_top_restrict_of_subset_isCompact hb.isCompact_closure Ω.isOpen.measurableSet
    subset_closure).ae_eq (hwf.symm.trans hwv)

end BoundedGradient

end TauCeti

end
