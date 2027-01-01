/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Trace.Density
public import TauCeti.Analysis.CStarAlgebra.Trace.Ideal
import TauCeti.Logic.Function.Extend
import TauCeti.Topology.Semicontinuity.Basic

/-!
# The closed domain of a trace

For a trace `τ` on a C⋆-algebra `B` (`TauCeti.IsTrace`), the norm closure `I_τ` of its domain
ideal `𝔪_τ` is a closed two-sided ideal (`TauCeti.IsTrace.closedDomain`), hence a C⋆-algebra in
its own right (`TwoSidedIdeal.nonUnitalCStarAlgebra`) whose order is that of `B`
(`TwoSidedIdeal.instStarOrderedRingOfIsClosed`). It is the least closed two-sided ideal
containing the finite part `𝔪_τ⁺` (`TauCeti.IsTrace.closedDomain_le_iff`), and also the closure of
the square-integrable elements `𝔫_τ` (`TauCeti.IsTrace.coe_closedDomain_eq_closure_sqIntegrable`),
since a closed ideal contains `x` as soon as it contains `x⋆x`.

The closed domain carries all the finite values of `τ`: `τ(x) = ∞` for every `x ∈ B₊ \ I_τ`
(`TauCeti.IsTrace.map_eq_top_of_notMem_closedDomain`), and the restriction of `τ` to `I_τ`, which
is a trace by `TauCeti.IsTrace.comp`, is densely defined
(`TauCeti.IsTrace.isDenselyDefined_comp_closedDomain`). When `τ` is lower semicontinuous, so is
its restriction (`LowerSemicontinuousOn.comp_nonUnitalStarAlgHom`), and the restriction is then
semifinite (`TauCeti.IsTrace.isSemifinite_comp_closedDomain`) by Dixmier's density criterion.
This reduces statements about lower semicontinuous traces to the densely defined case on `I_τ`.
The closed domain is all of `B` exactly when `τ` is densely defined
(`TauCeti.IsTrace.closedDomain_eq_top_iff`).

On the positive cone, `τ` is the extension by infinity of its restriction to `I_τ`
(`TauCeti.IsTrace.eqOn_extend_comp_closedDomain`), and `I_τ` is the only closed two-sided ideal for
which `τ` is the extension by infinity of a densely defined map
(`TauCeti.IsTrace.eq_closedDomain_of_eqOn_extend`). Conversely, the extension by infinity of a trace
on a closed two-sided ideal is a trace (`TauCeti.IsTrace.extend_coe_top`). Under this correspondence
lower semicontinuous traces belong to lower semicontinuous ones
(`TauCeti.IsTrace.lowerSemicontinuousOn_comp_closedDomain_iff`).

## Main definitions

* `TauCeti.IsTrace.closedDomain`: the closed two-sided ideal `I_τ`, the norm closure of `𝔪_τ`.

## Main results

* `TauCeti.IsTrace.closedDomain_le_iff`: `I_τ` is the least closed two-sided ideal containing
  `𝔪_τ⁺`.
* `TauCeti.IsTrace.coe_closedDomain_eq_closure_sqIntegrable`: `I_τ` is the closure of `𝔫_τ`.
* `TauCeti.IsTrace.map_eq_top_of_notMem_closedDomain`: `τ = ∞` on `B₊ \ I_τ`.
* `TauCeti.mem_domain_comp_starAlgHom_iff`: the domain of the restriction of `τ` to a closed
  ideal `J ⊇ 𝔪_τ⁺` is `J ∩ 𝔪_τ`.
* `TauCeti.IsTrace.isDenselyDefined_comp_closedDomain`: the restriction of `τ` to `I_τ` is
  densely defined.
* `TauCeti.IsTrace.isSemifinite_comp_closedDomain`: for lower semicontinuous `τ`, the restriction
  of `τ` to `I_τ` is semifinite.
* `TauCeti.IsTrace.closedDomain_eq_top_iff`: `I_τ = B` iff `τ` is densely defined.
* `TauCeti.IsTrace.eqOn_extend_comp_closedDomain`: on `B₊`, `τ` is the extension by infinity of its
  restriction to `I_τ`.
* `TauCeti.IsTrace.lowerSemicontinuousOn_comp_closedDomain_iff`: the restriction of `τ` to `I_τ` is
  lower semicontinuous iff `τ` is.
* `TauCeti.IsTrace.eq_closedDomain_of_eqOn_extend`: if `τ` is, on `B₊`, the extension by infinity of
  a densely defined map on `I`, then `I = I_τ`.

## References

* Jacques Dixmier, *Traces sur les C*-algèbres*, Ann. Inst. Fourier (Grenoble) 13 (1963),
  219–262. Chapitre I: Définition 2, p. 224; Remarque 3, pp. 227–228.
-/

public section

open scoped ENNReal NNReal
open Topology

namespace TauCeti

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {τ : B → ℝ≥0∞}

namespace IsTrace

/-- The **closed domain** `I_τ` of a trace: the norm closure of its domain ideal `𝔪_τ`, a closed
two-sided ideal of `B`. -/
def closedDomain (hτ : IsTrace τ) : TwoSidedIdeal B :=
  hτ.domainIdeal.topologicalClosure

@[simp]
theorem coe_closedDomain (hτ : IsTrace τ) :
    (hτ.closedDomain : Set B) = closure (domain τ : Set B) := by
  rw [closedDomain, TwoSidedIdeal.coe_topologicalClosure, coe_domainIdeal]

@[simp]
theorem mem_closedDomain (hτ : IsTrace τ) {x : B} :
    x ∈ hτ.closedDomain ↔ x ∈ closure (domain τ : Set B) := by
  rw [← SetLike.mem_coe, coe_closedDomain]

/-- The closed domain is closed; this makes it a C⋆-algebra
(`TwoSidedIdeal.nonUnitalCStarAlgebra`). -/
instance isClosed_closedDomain (hτ : IsTrace τ) : IsClosed (hτ.closedDomain : Set B) :=
  hτ.domainIdeal.isClosed_topologicalClosure

theorem domain_subset_closedDomain (hτ : IsTrace τ) : (domain τ : Set B) ⊆ hτ.closedDomain :=
  fun _ hx ↦ hτ.domainIdeal.le_topologicalClosure (hτ.mem_domainIdeal.2 hx)

theorem finitePart_subset_closedDomain (hτ : IsTrace τ) : finitePart τ ⊆ hτ.closedDomain :=
  finitePart_subset_domain.trans hτ.domain_subset_closedDomain

/-- The square-integrable elements `𝔫_τ` lie in the closed domain: `x⋆x ∈ 𝔪_τ ⊆ I_τ`, and a
closed ideal of a C⋆-algebra contains `x` once it contains `x⋆x`. -/
theorem sqIntegrable_subset_closedDomain (hτ : IsTrace τ) :
    sqIntegrable τ ⊆ hτ.closedDomain := fun _ hx ↦
  hτ.closedDomain.mem_of_star_mul_self_mem_of_isClosed
    (hτ.domain_subset_closedDomain (star_mul_self_mem_domain hx))

/-- **The closed domain is the closure of `𝔫_τ`**, as well as of `𝔪_τ`. -/
theorem coe_closedDomain_eq_closure_sqIntegrable (hτ : IsTrace τ) :
    (hτ.closedDomain : Set B) = closure (sqIntegrable τ) := by
  refine subset_antisymm ?_ ?_
  · rw [coe_closedDomain]
    exact closure_mono hτ.domain_subset_sqIntegrable
  · exact closure_minimal hτ.sqIntegrable_subset_closedDomain hτ.isClosed_closedDomain

omit [StarOrderedRing B] in
/-- A closed two-sided ideal of `B` containing the finite part `𝔪_τ⁺` contains the domain
`𝔪_τ`, since a closed ideal of a C⋆-algebra is a complex subspace. -/
theorem _root_.TauCeti.domain_subset_of_finitePart_subset {J : TwoSidedIdeal B}
    [IsClosed (J : Set B)] (hJ : finitePart τ ⊆ J) : (domain τ : Set B) ⊆ J := by
  rw [domain_def, ← J.coe_toSubmodule]
  exact Submodule.span_le.2 (by rwa [J.coe_toSubmodule])

/-- **Universal property of the closed domain**: `I_τ` is the least closed two-sided ideal of `B`
containing the finite part `𝔪_τ⁺`. -/
theorem closedDomain_le_iff (hτ : IsTrace τ) {J : TwoSidedIdeal B} [hJ : IsClosed (J : Set B)] :
    hτ.closedDomain ≤ J ↔ finitePart τ ⊆ J := by
  rw [closedDomain, TwoSidedIdeal.topologicalClosure_le_iff _ _ hJ, ← SetLike.coe_subset_coe,
    coe_domainIdeal]
  exact ⟨finitePart_subset_domain.trans, domain_subset_of_finitePart_subset⟩

/-- **A trace is infinite off its closed domain**: `τ(x) = ∞` for every `x ∈ B₊ \ I_τ`. -/
theorem map_eq_top_of_notMem_closedDomain (hτ : IsTrace τ) {x : B} (hx : 0 ≤ x)
    (hxI : x ∉ hτ.closedDomain) : τ x = ∞ := by
  by_contra h
  exact hxI (hτ.finitePart_subset_closedDomain (mem_finitePart.2 ⟨hx, lt_top_iff_ne_top.2 h⟩))

/-- The closed domain is all of `B` exactly when the trace is densely defined. -/
theorem closedDomain_eq_top_iff (hτ : IsTrace τ) : hτ.closedDomain = ⊤ ↔ IsDenselyDefined τ := by
  rw [hτ.isDenselyDefined_iff_dense_domain, dense_iff_closure_eq, ← coe_closedDomain,
    ← TwoSidedIdeal.coe_top, SetLike.coe_set_eq]

/-- The domain of the restriction of `τ` to a closed two-sided ideal `J ⊇ 𝔪_τ⁺` consists of the
elements of `J` lying in the domain `𝔪_τ` of `τ`. -/
theorem _root_.TauCeti.mem_domain_comp_starAlgHom_iff {J : TwoSidedIdeal B} [IsClosed (J : Set B)]
    (hJ : finitePart τ ⊆ J) {x : J} :
    x ∈ domain (τ ∘ J.starAlgHom) ↔ (x : B) ∈ domain τ := by
  refine ⟨fun hx ↦ by simpa using map_mem_domain J.starAlgHom hx, fun hx ↦ ?_⟩
  -- The inclusion maps the finite part of the restriction onto `𝔪_τ⁺`, hence span onto span.
  have himage : finitePart τ ⊆ (J.starAlgHom : J →ₗ[ℂ] B) '' finitePart (τ ∘ J.starAlgHom) := by
    intro y hy
    obtain ⟨hy₀, hyτ⟩ := mem_finitePart.1 hy
    exact ⟨⟨y, hJ hy⟩, mem_finitePart.2 ⟨Subtype.coe_le_coe.1 (by simpa using hy₀),
      by simpa using hyτ⟩, by simp⟩
  rw [domain_def] at hx ⊢
  exact (Submodule.apply_mem_span_image_iff_mem_span
    (f := (J.starAlgHom : J →ₗ[ℂ] B)) J.starAlgHom_injective).1
    (by simpa using Submodule.span_mono himage hx)

/-- **Reduction to the closed domain**: the restriction of a trace to its closed domain `I_τ` is
densely defined. -/
theorem isDenselyDefined_comp_closedDomain (hτ : IsTrace τ) :
    IsDenselyDefined (τ ∘ hτ.closedDomain.starAlgHom) := by
  refine (hτ.comp hτ.closedDomain.starAlgHom).isDenselyDefined_iff_dense_domain.2 ?_
  refine Topology.IsInducing.subtypeVal.dense_iff.2 fun x ↦ ?_
  refine closure_mono (fun y hy ↦ ?_) (hτ.mem_closedDomain.1 x.property)
  exact ⟨⟨y, hτ.domain_subset_closedDomain hy⟩,
    (mem_domain_comp_starAlgHom_iff hτ.finitePart_subset_closedDomain).2 hy, rfl⟩

/-- For a lower semicontinuous trace, the restriction to the closed domain `I_τ` is semifinite,
by Dixmier's density criterion (Dixmier 1963, Remarque 3, pp. 227–228). -/
theorem isSemifinite_comp_closedDomain (hτ : IsTrace τ)
    (hlsc : LowerSemicontinuousOn τ {x | 0 ≤ x}) :
    IsSemifinite (τ ∘ hτ.closedDomain.starAlgHom) :=
  (hτ.comp hτ.closedDomain.starAlgHom).isSemifinite_of_isDenselyDefined
    (hlsc.comp_nonUnitalStarAlgHom hτ.closedDomain.starAlgHom)
    hτ.isDenselyDefined_comp_closedDomain

/-- A trace is, on the positive cone, the extension by infinity of its restriction to its closed
domain. -/
theorem eqOn_extend_comp_closedDomain (hτ : IsTrace τ) :
    Set.EqOn (Function.extend ((↑) : hτ.closedDomain → B) (τ ∘ hτ.closedDomain.starAlgHom) ⊤) τ
      {x | 0 ≤ x} := by
  rw [TwoSidedIdeal.coe_starAlgHom]
  refine Function.eqOn_extend_comp_of_forall_notMem_range fun x hx hxI ↦ ?_
  rw [Subtype.range_coe] at hxI
  exact hτ.map_eq_top_of_notMem_closedDomain hx hxI

/-- The restriction of a trace to its closed domain is lower semicontinuous on the positive cone iff
the trace is. -/
theorem lowerSemicontinuousOn_comp_closedDomain_iff (hτ : IsTrace τ) :
    LowerSemicontinuousOn (τ ∘ hτ.closedDomain.starAlgHom) {x | 0 ≤ x} ↔
      LowerSemicontinuousOn τ {x | 0 ≤ x} :=
  have hcl := hτ.isClosed_closedDomain.isClosedEmbedding_subtypeVal
  ⟨fun h x hx ↦ LowerSemicontinuousWithinAt.congr_of_eventuallyEq
    (hcl.lowerSemicontinuousOn_extend_top_iff.2 h x hx) hx
    hτ.eqOn_extend_comp_closedDomain.eventuallyEq_nhdsWithin,
    fun h ↦ h.comp_nonUnitalStarAlgHom _⟩

/-- **Uniqueness of the closed domain.** If a trace `τ` is, on the positive cone, the extension by
infinity of a densely defined map `σ` on a closed two-sided ideal `I`, then `I` is the closed domain
of `τ`. -/
theorem eq_closedDomain_of_eqOn_extend (hτ : IsTrace τ) {I : TwoSidedIdeal B}
    [IsClosed (I : Set B)] {σ : I → ℝ≥0∞} (hd : IsDenselyDefined σ)
    (h : Set.EqOn (Function.extend ((↑) : I → B) σ ⊤) τ {x | 0 ≤ x}) : I = hτ.closedDomain := by
  have hfin : finitePart τ = (↑) '' finitePart σ := by
    rw [← finitePart_extend_coe_top]
    ext y
    simp only [mem_finitePart]
    exact and_congr_right fun hy ↦ by rw [h hy]
  refine le_antisymm (fun x hx ↦ ?_) (hτ.closedDomain_le_iff.2 ?_)
  · have hdom : (↑) '' (domain σ : Set I) ⊆ (domain τ : Set B) := by
      rintro _ ⟨z, hz, rfl⟩
      rw [domain_def, hfin, ← finitePart_extend_coe_top, ← domain_def, domain_extend_coe_top]
      exact Submodule.mem_map.2 ⟨z, hz, by simp⟩
    exact hτ.mem_closedDomain.2 <| closure_mono hdom <|
      (image_closure_subset_closure_image continuous_subtypeVal) ⟨⟨x, hx⟩, hd.dense_domain _, rfl⟩
  · rw [hfin]
    rintro _ ⟨y, -, rfl⟩
    exact y.property

end IsTrace

end TauCeti
