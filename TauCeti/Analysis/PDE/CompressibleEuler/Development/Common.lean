/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.Development.Maximal
public import TauCeti.Analysis.PDE.CompressibleEuler.Development.Restriction
public import TauCeti.Analysis.PDE.CompressibleEuler.Development.Uniqueness
import TauCeti.Algebra.Group.Subgroup.Pointwise.Set
import TauCeti.Analysis.PDE.CompressibleEuler.CausalCurve.CausalPast
import TauCeti.Analysis.PDE.CompressibleEuler.DomainOfDependence.Uniqueness

/-!
# The maximal common development of two developments of the compressible Euler equations

Two classical solutions of the compressible Euler equations with the same data on an open set agree
on the causal past of each point which depends on these data for the sound cones of the first
solution, if the second solution is defined there. For two developments `(D₁, U₁)` and `(D₂, U₂)`
of the same data it follows that `U₁ = U₂` on the set

`W₁₂ = {p ∈ D₁ | J⁻(p) ⊆ D₂}`,

where `J⁻(p)` is the causal past of `p` in `D₁` for the sound cones of `U₁`. This set is symmetric
in the two developments and carries the largest development below both. In general it is smaller
than `D₁ ∩ D₂`; it is all of `D₁ ∩ D₂` exactly when the developments are compatible.

## Main results

* `TauCeti.CompressibleEuler.EquationOfState.maximalCommonDevelopment`: the maximal common
  development; `Development.instSemilatticeInf` is the resulting meet of developments.
* `TauCeti.CompressibleEuler.EquationOfState.eqOn_inter_iff_common_eq_inter`: compatibility in
  terms of the maximal common development.

## References

* D. Christodoulou and S. Miao, *Compressible Flow and Euler's Equations*, Surveys of Modern
  Mathematics 9, 2014, arXiv:1212.2867: developments of initial data.
* F. C. Eperon, H. S. Reall and J. J. Sbierski, *Predictability of subluminal and superluminal wave
  equations*, Comm. Math. Phys. 368 (2019), arXiv:1802.03020: common developments for
  quasilinear wave equations.
-/

public section

open Set Filter Topology

namespace TauCeti.CompressibleEuler.EquationOfState

variable {n : ℕ} {e : EquationOfState} {t₀ : ℝ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
  {S : Set (EuclideanSpace ℝ (Fin n))}
  {Ubar : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
  {D D₁ D₂ : Set (ℝ × EuclideanSpace ℝ (Fin n))}
  {U U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
  {p : ℝ × EuclideanSpace ℝ (Fin n)}

/-- The two developments agree on the causal pasts in `D₁` which lie in `D₂`. -/
private theorem eqOn_common (h₁ : e.IsDevelopment t₀ Λ S Ubar D₁ U₁)
    (h₂ : e.IsDevelopment t₀ Λ S Ubar D₂ U₂) :
    EqOn U₁ U₂ {p ∈ D₁ | causalPast (e.acousticalCone U₁) D₁ p ⊆ D₂} := fun _ hp ↦
  h₁.isSolution.eqOn_causalPast h₂.isSolution h₁.isHalfSpaceDomain h₂.isHalfSpaceDomain
    h₁.isInitialData.isOpen
    (fun x hx _ ↦ (h₁.apply_initial x hx).trans (h₂.apply_initial x hx).symm)
    (h₁.mem_futureDomainOfDependence hp.1) hp.2 (self_mem_causalPast.2 hp.1)

private theorem isDevelopment_common (h₁ : e.IsDevelopment t₀ Λ S Ubar D₁ U₁)
    (h₂ : e.IsDevelopment t₀ Λ S Ubar D₂ U₂) :
    e.IsDevelopment t₀ Λ S Ubar {p ∈ D₁ | causalPast (e.acousticalCone U₁) D₁ p ⊆ D₂} U₁ := by
  have hD₁ := h₁.isHalfSpaceDomain
  have hS₀ : {t₀} ×ˢ S ⊆ {t₀} ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))) :=
    prod_mono_right (subset_univ S)
  refine h₁.restrict (isHalfSpaceDomain_iff_mem_nhdsWithin.2
    ⟨fun p hp ↦ hD₁.subset hp.1, fun p hp ↦ ?_⟩) (fun l hl p hp ↦ ⟨h₁.add_mem l hl p hp.1, ?_⟩)
    ?_ (fun p hp ↦ hp.1) fun p hp q hq ↦
      ⟨causalPast_subset hq, (causalPast_subset_causalPast hq).trans hp.2⟩
  · obtain ⟨V, hV, hVD₂⟩ := isHalfSpaceDomain_def.1 h₂.isHalfSpaceDomain
    have hpV := hp.2.trans (hVD₂.subset.trans inter_subset_left)
    filter_upwards [hD₁.mem_nhdsWithin hp.1, nhdsWithin_le_nhds
      ((upperHemicontinuousAt_causalPast hD₁.isLocallyClosed hD₁.subset
        h₁.isSolution.continuousOn_acousticalCone hS₀
        (h₁.mem_futureDomainOfDependence hp.1)).forall_isOpen V hV hpV)] with q hq hqV
    exact ⟨hq, fun r hr ↦ hVD₂.superset ⟨hqV hr, hD₁.subset (causalPast_subset hr)⟩⟩
  · -- The causal past of the translate of `p` is the translate of the causal past of `p`.
    intro q hq
    have hq' := (add_mem_causalPast_add_iff (κ := e.acousticalCone U₁) (D := D₁) (p := p)
      (q := q - (0, l)) (b := (0, l)) (fun r hr ↦ by
        have := h₁.apply_add l hl r hr
        simp only [acousticalCone_apply, Prod.add_def, add_zero, this])
      (Set.ext_iff.1 (AddSubgroup.preimage_add_right_eq (H := (⊥ : AddSubgroup ℝ).prod Λ)
        (by rintro ⟨_, k⟩ ⟨rfl, hk⟩ r hr; simpa [Prod.add_def] using h₁.add_mem k hk r hr)
        ⟨zero_mem _, hl⟩))).1
      (by simpa [Prod.add_def] using hq)
    simpa using h₂.add_mem l hl _ (hp.2 hq')
  · ext ⟨t, x⟩
    simp only [mem_inter_iff, mem_ofPred_eq, mem_prod, mem_singleton_iff, mem_univ, and_true]
    constructor
    · rintro ⟨⟨hx, -⟩, rfl⟩
      exact ⟨rfl, h₁.mem_initial_iff.1 hx⟩
    · rintro ⟨rfl, hx⟩
      have hx₁ := h₁.mem_initial_iff.2 hx
      refine ⟨⟨hx₁, fun q hq ↦ ?_⟩, rfl⟩
      have hqS := causalPast_inter_singleton_prod_subset hD₁.subset hS₀
        (h₁.mem_futureDomainOfDependence hx₁) ⟨hq, le_antisymm (fst_le_of_mem_causalPast hq)
          (hD₁.le_fst (causalPast_subset hq)), mem_univ _⟩
      exact (h₂.inter_initialSlice.symm.subset hqS).1

private theorem common_subset (h₁ : e.IsDevelopment t₀ Λ S Ubar D₁ U₁)
    (h₂ : e.IsDevelopment t₀ Λ S Ubar D₂ U₂) :
    {p ∈ D₁ | causalPast (e.acousticalCone U₁) D₁ p ⊆ D₂} ⊆
      {p ∈ D₂ | causalPast (e.acousticalCone U₂) D₂ p ⊆ D₁} := fun _ hp ↦
  ⟨hp.2 (self_mem_causalPast.2 hp.1), ((isDevelopment_common h₁ h₂).causalPast_subset
    h₂.isHalfSpaceDomain.subset (eqOn_common h₁ h₂).symm hp).trans fun _ hq ↦ hq.1⟩

/-- A development below both of two developments lies below their maximal common development. -/
private theorem subset_common (h₁ : e.IsDevelopment t₀ Λ S Ubar D₁ U₁)
    (h : e.IsDevelopment t₀ Λ S Ubar D U) (hD₁ : D ⊆ D₁) (hD₂ : D ⊆ D₂) :
    D ⊆ {p ∈ D₁ | causalPast (e.acousticalCone U₁) D₁ p ⊆ D₂} := fun _ hp ↦
  ⟨hD₁ hp, (h.causalPast_subset h₁.isHalfSpaceDomain.subset
    (h.eqOn_of_domain_subset h₁ hD₁).symm hp).trans hD₂⟩

/-- **The maximal common development.** For two developments `(D₁, U₁)` and `(D₂, U₂)` of the same
data, let `W₁₂` be the set of points of `D₁` whose causal past in `D₁`, for the sound cones of `U₁`,
lies in `D₂`. Then `U₁ = U₂` on `W₁₂`, the set `W₁₂` is symmetric in the two developments, it is
with `U₁` a development, and it contains every development which lies below both. -/
theorem maximalCommonDevelopment (h₁ : e.IsDevelopment t₀ Λ S Ubar D₁ U₁)
    (h₂ : e.IsDevelopment t₀ Λ S Ubar D₂ U₂) :
    EqOn U₁ U₂ {p ∈ D₁ | causalPast (e.acousticalCone U₁) D₁ p ⊆ D₂} ∧
      {p ∈ D₁ | causalPast (e.acousticalCone U₁) D₁ p ⊆ D₂} =
        {p ∈ D₂ | causalPast (e.acousticalCone U₂) D₂ p ⊆ D₁} ∧
      e.IsDevelopment t₀ Λ S Ubar {p ∈ D₁ | causalPast (e.acousticalCone U₁) D₁ p ⊆ D₂} U₁ ∧
      ∀ (D : Set (ℝ × EuclideanSpace ℝ (Fin n)))
        (U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ),
        e.IsDevelopment t₀ Λ S Ubar D U → D ⊆ D₁ → D ⊆ D₂ →
        D ⊆ {p ∈ D₁ | causalPast (e.acousticalCone U₁) D₁ p ⊆ D₂} :=
  ⟨eqOn_common h₁ h₂, (common_subset h₁ h₂).antisymm (common_subset h₂ h₁),
    isDevelopment_common h₁ h₂, fun _ _ ↦ subset_common h₁⟩

namespace Development

variable {d₁ d₂ : e.Development t₀ Λ S Ubar}

/-- The developments of given data form a meet semilattice: the meet of two developments is their
maximal common development. -/
noncomputable instance instSemilatticeInf : SemilatticeInf (e.Development t₀ Λ S Ubar) where
  __ := instPartialOrder
  inf d₁ d₂ := (maximalCommonDevelopment d₁.isDevelopment d₂.isDevelopment).2.2.1.toDevelopment
  inf_le_left d₁ d₂ := le_iff_domain_subset.2 <| by
    rw [IsDevelopment.domain_toDevelopment]
    exact fun _ hp ↦ hp.1
  inf_le_right d₁ d₂ := le_iff_domain_subset.2 <| by
    rw [IsDevelopment.domain_toDevelopment]
    exact fun _ hp ↦ hp.2 (self_mem_causalPast.2 hp.1)
  le_inf d d₁ d₂ h₁ h₂ := le_iff_domain_subset.2 <| by
    rw [IsDevelopment.domain_toDevelopment]
    exact (maximalCommonDevelopment d₁.isDevelopment d₂.isDevelopment).2.2.2 _ _ d.isDevelopment
      (le_iff.1 h₁).1 (le_iff.1 h₂).1

/-- The domain of the meet of two developments: the points of the first domain whose causal past
lies in the second domain. -/
@[simp]
theorem domain_inf (d₁ d₂ : e.Development t₀ Λ S Ubar) : (d₁ ⊓ d₂).domain =
    {p ∈ d₁.domain | causalPast (e.acousticalCone d₁.field) d₁.domain p ⊆ d₂.domain} :=
  IsDevelopment.domain_toDevelopment
    (maximalCommonDevelopment d₁.isDevelopment d₂.isDevelopment).2.2.1

/-- The field of the meet of two developments is the field of the first one, extended by zero from
the domain of the meet. -/
@[simp]
theorem field_inf (d₁ d₂ : e.Development t₀ Λ S Ubar) :
    (d₁ ⊓ d₂).field = (d₁ ⊓ d₂).domain.indicator d₁.field := by
  rw [domain_inf]
  exact IsDevelopment.field_toDevelopment
    (maximalCommonDevelopment d₁.isDevelopment d₂.isDevelopment).2.2.1

/-- The field of the meet of two developments agrees with the field of the first one on the domain
of the meet. -/
theorem eqOn_field_inf_left (d₁ d₂ : e.Development t₀ Λ S Ubar) :
    EqOn (d₁ ⊓ d₂).field d₁.field (d₁ ⊓ d₂).domain :=
  (le_iff.1 inf_le_left).2.symm

/-- The field of the meet of two developments agrees with the field of the second one on the domain
of the meet. -/
theorem eqOn_field_inf_right (d₁ d₂ : e.Development t₀ Λ S Ubar) :
    EqOn (d₁ ⊓ d₂).field d₂.field (d₁ ⊓ d₂).domain :=
  (le_iff.1 inf_le_right).2.symm

/-- Two developments of the same data are compatible exactly when the domain of their maximal common
development is the intersection of their domains. -/
theorem compatible_iff_domain_inf :
    d₁.Compatible d₂ ↔ (d₁ ⊓ d₂).domain = d₁.domain ∩ d₂.domain := by
  constructor
  · intro h
    obtain ⟨d, hd₁, hd₂⟩ := compatible_iff_exists_le.1 h
    refine (subset_inter (le_iff.1 inf_le_left).1 (le_iff.1 inf_le_right).1).antisymm fun p hp ↦ ?_
    rw [domain_inf]
    refine ⟨hp.1, ?_⟩
    rw [causalPast_congr (κ' := e.acousticalCone d.field) fun q hq ↦ by
      simp only [acousticalCone_apply, (le_iff.1 hd₁).2 hq]]
    exact (causalPast_mono (le_iff.1 hd₁).1).trans (causalPast_subset_of_le hd₂ hp.2)
  · intro h
    rw [compatible_def, ← h, domain_inf]
    exact eqOn_common d₁.isDevelopment d₂.isDevelopment

end Development

/-- **Compatibility and the maximal common development.** Two developments of the same data agree on
the intersection of their domains exactly when their maximal common development lives on the whole
intersection. -/
theorem eqOn_inter_iff_common_eq_inter (h₁ : e.IsDevelopment t₀ Λ S Ubar D₁ U₁)
    (h₂ : e.IsDevelopment t₀ Λ S Ubar D₂ U₂) :
    EqOn U₁ U₂ (D₁ ∩ D₂) ↔
      {p ∈ D₁ | causalPast (e.acousticalCone U₁) D₁ p ⊆ D₂} = D₁ ∩ D₂ := by
  have hκ : EqOn (e.acousticalCone (D₁.indicator U₁)) (e.acousticalCone U₁) D₁ := fun q hq ↦ by
    simp only [acousticalCone_apply, indicator_of_mem hq]
  rw [← Development.compatible_toDevelopment_iff h₁ h₂, Development.compatible_iff_domain_inf,
    Development.domain_inf h₁.toDevelopment h₂.toDevelopment]
  simp only [IsDevelopment.domain_toDevelopment, IsDevelopment.field_toDevelopment,
    causalPast_congr hκ]

end TauCeti.CompressibleEuler.EquationOfState
