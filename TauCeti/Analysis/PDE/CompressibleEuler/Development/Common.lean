/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.Development.Maximal
import TauCeti.Analysis.PDE.CompressibleEuler.CausalCurve.CausalPast
import TauCeti.Analysis.PDE.CompressibleEuler.DomainOfDependence.Monotone
import TauCeti.Analysis.PDE.CompressibleEuler.DomainOfDependence.Openness
import TauCeti.Analysis.PDE.CompressibleEuler.SymbolCone
import TauCeti.Analysis.PDE.SymmetricHyperbolic.DomainOfDependence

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

If the data extend to a solution on a larger domain `O`, the domain of dependence of the data in
`O` is a development, and it is the largest one contained in `O`. For `O = [t₀, ∞) × ℝⁿ` it is the
unique maximal development.

## Main results

* `TauCeti.CompressibleEuler.EquationOfState.IsSolution.eqOn_causalPast`: uniqueness on causal
  pasts for the compressible Euler equations.
* `TauCeti.CompressibleEuler.EquationOfState.IsDevelopment.restrict`: restriction of a development
  to a past-closed domain, and `IsDevelopment.inter_fst_lt`, truncation in time.
* `TauCeti.CompressibleEuler.EquationOfState.maximalCommonDevelopment`: the maximal common
  development; `Development.instSemilatticeInf` is the resulting meet of developments.
* `TauCeti.CompressibleEuler.EquationOfState.compatible_iff`: characterisations of compatibility.
* `TauCeti.CompressibleEuler.EquationOfState.isGreatest_development_of_subset`: the largest
  development contained in the domain of a given solution.
* `TauCeti.CompressibleEuler.EquationOfState.isGreatest_development_of_solution`: the criterion for
  uniqueness of the maximal development.

## References

* D. Christodoulou and S. Miao, *Compressible Flow and Euler's Equations*, Surveys of Modern
  Mathematics 9, 2014, arXiv:1212.2867: developments of initial data.
* F. C. Eperon, H. S. Reall and J. J. Sbierski, *Predictability of subluminal and superluminal wave
  equations*, Comm. Math. Phys. 368 (2019), arXiv:1802.03020: common developments and the uniqueness
  criterion for quasilinear wave equations.
-/

public section

open Set Filter Topology

namespace TauCeti.CompressibleEuler.EquationOfState

variable {n : ℕ} {e : EquationOfState} {t₀ : ℝ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
  {S : Set (EuclideanSpace ℝ (Fin n))}
  {Ubar : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
  {D D₁ D₂ O : Set (ℝ × EuclideanSpace ℝ (Fin n))}
  {U U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
  {p : ℝ × EuclideanSpace ℝ (Fin n)}

/-! ### Uniqueness on causal pasts -/

/-- **Uniqueness on causal pasts for the compressible Euler equations.** Let `U₁` be a classical
solution on a half-space domain `D`, and let `p` lie in the domain of dependence in `D` of
`{t₀} × S`, with `S` open, for the sound cones of `U₁`. Let `U₂` be a classical solution on a
half-space domain `O` containing the causal past of `p` in `D`. If `U₁ = U₂` at the points of
`{t₀} × S` in `O`, then `U₁ = U₂` on the causal past of `p`. -/
theorem IsSolution.eqOn_causalPast (h₁ : e.IsSolution D U₁) (h₂ : e.IsSolution O U₂)
    (hD : IsHalfSpaceDomain t₀ D) (hO : IsHalfSpaceDomain t₀ O) (hS : IsOpen S)
    (hdata : ∀ x ∈ S, (t₀, x) ∈ O → U₁ (t₀, x) = U₂ (t₀, x))
    (hp : p ∈ futureDomainOfDependence (e.acousticalCone U₁) D ({t₀} ×ˢ S))
    (hpO : causalPast (e.acousticalCone U₁) D p ⊆ O) :
    EqOn U₁ U₂ (causalPast (e.acousticalCone U₁) D p) := by
  have hκ : e.acousticalConeMap n ∘ (fun q ↦ stateEquiv n (U₁ q)) = e.acousticalCone U₁ :=
    funext fun q ↦ by simp
  rw [← hκ] at hp hpO ⊢
  have h := QuasilinearSystem.eqOn_causalPast (Q := e.quasilinearSystem n)
    (U₂ := fun q ↦ stateEquiv n (U₂ q))
    (by simpa only [quasilinearSystem_domain] using continuousOn_acousticalConeMap)
    (fun U hU ↦ dominates_acousticalConeMap (by simpa only [quasilinearSystem_domain] using hU))
    hD hO (isClassicalSolution_quasilinearSystem_iff.2 h₁)
    (isClassicalSolution_quasilinearSystem_iff.2 h₂) hS
    (fun x hx hxO ↦ congrArg _ (hdata x hx hxO)) hp hpO
  exact fun q hq ↦ (stateEquiv n).injective (h hq)

namespace IsDevelopment

/-- Each point of a development depends on the data. -/
theorem mem_futureDomainOfDependence (h : e.IsDevelopment t₀ Λ S Ubar D U) (hp : p ∈ D) :
    p ∈ futureDomainOfDependence (e.acousticalCone U) D ({t₀} ×ˢ S) :=
  h.futureDomainOfDependence_eq.symm ▸ hp

/-- **A development agrees with every solution with the same data on a larger domain.** Let `(D, U)`
be a development, and let `U'` be a classical solution on a half-space domain `O ⊇ D` which attains
the data. Then `U = U'` on `D`. -/
theorem eqOn_of_subset (h : e.IsDevelopment t₀ Λ S Ubar D U)
    {U' : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (hO : IsHalfSpaceDomain t₀ O) (hU' : e.IsSolution O U') (hDO : D ⊆ O)
    (hdata : ∀ x ∈ S, U' (t₀, x) = Ubar x) : EqOn U U' D := fun _ hp ↦
  h.isSolution.eqOn_causalPast hU' h.isHalfSpaceDomain hO h.isInitialData.isOpen
    (fun x hx _ ↦ (h.apply_initial x hx).trans (hdata x hx).symm)
    (h.mem_futureDomainOfDependence hp)
    (CompressibleEuler.causalPast_subset.trans hDO) (self_mem_causalPast.2 hp)

/-- Two developments of the same data, one of which has the larger domain, agree on the smaller
domain. -/
theorem eqOn_of_domain_subset (h₁ : e.IsDevelopment t₀ Λ S Ubar D₁ U₁)
    (h₂ : e.IsDevelopment t₀ Λ S Ubar D₂ U₂) (h : D₁ ⊆ D₂) : EqOn U₁ U₂ D₁ :=
  h₁.eqOn_of_subset h₂.isHalfSpaceDomain h₂.isSolution h h₂.apply_initial

/-! ### Past-closed truncations -/

/-- **Past-closed truncation.** A development restricts to a development on each `Λ`-invariant
half-space domain `D' ⊆ D` which contains the causal pasts of its points; the data are restricted to
the initial slice of `D'`. -/
theorem restrict (h : e.IsDevelopment t₀ Λ S Ubar D U)
    {D' : Set (ℝ × EuclideanSpace ℝ (Fin n))} {S' : Set (EuclideanSpace ℝ (Fin n))}
    (hD' : IsHalfSpaceDomain t₀ D') (hΛ : ∀ l ∈ Λ, ∀ q ∈ D', (q.1, q.2 + l) ∈ D')
    (hS' : D' ∩ {t₀} ×ˢ univ = {t₀} ×ˢ S') (hsub : D' ⊆ D)
    (hpast : ∀ q ∈ D', causalPast (e.acousticalCone U) D q ⊆ D') :
    e.IsDevelopment t₀ Λ S' Ubar D' U where
  isHalfSpaceDomain := hD'
  add_mem := hΛ
  inter_initialSlice := hS'
  isSolution := h.isSolution.mono hD'.uniqueDiffOn hsub
  apply_add l hl q hq := h.apply_add l hl q (hsub hq)
  apply_initial x hx := by
    have hx' : (t₀, x) ∈ D' ∩ {t₀} ×ˢ univ := hS' ▸ ⟨rfl, hx⟩
    exact h.apply_initial x (h.mem_initial_iff.1 (hsub hx'.1))
  futureDomainOfDependence_eq := by
    refine futureDomainOfDependence_subset.antisymm fun p hp ↦ ?_
    have hp' := futureDomainOfDependence_inter_subset hsub hpast
      ⟨h.mem_futureDomainOfDependence (hsub hp), hp⟩
    refine CompressibleEuler.mem_futureDomainOfDependence.2 ⟨hp, fun J x hx hinext ↦ ?_⟩
    obtain ⟨t, ht, htS, htD'⟩ :=
      (CompressibleEuler.mem_futureDomainOfDependence.1 hp').2 J x hx hinext
    exact ⟨t, ht, hS' ▸ ⟨htD', htS.1, mem_univ _⟩⟩

/-- **Truncation in time.** The part of a development before a time `T > t₀` is a development of the
same data. For `T ≤ t₀` this part is empty, and it is a development only of the empty data. -/
theorem inter_fst_lt (h : e.IsDevelopment t₀ Λ S Ubar D U) {T : ℝ} (hT : t₀ < T) :
    e.IsDevelopment t₀ Λ S Ubar (D ∩ {q | q.1 < T}) U := by
  refine h.restrict (h.isHalfSpaceDomain.inter_isOpen (isOpen_lt continuous_fst continuous_const))
    (fun l hl q hq ↦ ⟨h.add_mem l hl q hq.1, hq.2⟩) ?_ inter_subset_left
    fun q hq r hr ↦ ⟨CompressibleEuler.causalPast_subset hr,
      (fst_le_of_mem_causalPast hr).trans_lt hq.2⟩
  rw [← h.inter_initialSlice]
  ext q
  simp only [mem_inter_iff, mem_ofPred_eq, mem_prod, mem_singleton_iff, mem_univ, and_true]
  exact ⟨fun hq ↦ ⟨hq.1.1, hq.2⟩, fun hq ↦ ⟨⟨hq.1, hq.2 ▸ hT⟩, hq.2⟩⟩

end IsDevelopment

/-! ### The maximal common development -/

section Common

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
    have hiff (r : ℝ × EuclideanSpace ℝ (Fin n)) : r + (0, l) ∈ D₁ ↔ r ∈ D₁ := by
      refine ⟨fun hr ↦ ?_, fun hr ↦ by simpa [Prod.add_def] using h₁.add_mem l hl r hr⟩
      simpa using h₁.add_mem (-l) (Λ.neg_mem hl) _ hr
    have hq' := (add_mem_causalPast_add_iff (κ := e.acousticalCone U₁) (D := D₁) (p := p)
      (q := q - (0, l)) (b := (0, l)) (fun r hr ↦ by
        have := h₁.apply_add l hl r hr
        simp only [acousticalCone_apply, Prod.add_def, add_zero, this]) hiff).1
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
    (h : e.IsDevelopment t₀ Λ S Ubar D U) (hD₁ : D ⊆ D₁) (hU : EqOn U₁ U D) (hD₂ : D ⊆ D₂) :
    D ⊆ {p ∈ D₁ | causalPast (e.acousticalCone U₁) D₁ p ⊆ D₂} := fun _ hp ↦
  ⟨hD₁ hp, (h.causalPast_subset h₁.isHalfSpaceDomain.subset hU hp).trans hD₂⟩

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
        e.IsDevelopment t₀ Λ S Ubar D U → D ⊆ D₁ → EqOn U₁ U D → D ⊆ D₂ → EqOn U₂ U D →
        D ⊆ {p ∈ D₁ | causalPast (e.acousticalCone U₁) D₁ p ⊆ D₂} :=
  ⟨eqOn_common h₁ h₂, (common_subset h₁ h₂).antisymm (common_subset h₂ h₁),
    isDevelopment_common h₁ h₂, fun _ _ h hD₁ hU hD₂ _ ↦ subset_common h₁ h hD₁ hU hD₂⟩

namespace Development

variable {d₁ d₂ : e.Development t₀ Λ S Ubar}

/-- **Developments of the same data are ordered by their domains.** -/
theorem le_iff_domain_subset : d₁ ≤ d₂ ↔ d₁.domain ⊆ d₂.domain :=
  ⟨fun h ↦ (le_iff.1 h).1, fun h ↦
    le_iff.2 ⟨h, (d₁.isDevelopment.eqOn_of_domain_subset d₂.isDevelopment h).symm⟩⟩

/-- The domain of a development determines it. -/
theorem domain_injective :
    Function.Injective (domain : e.Development t₀ Λ S Ubar → Set (ℝ × EuclideanSpace ℝ (Fin n))) :=
  fun _ _ h ↦ (le_iff_domain_subset.2 h.subset).antisymm (le_iff_domain_subset.2 h.superset)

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
      (le_iff.1 h₁).1 (le_iff.1 h₁).2 (le_iff.1 h₂).1 (le_iff.1 h₂).2

/-- The domain of the meet of two developments: the points of the first domain whose causal past
lies in the second domain. -/
theorem domain_inf (d₁ d₂ : e.Development t₀ Λ S Ubar) : (d₁ ⊓ d₂).domain =
    {p ∈ d₁.domain | causalPast (e.acousticalCone d₁.field) d₁.domain p ⊆ d₂.domain} :=
  IsDevelopment.domain_toDevelopment
    (maximalCommonDevelopment d₁.isDevelopment d₂.isDevelopment).2.2.1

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

/-- **Compatibility.** Two developments of the same data are compatible exactly when their maximal
common development lives on the whole intersection of their domains, and exactly when they have a
common extension. -/
theorem compatible_iff (h₁ : e.IsDevelopment t₀ Λ S Ubar D₁ U₁)
    (h₂ : e.IsDevelopment t₀ Λ S Ubar D₂ U₂) :
    (EqOn U₁ U₂ (D₁ ∩ D₂) ↔ {p ∈ D₁ | causalPast (e.acousticalCone U₁) D₁ p ⊆ D₂} = D₁ ∩ D₂) ∧
      (EqOn U₁ U₂ (D₁ ∩ D₂) ↔ ∃ (D : Set (ℝ × EuclideanSpace ℝ (Fin n)))
        (U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ),
        e.IsDevelopment t₀ Λ S Ubar D U ∧ D₁ ⊆ D ∧ EqOn U U₁ D₁ ∧ D₂ ⊆ D ∧ EqOn U U₂ D₂) := by
  constructor
  · have hκ : EqOn (e.acousticalCone (D₁.indicator U₁)) (e.acousticalCone U₁) D₁ := fun q hq ↦ by
      simp only [acousticalCone_apply, indicator_of_mem hq]
    rw [← Development.compatible_toDevelopment_iff h₁ h₂, Development.compatible_iff_domain_inf,
      Development.domain_inf h₁.toDevelopment h₂.toDevelopment]
    simp only [IsDevelopment.domain_toDevelopment, IsDevelopment.field_toDevelopment,
      causalPast_congr hκ]
  · rw [← Development.compatible_toDevelopment_iff h₁ h₂, Development.compatible_iff_exists_le]
    constructor
    · rintro ⟨d, hd₁, hd₂⟩
      rw [← Development.toDevelopment_isDevelopment d,
        Development.toDevelopment_le_toDevelopment_iff] at hd₁ hd₂
      exact ⟨d.domain, d.field, d.isDevelopment, hd₁.1, hd₁.2, hd₂.1, hd₂.2⟩
    · rintro ⟨D, U, h, hD₁, hU₁, hD₂, hU₂⟩
      exact ⟨h.toDevelopment, (Development.toDevelopment_le_toDevelopment_iff _ _).2 ⟨hD₁, hU₁⟩,
        (Development.toDevelopment_le_toDevelopment_iff _ _).2 ⟨hD₂, hU₂⟩⟩

end Common

/-! ### Developments inside the domain of a solution -/

/-- A development contained in the domain `O` of a solution with the same data lies in the domain of
dependence of the data in `O`. -/
private theorem IsDevelopment.subset_futureDomainOfDependence
    (h : e.IsDevelopment t₀ Λ S Ubar D U₁) (hO : IsHalfSpaceDomain t₀ O) (hU : e.IsSolution O U)
    (hdata : ∀ x ∈ S, U (t₀, x) = Ubar x) (hDO : D ⊆ O) :
    D ⊆ futureDomainOfDependence (e.acousticalCone U) O ({t₀} ×ˢ S) := by
  have h' := h.congr (h.eqOn_of_subset hO hU hDO hdata).symm
  exact h'.futureDomainOfDependence_eq.symm.subset.trans 
    (futureDomainOfDependence_mono h.isHalfSpaceDomain hDO Subset.rfl)

/-- The domain of dependence of the data in the domain of a solution, without periods. -/
private theorem isDevelopment_bot (hO : IsHalfSpaceDomain t₀ O) (hU : e.IsSolution O U)
    (hS : IsOpen S) (hSO : {t₀} ×ˢ S ⊆ O) (hdata : ∀ x ∈ S, U (t₀, x) = Ubar x) :
    e.IsDevelopment t₀ ⊥ S Ubar
      (futureDomainOfDependence (e.acousticalCone U) O ({t₀} ×ˢ S)) U := by
  have hS₀ : {t₀} ×ˢ S ⊆ {t₀} ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))) :=
    prod_mono_right (subset_univ S)
  have hD := isHalfSpaceDomain_futureDomainOfDependence hO hU.continuousOn_acousticalCone
    (fun _ ↦ hU.acousticalCone_fst_pos) hS
  refine ⟨hD, by simp, ?_, hU.mono hD.uniqueDiffOn futureDomainOfDependence_subset, by simp, hdata,
    futureDomainOfDependence_futureDomainOfDependence hO.subset hS₀⟩
  refine Subset.antisymm (fun p hp ↦ causalPast_inter_singleton_prod_subset hO.subset hS₀ hp.1
    ⟨self_mem_causalPast.2 (futureDomainOfDependence_subset hp.1), hp.2⟩) fun p hp ↦
      ⟨mem_futureDomainOfDependence.2 ⟨hSO hp, fun J x hx _ ↦ ⟨p.1, hx.isGreatest.1, ?_⟩⟩, hS₀ hp⟩
  rwa [hx.apply_fst]

/-- **The largest development inside the domain of a solution.** Let the data `Ū` on the
`Λ`-invariant open set `S` be `Λ`-periodic, and let `U` be a classical solution, on a `Λ`-invariant
half-space domain `O` containing `{t₀} × S`, which attains the data. Then the domain of dependence
of `{t₀} × S` in `O`, for the sound cones of `U`, is with `U` a development, and it lies above every
development contained in `O`. No periodicity of `U` is assumed: it holds on the domain of dependence
by uniqueness. -/
theorem isGreatest_development_of_subset (hO : IsHalfSpaceDomain t₀ O)
    (hOΛ : ∀ l ∈ Λ, ∀ q ∈ O, (q.1, q.2 + l) ∈ O) (hU : e.IsSolution O U) (hS : IsOpen S)
    (hSΛ : ∀ l ∈ Λ, ∀ x ∈ S, x + l ∈ S) (hSO : {t₀} ×ˢ S ⊆ O)
    (hUbar : ∀ l ∈ Λ, ∀ x ∈ S, Ubar (x + l) = Ubar x) (hdata : ∀ x ∈ S, U (t₀, x) = Ubar x) :
    e.IsDevelopment t₀ Λ S Ubar
        (futureDomainOfDependence (e.acousticalCone U) O ({t₀} ×ˢ S)) U ∧
      ∀ (D : Set (ℝ × EuclideanSpace ℝ (Fin n)))
        (U' : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ),
        e.IsDevelopment t₀ Λ S Ubar D U' → D ⊆ O →
        D ⊆ futureDomainOfDependence (e.acousticalCone U) O ({t₀} ×ˢ S) ∧ EqOn U U' D := by
  refine ⟨?_, fun D U' h hDO ↦ ⟨h.subset_futureDomainOfDependence hO hU hdata hDO,
    (h.eqOn_of_subset hO hU hDO hdata).symm⟩⟩
  have hbot := isDevelopment_bot hO hU hS hSO hdata
  -- The translate of `U` by a period is a solution on `O` with the same data.
  have key (l) (hl : l ∈ Λ) (q) (hq : q ∈
      futureDomainOfDependence (e.acousticalCone U) O ({t₀} ×ˢ S)) :
      (q.1, q.2 + l) ∈ futureDomainOfDependence (e.acousticalCone U) O ({t₀} ×ˢ S) ∧
        U (q.1, q.2 + l) = U q := by
    have hadd (r : ℝ × EuclideanSpace ℝ (Fin n)) : r + (0, l) = (r.1, r.2 + l) := by
      simp [Prod.add_def]
    have hOl : (· + ((0 : ℝ), l)) ⁻¹' O = O := by
      ext r
      rw [mem_preimage, hadd]
      exact ⟨fun hr ↦ by simpa using hOΛ (-l) (Λ.neg_mem hl) _ hr, hOΛ l hl r⟩
    have hSl : (· + ((0 : ℝ), l)) ⁻¹' ({t₀} ×ˢ S) = {t₀} ×ˢ S := by
      ext r
      simp only [mem_preimage, hadd, mem_prod]
      exact and_congr_right fun _ ↦
        ⟨fun hr ↦ by simpa using hSΛ (-l) (Λ.neg_mem hl) _ hr, hSΛ l hl r.2⟩
    have hUl : e.IsSolution O fun q ↦ U (q + (0, l)) := by
      simpa [hOl] using hU.comp_smul_add one_ne_zero ((0 : ℝ), l)
    have hdatal (x) (hx : x ∈ S) : U ((t₀, x) + (0, l)) = Ubar x := by
      rw [hadd, hdata _ (hSΛ l hl x hx), hUbar l hl x hx]
    have hpre := futureDomainOfDependence_comp_smul_add (κ := e.acousticalCone U) (D := O)
      (S := {t₀} ×ˢ S) one_pos ((0 : ℝ), l)
    simp only [one_smul, hOl, hSl] at hpre
    have hq' := hbot.subset_futureDomainOfDependence hO hUl hdatal
      futureDomainOfDependence_subset hq
    rw [acousticalCone_comp, hpre, mem_preimage, hadd] at hq'
    refine ⟨hq', ?_⟩
    have := hbot.eqOn_of_subset hO hUl futureDomainOfDependence_subset hdatal hq
    simp only [hadd] at this
    exact this.symm
  exact { hbot with
    add_mem := fun l hl q hq ↦ (key l hl q hq).1
    apply_add := fun l hl q hq ↦ (key l hl q hq).2 }

/-- **A criterion for uniqueness of the maximal development.** Let the data `Ū` on the `Λ`-invariant
open set `S` be `Λ`-periodic. If they extend to a classical solution `U` on the whole half-space
`[t₀, ∞) × ℝⁿ`, then the domain of dependence of `{t₀} × S` in the half-space is with `U` a
development, and every development of the data lies below it. It is therefore the unique maximal
development. No bound on the sound speed or on the velocity of `U` is assumed. -/
theorem isGreatest_development_of_solution (hU : e.IsSolution (Ici t₀ ×ˢ univ) U) (hS : IsOpen S)
    (hSΛ : ∀ l ∈ Λ, ∀ x ∈ S, x + l ∈ S) (hUbar : ∀ l ∈ Λ, ∀ x ∈ S, Ubar (x + l) = Ubar x)
    (hdata : ∀ x ∈ S, U (t₀, x) = Ubar x) :
    e.IsDevelopment t₀ Λ S Ubar
        (futureDomainOfDependence (e.acousticalCone U) (Ici t₀ ×ˢ univ) ({t₀} ×ˢ S)) U ∧
      ∀ (D : Set (ℝ × EuclideanSpace ℝ (Fin n)))
        (U' : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ),
        e.IsDevelopment t₀ Λ S Ubar D U' →
        D ⊆ futureDomainOfDependence (e.acousticalCone U) (Ici t₀ ×ˢ univ) ({t₀} ×ˢ S) ∧
          EqOn U U' D := by
  obtain ⟨h, hmax⟩ := isGreatest_development_of_subset (isHalfSpaceDomain_Ici_prod_univ t₀)
    (fun _ _ _ hq ↦ ⟨hq.1, mem_univ _⟩) hU hS hSΛ
    (prod_mono (singleton_subset_iff.2 self_mem_Ici) (subset_univ S)) hUbar hdata
  exact ⟨h, fun D U' h' ↦ hmax D U' h' h'.isHalfSpaceDomain.subset⟩

end TauCeti.CompressibleEuler.EquationOfState
