/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.Development.Basic
public import TauCeti.Analysis.PDE.CompressibleEuler.CausalPast
public import Mathlib.Order.Preorder.Chain
import Mathlib.Order.Zorn
import TauCeti.Analysis.PDE.CompressibleEuler.DomainOfDependence.Monotone

/-!
# Unions of developments and maximal developments of the compressible Euler equations

Developments of initial data for the compressible Euler equations are ordered by extension. If a
family of developments of the same data is pairwise compatible, that is, if any two of the
solutions agree on the common part of their domains, then the solutions glue to a solution on the
union of the domains. The union is again a development: a causal curve in the union which ends in
one of the domains stays there until it reaches the initial slice, so it starts from the data. It
is the least upper bound of the family. By Zorn's lemma every development therefore lies below a
maximal one.

A maximal development need not be unique, and two developments of the same data need not be
compatible.

## Main declarations

* `TauCeti.CompressibleEuler.EquationOfState.IsDevelopment.iUnion`: one field `U` which is a
  development of the data on `S i` over the domain `D i` for every `i` is a development of the data
  on `⋃ i, S i` over `⋃ i, D i`.
* `TauCeti.CompressibleEuler.EquationOfState.IsDevelopment.subset_futureDomainOfDependence`: the
  points of a development depend on the data in every larger set.
* `TauCeti.CompressibleEuler.EquationOfState.Development.sUnion`: the union of a nonempty pairwise
  compatible set of developments, and `isLUB_sUnion`, that it is the least upper bound.
* `TauCeti.CompressibleEuler.EquationOfState.Development.bddAbove_iff_pairwise_compatible` and
  `compatible_iff_exists_le`: a nonempty set of developments has an upper bound exactly when it is
  pairwise compatible. `TauCeti.CompressibleEuler.EquationOfState.eqOn_inter_iff_exists_extension`
  is the case of two developments in terms of pairs `(D, U)`.
* `TauCeti.CompressibleEuler.EquationOfState.exists_maximal_development`: every development lies
  below a maximal one.

## References

* D. Christodoulou and S. Miao, *Compressible Flow and Euler's Equations*, Surveys of Modern
  Mathematics 9, 2014, arXiv:1212.2867: the notion of a development of initial data. The assertion
  made there, that any two developments of the same data agree on the common part of their domains,
  does not hold in the present setting.
* F. C. Eperon, H. S. Reall and J. J. Sbierski, *Predictability of subluminal and superluminal wave
  equations*, Comm. Math. Phys. 368 (2019), arXiv:1802.03020: the analogous theory for quasilinear
  wave equations. See Remark 3.56 for the existence of maximal developments by Zorn's lemma and for
  their non-uniqueness, and Theorem 4.64 and Remark 4.67 for the agreement of two developments on
  the intersection of their domains.
-/

public section

open Set Topology

namespace TauCeti.CompressibleEuler.EquationOfState

variable {n : ℕ} {e : EquationOfState} {t₀ : ℝ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
  {S : Set (EuclideanSpace ℝ (Fin n))}
  {Ubar : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}

/-- **Unions of developments.** If the field `U` is, for every `i`, a development over the domain
`D i` of the data `Ū` on `S i`, then it is a development over the union of the domains of the data
on the union of the sets `S i`. -/
theorem IsDevelopment.iUnion {ι : Sort*} {S : ι → Set (EuclideanSpace ℝ (Fin n))}
    {D : ι → Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (h : ∀ i, e.IsDevelopment t₀ Λ (S i) Ubar (D i) U) :
    e.IsDevelopment t₀ Λ (⋃ i, S i) Ubar (⋃ i, D i) U := by
  have hD : IsHalfSpaceDomain t₀ (⋃ i, D i) := .iUnion fun i ↦ (h i).isHalfSpaceDomain
  refine ⟨hD, fun l hl q hq ↦ ?_, ?_, ?_, fun l hl q hq ↦ ?_, fun x hx ↦ ?_,
    futureDomainOfDependence_subset.antisymm fun p hp ↦ ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hq
    exact mem_iUnion_of_mem i ((h i).add_mem l hl q hi)
  · simp only [iUnion_inter, (h _).inter_initialSlice, prod_iUnion]
  · refine isSolution_of_forall_exists_mem_nhdsWithin fun q hq ↦ ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 hq
    exact ⟨D i, subset_iUnion D i, nhdsWithin_mono q hD.subset
      ((h i).isHalfSpaceDomain.mem_nhdsWithin hi), (h i).isSolution⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hq
    exact (h i).apply_add l hl q hi
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact (h i).apply_initial x hi
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    rw [← (h i).futureDomainOfDependence_eq] at hi
    exact futureDomainOfDependence_mono (h i).isHalfSpaceDomain (subset_iUnion D i)
      (prod_mono_right (subset_iUnion S i)) hi

/-- **Dependence in a larger set.** Let `(D, U)` be a development, and let `U'` be a field which
agrees with `U` on `D`. Then the points of `D` depend on the data in every set `D'` containing `D`,
for the acoustical cones of `U'`. -/
theorem IsDevelopment.subset_futureDomainOfDependence {D D' : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {U U' : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (h : e.IsDevelopment t₀ Λ S Ubar D U) (hU : EqOn U' U D) (hDD' : D ⊆ D') :
    D ⊆ futureDomainOfDependence (e.acousticalCone U') D' ({t₀} ×ˢ S) :=
  (h.congr hU).futureDomainOfDependence_eq.symm.subset.trans
    (futureDomainOfDependence_mono h.isHalfSpaceDomain hDD' Subset.rfl)

/-- **Causal pasts do not leave a development.** Let `(D, U)` be a development, let `U'` be a field
which agrees with `U` on `D`, and let `D'` be a subset of the half-space `[t₀, ∞) × ℝⁿ`, for example
a larger domain. Then the causal past in `D'` of a point of `D`, for the acoustical cones of `U'`,
is contained in `D`. -/
theorem IsDevelopment.causalPast_subset {D D' : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {U U' : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (h : e.IsDevelopment t₀ Λ S Ubar D U) (hD' : D' ⊆ Ici t₀ ×ˢ univ) (hU : EqOn U' U D)
    {p : ℝ × EuclideanSpace ℝ (Fin n)} (hp : p ∈ D) :
    causalPast (e.acousticalCone U') D' p ⊆ D := by
  refine causalPast_subset_of_mem_futureDomainOfDependence (S := {t₀} ×ˢ S) hD'
    h.isHalfSpaceDomain (prod_mono_right (subset_univ _)) ?_
  rwa [(h.congr hU).futureDomainOfDependence_eq]

namespace Development

open PartialSolution

variable {d d₁ d₂ : e.Development t₀ Λ S Ubar} {c : Set (e.Development t₀ Λ S Ubar)}

/-- **Causal pasts do not grow with a development.** If `d₁ ≤ d₂`, then the causal past in the
domain of `d₂` of a point of the domain of `d₁` is contained in the domain of `d₁`. -/
theorem causalPast_subset_of_le (h : d₁ ≤ d₂) {p : ℝ × EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ d₁.domain) :
    causalPast (e.acousticalCone d₂.field) d₂.domain p ⊆ d₁.domain :=
  d₁.isDevelopment.causalPast_subset d₂.isDevelopment.isHalfSpaceDomain.subset (le_iff.1 h).2 hp

/-! ### The union of a compatible family -/

open Classical in
/-- The value at a point of the fields of a set of developments: that of some development of the set
whose domain contains the point, and zero if there is none. -/
private noncomputable def glue (c : Set (e.Development t₀ Λ S Ubar))
    (q : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ × EuclideanSpace ℝ (Fin n) × ℝ :=
  if h : ∃ d ∈ c, q ∈ d.domain then h.choose.field q else 0

private theorem eqOn_glue (hc : c.Pairwise Compatible) (hd : d ∈ c) :
    EqOn (glue c) d.field d.domain := fun q hq ↦ by
  have h : ∃ d ∈ c, q ∈ d.domain := ⟨d, hd, hq⟩
  rw [glue, dite_eq_left h]
  exact compatible_def.1 (hc.forall₂ h.choose_spec.1 hd) ⟨h.choose_spec.2, hq⟩

private theorem isDevelopment_glue (hne : c.Nonempty) (hc : c.Pairwise Compatible) :
    e.IsDevelopment t₀ Λ S Ubar (⋃ d ∈ c, d.domain) (glue c) := by
  have := hne.to_subtype
  have h := IsDevelopment.iUnion fun d : c ↦ d.val.isDevelopment.congr (eqOn_glue hc d.property)
  rwa [iUnion_const, iUnion_subtype] at h

/-- The union of a nonempty set of pairwise compatible developments of the same data: its domain is
the union of the domains, and its field agrees with the field of each member on its domain. The
empty set has to be excluded, because its union has an empty initial slice. -/
noncomputable def sUnion (c : Set (e.Development t₀ Λ S Ubar)) (hne : c.Nonempty)
    (hc : c.Pairwise Compatible) : e.Development t₀ Λ S Ubar :=
  (isDevelopment_glue hne hc).toDevelopment

/-- The domain of the union of a compatible set of developments is the union of the domains. -/
@[simp]
theorem domain_sUnion (hne : c.Nonempty) (hc : c.Pairwise Compatible) :
    (sUnion c hne hc).domain = ⋃ d ∈ c, d.domain :=
  domain_ofIndicator _

/-- The field of the union of a compatible set of developments agrees with the field of each member
on its domain. -/
theorem eqOn_field_sUnion (hne : c.Nonempty) (hc : c.Pairwise Compatible) (hd : d ∈ c) :
    EqOn (sUnion c hne hc).field d.field d.domain := fun q hq ↦ by
  rw [sUnion, field_ofIndicator, indicator_of_mem (mem_biUnion hd hq)]
  exact eqOn_glue hc hd hq

/-- **The union of a compatible set of developments is its least upper bound.** -/
theorem isLUB_sUnion (hne : c.Nonempty) (hc : c.Pairwise Compatible) :
    IsLUB c (sUnion c hne hc) := by
  refine ⟨fun d hd ↦ le_iff.2 ⟨?_, eqOn_field_sUnion hne hc hd⟩,
    fun d hd ↦ le_iff.2 ⟨?_, fun q hq ↦ ?_⟩⟩
  · rw [domain_sUnion]
    exact subset_biUnion_of_mem (u := fun d : e.Development t₀ Λ S Ubar ↦ d.domain) hd
  · rw [domain_sUnion]
    exact iUnion₂_subset fun d' hd' ↦ (le_iff.1 (hd hd')).1
  · rw [domain_sUnion] at hq
    obtain ⟨d', hd', hq'⟩ := mem_iUnion₂.1 hq
    rw [eqOn_field_sUnion hne hc hd' hq', (le_iff.1 (hd hd')).2 hq']

/-- The union of a single development is that development. -/
@[simp]
theorem sUnion_singleton (d : e.Development t₀ Λ S Ubar) :
    sUnion {d} (singleton_nonempty d) (pairwise_singleton d _) = d :=
  (isLUB_sUnion _ _).unique isLUB_singleton

/-- A nonempty set of developments of the same data has an upper bound exactly when its members are
pairwise compatible. -/
theorem bddAbove_iff_pairwise_compatible (hne : c.Nonempty) :
    BddAbove c ↔ c.Pairwise Compatible :=
  ⟨fun ⟨_, hd⟩ _ h₁ _ h₂ _ ↦ compatible_of_le_of_le (hd h₁) (hd h₂),
    fun hc ↦ ⟨_, (isLUB_sUnion hne hc).1⟩⟩

/-- **Compatibility.** Two developments of the same data are compatible exactly when they have a
common extension. -/
theorem compatible_iff_exists_le : d₁.Compatible d₂ ↔ ∃ d, d₁ ≤ d ∧ d₂ ≤ d := by
  refine ⟨fun h ↦ ?_, fun ⟨d, h₁, h₂⟩ ↦ compatible_of_le_of_le h₁ h₂⟩
  obtain ⟨d, hd⟩ := (bddAbove_iff_pairwise_compatible (insert_nonempty d₁ {d₂})).2
    (pairwise_pair_of_symm_of_refl.2 h)
  exact ⟨d, hd (mem_insert _ _), hd (mem_insert_of_mem _ rfl)⟩

/-- The members of a chain of developments are pairwise compatible. -/
theorem pairwise_compatible_of_isChain (hc : IsChain (· ≤ ·) c) : c.Pairwise Compatible :=
  fun _ h₁ _ h₂ _ ↦ (hc.total h₁ h₂).elim (fun h ↦ compatible_of_le_of_le h le_rfl)
    fun h ↦ compatible_of_le_of_le le_rfl h

end Development

/-- **Compatibility and common extensions.** Two developments of the same data agree on the
intersection of their domains exactly when they have a common extension. -/
theorem eqOn_inter_iff_exists_extension
    {D₁ D₂ : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (h₁ : e.IsDevelopment t₀ Λ S Ubar D₁ U₁)
    (h₂ : e.IsDevelopment t₀ Λ S Ubar D₂ U₂) :
    EqOn U₁ U₂ (D₁ ∩ D₂) ↔ ∃ (D : Set (ℝ × EuclideanSpace ℝ (Fin n)))
      (U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ),
      e.IsDevelopment t₀ Λ S Ubar D U ∧ D₁ ⊆ D ∧ EqOn U U₁ D₁ ∧ D₂ ⊆ D ∧ EqOn U U₂ D₂ := by
  rw [← PartialSolution.compatible_ofIndicator_iff (h₁.congr eqOn_indicator)
    (h₂.congr eqOn_indicator), Development.compatible_iff_exists_le]
  constructor
  · rintro ⟨d, hd₁, hd₂⟩
    rw [PartialSolution.le_iff, PartialSolution.domain_ofIndicator,
      PartialSolution.field_ofIndicator] at hd₁ hd₂
    exact ⟨d.domain, d.field, d.isDevelopment, hd₁.1, hd₁.2.trans eqOn_indicator, hd₂.1,
      hd₂.2.trans eqOn_indicator⟩
  · rintro ⟨D, U, h, hD₁, hU₁, hD₂, hU₂⟩
    exact ⟨h.toDevelopment, (PartialSolution.ofIndicator_le_ofIndicator_iff _ _).2 ⟨hD₁, hU₁⟩,
      (PartialSolution.ofIndicator_le_ofIndicator_iff _ _).2 ⟨hD₂, hU₂⟩⟩

/-! ### Maximal developments -/

/-- **Existence of maximal developments.** Every development of initial data for the compressible
Euler equations lies below a maximal one. Maximal developments of the same data need not be
unique. -/
theorem exists_maximal_development (d : e.Development t₀ Λ S Ubar) : ∃ m, d ≤ m ∧ IsMax m :=
  zorn_le_nonempty_Ici₀ d (fun _ _ hc d hd ↦
    ⟨_, (Development.isLUB_sUnion ⟨d, hd⟩
      (Development.pairwise_compatible_of_isChain hc)).1⟩) d le_rfl

/-- **Existence of maximal developments**, in terms of pairs `(D, U)`. A development `(D, U)` has an
extension `(D', U')` which has no proper extension. -/
theorem IsDevelopment.exists_maximal {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (h : e.IsDevelopment t₀ Λ S Ubar D U) :
    ∃ D' U', e.IsDevelopment t₀ Λ S Ubar D' U' ∧ D ⊆ D' ∧ EqOn U' U D ∧
      ∀ D'' U'', e.IsDevelopment t₀ Λ S Ubar D'' U'' → D' ⊆ D'' → EqOn U'' U' D' → D'' ⊆ D' := by
  obtain ⟨m, hm, hmax⟩ := exists_maximal_development h.toDevelopment
  rw [PartialSolution.le_iff, PartialSolution.domain_ofIndicator,
    PartialSolution.field_ofIndicator] at hm
  refine ⟨m.domain, m.field, m.isDevelopment, hm.1, hm.2.trans eqOn_indicator,
    fun D'' U'' h'' hsub heq ↦ ?_⟩
  have hle : m ≤ h''.toDevelopment := by
    rw [PartialSolution.le_iff, PartialSolution.domain_ofIndicator,
      PartialSolution.field_ofIndicator]
    exact ⟨hsub, (eqOn_indicator.mono hsub).trans heq⟩
  simpa using (PartialSolution.le_iff.1 (hmax hle)).1

end TauCeti.CompressibleEuler.EquationOfState
