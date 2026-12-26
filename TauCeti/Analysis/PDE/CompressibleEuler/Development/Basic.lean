/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.DomainOfDependence.Basic

/-!
# Developments of initial data for the compressible Euler equations

Let `S ⊆ ℝⁿ` be open and let `Ū = (ρ, v, s)` be fluid data on `S`, given at the time `t₀`. A
*development* of the data is a pair `(D, U)`: a relatively open subset `D` of the half-space
`[t₀, ∞) × ℝⁿ` with initial slice `{t₀} × S`, and a classical solution `U` on `D` with these data,
such that `D` is the domain of dependence of `{t₀} × S` in `D` for the acoustical cone field of `U`.
The last condition says that every past-inextendible causal curve in `D` starts from the data, so
that no information enters through the lateral boundary of `D`.

Flows on a partially periodic space `ℝⁿ / Λ` are treated as `Λ`-periodic flows on `ℝⁿ`: the data,
the domain and the solution are required to be invariant under a subgroup `Λ` of translations. The
subgroup is discrete in applications, which the definitions do not need, and `Λ = ⊥` is the case
without periodicity.

Developments of the same data are ordered by extension: `(D₁, U₁) ≤ (D₂, U₂)` when `D₁ ⊆ D₂` and
`U₂ = U₁` on `D₁`. They are *compatible* when `U₁ = U₂` on `D₁ ∩ D₂`.

## Main declarations

* `TauCeti.CompressibleEuler.EquationOfState.IsInitialData`: `Λ`-periodic `C¹` data with admissible
  values on an open set `S`.
* `TauCeti.CompressibleEuler.EquationOfState.IsDevelopment`: the predicate on pairs `(D, U)`. Only
  the values of `U` on `D` matter (`IsDevelopment.congr`).
* `TauCeti.CompressibleEuler.EquationOfState.IsDevelopment.isInitialData`: data which have a
  development are initial data in the above sense.
* `TauCeti.CompressibleEuler.EquationOfState.isDevelopment_empty_iff`: the only development of data
  on the empty set is the empty one; `IsDevelopment.eq_empty_iff`: only these data have it.
* `TauCeti.CompressibleEuler.EquationOfState.preimage_add_period_eq`: sets invariant under `Λ` are
  their own preimages under the translations by elements of `Λ`.
* `TauCeti.CompressibleEuler.EquationOfState.IsDevelopment.comp_add`: spacetime translates of
  developments.
* `TauCeti.CompressibleEuler.EquationOfState.Development`: the type of developments of given data,
  with fields normalised to vanish off their domains, and its partial order.
* `TauCeti.CompressibleEuler.EquationOfState.Development.Compatible`: compatibility.

## References

* D. Christodoulou and S. Miao, *Compressible Flow and Euler's Equations*, Surveys of Modern
  Mathematics 9, 2014, arXiv:1212.2867: developments of initial data.
* T.-W. Luo and P. Yu, *On the stability of multi-dimensional rarefaction waves II: existence of
  solutions and applications to the Riemann problem*, arXiv:2305.06308: domains of dependence of
  data given on part of the initial slice.
-/

public section

open Set

namespace TauCeti.CompressibleEuler.EquationOfState

/-- A set of points `(t, x)` which is mapped into itself by the translations of `x` by the elements
of a subgroup `Λ` is its own preimage under each of them. -/
theorem preimage_add_period_eq {E : Type*} [AddGroup E] {Λ : AddSubgroup E} {A : Set (ℝ × E)}
    (hA : ∀ l ∈ Λ, ∀ q ∈ A, (q.1, q.2 + l) ∈ A) {l : E} (hl : l ∈ Λ) :
    (· + ((0 : ℝ), l)) ⁻¹' A = A := by
  ext q
  simp only [mem_preimage, Prod.add_def, add_zero]
  exact ⟨fun hq ↦ by simpa using hA (-l) (Λ.neg_mem hl) _ hq, hA l hl q⟩

variable {n : ℕ}

/-- Initial data for the compressible Euler system on `S ⊆ ℝⁿ`, periodic for the group `Λ` of
translations: `S` is open and `Λ`-invariant, and `Ū = (ρ, v, s)` is `C¹` and `Λ`-periodic on `S`,
with admissible density–entropy pairs. Only the values of `Ū` on `S` matter. -/
structure IsInitialData (e : EquationOfState) (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (Ubar : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ) : Prop where
  /-- The data are given on an open set. -/
  isOpen : IsOpen S
  /-- The set carrying the data is invariant under the periods. -/
  add_mem : ∀ l ∈ Λ, ∀ x ∈ S, x + l ∈ S
  /-- The data are continuously differentiable. -/
  contDiffOn : ContDiffOn ℝ 1 Ubar S
  /-- The density–entropy pairs of the data are admissible. -/
  mem_domain : ∀ x ∈ S, ((Ubar x).1, (Ubar x).2.2) ∈ e.domain
  /-- The data are periodic. -/
  apply_add : ∀ l ∈ Λ, ∀ x ∈ S, Ubar (x + l) = Ubar x

/-- Being initial data on `S` only depends on the values of the data on `S`. -/
theorem IsInitialData.congr {e : EquationOfState} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {Ubar Ubar' : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (h : e.IsInitialData Λ S Ubar) (hU : EqOn Ubar' Ubar S) : e.IsInitialData Λ S Ubar' where
  isOpen := h.isOpen
  add_mem := h.add_mem
  contDiffOn := h.contDiffOn.congr hU
  mem_domain x hx := by simpa only [hU hx] using h.mem_domain x hx
  apply_add l hl x hx := by rw [hU (h.add_mem l hl x hx), hU hx, h.apply_add l hl x hx]

/-- **Translates of initial data.** The pullback of initial data on `S` under `x ↦ x + b` is initial
data on the preimage of `S`. -/
theorem IsInitialData.comp_add {e : EquationOfState} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {Ubar : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (h : e.IsInitialData Λ S Ubar) (b : EuclideanSpace ℝ (Fin n)) :
    e.IsInitialData Λ ((· + b) ⁻¹' S) (fun x ↦ Ubar (x + b)) where
  isOpen := h.isOpen.preimage (by fun_prop)
  add_mem l hl x hx := by simpa [add_right_comm] using h.add_mem l hl _ hx
  contDiffOn := h.contDiffOn.comp (by fun_prop) fun _ hx ↦ hx
  mem_domain _ hx := h.mem_domain _ hx
  apply_add l hl x hx := by simpa [add_right_comm] using h.apply_add l hl _ hx

/-- `e.IsDevelopment t₀ Λ S Ū D U`: the pair `(D, U)` is a development of the data `Ū` on the set
`S` at the time `t₀`, for the equation of state `e` and the group `Λ` of periods. The set `D` is a
`Λ`-invariant, relatively open subset of the half-space `[t₀, ∞) × ℝⁿ` with initial slice
`{t₀} × S`; the field `U` is a `Λ`-periodic classical solution on `D` equal to `Ū` at the time `t₀`;
and `D` is its own domain of dependence on `{t₀} × S`, for the acoustical cone field of `U`. -/
structure IsDevelopment (e : EquationOfState) (t₀ : ℝ)
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))) (S : Set (EuclideanSpace ℝ (Fin n)))
    (Ubar : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (D : Set (ℝ × EuclideanSpace ℝ (Fin n)))
    (U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ) : Prop where
  /-- The domain is relatively open in the half-space `[t₀, ∞) × ℝⁿ`. -/
  isHalfSpaceDomain : IsHalfSpaceDomain t₀ D
  /-- The domain is invariant under the periods. -/
  add_mem : ∀ l ∈ Λ, ∀ q ∈ D, (q.1, q.2 + l) ∈ D
  /-- The initial slice of the domain is the set carrying the data. -/
  inter_initialSlice : D ∩ {t₀} ×ˢ univ = {t₀} ×ˢ S
  /-- The field is a classical solution on the domain. -/
  isSolution : e.IsSolution D U
  /-- The field is periodic. -/
  apply_add : ∀ l ∈ Λ, ∀ q ∈ D, U (q.1, q.2 + l) = U q
  /-- The field attains the data. -/
  apply_initial : ∀ x ∈ S, U (t₀, x) = Ubar x
  /-- Every past-inextendible acoustical causal curve in the domain meets the data. -/
  futureDomainOfDependence_eq :
    futureDomainOfDependence (e.acousticalCone U) D ({t₀} ×ˢ S) = D

variable {e : EquationOfState} {t₀ : ℝ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
  {S : Set (EuclideanSpace ℝ (Fin n))}
  {Ubar : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
  {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
  {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}

namespace IsDevelopment

/-- The initial points of a development are those carrying the data. -/
theorem mem_initial_iff (h : e.IsDevelopment t₀ Λ S Ubar D U) {x : EuclideanSpace ℝ (Fin n)} :
    (t₀, x) ∈ D ↔ x ∈ S := by
  simpa using Set.ext_iff.1 h.inter_initialSlice (t₀, x)

/-- Each point of a development depends on the data. -/
theorem mem_futureDomainOfDependence (h : e.IsDevelopment t₀ Λ S Ubar D U)
    {p : ℝ × EuclideanSpace ℝ (Fin n)} (hp : p ∈ D) :
    p ∈ futureDomainOfDependence (e.acousticalCone U) D ({t₀} ×ˢ S) :=
  h.futureDomainOfDependence_eq.symm ▸ hp

/-- A development only depends on the values of its field on its domain. -/
theorem congr {U' : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (h : e.IsDevelopment t₀ Λ S Ubar D U) (hU : EqOn U' U D) :
    e.IsDevelopment t₀ Λ S Ubar D U' where
  isHalfSpaceDomain := h.isHalfSpaceDomain
  add_mem := h.add_mem
  inter_initialSlice := h.inter_initialSlice
  isSolution := h.isSolution.congr hU
  apply_add l hl q hq := by rw [hU (h.add_mem l hl q hq), hU hq, h.apply_add l hl q hq]
  apply_initial x hx := by rw [hU (h.mem_initial_iff.2 hx), h.apply_initial x hx]
  futureDomainOfDependence_eq := by
    have hκ : EqOn (e.acousticalCone U') (e.acousticalCone U) D := fun q hq ↦ by
      simp only [acousticalCone_apply, hU hq]
    rw [futureDomainOfDependence_congr hκ, h.futureDomainOfDependence_eq]

/-- A development only depends on the values of the data on the set carrying them. -/
theorem congr_data {Ubar' : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (h : e.IsDevelopment t₀ Λ S Ubar D U) (hU : EqOn Ubar' Ubar S) :
    e.IsDevelopment t₀ Λ S Ubar' D U where
  __ := h
  apply_initial x hx := (h.apply_initial x hx).trans (hU hx).symm

/-- **The conditions on the data follow from the existence of a development.** The set carrying the
data is open and invariant, and the data are `C¹`, periodic and admissible. -/
theorem isInitialData (h : e.IsDevelopment t₀ Λ S Ubar D U) : e.IsInitialData Λ S Ubar where
  isOpen := by
    simpa only [h.mem_initial_iff, ofPred_mem_eq] using h.isHalfSpaceDomain.isOpen_slice t₀
  add_mem l hl x hx := h.mem_initial_iff.1 (h.add_mem l hl _ (h.mem_initial_iff.2 hx))
  contDiffOn := (h.isSolution.contDiffOn.comp (contDiff_prodMk_right t₀).contDiffOn
    fun _ hx ↦ h.mem_initial_iff.2 hx).congr fun x hx ↦ (h.apply_initial x hx).symm
  mem_domain x hx := by
    simpa only [h.apply_initial x hx] using h.isSolution.mem_domain _ (h.mem_initial_iff.2 hx)
  apply_add l hl x hx := by
    have hx' := h.mem_initial_iff.2 hx
    rw [← h.apply_initial x hx, ← h.apply_add l hl _ hx',
      h.apply_initial _ (h.mem_initial_iff.1 (h.add_mem l hl _ hx'))]

/-- **Spacetime translates of developments.** If `(D, U)` is a development of `Ū` on `S` at the
time `t₀`, then the pullbacks of `D` and `U` under `q ↦ q + b` are a development, at the time
`t₀ - b.1`, of the pullback of `Ū` under `x ↦ x + b.2`. -/
theorem comp_add (h : e.IsDevelopment t₀ Λ S Ubar D U) (b : ℝ × EuclideanSpace ℝ (Fin n)) :
    e.IsDevelopment (t₀ - b.1) Λ ((· + b.2) ⁻¹' S) (fun x ↦ Ubar (x + b.2)) ((· + b) ⁻¹' D)
      (fun q ↦ U (q + b)) where
  isHalfSpaceDomain := h.isHalfSpaceDomain.preimage_add_right b
  add_mem l hl q hq := by
    simpa [Prod.add_def, add_right_comm] using h.add_mem l hl _ hq
  inter_initialSlice := by
    ext ⟨t, x⟩
    have := Set.ext_iff.1 h.inter_initialSlice ((t, x) + b)
    simpa [eq_sub_iff_add_eq] using this
  isSolution := by simpa using h.isSolution.comp_smul_add one_ne_zero b
  apply_add l hl q hq := by
    simpa [Prod.add_def, add_right_comm] using h.apply_add l hl _ hq
  apply_initial x hx := by simpa [Prod.add_def] using h.apply_initial _ hx
  futureDomainOfDependence_eq := by
    have key := futureDomainOfDependence_comp_smul_add (κ := e.acousticalCone U) (D := D)
      (S := {t₀} ×ˢ S) one_pos b
    simp only [one_smul, h.futureDomainOfDependence_eq] at key
    rw [acousticalCone_comp, ← key]
    congr 1
    ext ⟨t, x⟩
    simp [eq_sub_iff_add_eq]

end IsDevelopment

/-- **The empty data have only the empty development.** Every point of a development depends on the
data, and no point depends on the empty set. -/
@[simp]
theorem isDevelopment_empty_iff : e.IsDevelopment t₀ Λ ∅ Ubar D U ↔ D = ∅ := by
  refine ⟨fun h ↦ by simpa using h.futureDomainOfDependence_eq.symm, ?_⟩
  rintro rfl
  refine ⟨isHalfSpaceDomain_empty t₀, by simp, by simp, ?_, by simp, by simp, by simp⟩
  exact ⟨uniqueDiffOn_empty, contDiffOn_empty, by simp, by simp, by simp, by simp⟩

/-- The domain of a development is empty exactly when its set of data is. In particular the union of
the empty family of developments is a development only of the empty data. -/
theorem IsDevelopment.eq_empty_iff (h : e.IsDevelopment t₀ Λ S Ubar D U) : D = ∅ ↔ S = ∅ := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    simpa using h.inter_initialSlice.symm
  · rintro rfl
    exact isDevelopment_empty_iff.1 h

/-- The developments of the data `Ū` on `S` at the time `t₀`, for the equation of state `e` and the
group `Λ` of periods. The field is a function on the whole spacetime; it is normalised to vanish off
the domain, so that a development is determined by its domain and the values of its field there
(`Development.ext`). Every pair satisfying `IsDevelopment` gives a term of this type
(`IsDevelopment.toDevelopment`). -/
structure Development (e : EquationOfState) (t₀ : ℝ)
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))) (S : Set (EuclideanSpace ℝ (Fin n)))
    (Ubar : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ) where
  /-- The domain `D` of the development. -/
  domain : Set (ℝ × EuclideanSpace ℝ (Fin n))
  /-- The solution `U` of the development. -/
  field : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ
  /-- The pair `(D, U)` is a development. -/
  isDevelopment : e.IsDevelopment t₀ Λ S Ubar domain field
  /-- The field vanishes off the domain. -/
  field_eq_zero_of_notMem : ∀ q ∉ domain, field q = 0

/-- The development given by a pair `(D, U)`; the field is `U` on `D` and vanishes off `D`. -/
noncomputable def IsDevelopment.toDevelopment (h : e.IsDevelopment t₀ Λ S Ubar D U) :
    e.Development t₀ Λ S Ubar where
  domain := D
  field := D.indicator U
  isDevelopment := h.congr eqOn_indicator
  field_eq_zero_of_notMem _ hq := indicator_of_notMem hq U

/-- The domain of the development given by `(D, U)` is `D`. -/
@[simp]
theorem IsDevelopment.domain_toDevelopment (h : e.IsDevelopment t₀ Λ S Ubar D U) :
    h.toDevelopment.domain = D := (rfl)

/-- The field of the development given by `(D, U)` is `U`, extended by zero from `D`. -/
@[simp]
theorem IsDevelopment.field_toDevelopment (h : e.IsDevelopment t₀ Λ S Ubar D U) :
    h.toDevelopment.field = D.indicator U := (rfl)

namespace Development

variable {d d₁ d₂ d₃ : e.Development t₀ Λ S Ubar}

/-- Two developments of the same data are equal if they have the same domain and their fields agree
on it. -/
@[ext (iff := false)]
theorem ext (hD : d₁.domain = d₂.domain) (hU : EqOn d₁.field d₂.field d₁.domain) : d₁ = d₂ := by
  have h : d₁.field = d₂.field := funext fun q ↦ by
    by_cases hq : q ∈ d₁.domain
    · exact hU hq
    · rw [d₁.field_eq_zero_of_notMem q hq, d₂.field_eq_zero_of_notMem q (hD ▸ hq)]
  cases d₁
  cases d₂
  subst hD h
  rfl

/-- Two developments of the same data are equal exactly when they have the same domain and their
fields agree on it. -/
theorem ext_iff :
    d₁ = d₂ ↔ d₁.domain = d₂.domain ∧ EqOn d₁.field d₂.field d₁.domain :=
  ⟨fun h ↦ h ▸ ⟨rfl, eqOn_refl _ _⟩, fun h ↦ ext h.1 h.2⟩

/-- A development is the one given by its domain and its field. -/
@[simp]
theorem toDevelopment_isDevelopment (d : e.Development t₀ Λ S Ubar) :
    d.isDevelopment.toDevelopment = d :=
  ext rfl eqOn_indicator

/-- Equality of developments in terms of pairs `(D, U)` which need not be normalised. -/
@[simp]
theorem toDevelopment_inj {D₁ D₂ : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (h₁ : e.IsDevelopment t₀ Λ S Ubar D₁ U₁) (h₂ : e.IsDevelopment t₀ Λ S Ubar D₂ U₂) :
    h₁.toDevelopment = h₂.toDevelopment ↔ D₁ = D₂ ∧ EqOn U₁ U₂ D₁ := by
  simp only [ext_iff, IsDevelopment.domain_toDevelopment, IsDevelopment.field_toDevelopment]
  refine and_congr_right fun hD ↦ forall₂_congr fun q hq ↦ ?_
  rw [indicator_of_mem hq, indicator_of_mem (hD ▸ hq)]

/-- **Developments are partially ordered by extension**: `(D₁, U₁) ≤ (D₂, U₂)` when `D₁ ⊆ D₂` and
`U₂ = U₁` on `D₁`. -/
instance instPartialOrder : PartialOrder (e.Development t₀ Λ S Ubar) where
  le d₁ d₂ := d₁.domain ⊆ d₂.domain ∧ EqOn d₂.field d₁.field d₁.domain
  le_refl _ := ⟨Subset.rfl, eqOn_refl _ _⟩
  le_trans _ _ _ h₁₂ h₂₃ := ⟨h₁₂.1.trans h₂₃.1, (h₂₃.2.mono h₁₂.1).trans h₁₂.2⟩
  le_antisymm _ _ h₁₂ h₂₁ := ext (h₁₂.1.antisymm h₂₁.1) h₁₂.2.symm

/-- The order of developments: the domain grows and the fields agree on the smaller domain. -/
theorem le_iff :
    d₁ ≤ d₂ ↔ d₁.domain ⊆ d₂.domain ∧ EqOn d₂.field d₁.field d₁.domain := Iff.rfl

/-- The order of developments in terms of pairs `(D, U)` which need not be normalised. -/
@[simp]
theorem toDevelopment_le_toDevelopment_iff {D₁ D₂ : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (h₁ : e.IsDevelopment t₀ Λ S Ubar D₁ U₁) (h₂ : e.IsDevelopment t₀ Λ S Ubar D₂ U₂) :
    h₁.toDevelopment ≤ h₂.toDevelopment ↔ D₁ ⊆ D₂ ∧ EqOn U₂ U₁ D₁ := by
  simp only [le_iff, IsDevelopment.domain_toDevelopment, IsDevelopment.field_toDevelopment]
  refine and_congr_right fun hsub ↦ ?_
  refine forall₂_congr fun q hq ↦ ?_
  rw [indicator_of_mem hq, indicator_of_mem (hsub hq)]

/-- Two developments of the same data are compatible when their fields agree on the intersection of
their domains. -/
def Compatible (d₁ d₂ : e.Development t₀ Λ S Ubar) : Prop :=
  EqOn d₁.field d₂.field (d₁.domain ∩ d₂.domain)

/-- The definition of compatibility. -/
theorem compatible_def :
    d₁.Compatible d₂ ↔ EqOn d₁.field d₂.field (d₁.domain ∩ d₂.domain) := Iff.rfl

/-- Compatibility in terms of pairs `(D, U)` which need not be normalised. -/
@[simp]
theorem compatible_toDevelopment_iff {D₁ D₂ : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (h₁ : e.IsDevelopment t₀ Λ S Ubar D₁ U₁) (h₂ : e.IsDevelopment t₀ Λ S Ubar D₂ U₂) :
    h₁.toDevelopment.Compatible h₂.toDevelopment ↔ EqOn U₁ U₂ (D₁ ∩ D₂) := by
  simp only [compatible_def, IsDevelopment.domain_toDevelopment, IsDevelopment.field_toDevelopment]
  refine forall₂_congr fun q hq ↦ ?_
  rw [indicator_of_mem hq.1, indicator_of_mem hq.2]

/-- A development is compatible with itself. -/
@[refl, simp]
theorem Compatible.refl (d : e.Development t₀ Λ S Ubar) : d.Compatible d := eqOn_refl _ _

instance instReflCompatible : Std.Refl (Compatible (e := e) (t₀ := t₀) (Λ := Λ) (S := S)
    (Ubar := Ubar)) := ⟨Compatible.refl⟩

/-- Compatibility is symmetric. -/
@[symm]
theorem Compatible.symm (h : d₁.Compatible d₂) : d₂.Compatible d₁ := by
  rw [compatible_def, inter_comm]
  exact EqOn.symm h

instance instSymmCompatible : Std.Symm (Compatible (e := e) (t₀ := t₀) (Λ := Λ) (S := S)
    (Ubar := Ubar)) := ⟨fun _ _ ↦ Compatible.symm⟩

/-- Compatibility passes to smaller developments. -/
theorem Compatible.mono {d₁' d₂' : e.Development t₀ Λ S Ubar} (h : d₁.Compatible d₂)
    (h₁ : d₁' ≤ d₁) (h₂ : d₂' ≤ d₂) : d₁'.Compatible d₂' := fun q hq ↦ by
  rw [← h₁.2 hq.1, ← h₂.2 hq.2]
  exact h ⟨h₁.1 hq.1, h₂.1 hq.2⟩

/-- Two developments with a common extension are compatible. -/
theorem compatible_of_le_of_le (h₁ : d₁ ≤ d) (h₂ : d₂ ≤ d) : d₁.Compatible d₂ :=
  (Compatible.refl d).mono h₁ h₂

/-- The data on the empty set have exactly one development, the empty one. -/
noncomputable instance instUniqueEmpty : Unique (e.Development t₀ Λ ∅ Ubar) where
  default := (isDevelopment_empty_iff (U := 0).2 rfl).toDevelopment
  uniq d := by
    have h := isDevelopment_empty_iff.1 d.isDevelopment
    exact ext (by simpa using h) (by simp [h])

end Development

end TauCeti.CompressibleEuler.EquationOfState
