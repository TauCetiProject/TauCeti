/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.CausalPast
public import TauCeti.Analysis.PDE.CompressibleEuler.Characteristic.Data
public import TauCeti.Analysis.PDE.CompressibleEuler.Characteristic.WedgeDomain
public import TauCeti.Analysis.PDE.CompressibleEuler.Development.Basic
import TauCeti.Analysis.PDE.CompressibleEuler.CausalCurve.CausalPast
import TauCeti.Analysis.PDE.CompressibleEuler.DomainOfDependence.Closed

/-!
# Developments of characteristic data for the compressible Euler equations

Consider a characteristic data set at the time `t₀`: data `Ū₀` on an open set `S₀` of the initial
slice, up to the edge `𝓔`, and data `Ū_C` on the sound-null hypersurface `C = {φ = 0}` issuing from
the edge. A *development* of these data is a pair `(D, U)`. The set `D` is a wedge domain: it is
relatively open in the wedge, the half-space `t₀ ≤ t` with `{φ < 0}` removed. It contains `C`, and
its initial slice is `{t₀} × (S₀ ∪ 𝓔)`. The field `U` is a classical solution on `D` with the given
values on `{t₀} × S₀` and on `C`. Finally `D` is the domain of dependence of `({t₀} × S₀) ∪ C` in
`D` for the acoustical cone field of `U`: every past-inextendible causal curve in `D` meets the
data.

A classical solution is `C¹` up to `C` and up to the initial slice. Its derivatives are taken within
`D`, which is a set of unique differentiability as part of the notion of a solution. For wedge
domains in the region of `φ` this holds if `φ` is differentiable on the region and the spatial part
of `dφ` does not vanish on `C` (`IsWedgeDomain.uniqueDiffOn`).

As for the Cauchy problem (`TauCeti.CompressibleEuler.EquationOfState.Development`), developments of
the same data are ordered by extension, and two of them are compatible when their fields agree on
the intersection of the domains; these are the order and the compatibility of
`TauCeti.PartialSolution`.

## Main declarations

* `TauCeti.CompressibleEuler.EquationOfState.IsCharacteristicDevelopment`: the predicate on pairs
  `(D, U)`. Only the values of `U` on `D` matter (`IsCharacteristicDevelopment.congr`).
* `TauCeti.CompressibleEuler.EquationOfState.CharacteristicDevelopment`: the partially ordered type
  of developments of given characteristic data, with fields normalised to vanish off their domains.
* `TauCeti.CompressibleEuler.EquationOfState.isCharacteristicDevelopment_empty_region_iff`: if the
  region of `φ` is empty, these are the developments of the initial data on `S₀`.
* `TauCeti.CompressibleEuler.EquationOfState.IsCharacteristicDevelopment.restrict` and
  `TauCeti.CompressibleEuler.EquationOfState.IsCharacteristicDevelopment.inter_fst_lt`: restriction
  to past-closed wedge domains, and to the times before `T`.
* `TauCeti.CompressibleEuler.EquationOfState.CharacteristicDevelopment.isMax_of_domain_eq`: a
  development on the whole wedge is maximal.
* `TauCeti.CompressibleEuler.futureDomainOfDependence_characteristicWedge_const`: for a constant
  cone field, every point of the wedge of a characteristic hyperplane depends on the initial slice.
* `TauCeti.CompressibleEuler.EquationOfState.isCharacteristicDevelopment_const`: for a constant
  state with a characteristic hyperplane, the wedge with the constant state is a development.

## References

* A. D. Rendall, *Reduction of the characteristic initial value problem to the Cauchy problem and
  its applications to the Einstein equations*, Proc. R. Soc. Lond. A 427, 1990.
* T.-W. Luo and P. Yu, *On the stability of multi-dimensional rarefaction waves II: existence of
  solutions and applications to the Riemann problem*, arXiv:2305.06308.
-/

public section

open Set

namespace TauCeti.CompressibleEuler

/-- **Dependence in the wedge of a constant cone.** Let `ζ` be a future null covector of the
constant sound speed and velocity `κ = (c, v)`, with `c > 0`. In the wedge `{t₀ ≤ t, 0 ≤ ζ (p - q)}`
every point depends on the initial slice. In the half-space this holds by completeness, and null
lines stay in the wedge. -/
theorem futureDomainOfDependence_characteristicWedge_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {κ : ℝ × E} {ζ : (ℝ × E) →L[ℝ] ℝ}
    (hζ : IsFutureNullCovector κ ζ) (hc : 0 < κ.1) (t₀ : ℝ) (q : ℝ × E) :
    futureDomainOfDependence (fun _ ↦ κ) (characteristicWedge t₀ univ fun p ↦ ζ (p - q))
      ({t₀} ×ˢ univ) = characteristicWedge t₀ univ fun p ↦ ζ (p - q) := by
  have hIci := (isWedgeDomain_characteristicWedge t₀ univ fun p ↦ ζ (p - q)).subset_Ici_prod
  have hK := inter_eq_right.2 hIci
  refine futureDomainOfDependence_subset.antisymm fun p hp ↦ ?_
  have hO : p ∈ futureDomainOfDependence (fun _ ↦ κ) (Ici t₀ ×ˢ univ) ({t₀} ×ˢ univ) :=
    mem_futureDomainOfDependence_of_isComplete (isHalfSpaceDomain_Ici_prod_univ t₀)
      continuousOn_const (fun _ _ ↦ hc) (hIci hp)
      (isClosed_Ici.prod isClosed_univ).isComplete Subset.rfl (fun _ _ ↦ le_rfl)
      (fun _ _ hx ↦ hx.mem) inter_subset_right
  have hcont : Continuous fun p ↦ ζ (p - q) := by fun_prop
  rw [← hK]
  refine mem_futureDomainOfDependence_inter_of_isClosed Subset.rfl
    (isClosed_characteristicWedge isOpen_univ hcont.continuousOn) (fun r hr ↦ ?_) hO hp
  rw [hK] at hr ⊢
  rw [mem_characteristicWedge] at hr
  obtain ⟨x, hx⟩ := hζ.exists_isPastCausalCurve hc.le hr.1
  refine ⟨_, x, left_mem_Icc.2 hr.1, hx.mono (fun z hz ↦ ?_) (eqOn_refl _ _)⟩
  refine mem_characteristicWedge.2 ⟨hz.1, fun _ ↦ (hr.2 (mem_univ _)).trans_eq ?_⟩
  rw [map_sub, map_sub, hz.2]

end TauCeti.CompressibleEuler

namespace TauCeti.CompressibleEuler.EquationOfState

variable {n : ℕ}

/-- `e.IsCharacteristicDevelopment t₀ Λ W φ S₀ Ū₀ Ū_C D U`: the pair `(D, U)` is a development, for
the equation of state `e` and the group `Λ` of periods, of the data `Ū₀` on the set `S₀` at the time
`t₀` and `Ū_C` on the hypersurface `C = {p ∈ W : t₀ ≤ t, φ p = 0}`. The set `D` is a `Λ`-invariant
wedge domain which contains `C` and has the initial slice `{t₀} × (S₀ ∪ 𝓔)`, where `𝓔` is the edge;
the field `U` is a `Λ`-periodic classical solution on `D` with the given data; and `D` is its own
domain of dependence on `({t₀} × S₀) ∪ C`, for the acoustical cone field of `U`. The definition does
not assume `IsCharacteristicData`. -/
structure IsCharacteristicDevelopment (e : EquationOfState) (t₀ : ℝ)
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))) (W : Set (ℝ × EuclideanSpace ℝ (Fin n)))
    (φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (S₀ : Set (EuclideanSpace ℝ (Fin n)))
    (Ubar : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (UC : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (D : Set (ℝ × EuclideanSpace ℝ (Fin n)))
    (U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ) : Prop where
  /-- The domain is relatively open in the wedge. -/
  isWedgeDomain : IsWedgeDomain t₀ W φ D
  /-- The domain is invariant under the periods. -/
  add_mem : ∀ l ∈ Λ, ∀ q ∈ D, (q.1, q.2 + l) ∈ D
  /-- The domain contains the hypersurface. -/
  hypersurface_subset : characteristicHypersurface t₀ W φ ⊆ D
  /-- The initial slice of the domain is the set carrying the initial data, with the edge. -/
  inter_initialSlice : D ∩ {t₀} ×ˢ univ = {t₀} ×ˢ (S₀ ∪ characteristicEdge t₀ W φ)
  /-- The field is a classical solution on the domain, up to the hypersurface and the initial
  slice. -/
  isSolution : e.IsSolution D U
  /-- The field is periodic. -/
  apply_add : ∀ l ∈ Λ, ∀ q ∈ D, U (q.1, q.2 + l) = U q
  /-- The field attains the initial data. -/
  apply_initial : ∀ x ∈ S₀, U (t₀, x) = Ubar x
  /-- The field attains the characteristic data. -/
  apply_hypersurface : ∀ p ∈ characteristicHypersurface t₀ W φ, U p = UC p
  /-- Every past-inextendible acoustical causal curve in the domain meets the data. -/
  futureDomainOfDependence_eq : futureDomainOfDependence (e.acousticalCone U) D
    ({t₀} ×ˢ S₀ ∪ characteristicHypersurface t₀ W φ) = D

variable {e : EquationOfState} {t₀ : ℝ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
  {W : Set (ℝ × EuclideanSpace ℝ (Fin n))} {φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
  {S₀ : Set (EuclideanSpace ℝ (Fin n))}
  {Ubar : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
  {UC : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
  {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
  {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}

namespace IsCharacteristicDevelopment

/-- The initial points of a development are those carrying the initial data and those of the
edge. -/
theorem mem_initial_iff (h : e.IsCharacteristicDevelopment t₀ Λ W φ S₀ Ubar UC D U)
    {x : EuclideanSpace ℝ (Fin n)} : (t₀, x) ∈ D ↔ x ∈ S₀ ∪ characteristicEdge t₀ W φ := by
  simpa using Set.ext_iff.1 h.inter_initialSlice (t₀, x)

/-- The data are given on points of the domain. -/
theorem union_hypersurface_subset (h : e.IsCharacteristicDevelopment t₀ Λ W φ S₀ Ubar UC D U) :
    {t₀} ×ˢ S₀ ∪ characteristicHypersurface t₀ W φ ⊆ D := by
  refine union_subset ?_ h.hypersurface_subset
  rintro ⟨t, x⟩ ⟨rfl, hx⟩
  exact h.mem_initial_iff.2 (.inl hx)

/-- Each point of a development depends on the data. -/
theorem mem_futureDomainOfDependence (h : e.IsCharacteristicDevelopment t₀ Λ W φ S₀ Ubar UC D U)
    {p : ℝ × EuclideanSpace ℝ (Fin n)} (hp : p ∈ D) :
    p ∈ futureDomainOfDependence (e.acousticalCone U) D
      ({t₀} ×ˢ S₀ ∪ characteristicHypersurface t₀ W φ) :=
  h.futureDomainOfDependence_eq.symm ▸ hp

/-- The field of a development of characteristic data attains the initial data also on the edge. -/
theorem apply_initial_of_mem_union_edge
    (h : e.IsCharacteristicDevelopment t₀ Λ W φ S₀ Ubar UC D U)
    (hdata : ∀ x ∈ characteristicEdge t₀ W φ, Ubar x = UC (t₀, x)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ S₀ ∪ characteristicEdge t₀ W φ) : U (t₀, x) = Ubar x := by
  rcases hx with hx | hx
  · exact h.apply_initial x hx
  · rw [hdata x hx, h.apply_hypersurface _ (mk_mem_characteristicHypersurface_iff.2 hx)]

/-- A development only depends on the values of its field on its domain. -/
theorem congr {U' : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (h : e.IsCharacteristicDevelopment t₀ Λ W φ S₀ Ubar UC D U) (hU : EqOn U' U D) :
    e.IsCharacteristicDevelopment t₀ Λ W φ S₀ Ubar UC D U' where
  isWedgeDomain := h.isWedgeDomain
  add_mem := h.add_mem
  hypersurface_subset := h.hypersurface_subset
  inter_initialSlice := h.inter_initialSlice
  isSolution := h.isSolution.congr hU
  apply_add l hl q hq := by rw [hU (h.add_mem l hl q hq), hU hq, h.apply_add l hl q hq]
  apply_initial x hx := by rw [hU (h.mem_initial_iff.2 (.inl hx)), h.apply_initial x hx]
  apply_hypersurface p hp := by rw [hU (h.hypersurface_subset hp), h.apply_hypersurface p hp]
  futureDomainOfDependence_eq := by
    have hκ : EqOn (e.acousticalCone U') (e.acousticalCone U) D := fun q hq ↦ by
      simp only [acousticalCone_apply, hU hq]
    rw [futureDomainOfDependence_congr hκ, h.futureDomainOfDependence_eq]

/-- A development only depends on the values of the data on the sets carrying them. -/
theorem congr_data {Ubar' : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    {UC' : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (h : e.IsCharacteristicDevelopment t₀ Λ W φ S₀ Ubar UC D U) (hbar : EqOn Ubar' Ubar S₀)
    (hchar : EqOn UC' UC (characteristicHypersurface t₀ W φ)) :
    e.IsCharacteristicDevelopment t₀ Λ W φ S₀ Ubar' UC' D U where
  __ := h
  apply_initial x hx := (h.apply_initial x hx).trans (hbar hx).symm
  apply_hypersurface p hp := (h.apply_hypersurface p hp).trans (hchar hp).symm

/-- The domain of a development is empty exactly when the data are given on the empty set. -/
theorem eq_empty_iff (h : e.IsCharacteristicDevelopment t₀ Λ W φ S₀ Ubar UC D U) :
    D = ∅ ↔ S₀ = ∅ ∧ characteristicHypersurface t₀ W φ = ∅ := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    simpa [union_empty_iff] using h.union_hypersurface_subset
  · rintro ⟨rfl, hC⟩
    simpa [hC] using h.futureDomainOfDependence_eq.symm

/-- **Past-closed restriction.** Let `W' ⊆ W` and let `D' ⊆ D` be a `Λ`-invariant wedge domain for
`W'` which contains the causal pasts of its points, and which meets the hypersurface in its part in
`W'`. Then a development on `D` restricts to a development on `D'`; its data are the characteristic
data on this part, and the initial data on a subset `S'` of `S₀` which makes up, with the edge in
`W'`, the initial slice of `D'`. -/
theorem restrict (h : e.IsCharacteristicDevelopment t₀ Λ W φ S₀ Ubar UC D U)
    {W' D' : Set (ℝ × EuclideanSpace ℝ (Fin n))} {S' : Set (EuclideanSpace ℝ (Fin n))}
    (hW : W' ⊆ W) (hD' : IsWedgeDomain t₀ W' φ D') (hΛ : ∀ l ∈ Λ, ∀ q ∈ D', (q.1, q.2 + l) ∈ D')
    (hC : D' ∩ characteristicHypersurface t₀ W φ = characteristicHypersurface t₀ W' φ)
    (hS : S' ⊆ S₀) (hS' : D' ∩ {t₀} ×ˢ univ = {t₀} ×ˢ (S' ∪ characteristicEdge t₀ W' φ))
    (hsub : D' ⊆ D) (hpast : ∀ q ∈ D', causalPast (e.acousticalCone U) D q ⊆ D') :
    e.IsCharacteristicDevelopment t₀ Λ W' φ S' Ubar UC D' U where
  isWedgeDomain := hD'
  add_mem := hΛ
  hypersurface_subset := hC.symm.subset.trans inter_subset_left
  inter_initialSlice := hS'
  isSolution := by
    refine h.isSolution.mono ?_ hsub
    -- The domain `D'` is relatively open in `D`.
    obtain ⟨V, hV, hDV⟩ := isWedgeDomain_def.1 hD'
    have hD'D : D' = D ∩ V := by
      refine Subset.antisymm (fun q hq ↦ ⟨hsub hq, (hDV.subset hq).1⟩) fun q hq ↦ ?_
      have hqK := mem_characteristicWedge.1 (h.isWedgeDomain.subset hq.1)
      exact hDV.symm.subset ⟨hq.2, mem_characteristicWedge.2 ⟨hqK.1, fun hqW ↦ hqK.2 (hW hqW)⟩⟩
    exact hD'D ▸ h.isSolution.uniqueDiffOn.inter hV
  apply_add l hl q hq := h.apply_add l hl q (hsub hq)
  apply_initial x hx := h.apply_initial x (hS hx)
  apply_hypersurface p hp := h.apply_hypersurface p (hC.symm.subset hp).2
  futureDomainOfDependence_eq := by
    refine futureDomainOfDependence_subset.antisymm fun p hp ↦ ?_
    have hp' := futureDomainOfDependence_inter_subset hsub hpast
      ⟨h.mem_futureDomainOfDependence (hsub hp), hp⟩
    refine CompressibleEuler.mem_futureDomainOfDependence.2 ⟨hp, fun J x hx hinext ↦ ?_⟩
    obtain ⟨t, ht, htS, htD'⟩ :=
      (CompressibleEuler.mem_futureDomainOfDependence.1 hp').2 J x hx hinext
    refine ⟨t, ht, ?_⟩
    rcases htS with ⟨rfl, -⟩ | htC
    · have hmem : (t, x t) ∈ ({t} : Set ℝ) ×ˢ (S' ∪ characteristicEdge t W' φ) :=
        hS' ▸ ⟨htD', rfl, mem_univ _⟩
      exact hmem.2.imp (fun h ↦ ⟨rfl, h⟩) mk_mem_characteristicHypersurface_iff.2
    · exact .inr (hC ▸ ⟨htD', htC⟩)

/-- **Truncation in time.** The part before a time `T > t₀` of a development is a development of the
data restricted to the times before `T`, as in `IsCharacteristicData.inter_lt`. -/
theorem inter_fst_lt (h : e.IsCharacteristicDevelopment t₀ Λ W φ S₀ Ubar UC D U) {T : ℝ}
    (hT : t₀ < T) :
    e.IsCharacteristicDevelopment t₀ Λ (W ∩ {q | q.1 < T}) φ S₀ Ubar UC (D ∩ {q | q.1 < T}) U := by
  refine h.restrict inter_subset_left
    (h.isWedgeDomain.inter_region (isOpen_lt continuous_fst continuous_const))
    (fun l hl q hq ↦ ⟨h.add_mem l hl q hq.1, hq.2⟩) ?_ Subset.rfl ?_ inter_subset_left
    fun q hq r hr ↦ ⟨CompressibleEuler.causalPast_subset hr,
      (fst_le_of_mem_causalPast hr).trans_lt hq.2⟩
  · rw [characteristicHypersurface_inter, inter_right_comm,
      inter_eq_self_of_subset_right h.hypersurface_subset]
  · rw [characteristicEdge_inter_lt hT, ← h.inter_initialSlice, inter_right_comm]
    exact inter_eq_left.2 fun q hq ↦ hq.2.1.trans_lt hT

end IsCharacteristicDevelopment

/-- **No hypersurface.** If the region is empty, then the developments of characteristic data are
the developments of the initial data on `S₀`. -/
@[simp]
theorem isCharacteristicDevelopment_empty_region_iff :
    e.IsCharacteristicDevelopment t₀ Λ ∅ φ S₀ Ubar UC D U ↔ e.IsDevelopment t₀ Λ S₀ Ubar D U := by
  have hC : characteristicHypersurface t₀ ∅ φ = ∅ := by
    ext
    simp
  have hE : characteristicEdge t₀ ∅ φ = ∅ := by
    ext
    simp
  constructor
  · intro h
    exact ⟨isWedgeDomain_empty_region_iff.1 h.isWedgeDomain, h.add_mem,
      by simpa only [hE, union_empty] using h.inter_initialSlice, h.isSolution, h.apply_add,
      h.apply_initial, by simpa only [hC, union_empty] using h.futureDomainOfDependence_eq⟩
  · intro h
    exact ⟨isWedgeDomain_empty_region_iff.2 h.isHalfSpaceDomain, h.add_mem,
      hC.subset.trans (empty_subset D), by simpa only [hE, union_empty] using h.inter_initialSlice,
      h.isSolution, h.apply_add, h.apply_initial, fun p hp ↦ (hC.subset hp).elim,
      by simpa only [hC, union_empty] using h.futureDomainOfDependence_eq⟩

/-! ### The type of developments and its order -/

/-- The developments of the characteristic data `Ū₀` on `S₀` and `Ū_C` on `{φ = 0}`, at the time
`t₀`, for the equation of state `e` and the group `Λ` of periods, ordered by extension. The field of
a development is a function on the whole spacetime; it is normalised to vanish off the domain, so
that a development is determined by its domain and the values of its field there
(`PartialSolution.ext`). Every pair satisfying `IsCharacteristicDevelopment` gives a term of this
type (`IsCharacteristicDevelopment.toCharacteristicDevelopment`). -/
abbrev CharacteristicDevelopment (e : EquationOfState) (t₀ : ℝ)
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))) (W : Set (ℝ × EuclideanSpace ℝ (Fin n)))
    (φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (S₀ : Set (EuclideanSpace ℝ (Fin n)))
    (Ubar : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (UC : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :=
  PartialSolution (e.IsCharacteristicDevelopment t₀ Λ W φ S₀ Ubar UC)

/-- The domain and the field of a term of `CharacteristicDevelopment` form a development. -/
theorem CharacteristicDevelopment.isCharacteristicDevelopment
    (d : e.CharacteristicDevelopment t₀ Λ W φ S₀ Ubar UC) :
    e.IsCharacteristicDevelopment t₀ Λ W φ S₀ Ubar UC d.domain d.field := d.prop

/-- The development given by a pair `(D, U)`; the field is `U` on `D` and vanishes off `D`. -/
noncomputable abbrev IsCharacteristicDevelopment.toCharacteristicDevelopment
    (h : e.IsCharacteristicDevelopment t₀ Λ W φ S₀ Ubar UC D U) :
    e.CharacteristicDevelopment t₀ Λ W φ S₀ Ubar UC :=
  .ofIndicator D U (h.congr eqOn_indicator)

/-- **A development on the whole wedge is maximal**: the domain of every development lies in the
wedge. -/
theorem CharacteristicDevelopment.isMax_of_domain_eq
    {d : e.CharacteristicDevelopment t₀ Λ W φ S₀ Ubar UC}
    (hd : d.domain = characteristicWedge t₀ W φ) : IsMax d := fun d' h ↦ by
  have hsub : d'.domain ⊆ d.domain :=
    hd ▸ d'.isCharacteristicDevelopment.isWedgeDomain.subset
  exact PartialSolution.le_iff.2 ⟨hsub, fun _ hq ↦ ((PartialSolution.le_iff.1 h).2 (hsub hq)).symm⟩

/-! ### Constant states -/

/-- **The wedge of a constant state.** Let `U₀` be an admissible state and let `ζ` be a covector
which is future null for its sound cone. The constant state on the whole wedge
`{t₀ ≤ t, 0 ≤ ζ (p - q)}`, `q = (t₀, x₀)`, is a development of the constant data of
`isCharacteristicData_const`, for every group of periods on which `ζ` vanishes. It is maximal by
`CharacteristicDevelopment.isMax_of_domain_eq`. -/
theorem isCharacteristicDevelopment_const {U₀ : ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (hU : (U₀.1, U₀.2.2) ∈ e.domain) {ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ}
    (hζ : IsFutureNullCovector (e.soundSpeed (U₀.1, U₀.2.2), U₀.2.1) ζ)
    (hΛ : ∀ l ∈ Λ, ζ (0, l) = 0) (x₀ : EuclideanSpace ℝ (Fin n)) :
    e.IsCharacteristicDevelopment t₀ Λ univ (fun p ↦ ζ (p - (t₀, x₀)))
      {x | 0 < ζ ((t₀, x) - (t₀, x₀))} (fun _ ↦ U₀) (fun _ ↦ U₀)
      (characteristicWedge t₀ univ fun p ↦ ζ (p - (t₀, x₀))) (fun _ ↦ U₀) := by
  have hdata := isCharacteristicData_const (t₀ := t₀) hU hζ hΛ x₀
  have hslice : characteristicWedge t₀ univ (fun p ↦ ζ (p - (t₀, x₀))) ∩ {t₀} ×ˢ univ =
      {t₀} ×ˢ ({x | 0 < ζ ((t₀, x) - (t₀, x₀))} ∪
        characteristicEdge t₀ univ fun p ↦ ζ (p - (t₀, x₀))) := by
    ext ⟨t, x⟩
    simp only [mem_inter_iff, mem_characteristicWedge, mem_prod, mem_singleton_iff, mem_univ,
      and_true, true_imp_iff, mem_union, mem_ofPred_eq, mem_characteristicEdge, true_and]
    constructor
    · rintro ⟨⟨-, hx⟩, rfl⟩
      exact ⟨rfl, hx.lt_or_eq.imp_right Eq.symm⟩
    · rintro ⟨rfl, hx⟩
      exact ⟨⟨le_rfl, hx.elim le_of_lt fun h ↦ h.ge⟩, rfl⟩
  refine
    { isWedgeDomain := isWedgeDomain_characteristicWedge _ _ _
      add_mem := fun l hl q hq ↦ by
        rw [mem_characteristicWedge] at hq ⊢
        exact ⟨hq.1, fun _ ↦
          (hq.2 (mem_univ _)).trans_eq (hdata.phase_add l hl q (mem_univ _)).symm⟩
      hypersurface_subset := characteristicHypersurface_subset_characteristicWedge
      inter_initialSlice := hslice
      isSolution := isSolution_const ?_ _ hU
      apply_add := fun _ _ _ _ ↦ rfl
      apply_initial := fun _ _ ↦ rfl
      apply_hypersurface := fun _ _ ↦ rfl
      futureDomainOfDependence_eq := futureDomainOfDependence_subset.antisymm fun p hp ↦ ?_ }
  · exact (isWedgeDomain_characteristicWedge _ _ _).uniqueDiffOn (subset_univ _)
      (fun p _ ↦ by fun_prop) fun p hp ↦ (hdata.isFutureNullCovector p hp).comp_inr_ne_zero
  rw [acousticalCone_const]
  have hp' := (futureDomainOfDependence_characteristicWedge_const hζ (e.soundSpeed_pos hU) t₀
    (t₀, x₀)).symm.subset hp
  refine CompressibleEuler.mem_futureDomainOfDependence.2 ⟨hp, fun J x hx hinext ↦ ?_⟩
  obtain ⟨t, ht, htS⟩ := (CompressibleEuler.mem_futureDomainOfDependence.1 hp').2 J x hx hinext
  obtain ⟨ht₀, hxt⟩ := hslice.subset ⟨hx.mem t ht, htS⟩
  refine ⟨t, ht, hxt.imp (fun h ↦ ⟨ht₀, h⟩) fun h ↦ ?_⟩
  obtain rfl : t = t₀ := ht₀
  exact mk_mem_characteristicHypersurface_iff.2 h

end TauCeti.CompressibleEuler.EquationOfState
