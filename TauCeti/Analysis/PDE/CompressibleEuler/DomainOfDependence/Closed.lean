/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.DomainOfDependence.Basic
import TauCeti.Analysis.PDE.CompressibleEuler.CausalCurve.Basic
import TauCeti.Order.Interval.Set.OrdConnected

/-!
# Domains of dependence in relatively closed subsets

Let `O` be a subset of the half-space `[t₀, ∞) × E` in which every past-inextendible causal curve
ending at `p` reaches the initial slice. In a relatively closed subset `D` of `O`, a causal curve
may be past-inextendible because every continuation leaves `D`. It cannot stop before the initial
slice if each point of `D` is the end of a causal curve in `D` which starts on the initial
slice. For a constant cone with positive sound speed this applies to the wedge of a characteristic
hyperplane: through each of its points there is a null line, parallel to the hyperplane, which stays
in the wedge back to the initial slice.

## Main results

* `TauCeti.CompressibleEuler.mem_futureDomainOfDependence_inter_of_isClosed`: dependence on the
  initial slice in a relatively closed subset.
-/

public section

open Set

namespace TauCeti.CompressibleEuler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {κ : ℝ × E → ℝ × E} {O Z : Set (ℝ × E)} {p : ℝ × E} {t₀ : ℝ}

/-- **Dependence on the initial slice in a relatively closed subset.** Let `O` lie in the half-space
`[t₀, ∞) × E`, let `Z` be closed, and suppose that every point of `O ∩ Z` is the end of a past
causal curve in `O ∩ Z` which is defined at the time `t₀`. Then a point of `Z` which depends in `O`
on the initial slice depends on it in `O ∩ Z`. -/
theorem mem_futureDomainOfDependence_inter_of_isClosed (hO : O ⊆ Ici t₀ ×ˢ univ)
    (hZ : IsClosed Z)
    (hext : ∀ q ∈ O ∩ Z, ∃ J x, t₀ ∈ J ∧ IsPastCausalCurve κ (O ∩ Z) q J x)
    (hp : p ∈ futureDomainOfDependence κ O ({t₀} ×ˢ univ)) (hpZ : p ∈ Z) :
    p ∈ futureDomainOfDependence κ (O ∩ Z) ({t₀} ×ˢ univ) := by
  refine mem_futureDomainOfDependence.2
    ⟨⟨futureDomainOfDependence_subset hp, hpZ⟩, fun J x hx hinext ↦ ?_⟩
  suffices h : t₀ ∈ J from ⟨t₀, h, rfl, mem_univ _⟩
  -- Extend `x` to a past-inextendible curve `y` in `O`. It is defined on `[t₀, p.1]`.
  obtain ⟨J', y, hJ, hyx, hy, hyi⟩ :=
    (hx.mono inter_subset_left (eqOn_refl _ _)).exists_isPastInextendible
  obtain ⟨rfl, -⟩ := hyi.eq_Icc_and_mem_of_mem_futureDomainOfDependence hy hO Subset.rfl hp
  have hpJ : p.1 ∈ J := hx.isGreatest.1
  have hbdd : BddBelow J := ⟨t₀, fun t ht ↦ (hJ ht).1⟩
  have hglb : IsGLB J (sInf J) := isGLB_csInf ⟨_, hpJ⟩ hbdd
  have ha : sInf J ∈ Icc t₀ p.1 :=
    ⟨le_csInf ⟨_, hpJ⟩ fun t ht ↦ (hJ ht).1, csInf_le hbdd hpJ⟩
  -- By closedness `y` is in `Z` from the infimum `a` of `J` on, so `a ∈ J`.
  have hgraph : ContinuousOn (fun t ↦ (t, y t)) (Icc t₀ p.1) :=
    continuousOn_id.prodMk hy.continuousOn
  have haZ : (sInf J, y (sInf J)) ∈ Z := by
    refine hZ.closure_subset (((hgraph _ ha).mono hJ).mem_closure
      (csInf_mem_closure ⟨_, hpJ⟩ hbdd) fun t ht ↦ ?_)
    simpa only [hyx ht] using (hx.mem t ht).2
  have hsub : Icc (sInf J) p.1 ⊆ Icc t₀ p.1 := Icc_subset_Icc_left ha.1
  have hyZ : ∀ t ∈ Icc (sInf J) p.1, (t, y t) ∈ O ∩ Z := fun t ht ↦ by
    refine ⟨hy.mem t (hsub ht), ?_⟩
    rcases ht.1.eq_or_lt with rfl | hlt
    · exact haZ
    · have htJ := hx.ordConnected.Ioc_subset_of_isGLB hpJ hglb ⟨hlt, ht.2⟩
      rw [hyx htJ]
      exact (hx.mem t htJ).2
  have haJ : sInf J ∈ J := (isPastInextendible_iff.1 hinext _ y
    (hy.restrict ordConnected_Icc hsub ⟨ha.2, le_rfl⟩ hyZ fun _ _ ↦ rfl)
    (fun t ht ↦ ⟨csInf_le hbdd ht, hx.isGreatest.2 ht⟩) hyx).subset (left_mem_Icc.2 ha.2)
  -- A curve from the initial slice to `(a, x a)`, followed by `x`, is an extension of `x`.
  obtain ⟨K, z, hK, hz⟩ := hext _ (hx.mem _ haJ)
  obtain ⟨w, hw, -, hwx⟩ := hz.exists_union_eqOn hx ⟨haJ, fun t ht ↦ csInf_le hbdd ht⟩ rfl
  exact (isPastInextendible_iff.1 hinext _ w hw subset_union_right hwx).subset (.inl hK)

end TauCeti.CompressibleEuler
