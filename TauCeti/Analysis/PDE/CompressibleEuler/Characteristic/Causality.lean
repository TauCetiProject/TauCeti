/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.CausalPast
public import TauCeti.Analysis.PDE.CompressibleEuler.Characteristic.Data
import TauCeti.Analysis.PDE.CompressibleEuler.CausalCurve.Basic
import TauCeti.Analysis.PDE.CompressibleEuler.CausalCurve.CausalPast
import TauCeti.Analysis.PDE.CompressibleEuler.Characteristic.Generator
import TauCeti.Analysis.PDE.CompressibleEuler.DomainOfDependence.Openness
import TauCeti.Topology.LocallyClosed

/-!
# Causality up to a characteristic hypersurface

Consider a characteristic data set for the compressible Euler equations at the time `t₀`: initial
data on `S₀`, and data on the sound-null hypersurface `C = {φ = 0}`. Let `U` be a classical solution
with these data on a relatively open subset `D` of the wedge `{t₀ ≤ t} \ {φ < 0}` which contains
`C`. Past-inextendible causal curves in `D` can end on `C`, and `D` is not relatively open in the
half-space at the points of `C`, so the causal theory of half-space domains does not apply.

If `φ` is `C²`, then the past-inextendible causal curves which end on `C` are its null generators,
the integral curves of the null velocity
(`TauCeti.CompressibleEuler.IsCausalCurve.hasDerivWithinAt_of_characteristicHypersurface`), and
these reach the initial slice. Hence causal pasts of points which depend on the data set
`({t₀} × S₀) ∪ C` are compact. Suppose moreover that the initial slice of `D` lies over `S₀` and the
edge. Then the data set has the same domain of dependence in `D` as the initial slice, and this
domain of dependence is its own domain of dependence. It is relatively open in the wedge if also the
points of `D` after the time `t₀` which are outside the region `W` of `φ` are interior points of
`D`.

For `φ` of class `C¹` the null generators can branch, and a point of `C` need not depend on the
initial slice.

## Main results

All of these are in the namespace `TauCeti.CompressibleEuler.EquationOfState.IsCharacteristicData`.

* `hypersurface_subset_futureDomainOfDependence`: the points of `C` depend on the initial slice.
* `causalPast_subset_hypersurface`: the causal pasts of the points of `C` lie in `C`.
* `futureDomainOfDependence_union`: the data set and the initial slice have the same domain of
  dependence.
* `isCompact_causalPast`: compactness of causal pasts.
* `futureDomainOfDependence_mem_nhdsWithin`: openness of the domain of dependence relative to the
  wedge.
* `futureDomainOfDependence_idem`: idempotence.

## References

* Alan D. Rendall, *Reduction of the characteristic initial value problem to the Cauchy problem and
  its applications to the Einstein equations*, Proc. R. Soc. Lond. A 427 (1990).
* Ettore Minguzzi, *Lorentzian causality theory*, Living Rev. Relativ. 22 (2019), §3.
* Tian-Wen Luo and Pin Yu, *On the stability of multi-dimensional rarefaction waves II: existence of
  solutions and applications to the Riemann problem* (arXiv:2305.06308).
-/

public section

open Filter Set Topology

namespace TauCeti.CompressibleEuler.EquationOfState.IsCharacteristicData

variable {n : ℕ} {e : EquationOfState} {t₀ : ℝ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
  {W D : Set (ℝ × EuclideanSpace ℝ (Fin n))} {φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
  {S₀ : Set (EuclideanSpace ℝ (Fin n))}
  {Ubar : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
  {UC U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
  {p : ℝ × EuclideanSpace ℝ (Fin n)}

/-- Every point of the hypersurface is the end of a past causal curve in it from the initial slice,
for the cone field of a field which attains the characteristic data. -/
private theorem exists_isPastCausalCurve_Icc (h : e.IsCharacteristicData t₀ Λ W φ S₀ Ubar UC)
    (hUC : EqOn U UC (characteristicHypersurface t₀ W φ))
    (hp : p ∈ characteristicHypersurface t₀ W φ) : ∃ x,
      IsPastCausalCurve (e.acousticalCone U) (characteristicHypersurface t₀ W φ) p
        (Icc t₀ p.1) x := by
  have hκ : EqOn (e.acousticalCone UC) (e.acousticalCone U) (characteristicHypersurface t₀ W φ) :=
    fun q hq ↦ by simp only [acousticalCone_apply, hUC hq]
  obtain ⟨J, x, ht, hx⟩ := h.exists_isPastCausalCurve p hp
  have hJ : Icc t₀ p.1 ⊆ J := hx.ordConnected.out ht hx.isGreatest.1
  exact ⟨x, ((isPastCausalCurve_congr hκ).1 hx).restrict ordConnected_Icc hJ
    (right_mem_Icc.2 (hx.isGreatest.2 ht)) (fun t ht ↦ hx.mem t (hJ ht)) fun _ _ ↦ rfl⟩

/-- On the hypersurface, `dφ` is future null for the cone field of a field which attains the
characteristic data. -/
private theorem isFutureNullCovector_of_eqOn (h : e.IsCharacteristicData t₀ Λ W φ S₀ Ubar UC)
    (hUC : EqOn U UC (characteristicHypersurface t₀ W φ))
    (hp : p ∈ characteristicHypersurface t₀ W φ) :
    IsFutureNullCovector (e.acousticalCone U p) (fderiv ℝ φ p) := by
  rw [acousticalCone_apply, hUC hp, ← acousticalCone_apply]
  exact h.isFutureNullCovector p hp

/-- **The points of the hypersurface depend on the initial slice.** Let `U` be a classical solution
on `D` with the values `Ū_C` on `C`, where `D` lies in the wedge and is relatively open in it at the
points of `C`. If `φ` is `C²`, then every past-inextendible causal curve in `D` which ends on `C`
reaches the initial slice. -/
theorem hypersurface_subset_futureDomainOfDependence
    (h : e.IsCharacteristicData t₀ Λ W φ S₀ Ubar UC)
    (hφ : ContDiffOn ℝ 2 φ W) (hU : e.IsSolution D U)
    (hUC : EqOn U UC (characteristicHypersurface t₀ W φ)) (hD : D ⊆ characteristicWedge t₀ W φ)
    (hDC : ∀ p ∈ characteristicHypersurface t₀ W φ, D ∈ 𝓝[characteristicWedge t₀ W φ] p) :
    characteristicHypersurface t₀ W φ ⊆
      futureDomainOfDependence (e.acousticalCone U) D ({t₀} ×ˢ univ) := fun p hp ↦ by
  obtain ⟨x, hx⟩ := h.exists_isPastCausalCurve_Icc hUC hp
  exact mem_futureDomainOfDependence_of_characteristicHypersurface h.isOpen_region hφ
    (fun q hq ↦ h.isFutureNullCovector_of_eqOn hUC hq) hD hDC hU.contDiffOn_acousticalCone
    ⟨_, x, left_mem_Icc.2 (mem_characteristicHypersurface.1 hp).2.1, hx⟩

/-- **Causal pasts of points of the hypersurface stay in it.** In the setting of
`hypersurface_subset_futureDomainOfDependence`, the causal past in `D` of a point of `C` lies in
`C`. -/
theorem causalPast_subset_hypersurface (h : e.IsCharacteristicData t₀ Λ W φ S₀ Ubar UC)
    (hφ : ContDiffOn ℝ 2 φ W) (hU : e.IsSolution D U)
    (hUC : EqOn U UC (characteristicHypersurface t₀ W φ)) (hD : D ⊆ characteristicWedge t₀ W φ)
    (hDC : ∀ p ∈ characteristicHypersurface t₀ W φ, D ∈ 𝓝[characteristicWedge t₀ W φ] p)
    (hp : p ∈ characteristicHypersurface t₀ W φ) :
    causalPast (e.acousticalCone U) D p ⊆ characteristicHypersurface t₀ W φ := by
  obtain ⟨x, hx⟩ := h.exists_isPastCausalCurve_Icc hUC hp
  exact causalPast_subset_characteristicHypersurface h.isOpen_region hφ
    (fun q hq ↦ h.isFutureNullCovector_of_eqOn hUC hq) hD hDC hU.contDiffOn_acousticalCone
    ⟨_, x, left_mem_Icc.2 (mem_characteristicHypersurface.1 hp).2.1, hx⟩

/-- The data set contains the initial slice of `D`, if this slice lies over `S₀` and the edge. -/
private theorem inter_slice_subset
    (hS : D ∩ {t₀} ×ˢ univ ⊆ {t₀} ×ˢ (S₀ ∪ characteristicEdge t₀ W φ)) :
    D ∩ {t₀} ×ˢ univ ⊆ {t₀} ×ˢ S₀ ∪ characteristicHypersurface t₀ W φ := fun q hq ↦ by
  obtain ⟨ht, hx⟩ := hS hq
  refine hx.imp (fun hx ↦ ⟨ht, hx⟩) fun hx ↦ ?_
  obtain rfl : q.1 = t₀ := ht
  exact mk_mem_characteristicHypersurface_iff.2 hx

/-- The points of the data set in `D` depend on the initial slice. -/
private theorem inter_dataSet_subset (h : e.IsCharacteristicData t₀ Λ W φ S₀ Ubar UC)
    (hφ : ContDiffOn ℝ 2 φ W) (hU : e.IsSolution D U)
    (hUC : EqOn U UC (characteristicHypersurface t₀ W φ)) (hD : D ⊆ characteristicWedge t₀ W φ)
    (hDC : ∀ p ∈ characteristicHypersurface t₀ W φ, D ∈ 𝓝[characteristicWedge t₀ W φ] p) :
    D ∩ ({t₀} ×ˢ S₀ ∪ characteristicHypersurface t₀ W φ) ⊆
      futureDomainOfDependence (e.acousticalCone U) D ({t₀} ×ˢ univ) := by
  rintro q ⟨hqD, hq | hq⟩
  · exact inter_subset_futureDomainOfDependence ⟨hqD, hq.1, mem_univ _⟩
  · exact h.hypersurface_subset_futureDomainOfDependence hφ hU hUC hD hDC hq

/-- **The data set has the domain of dependence of the initial slice.** In the setting of
`hypersurface_subset_futureDomainOfDependence`, let the initial slice of `D` lie in
`{t₀} × (S₀ ∪ 𝓔)`, where `𝓔` is the edge. Then a point of `D` depends on `({t₀} × S₀) ∪ C` if and
only if all past-inextendible causal curves ending at it reach the time `t₀`. -/
theorem futureDomainOfDependence_union (h : e.IsCharacteristicData t₀ Λ W φ S₀ Ubar UC)
    (hφ : ContDiffOn ℝ 2 φ W) (hU : e.IsSolution D U)
    (hUC : EqOn U UC (characteristicHypersurface t₀ W φ)) (hD : D ⊆ characteristicWedge t₀ W φ)
    (hDC : ∀ p ∈ characteristicHypersurface t₀ W φ, D ∈ 𝓝[characteristicWedge t₀ W φ] p)
    (hS : D ∩ {t₀} ×ˢ univ ⊆ {t₀} ×ˢ (S₀ ∪ characteristicEdge t₀ W φ)) :
    futureDomainOfDependence (e.acousticalCone U) D
        ({t₀} ×ˢ S₀ ∪ characteristicHypersurface t₀ W φ) =
      futureDomainOfDependence (e.acousticalCone U) D ({t₀} ×ˢ univ) :=
  futureDomainOfDependence_eq_of_subset (inter_slice_subset hS)
    (h.inter_dataSet_subset hφ hU hUC hD hDC)

/-- **Causal pasts are compact.** In the setting of
`hypersurface_subset_futureDomainOfDependence`, let `D` be locally closed. By
`isClosed_characteristicWedge` and `IsLocallyClosed.of_forall_mem_nhdsWithin`, this holds if `D` is
relatively open in the wedge. The causal past in `D` of a point which depends on the data set
`({t₀} × S₀) ∪ C` is compact. -/
theorem isCompact_causalPast (h : e.IsCharacteristicData t₀ Λ W φ S₀ Ubar UC)
    (hφ : ContDiffOn ℝ 2 φ W) (hU : e.IsSolution D U)
    (hUC : EqOn U UC (characteristicHypersurface t₀ W φ)) (hD : D ⊆ characteristicWedge t₀ W φ)
    (hDc : IsLocallyClosed D)
    (hDC : ∀ p ∈ characteristicHypersurface t₀ W φ, D ∈ 𝓝[characteristicWedge t₀ W φ] p)
    (hp : p ∈ futureDomainOfDependence (e.acousticalCone U) D
      ({t₀} ×ˢ S₀ ∪ characteristicHypersurface t₀ W φ)) :
    IsCompact (causalPast (e.acousticalCone U) D p) :=
  CompressibleEuler.isCompact_causalPast hDc
    (fun _ hq ↦ ⟨(mem_characteristicWedge.1 (hD hq)).1, mem_univ _⟩)
    hU.continuousOn_acousticalCone Subset.rfl (futureDomainOfDependence_subset_of_inter_subset
      (h.inter_dataSet_subset hφ hU hUC hD hDC) hp)

/-- **The domain of dependence is relatively open in the wedge.** In the setting of
`futureDomainOfDependence_union`, let `D` contain `C` and be relatively open in the wedge, and
suppose that the points of `D` after the time `t₀` which are not in the region `W` of `φ` are
interior points of `D`. Then the domain of dependence in `D` of the data set `({t₀} × S₀) ∪ C` is
relatively open in the wedge.

The assumption on the points outside `W` holds if `D ⊆ W`. It does not follow from the conditions on
the data, which do not restrict the shape of the wedge at the frontier of `W`, and it cannot be
omitted. For example, let `U` be constant, let `W` be a union of disjoint small balls after the time
`t₀` which shrink to a point `p` and do not meet its causal past, let `φ < 0` on `W`, and let `D` be
the wedge. No causal curve in `D` can be continued into the past from the last point of a ball. So
these points do not depend on the initial slice, but their limit `p` does. -/
theorem futureDomainOfDependence_mem_nhdsWithin (h : e.IsCharacteristicData t₀ Λ W φ S₀ Ubar UC)
    (hφ : ContDiffOn ℝ 2 φ W) (hU : e.IsSolution D U)
    (hUC : EqOn U UC (characteristicHypersurface t₀ W φ)) (hD : D ⊆ characteristicWedge t₀ W φ)
    (hCD : characteristicHypersurface t₀ W φ ⊆ D)
    (hDo : ∀ p ∈ D, D ∈ 𝓝[characteristicWedge t₀ W φ] p)
    (hDW : ∀ p ∈ D, p ∉ W → t₀ < p.1 → D ∈ 𝓝 p)
    (hS : D ∩ {t₀} ×ˢ univ ⊆ {t₀} ×ˢ (S₀ ∪ characteristicEdge t₀ W φ))
    (hp : p ∈ futureDomainOfDependence (e.acousticalCone U) D
      ({t₀} ×ˢ S₀ ∪ characteristicHypersurface t₀ W φ)) :
    futureDomainOfDependence (e.acousticalCone U) D
        ({t₀} ×ˢ S₀ ∪ characteristicHypersurface t₀ W φ) ∈ 𝓝[characteristicWedge t₀ W φ] p := by
  refine nhdsWithin_le_of_mem (hDo p (futureDomainOfDependence_subset hp)) ?_
  rw [h.futureDomainOfDependence_union hφ hU hUC hD (fun q hq ↦ hDo q (hCD hq)) hS] at hp ⊢
  have hDc : IsLocallyClosed D := (isClosed_characteristicWedge h.isOpen_region
    hφ.continuousOn).isLocallyClosed.of_forall_mem_nhdsWithin hD hDo
  refine CompressibleEuler.futureDomainOfDependence_mem_nhdsWithin hDc
    (fun q hq ↦ ⟨(mem_characteristicWedge.1 (hD hq)).1, mem_univ _⟩)
    hU.continuousOn_acousticalCone (fun q hq hqt ↦ ?_) isOpen_univ hp
  by_cases hqC : q ∈ characteristicHypersurface t₀ W φ
  · -- Continue along a null generator.
    obtain ⟨x, hx⟩ := h.exists_isPastCausalCurve_Icc hUC hqC
    exact ⟨t₀, hqt, x, hx.mono hCD (eqOn_refl _ _)⟩
  -- The other points after the time `t₀` are interior points of `D`, where causal curves continue.
  have hqD : D ∈ 𝓝 q := by
    by_cases hqW : q ∈ W
    · have hpos : 0 < φ q := ((mem_characteristicWedge.1 (hD hq)).2 hqW).lt_of_ne fun h₀ ↦
        hqC (mem_characteristicHypersurface.2 ⟨hqW, hqt.le, h₀.symm⟩)
      have hK : characteristicWedge t₀ W φ ∈ 𝓝 q := by
        filter_upwards [continuous_fst.continuousAt.eventually_const_lt hqt,
          (hφ.continuousOn.continuousAt (h.isOpen_region.mem_nhds hqW)).eventually_const_lt hpos]
          with y hyt hy
        exact mem_characteristicWedge.2 ⟨le_of_lt hyt, fun _ ↦ le_of_lt hy⟩
      exact nhdsWithin_eq_nhds.2 hK ▸ hDo q hq
    · exact hDW q hq hqW hqt
  exact exists_lt_isPastCausalCurve_Icc (mem_nhdsWithin_of_mem_nhds hqD)
    (hU.continuousOn_acousticalCone q hq) (hU.acousticalCone_fst_pos hq)

/-- **Idempotence.** In the setting of `futureDomainOfDependence_union`, every point of the domain
of dependence `D'` of the data set `({t₀} × S₀) ∪ C` in `D` still depends on the data set when the
causal curves have to stay in `D'`. -/
theorem futureDomainOfDependence_idem (h : e.IsCharacteristicData t₀ Λ W φ S₀ Ubar UC)
    (hφ : ContDiffOn ℝ 2 φ W) (hU : e.IsSolution D U)
    (hUC : EqOn U UC (characteristicHypersurface t₀ W φ)) (hD : D ⊆ characteristicWedge t₀ W φ)
    (hDC : ∀ p ∈ characteristicHypersurface t₀ W φ, D ∈ 𝓝[characteristicWedge t₀ W φ] p)
    (hS : D ∩ {t₀} ×ˢ univ ⊆ {t₀} ×ˢ (S₀ ∪ characteristicEdge t₀ W φ)) :
    futureDomainOfDependence (e.acousticalCone U)
        (futureDomainOfDependence (e.acousticalCone U) D
          ({t₀} ×ˢ S₀ ∪ characteristicHypersurface t₀ W φ))
        ({t₀} ×ˢ S₀ ∪ characteristicHypersurface t₀ W φ) =
      futureDomainOfDependence (e.acousticalCone U) D
        ({t₀} ×ˢ S₀ ∪ characteristicHypersurface t₀ W φ) :=
  futureDomainOfDependence_futureDomainOfDependence_of_subset Subset.rfl
    (inter_slice_subset hS) (h.inter_dataSet_subset hφ hU hUC hD hDC)

end TauCeti.CompressibleEuler.EquationOfState.IsCharacteristicData
