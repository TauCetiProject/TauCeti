/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.CauchyJet
public import TauCeti.Analysis.PDE.CompressibleEuler.Characteristic.Hypersurface
public import TauCeti.Analysis.PDE.CompressibleEuler.DomainOfDependence.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.TangentCone.OneSided

/-!
# Characteristic data for the compressible Euler equations

In the characteristic Cauchy problem the Euler equations are solved in a wedge, with data given on
a piece of the initial slice `{t = t₀}` and on a sound-null hypersurface `C` which issues from its
edge. This file defines the data sets of that problem.

A *characteristic data set* consists of an open region `W` of spacetime, a `C¹` function `φ` on `W`
with nonvanishing differential, an open set `S₀ ⊆ ℝⁿ`, and data `Ū₀` on `S₀`, `C¹` up to the edge
`𝓔 = {x : (t₀, x) ∈ W, φ (t₀, x) = 0}`, and `Ū_C` on `C = {p ∈ W : t₀ ≤ t, φ = 0}`. The states of
both data are admissible, and everything is periodic for a group `Λ` of translations. The set `S₀`
is on the side `φ > 0` of the edge: `{t₀} × S₀` lies in the wedge, the half-space `t₀ ≤ t` with
`{φ < 0}` removed, and `S₀` contains every `x` near the edge with `φ (t₀, x) > 0`. This last
condition is what makes the edge lie in the closure of `S₀`. The data are required to satisfy:

1. `Ū₀ = Ū_C` on the edge;
2. *nullity*: `dφ` is future null for the acoustical cone of `Ū_C` at every point of `C`;
3. *constraint*: `Ū_C` satisfies the inner equation on `C`;
4. *compatibility of order 1*: at the edge, the derivative of a solution determined by `Ū₀` and the
   equations agrees with the derivative of `Ū_C` on the tangent space of `C`;
5. `C` *issues from the edge*: every point of `C` is the end of a past causal curve in `C`, for the
   acoustical cone of `Ū_C`, which starts at the time `t₀`.

The derivative in 4 is the *Cauchy jet* of `Ū₀`: the linear map `A` on spacetime which agrees with
the derivative of `Ū₀` on spatial vectors and has zero residual
(`TauCeti.CompressibleEuler.EquationOfState.cauchyJet`).

The derivatives of `Ū_C` along `C` are the values of `fderivWithin ℝ Ū_C C` on the tangent space
`ker dφ`, where they do not depend on choices, by
`TauCeti.CompressibleEuler.apply_eq_of_hasFDerivWithinAt_characteristicHypersurface`; conditions 3
and 4 only involve these values. The derivative of `Ū₀` at an edge point is taken within `S₀ ∪ 𝓔`,
which is a set of unique differentiability
(`TauCeti.CompressibleEuler.EquationOfState.IsCharacteristicData.uniqueDiffOn_initial`).

## Main declarations

* `TauCeti.CompressibleEuler.EquationOfState.IsCharacteristicData`: characteristic data sets.
* `TauCeti.CompressibleEuler.EquationOfState.IsCharacteristicData.congr`: only the values of `Ū₀`
  on `S₀ ∪ 𝓔` and those of `Ū_C` on `C` matter.
* `TauCeti.CompressibleEuler.EquationOfState.IsCharacteristicData.inter_lt`: the restriction of `C`
  to `t < T` gives a characteristic data set.
* `TauCeti.CompressibleEuler.EquationOfState.IsCharacteristicData.edge_subset_closure`: the edge
  lies in the closure of `S₀`.
* `TauCeti.CompressibleEuler.IsFutureNullCovector.exists_isPastCausalCurve`: for a constant cone,
  every point is the end of a past causal curve along which a given future null covector is
  constant.
* `TauCeti.CompressibleEuler.EquationOfState.isCharacteristicData_const`: constant states with a
  characteristic hyperplane.

## References

* A. D. Rendall, *Reduction of the characteristic initial value problem to the Cauchy problem and
  its applications to the Einstein equations*, Proc. R. Soc. Lond. A 427, 1990.
* T.-W. Luo and P. Yu, *On the stability of multi-dimensional rarefaction waves II: existence of
  solutions and applications to the Riemann problem*, arXiv:2305.06308.
-/

public section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace TauCeti.CompressibleEuler

/-- **Null curves of a constant cone.** Let `ζ` be a future null covector of the constant sound
speed and velocity `κ = (c, v)`, with `c ≥ 0`. For `t₀ ≤ p.1` there is a past causal curve on
`[t₀, p.1]` ending at `p` along which `ζ` is constant. -/
theorem IsFutureNullCovector.exists_isPastCausalCurve {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {κ : ℝ × E} {ζ : (ℝ × E) →L[ℝ] ℝ}
    (hζ : IsFutureNullCovector κ ζ) (hc : 0 ≤ κ.1) {t₀ : ℝ} {p : ℝ × E} (hp : t₀ ≤ p.1) :
    ∃ x, IsPastCausalCurve (fun _ ↦ κ) {q | t₀ ≤ q.1 ∧ ζ q = ζ p} p (Icc t₀ p.1) x := by
  -- The curve is the line of velocity `v - c N` through `p`, where `N` is the wave normal of `ζ`.
  refine ⟨_, isPastCausalCurve_segment (c₀ := κ.1) (v₀ := κ.2) (u := κ.2 - κ.1 • waveNormal ζ)
    ?_ hp fun t ht ↦ ⟨ht.1, ?_⟩⟩
  · rw [sub_sub_cancel_left, norm_neg, norm_smul, norm_waveNormal hζ.comp_inr_ne_zero, mul_one,
      Real.norm_of_nonneg hc]
  · have h : ((t, p.2 + (t - p.1) • (κ.2 - κ.1 • waveNormal ζ)) : ℝ × E) =
        p + (t - p.1) • (1, κ.2 - κ.1 • waveNormal ζ) := Prod.ext (by simp) (by simp)
    rw [h, map_add, map_smul, hζ.apply_nullGenerator_eq_zero, smul_zero, add_zero]

namespace EquationOfState

variable {n : ℕ}

/-! ### Characteristic data sets -/

/-- `e.IsCharacteristicData t₀ Λ W φ S₀ Ū₀ Ū_C`: a characteristic data set at the time `t₀` for the
equation of state `e` and the group `Λ` of periods. The region `W` is open, `φ` is `C¹` on `W` with
`dφ ≠ 0`, the data `Ū₀` live on the open set `S₀`, up to the edge
`𝓔 = {x : (t₀, x) ∈ W, φ (t₀, x) = 0}`, and the data `Ū_C` on the hypersurface
`C = {p ∈ W : t₀ ≤ t, φ p = 0}`. The states of the data are admissible. The set `{t₀} × S₀` lies in
the wedge, and `S₀` contains all points with `φ (t₀, x) > 0` in a neighbourhood of the edge; the
last condition is what makes the edge lie in the closure of `S₀`. Besides, the data satisfy the
conditions 1 to 5 of the module docstring. Only the values of `Ū₀` on `S₀ ∪ 𝓔` and those of `Ū_C`
on `C` matter, by `IsCharacteristicData.congr`. -/
structure IsCharacteristicData (e : EquationOfState) (t₀ : ℝ)
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))) (W : Set (ℝ × EuclideanSpace ℝ (Fin n)))
    (φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (S₀ : Set (EuclideanSpace ℝ (Fin n)))
    (Ubar : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (UC : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ) : Prop where
  /-- The region is open. -/
  isOpen_region : IsOpen W
  /-- The region is invariant under the periods. -/
  add_mem_region : ∀ l ∈ Λ, ∀ p ∈ W, (p.1, p.2 + l) ∈ W
  /-- The function defining the hypersurface is `C¹` on the region. -/
  contDiffOn_phase : ContDiffOn ℝ 1 φ W
  /-- The function defining the hypersurface is periodic. -/
  phase_add : ∀ l ∈ Λ, ∀ p ∈ W, φ (p.1, p.2 + l) = φ p
  /-- The differential of the function defining the hypersurface vanishes nowhere. -/
  fderiv_phase_ne_zero : ∀ p ∈ W, fderiv ℝ φ p ≠ 0
  /-- The initial data are given on an open set. -/
  isOpen_initial : IsOpen S₀
  /-- The set carrying the initial data is invariant under the periods. -/
  add_mem_initial : ∀ l ∈ Λ, ∀ x ∈ S₀, x + l ∈ S₀
  /-- The set carrying the initial data lies in the wedge. -/
  mk_mem_wedge : ∀ x ∈ S₀, (t₀, x) ∈ characteristicWedge t₀ W φ
  /-- Near the edge, the initial data are given on the whole side `φ > 0`. -/
  exists_isOpen_edge_subset : ∃ N : Set (EuclideanSpace ℝ (Fin n)), IsOpen N ∧
    characteristicEdge t₀ W φ ⊆ N ∧ ∀ x ∈ N, (t₀, x) ∈ W ∧ (0 < φ (t₀, x) → x ∈ S₀)
  /-- The initial data are `C¹` up to the edge. -/
  contDiffOn_initial : ContDiffOn ℝ 1 Ubar (S₀ ∪ characteristicEdge t₀ W φ)
  /-- The states of the initial data are admissible. -/
  mem_domain_initial : ∀ x ∈ S₀, ((Ubar x).1, (Ubar x).2.2) ∈ e.domain
  /-- The initial data are periodic. -/
  initial_add : ∀ l ∈ Λ, ∀ x ∈ S₀, Ubar (x + l) = Ubar x
  /-- The characteristic data are `C¹` on the hypersurface, up to its boundary. -/
  contDiffOn_char : ContDiffOn ℝ 1 UC (characteristicHypersurface t₀ W φ)
  /-- The states of the characteristic data are admissible. -/
  mem_domain_char : ∀ p ∈ characteristicHypersurface t₀ W φ, ((UC p).1, (UC p).2.2) ∈ e.domain
  /-- The characteristic data are periodic. -/
  char_add : ∀ l ∈ Λ, ∀ p ∈ characteristicHypersurface t₀ W φ, UC (p.1, p.2 + l) = UC p
  /-- Condition 1: the data agree on the edge. -/
  eq_on_edge : ∀ x ∈ characteristicEdge t₀ W φ, Ubar x = UC (t₀, x)
  /-- Condition 2, nullity: `dφ` is future null for the acoustical cone of the characteristic
  data. -/
  isFutureNullCovector : ∀ p ∈ characteristicHypersurface t₀ W φ,
    IsFutureNullCovector (e.acousticalCone UC p) (fderiv ℝ φ p)
  /-- Condition 3, the constraint: the characteristic data satisfy the inner equation. -/
  innerExpression_eq_zero : ∀ p ∈ characteristicHypersurface t₀ W φ,
    e.innerExpression (UC p) (fderiv ℝ φ p)
      (fderivWithin ℝ UC (characteristicHypersurface t₀ W φ) p) = 0
  /-- Condition 4, compatibility of order 1: on the tangent space of the hypersurface at an edge
  point, the Cauchy jet of the initial data is the derivative of the characteristic data. -/
  cauchyJet_eq : ∀ x ∈ characteristicEdge t₀ W φ, ∀ w, fderiv ℝ φ (t₀, x) w = 0 →
    e.cauchyJet (Ubar x) (fderivWithin ℝ Ubar (S₀ ∪ characteristicEdge t₀ W φ) x) w =
      fderivWithin ℝ UC (characteristicHypersurface t₀ W φ) (t₀, x) w
  /-- Condition 5: every point of the hypersurface is the end of a past causal curve in the
  hypersurface which starts at the time `t₀`. -/
  exists_isPastCausalCurve : ∀ p ∈ characteristicHypersurface t₀ W φ, ∃ J x, t₀ ∈ J ∧
    IsPastCausalCurve (e.acousticalCone UC) (characteristicHypersurface t₀ W φ) p J x

namespace IsCharacteristicData

variable {e : EquationOfState} {t₀ : ℝ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
  {W : Set (ℝ × EuclideanSpace ℝ (Fin n))} {φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
  {S₀ : Set (EuclideanSpace ℝ (Fin n))}
  {Ubar : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
  {UC : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
  {x : EuclideanSpace ℝ (Fin n)}

/-- The states of the initial data are admissible up to the edge. -/
theorem mem_domain_initial_union_edge (h : e.IsCharacteristicData t₀ Λ W φ S₀ Ubar UC)
    (hx : x ∈ S₀ ∪ characteristicEdge t₀ W φ) : ((Ubar x).1, (Ubar x).2.2) ∈ e.domain := by
  rcases hx with hx | hx
  · exact h.mem_domain_initial x hx
  · rw [h.eq_on_edge x hx]
    exact h.mem_domain_char _ (mk_mem_characteristicHypersurface_iff.2 hx)

/-- The edge is a regular hypersurface: the spatial part of `dφ` is nonzero there. -/
theorem fderiv_comp_inr_ne_zero (h : e.IsCharacteristicData t₀ Λ W φ S₀ Ubar UC)
    (hx : x ∈ characteristicEdge t₀ W φ) :
    (fderiv ℝ φ (t₀, x)).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))) ≠ 0 :=
  (h.isFutureNullCovector _ (mk_mem_characteristicHypersurface_iff.2 hx)).comp_inr_ne_zero

/-- The derivative of `φ (t₀, ·)` at an edge point. -/
private theorem hasFDerivAt_slice (h : e.IsCharacteristicData t₀ Λ W φ S₀ Ubar UC)
    (hx : x ∈ characteristicEdge t₀ W φ) :
    HasFDerivAt (fun y ↦ φ (t₀, y))
      ((fderiv ℝ φ (t₀, x)).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))) x :=
  ((h.contDiffOn_phase.contDiffAt (h.isOpen_region.mem_nhds
    (mem_characteristicEdge.1 hx).1)).differentiableAt one_ne_zero).hasFDerivAt_slice_snd

/-- Derivatives within the set carrying the initial data are unique at the edge points, which lie in
its closure. -/
private theorem uniqueDiffWithinAt_initial (h : e.IsCharacteristicData t₀ Λ W φ S₀ Ubar UC)
    (hx : x ∈ characteristicEdge t₀ W φ) : UniqueDiffWithinAt ℝ S₀ x := by
  obtain ⟨N, hN, hsub, hmem⟩ := h.exists_isOpen_edge_subset
  refine (h.hasFDerivAt_slice hx).uniqueDiffWithinAt_of_eventually_lt
    (h.fderiv_comp_inr_ne_zero hx) ?_
  filter_upwards [hN.mem_nhds (hsub hx)] with y hy hlt
  rw [(mem_characteristicEdge.1 hx).2] at hlt
  exact (hmem y hy).2 hlt

/-- **The edge lies in the closure of the set carrying the initial data.** -/
theorem edge_subset_closure (h : e.IsCharacteristicData t₀ Λ W φ S₀ Ubar UC) :
    characteristicEdge t₀ W φ ⊆ closure S₀ :=
  fun _ hx ↦ (h.uniqueDiffWithinAt_initial hx).mem_closure

/-- **Derivatives of the initial data up to the edge are unique**: the set carrying the initial data
together with the edge is a set of unique differentiability. -/
theorem uniqueDiffOn_initial (h : e.IsCharacteristicData t₀ Λ W φ S₀ Ubar UC) :
    UniqueDiffOn ℝ (S₀ ∪ characteristicEdge t₀ W φ) := by
  rintro x (hx | hx)
  · exact (h.isOpen_initial.uniqueDiffWithinAt hx).mono subset_union_left
  · exact (h.uniqueDiffWithinAt_initial hx).mono subset_union_left

/-- The set carrying the initial data does not meet the edge. -/
theorem disjoint_initial_edge (h : e.IsCharacteristicData t₀ Λ W φ S₀ Ubar UC) :
    Disjoint S₀ (characteristicEdge t₀ W φ) := by
  refine disjoint_left.2 fun x hxS hx ↦ h.fderiv_comp_inr_ne_zero hx ?_
  have hx' := mem_characteristicEdge.1 hx
  have hW : ∀ᶠ y in 𝓝 x, (t₀, y) ∈ W :=
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) t₀ x).continuousAt.eventually_mem
      (h.isOpen_region.mem_nhds hx'.1)
  -- On `S₀` the function `φ (t₀, ·)` is nonnegative, so it has a local minimum at the edge point.
  have hmin : IsLocalMin (fun y ↦ φ (t₀, y)) x := by
    filter_upwards [h.isOpen_initial.mem_nhds hxS, hW] with y h₁ h₂
    exact hx'.2.trans_le ((mem_characteristicWedge.1 (h.mk_mem_wedge y h₁)).2 h₂)
  exact hmin.hasFDerivAt_eq_zero (h.hasFDerivAt_slice hx)

/-- The hypersurface is invariant under the periods. -/
theorem add_mem_hypersurface (h : e.IsCharacteristicData t₀ Λ W φ S₀ Ubar UC)
    {l : EuclideanSpace ℝ (Fin n)} (hl : l ∈ Λ) {p : ℝ × EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ characteristicHypersurface t₀ W φ) :
    (p.1, p.2 + l) ∈ characteristicHypersurface t₀ W φ := by
  rw [mem_characteristicHypersurface] at hp ⊢
  exact ⟨h.add_mem_region l hl p hp.1, hp.2.1, (h.phase_add l hl p hp.1).trans hp.2.2⟩

/-- **Characteristic data only depend on the values of the fields where they are given**: those of
`Ū₀` on `S₀ ∪ 𝓔` and those of `Ū_C` on the hypersurface. -/
theorem congr {Ubar' : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    {UC' : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (h : e.IsCharacteristicData t₀ Λ W φ S₀ Ubar UC)
    (hbar : EqOn Ubar' Ubar (S₀ ∪ characteristicEdge t₀ W φ))
    (hchar : EqOn UC' UC (characteristicHypersurface t₀ W φ)) :
    e.IsCharacteristicData t₀ Λ W φ S₀ Ubar' UC' := by
  have hcone : EqOn (e.acousticalCone UC') (e.acousticalCone UC)
      (characteristicHypersurface t₀ W φ) := fun p hp ↦ by
    rw [acousticalCone_apply, acousticalCone_apply, hchar hp]
  exact
    { h with
      contDiffOn_initial := h.contDiffOn_initial.congr hbar
      mem_domain_initial := fun x hx ↦ by
        rw [hbar (.inl hx)]
        exact h.mem_domain_initial x hx
      initial_add := fun l hl x hx ↦ by
        rw [hbar (.inl hx), hbar (.inl (h.add_mem_initial l hl x hx))]
        exact h.initial_add l hl x hx
      contDiffOn_char := h.contDiffOn_char.congr hchar
      mem_domain_char := fun p hp ↦ by
        rw [hchar hp]
        exact h.mem_domain_char p hp
      char_add := fun l hl p hp ↦ by
        rw [hchar hp, hchar (h.add_mem_hypersurface hl hp)]
        exact h.char_add l hl p hp
      eq_on_edge := fun x hx ↦ by
        rw [hbar (.inr hx), hchar (mk_mem_characteristicHypersurface_iff.2 hx)]
        exact h.eq_on_edge x hx
      isFutureNullCovector := fun p hp ↦ by
        rw [hcone hp]
        exact h.isFutureNullCovector p hp
      innerExpression_eq_zero := fun p hp ↦ by
        rw [fderivWithin_congr hchar (hchar hp), hchar hp]
        exact h.innerExpression_eq_zero p hp
      cauchyJet_eq := fun x hx w hw ↦ by
        have hp := mk_mem_characteristicHypersurface_iff.2 hx
        rw [fderivWithin_congr hbar (hbar (.inr hx)), hbar (.inr hx),
          fderivWithin_congr hchar (hchar hp)]
        exact h.cauchyJet_eq x hx w hw
      exists_isPastCausalCurve := fun p hp ↦ by
        obtain ⟨J, x, hJ, hx⟩ := h.exists_isPastCausalCurve p hp
        exact ⟨J, x, hJ, (isPastCausalCurve_congr hcone).2 hx⟩ }

/-- If the edge is empty, then so is the hypersurface: this is condition 5. -/
theorem hypersurface_eq_empty (h : e.IsCharacteristicData t₀ Λ W φ S₀ Ubar UC)
    (hE : characteristicEdge t₀ W φ = ∅) : characteristicHypersurface t₀ W φ = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun p hp ↦ ?_
  obtain ⟨J, x, hJ, hx⟩ := h.exists_isPastCausalCurve p hp
  have hmem : x t₀ ∈ characteristicEdge t₀ W φ :=
    mk_mem_characteristicHypersurface_iff.1 (hx.mem t₀ hJ)
  rw [hE] at hmem
  exact hmem

/-- The condition on the initial set at the edge, for the part `t < T` of the region. -/
private theorem exists_isOpen_edge_subset_inter_lt
    (h : e.IsCharacteristicData t₀ Λ W φ S₀ Ubar UC) (T : ℝ) :
    ∃ N : Set (EuclideanSpace ℝ (Fin n)), IsOpen N ∧
      characteristicEdge t₀ (W ∩ {p | p.1 < T}) φ ⊆ N ∧
        ∀ x ∈ N, (t₀, x) ∈ W ∩ {p | p.1 < T} ∧ (0 < φ (t₀, x) → x ∈ S₀) := by
  by_cases hT : t₀ < T
  · obtain ⟨N, hN, hsub, hmem⟩ := h.exists_isOpen_edge_subset
    exact ⟨N, hN, (characteristicEdge_inter_lt hT).subset.trans hsub,
      fun x hx ↦ ⟨⟨(hmem x hx).1, hT⟩, (hmem x hx).2⟩⟩
  · exact ⟨∅, isOpen_empty, fun _ hx ↦ hT (mem_characteristicEdge.1 hx).1.2, fun _ hx ↦ hx.elim⟩

/-- **Restriction of the hypersurface to `t < T`.** Replacing the region by its part `t < T`, and
hence `C` by `C ∩ {t < T}`, gives a characteristic data set. If `T ≤ t₀`, its hypersurface and its
edge are empty. -/
theorem inter_lt (h : e.IsCharacteristicData t₀ Λ W φ S₀ Ubar UC) (T : ℝ) :
    e.IsCharacteristicData t₀ Λ (W ∩ {p | p.1 < T}) φ S₀ Ubar UC := by
  have hopen : IsOpen {p : ℝ × EuclideanSpace ℝ (Fin n) | p.1 < T} :=
    isOpen_lt continuous_fst continuous_const
  have hE : characteristicEdge t₀ (W ∩ {p | p.1 < T}) φ ⊆ characteristicEdge t₀ W φ :=
    characteristicEdge_inter.subset.trans inter_subset_left
  have hC : characteristicHypersurface t₀ (W ∩ {p | p.1 < T}) φ =
      characteristicHypersurface t₀ W φ ∩ {p | p.1 < T} := characteristicHypersurface_inter
  have hd (p : ℝ × EuclideanSpace ℝ (Fin n)) (hp : p.1 < T) :
      fderivWithin ℝ UC (characteristicHypersurface t₀ (W ∩ {p | p.1 < T}) φ) p =
        fderivWithin ℝ UC (characteristicHypersurface t₀ W φ) p := by
    rw [hC, fderivWithin_inter (hopen.mem_nhds hp)]
  exact
    { isOpen_region := h.isOpen_region.inter hopen
      add_mem_region := fun l hl p hp ↦ ⟨h.add_mem_region l hl p hp.1, hp.2⟩
      contDiffOn_phase := h.contDiffOn_phase.mono inter_subset_left
      phase_add := fun l hl p hp ↦ h.phase_add l hl p hp.1
      fderiv_phase_ne_zero := fun p hp ↦ h.fderiv_phase_ne_zero p hp.1
      isOpen_initial := h.isOpen_initial
      add_mem_initial := h.add_mem_initial
      mk_mem_wedge := fun x hx ↦ mem_characteristicWedge.2 ⟨le_rfl, fun hW ↦
        (mem_characteristicWedge.1 (h.mk_mem_wedge x hx)).2 hW.1⟩
      exists_isOpen_edge_subset := h.exists_isOpen_edge_subset_inter_lt T
      contDiffOn_initial := h.contDiffOn_initial.mono (union_subset_union_right _ hE)
      mem_domain_initial := h.mem_domain_initial
      initial_add := h.initial_add
      contDiffOn_char := h.contDiffOn_char.mono (hC.subset.trans inter_subset_left)
      mem_domain_char := fun p hp ↦ h.mem_domain_char p (hC.subset hp).1
      char_add := fun l hl p hp ↦ h.char_add l hl p (hC.subset hp).1
      eq_on_edge := fun x hx ↦ h.eq_on_edge x (hE hx)
      isFutureNullCovector := fun p hp ↦ h.isFutureNullCovector p (hC.subset hp).1
      innerExpression_eq_zero := fun p hp ↦ by
        rw [hd p (hC.subset hp).2]
        exact h.innerExpression_eq_zero p (hC.subset hp).1
      cauchyJet_eq := fun x hx w hw ↦ by
        have hT : t₀ < T := (mem_characteristicEdge.1 hx).1.2
        rw [hd (t₀, x) hT, characteristicEdge_inter_lt hT]
        exact h.cauchyJet_eq x (hE hx) w hw
      exists_isPastCausalCurve := fun p hp ↦ by
        obtain ⟨J, x, hJ, hx⟩ := h.exists_isPastCausalCurve p (hC.subset hp).1
        rw [hC] at hp ⊢
        exact ⟨J, x, hJ, hx.restrict hx.ordConnected Subset.rfl hx.isGreatest.1
          (fun t ht ↦ ⟨hx.mem t ht, (hx.isGreatest.2 ht).trans_lt hp.2⟩) fun _ _ ↦ rfl⟩ }

end IsCharacteristicData

/-! ### Constant states -/

/-- The hyperplane `{ζ = ζ (t₀, x₀)}` of a future null covector `ζ` is ruled by null lines, which
are causal curves of the constant state. -/
private theorem exists_isPastCausalCurve_const {e : EquationOfState} {t₀ : ℝ}
    {U₀ : ℝ × EuclideanSpace ℝ (Fin n) × ℝ} (hU : (U₀.1, U₀.2.2) ∈ e.domain)
    {ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ}
    (hζ : IsFutureNullCovector (e.soundSpeed (U₀.1, U₀.2.2), U₀.2.1) ζ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {p : ℝ × EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ characteristicHypersurface t₀ univ fun p ↦ ζ (p - (t₀, x₀))) :
    ∃ J x, t₀ ∈ J ∧ IsPastCausalCurve (e.acousticalCone fun _ ↦ U₀)
      (characteristicHypersurface t₀ univ fun p ↦ ζ (p - (t₀, x₀))) p J x := by
  obtain ⟨-, ht, hp⟩ := mem_characteristicHypersurface.1 hp
  obtain ⟨x, hx⟩ := hζ.exists_isPastCausalCurve (e.soundSpeed_pos hU).le ht
  rw [acousticalCone_const]
  refine ⟨_, x, left_mem_Icc.2 ht, hx.mono (fun q hq ↦ ?_) (eqOn_refl _ _)⟩
  rw [map_sub, sub_eq_zero] at hp
  refine mem_characteristicHypersurface.2 ⟨mem_univ _, hq.1, ?_⟩
  rw [map_sub, hq.2, hp, sub_self]

/-- **Constant data on a characteristic hyperplane.** Let `U₀` be an admissible state and let `ζ` be
a covector which is future null for its sound cone. Then `U₀` on the half-space `{ζ (t₀, x) > ζ q}`
and on the part `t₀ ≤ t` of the hyperplane `{ζ = ζ q}` through `q = (t₀, x₀)` is a characteristic
data set, for every group of periods on which `ζ` vanishes. -/
theorem isCharacteristicData_const {e : EquationOfState} {t₀ : ℝ}
    {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))} {U₀ : ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (hU : (U₀.1, U₀.2.2) ∈ e.domain) {ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ}
    (hζ : IsFutureNullCovector (e.soundSpeed (U₀.1, U₀.2.2), U₀.2.1) ζ)
    (hΛ : ∀ l ∈ Λ, ζ (0, l) = 0) (x₀ : EuclideanSpace ℝ (Fin n)) :
    e.IsCharacteristicData t₀ Λ univ (fun p ↦ ζ (p - (t₀, x₀)))
      {x | 0 < ζ ((t₀, x) - (t₀, x₀))} (fun _ ↦ U₀) (fun _ ↦ U₀) := by
  have hadd (p : ℝ × EuclideanSpace ℝ (Fin n)) (l : EuclideanSpace ℝ (Fin n)) (hl : l ∈ Λ) :
      ζ ((p.1, p.2 + l) - (t₀, x₀)) = ζ (p - (t₀, x₀)) := by
    have hs : ((p.1, p.2 + l) : ℝ × EuclideanSpace ℝ (Fin n)) - (t₀, x₀) =
        (p - (t₀, x₀)) + (0, l) := by
      refine Prod.ext (by simp) ?_
      simp only [Prod.snd_sub, Prod.snd_add]
      abel
    rw [hs, map_add, hΛ l hl, add_zero]
  have hfd (p : ℝ × EuclideanSpace ℝ (Fin n)) :
      fderiv ℝ (fun p ↦ ζ (p - (t₀, x₀))) p = ζ := by
    rw [fderiv_comp_sub, ζ.fderiv]
  exact
    { isOpen_region := isOpen_univ
      add_mem_region := fun _ _ _ _ ↦ mem_univ _
      contDiffOn_phase := (ζ.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
      phase_add := fun l hl p _ ↦ hadd p l hl
      fderiv_phase_ne_zero := fun p _ ↦ by rw [hfd]; exact hζ.ne_zero
      isOpen_initial := isOpen_lt continuous_const (by fun_prop)
      add_mem_initial := fun l hl x (hx : 0 < ζ ((t₀, x) - (t₀, x₀))) ↦
        hx.trans_eq (hadd (t₀, x) l hl).symm
      mk_mem_wedge := fun x (hx : 0 < ζ ((t₀, x) - (t₀, x₀))) ↦
        mem_characteristicWedge.2 ⟨le_rfl, fun _ ↦ hx.le⟩
      exists_isOpen_edge_subset :=
        ⟨univ, isOpen_univ, subset_univ _, fun _ _ ↦ ⟨mem_univ _, fun hx ↦ hx⟩⟩
      contDiffOn_initial := contDiffOn_const
      mem_domain_initial := fun _ _ ↦ hU
      initial_add := fun _ _ _ _ ↦ rfl
      contDiffOn_char := contDiffOn_const
      mem_domain_char := fun _ _ ↦ hU
      char_add := fun _ _ _ _ ↦ rfl
      eq_on_edge := fun _ _ ↦ rfl
      isFutureNullCovector := fun p _ ↦ by
        rw [hfd, acousticalCone_apply]
        exact hζ
      innerExpression_eq_zero := fun p _ ↦ by rw [fderivWithin_const_apply, map_zero]
      cauchyJet_eq := fun x _ w _ ↦ by
        rw [fderivWithin_const_apply, fderivWithin_const_apply, map_zero]
      exists_isPastCausalCurve := fun _ hp ↦ exists_isPastCausalCurve_const hU hζ x₀ hp }

end EquationOfState

end TauCeti.CompressibleEuler
