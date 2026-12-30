/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.Characteristic.Hypersurface
public import TauCeti.Analysis.PDE.CompressibleEuler.DomainOfDependence.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Calculus.Deriv.Slope

/-!
# Characteristic data for the compressible Euler equations

In the characteristic Cauchy problem the Euler equations are solved in a wedge, with data given on
a piece of the initial slice `{t = t₀}` and on a sound-null hypersurface `C` which issues from its
edge. This file defines the data sets of that problem.

A *characteristic data set* consists of an open region `W` of spacetime, a `C¹` function `φ` on `W`
with nonvanishing differential, an open set `S₀ ⊆ ℝⁿ`, and data `Ū₀` on `S₀`, `C¹` up to the edge
`𝓔 = {x : (t₀, x) ∈ W, φ (t₀, x) = 0}`, and `Ū_C` on `C = {p ∈ W : t₀ ≤ t, φ = 0}`. All of them are
periodic for a group `Λ` of translations. The data are required to satisfy:

1. `Ū₀ = Ū_C` on the edge;
2. *nullity*: `dφ` is future null for the acoustical cone of `Ū_C` at every point of `C`;
3. *constraint*: `Ū_C` satisfies the inner equation on `C`;
4. *compatibility of order 1*: at the edge, the derivative of a solution determined by `Ū₀` and the
   equations agrees with the derivative of `Ū_C` on the tangent space of `C`;
5. `C` *issues from the edge*: every point of `C` is the end of a past causal curve in `C`, for the
   acoustical cone of `Ū_C`, which starts at the time `t₀`.

The derivative in 4 is the *Cauchy jet* of `Ū₀`: the linear map `A` on spacetime which agrees with
the derivative of `Ū₀` on spatial vectors and has zero residual.

The derivatives of `Ū_C` along `C` are the values of `fderivWithin ℝ Ū_C C` on the tangent space
`ker dφ`, where they do not depend on choices, by
`TauCeti.CompressibleEuler.apply_eq_of_hasFDerivWithinAt_characteristicHypersurface`; conditions 3
and 4 only involve these values. The derivative of `Ū₀` at an edge point is taken within `S₀ ∪ 𝓔`,
which is a set of unique differentiability
(`TauCeti.CompressibleEuler.EquationOfState.IsCharacteristicData.uniqueDiffOn_initial`).

## Main declarations

* `TauCeti.CompressibleEuler.EquationOfState.cauchyJet`: the Cauchy jet, characterised by
  `TauCeti.CompressibleEuler.EquationOfState.eq_cauchyJet_iff`.
* `TauCeti.CompressibleEuler.EquationOfState.IsCharacteristicData`: characteristic data sets.
* `TauCeti.CompressibleEuler.EquationOfState.IsCharacteristicData.inter_lt`: the restriction of `C`
  to `t < T` gives a characteristic data set.
* `TauCeti.CompressibleEuler.EquationOfState.IsCharacteristicData.edge_subset_closure`: the edge
  lies in the closure of `S₀`.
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

namespace EquationOfState

variable {n : ℕ}

/-! ### The Cauchy jet -/

section CauchyJet

variable (e : EquationOfState)

/-- The residual of the derivative `dt ⊗ Y` is `Y`: the Euler system in material form is solved for
the time derivative. -/
theorem residual_fst_smulRight (U Y : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    e.residual U ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n))).smulRight Y) = Y := by
  simp [residual_apply]

/-- The Cauchy jet at the state `U` of a spatial derivative `A'`: the derivative of a field with
value `U` and spatial derivative `A'` which solves the Euler equations at the point. Its time
derivative is the one computed from the equations. -/
noncomputable def cauchyJet (U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (A' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) × ℝ :=
  A'.comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n))) -
    (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n))).smulRight
      (e.residual U (A'.comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n)))))

/-- The Cauchy jet maps `(a, w)` to `A' w - a R`, with `R` the residual of the time-independent
extension of `A'`. -/
theorem cauchyJet_apply (U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (A' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (q : ℝ × EuclideanSpace ℝ (Fin n)) :
    e.cauchyJet U A' q = A' q.2 - q.1 •
      e.residual U (A'.comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n)))) := (rfl)

/-- On spatial vectors the Cauchy jet is the given derivative. -/
@[simp]
theorem cauchyJet_zero_mk (U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (A' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : e.cauchyJet U A' (0, w) = A' w := by
  rw [cauchyJet_apply, zero_smul, sub_zero]

/-- The Cauchy jet solves the Euler equations. -/
@[simp]
theorem residual_cauchyJet (U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (A' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    e.residual U (e.cauchyJet U A') = 0 := by
  rw [cauchyJet, map_sub, residual_fst_smulRight, sub_self]

/-- The Cauchy jet of the zero derivative is zero. -/
@[simp]
theorem cauchyJet_zero (U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    e.cauchyJet U (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) × ℝ) = 0 := by
  refine ContinuousLinearMap.ext fun q ↦ ?_
  simp [cauchyJet_apply]

/-- **The Cauchy jet is the unique solution of the equations** among the derivatives with the given
values on spatial vectors. -/
theorem eq_cauchyJet_iff {U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    {A : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    {A' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) × ℝ} :
    A = e.cauchyJet U A' ↔ e.residual U A = 0 ∧ ∀ w, A (0, w) = A' w := by
  constructor
  · rintro rfl
    exact ⟨e.residual_cauchyJet U A', e.cauchyJet_zero_mk U A'⟩
  · rintro ⟨hA, h⟩
    have hsplit : A = e.cauchyJet U A' + (ContinuousLinearMap.fst ℝ ℝ
        (EuclideanSpace ℝ (Fin n))).smulRight (A (1, 0) - e.cauchyJet U A' (1, 0)) := by
      refine ContinuousLinearMap.ext fun q ↦ ?_
      have hq : q = q.1 • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) + (0, q.2) :=
        Prod.ext (by simp) (by simp)
      have h₁ : A q = q.1 • A (1, 0) + A' q.2 := by
        conv_lhs => rw [hq]
        rw [map_add, map_smul, h]
      have h₂ : e.cauchyJet U A' q = q.1 • e.cauchyJet U A' (1, 0) + A' q.2 := by
        conv_lhs => rw [hq]
        rw [map_add, map_smul, cauchyJet_zero_mk]
      change A q = e.cauchyJet U A' q + q.1 • (A (1, 0) - e.cauchyJet U A' (1, 0))
      rw [h₁, h₂, smul_sub]
      abel
    have hY : A (1, 0) - e.cauchyJet U A' (1, 0) = 0 := by
      have hr := hA
      rw [hsplit, map_add, residual_cauchyJet, residual_fst_smulRight, zero_add] at hr
      exact hr
    rw [hY] at hsplit
    rw [hsplit]
    exact ContinuousLinearMap.ext fun q ↦ by
      change e.cauchyJet U A' q + q.1 • (0 : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) = _
      rw [smul_zero, add_zero]

variable {e}

/-- The derivative of a classical solution is the Cauchy jet of its spatial derivative. -/
theorem IsSolution.fderivWithin_eq_cauchyJet {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ} (h : e.IsSolution D U)
    {q : ℝ × EuclideanSpace ℝ (Fin n)} (hq : q ∈ D) :
    fderivWithin ℝ U D q = e.cauchyJet (U q) ((fderivWithin ℝ U D q).comp
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))) :=
  (eq_cauchyJet_iff e).2 ⟨h.residual_eq_zero hq, fun _ ↦ rfl⟩

end CauchyJet

/-! ### Characteristic data sets -/

/-- `e.IsCharacteristicData t₀ Λ W φ S₀ Ū₀ Ū_C`: a characteristic data set at the time `t₀` for the
equation of state `e` and the group `Λ` of periods. The region `W` is open, `φ` is `C¹` on `W` with
`dφ ≠ 0`, the data `Ū₀` live on the open set `S₀`, up to the edge
`𝓔 = {x : (t₀, x) ∈ W, φ (t₀, x) = 0}`, and the data `Ū_C` on the hypersurface
`C = {p ∈ W : t₀ ≤ t, φ p = 0}`. Only the values of `Ū₀` on `S₀ ∪ 𝓔` and those of `Ū_C` on `C`
matter. -/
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

/-- Some spatial vector points from an edge point to the side `φ > 0`. -/
theorem exists_fderiv_pos (h : e.IsCharacteristicData t₀ Λ W φ S₀ Ubar UC)
    (hx : x ∈ characteristicEdge t₀ W φ) : ∃ w, 0 < fderiv ℝ φ (t₀, x) (0, w) := by
  obtain ⟨u, hu⟩ := ContinuousLinearMap.exists_ne_zero (h.fderiv_comp_inr_ne_zero hx)
  have hu' : fderiv ℝ φ (t₀, x) (0, u) ≠ 0 := hu
  refine ⟨fderiv ℝ φ (t₀, x) (0, u) • u, ?_⟩
  have hs : ((0 : ℝ), fderiv ℝ φ (t₀, x) (0, u) • u) =
      fderiv ℝ φ (t₀, x) (0, u) • ((0 : ℝ), u) := by simp
  rw [hs, map_smul, smul_eq_mul]
  exact mul_self_pos.2 hu'

/-- The derivative of `φ` along a spatial ray from an edge point. -/
private theorem hasDerivAt_ray (h : e.IsCharacteristicData t₀ Λ W φ S₀ Ubar UC)
    (hx : x ∈ characteristicEdge t₀ W φ) (w : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun τ : ℝ ↦ φ (t₀, x + τ • w)) (fderiv ℝ φ (t₀, x) (0, w)) 0 := by
  have hφ : HasFDerivAt φ (fderiv ℝ φ (t₀, x)) (t₀, x) :=
    ((h.contDiffOn_phase.contDiffAt (h.isOpen_region.mem_nhds hx.1)).differentiableAt
      one_ne_zero).hasFDerivAt
  have hray : HasDerivAt (fun τ : ℝ ↦ (t₀, x + τ • w)) (0, w) 0 := by
    refine (hasDerivAt_const (0 : ℝ) t₀).prodMk ?_
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
  exact hφ.comp_hasDerivAt_of_eq (0 : ℝ) hray (by simp)

/-- A spatial ray from an edge point which points to the side `φ > 0` enters the set carrying the
initial data. -/
theorem eventually_add_smul_mem_initial (h : e.IsCharacteristicData t₀ Λ W φ S₀ Ubar UC)
    (hx : x ∈ characteristicEdge t₀ W φ) {w : EuclideanSpace ℝ (Fin n)}
    (hw : 0 < fderiv ℝ φ (t₀, x) (0, w)) : ∀ᶠ τ : ℝ in 𝓝[>] 0, x + τ • w ∈ S₀ := by
  obtain ⟨N, hN, hsub, hmem⟩ := h.exists_isOpen_edge_subset
  have hc : Continuous fun τ : ℝ ↦ x + τ • w := by fun_prop
  have hNτ : (fun τ : ℝ ↦ x + τ • w) ⁻¹' N ∈ 𝓝 (0 : ℝ) :=
    hc.continuousAt.preimage_mem_nhds (hN.mem_nhds (by simpa using hsub hx))
  filter_upwards [mem_nhdsWithin_of_mem_nhds hNτ,
    (h.hasDerivAt_ray hx w).hasDerivWithinAt.eventually_nhdsGT_lt_of_pos hw] with τ h₁ h₂
  refine (hmem _ h₁).2 ?_
  have h₃ : φ (t₀, x + (0 : ℝ) • w) < φ (t₀, x + τ • w) := h₂
  rwa [zero_smul, add_zero, hx.2] at h₃

/-- **The edge lies in the closure of the set carrying the initial data.** -/
theorem edge_subset_closure (h : e.IsCharacteristicData t₀ Λ W φ S₀ Ubar UC) :
    characteristicEdge t₀ W φ ⊆ closure S₀ := by
  intro x hx
  obtain ⟨w, hw⟩ := h.exists_fderiv_pos hx
  have hc : Continuous fun τ : ℝ ↦ x + τ • w := by fun_prop
  have ht : Tendsto (fun τ : ℝ ↦ x + τ • w) (𝓝[>] 0) (𝓝 x) :=
    (hc.tendsto' 0 x (by simp)).mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto ht (h.eventually_add_smul_mem_initial hx hw)

/-- The set carrying the initial data does not meet the edge. -/
theorem disjoint_initial_edge (h : e.IsCharacteristicData t₀ Λ W φ S₀ Ubar UC) :
    Disjoint S₀ (characteristicEdge t₀ W φ) := by
  refine disjoint_left.2 fun x hxS hx ↦ ?_
  obtain ⟨w, hw⟩ := h.exists_fderiv_pos hx
  have hc : Continuous fun τ : ℝ ↦ x + τ • w := by fun_prop
  have hS : (fun τ : ℝ ↦ x + τ • w) ⁻¹' S₀ ∈ 𝓝 (0 : ℝ) :=
    hc.continuousAt.preimage_mem_nhds (h.isOpen_initial.mem_nhds (by simpa using hxS))
  have hc' : Continuous fun τ : ℝ ↦ (t₀, x + τ • w) := by fun_prop
  have hW : (fun τ : ℝ ↦ (t₀, x + τ • w)) ⁻¹' W ∈ 𝓝 (0 : ℝ) :=
    hc'.continuousAt.preimage_mem_nhds (h.isOpen_region.mem_nhds (by simpa using hx.1))
  -- On `S₀` the function `φ` is nonnegative, so it has a local minimum at the edge point.
  have hle : ∀ᶠ τ : ℝ in 𝓝 0, φ (t₀, x + (0 : ℝ) • w) ≤ φ (t₀, x + τ • w) := by
    filter_upwards [hS, hW] with τ h₁ h₂
    have h₀ : φ (t₀, x + (0 : ℝ) • w) = 0 := by rw [zero_smul, add_zero, hx.2]
    exact h₀.trans_le ((h.mk_mem_wedge _ h₁).2 h₂)
  have hmin : IsLocalMin (fun τ : ℝ ↦ φ (t₀, x + τ • w)) 0 := hle
  exact hw.ne' (hmin.hasDerivAt_eq_zero (h.hasDerivAt_ray hx w))

/-- **Derivatives of the initial data up to the edge are unique**: the set carrying the initial data
together with the edge is a set of unique differentiability. -/
theorem uniqueDiffOn_initial (h : e.IsCharacteristicData t₀ Λ W φ S₀ Ubar UC) :
    UniqueDiffOn ℝ (S₀ ∪ characteristicEdge t₀ W φ) := by
  rintro x (hx | hx)
  · exact (h.isOpen_initial.uniqueDiffWithinAt hx).mono subset_union_left
  -- The tangent cone contains the half-space of vectors pointing to the side `φ > 0`.
  have hcone (w : EuclideanSpace ℝ (Fin n)) (hw : 0 < fderiv ℝ φ (t₀, x) (0, w)) :
      w ∈ tangentConeAt ℝ (S₀ ∪ characteristicEdge t₀ W φ) x := by
    have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 :=
      nhdsWithin_mono 0 fun τ (hτ : 0 < τ) ↦ hτ.ne'
    exact mem_tangentConeAt_of_add_smul_mem (tendsto_id'.2 hle)
      ((h.eventually_add_smul_mem_initial hx hw).mono fun _ hτ ↦ .inl hτ)
  refine ⟨?_, subset_closure (.inr hx)⟩
  have htop : Submodule.span ℝ (tangentConeAt ℝ (S₀ ∪ characteristicEdge t₀ W φ) x) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun w ↦ ?_
    obtain ⟨u, hu⟩ := h.exists_fderiv_pos hx
    -- Write `w` as the difference of `w + k u` and `k u`, both in the half-space.
    obtain ⟨k, hk, hwk⟩ : ∃ k : ℝ, 0 < k ∧
        0 < fderiv ℝ φ (t₀, x) (0, w) + k * fderiv ℝ φ (t₀, x) (0, u) := by
      refine ⟨(|fderiv ℝ φ (t₀, x) (0, w)| + 1) / fderiv ℝ φ (t₀, x) (0, u),
        div_pos (by positivity) hu, ?_⟩
      rw [div_mul_cancel₀ _ hu.ne']
      linarith [neg_abs_le (fderiv ℝ φ (t₀, x) (0, w))]
    have hsmul : fderiv ℝ φ (t₀, x) (0, k • u) = k * fderiv ℝ φ (t₀, x) (0, u) := by
      have hs : ((0 : ℝ), k • u) = k • ((0 : ℝ), u) := by simp
      rw [hs, map_smul, smul_eq_mul]
    have hadd : fderiv ℝ φ (t₀, x) (0, w + k • u) =
        fderiv ℝ φ (t₀, x) (0, w) + k * fderiv ℝ φ (t₀, x) (0, u) := by
      have hs : ((0 : ℝ), w + k • u) = (0, w) + (0, k • u) := by simp
      rw [hs, map_add, hsmul]
    have h₁ := Submodule.subset_span (R := ℝ) (hcone (w + k • u) (by rw [hadd]; exact hwk))
    have h₂ := Submodule.subset_span (R := ℝ)
      (hcone (k • u) (by rw [hsmul]; exact mul_pos hk hu))
    simpa using Submodule.sub_mem _ h₁ h₂
  rw [htop]
  exact dense_univ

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
  · exact ⟨∅, isOpen_empty, fun _ hx ↦ hT hx.1.2, fun _ hx ↦ hx.elim⟩

/-- **Restriction of the hypersurface to `t < T`.** Replacing the region by its part `t < T`, and
hence `C` by `C ∩ {t < T}`, gives a characteristic data set. If `T ≤ t₀`, its hypersurface and its
edge are empty. -/
theorem inter_lt (h : e.IsCharacteristicData t₀ Λ W φ S₀ Ubar UC) (T : ℝ) :
    e.IsCharacteristicData t₀ Λ (W ∩ {p | p.1 < T}) φ S₀ Ubar UC := by
  have hopen : IsOpen {p : ℝ × EuclideanSpace ℝ (Fin n) | p.1 < T} :=
    isOpen_lt continuous_fst continuous_const
  have hE : characteristicEdge t₀ (W ∩ {p | p.1 < T}) φ ⊆ characteristicEdge t₀ W φ :=
    fun _ hx ↦ ⟨hx.1.1, hx.2⟩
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
      mk_mem_wedge := fun x hx ↦ ⟨le_rfl, fun hW ↦ (h.mk_mem_wedge x hx).2 hW.1⟩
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
        rw [hd (t₀, x) hx.1.2, characteristicEdge_inter_lt hx.1.2]
        exact h.cauchyJet_eq x (hE hx) w hw
      exists_isPastCausalCurve := fun p hp ↦ by
        obtain ⟨J, x, hJ, hx⟩ := h.exists_isPastCausalCurve p (hC.subset hp).1
        rw [hC] at hp ⊢
        exact ⟨J, x, hJ, ⟨⟨hx.ordConnected, fun t ht ↦ ⟨hx.mem t ht,
          (hx.isGreatest.2 ht).trans_lt hp.2⟩, hx.locallyLipschitzOn, hx.ae_norm_sub_le⟩,
          hx.isGreatest, hx.apply_fst⟩⟩ }

end IsCharacteristicData

/-! ### Constant states -/

/-- The hyperplane `{ζ = ζ (t₀, x₀)}` of a future null covector `ζ` is ruled by the null generators,
which are lines of velocity `v - c N` and hence causal curves of the constant state. -/
private theorem exists_isPastCausalCurve_const {e : EquationOfState} {t₀ : ℝ}
    {U₀ : ℝ × EuclideanSpace ℝ (Fin n) × ℝ} (hU : (U₀.1, U₀.2.2) ∈ e.domain)
    {ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ}
    (hζ : IsFutureNullCovector (e.soundSpeed (U₀.1, U₀.2.2), U₀.2.1) ζ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {p : ℝ × EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ characteristicHypersurface t₀ univ fun p ↦ ζ (p - (t₀, x₀))) :
    ∃ J x, t₀ ∈ J ∧ IsPastCausalCurve (e.acousticalCone fun _ ↦ U₀)
      (characteristicHypersurface t₀ univ fun p ↦ ζ (p - (t₀, x₀))) p J x := by
  have hline (t : ℝ) : ζ ((t, p.2 + (t - p.1) • (U₀.2.1 -
      e.soundSpeed (U₀.1, U₀.2.2) • waveNormal ζ)) - (t₀, x₀)) = 0 := by
    have hs : ((t, p.2 + (t - p.1) • (U₀.2.1 - e.soundSpeed (U₀.1, U₀.2.2) • waveNormal ζ)) :
        ℝ × EuclideanSpace ℝ (Fin n)) - (t₀, x₀) = (p - (t₀, x₀)) +
          (t - p.1) • (1, U₀.2.1 - e.soundSpeed (U₀.1, U₀.2.2) • waveNormal ζ) := by
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        ring
      · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd]
        abel
    have h₀ : ζ (p - (t₀, x₀)) = 0 := hp.2.2
    have h₁ : ζ (1, U₀.2.1 - e.soundSpeed (U₀.1, U₀.2.2) • waveNormal ζ) = 0 :=
      hζ.apply_generator
    rw [hs, map_add, map_smul, h₀, h₁, smul_zero, add_zero]
  refine ⟨Icc t₀ p.1, fun t ↦ p.2 + (t - p.1) • (U₀.2.1 -
    e.soundSpeed (U₀.1, U₀.2.2) • waveNormal ζ), left_mem_Icc.2 hp.2.1,
    isPastCausalCurve_const_add_smul ordConnected_Icc (isGreatest_Icc hp.2.1) _
      (fun t ht ↦ ⟨mem_univ _, ht.1, hline t⟩) fun t _ _ ↦ ?_⟩
  rw [acousticalCone_apply]
  change ‖U₀.2.1 - e.soundSpeed (U₀.1, U₀.2.2) • waveNormal ζ - U₀.2.1‖ ≤
    e.soundSpeed (U₀.1, U₀.2.2)
  rw [sub_sub_cancel_left, norm_neg, norm_smul, norm_waveNormal hζ.comp_inr_ne_zero, mul_one,
    Real.norm_of_nonneg (e.soundSpeed_pos hU).le]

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
      mk_mem_wedge := fun x (hx : 0 < ζ ((t₀, x) - (t₀, x₀))) ↦ ⟨le_rfl, fun _ ↦ hx.le⟩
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
        rw [fderivWithin_const_apply, fderivWithin_const_apply, cauchyJet_zero]
      exists_isPastCausalCurve := fun _ hp ↦ exists_isPastCausalCurve_const hU hζ x₀ hp }

end EquationOfState

end TauCeti.CompressibleEuler
