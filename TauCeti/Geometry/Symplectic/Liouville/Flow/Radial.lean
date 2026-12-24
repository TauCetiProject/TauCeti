/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Reeb.Basic
public import TauCeti.Geometry.Symplectic.Liouville.Flow.BoundaryTime
import TauCeti.Geometry.Contact.Flat
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.RegularValue
import TauCeti.Geometry.Symplectic.Hamiltonian.Reeb.Liouville
import TauCeti.Geometry.Symplectic.Liouville.ClosedCharacteristic

/-!
# The radial function of the flow-out of a Liouville subdomain

Let `V` be a Liouville domain in a manifold `M`, for a symplectic form `ω` with primitive `α`, and
let the Liouville field `Z`, `ι_Z ω = α`, be complete, with flow `ψ`. The manifold `M` need not be a
completion of `V`: the case of interest is a subdomain `V` of a larger Liouville domain `W`, inside
a completion of `W`. Every trajectory of `Z` through the boundary `∂V` crosses it once, so the
**flow-out** `U = ⋃ₜ ψₜ(∂V)` (`TauCeti.liouvilleFlowOut`) carries the **radial function** `ρ` with
`ρ(ψₜ(y)) = eᵗ` for `y ∈ ∂V` (`TauCeti.liouvilleFlowOutRadius`), the exponential of the boundary
time `TauCeti.liouvilleBoundaryTime`. It satisfies `dρ(Z) = ρ` and is at most `1` exactly on `V`,
and the bands `{c ≤ ρ ≤ d}` of `U` are compact for all `0 < c`. The collar radial functions of
`TauCeti.IsLiouvilleDomain.exists_collarRadialFunction` have the same properties without
completeness, but on a collar `e^{-ε} < ρ < e^ε` whose width is not under control. Here every level
`c > 0` is available. Radial Hamiltonians whose profile starts to rise deep inside `V`, as in the
construction of the Viterbo transfer map, need this.

As on the cylindrical end of a completion
(`TauCeti.IsLiouvilleCompletion.exists_periodic_hamiltonianVectorField_iff_reebVectorField`), the
Hamiltonian field `X_ρ` is the reversed Reeb field of the boundary, now on every level `c > 0`. The
flow satisfies `ψₜ^* ω = eᵗ ω` and `ψₜ^* ρ = eᵗ ρ`, so it preserves `X_ρ`; and along a
parametrization `ι : S → M` of the boundary, `dι(R) = -X_ρ` for the Reeb field `R` of the contact
form `ι^* α`. Hence `X_ρ` has a `T`-periodic orbit on the level `c` of the flow-out exactly when `R`
has a `T`-periodic orbit.

## Main definitions

* `TauCeti.liouvilleFlowOut Z V`: the points whose Liouville trajectory meets the boundary of `V`.
* `TauCeti.liouvilleFlowOutRadius Z V`: the radial function `ρ` of the flow-out.

## Main results

* `TauCeti.mem_liouvilleFlowOut_iff`, `TauCeti.flowOf_mem_liouvilleFlowOut_iff`: for any complete
  `C¹` field the flow-out consists of the points reached from the boundary, and it is invariant
  under the flow.

In the namespace `TauCeti.IsLiouvilleDomain`:

* `liouvilleFlowOutRadius_flowOf_of_mem_frontier`, `liouvilleFlowOutRadius_flowOf_of_mem`:
  `ρ(ψₜ y) = eᵗ` for `y ∈ ∂V`, and `ρ(ψₛ x) = eˢ ρ(x)` on the flow-out.
* `mem_iff_liouvilleFlowOutRadius_le_one`, `mem_frontier_iff_liouvilleFlowOutRadius_eq_one`,
  `mem_interior_iff_liouvilleFlowOutRadius_lt_one`: a point of the flow-out lies in `V`, on `∂V` or
  in the interior of `V` exactly when `ρ ≤ 1`, `ρ = 1` or `ρ < 1`.
* `isCompact_liouvilleFlowOutRadius_band`: the bands `{c ≤ ρ ≤ d}`, `0 < c`, are compact.
* `isOpen_liouvilleFlowOut`, `contMDiffAt_liouvilleFlowOutRadius`,
  `mvfderiv_liouvilleFlowOutRadius_apply`: the flow-out is open, `ρ` is smooth on it, and
  `dρ(Z) = ρ`.
* `mfderiv_flowOf_comp_reebVectorField`: `d(ψₜ ∘ ι)(R) = -X_ρ`.
* `exists_periodic_hamiltonianVectorField_iff_reebVectorField`: the periods of `X_ρ` on each level
  `c > 0` are the Reeb periods of the boundary.

In the namespace `TauCeti.IsLiouvilleCompletion`:

* `liouvilleFlowOut_eq_compl_liouvilleSkeleton`,
  `liouvilleFlowOutRadius_eq_liouvilleRadialCoordinate`: on a completion of `V` the flow-out is the
  complement of the skeleton, and `ρ` extends the radial coordinate of the cylindrical end.
* `liouvilleRadialCoordinate_le_liouvilleFlowOutRadius`: outside a Liouville subdomain `V` of `W`,
  the radial coordinate of the completion of `W` is at most the radial function of the flow-out of
  `∂V`.

## References

* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Sections 3 and 7(7a).
* C. Viterbo, *Functors and computations in Floer homology with applications. I*, Geom. Funct.
  Anal. 9 (1999), 985–1033, Section 1.
* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 3.5 (hypersurfaces of contact type and their characteristic line fields).
-/

public section

open Filter Function Module Set
open scoped Manifold Topology

namespace TauCeti

section Def

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- The **flow-out** of the boundary of `V` under the Liouville field `Z`: the points whose
trajectory meets the boundary of `V`. -/
def liouvilleFlowOut (Z : (x : M) → TangentSpace I x) (V : Set M) : Set M :=
  {x | ∃ t : ℝ, flowOf Z t x ∈ frontier V}

/-- The **radial function** `ρ = e^τ` of the flow-out of the boundary of `V` under the Liouville
field `Z`, where `τ` is the boundary time `TauCeti.liouvilleBoundaryTime Z V`: it is `eᵗ` at the
point reached from the boundary of `V` by flowing for the time `t ∈ ℝ`
(`TauCeti.IsLiouvilleDomain.liouvilleFlowOutRadius_flowOf_of_mem_frontier`). Its values off the
flow-out `TauCeti.liouvilleFlowOut Z V` are junk. -/
noncomputable def liouvilleFlowOutRadius (Z : (x : M) → TangentSpace I x) (V : Set M) (x : M) : ℝ :=
  Real.exp (liouvilleBoundaryTime Z V x)

variable {Z : (x : M) → TangentSpace I x} {V : Set M} {x : M}

theorem mem_liouvilleFlowOut : x ∈ liouvilleFlowOut Z V ↔ ∃ t : ℝ, flowOf Z t x ∈ frontier V :=
  Iff.rfl

/-- The radial function is the exponential of the boundary time. -/
theorem liouvilleFlowOutRadius_def (x : M) :
    liouvilleFlowOutRadius Z V x = Real.exp (liouvilleBoundaryTime Z V x) :=
  (rfl)

theorem liouvilleFlowOutRadius_pos (x : M) : 0 < liouvilleFlowOutRadius Z V x :=
  Real.exp_pos _

/-- The boundary of `V` lies in its flow-out. -/
theorem frontier_subset_liouvilleFlowOut : frontier V ⊆ liouvilleFlowOut Z V :=
  fun x hx ↦ ⟨0, by rwa [flowOf_zero Z x]⟩

section Complete

variable [T2Space M] [BoundarylessManifold I M] [IsManifold I 1 M]
  (hZ : ContMDiff I I.tangent 1 (T% Z)) (hc : IsCompleteVectorField Z)
include hZ hc

/-- For a complete `C¹` field, the flow-out consists of the points reached from the boundary by the
flow. -/
theorem mem_liouvilleFlowOut_iff :
    x ∈ liouvilleFlowOut Z V ↔ ∃ t : ℝ, ∃ y ∈ frontier V, flowOf Z t y = x := by
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨-t, _, ht, ?_⟩, ?_⟩
  · rw [flowOf_flowOf hZ hc, neg_add_cancel, flowOf_zero Z]
  · rintro ⟨t, y, hy, rfl⟩
    exact ⟨-t, by rwa [flowOf_flowOf hZ hc, neg_add_cancel, flowOf_zero Z]⟩

/-- The flow-out is invariant under the flow of a complete `C¹` field. -/
theorem flowOf_mem_liouvilleFlowOut_iff (s : ℝ) :
    flowOf Z s x ∈ liouvilleFlowOut Z V ↔ x ∈ liouvilleFlowOut Z V := by
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨t + s, by rwa [← flowOf_flowOf hZ hc]⟩, fun ⟨t, ht⟩ ↦ ⟨t - s, ?_⟩⟩
  rwa [flowOf_flowOf hZ hc, sub_add_cancel]

end Complete

end Def

namespace IsLiouvilleDomain

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {V : Set M} {Z : (x : M) → TangentSpace I x}
  {x y : M} {t : ℝ}

/-! ### The flow-out and its radial function -/

section Radius

variable [BoundarylessManifold I M] (h : IsLiouvilleDomain ω α V)
  (hZ : RoughForm.interior Z ω.val = α.val) (hc : IsCompleteVectorField Z)
include h hZ hc

/-- The radial function of the point `ψ_t(y)` reached from a boundary point `y` is `eᵗ`. -/
theorem liouvilleFlowOutRadius_flowOf_of_mem_frontier (hy : y ∈ frontier V) (t : ℝ) :
    liouvilleFlowOutRadius Z V (flowOf Z t y) = Real.exp t := by
  rw [liouvilleFlowOutRadius_def, h.liouvilleBoundaryTime_flowOf_of_mem_frontier hZ hc hy]

/-- The radial function is `1` on the boundary. -/
theorem liouvilleFlowOutRadius_of_mem_frontier (hy : y ∈ frontier V) :
    liouvilleFlowOutRadius Z V y = 1 := by
  simpa only [flowOf_zero Z, Real.exp_zero] using
    h.liouvilleFlowOutRadius_flowOf_of_mem_frontier hZ hc hy 0

/-- **The Liouville flow rescales the radial function**: `ρ(ψ_s x) = eˢ ρ(x)` on the flow-out. -/
theorem liouvilleFlowOutRadius_flowOf_of_mem (hx : x ∈ liouvilleFlowOut Z V) (s : ℝ) :
    liouvilleFlowOutRadius Z V (flowOf Z s x) = Real.exp s * liouvilleFlowOutRadius Z V x := by
  have hZ1 : ContMDiff I I.tangent 1 (T% Z) := (h.contMDiff_of_interior_eq hZ).of_le (by simp)
  obtain ⟨t, y, hy, rfl⟩ := (mem_liouvilleFlowOut_iff hZ1 hc).1 hx
  rw [flowOf_flowOf hZ1 hc, h.liouvilleFlowOutRadius_flowOf_of_mem_frontier hZ hc hy,
    h.liouvilleFlowOutRadius_flowOf_of_mem_frontier hZ hc hy, Real.exp_add]

/-- A point of the flow-out lies in the Liouville domain exactly when its radial function is at
most `1`. -/
theorem mem_iff_liouvilleFlowOutRadius_le_one (hx : x ∈ liouvilleFlowOut Z V) :
    x ∈ V ↔ liouvilleFlowOutRadius Z V x ≤ 1 := by
  have hZ1 : ContMDiff I I.tangent 1 (T% Z) := (h.contMDiff_of_interior_eq hZ).of_le (by simp)
  obtain ⟨t, y, hy, rfl⟩ := (mem_liouvilleFlowOut_iff hZ1 hc).1 hx
  rw [h.flowOf_mem_iff_of_mem_frontier hZ hc hy,
    h.liouvilleFlowOutRadius_flowOf_of_mem_frontier hZ hc hy, Real.exp_le_one_iff]

/-- A point of the flow-out lies on the boundary of the Liouville domain exactly when its radial
function is `1`. -/
theorem mem_frontier_iff_liouvilleFlowOutRadius_eq_one (hx : x ∈ liouvilleFlowOut Z V) :
    x ∈ frontier V ↔ liouvilleFlowOutRadius Z V x = 1 := by
  have hZ1 : ContMDiff I I.tangent 1 (T% Z) := (h.contMDiff_of_interior_eq hZ).of_le (by simp)
  refine ⟨h.liouvilleFlowOutRadius_of_mem_frontier hZ hc, fun h₁ ↦ ?_⟩
  obtain ⟨t, y, hy, rfl⟩ := (mem_liouvilleFlowOut_iff hZ1 hc).1 hx
  rw [h.liouvilleFlowOutRadius_flowOf_of_mem_frontier hZ hc hy, Real.exp_eq_one_iff] at h₁
  rwa [h₁, flowOf_zero Z]

/-- A point of the flow-out lies in the interior of the Liouville domain exactly when its radial
function is less than `1`. -/
theorem mem_interior_iff_liouvilleFlowOutRadius_lt_one (hx : x ∈ liouvilleFlowOut Z V) :
    x ∈ interior V ↔ liouvilleFlowOutRadius Z V x < 1 := by
  rw [lt_iff_le_and_ne, ← h.mem_iff_liouvilleFlowOutRadius_le_one hZ hc hx, Ne,
    ← h.mem_frontier_iff_liouvilleFlowOutRadius_eq_one hZ hc hx, h.isClosed.frontier_eq,
    Set.mem_sdiff, not_and, not_not]
  exact ⟨fun hi ↦ ⟨interior_subset hi, fun _ ↦ hi⟩, fun ⟨hxV, hi⟩ ↦ hi hxV⟩

/-- **The bands of the radial function are compact**: for `0 < c`, the part of the flow-out where
`c ≤ ρ ≤ d` is the image of `[log c, log d] × ∂V` under the Liouville flow. -/
theorem isCompact_liouvilleFlowOutRadius_band [CompleteSpace E] {c : ℝ} (hc₀ : 0 < c) (d : ℝ) :
    IsCompact {x | x ∈ liouvilleFlowOut Z V ∧ liouvilleFlowOutRadius Z V x ∈ Icc c d} := by
  have hZ1 : ContMDiff I I.tangent 1 (T% Z) := (h.contMDiff_of_interior_eq hZ).of_le (by simp)
  rcases le_or_gt d 0 with hd | hd
  · convert isCompact_empty using 1
    exact eq_empty_iff_forall_notMem.2 fun x hx ↦ (hc₀.trans_le (hx.2.1.trans hx.2.2)).not_ge hd
  have hV : IsCompact (frontier V) :=
    h.isCompact.of_isClosed_subset isClosed_frontier h.isClosed.frontier_subset
  convert (isCompact_Icc (a := Real.log c) (b := Real.log d)).prod hV |>.image
    (f := fun p : ℝ × M ↦ flowOf Z p.1 p.2) ?_ using 1
  · ext x
    constructor
    · rintro ⟨hx, hcx, hxd⟩
      obtain ⟨t, y, hy, rfl⟩ := (mem_liouvilleFlowOut_iff hZ1 hc).1 hx
      rw [h.liouvilleFlowOutRadius_flowOf_of_mem_frontier hZ hc hy] at hcx hxd
      exact ⟨(t, y), ⟨⟨(Real.log_le_iff_le_exp hc₀).2 hcx,
        (Real.le_log_iff_exp_le hd).2 hxd⟩, hy⟩, rfl⟩
    · rintro ⟨⟨t, y⟩, ⟨⟨hct, htd⟩, hy⟩, rfl⟩
      refine ⟨(mem_liouvilleFlowOut_iff hZ1 hc).2 ⟨t, y, hy, rfl⟩, ?_⟩
      dsimp only at hct htd ⊢
      rw [h.liouvilleFlowOutRadius_flowOf_of_mem_frontier hZ hc hy]
      exact ⟨(Real.log_le_iff_le_exp hc₀).1 hct, (Real.exp_le_exp.2 htd).trans (Real.exp_log hd).le⟩
  · rw [flowOf_eq_globalFlow hZ1 hc]
    exact (globalFlow Z hZ1 hc).cont'

/-- The levels of the radial function in the flow-out are compact. -/
theorem isCompact_liouvilleFlowOutRadius_level [CompleteSpace E] (c : ℝ) :
    IsCompact {x | x ∈ liouvilleFlowOut Z V ∧ liouvilleFlowOutRadius Z V x = c} := by
  rcases le_or_gt c 0 with hc₀ | hc₀
  · convert isCompact_empty using 1
    exact eq_empty_iff_forall_notMem.2 fun x hx ↦
      ((liouvilleFlowOutRadius_pos x).trans_le (hx.2.trans_le hc₀)).false
  · simpa only [Icc_self, mem_singleton_iff] using
      h.isCompact_liouvilleFlowOutRadius_band hZ hc hc₀ c

end Radius

/-! ### Smoothness -/

section Smooth

variable [FiniteDimensional ℝ E] [I.Boundaryless]
  {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S]
  [IsManifold J (⊤ : ℕ∞) S] [BoundarylessManifold J S] {ι : S → M}
  (h : IsLiouvilleDomain ω α V) (hZ : RoughForm.interior Z ω.val = α.val)
  (hc : IsCompleteVectorField Z) (hι : ContMDiff J I (⊤ : ℕ∞) ι)
  (hιs : ∀ s, Injective (mfderiv J I ι s)) (hιV : range ι = frontier V)
  (hdim : finrank ℝ E' + 1 = finrank ℝ E)
include h hZ hc hι hιs hιV hdim

/-- **The flow-out of the boundary is open.** -/
theorem isOpen_liouvilleFlowOut : IsOpen (liouvilleFlowOut Z V) := by
  convert (h.isLocalDiffeomorph_flowOf_comp hZ hc hι hιs (fun s ↦ hιV ▸ mem_range_self s)
    hdim.symm).isOpen_range
  ext x
  rw [mem_liouvilleFlowOut_iff ((h.contMDiff_of_interior_eq hZ).of_le (by simp)) hc, ← hιV]
  simp

/-- **The boundary time is smooth on the flow-out of the boundary.** -/
theorem contMDiffAt_liouvilleBoundaryTime (hx : x ∈ liouvilleFlowOut Z V) :
    ContMDiffAt I 𝓘(ℝ) (⊤ : ℕ∞) (liouvilleBoundaryTime Z V) x := by
  obtain ⟨t, y, hy, rfl⟩ :=
    (mem_liouvilleFlowOut_iff ((h.contMDiff_of_interior_eq hZ).of_le (by simp)) hc).1 hx
  obtain ⟨s, rfl⟩ := hιV ▸ hy
  have hιW (s : S) : ι s ∈ frontier V := hιV ▸ mem_range_self s
  -- In the coordinates `(t, s) ↦ ψ_t (ι s)`, a local diffeomorphism, `τ` is the projection to `t`.
  refine ((h.isLocalDiffeomorph_flowOf_comp hZ hc hι hιs hιW hdim.symm (t, s)).contMDiffAt_comp_iff
    (m := (⊤ : ℕ∞)) le_rfl).1 ?_
  exact contMDiffAt_fst.congr_of_eventuallyEq
    (Eventually.of_forall fun p ↦
      h.liouvilleBoundaryTime_flowOf_of_mem_frontier hZ hc (hιW p.2) p.1)

/-- **The radial function is smooth on the flow-out of the boundary.** -/
theorem contMDiffAt_liouvilleFlowOutRadius (hx : x ∈ liouvilleFlowOut Z V) :
    ContMDiffAt I 𝓘(ℝ) (⊤ : ℕ∞) (liouvilleFlowOutRadius Z V) x :=
  Real.contDiff_exp.contMDiff.contMDiffAt.comp x
    (h.contMDiffAt_liouvilleBoundaryTime hZ hc hι hιs hιV hdim hx)

/-- **The radial function is a radial function of the Liouville field**: `dρ(Z) = ρ` on the
flow-out of the boundary. -/
theorem mvfderiv_liouvilleFlowOutRadius_apply (hx : x ∈ liouvilleFlowOut Z V) :
    mvfderiv I (liouvilleFlowOutRadius Z V) x (Z x) = liouvilleFlowOutRadius Z V x :=
  mvfderiv_apply_eq_of_comp_flowOf_eventuallyEq
    ((h.contMDiff_of_interior_eq hZ).of_le (by simp))
    ((h.contMDiffAt_liouvilleFlowOutRadius hZ hc hι hιs hιV hdim hx).mdifferentiableAt
      (by simp))
    (Eventually.of_forall fun s ↦ h.liouvilleFlowOutRadius_flowOf_of_mem hZ hc hx s)

/-! ### The Reeb flow of the boundary -/

/-- **The Liouville flow preserves the radial field**: `dψ_t (X_ρ(x)) = X_ρ(ψ_t x)` on the
flow-out of the boundary, since `ψ_t` multiplies both `ω` and `ρ` by `eᵗ`. -/
theorem mfderiv_flowOf_hamiltonianVectorField_liouvilleFlowOutRadius
    (hx : x ∈ liouvilleFlowOut Z V) (t : ℝ) :
    mfderiv I I (flowOf Z t) x (ω.hamiltonianVectorField (liouvilleFlowOutRadius Z V) x) =
      ω.hamiltonianVectorField (liouvilleFlowOutRadius Z V) (flowOf Z t x) := by
  have hZs := h.contMDiff_of_interior_eq hZ
  have hU := h.isOpen_liouvilleFlowOut hZ hc hι hιs hιV hdim
  have hτ {y : M} (hy : y ∈ liouvilleFlowOut Z V) :=
    (h.contMDiffAt_liouvilleBoundaryTime hZ hc hι hιs hιV hdim hy).mdifferentiableAt (by simp)
  -- `X_ρ = ρ X_τ` for the boundary time `τ`, which the flow translates.
  have hX {y : M} (hy : y ∈ liouvilleFlowOut Z V) :
      ω.hamiltonianVectorField (liouvilleFlowOutRadius Z V) y =
        liouvilleFlowOutRadius Z V y • ω.hamiltonianVectorField (liouvilleBoundaryTime Z V) y := by
    have := SmoothTwoForm.hamiltonianVectorField_comp (σ := ω)
      Real.differentiable_exp.differentiableAt (hτ hy)
    rwa [Real.deriv_exp] at this
  have htx : flowOf Z t x ∈ liouvilleFlowOut Z V :=
    (flowOf_mem_liouvilleFlowOut_iff (hZs.of_le (by simp)) hc t).2 hx
  rw [hX hx, hX htx, map_smul,
    h.isNondegenerate.mfderiv_flowOf_hamiltonianVectorField_of_mlieDerivForm_eq
      (hZs.of_le (by simp)) (hc.mem_flowDomain t x) (fun s _ ↦ ?_) (hτ htx) ?_, smul_smul,
    h.liouvilleFlowOutRadius_flowOf_of_mem hZ hc hx, mul_comm]
  · filter_upwards [hU.mem_nhds hx] with y hy
    refine Real.exp_injective ?_
    rw [← liouvilleFlowOutRadius_def, h.liouvilleFlowOutRadius_flowOf_of_mem hZ hc hy, Real.exp_add,
      liouvilleFlowOutRadius_def, mul_comm]
  · exact congrFun (isLiouvilleVectorField_iff.1 (h.isLiouvilleVectorField hZ)) _

/-- **The Liouville flow carries the Reeb field of the boundary to minus the radial field**:
`d(ψ_t ∘ ι)(R) = -X_ρ` for the Reeb field `R` of the contact form `ι^* α`. -/
theorem mfderiv_flowOf_comp_reebVectorField (t : ℝ) (s : S) :
    mfderiv J I (flowOf Z t ∘ ι) s ((SmoothForm.mpullback ι hι α).reebVectorField s) =
      -ω.hamiltonianVectorField (liouvilleFlowOutRadius Z V) (flowOf Z t (ι s)) := by
  have hιW (s : S) : ι s ∈ frontier V := hιV ▸ mem_range_self s
  have hxU := frontier_subset_liouvilleFlowOut (Z := Z) (hιW s)
  have hρZ := h.mvfderiv_liouvilleFlowOutRadius_apply hZ hc hι hιs hιV hdim hxU
  rw [h.liouvilleFlowOutRadius_of_mem_frontier hZ hc (hιW s)] at hρZ
  -- `ρ ∘ ι = 1` and `dρ(Z) = 1`, so the tangent image of `ι` is the kernel of `dρ`.
  have hreg : IsRegularPoint I 𝓘(ℝ) (liouvilleFlowOutRadius Z V) (ι s) :=
    isRegularPoint_iff_mvfderiv_ne_zero.2 fun h0 ↦ by
      rw [h0, zero_apply] at hρZ
      exact zero_ne_one hρZ
  have hker : (mfderiv J I ι s).range =
      (mvfderiv I (liouvilleFlowOutRadius Z V) (ι s)).ker := by
    rw [ker_mvfderiv]
    exact hreg.range_mfderiv_eq_ker_mfderiv
      (Eventually.of_forall fun s' ↦ h.liouvilleFlowOutRadius_of_mem_frontier hZ hc (hιW s'))
      (hιs s) (by rwa [finrank_self])
  have key := h.isNondegenerate.mfderiv_reebVectorField_mpullback_of_interior_eq hι
    (h.isContactForm_mpullback hι hιW hιs hdim) (by rw [h.mextDeriv_eq]) (z := Z (ι s))
    (fun v ↦ by rw [← hZ, RoughForm.interior_apply]) hker
  rw [hρZ, inv_one, neg_one_smul] at key
  have hψ : MDifferentiableAt I I (flowOf Z t) (ι s) :=
    (contMDiffAt_flowOf_comp le_top (h.contMDiff_of_interior_eq hZ) contMDiffAt_const contMDiffAt_id
      (hc.mem_flowDomain t _)).mdifferentiableAt (by simp)
  rw [mfderiv_comp_apply s hψ ((hι s).mdifferentiableAt (by simp)), key, map_neg,
    h.mfderiv_flowOf_hamiltonianVectorField_liouvilleFlowOutRadius hZ hc hι hιs hιV hdim hxU]

/-- **The Liouville flow carries reversed Reeb orbits of the boundary to orbits of the radial
field**: if `γ` is an integral curve of the Reeb field of `ι^* α`, then `u ↦ ψ_t(ι(γ(-u)))` is an
integral curve of `X_ρ`, on the level `eᵗ`. -/
theorem isMIntegralCurve_flowOf_comp_reebVectorField (t : ℝ) {γ : ℝ → S}
    (hγ : IsMIntegralCurve γ (SmoothForm.mpullback ι hι α).reebVectorField) :
    IsMIntegralCurve (fun u ↦ flowOf Z t (ι (γ (-u))))
      (ω.hamiltonianVectorField (liouvilleFlowOutRadius Z V)) :=
  hγ.map_comp_neg_of_mfderiv_eq_neg (f := flowOf Z t ∘ ι)
    (fun _ ↦ (contMDiffAt_flowOf_comp le_top (h.contMDiff_of_interior_eq hZ) contMDiffAt_const
      (hι _) (hc.mem_flowDomain t _)).mdifferentiableAt (by simp))
    (fun _ ↦ h.mfderiv_flowOf_comp_reebVectorField hZ hc hι hιs hιV hdim t _)

/-- **The periods of the radial field are the Reeb periods of the boundary.** Let `V` be a Liouville
domain with complete Liouville field, and let `ι : S → M` be a smooth injective immersion onto the
boundary of `V` of a boundaryless manifold of one dimension less. For every level `c > 0` of the
radial function `ρ` of the flow-out of `∂V`, the field `X_ρ` has a `T`-periodic integral curve on
the level `c` exactly when the Reeb field of the contact form `ι^* α` has a `T`-periodic integral
curve. -/
theorem exists_periodic_hamiltonianVectorField_iff_reebVectorField [FiniteDimensional ℝ E']
    (hιi : Injective ι) {c T : ℝ} (hc₀ : 0 < c) :
    (∃ δ : ℝ → M, IsMIntegralCurve δ (ω.hamiltonianVectorField (liouvilleFlowOutRadius Z V)) ∧
        Periodic δ T ∧ ∀ u, δ u ∈ liouvilleFlowOut Z V ∧ liouvilleFlowOutRadius Z V (δ u) = c) ↔
      ∃ γ : ℝ → S, IsMIntegralCurve γ (SmoothForm.mpullback ι hι α).reebVectorField ∧
        Periodic γ T := by
  have hιW (s : S) : ι s ∈ frontier V := hιV ▸ mem_range_self s
  have hZ1 : ContMDiff I I.tangent 1 (T% Z) := (h.contMDiff_of_interior_eq hZ).of_le (by simp)
  have : T2Space S := T2Space.of_injective_continuous hιi hι.continuous
  have : CompactSpace S := h.compactSpace_of_range_eq_frontier hZ hc hι hιs hιi hιV hdim
  have hcurve := fun {γ : ℝ → S} ↦
    h.isMIntegralCurve_flowOf_comp_reebVectorField hZ hc hι hιs hιV hdim (Real.log c) (γ := γ)
  constructor
  · rintro ⟨δ, hδ, hδT, hδc⟩
    -- The orbit of `X_ρ` through `δ 0` starts over the boundary point `ι s₀` with
    -- `ψ_{log c}(ι s₀) = δ 0`; follow the Reeb orbit through `s₀`.
    obtain ⟨s₀, hs₀⟩ : ∃ s₀, flowOf Z (Real.log c) (ι s₀) = δ 0 := by
      obtain ⟨t, y, hy, hty⟩ := (mem_liouvilleFlowOut_iff hZ1 hc).1 (hδc 0).1
      obtain ⟨s₀, rfl⟩ := hιV ▸ hy
      refine ⟨s₀, ?_⟩
      rw [← (hδc 0).2, ← hty, h.liouvilleFlowOutRadius_flowOf_of_mem_frontier hZ hc hy,
        Real.log_exp]
    have hR : ContMDiff J J.tangent 1 (T% (SmoothForm.mpullback ι hι α).reebVectorField) :=
      (h.isContactForm_mpullback hι hιW hιs hdim).contMDiff_reebVectorField.of_le (by simp)
    set γ := fun u ↦ globalFlow _ hR (isCompleteVectorField_of_compactSpace hR) u s₀
    have hγ : IsMIntegralCurve γ (SmoothForm.mpullback ι hι α).reebVectorField :=
      isMIntegralCurve_globalFlow _ _ s₀
    -- Integral curves of `X_ρ` in the flow-out are unique, since `ρ` is smooth there.
    have heq : δ = fun u ↦ flowOf Z (Real.log c) (ι (γ (-u))) := by
      refine funext fun u ↦ ((isMIntegralCurve_iff_isMIntegralCurveOn.1 hδ).eqOn_of_isPreconnected
        (isMIntegralCurve_iff_isMIntegralCurveOn.1 (hcurve hγ)) isPreconnected_univ (mem_univ 0)
        (fun u _ ↦ ?_) (by simp only [neg_zero, γ, Flow.map_zero_apply, hs₀])) (mem_univ u)
      have hH : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) (1 + 1)
          (Function.uncurry fun _ : ℝ ↦ liouvilleFlowOutRadius Z V) ((0 : ℝ), δ u) :=
        ((h.contMDiffAt_liouvilleFlowOutRadius hZ hc hι hιs hιV hdim (hδc u).1).of_le
          (by simp)).comp ((0 : ℝ), δ u) contMDiffAt_snd
      exact (h.isNondegenerate.contMDiffAt_hamiltonianVectorField_uncurry (by simp) hH).comp (δ u)
        (contMDiffAt_const.prodMk contMDiffAt_id)
    refine ⟨γ, hγ, fun u ↦ ?_⟩
    -- `(t, s) ↦ ψ_t(ι s)` is injective, so the periodicity of `δ` passes to `γ`.
    have hu := hδT (-(u + T))
    simp only [heq, neg_neg, neg_add_rev, neg_add_cancel_comm] at hu
    have := h.injective_flowOf_comp hZ hc hιi hιW (a₁ := (Real.log c, γ (u + T)))
      (a₂ := (Real.log c, γ u)) (by simpa using hu.symm)
    exact (Prod.ext_iff.1 this).2
  · rintro ⟨γ, hγ, hγT⟩
    refine ⟨_, hcurve hγ, fun u ↦ ?_, fun u ↦
      ⟨(mem_liouvilleFlowOut_iff hZ1 hc).2 ⟨_, _, hιW _, rfl⟩, ?_⟩⟩
    · simp only [neg_add, ← sub_eq_add_neg, hγT.sub_eq]
    · rw [h.liouvilleFlowOutRadius_flowOf_of_mem_frontier hZ hc (hιW _), Real.exp_log hc₀]

end Smooth

end IsLiouvilleDomain

/-! ### The flow-out on a completion -/

namespace IsLiouvilleCompletion

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M} {Z : (x : M) → TangentSpace I x}
  {x : M} (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val)
include h hZ

/-- On a completion of `W`, the flow-out of the boundary of `W` is the complement of the
skeleton. -/
theorem liouvilleFlowOut_eq_compl_liouvilleSkeleton :
    liouvilleFlowOut Z W = (liouvilleSkeleton Z)ᶜ := by
  ext x
  rw [mem_liouvilleFlowOut_iff ((h.contMDiff_of_interior_eq hZ).of_le (by simp))
    (h.isCompleteVectorField hZ), ← (h.bijOn_flowOf_prod_frontier hZ).image_eq]
  simp

/-- On a completion of `W`, the radial function of the flow-out of the boundary of `W` agrees with
the radial coordinate off the interior of `W`. On `W` the radial coordinate is constantly `1`, while
`ρ(ψ_t(y)) = eᵗ` also for a boundary point `y` and `t < 0`. -/
theorem liouvilleFlowOutRadius_eq_liouvilleRadialCoordinate (hx : x ∉ interior W) :
    liouvilleFlowOutRadius Z W x = liouvilleRadialCoordinate Z W x := by
  rw [liouvilleFlowOutRadius_def, h.liouvilleBoundaryTime_eq_log_liouvilleRadialCoordinate hZ hx,
    Real.exp_log (liouvilleRadialCoordinate_pos Z W x)]

/-- **The radial coordinate of the completion is at most the radial function of a subdomain**,
outside the subdomain: if `V ⊆ W` is a Liouville domain for the same form and primitive, then
`r ≤ ρ` on the part of the flow-out of `∂V` outside `V`. -/
theorem liouvilleRadialCoordinate_le_liouvilleFlowOutRadius {V : Set M}
    (hV : IsLiouvilleDomain ω α V) (hVW : V ⊆ W) (hx : x ∈ liouvilleFlowOut Z V) (hxV : x ∉ V) :
    liouvilleRadialCoordinate Z W x ≤ liouvilleFlowOutRadius Z V x := by
  have hc := h.isCompleteVectorField hZ
  obtain ⟨t, y, hy, rfl⟩ :=
    (mem_liouvilleFlowOut_iff ((h.contMDiff_of_interior_eq hZ).of_le (by simp)) hc).1 hx
  have ht : 0 < t := not_le.1 fun ht ↦ hxV ((hV.flowOf_mem_iff_of_mem_frontier hZ hc hy).2 ht)
  rw [hV.liouvilleFlowOutRadius_flowOf_of_mem_frontier hZ hc hy,
    h.liouvilleRadialCoordinate_le_exp_iff hZ ht.le, h.flowOf_flowOf hZ, neg_add_cancel,
    flowOf_zero Z]
  exact hVW (hV.isClosed.frontier_subset hy)

end IsLiouvilleCompletion

end TauCeti
