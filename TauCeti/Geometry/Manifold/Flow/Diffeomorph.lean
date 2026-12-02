/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Diffeomorph.Basic
public import TauCeti.Geometry.Manifold.Flow.Related

/-!
# Diffeomorphisms intertwine maximal flows

Let `ψ : M → M'` be a `C^n` diffeomorphism, `n ≠ 0`, carrying a vector field `X` on `M` to a
vector field `Y` on `M'`: `dψ_x (X x) = Y (ψ x)` for every `x`. Then `ψ` sends integral curves of
`X` to integral curves of `Y`, and its inverse carries `Y` back to `X`
(`Diffeomorph.mfderiv_symm_apply_eq_of_mfderiv_apply_eq`). Hence the maximal interval of existence
of `Y` through `ψ x` is that of `X` through `x`
(`Diffeomorph.maximalIntegralCurveInterval_apply`), and `ψ` conjugates the maximal flows:

`ψ (flowOf X t x) = flowOf Y t (ψ x)` (`Diffeomorph.apply_flowOf`).

This holds at every time, inside and outside the flow domain, since outside it both sides take the
junk value of the initial point. The comparison of intervals needs no regularity of the fields;
the identification of the flows uses uniqueness of integral curves of `Y`, so `Y` is `C^1` on a
Hausdorff boundaryless manifold.

## Main results

* `Diffeomorph.mfderiv_symm_apply_eq_of_mfderiv_apply_eq`: the inverse of a diffeomorphism
  carrying `X` to `Y` carries `Y` to `X`.
* `Diffeomorph.isMIntegralCurveOn_comp_iff`: a diffeomorphism carrying `X` to `Y` identifies
  integral curves of `X` and of `Y` on every parameter set.
* `Diffeomorph.maximalIntegralCurveInterval_apply`, `Diffeomorph.mem_flowDomain_apply_iff`:
  related fields have the same maximal intervals of existence at corresponding points.
* `Diffeomorph.apply_flowOf`: a diffeomorphism carrying `X` to `Y` conjugates their maximal flows.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Proposition 9.13 (naturality of flows).
-/

public section

open Function Set
open scoped ContDiff Manifold

namespace Diffeomorph

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {n : ℕ∞ω} (ψ : M ≃ₘ^n⟮I, I'⟯ M') (hn : n ≠ 0)
  {X : (x : M) → TangentSpace I x} {Y : (y : M') → TangentSpace I' y}

include hn

/-- If a diffeomorphism carries the vector field `X` to `Y`, its inverse carries `Y` to `X`. -/
theorem mfderiv_symm_apply_eq_of_mfderiv_apply_eq
    (hXY : ∀ x, mfderiv I I' ψ x (X x) = Y (ψ x)) (y : M') :
    mfderiv I' I ψ.symm y (Y y) = X (ψ.symm y) := by
  obtain ⟨x, rfl⟩ := ψ.toEquiv.surjective y
  rw [coe_toEquiv, ← hXY x, ψ.mfderiv_symm_apply_mfderiv_apply hn, ψ.symm_apply_apply]

/-- **A diffeomorphism conjugates integral curves.** If `ψ` carries `X` to `Y`, then `ψ ∘ γ` is
an integral curve of `Y` on a parameter set `s` exactly when `γ` is an integral curve of `X`
on `s`. -/
theorem isMIntegralCurveOn_comp_iff
    (hXY : ∀ x, mfderiv I I' ψ x (X x) = Y (ψ x)) {γ : ℝ → M} {s : Set ℝ} :
    IsMIntegralCurveOn (ψ ∘ γ) Y s ↔ IsMIntegralCurveOn γ X s := by
  refine ⟨fun hγ ↦ ?_, fun hγ ↦
    hγ.map_of_mfderiv_eq (fun _ _ ↦ ψ.mdifferentiable hn _) (fun _ _ ↦ hXY _)⟩
  have h := hγ.map_of_mfderiv_eq (fun _ _ ↦ ψ.symm.mdifferentiable hn _)
    (fun _ _ ↦ ψ.mfderiv_symm_apply_eq_of_mfderiv_apply_eq hn hXY _)
  simpa only [Function.comp_def, ψ.symm_apply_apply] using h

/-- **Related vector fields have the same maximal intervals.** If a diffeomorphism `ψ` carries `X`
to `Y`, the maximal interval of existence of `Y` through `ψ x` is that of `X` through `x`. -/
theorem maximalIntegralCurveInterval_apply
    (hXY : ∀ x, mfderiv I I' ψ x (X x) = Y (ψ x)) (x : M) :
    maximalIntegralCurveInterval Y (ψ x) = maximalIntegralCurveInterval X x := by
  refine Subset.antisymm ?_ ((ψ.mdifferentiable hn).maximalIntegralCurveInterval_subset hXY x)
  have h := (ψ.symm.mdifferentiable hn).maximalIntegralCurveInterval_subset
    (ψ.mfderiv_symm_apply_eq_of_mfderiv_apply_eq hn hXY) (ψ x)
  rwa [ψ.symm_apply_apply] at h

/-- If a diffeomorphism `ψ` carries `X` to `Y`, the flow of `Y` is defined at `(t, ψ x)` exactly
when the flow of `X` is defined at `(t, x)`. -/
theorem mem_flowDomain_apply_iff
    (hXY : ∀ x, mfderiv I I' ψ x (X x) = Y (ψ x)) {t : ℝ} {x : M} :
    (t, ψ x) ∈ flowDomain Y ↔ (t, x) ∈ flowDomain X := by
  rw [mem_flowDomain, mem_flowDomain, ψ.maximalIntegralCurveInterval_apply hn hXY]

variable [T2Space M'] [IsManifold I' 1 M'] [BoundarylessManifold I' M']

/-- **Naturality of flows.** A diffeomorphism `ψ` carrying the vector field `X` to the `C^1` vector
field `Y` conjugates their maximal flows: `ψ (flowOf X t x) = flowOf Y t (ψ x)`. Outside the flow
domain both sides are the junk value `ψ x`. -/
theorem apply_flowOf (hY : CMDiff 1 (fun y ↦ (⟨y, Y y⟩ : TangentBundle I' M')))
    (hXY : ∀ x, mfderiv I I' ψ x (X x) = Y (ψ x)) (t : ℝ) (x : M) :
    ψ (flowOf X t x) = flowOf Y t (ψ x) := by
  by_cases ht : (t, x) ∈ flowDomain X
  · exact (ψ.mdifferentiable hn).apply_flowOf hY hXY ht
  · rw [flowOf_of_notMem ht, flowOf_of_notMem]
    simpa only [mem_flowDomain, ψ.maximalIntegralCurveInterval_apply hn hXY] using
      mt mem_flowDomain.mpr ht

end Diffeomorph

namespace Diffeomorph

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [BoundarylessManifold I M] [IsManifold I ∞ M]

/-- Pulling back a compactly supported smooth field transports its time-one reachability witness
 along a smooth self-diffeomorphism. -/
theorem transport_flowOf_one_eq [CompleteSpace E] {x z : M}
    (e : M ≃ₘ^∞⟮I, I⟯ M)
    (hz : ∃ v : (p : M) → TangentSpace I p,
      ContMDiff I I.tangent ∞ (fun p ↦ (⟨p, v p⟩ : TangentBundle I M)) ∧
        (∃ K : Set M, IsCompact K ∧ ∀ p ∉ K, v p = 0) ∧ flowOf v 1 x = z) :
    ∃ v : (p : M) → TangentSpace I p,
      ContMDiff I I.tangent ∞ (fun p ↦ (⟨p, v p⟩ : TangentBundle I M)) ∧
        (∃ K : Set M, IsCompact K ∧ ∀ p ∉ K, v p = 0) ∧ flowOf v 1 (e.symm x) = e.symm z := by
  obtain ⟨v, hv, ⟨K, hK, hvK⟩, hz⟩ := hz
  let w := VectorField.mpullback I I e v
  have hInv (p : M) : (mfderiv I I e p).IsInvertible := e.isInvertible_mfderiv (by simp)
  have hw : ContMDiff I I.tangent ∞ (fun p ↦ (⟨p, w p⟩ : TangentBundle I M)) :=
    hv.mpullback_vectorField e.contMDiff hInv (by simp)
  have hwK : ∀ p ∉ e.symm '' K, w p = 0 := by
    intro p hp
    have hpK : e p ∉ K := fun h ↦ hp ⟨e p, h, e.symm_apply_apply p⟩
    simp only [w, VectorField.mpullback_apply, hvK _ hpK, map_zero]
  have hrel (p : M) : mfderiv I I e p (w p) = v (e p) := (hInv p).self_apply_inverse _
  have hf : e (flowOf w 1 (e.symm x)) = e (e.symm z) := by
    rw [e.apply_flowOf (by simp) (hv.of_le (by simp)) hrel, e.apply_symm_apply,
      e.apply_symm_apply, hz]
  exact ⟨w, hw, ⟨_, hK.image e.symm.continuous, hwK⟩, e.injective hf⟩

end Diffeomorph
