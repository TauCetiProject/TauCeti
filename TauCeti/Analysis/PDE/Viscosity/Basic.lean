/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Calculus.FrechetSubdifferential
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.FrechetSubdifferential.ContDiff
import TauCeti.Topology.Order.LocalExtr

/-!
# Viscosity solutions of first-order equations

Let `Ω` be a subset of a real normed space `V` and `F : V → ℝ → (V →L[ℝ] ℝ) → ℝ`. A function
`u : V → ℝ` is a *viscosity subsolution* of `F(x, u, Du) = 0` in `Ω` if
`F(x₀, u(x₀), Dφ(x₀)) ≤ 0` whenever `φ` is `C¹` at `x₀ ∈ Ω` and `u - φ` has a local maximum at
`x₀`; it is a *viscosity supersolution* if `0 ≤ F(x₀, u(x₀), Dφ(x₀))` whenever `u - φ` has a local
minimum at `x₀`, and a *viscosity solution* if it is both. No regularity of `u`, `F` or `Ω` is part
of the predicates.

The predicates only involve `u` near the points of `Ω` and one point of `Ω` at a time, so they
restrict to subsets, glue over unions and depend only on the germs of `u` at the points of `Ω`.
Replacing `u` by `-u` and `F` by `(x, r, P) ↦ -F(x, -r, -P)` exchanges sub- and supersolutions.

On a finite-dimensional space the predicates are pointwise conditions on the Fréchet super- and
subdifferentials (Crandall–Evans–Lions): `u` is a subsolution exactly when `F(x, u(x), p) ≤ 0`
for every `x ∈ Ω` and `p ∈ D⁺u(x)`. One direction tests with a `C¹` function that touches `u`
strictly from above (`TauCeti.mem_frechetSuperdifferential_iff_exists_contDiff`); the other uses
that `Dφ(x₀) ∈ D⁺u(x₀)` whenever `φ` is differentiable at `x₀` and `u - φ` has a local maximum at
`x₀`. Consequently the test functions may be enlarged to all functions differentiable at `x₀`,
or restricted to `C¹` functions on `V` that touch `u` at `x₀` (`φ x₀ = u x₀`) with a strict local
maximum of `u - φ`, without changing the predicates. Every class of test functions between these
two, such as `C¹` functions on `V` with a local maximum, or functions `C¹` at `x₀` with a strict
local maximum or with `φ x₀ = u x₀`, therefore gives the same predicates as well.

## Main definitions

* `TauCeti.IsViscositySubsolution F Ω u`, `TauCeti.IsViscositySupersolution F Ω u` and
  `TauCeti.IsViscositySolution F Ω u`: viscosity sub-, super- and solutions of `F(x, u, Du) = 0`
  in `Ω`.

## Main statements

* `TauCeti.IsViscositySubsolution.mono`, `TauCeti.isViscositySubsolution_iUnion` and
  `TauCeti.IsViscositySubsolution.congr`, with their supersolution and solution counterparts:
  monotonicity and locality in `Ω`;
* `TauCeti.isViscositySupersolution_neg_iff`, `TauCeti.isViscositySubsolution_neg_iff` and
  `TauCeti.isViscositySolution_neg_iff`: sign duality;
* `TauCeti.IsViscositySubsolution.piecewise_max` and
  `TauCeti.IsViscositySupersolution.piecewise_min`: patching a subsolution by the maximum with a
  subsolution on an open set, and dually;
* `TauCeti.IsViscositySubsolution.max` and `TauCeti.IsViscositySupersolution.min`: the maximum
  of two subsolutions is a subsolution, and the minimum of two supersolutions a supersolution;
* `TauCeti.isViscositySubsolution_iff_forall_mem_frechetSuperdifferential` and
  `TauCeti.isViscositySupersolution_iff_forall_mem_frechetSubdifferential`: the differential form
  (Crandall–Evans–Lions, Theorem 1.1);
* `TauCeti.isViscositySubsolution_iff_forall_differentiableAt` and
  `TauCeti.isViscositySubsolution_iff_forall_contDiff`, with their supersolution counterparts:
  the largest and the smallest of the equivalent classes of test functions.

Adapted from PDEAtlas (https://github.com/lean-dojo/PDEAtlas, commit `69b65dd`, Apache-2.0):
`PDE/Hyperbolic/HamiltonJacobi/Viscosity/{Basic,Duality}.lean`.
The patching lemmas are adapted from
`HamiltonJacobi.Perron.isSpatialViscositySubsolution_piecewise_max` of PDEAtlas, commit `3109340`,
`PDE/Hyperbolic/HamiltonJacobi/Viscosity/Perron/Patching.lean`, Apache-2.0, which treats
Hamiltonians `H(x, Du)` on an open patch and also requires `ψ ≤ u` near the exterior points of the
patch; that condition is needed only for semicontinuity, not for the viscosity inequality. The
patching step is the bump construction in the proof of Crandall–Ishii–Lions, Lemma 4.4.

## References

* M. G. Crandall, L. C. Evans, P.-L. Lions, *Some properties of viscosity solutions of
  Hamilton–Jacobi equations*, Trans. Amer. Math. Soc. 282 (1984), Theorem 1.1.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, §10.1.
* M. G. Crandall, H. Ishii and P.-L. Lions, *User's guide to viscosity solutions of second order
  partial differential equations*, Bull. Amer. Math. Soc. 27 (1992), §4, proof of Lemma 4.4.
-/

public section

namespace TauCeti

open Filter Set
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Viscosity subsolution** of `F(x, u, Du) = 0` in `Ω`: whenever a test function `φ` of class
`C¹` at `x₀ ∈ Ω` touches `u` from above at `x₀`, in the sense that `u - φ` has a local maximum at
`x₀`, then `F(x₀, u(x₀), Dφ(x₀)) ≤ 0`. No regularity of `u` is part of the predicate. -/
structure IsViscositySubsolution (F : V → ℝ → (V →L[ℝ] ℝ) → ℝ) (Ω : Set V) (u : V → ℝ) :
    Prop where
  /-- The viscosity inequality `F(x₀, u(x₀), Dφ(x₀)) ≤ 0` for a test function `φ` of class `C¹`
  at `x₀` touching `u` from above at `x₀`. -/
  le_zero ⦃x₀ : V⦄ (hx₀ : x₀ ∈ Ω) ⦃φ : V → ℝ⦄ (hφ : ContDiffAt ℝ 1 φ x₀)
    (hmax : IsLocalMax (fun x ↦ u x - φ x) x₀) : F x₀ (u x₀) (fderiv ℝ φ x₀) ≤ 0

/-- **Viscosity supersolution** of `F(x, u, Du) = 0` in `Ω`: whenever a test function `φ` of class
`C¹` at `x₀ ∈ Ω` touches `u` from below at `x₀`, in the sense that `u - φ` has a local minimum at
`x₀`, then `0 ≤ F(x₀, u(x₀), Dφ(x₀))`. No regularity of `u` is part of the predicate. -/
structure IsViscositySupersolution (F : V → ℝ → (V →L[ℝ] ℝ) → ℝ) (Ω : Set V) (u : V → ℝ) :
    Prop where
  /-- The viscosity inequality `0 ≤ F(x₀, u(x₀), Dφ(x₀))` for a test function `φ` of class `C¹`
  at `x₀` touching `u` from below at `x₀`. -/
  zero_le ⦃x₀ : V⦄ (hx₀ : x₀ ∈ Ω) ⦃φ : V → ℝ⦄ (hφ : ContDiffAt ℝ 1 φ x₀)
    (hmin : IsLocalMin (fun x ↦ u x - φ x) x₀) : 0 ≤ F x₀ (u x₀) (fderiv ℝ φ x₀)

/-- **Viscosity solution** of `F(x, u, Du) = 0` in `Ω`: both a viscosity subsolution and a
viscosity supersolution. -/
structure IsViscositySolution (F : V → ℝ → (V →L[ℝ] ℝ) → ℝ) (Ω : Set V) (u : V → ℝ) : Prop
    extends IsViscositySubsolution F Ω u, IsViscositySupersolution F Ω u

variable {F : V → ℝ → (V →L[ℝ] ℝ) → ℝ} {Ω Ω' : Set V} {u v : V → ℝ}

/-! ### Monotonicity and locality in `Ω` -/

namespace IsViscositySubsolution

/-- A viscosity subsolution in `Ω` is a viscosity subsolution in every subset of `Ω`. -/
theorem mono (h : IsViscositySubsolution F Ω u) (hΩ' : Ω' ⊆ Ω) :
    IsViscositySubsolution F Ω' u :=
  ⟨fun _ hx₀ _ hφ hmax ↦ h.le_zero (hΩ' hx₀) hφ hmax⟩

/-- Being a viscosity subsolution in `Ω` only depends on the germs of `u` at the points of `Ω`. -/
theorem congr (h : IsViscositySubsolution F Ω u) (huv : ∀ x ∈ Ω, u =ᶠ[𝓝 x] v) :
    IsViscositySubsolution F Ω v := by
  refine ⟨fun x₀ hx₀ φ hφ hmax ↦ ?_⟩
  rw [← (huv x₀ hx₀).eq_of_nhds]
  exact h.le_zero hx₀ hφ (hmax.congr ((huv x₀ hx₀).symm.sub EventuallyEq.rfl))

end IsViscositySubsolution

namespace IsViscositySupersolution

/-- A viscosity supersolution in `Ω` is a viscosity supersolution in every subset of `Ω`. -/
theorem mono (h : IsViscositySupersolution F Ω u) (hΩ' : Ω' ⊆ Ω) :
    IsViscositySupersolution F Ω' u :=
  ⟨fun _ hx₀ _ hφ hmin ↦ h.zero_le (hΩ' hx₀) hφ hmin⟩

/-- Being a viscosity supersolution in `Ω` only depends on the germs of `u` at the points of
`Ω`. -/
theorem congr (h : IsViscositySupersolution F Ω u) (huv : ∀ x ∈ Ω, u =ᶠ[𝓝 x] v) :
    IsViscositySupersolution F Ω v := by
  refine ⟨fun x₀ hx₀ φ hφ hmin ↦ ?_⟩
  rw [← (huv x₀ hx₀).eq_of_nhds]
  exact h.zero_le hx₀ hφ (hmin.congr ((huv x₀ hx₀).symm.sub EventuallyEq.rfl))

end IsViscositySupersolution

namespace IsViscositySolution

/-- A viscosity solution in `Ω` is a viscosity solution in every subset of `Ω`. -/
theorem mono (h : IsViscositySolution F Ω u) (hΩ' : Ω' ⊆ Ω) : IsViscositySolution F Ω' u :=
  ⟨h.toIsViscositySubsolution.mono hΩ', h.toIsViscositySupersolution.mono hΩ'⟩

/-- Being a viscosity solution in `Ω` only depends on the germs of `u` at the points of `Ω`. -/
theorem congr (h : IsViscositySolution F Ω u) (huv : ∀ x ∈ Ω, u =ᶠ[𝓝 x] v) :
    IsViscositySolution F Ω v :=
  ⟨h.toIsViscositySubsolution.congr huv, h.toIsViscositySupersolution.congr huv⟩

end IsViscositySolution

/-- **Locality**: `u` is a viscosity subsolution in a union of sets exactly when it is one in each
of them. -/
theorem isViscositySubsolution_iUnion {ι : Sort*} {s : ι → Set V} :
    IsViscositySubsolution F (⋃ i, s i) u ↔ ∀ i, IsViscositySubsolution F (s i) u :=
  ⟨fun h i ↦ h.mono (subset_iUnion s i), fun h ↦ ⟨fun _ hx₀ _ hφ hmax ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx₀
    exact (h i).le_zero hi hφ hmax⟩⟩

/-- **Locality**: `u` is a viscosity supersolution in a union of sets exactly when it is one in
each of them. -/
theorem isViscositySupersolution_iUnion {ι : Sort*} {s : ι → Set V} :
    IsViscositySupersolution F (⋃ i, s i) u ↔ ∀ i, IsViscositySupersolution F (s i) u :=
  ⟨fun h i ↦ h.mono (subset_iUnion s i), fun h ↦ ⟨fun _ hx₀ _ hφ hmin ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx₀
    exact (h i).zero_le hi hφ hmin⟩⟩

/-- **Locality**: `u` is a viscosity solution in a union of sets exactly when it is one in each
of them. -/
theorem isViscositySolution_iUnion {ι : Sort*} {s : ι → Set V} :
    IsViscositySolution F (⋃ i, s i) u ↔ ∀ i, IsViscositySolution F (s i) u :=
  ⟨fun h i ↦ h.mono (subset_iUnion s i), fun h ↦
    ⟨isViscositySubsolution_iUnion.2 fun i ↦ (h i).toIsViscositySubsolution,
      isViscositySupersolution_iUnion.2 fun i ↦ (h i).toIsViscositySupersolution⟩⟩

/-! ### Sign duality -/

/-- **Sign duality**: `-u` is a viscosity supersolution of `-F(x, -r, -P) = 0` in `Ω` exactly when
`u` is a viscosity subsolution of `F = 0` in `Ω`. The test functions correspond through
`φ ↦ -φ`. -/
theorem isViscositySupersolution_neg_iff :
    IsViscositySupersolution (fun x r P ↦ -F x (-r) (-P)) Ω (fun x ↦ -u x) ↔
      IsViscositySubsolution F Ω u := by
  refine ⟨fun h ↦ ⟨fun x₀ hx₀ φ hφ hmax ↦ ?_⟩, fun h ↦ ⟨fun x₀ hx₀ φ hφ hmin ↦ ?_⟩⟩
  · have := h.zero_le hx₀ hφ.neg (hmax.neg.congr (.of_forall fun x ↦ by ring))
    simp only [fderiv_fun_neg, neg_neg] at this
    linarith
  · have := h.le_zero hx₀ hφ.neg (hmin.neg.congr (.of_forall fun x ↦ by ring))
    rw [fderiv_fun_neg] at this
    simp only [neg_neg]
    linarith

/-- **Sign duality**: `-u` is a viscosity subsolution of `-F(x, -r, -P) = 0` in `Ω` exactly when
`u` is a viscosity supersolution of `F = 0` in `Ω`. -/
theorem isViscositySubsolution_neg_iff :
    IsViscositySubsolution (fun x r P ↦ -F x (-r) (-P)) Ω (fun x ↦ -u x) ↔
      IsViscositySupersolution F Ω u := by
  simpa using (isViscositySupersolution_neg_iff (F := fun x r P ↦ -F x (-r) (-P)) (Ω := Ω)
    (u := fun x ↦ -u x)).symm

/-- **Sign duality**: `-u` is a viscosity solution of `-F(x, -r, -P) = 0` in `Ω` exactly when `u`
is a viscosity solution of `F = 0` in `Ω`. -/
theorem isViscositySolution_neg_iff :
    IsViscositySolution (fun x r P ↦ -F x (-r) (-P)) Ω (fun x ↦ -u x) ↔
      IsViscositySolution F Ω u :=
  ⟨fun h ↦ ⟨isViscositySupersolution_neg_iff.1 h.toIsViscositySupersolution,
      isViscositySubsolution_neg_iff.1 h.toIsViscositySubsolution⟩,
    fun h ↦ ⟨isViscositySubsolution_neg_iff.2 h.toIsViscositySupersolution,
      isViscositySupersolution_neg_iff.2 h.toIsViscositySubsolution⟩⟩

/-! ### Maxima of subsolutions and minima of supersolutions -/

/-- **Patching** a subsolution: let `u` be a viscosity subsolution in `Ω` and `ψ` one in `Ω ∩ W`,
where `W` is a neighbourhood of each of its points in `Ω` (for instance, `W` open). Then the
function equal to `max u ψ` on `W` and to `u` off `W` is a viscosity subsolution in `Ω`. This is
the viscosity inequality for the bump construction of Perron's method. Upper semicontinuity of the
patched function at the boundary of `W` does not follow from these hypotheses and has to be
checked separately when an application needs it. -/
theorem IsViscositySubsolution.piecewise_max {W : Set V} [DecidablePred (· ∈ W)] {ψ : V → ℝ}
    (hu : IsViscositySubsolution F Ω u) (hW : Ω ∩ W ⊆ interior W)
    (hψ : IsViscositySubsolution F (Ω ∩ W) ψ) :
    IsViscositySubsolution F Ω (W.piecewise (fun x ↦ Max.max (u x) (ψ x)) u) := by
  -- `Max.max` and `Min.min` are spelled out because `max` and `min` would resolve to
  -- `IsViscositySubsolution.max` and `IsViscositySupersolution.min` in these namespaces.
  set w := W.piecewise (fun x ↦ Max.max (u x) (ψ x)) u
  refine ⟨fun x₀ hx₀ φ hφ hmax ↦ ?_⟩
  by_cases h : x₀ ∈ W ∧ u x₀ < ψ x₀
  · have hw : w x₀ = ψ x₀ := by simp [w, h.1, h.2.le]
    rw [hw]
    refine hψ.le_zero ⟨hx₀, h.1⟩ hφ (EventuallyLE.isLocalMax ?_ (by simp only [hw]) hmax)
    filter_upwards [mem_interior_iff_mem_nhds.1 (hW ⟨hx₀, h.1⟩)] with x hx
    simpa only [w, piecewise_eq_of_mem W _ _ hx] using sub_le_sub_right (le_max_right _ _) _
  · have hw : w x₀ = u x₀ := by
      by_cases hx : x₀ ∈ W
      · simp [w, hx, not_lt.1 fun h' ↦ h ⟨hx, h'⟩]
      · simp [w, hx]
    rw [hw]
    refine hu.le_zero hx₀ hφ (EventuallyLE.isLocalMax (.of_forall fun x ↦ ?_)
      (by simp only [hw]) hmax)
    exact sub_le_sub_right (le_piecewise (fun _ _ ↦ le_max_left _ _) (fun _ _ ↦ le_rfl) x) _

/-- **Patching** a supersolution: let `u` be a viscosity supersolution in `Ω` and `ψ` one in
`Ω ∩ W`, where `W` is a neighbourhood of each of its points in `Ω` (for instance, `W` open). Then
the function equal to `min u ψ` on `W` and to `u` off `W` is a viscosity supersolution in `Ω`.
Lower semicontinuity of the patched function at the boundary of `W` does not follow from these
hypotheses and has to be checked separately when an application needs it. -/
theorem IsViscositySupersolution.piecewise_min {W : Set V} [DecidablePred (· ∈ W)] {ψ : V → ℝ}
    (hu : IsViscositySupersolution F Ω u) (hW : Ω ∩ W ⊆ interior W)
    (hψ : IsViscositySupersolution F (Ω ∩ W) ψ) :
    IsViscositySupersolution F Ω (W.piecewise (fun x ↦ Min.min (u x) (ψ x)) u) := by
  apply isViscositySubsolution_neg_iff.1
  have h := (isViscositySubsolution_neg_iff.2 hu).piecewise_max hW
    (isViscositySubsolution_neg_iff.2 hψ)
  simpa only [max_neg_neg, W.piecewise_op (fun x ↦ Min.min (u x) (ψ x)) u fun _ r ↦ -r] using h

/-- The maximum of two viscosity subsolutions is a viscosity subsolution: the case `W = univ` of
`TauCeti.IsViscositySubsolution.piecewise_max`. -/
theorem IsViscositySubsolution.max (hu : IsViscositySubsolution F Ω u)
    (hv : IsViscositySubsolution F Ω v) : IsViscositySubsolution F Ω fun x ↦ max (u x) (v x) := by
  classical
  simpa only [piecewise_univ] using
    hu.piecewise_max (W := univ) (by simp) (hv.mono inter_subset_left)

/-- The minimum of two viscosity supersolutions is a viscosity supersolution: the case `W = univ`
of `TauCeti.IsViscositySupersolution.piecewise_min`. -/
theorem IsViscositySupersolution.min (hu : IsViscositySupersolution F Ω u)
    (hv : IsViscositySupersolution F Ω v) :
    IsViscositySupersolution F Ω fun x ↦ min (u x) (v x) := by
  classical
  simpa only [piecewise_univ] using
    hu.piecewise_min (W := univ) (by simp) (hv.mono inter_subset_left)

/-! ### The differential form and the classes of test functions -/

section FiniteDimensional

variable [FiniteDimensional ℝ V]

/-- **Differential form of a viscosity subsolution** (Crandall–Evans–Lions, Theorem 1.1): on a
finite-dimensional space, `u` is a viscosity subsolution of `F = 0` in `Ω` exactly when
`F(x, u(x), p) ≤ 0` for every `x ∈ Ω` and every `p` in the Fréchet superdifferential `D⁺u(x)`. -/
theorem isViscositySubsolution_iff_forall_mem_frechetSuperdifferential
    (F : V → ℝ → (V →L[ℝ] ℝ) → ℝ) (Ω : Set V) (u : V → ℝ) :
    IsViscositySubsolution F Ω u ↔
      ∀ x ∈ Ω, ∀ p ∈ frechetSuperdifferential u x, F x (u x) p ≤ 0 := by
  refine ⟨fun h x hx p hp ↦ ?_, fun h ↦ ⟨fun x₀ hx₀ φ hφ hmax ↦ h x₀ hx₀ _
    (hmax.mem_frechetSuperdifferential (hφ.differentiableAt one_ne_zero).hasFDerivAt)⟩⟩
  obtain ⟨φ, hφ, rfl, hφu, hlt⟩ := mem_frechetSuperdifferential_iff_exists_contDiff.1 hp
  exact h.le_zero hx hφ.contDiffAt (isLocalMax_sub_of_eventually_lt hφu hlt)

/-- **Differential form of a viscosity supersolution** (Crandall–Evans–Lions, Theorem 1.1): on a
finite-dimensional space, `u` is a viscosity supersolution of `F = 0` in `Ω` exactly when
`0 ≤ F(x, u(x), p)` for every `x ∈ Ω` and every `p` in the Fréchet subdifferential `D⁻u(x)`. -/
theorem isViscositySupersolution_iff_forall_mem_frechetSubdifferential
    (F : V → ℝ → (V →L[ℝ] ℝ) → ℝ) (Ω : Set V) (u : V → ℝ) :
    IsViscositySupersolution F Ω u ↔
      ∀ x ∈ Ω, ∀ p ∈ frechetSubdifferential u x, 0 ≤ F x (u x) p := by
  refine ⟨fun h x hx p hp ↦ ?_, fun h ↦ ⟨fun x₀ hx₀ φ hφ hmin ↦ h x₀ hx₀ _
    (hmin.mem_frechetSubdifferential (hφ.differentiableAt one_ne_zero).hasFDerivAt)⟩⟩
  obtain ⟨φ, hφ, rfl, hφu, hlt⟩ := mem_frechetSubdifferential_iff_exists_contDiff.1 hp
  exact h.zero_le hx hφ.contDiffAt (isLocalMin_sub_of_eventually_lt hφu hlt)

/-- **Test functions differentiable at the point**: on a finite-dimensional space, `u` is a
viscosity subsolution of `F = 0` in `Ω` exactly when `F(x₀, u(x₀), Dφ(x₀)) ≤ 0` for every
`x₀ ∈ Ω` and every `φ` that is differentiable at `x₀` with a local maximum of `u - φ` at `x₀`. -/
theorem isViscositySubsolution_iff_forall_differentiableAt :
    IsViscositySubsolution F Ω u ↔
      ∀ ⦃x₀⦄, x₀ ∈ Ω → ∀ ⦃φ : V → ℝ⦄, DifferentiableAt ℝ φ x₀ →
        IsLocalMax (fun x ↦ u x - φ x) x₀ → F x₀ (u x₀) (fderiv ℝ φ x₀) ≤ 0 :=
  ⟨fun h _ hx₀ _ hφ hmax ↦
    (isViscositySubsolution_iff_forall_mem_frechetSuperdifferential F Ω u).1 h _ hx₀ _
      (hmax.mem_frechetSuperdifferential hφ.hasFDerivAt),
    fun h ↦ ⟨fun _ hx₀ _ hφ hmax ↦ h hx₀ (hφ.differentiableAt one_ne_zero) hmax⟩⟩

/-- **Test functions differentiable at the point**: on a finite-dimensional space, `u` is a
viscosity supersolution of `F = 0` in `Ω` exactly when `0 ≤ F(x₀, u(x₀), Dφ(x₀))` for every
`x₀ ∈ Ω` and every `φ` that is differentiable at `x₀` with a local minimum of `u - φ` at `x₀`. -/
theorem isViscositySupersolution_iff_forall_differentiableAt :
    IsViscositySupersolution F Ω u ↔
      ∀ ⦃x₀⦄, x₀ ∈ Ω → ∀ ⦃φ : V → ℝ⦄, DifferentiableAt ℝ φ x₀ →
        IsLocalMin (fun x ↦ u x - φ x) x₀ → 0 ≤ F x₀ (u x₀) (fderiv ℝ φ x₀) :=
  ⟨fun h _ hx₀ _ hφ hmin ↦
    (isViscositySupersolution_iff_forall_mem_frechetSubdifferential F Ω u).1 h _ hx₀ _
      (hmin.mem_frechetSubdifferential hφ.hasFDerivAt),
    fun h ↦ ⟨fun _ hx₀ _ hφ hmin ↦ h hx₀ (hφ.differentiableAt one_ne_zero) hmin⟩⟩

/-- **`C¹` test functions with strict contact**: on a finite-dimensional space, `u` is a viscosity
subsolution of `F = 0` in `Ω` exactly when `F(x₀, u(x₀), Dφ(x₀)) ≤ 0` for every `x₀ ∈ Ω` and
every `φ` of class `C¹` on `V` with `φ x₀ = u x₀` and `u x < φ x` for `x ≠ x₀` near `x₀`, that is,
such that `u - φ` has a strict local maximum at `x₀` with value `0`. -/
theorem isViscositySubsolution_iff_forall_contDiff :
    IsViscositySubsolution F Ω u ↔
      ∀ ⦃x₀⦄, x₀ ∈ Ω → ∀ ⦃φ : V → ℝ⦄, ContDiff ℝ 1 φ → φ x₀ = u x₀ →
        (∀ᶠ x in 𝓝[≠] x₀, u x < φ x) → F x₀ (u x₀) (fderiv ℝ φ x₀) ≤ 0 := by
  refine ⟨fun h _ hx₀ _ hφ hφu hlt ↦
    h.le_zero hx₀ hφ.contDiffAt (isLocalMax_sub_of_eventually_lt hφu hlt), fun h ↦
    (isViscositySubsolution_iff_forall_mem_frechetSuperdifferential F Ω u).2 fun x hx p hp ↦ ?_⟩
  obtain ⟨φ, hφ, rfl, hφu, hlt⟩ := mem_frechetSuperdifferential_iff_exists_contDiff.1 hp
  exact h hx hφ hφu hlt

/-- **`C¹` test functions with strict contact**: on a finite-dimensional space, `u` is a viscosity
supersolution of `F = 0` in `Ω` exactly when `0 ≤ F(x₀, u(x₀), Dφ(x₀))` for every `x₀ ∈ Ω` and
every `φ` of class `C¹` on `V` with `φ x₀ = u x₀` and `φ x < u x` for `x ≠ x₀` near `x₀`, that is,
such that `u - φ` has a strict local minimum at `x₀` with value `0`. -/
theorem isViscositySupersolution_iff_forall_contDiff :
    IsViscositySupersolution F Ω u ↔
      ∀ ⦃x₀⦄, x₀ ∈ Ω → ∀ ⦃φ : V → ℝ⦄, ContDiff ℝ 1 φ → φ x₀ = u x₀ →
        (∀ᶠ x in 𝓝[≠] x₀, φ x < u x) → 0 ≤ F x₀ (u x₀) (fderiv ℝ φ x₀) := by
  refine ⟨fun h _ hx₀ _ hφ hφu hlt ↦
    h.zero_le hx₀ hφ.contDiffAt (isLocalMin_sub_of_eventually_lt hφu hlt), fun h ↦
    (isViscositySupersolution_iff_forall_mem_frechetSubdifferential F Ω u).2 fun x hx p hp ↦ ?_⟩
  obtain ⟨φ, hφ, rfl, hφu, hlt⟩ := mem_frechetSubdifferential_iff_exists_contDiff.1 hp
  exact h hx hφ hφu hlt

end FiniteDimensional

end TauCeti
