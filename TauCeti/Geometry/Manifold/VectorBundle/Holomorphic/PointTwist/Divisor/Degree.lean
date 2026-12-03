/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.PointTwist.Divisor
public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.PointTwist.Negative.EulerClass
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
import TauCeti.Geometry.Manifold.VectorBundle.Section.Generic

/-!
# The Chern number of a signed point divisor

For a compact Riemann surface `X` and an arbitrary list `D` of signed points, the Euler
number and the first Chern number of the native divisor line `divisorCore D` are both
`divisorDegree D`. Repeated points contribute once for each occurrence of their sign.

This is the degree side `deg 𝒪(D) = deg D` of the comparison between the complex index
formula `deg L + 1 − g` for the Dolbeault operator of a line `L` and divisor Riemann–Roch for an
arbitrary divisor `D` (McDuff–Salamon, Theorem C.1.10).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Theorem C.1.10.
* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Chapter 1, Section 1
  (divisors and line bundles).
-/

public noncomputable section

open Bundle Module Set
open scoped ContDiff Manifold

namespace TauCeti

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X] [CompactSpace X]
  [IsManifold 𝓘(ℂ) 1 X]

section SectionExistence

variable {L : X → Type} [∀ z, AddCommGroup (L z)] [∀ z, Module ℂ (L z)]
  [∀ z, Module ℝ (L z)] [∀ z, IsScalarTower ℝ ℂ (L z)] [∀ z, TopologicalSpace (L z)]
  [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]

local instance instVectorBundleRealLineDivisorDegree : VectorBundle ℝ ℂ L :=
  VectorBundle.restrictScalars ℝ ℂ ℂ L

private theorem exists_finite_zero_section_ne_zero_at
    [ContMDiffVectorBundle 1 ℂ L 𝓘(ℝ, ℂ)] (x : X) :
    ∃ s : ∀ z, L z, Continuous (fun z ↦ TotalSpace.mk' ℂ z (s z)) ∧
      {z | s z = 0}.Finite ∧ s x ≠ 0 := by
  let : IsManifold 𝓘(ℝ, ℂ) 1 X := IsManifold.restrictScalars ℝ ‹_›
  obtain ⟨s, _, hZ, hx⟩ := exists_contMDiffSection_regular_finite_zero_forall_mem_ne_zero
    (n := 1) (X := ℂ) (F := ℂ) (V := L) rfl (Set.countable_singleton x)
  exact ⟨s, s.contMDiff.continuous, hZ, hx x (mem_singleton x)⟩

end SectionExistence

local instance instVectorBundleRealDivisorDegree (D : List (X × Bool)) :
    VectorBundle ℝ ℂ (divisorCore D).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ ℂ _

omit [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℂ) 1 X] in
private theorem complexEulerClass_divisorCore_nil :
    complexEulerClass ℂ (divisorCore ([] : List (X × Bool))).Fiber (r := 0) (finrank_self ℂ) =
      0 := by
  let s : ∀ z : X, (divisorCore []).Fiber z := fun _ ↦ (1 : ℂ)
  have hs : Continuous fun z ↦ TotalSpace.mk' ℂ z (s z) := by
    refine continuous_iff_continuousAt.mpr fun z ↦ ?_
    refine ((trivializationAt ℂ (divisorCore []).Fiber z).continuousAt_section_iff
      (mem_baseSet_trivializationAt ℂ _ z)).2 ?_
    simpa only [divisorCore_nil_trivializationAt_snd] using
      (continuousAt_const (y := (1 : ℂ)) (x := z))
  refine complexEulerClass_eq_zero_of_forall_ne_zero ℂ _ (finrank_self ℂ) hs fun z ↦ ?_
  -- The unit section of the empty divisor has value one in its constant model fibre.
  change (1 : ℂ) ≠ 0
  exact one_ne_zero

/-- The Euler number of the native line of a signed point divisor is the sum of its signs,
including repeated points. -/
theorem evalFundamentalClass_complexEulerClass_divisorCore (D : List (X × Bool)) :
    ((complexHomologicalOrientation X).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id X)
        (complexEulerClass ℂ (divisorCore D).Fiber (r := 0) (finrank_self ℂ))).down =
      divisorDegree D := by
  induction D with
  | nil => simp [complexEulerClass_divisorCore_nil]
  | cons p D ih =>
    obtain ⟨x, s⟩ := p
    rw [divisorDegree_cons, add_comm, ← ih, divisorCore_cons]
    cases s
    · obtain ⟨τ, hτ, hZ, hx⟩ := exists_finite_zero_section_ne_zero_at
        (L := (negPointTwistCore ℂ (divisorCore D).Fiber x).Fiber) x
      simp only [Bool.false_eq_true, ↓reduceIte, ← sub_eq_add_neg]
      -- The signed core inherits its real model-fibre structure from the divisor core.
      exact evalFundamentalClass_complexEulerClass_negPointTwist
        (L := (divisorCore D).Fiber) x hτ hZ hx
    · obtain ⟨σ, hσ, hZ, hx⟩ := exists_finite_zero_section_ne_zero_at
        (L := (divisorCore D).Fiber) x
      simp only [↓reduceIte]
      -- The signed core inherits its real model-fibre structure from the divisor core.
      exact evalFundamentalClass_complexEulerClass_pointTwist x hσ hZ hx

/-- The first Chern number of the native line bundle of a signed point divisor is its degree. -/
theorem evalFundamentalClass_firstChernClass_divisorCore (D : List (X × Bool)) :
    ((complexHomologicalOrientation X).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id X)
        (firstChernClass ℂ (divisorCore D).Fiber)).down = divisorDegree D := by
  rw [firstChernClass_eq_lineFirstChernClass (finrank_self ℂ), lineFirstChernClass_def]
  exact evalFundamentalClass_complexEulerClass_divisorCore D

end TauCeti
