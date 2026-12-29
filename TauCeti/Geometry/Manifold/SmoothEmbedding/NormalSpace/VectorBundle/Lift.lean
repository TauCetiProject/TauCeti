/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Riemannian
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence

/-!
# Lifting sections of the normal bundle to ambient vector fields along an embedding

Every `C^m` section of the normal bundle `f^* TN / TM` of an embedding `f : M → N` is the class of a
`C^m` field of tangent vectors of `N` along `f`
(`TauCeti.SmoothEmbedding.exists_contMDiff_normalClass_eq`). No metric on `N` is given; the lift is
the orthogonal representative for an auxiliary Riemannian metric.
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff

namespace TauCeti.SmoothEmbedding

variable {E V P H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V H'}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- **Normal sections lift to ambient vector fields.** For a `C^n` embedding `f : M → N` and
`m + 1 ≤ n`, every `C^m` section `ν` of the normal bundle of `f` is the normal class of a `C^m`
field `w` of tangent vectors of `N` along `f`. -/
theorem exists_contMDiff_normalClass_eq {m : ℕ∞} {n : ℕ∞ω} [IsManifold I (m + 1) M]
    (f : SmoothEmbedding I J n M N) (hn : n ≠ 0) (hm : (m : ℕ∞ω) + 1 ≤ n)
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E) :
    haveI : IsManifold I 1 M := .of_le (n := m + 1) le_add_self
    haveI : IsManifold J 1 N := .of_le (n := ∞) (by simp)
    letI := f.normalSpaceFiberBundle hn hdim
    ∀ {ν : Π x, f.isImmersion.NormalSpace x hn},
      ContMDiff I (I.prod 𝓘(ℝ, P)) m (fun x ↦ TotalSpace.mk' P x (ν x)) →
      ∃ w : Π x, TangentSpace J (f x),
        ContMDiff I J.tangent m (fun x ↦ TotalSpace.mk' V (f x) (w x)) ∧
        ∀ x, f.isImmersion.normalClass x hn (w x) = ν x := by
  have : IsManifold I 1 M := .of_le (n := m + 1) le_add_self
  have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  have : IsManifold J (m + 1) N :=
    .of_le (n := ∞) (by exact_mod_cast (le_top : m + 1 ≤ (⊤ : ℕ∞)))
  let := f.normalSpaceFiberBundle hn hdim
  intro ν hν
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := J) (n := m) (F := V)
    (E := fun y : N ↦ TangentSpace J y)
  let : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle J m V (fun y : N ↦ TangentSpace J y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  exact ⟨fun x ↦ f.normalRepresentative x hn (ν x),
    (f.contMDiff_normalRepresentative hn hm hdim).comp hν,
    fun x ↦ f.normalClass_normalRepresentative x hn (ν x)⟩

end TauCeti.SmoothEmbedding
