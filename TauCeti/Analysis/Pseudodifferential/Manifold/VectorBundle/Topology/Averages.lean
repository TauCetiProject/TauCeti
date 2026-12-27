/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Topology.Averages
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Topology

/-!
# Families of operators between bundles whose averages are pseudodifferential

This file gives the bundle forms of the two criteria of
`TauCeti.Analysis.Pseudodifferential.Manifold.Topology.Averages` for a family `y ↦ P y` of classical
pseudodifferential operators of order `m` to be continuous in the topology of the operators of order
`m`. Let `P y : Γ(E) → Γ(F)`, and let `y ↦ φ ((P y) s (x))` be continuous for every smooth section
`s` of `E`, every point `x` and every continuous linear functional `φ` on the fibre `F_x`. Then `P`
is continuous

* if the family is bounded
  (`TauCeti.sectionClassicalPseudodifferentialOperators.continuous_of_isVonNBounded_range`);
* if the parameter space `Y` is compact and for every finite measure `ν` on `Y` the average
  `∫ P y dν(y)`, read through the functionals `φ`, is a classical pseudodifferential operator of
  order `m` (`continuous_of_forall_exists_apply_eq_integral`, in the namespace
  `TauCeti.sectionClassicalPseudodifferentialOperators`).

The matrix entries of the `P y` in cut-off frames are families of operators on functions to which
the criteria for functions apply, and they determine the topology.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §5, (5.5)–(5.6), pp. 516–517 (conjugation continuity and averaging over a compact group).
-/

public section

noncomputable section

open Bornology Bundle MeasureTheory Set
open scoped ContDiff Manifold

namespace TauCeti.sectionClassicalPseudodifferentialOperators

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {m : ℝ} {Y : Type*} [TopologicalSpace Y]
  {P : Y → sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
    (F := F) m}

/-- The value of a matrix entry of `A` at a point is a functional of the value of `A`. -/
private theorem exists_forall_entry_apply_eq (t : Trivialization V (π V E))
    [MemTrivializationAtlas t] (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hψ : tsupport ψ ⊆ t.baseSet) (v : V)
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ)
    (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    ∃ (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (φ : F x →L[ℂ] ℂ),
      ∀ A : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
        (F := F) m, (entry t ψ hψ v t' χ hχ ℓ A).val f x = φ (A.val s x) :=
  ⟨f • t.cutoffFrameSection ψ hψ v, (χ x : ℂ) • ℓ.comp (t'.continuousLinearMapAt ℂ x), fun A ↦ by
    simp [coe_entry_apply, sectionEntry_apply]⟩

/-- **Bounded weakly continuous families between bundles are continuous.** Let
`P y : Γ(E) → Γ(F)` be classical pseudodifferential operators of order `m`, forming a bounded set.
If `y ↦ φ ((P y) s (x))` is continuous for every smooth section `s`, every point `x` and every
continuous linear functional `φ` on `F_x`, then `y ↦ P y` is continuous. -/
theorem continuous_of_isVonNBounded_range (hb : IsVonNBounded ℂ (range P))
    (hP : ∀ s x (φ : F x →L[ℂ] ℂ), Continuous fun y ↦ φ ((P y).val s x)) : Continuous P := by
  refine continuous_iff.2 fun t _ ψ hψ v t' _ χ hχ ℓ ↦
    classicalPseudodifferentialOperators.continuous_of_isVonNBounded_range ?_ fun f x ↦ ?_
  · let L : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
        (F := F) m →L[ℂ] classicalPseudodifferentialOperators (n := n) (M := M) m :=
      ⟨entry t ψ hψ v t' χ hχ ℓ, continuous_entry t ψ hψ v t' χ hχ ℓ⟩
    have h : IsVonNBounded ℂ (L '' range P) :=
      IsVonNBounded.image (E := sectionClassicalPseudodifferentialOperators (n := n) (V := V)
        (E := E) (W := W) (F := F) m)
        (F := classicalPseudodifferentialOperators (n := n) (M := M) m) hb L
    rwa [← range_comp] at h
  · obtain ⟨s, φ, h⟩ := exists_forall_entry_apply_eq (m := m) t ψ hψ v t' χ hχ ℓ f x
    exact (hP s x φ).congr fun y ↦ (h (P y)).symm

/-- **Families between bundles whose averages are pseudodifferential are continuous.** Let
`P y : Γ(E) → Γ(F)` be classical pseudodifferential operators of order `m`, indexed by a compact
space `Y`, such that `y ↦ φ ((P y) s (x))` is continuous for every smooth section `s`, every point
`x` and every continuous linear functional `φ` on `F_x`. If for every finite measure `ν` on `Y`
there is a classical pseudodifferential operator `Q` of order `m` with
`φ (Q s (x)) = ∫ φ ((P y) s (x)) dν(y)`, then `y ↦ P y` is continuous. -/
theorem continuous_of_forall_exists_apply_eq_integral [CompactSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y]
    (hP : ∀ s x (φ : F x →L[ℂ] ℂ), Continuous fun y ↦ φ ((P y).val s x))
    (h : ∀ (ν : Measure Y) [IsFiniteMeasure ν],
      ∃ Q : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
        (F := F) m, ∀ s x (φ : F x →L[ℂ] ℂ), φ (Q.val s x) = ∫ y, φ ((P y).val s x) ∂ν) :
    Continuous P := by
  refine continuous_iff.2 fun t _ ψ hψ v t' _ χ hχ ℓ ↦
    classicalPseudodifferentialOperators.continuous_of_forall_exists_apply_eq_integral
      (fun f x ↦ ?_) fun ν _ ↦ ?_
  · obtain ⟨s, φ, h⟩ := exists_forall_entry_apply_eq (m := m) t ψ hψ v t' χ hχ ℓ f x
    exact (hP s x φ).congr fun y ↦ (h (P y)).symm
  · obtain ⟨Q, hQ⟩ := h ν
    refine ⟨entry t ψ hψ v t' χ hχ ℓ Q, fun f x ↦ ?_⟩
    obtain ⟨s, φ, h⟩ := exists_forall_entry_apply_eq (m := m) t ψ hψ v t' χ hχ ℓ f x
    simp only [h, hQ]

end TauCeti.sectionClassicalPseudodifferentialOperators
