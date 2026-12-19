/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Generic
import TauCeti.Topology.FiberBundle.Separation
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Relative transverse sections

A smooth section of a finite-rank real bundle on a compact smooth manifold without boundary can
be made transverse to zero while agreeing with the original section near a closed set on which
it is nonvanishing. The difference can be kept in any open neighbourhood of the zero section.
If the fibre rank equals the base dimension, the resulting section has finitely many zeros.

A smooth cutoff vanishes near the prescribed set and is one near the original zero set. The
cutoff times a finite spanning family is still spanning on the open positive locus of the
cutoff. A regular parameter there gives regular zeros on the entire manifold, since on the
complement the perturbation vanishes and the original section has no zeros.

## References

* M. W. Hirsch, *Differential Topology*, Chapter 3 (relative transversality).
* V. Guillemin, A. Pollack, *Differential Topology*, Chapter 2, §3 (the Extension Theorem).
-/

public section

open Bundle ContMDiffSection Filter Function Set TopologicalSpace
open scoped ContDiff Manifold Pointwise Topology

namespace TauCeti

variable {X M F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace M] [ChartedSpace X M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

variable [IsManifold 𝓘(ℝ, X) ∞ M]

section FiniteDimensionalBase

variable [FiniteDimensional ℝ X]

private theorem dense_regular_cutoffAffineFamily [SecondCountableTopology M] {ι : Type*}
    [Fintype ι] (s₀ : ContMDiffSection 𝓘(ℝ, X) F ∞ V)
    (t : ι → ContMDiffSection 𝓘(ℝ, X) F ∞ V)
    (ρ : C^∞⟮𝓘(ℝ, X), M; 𝓘(ℝ), ℝ⟯)
    (hspan : ∀ x, 0 < ρ x → Submodule.span ℝ (range fun i ↦ t i x) = ⊤)
    (hsupport : ∀ a x, ¬ 0 < ρ x → affineFamily s₀ t a x ≠ 0) :
    Dense {a | ∀ x, affineFamily s₀ t a x = 0 →
      Surjective (sectionLinearization (F := F) 𝓘(ℝ, X) id (affineFamily s₀ t a) x)} := by
  let U : Opens M := ⟨{x | 0 < ρ x}, isOpen_lt continuous_const ρ.contMDiff.continuous⟩
  have hread (s : ContMDiffSection 𝓘(ℝ, X) F ∞ V) (x : U) :
      s.restrict U x = s x.val := s.restrict_apply U x
  have hd := dense_setOf_isRegular_affineFamily (s₀.restrict U)
    (fun i ↦ (t i).restrict U) (fun x : U ↦ by
      simp only [hread]
      exact hspan x.val x.property)
  apply hd.mono
  intro a ha x hx
  let y : U := ⟨x, by
    by_contra hy
    exact hsupport a x hy hx⟩
  -- `isRegularSectionParameter_iff` states regularity through the pair projections
  -- `(y, a).1` and `(y, a).2`; the type ascription only beta-reduces them.
  have hr : affineFamily (s₀.restrict U) (fun i ↦ (t i).restrict U) a y = 0 →
      Surjective (sectionLinearization (F := F) 𝓘(ℝ, X) id
        (affineFamily (s₀.restrict U) (fun i ↦ (t i).restrict U) a) y) :=
    (isRegularSectionParameter_iff.mp ha) y
  rw [← affineFamily_restrict, sectionLinearization_restrict (by simp)] at hr
  exact Surjective.of_comp (hr ((hread _ y).trans hx))

end FiniteDimensionalBase

variable [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, X)]
  [CompactSpace M] [T2Space M]

/-- Perturb a smooth section to one transverse to zero, keeping it fixed near a closed set
on which it is nonvanishing. The difference can be confined to any open neighbourhood of
the zero section. When the base dimension and fibre rank agree, the new zero set is finite. -/
theorem exists_contMDiffSection_eventuallyEq_regular
    (s₀ : ContMDiffSection 𝓘(ℝ, X) F ∞ V) {K : Set M} (hK : IsClosed K)
    (hK₀ : ∀ x ∈ K, s₀ x ≠ 0) {W : Set (TotalSpace F V)} (hW : IsOpen W)
    (hW₀ : ∀ x, TotalSpace.mk' F x (0 : V x) ∈ W) :
    ∃ s : ContMDiffSection 𝓘(ℝ, X) F ∞ V, (∀ᶠ x in 𝓝ˢ K, s x = s₀ x) ∧
      (∀ x, TotalSpace.mk' F x (s x - s₀ x) ∈ W) ∧
      (∀ x, s x = 0 → Surjective (sectionLinearization (F := F) 𝓘(ℝ, X) id s x)) ∧
      (Module.finrank ℝ X = Module.finrank ℝ F → {x | s x = 0}.Finite) := by
  rcases isEmpty_or_nonempty M with _ | _
  · exact ⟨s₀, Eventually.of_forall fun _ ↦ rfl, isEmptyElim,
      isEmptyElim, fun _ ↦ Set.toFinite _⟩
  let : FiniteDimensional ℝ X := .of_locallyCompact_manifold M 𝓘(ℝ, X)
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact X M
  have hZ : IsClosed {x | s₀ x = 0} := by
    simpa only [zeroSection, TotalSpace.mk.injEq, heq_eq_eq, true_and] using
      isClosed_eq s₀.contMDiff.continuous
        (Trivialization.continuous_zeroSection ℝ (F := F) (E := V))
  have hKZ : Disjoint K {x | s₀ x = 0} :=
    disjoint_left.mpr fun x hx hz ↦ hK₀ x hx hz
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, X) (n := ⊤) hK hZ hKZ
  obtain ⟨m, t, ht⟩ := exists_fin_spanning_contMDiffSection
    (n := ∞) (I := 𝓘(ℝ, X)) (F := F) (V := V)
  let u (i : Fin m) : ContMDiffSection 𝓘(ℝ, X) F ∞ V :=
    ⟨fun x ↦ ρ x • t i x, ρ.contMDiff.smul_totalSpace (t i).contMDiff⟩
  have heq (a : Fin m → ℝ) (x : M) (hx : ρ x = 0) : affineFamily s₀ u a x = s₀ x := by
    simp [affineFamily_apply, u, hx]
  have hsupport (a : Fin m → ℝ) (x : M) (hx : ¬ 0 < ρ x) : affineFamily s₀ u a x ≠ 0 := by
    rw [heq a x (le_antisymm (le_of_not_gt hx) (hρ x).1)]
    intro hz
    exact hx (by rw [(hρ1.filter_mono (nhds_le_nhdsSet hz)).self_of_nhds]; exact zero_lt_one)
  have hspan (x : M) (hx : 0 < ρ x) : Submodule.span ℝ (range fun i ↦ u i x) = ⊤ := by
    simp only [u, ContMDiffSection.coeFn_mk]
    rw [← Set.smul_set_range, Submodule.span_smul_eq_of_isUnit _ _ (ne_of_gt hx).isUnit, ht x]
  let W' := {z : M × (Fin m → ℝ) | TotalSpace.mk' F z.1 (affineFamily 0 u z.2 z.1) ∈ W}
  have hW' : IsOpen W' := hW.preimage (contMDiff_affineFamily 0 u).continuous
  have hW'₀ : (univ ×ˢ {(0 : Fin m → ℝ)}) ⊆ W' := by
    rintro ⟨x, a⟩ ⟨-, rfl : a = 0⟩
    simpa only [W', mem_ofPred_eq, affineFamily_zero, coe_zero, Pi.zero_apply] using hW₀ x
  obtain ⟨N, A, -, hA, hN, hA₀, hNA⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hW' hW'₀
  obtain ⟨a, ha, haA⟩ := (dense_regular_cutoffAffineFamily s₀ u ρ hspan hsupport).exists_mem_open
    hA ⟨0, hA₀ rfl⟩
  refine ⟨affineFamily s₀ u a, hρ0.mono (heq a), fun x ↦ ?_, ha,
    finite_sectionZero_of_contMDiff_of_finrank_eq (I := 𝓘(ℝ, X)) (by simp)
      (affineFamily s₀ u a).contMDiff ha⟩
  have h := hNA (show (x, a) ∈ N ×ˢ A from ⟨hN (mem_univ x), haA⟩)
  simpa only [W', mem_ofPred_eq, affineFamily_apply, coe_zero, Pi.zero_apply, zero_add,
    add_sub_cancel_left] using h

end TauCeti
