/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Generic
public import TauCeti.Topology.VectorBundle.FiberNorm
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Topology.FiberBundle.Separation
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Relative transverse sections

A smooth section of a finite-rank real bundle on a compact smooth manifold without boundary can
be made transverse to zero while agreeing with the original section near a closed set on which
it is nonvanishing. The difference can be kept in any open neighbourhood of the zero section,
in particular any prescribed uniform ball for a continuous fibre norm. If the fibre rank equals
the base dimension, the resulting section has finitely many zeros.

A smooth cutoff vanishes near the prescribed set and is one near the original zero set. The
cutoff times a finite spanning family is still spanning on the open positive locus of the
cutoff. A regular parameter there gives regular zeros on the entire manifold, since on the
complement the perturbation vanishes and the original section has no zeros.
-/

public section

open Bundle ContMDiffSection Filter Function Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {X M F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace M] [ChartedSpace X M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

private def restrictSection (U : Opens M) (s : ContMDiffSection 𝓘(ℝ, X) F ∞ V) :
    ContMDiffSection 𝓘(ℝ, X) F ∞ ((⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V) :=
  ⟨fun x ↦ s x.val, (Bundle.Pullback.contMDiff_iff (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M))
    contMDiff_subtypeVal).mpr ⟨contMDiff_id, s.contMDiff.comp contMDiff_subtypeVal⟩⟩

private theorem sectionLinearization_restrictSection (U : Opens M)
    (s : ContMDiffSection 𝓘(ℝ, X) F ∞ V) (x : U) :
    sectionLinearization (F := F) 𝓘(ℝ, X) id (restrictSection U s) x =
      (sectionLinearization (F := F) 𝓘(ℝ, X) id s x.val).comp
        (mfderiv 𝓘(ℝ, X) 𝓘(ℝ, X) Subtype.val x) := by
  have hc := (contMDiffAt_totalSpace_iff.mp (s.contMDiff x.val)).2.mdifferentiableAt (by simp)
  have hval : MDifferentiableAt 𝓘(ℝ, X) 𝓘(ℝ, X) Subtype.val x :=
    (contMDiff_subtypeVal (n := ∞) x).mdifferentiableAt (by simp)
  rw [← sectionLinearization_comp (b := id) (s := s) hval hc]
  rw [sectionLinearization_def, sectionLinearization_def]
  ext v
  simp only [ContinuousLinearMap.comp_apply, trivializationAt,
    FiberBundle.pullback_trivializationAt', Trivialization.pullback_apply,
    Trivialization.pullback_symmL_apply, restrictSection, id_eq, comp_apply]
  rfl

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
  have hd := dense_setOf_isRegular_affineFamily (restrictSection U s₀)
    (fun i ↦ restrictSection U (t i)) (fun x : U ↦ hspan x.val x.property)
  apply hd.mono
  intro a ha x hx
  let y : U := ⟨x, by
    by_contra hy
    exact hsupport a x hy hx⟩
  have heq : (⇑(affineFamily (restrictSection U s₀) (fun i ↦ restrictSection U (t i)) a)) =
      ⇑(restrictSection U (affineFamily s₀ t a)) := by
    funext z
    rw [affineFamily_apply]
    change s₀ z.val + ∑ i, a i • t i z.val = affineFamily s₀ t a z.val
    rw [affineFamily_apply]
  have hr := (isRegularSectionParameter_iff.mp ha) y
  change affineFamily (restrictSection U s₀) (fun i ↦ restrictSection U (t i)) a y = 0 → _ at hr
  have hr' := hr (heq ▸ hx)
  change Surjective (sectionLinearization (F := F) 𝓘(ℝ, X) id
    (affineFamily (restrictSection U s₀) (fun i ↦ restrictSection U (t i)) a) y) at hr'
  rw [heq, sectionLinearization_restrictSection] at hr'
  exact Surjective.of_comp hr'

variable [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, X)] [CompactSpace M]

private theorem finite_zero_of_regular (s : ContMDiffSection 𝓘(ℝ, X) F ∞ V)
    (hregular : ∀ x, s x = 0 → Surjective (sectionLinearization (F := F) 𝓘(ℝ, X) id s x))
    (hdim : Module.finrank ℝ X = Module.finrank ℝ F) : {x | s x = 0}.Finite := by
  refine finite_sectionZero_of_contMDiff (I := 𝓘(ℝ, X)) (by simp) s.contMDiff ?_ hregular ?_
  · intro x hx
    have hc := (contMDiffAt_totalSpace_iff.mp (s.contMDiff x)).2.mdifferentiableAt (by simp)
    exact (isFredholm_sectionLinearization_iff continuousAt_id
      (mem_baseSet_trivializationAt F V x) hc hx).mpr
        (ContinuousLinearMap.isFredholm_of_finiteDimensional _)
  · intro x _
    rw [index_sectionLinearization_of_finiteDimensional, hdim, sub_self]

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
    rw [eq_top_iff, ← ht x, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hi : u i x ∈ Submodule.span ℝ (range fun j ↦ u j x) :=
      Submodule.subset_span (mem_range_self i)
    have hi' := (Submodule.span ℝ (range fun j ↦ u j x)).smul_mem (ρ x)⁻¹ hi
    change (ρ x)⁻¹ • (ρ x • t i x) ∈ Submodule.span ℝ (range fun j ↦ u j x) at hi'
    rwa [inv_smul_smul₀ (ne_of_gt hx)] at hi'
  let W' := {z : M × (Fin m → ℝ) | TotalSpace.mk' F z.1 (affineFamily 0 u z.2 z.1) ∈ W}
  have hW' : IsOpen W' := hW.preimage (contMDiff_affineFamily 0 u).continuous
  have hW'₀ : (univ ×ˢ {(0 : Fin m → ℝ)}) ⊆ W' := by
    rintro ⟨x, a⟩ ⟨-, rfl : a = 0⟩
    simpa only [W', mem_ofPred_eq, affineFamily_zero, coe_zero, Pi.zero_apply] using hW₀ x
  obtain ⟨N, A, -, hA, hN, hA₀, hNA⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hW' hW'₀
  obtain ⟨a, ha, haA⟩ := (dense_regular_cutoffAffineFamily s₀ u ρ hspan hsupport).exists_mem_open
    hA ⟨0, hA₀ rfl⟩
  refine ⟨affineFamily s₀ u a, hρ0.mono (heq a), fun x ↦ ?_, ha, finite_zero_of_regular _ ha⟩
  have h := hNA (show (x, a) ∈ N ×ˢ A from ⟨hN (mem_univ x), haA⟩)
  simpa only [W', mem_ofPred_eq, affineFamily_apply, coe_zero, Pi.zero_apply, zero_add,
    add_sub_cancel_left] using h

/-- The relative transverse perturbation can be chosen arbitrarily small for any continuous
fibre norm or seminorm. If fibre rank equals the base dimension, its zero set is finite. -/
theorem exists_contMDiffSection_eventuallyEq_regular_of_isContinuousFiberNorm
    (s₀ : ContMDiffSection 𝓘(ℝ, X) F ∞ V) {K : Set M} (hK : IsClosed K)
    (hK₀ : ∀ x ∈ K, s₀ x ≠ 0) {ν : ∀ x, Seminorm ℝ (V x)}
    (hν : IsContinuousFiberNorm F V ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ContMDiffSection 𝓘(ℝ, X) F ∞ V, (∀ᶠ x in 𝓝ˢ K, s x = s₀ x) ∧
      (∀ x, ν x (s x - s₀ x) < ε) ∧
      (∀ x, s x = 0 → Surjective (sectionLinearization (F := F) 𝓘(ℝ, X) id s x)) ∧
      (Module.finrank ℝ X = Module.finrank ℝ F → {x | s x = 0}.Finite) :=
  exists_contMDiffSection_eventuallyEq_regular s₀ hK hK₀
    (W := {p | ν p.proj p.snd < ε}) (isOpen_lt hν.continuous_totalSpace continuous_const)
    (fun x ↦ by
      change ν x 0 < ε
      rwa [map_zero])

end TauCeti
