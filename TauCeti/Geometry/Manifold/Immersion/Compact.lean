/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Immersion.Family
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Finite families of global coordinates near a compact set

Suppose that at each point of a compact set there is a globally defined smooth map into a
normed space whose differential is injective at that point. Finitely many of these maps,
assembled into a product map, have injective differential on a neighbourhood of the whole
compact set. No injectivity of the maps themselves is needed or asserted.

This compactness argument applies in particular to global holomorphic coordinates on a
Stein manifold, where smooth bump functions cannot be used to patch the coordinates.
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- If global `C^n` maps have injective differentials pointwise on a compact set, a finite
product of such maps has injective differential on a neighbourhood of that set. The target
need not be finite-dimensional. -/
theorem IsCompact.exists_contMDiff_injective_mvfderiv_near {K : Set M} (hK : IsCompact K)
    {n : ℕ∞ω} (hn : 1 ≤ n)
    (hcoord : ∀ x ∈ K, ∃ f : M → F, ContMDiff I 𝓘(𝕜, F) n f ∧
      Injective (mvfderiv I f x)) :
    ∃ (m : ℕ) (f : M → Fin m → F), ContMDiff I 𝓘(𝕜, Fin m → F) n f ∧
      ∀ᶠ x in 𝓝ˢ K, Injective (mvfderiv I f x) := by
  classical
  choose! g hg hginj using hcoord
  have hnear (x : M) (hx : x ∈ K) :
      {y | Injective (mvfderiv I (g x) y)} ∈ 𝓝 x := by
    simpa only [Filter.eventually_iff, TauCeti.injective_mvfderiv_iff] using
      (hg x hx).contMDiffAt.eventually_injective_mfderiv_of_injective hn
        (TauCeti.injective_mvfderiv_iff.mp (hginj x hx))
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover_nhdsSet hnear
  let f : M → Fin t.card → F := fun y i ↦ g (t.equivFin.symm i) y
  have hf : ContMDiff I 𝓘(𝕜, Fin t.card → F) n f :=
    contMDiff_pi_module_iff.mpr fun i ↦ hg _ (htK _ (t.equivFin.symm i).property)
  refine ⟨t.card, f, hf, ?_⟩
  filter_upwards [ht] with x hx
  obtain ⟨y, hyt, hy⟩ := mem_iUnion₂.mp hx
  let i : Fin t.card := t.equivFin ⟨y, hyt⟩
  intro v w hvw
  apply hy
  let L : (Fin t.card → F) →L[𝕜] F := ContinuousLinearMap.proj i
  have h := congrArg L hvw
  have hproj : L ∘ f = g y := by
    funext z
    simp [L, f, i]
  rw [← L.mvfderiv_comp_apply
      (hf.mdifferentiableAt (ne_of_gt (zero_lt_one.trans_le hn))) v,
    ← L.mvfderiv_comp_apply
      (hf.mdifferentiableAt (ne_of_gt (zero_lt_one.trans_le hn))) w, hproj] at h
  exact h
