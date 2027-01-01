/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.OrthonormalBasis
public import TauCeti.Geometry.Manifold.Instances.Unitary
import TauCeti.Analysis.InnerProductSpace.Normalize
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension

/-!
# Smooth dependence of adapted orthonormal bases on the complex structure

Let `V` be a real inner product space of dimension four with an orthonormal basis `β`. For an
orthogonal complex structure `K` on `V` and a vector `c` outside the complex line of `β 0`,
`OrthonormalBasis.unitaryToAdaptedFourBasis` is the orthogonal transformation carrying `β` to the
orthonormal basis `(a, K a, u, K u)`, where `a = β 0` and `u` is the normalized component of `c`
orthogonal to `a` and `K a`. It depends continuously on `K`
(`OrthonormalBasis.continuousOn_unitaryToAdaptedFourBasis`). Here we show that it depends smoothly
on `K`: a `C^n` family of orthogonal complex structures gives a `C^n` family of orthogonal
transformations, `n ≤ ∞`.

## Main results

* `OrthonormalBasis.contMDiffOn_unitaryToAdaptedFourBasis_comp`: the orthogonal transformation is
  `C^n` along a `C^n` family of complex structures.
-/

public section

open Manifold Module
open scoped ContDiff RealInnerProductSpace

/-- `unitaryToAdaptedFourBasis` depends smoothly on the complex structure `K`, while `c` stays
outside the complex line of `β 0`: its composite with a `C^n` family of orthogonal complex
structures is `C^n`. -/
theorem OrthonormalBasis.contMDiffOn_unitaryToAdaptedFourBasis_comp
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
    [FiniteDimensional ℝ V]
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    {n : ℕ∞ω} [ENat.LEInfty n] (β : OrthonormalBasis (Fin 4) ℝ V) (c : V)
    {K : M → unitary (V →L[ℝ] V)} {s : Set M}
    (hK : ContMDiffOn IM (Unitary.model (V →L[ℝ] V)) n K s)
    (hK₂ : ∀ y ∈ s, ∀ v, (K y : V →L[ℝ] V) ((K y : V →L[ℝ] V) v) = -v)
    (hr : ∀ y ∈ s, (K y : V →L[ℝ] V).complexLineResidual (β 0) c ≠ 0) :
    ContMDiffOn IM (Unitary.model (V →L[ℝ] V)) n
      (fun y ↦ β.unitaryToAdaptedFourBasis c (K y)) s := by
  have hKv {f : M → V} (hf : ContMDiffOn IM 𝓘(ℝ, V) n f s) :
      ContMDiffOn IM 𝓘(ℝ, V) n (fun y ↦ (K y : V →L[ℝ] V) (f y)) s :=
    ContMDiffOn.clm_apply (fun y hy ↦ Unitary.contMDiffWithinAt_iff.1 (hK y hy)) hf
  have hres : ContMDiffOn IM 𝓘(ℝ, V) n
      (fun y ↦ (K y : V →L[ℝ] V).complexLineResidual (β 0) c) s := by
    simp only [ContinuousLinearMap.complexLineResidual_def]
    have h1 := hKv (contMDiffOn_const (c := β 0))
    have h2 : ContMDiffOn IM 𝓘(ℝ) n (fun y ↦ ⟪(K y : V →L[ℝ] V) (β 0), c⟫) s := by
      simp only [real_inner_comm c]
      exact (innerSL ℝ c).contDiff.contMDiff.comp_contMDiffOn h1
    exact contMDiffOn_const.sub (h2.smul h1)
  have hunit : ContMDiffOn IM 𝓘(ℝ, V) n
      (fun y ↦ ‖(K y : V →L[ℝ] V).complexLineResidual (β 0) c‖⁻¹ •
        (K y : V →L[ℝ] V).complexLineResidual (β 0) c) s := fun y hy ↦
    (NormedSpace.contDiffAt_normalize (hr y hy)).contMDiffAt.comp_contMDiffWithinAt y (hres y hy)
  have hvec (i : Fin 4) : ContMDiffOn IM 𝓘(ℝ, V) n
      (fun y ↦ (K y : V →L[ℝ] V).adaptedFourFrame (β 0) c i) s := by
    simp only [ContinuousLinearMap.adaptedFourFrame_def]
    fin_cases i
    · exact contMDiffOn_const
    · exact hKv contMDiffOn_const
    · exact hunit
    · exact hKv hunit
  -- It suffices to test on the vectors `β i`, which are carried to the adapted frame.
  intro y₀ hy₀
  rw [Unitary.contMDiffWithinAt_iff, TauCeti.contMDiffWithinAt_clm_apply]
  intro v
  have hsum : ContMDiffOn IM 𝓘(ℝ, V) n
      (fun y ↦ ∑ i, ⟪β i, v⟫ • (K y : V →L[ℝ] V).adaptedFourFrame (β 0) c i) s := fun y hy ↦
    ContMDiffWithinAt.sum (t := Finset.univ) fun i _ ↦
      (contMDiffWithinAt_const (I' := 𝓘(ℝ, ℝ)) (c := ⟪β i, v⟫)).smul (hvec i y hy)
  exact hsum.congr (fun y hy ↦ unitaryToAdaptedFourBasis_apply_eq_sum (hK₂ y hy) (hr y hy) v) y₀ hy₀
