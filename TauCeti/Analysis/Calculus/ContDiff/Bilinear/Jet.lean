/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Calculus.ContDiff.Prod

/-!
# Regularity of the coordinate `2`-jet of a family of bilinear forms

If a family of bilinear-form valued maps agrees, on an open set of parameter-point pairs, with
`C^(n+2)` coefficients in a basis, then its Gram matrix and its first and second derivatives in the
point variable are `C^n` there (`Module.Basis.contDiffAt_jets_of_eqOn_contDiffOn`).
-/

public section

open Filter Topology

/-- **Regularity of the coordinate `2`-jet of a family of bilinear forms.** If a family `K` of
bilinear-form valued maps on `W` agrees on an open set `V` of parameter-point pairs with the
`C^(n+2)` coefficients `F i j` in a basis `b`, then its Gram matrix and its first and second
derivatives in the point variable are `C^n` at any point of `V`. -/
theorem Module.Basis.contDiffAt_jets_of_eqOn_contDiffOn {𝕜 P W ι : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup P] [NormedSpace 𝕜 P] [NormedAddCommGroup W]
    [NormedSpace 𝕜 W] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι 𝕜 W) (K : P → W → W →L[𝕜] W →L[𝕜] 𝕜) (F : ι → ι → P × W → 𝕜)
    {n : WithTop ℕ∞} {V : Set (P × W)} (hV : IsOpen V) {w₀ : P × W} (hw₀ : w₀ ∈ V)
    (hF : ∀ i j, ContDiffOn 𝕜 (n + 1 + 1) (F i j) V)
    (hK : ∀ r ∈ V, ∀ i j, K r.1 r.2 (b i) (b j) = F i j r) :
    (∀ i j, ContDiffAt 𝕜 n (fun q : P × W ↦
      LinearMap.toMatrix₂ b b (K q.1 q.2).toBilinForm i j) w₀) ∧
    ContDiffAt 𝕜 n (fun q : P × W ↦ fun k i j ↦
      fderiv 𝕜 (fun z ↦ K q.1 z (b i) (b j)) q.2 (b k)) w₀ ∧
    ContDiffAt 𝕜 n (fun q : P × W ↦ fun m k i j ↦ fderiv 𝕜 (fun z ↦ fderiv 𝕜
      (fun z' ↦ K q.1 z' (b i) (b j)) z (b k)) q.2 (b m)) w₀ := by
  let D (i j k) : P × W → 𝕜 := fun r ↦ fderiv 𝕜 (fun z ↦ F i j (r.1, z)) r.2 (b k)
  have hmem {r : P × W} (hr : r ∈ V) : ∀ᶠ z in 𝓝 r.2, (r.1, z) ∈ V :=
    (hV.preimage (Continuous.prodMk_right r.1)).mem_nhds hr
  have hle : n ≤ n + 1 := le_add_of_nonneg_right zero_le_one
  have hD (i j k) {r} (hr : r ∈ V) : ContDiffAt 𝕜 (n + 1) (D i j k) r :=
    ((hF i j).contDiffAt (hV.mem_nhds hr)).fderiv_snd_apply le_rfl _
  have hd₁ (i j) {r : P × W} (hr : r ∈ V) :
      fderiv 𝕜 (fun z ↦ K r.1 z (b i) (b j)) r.2 = fderiv 𝕜 (fun z ↦ F i j (r.1, z)) r.2 := by
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [hmem hr] with z hz
    exact hK (r.1, z) hz i j
  have hd₂ (i j k) {r : P × W} (hr : r ∈ V) :
      fderiv 𝕜 (fun z ↦ fderiv 𝕜 (fun z' ↦ K r.1 z' (b i) (b j)) z (b k)) r.2 =
        fderiv 𝕜 (fun z ↦ D i j k (r.1, z)) r.2 := by
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [hmem hr] with z hz
    rw [hd₁ i j (r := (r.1, z)) hz]
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    refine (((hF i j).contDiffAt (hV.mem_nhds hw₀)).of_le
      (hle.trans (le_add_of_nonneg_right zero_le_one))).congr_of_eventuallyEq ?_
    filter_upwards [hV.mem_nhds hw₀] with r hr
    simp [LinearMap.toMatrix₂_apply, hK r hr]
  · refine ContDiffAt.congr_of_eventuallyEq (f := fun r k i j ↦ D i j k r) ?_
      (Filter.eventually_of_mem (hV.mem_nhds hw₀) fun r hr ↦ ?_)
    · exact contDiffAt_pi.2 fun k ↦ contDiffAt_pi.2 fun i ↦ contDiffAt_pi.2 fun j ↦
        (hD i j k hw₀).of_le hle
    · funext k i j
      simp only [D, hd₁ i j hr]
  · refine ContDiffAt.congr_of_eventuallyEq
      (f := fun r m k i j ↦ fderiv 𝕜 (fun z ↦ D i j k (r.1, z)) r.2 (b m)) ?_
      (Filter.eventually_of_mem (hV.mem_nhds hw₀) fun r hr ↦ ?_)
    · exact contDiffAt_pi.2 fun m ↦ contDiffAt_pi.2 fun k ↦ contDiffAt_pi.2 fun i ↦
        contDiffAt_pi.2 fun j ↦ (hD i j k hw₀).fderiv_snd_apply le_rfl (b m)
    · funext m k i j
      simp only [hd₂ i j k hr]

/-- A jointly `C²` family of bilinear forms has continuous coordinate two-jets in the
point variable on the open set where it agrees with its given basis coefficients. -/
theorem Module.Basis.continuousAt_jets_of_eqOn_contDiffOn {𝕜 P W ι : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup P] [NormedSpace 𝕜 P] [NormedAddCommGroup W]
    [NormedSpace 𝕜 W] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι 𝕜 W) (K : P → W → W →L[𝕜] W →L[𝕜] 𝕜) (F : ι → ι → P × W → 𝕜)
    {V : Set (P × W)} (hV : IsOpen V) {w₀ : P × W} (hw₀ : w₀ ∈ V)
    (hF : ∀ i j, ContDiffOn 𝕜 2 (F i j) V) (hK : ∀ r ∈ V, ∀ i j, K r.1 r.2 (b i) (b j) = F i j r) :
    ContinuousAt (fun q : P × W ↦ LinearMap.toMatrix₂ b b (K q.1 q.2).toBilinForm) w₀ ∧
    ContinuousAt (fun q : P × W ↦ fun k i j ↦
      fderiv 𝕜 (fun z ↦ K q.1 z (b i) (b j)) q.2 (b k)) w₀ ∧
    ContinuousAt (fun q : P × W ↦ fun m k i j ↦ fderiv 𝕜 (fun z ↦ fderiv 𝕜
      (fun z' ↦ K q.1 z' (b i) (b j)) z (b k)) q.2 (b m)) w₀ := by
  obtain ⟨h₀, h₁, h₂⟩ := b.contDiffAt_jets_of_eqOn_contDiffOn K F (n := 0) hV hw₀
    (by simpa [one_add_one_eq_two] using hF) hK
  exact ⟨continuousAt_pi.2 fun i ↦ continuousAt_pi.2 fun j ↦ (h₀ i j).continuousAt,
    h₁.continuousAt, h₂.continuousAt⟩
