/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField
public import Mathlib.Geometry.Manifold.Algebra.SMul
import TauCeti.Geometry.Manifold.GroupAction.TransverseSlice
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# Sweeping a slice by a Lie group action

Let a Lie group `G` act smoothly on a manifold `M`, and let `s : S → M` be a smooth map, thought of
as a slice through `s z₀`. If the orbit directions `ξ_M(s z₀)` and the image of `ds` at `z₀` span
the tangent space, then the slice map `(g, z) ↦ g • s z` is a submersion at `(1, z₀)`. So it has a
local section through `s z₀`, and every point of `M` near `s z₀` lies in the orbit of a point `s z`
with `z` close to `z₀` (`TauCeti.eventually_exists_smul_slice_eq`).

The orbit directions and the image of `ds` may meet: `G` need not act locally freely. When they are
complementary and the action is locally free, the slice map is a local diffeomorphism, see
`TauCeti.Geometry.Manifold.GroupAction.TransverseSlice`.
-/

public section

open Function Manifold Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
  {S : Type*} [TopologicalSpace S] [ChartedSpace K S]

/-- **Sweeping a slice by the action.** Let `s : S → M` be `C^n`, `n ≥ 1`, on an open set `U`
containing `z₀`, and suppose that the orbit directions `ξ_M(s z₀)`, `ξ ∈ 𝔤`, and the image of the
differential of `s` at `z₀` span the tangent space of `M`. Then every point near `s z₀` is `g • s z`
for some `g ∈ G` and some `z` in any prescribed neighbourhood `N` of `z₀`. -/
theorem eventually_exists_smul_slice_eq {n : ℕ∞ω} (hn : 1 ≤ n) [IsManifold I n G]
    [IsManifold I' n M] [IsManifold J n S] [ContMDiffSMul I I' n G M] {s : S → M} {z₀ : S}
    {U : Set S} (hs : ContMDiffOn J I' n s U) (hU : IsOpen U) (hz₀ : z₀ ∈ U)
    (hspan : ∀ w : TangentSpace I' (s z₀), ∃ (ξ : GroupLieAlgebra I G) (v : TangentSpace J z₀),
      fundamentalVectorField I' ξ (s z₀) + mfderiv J I' s z₀ v = w)
    {N : Set S} (hN : N ∈ 𝓝 z₀) :
    ∀ᶠ y in 𝓝 (s z₀), ∃ g : G, ∃ z ∈ N, g • s z = y := by
  have : ContMDiffSMul I I' 1 G M := ContMDiffSMul.of_le (M := M) (m := n) hn
  have hsl : ContMDiffOn (I.prod J) I' n (fun p : G × S ↦ p.1 • s p.2) (univ ×ˢ U) :=
    (ContMDiffSMul.contMDiff_smul (I := I) (I' := I') (n := n) (G := G) (M := M)).comp_contMDiffOn
      (contMDiffOn_fst.prodMk (hs.comp (contMDiffOn_snd (s := univ ×ˢ U)) fun _ hp ↦ hp.2))
  have hsurj : Surjective (mfderiv (I.prod J) I' (fun p : G × S ↦ p.1 • s p.2) (1, z₀)) := by
    intro w
    have hd : MDifferentiableAt J I' s z₀ :=
      (hs.contMDiffAt (hU.mem_nhds hz₀)).mdifferentiableAt (one_pos.trans_le hn).ne'
    obtain ⟨ξ, v, h⟩ := hspan w
    exact ⟨(ξ, v), (mfderiv_smul_slice_apply hd ξ v).trans h⟩
  obtain ⟨V, hV, hxV, sec, hsec1, hseccont, hsec⟩ :=
    (hsl.isSubmersionAtOfComplement_of_surjective_mfderiv (isOpen_univ.prod hU)
      ⟨mem_univ _, hz₀⟩ hn hsurj).exists_contMDiffOn_section
  simp only [one_smul] at hxV hsec1
  -- The section is continuous at `s z₀`, with value `(1, z₀)` there.
  have hsnd : Filter.Tendsto (fun y ↦ (sec y).2) (𝓝 (s z₀)) (𝓝 z₀) :=
    (continuous_snd.tendsto ((1 : G), z₀)).comp
      (hsec1 ▸ (hseccont.continuousOn.continuousAt (hV.mem_nhds hxV)).tendsto)
  filter_upwards [hV.mem_nhds hxV, hsnd.eventually hN] with y hyV hyN
  exact ⟨(sec y).1, (sec y).2, hyN, hsec y hyV⟩

end TauCeti
