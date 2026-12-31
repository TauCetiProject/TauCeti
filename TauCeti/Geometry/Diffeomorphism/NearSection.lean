/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Inversion
public import TauCeti.Geometry.Diffeomorphism.Open

/-!
# Maps near a section are reparametrized sections

Let `p : P → B` be a `C^n` map, `1 ≤ n`, whose target is a compact boundaryless manifold, and let
`σ₀ : B → P` be a `C^n` section of `p`. If `g : B → P` is close to `σ₀` in the weak Whitney
topology, then `p ∘ g` is close to `p ∘ σ₀ = id`, so it is a diffeomorphism `φ` of `B`
(`Diffeomorph.isOpen_range_toContMDiffMap`), and `σ = g ∘ φ⁻¹` is a section of `p` with
`g = σ ∘ φ`. Since composition and inversion are continuous for the weak Whitney topologies, `σ`
is as close to `σ₀` as desired (`ContMDiffMap.eventually_exists_diffeomorph_comp_eq`).

For the projection of a tubular neighbourhood of a compact submanifold, this is the statement that
the submanifolds near a given one are the graphs of the small sections of its normal bundle.

## References

* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 2, §1.
-/

public section

open Filter Topology
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney TauCeti.DiffeomorphWeakWhitney

namespace ContMDiffMap

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace H B] [CompactSpace B] [T2Space B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {P : Type*} [TopologicalSpace P] [ChartedSpace G P]
  {n : ℕ∞ω} [IsManifold I n B] [IsManifold J n P]

/-- **Maps near a section are reparametrized sections.** Let `p : P → B` be a `C^n` map to a compact
boundaryless manifold, `1 ≤ n`, let `σ₀` be a `C^n` section of `p`, and let `U` be a neighbourhood
of `σ₀` in the weak Whitney topology. Every `C^n` map `g : B → P` close enough to `σ₀` has the form
`g = σ ∘ φ`, for a `C^n` diffeomorphism `φ` of `B` and a `C^n` section `σ ∈ U` of `p`. -/
theorem eventually_exists_diffeomorph_comp_eq (hn : 1 ≤ n) (p : C^n⟮J, P; I, B⟯)
    {σ₀ : C^n⟮I, B; J, P⟯} (h₀ : ∀ b, p (σ₀ b) = b) {U : Set C^n⟮I, B; J, P⟯} (hU : U ∈ 𝓝 σ₀) :
    ∀ᶠ g : C^n⟮I, B; J, P⟯ in 𝓝 σ₀, ∃ φ : B ≃ₘ^n⟮I, I⟯ B, ∃ σ ∈ U,
      (∀ b, p (σ b) = b) ∧ ∀ b, g b = σ (φ b) := by
  have : ProperSpace E := FiniteDimensional.proper_rclike 𝕜 E
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have hid : p.comp σ₀ = (Diffeomorph.refl I B n).toContMDiffMap :=
    ContMDiffMap.ext fun b ↦ by simp [h₀, ContMDiffMap.id]
  have hp : ContinuousAt (fun g : C^n⟮I, B; J, P⟯ ↦ p.comp g) σ₀ :=
    (continuous_postcomp_manifoldWeakWhitney p).continuousAt
  have hO := (Diffeomorph.isOpen_range_toContMDiffMap (I := I) (J := I) (M := B) (N := B) hn)
  have hmem : p.comp σ₀ ∈ Set.range
      (Diffeomorph.toContMDiffMap : (B ≃ₘ^n⟮I, I⟯ B) → C^n⟮I, B; I, B⟯) := ⟨_, hid.symm⟩
  -- The inverse of `p ∘ g` depends continuously on `g`.
  have hq : ContinuousAt (fun g : C^n⟮I, B; J, P⟯ ↦ (p.comp g).toDiffeomorph) σ₀ :=
    ((continuousOn_toDiffeomorph).continuousAt (hO.mem_nhds hmem)).comp hp
  have hs : ContinuousAt (fun g : C^n⟮I, B; J, P⟯ ↦
      (p.comp g).toDiffeomorph.symm.toContMDiffMap) σ₀ :=
    (Diffeomorph.continuous_toContMDiffMap.comp Diffeomorph.continuous_symm).continuousAt.comp hq
  have hc : ContinuousAt (fun g : C^n⟮I, B; J, P⟯ ↦
      g.comp (p.comp g).toDiffeomorph.symm.toContMDiffMap) σ₀ :=
    continuous_comp_manifoldWeakWhitney.continuousAt.comp (continuousAt_id.prodMk hs)
  have hval : σ₀.comp (p.comp σ₀).toDiffeomorph.symm.toContMDiffMap = σ₀ := by
    rw [hid, Diffeomorph.toDiffeomorph_toContMDiffMap]
    exact ContMDiffMap.ext fun _ ↦ rfl
  filter_upwards [hp.preimage_mem_nhds (hO.mem_nhds hmem),
    hc.preimage_mem_nhds (by rw [hval]; exact hU)] with g hg hgU
  have hφ (b : B) : (p.comp g).toDiffeomorph b = p (g b) := toDiffeomorph_apply hg b
  refine ⟨(p.comp g).toDiffeomorph, _, hgU, fun b ↦ ?_, fun b ↦ ?_⟩
  · simp [← hφ]
  · simp

end ContMDiffMap
