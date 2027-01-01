/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LocallyConvex.Polar.Mackey.Basic
public import TauCeti.Analysis.LocallyConvex.WeakContinuity

/-!
# Mackey continuity of weakly continuous linear maps

A linear map `u : E → G` between spaces in duality with `F` and `H` through pairings
`B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜` and `C : G →ₗ[𝕜] H →ₗ[𝕜] 𝕜` that is continuous for the weak topologies
`σ(E, F)` and `σ(G, H)`, that is, one with an algebraic transpose
(`LinearMap.continuous_weakTopology_iff`), is also continuous for the Mackey topologies `τ(E, F)`
and `τ(G, H)` (`LinearMap.continuous_mackeyTopology_of_continuous_weakTopology`): for each
absolutely convex `σ(H, G)`-compact set `K ⊆ H`, the set of `y : F` such that `x ↦ B x y` is
`x ↦ C (u x) h` for some `h ∈ K` is absolutely convex and `σ(F, E)`-compact, and its polar is the
preimage under `u` of the polar of `K`.

For topological modules `E` and `F` with their continuous duals, a linear map `u : E →ₗ[𝕜] F` such
that `f ∘ u` is continuous for every continuous linear functional `f` on `F` is therefore continuous
for the Mackey topologies `τ(E, E′)` and `τ(F, F′)`. When `E` carries its Mackey topology and `F` is
locally convex, every such weakly continuous map is continuous
(`LinearMap.continuous_of_le_mackeyTopology`).

The transpose `f ↦ f ∘ u` of a continuous linear map is Mathlib's `ContinuousLinearMap.precomp`;
its behaviour on polars and on equicontinuous families is in
`TauCeti.Analysis.LocallyConvex.Transpose`, and its weak-star continuity is
`WeakDual.continuous_precomp`.

## Main statements

* `LinearMap.continuous_mackeyTopology_of_continuous_weakTopology`: a weakly continuous linear map
  is continuous for the Mackey topologies.
* `LinearMap.continuous_mackeyTopology_of_forall_continuous_comp`: a weakly continuous linear map
  is continuous for the Mackey topologies `τ(E, E′)` and `τ(F, F′)`.
* `LinearMap.continuous_of_le_mackeyTopology`: a weakly continuous linear map out of a space with
  its Mackey topology into a locally convex space is continuous.

## References

* H. H. Schaefer, M. P. Wolff, *Topological Vector Spaces*, 2nd ed., Springer, 1999, Ch. IV, §2
  and §7.
* N. Bourbaki, *Topological Vector Spaces*, Ch. IV, §1.
-/

public section

open Filter Set Topology
open scoped ComplexOrder

namespace LinearMap

section Mackey

variable {𝕜 E F G H : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
  [AddCommGroup G] [Module 𝕜 G] [AddCommGroup H] [Module 𝕜 H]
  {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜} {C : G →ₗ[𝕜] H →ₗ[𝕜] 𝕜}

/-- If `u` has an algebraic transpose, then the preimage under `u` of the polar of a member `K` of
the Mackey family of `C` is the polar of a member of the Mackey family of `B`, namely of the set of
`y : F` such that `x ↦ B x y` is `x ↦ C (u x) h` for some `h ∈ K`. -/
private theorem exists_mem_mackeyFamily_flip_polar_eq_preimage {u : E →ₗ[𝕜] G}
    (hu : ∀ h, C.flip h ∘ₗ u ∈ B.flip.range) {K : Set H} (hK : K ∈ mackeyFamily C) :
    ∃ L ∈ mackeyFamily B, B.flip.polar L = u ⁻¹' C.flip.polar K := by
  let _ : TopologicalSpace F := weakTopology B.flip
  let _ : TopologicalSpace H := weakTopology C.flip
  have := isWeak_weakTopology B.flip
  have := isWeak_weakTopology C.flip
  -- `φ y` and `ψ h` are the functionals `x ↦ B x y` and `x ↦ C (u x) h`, as points of `E → 𝕜`.
  let φ : F →ₗ[𝕜] E → 𝕜 := LinearMap.pi fun x ↦ B x
  let ψ : H →ₗ[𝕜] E → 𝕜 := LinearMap.pi fun x ↦ C (u x)
  have hφ_apply : ⇑φ = fun y x ↦ B.flip y x := by ext; simp [φ]
  have hψ_apply : ⇑ψ = fun h x ↦ C.flip h (u x) := by ext; simp [ψ]
  -- `φ` is the map `y ↦ (x ↦ B x y)`, which induces the weak topology `σ(F, E)`.
  have hφ : IsInducing φ := hφ_apply ▸ IsWeak.isInducing B.flip
  have hψ : Continuous ψ :=
    hψ_apply ▸ continuous_pi fun x ↦ IsWeak.continuous_eval C.flip (u x)
  have hrange (h : H) : ∃ y, φ y = ψ h := by
    obtain ⟨y, hy⟩ := hu h
    exact ⟨y, by simp only [hφ_apply, hψ_apply, hy, comp_apply]⟩
  obtain ⟨⟨hKb, hKc⟩, hKK⟩ := mem_mackeyFamily_iff.1 hK
  refine ⟨φ ⁻¹' (ψ '' K), mem_mackeyFamily_iff.2 ⟨⟨(hKb.image ψ).mulActionHom_preimage
    φ.toMulActionHom, (hKc.linear_image ψ).linear_preimage φ⟩,
    hφ.isCompact_preimage' (hKK.image hψ) ?_⟩, ?_⟩
  · rintro _ ⟨h, -, rfl⟩
    exact hrange h
  · ext x
    simp only [polar_mem_iff, mem_preimage, mem_image, flip_apply]
    refine ⟨fun hx h hh ↦ ?_, ?_⟩
    · obtain ⟨y, hy⟩ := hrange h
      have hyx : B x y = C (u x) h := by simpa [hφ_apply, hψ_apply] using congr_fun hy x
      exact hyx ▸ hx y ⟨h, hh, hy.symm⟩
    · rintro hx y ⟨h, hh, hy⟩
      have hyx : B x y = C (u x) h := by simpa [hφ_apply, hψ_apply] using (congr_fun hy x).symm
      exact hyx ▸ hx h hh

/-- A linear map that is continuous for the weak topologies `σ(E, F)` and `σ(G, H)` is continuous
for the Mackey topologies `τ(E, F)` and `τ(G, H)`. -/
theorem continuous_mackeyTopology_of_continuous_weakTopology {u : E →ₗ[𝕜] G}
    (hu : Continuous[weakTopology B, weakTopology C] u) :
    Continuous[mackeyTopology B, mackeyTopology C] u := by
  let _ : TopologicalSpace E := mackeyTopology B
  let _ : TopologicalSpace G := mackeyTopology C
  have := isTopologicalAddGroup_mackeyTopology B
  have := isTopologicalAddGroup_mackeyTopology C
  refine continuous_of_continuousAt_zero u ?_
  rw [ContinuousAt, map_zero,
    (hasBasis_nhds_zero_mackeyTopology B).tendsto_iff (hasBasis_nhds_zero_mackeyTopology C)]
  intro K hK
  obtain ⟨L, hL, hLK⟩ :=
    exists_mem_mackeyFamily_flip_polar_eq_preimage ((continuous_weakTopology_iff u).1 hu) hK
  exact ⟨L, hL, fun x hx ↦ by rwa [hLK] at hx⟩

end Mackey

section TopologicalVectorSpace

variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- A linear map `u : E → F` such that `f ∘ u` is continuous for every continuous linear functional
`f` on `F`, that is, a weakly continuous linear map, is continuous for the Mackey topologies
`τ(E, E′)` and `τ(F, F′)`. -/
theorem continuous_mackeyTopology_of_forall_continuous_comp {u : E →ₗ[𝕜] F}
    (hu : ∀ f : StrongDual 𝕜 F, Continuous (f ∘ u)) :
    Continuous[mackeyTopology (topDualPairing 𝕜 E).flip, mackeyTopology (topDualPairing 𝕜 F).flip]
      u :=
  continuous_mackeyTopology_of_continuous_weakTopology <|
    (continuous_weakTopology_iff u).2 fun f ↦ ⟨⟨f ∘ₗ u, hu f⟩, by ext; simp⟩

/-- Let `E` carry a topology finer than its Mackey topology `τ(E, E′)`, in particular its Mackey
topology itself, and let `F` be locally convex. A linear map `u : E → F` such that `f ∘ u` is
continuous for every continuous linear functional `f` on `F`, that is, a weakly continuous linear
map, is continuous. -/
theorem continuous_of_le_mackeyTopology [PolynormableSpace 𝕜 F] {u : E →ₗ[𝕜] F}
    (hE : ‹TopologicalSpace E› ≤ mackeyTopology (topDualPairing 𝕜 E).flip)
    (hu : ∀ f : StrongDual 𝕜 F, Continuous (f ∘ u)) : Continuous u :=
  continuous_le_rng (mackeyTopology_topDualPairing_flip_le (𝕜 := 𝕜) (E := F))
    (continuous_le_dom hE (continuous_mackeyTopology_of_forall_continuous_comp hu))

end TopologicalVectorSpace

end LinearMap
