/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LocallyConvex.Polar.Mackey

/-!
# Weak continuity, Mackey continuity and transposes

A linear map `u : E → G` between spaces in duality with `F` and `H` through pairings
`B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜` and `C : G →ₗ[𝕜] H →ₗ[𝕜] 𝕜` is continuous for the weak topologies
`σ(E, F)` and `σ(G, H)` exactly when it has an algebraic transpose: each functional
`x ↦ C (u x) h` is of the form `x ↦ B x y` (`LinearMap.continuous_weakTopology_iff`). Such a map is
then also continuous for the Mackey topologies `τ(E, F)` and `τ(G, H)`
(`LinearMap.continuous_mackeyTopology_of_continuous_weakTopology`): for each absolutely convex
`σ(H, G)`-compact set `K ⊆ H`, the set of `y : F` such that `x ↦ B x y` is `x ↦ C (u x) h` for some
`h ∈ K` is absolutely convex and `σ(F, E)`-compact, and its polar is the preimage under `u` of the
polar of `K`.

For topological modules `E` and `F` with their continuous duals, a linear map `u : E →ₗ[𝕜] F` is
continuous from `WeakSpace 𝕜 E` to `WeakSpace 𝕜 F` exactly when `f ∘ u` is continuous for every
continuous linear functional `f` on `F` (`LinearMap.continuous_weakSpace_iff`). A continuous linear
map is weakly continuous by Mathlib's `WeakSpace.map`. When `E` carries its Mackey topology
`τ(E, E′)` and `F` is locally convex, every such weakly continuous map is continuous
(`LinearMap.continuous_of_le_mackeyTopology`).

The transpose `f ↦ f ∘ u` of a continuous linear map is Mathlib's `ContinuousLinearMap.precomp`,
continuous on strong duals. It takes polars of images to preimages of polars
(`ContinuousLinearMap.polar_image`) and maps equicontinuous families of functionals to
equicontinuous families (`ContinuousLinearMap.equicontinuous_precomp_comp`). Its weak-star
continuity is `WeakDual.continuous_precomp`.

## Main statements

* `LinearMap.continuous_weakTopology_iff`: weak continuity is the existence of an algebraic
  transpose.
* `LinearMap.continuous_mackeyTopology_of_continuous_weakTopology`: a weakly continuous linear map
  is continuous for the Mackey topologies.
* `LinearMap.continuous_weakSpace_iff`: weak continuity between topological modules.
* `LinearMap.continuous_mackeyTopology_of_forall_continuous_comp`: a weakly continuous linear map
  is continuous for the Mackey topologies `τ(E, E′)` and `τ(F, F′)`.
* `LinearMap.continuous_of_le_mackeyTopology`: a weakly continuous linear map out of a space with
  its Mackey topology into a locally convex space is continuous.
* `ContinuousLinearMap.polar_image`: `(u '' s)° = (u′)⁻¹' s°`.
* `ContinuousLinearMap.equicontinuous_precomp_comp`: the transpose preserves equicontinuity.

## References

* H. H. Schaefer, M. P. Wolff, *Topological Vector Spaces*, 2nd ed., Springer, 1999, Ch. IV, §2
  and §7.
* N. Bourbaki, *Topological Vector Spaces*, Ch. IV, §1.
-/

public section

open Filter Set Topology
open scoped ComplexOrder

namespace LinearMap

section WeakTopology

variable {𝕜 E F G H : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [T0Space 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
  [AddCommGroup G] [Module 𝕜 G] [AddCommGroup H] [Module 𝕜 H]

/-- A linear map `u : E → G` is continuous for the weak topologies `σ(E, F)` and `σ(G, H)` of two
pairings if and only if it has an algebraic transpose: for every `h : H`, the functional
`x ↦ C (u x) h` on `E` is of the form `x ↦ B x y` for some `y : F`. -/
theorem continuous_weakTopology_iff {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜} {C : G →ₗ[𝕜] H →ₗ[𝕜] 𝕜}
    (u : E →ₗ[𝕜] G) :
    Continuous[weakTopology B, weakTopology C] u ↔ ∀ h, C.flip h ∘ₗ u ∈ B.flip.range := by
  let _ : TopologicalSpace E := weakTopology B
  let _ : TopologicalSpace G := weakTopology C
  have := isWeak_weakTopology B
  have := isWeak_weakTopology C
  rw [IsWeak.continuous_iff C]
  refine forall_congr' fun h ↦ ?_
  simpa [Function.comp_def] using (isCompatibleDual_iff_forall_continuous_iff
    (t := weakTopology B)).1 (IsWeak.isCompatibleDual B) (C.flip h ∘ₗ u)

end WeakTopology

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
  -- `φ` is the map `y ↦ (x ↦ B x y)`, which induces the weak topology `σ(F, E)`.
  have hφ : IsInducing φ := IsWeak.isInducing B.flip
  have hψ : Continuous ψ := continuous_pi fun x ↦ IsWeak.continuous_eval C.flip (u x)
  have hrange (h : H) : ∃ y, φ y = ψ h := by
    obtain ⟨y, hy⟩ := hu h
    exact ⟨y, funext fun x ↦ LinearMap.congr_fun hy x⟩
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
      have hyx : B x y = C (u x) h := by simpa [φ, ψ] using congr_fun hy x
      exact hyx ▸ hx y ⟨h, hh, hy.symm⟩
    · rintro hx y ⟨h, hh, hy⟩
      have hyx : B x y = C (u x) h := by simpa [φ, ψ] using (congr_fun hy x).symm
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

/-- A linear map `u : E → F` between topological modules is continuous from `WeakSpace 𝕜 E` to
`WeakSpace 𝕜 F` if and only if `f ∘ u` is continuous for every continuous linear functional `f` on
`F`. -/
theorem continuous_weakSpace_iff {𝕜 E F : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜]
    [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace E] [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F] (u : E →ₗ[𝕜] F) :
    Continuous (fun x : WeakSpace 𝕜 E ↦ toWeakSpace 𝕜 F (u ((toWeakSpace 𝕜 E).symm x))) ↔
      ∀ f : StrongDual 𝕜 F, Continuous (f ∘ u) := by
  refine ⟨fun hu f ↦ ?_, fun hu ↦ WeakSpace.continuous_of_continuous_eval fun f ↦ ?_⟩
  · have := IsWeak.continuous_eval (WeakSpace.pairing 𝕜 F) f
    simpa [Function.comp_def] using (this.comp hu).comp WeakSpace.continuous_toWeakSpace
  · simpa [← WeakSpace.pairing_apply_apply] using
      IsWeak.continuous_eval (WeakSpace.pairing 𝕜 E) ⟨f ∘ₗ u, hu f⟩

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
    (continuous_weakTopology_iff u).2 fun f ↦ ⟨⟨f ∘ₗ u, hu f⟩, rfl⟩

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

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- The polar of the image of a set under a continuous linear map `u` is the preimage of the polar
of the set under the transpose of `u`: `(u '' s)° = (u′)⁻¹' s°`. -/
theorem polar_image (u : E →L[𝕜] F) (s : Set E) :
    StrongDual.polar 𝕜 (u '' s) =
      (precomp 𝕜 u : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) ⁻¹' StrongDual.polar 𝕜 s := by
  ext f
  simp [StrongDual.polar, LinearMap.polar_mem_iff]

/-- The transpose of a continuous linear map `u` maps equicontinuous families of continuous linear
functionals to equicontinuous families. -/
theorem equicontinuous_precomp_comp {ι : Type*} (u : E →L[𝕜] F) {f : ι → StrongDual 𝕜 F}
    (hf : Equicontinuous ((↑) ∘ f)) :
    Equicontinuous ((↑) ∘ (precomp 𝕜 u : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) ∘ f) :=
  -- `precomp 𝕜 u (f i)` is `f i ∘ u`: pull the equicontinuity of `f` at `u x` back along `u`.
  fun x U hU ↦ (u.continuous.tendsto x).eventually (hf (u x) U hU)

end ContinuousLinearMap
