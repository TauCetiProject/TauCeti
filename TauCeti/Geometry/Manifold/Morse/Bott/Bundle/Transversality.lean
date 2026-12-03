/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.PseudoGradient.Prod
public import TauCeti.Geometry.Manifold.Morse.Bott.Transversality
public import TauCeti.Geometry.Manifold.Morse.Stable.Transversality
public import TauCeti.Geometry.Manifold.RegularValue
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.Geometry.Manifold.Flow.Related
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Flow
import TauCeti.Geometry.Manifold.Morse.Submersion
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Transversality of a pseudo-gradient lifted along a submersion

Let `π : Z → B` be a `C²` submersion between compact boundaryless manifolds, `f` a function on
`B` with a pseudo-gradient `X` adapted to it in the Morse–Bott sense, and `Y` a pseudo-gradient on
`Z` adapted in the Morse–Bott sense to the pullback `f ∘ π` and related to `X` by `π`:
`dπ (Y z) = X (π z)` for every `z`. A horizontal lift of `X` for an Ehresmann connection on `π` is
related to `X` in this way. For the trivial bundle `B × N → B` the field `(X, 0)` is such a lift,
adapted to `f ∘ Prod.fst` (`TauCeti.IsBottAdaptedPseudoGradient.comp_fst`).

The trajectories of `Y` lie over those of `X`: `π` carries the flow of `Y` to the flow of `X`
(`TauCeti.IsBottAdaptedPseudoGradient.apply_flow`), and therefore the forward and backward endpoint
maps of `Y` to those of `X` (`TauCeti.IsBottAdaptedPseudoGradient.apply_stableEndpoint`). So for a
set `S` of critical points of `f`, the stable and unstable manifolds of `π⁻¹ S` for `Y` are the
preimages of those of `S` for `X`
(`TauCeti.IsBottAdaptedPseudoGradient.biUnion_stableSet_preimage`). Their tangent spaces are the
preimages under `dπ` of the tangent spaces downstairs
(`TauCeti.IsBottAdaptedPseudoGradient.span_mtangentConeAt_biUnion_stableSet_preimage`): the
derivative of `π` maps the first into the second, and the dimensions agree, because the Morse
index of `f ∘ π` along a critical fibre is the Morse index of `f` at its base point
(`TauCeti.IsRegularPoint.manifoldMorseIndex_comp`) and the kernel of `dπ` has the dimension of the
fibre.

Since `dπ` is onto, the preimages of two subspaces span the tangent space of `Z` exactly when the
subspaces span the tangent space of `B`. So `W^u(π⁻¹ C)` and `W^s(π⁻¹ D)` meet transversally at `z`
exactly when `W^u(C)` and `W^s(D)` meet transversally at `π z`
(`TauCeti.IsBottAdaptedPseudoGradient.span_mtangentConeAt_preimage_sup_eq_top_iff`). For a
Morse–Smale pseudo-gradient `X` of a Morse function `f`, the lifted field `Y` therefore satisfies
the transversality hypothesis of Morse–Bott homology between any two critical fibres
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.span_mtangentConeAt_preimage_sup_eq_top`), and the
space of parametrized trajectories from the fibre over `a` to the fibre over `b`, which is the
preimage of the space of base trajectories from `a` to `b`, is an embedded submanifold of `Z` of
dimension `dim Z - dim B + ind a - ind b`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_isManifold_isSmoothEmbedding_preimage`).
In particular `(X, 0)` is transverse between the critical fibres `{a} × N` and `{b} × N` of
`B × N` (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.span_mtangentConeAt_comp_fst_sup_eq_top`).

## Main results

In the namespace `TauCeti.IsBottAdaptedPseudoGradient`:

* `apply_flow`, `apply_stableEndpoint`, `apply_unstableEndpoint`: `π` intertwines the flows and the
  endpoint maps.
* `biUnion_stableSet_preimage`, `biUnion_unstableSet_preimage`: the stable and unstable manifolds
  of the preimage of a set of critical points are the preimages of its stable and unstable
  manifolds.
* `span_mtangentConeAt_biUnion_stableSet_preimage`,
  `span_mtangentConeAt_biUnion_unstableSet_preimage`: their tangent spaces are the preimages of the
  tangent spaces under `dπ`.
* `span_mtangentConeAt_preimage_sup_eq_top_iff`: transversality upstairs at `z` is equivalent to
  transversality downstairs at `π z`.

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `biUnion_unstableSet_inter_biUnion_stableSet_preimage_singleton`: the trajectories of the lift
  between the fibres over `a` and `b` are the preimage of the trajectories from `a` to `b`.
* `IsMorseSmale.span_mtangentConeAt_preimage_sup_eq_top`: the lift of a Morse–Smale
  pseudo-gradient is transverse between any two critical fibres.
* `IsMorseSmale.exists_isManifold_isSmoothEmbedding_preimage`: its spaces of parametrized
  trajectories between critical fibres are embedded submanifolds of dimension
  `dim Z - dim B + ind a - ind b`.
* `IsMorseSmale.span_mtangentConeAt_comp_fst_sup_eq_top`: the case of the trivial bundle
  `B × N → B` and the field `(X, 0)`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.4 (the Morse–Bott function pulled back from the base of a
  fibre bundle, with a horizontally lifted gradient).
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {B : Type*} [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ, E) ∞ B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ, F) ∞ Z]
  {f : B → ℝ} {X : (x : B) → TangentSpace 𝓘(ℝ, E) x} {Y : (z : Z) → TangentSpace 𝓘(ℝ, F) z}
  {π : Z → B} {C D S : Set B} {c d : ℝ} {z : Z}

omit [IsManifold 𝓘(ℝ, E) ∞ B] [IsManifold 𝓘(ℝ, F) ∞ Z] in
/-- If a set `A` of `Z` is the preimage of a set `A'` of `B`, then `dπ` maps the tangent space of
`A` at `z` into the tangent space of `A'` at `π z`; when the dimensions are right, the first is the
preimage of the second. -/
private theorem span_mtangentConeAt_eq_comap (hπ : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) π z)
    (hreg : IsRegularPoint 𝓘(ℝ, F) 𝓘(ℝ, E) π z) {A : Set Z} {A' : Set B} (hA : A = π ⁻¹' A')
    (hdim : Module.finrank ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, F) A z)) + Module.finrank ℝ E =
      Module.finrank ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A' (π z))) +
        Module.finrank ℝ F) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, F) A z) =
      (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A' (π z))).comap
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π z).toLinearMap := by
  -- The derivative of `π` at `z`, with the tangent spaces read as their model spaces.
  let g : F →ₗ[ℝ] E := (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π z).toLinearMap
  have hsurj : Surjective g := isRegularPoint_iff.1 hreg
  have key : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, F) A z) =
      (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A' (π z))).comap g := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 fun v hv ↦ ?_) ?_
    · -- `dπ` maps the tangent cone of `A` into the tangent cone of `π '' A ⊆ A'`.
      have hv' := hπ.hasMFDerivAt.hasMFDerivWithinAt.mapsTo_mtangentConeAt hv
      exact Submodule.subset_span (mtangentConeAt_mono (hA ▸ image_preimage_subset π A') _ hv')
    · -- The kernel of `dπ` has dimension `dim Z - dim B`.
      have hker := g.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.2 hsurj, finrank_top] at hker
      rw [LinearMap.finrank_comap_of_surjective hsurj]
      omega
  exact key

namespace IsBottAdaptedPseudoGradient

/-! ### Critical points along a submersion -/

section Submersion

variable (hX : IsBottAdaptedPseudoGradient f X) (hπ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) 2 π)
  (hreg : ∀ z, IsRegularPoint 𝓘(ℝ, F) 𝓘(ℝ, E) π z)
include hX hπ hreg

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, F) ∞ Z] in
/-- The preimage of a piece of the critical set of `f` is a piece of the critical set of `f ∘ π`:
near each of its points, every critical point of `f ∘ π` lies over a critical point of `f` near a
point of `S`, hence over `S`. -/
private theorem eventually_mem_preimage
    (hSo : ∀ p ∈ S, ∀ᶠ q in 𝓝 p, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0 → q ∈ S) :
    ∀ p ∈ π ⁻¹' S, ∀ᶠ q in 𝓝 p, mfderiv 𝓘(ℝ, F) 𝓘(ℝ) (f ∘ π) q = 0 → q ∈ π ⁻¹' S :=
  fun p hp ↦ ((hπ.continuous.tendsto p).eventually (hSo _ hp)).mono fun q hq h0 ↦ hq <|
    mem_criticalPoints_iff_mfderiv_eq_zero.1 <| ((hreg q).mem_criticalPoints_comp_iff
      ((hπ q).mdifferentiableAt two_ne_zero) (hX.mdifferentiable (π q))).1
        (mem_criticalPoints_iff_mfderiv_eq_zero.2 h0)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, F) ∞ Z] in
/-- At a critical point `p` of `f ∘ π`, the point `π p` is critical for `f`, and the Morse indices
of `f ∘ π` at `p` and of `f` at `π p` agree, as do those of their negatives. -/
private theorem manifoldMorseIndex_comp_of_mfderiv_eq_zero {p : Z}
    (hp : mfderiv 𝓘(ℝ, F) 𝓘(ℝ) (f ∘ π) p = 0) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f (π p) = 0 ∧
      manifoldMorseIndex 𝓘(ℝ, F) (f ∘ π) p = manifoldMorseIndex 𝓘(ℝ, E) f (π p) ∧
      manifoldMorseIndex 𝓘(ℝ, F) (-(f ∘ π)) p = manifoldMorseIndex 𝓘(ℝ, E) (-f) (π p) := by
  have hcrit : π p ∈ criticalPoints 𝓘(ℝ, E) f := ((hreg p).mem_criticalPoints_comp_iff
    ((hπ p).mdifferentiableAt two_ne_zero) (hX.mdifferentiable (π p))).1
      (mem_criticalPoints_iff_mfderiv_eq_zero.2 hp)
  -- `f` is smooth near the critical point `π p`, where it has a Morse–Bott normal form.
  obtain ⟨φ, -⟩ := hX.exists_morseBottChart (π p) (mem_criticalPoints_iff_mfderiv_eq_zero.1 hcrit)
  have hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f (π p) := (φ.contMDiffAt φ.mem_source).of_le (by simp)
  have hcrit' : π p ∈ criticalPoints 𝓘(ℝ, E) (-f) := mem_criticalPoints_iff_mfderiv_eq_zero.2
    (mfderiv_neg_eq_zero_iff.2 (mem_criticalPoints_iff_mfderiv_eq_zero.1 hcrit))
  exact ⟨mem_criticalPoints_iff_mfderiv_eq_zero.1 hcrit,
    (hreg p).manifoldMorseIndex_comp hf (hπ p) hcrit,
    (hreg p).manifoldMorseIndex_comp (f := -f) hf.neg (hπ p) hcrit'⟩

end Submersion

/-! ### Flows, endpoints and stable manifolds -/

variable [CompactSpace B] [T2Space B] [CompactSpace Z] [T2Space Z]

section Flow

variable (hX : IsBottAdaptedPseudoGradient f X) (hY : IsBottAdaptedPseudoGradient (f ∘ π) Y)
  (hπ : MDifferentiable 𝓘(ℝ, F) 𝓘(ℝ, E) π)
  (hYX : ∀ z, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π z (Y z) = X (π z))
include hX hY hπ hYX

/-- **The lifted flow lies over the base flow.** If `dπ` carries `Y` to `X`, then `π` carries the
flow of `Y` to the flow of `X`. -/
theorem apply_flow (t : ℝ) (z : Z) : π (hY.flow t z) = hX.flow t (π z) := by
  rw [hY.flow_apply, hX.flow_apply, ← flowOf_apply, ← flowOf_apply]
  exact hπ.apply_flowOf (hX.contMDiff.of_le (by simp)) hYX
    (hY.isCompleteVectorField.mem_flowDomain t z)

/-- **The forward endpoint of a lifted trajectory lies over the forward endpoint of its
projection.** -/
theorem apply_stableEndpoint (z : Z) : π (hY.stableEndpoint z) = hX.stableEndpoint (π z) := by
  refine tendsto_nhds_unique ?_ (hX.tendsto_flow_stableEndpoint (π z))
  refine ((hπ.continuous.tendsto _).comp (hY.tendsto_flow_stableEndpoint z)).congr fun t ↦ ?_
  rw [comp_apply, hX.apply_flow hY hπ hYX]

/-- **The backward endpoint of a lifted trajectory lies over the backward endpoint of its
projection.** -/
theorem apply_unstableEndpoint (z : Z) :
    π (hY.unstableEndpoint z) = hX.unstableEndpoint (π z) := by
  refine tendsto_nhds_unique ?_ (hX.tendsto_flow_unstableEndpoint (π z))
  refine ((hπ.continuous.tendsto _).comp (hY.tendsto_flow_unstableEndpoint z)).congr fun t ↦ ?_
  rw [comp_apply, hX.apply_flow hY hπ hYX]

/-- **The stable manifold of a preimage is the preimage of the stable manifold.** For a set `S` of
points of `B`, the points of `Z` whose trajectory converges forward to a point of `π⁻¹ S` are those
lying over the stable manifold of `S`. -/
theorem biUnion_stableSet_preimage (S : Set B) :
    ⋃ p ∈ π ⁻¹' S, hY.flow.stableSet p = π ⁻¹' ⋃ q ∈ S, hX.flow.stableSet q := by
  ext z
  rw [mem_preimage, hY.mem_biUnion_stableSet_iff, hX.mem_biUnion_stableSet_iff, mem_preimage,
    hX.apply_stableEndpoint hY hπ hYX]

/-- **The unstable manifold of a preimage is the preimage of the unstable manifold.** -/
theorem biUnion_unstableSet_preimage (S : Set B) :
    ⋃ p ∈ π ⁻¹' S, hY.flow.unstableSet p = π ⁻¹' ⋃ q ∈ S, hX.flow.unstableSet q := by
  ext z
  rw [mem_preimage, hY.mem_biUnion_unstableSet_iff, hX.mem_biUnion_unstableSet_iff, mem_preimage,
    hX.apply_unstableEndpoint hY hπ hYX]

end Flow

/-! ### Tangent spaces and transversality -/

variable (hX : IsBottAdaptedPseudoGradient f X) (hY : IsBottAdaptedPseudoGradient (f ∘ π) Y)
  (hπ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) 2 π)
  (hYX : ∀ z, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π z (Y z) = X (π z))
  (hreg : ∀ z, IsRegularPoint 𝓘(ℝ, F) 𝓘(ℝ, E) π z)
include hX hY hπ hYX hreg

/-- **The tangent space of the stable manifold of a preimage.** Let `S` be a piece of the critical
set of `f`, on one level and containing every critical point near each of its points. At a point
`z` of the stable manifold of `π⁻¹ S` for `Y`, its tangent space is the preimage under `dπ` of the
tangent space at `π z` of the stable manifold of `S` for `X`. -/
theorem span_mtangentConeAt_biUnion_stableSet_preimage (hS : ∀ p ∈ S, f p = c)
    (hSo : ∀ p ∈ S, ∀ᶠ q in 𝓝 p, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0 → q ∈ S)
    (hz : z ∈ ⋃ p ∈ π ⁻¹' S, hY.flow.stableSet p) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, F) (⋃ p ∈ π ⁻¹' S, hY.flow.stableSet p) z) =
      (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ q ∈ S, hX.flow.stableSet q) (π z))).comap
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π z).toLinearMap := by
  obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 hz
  obtain ⟨-, hind, -⟩ :=
    hX.manifoldMorseIndex_comp_of_mfderiv_eq_zero hπ hreg (hY.mfderiv_eq_zero_of_mem_stableSet hzp)
  -- The trajectory of `π z` converges forward to `π p`.
  have hπz : π z ∈ hX.flow.stableSet (π p) := by
    rw [← hX.stableEndpoint_eq_iff_mem_stableSet,
      ← hX.apply_stableEndpoint hY (hπ.mdifferentiable two_ne_zero) hYX,
      hY.stableEndpoint_eq_iff_mem_stableSet.2 hzp]
  have hup := hY.finrank_span_mtangentConeAt_biUnion_stableSet_add_manifoldMorseIndex
    (fun p hp ↦ hS _ hp) (hX.eventually_mem_preimage hπ hreg hSo) hp hzp
  have hdown :=
    hX.finrank_span_mtangentConeAt_biUnion_stableSet_add_manifoldMorseIndex hS hSo hp hπz
  exact span_mtangentConeAt_eq_comap ((hπ z).mdifferentiableAt two_ne_zero) (hreg z)
    (hX.biUnion_stableSet_preimage hY (hπ.mdifferentiable two_ne_zero) hYX S) (by omega)

/-- **The tangent space of the unstable manifold of a preimage.** Let `S` be a piece of the
critical set of `f`, on one level and containing every critical point near each of its points. At a
point `z` of the unstable manifold of `π⁻¹ S` for `Y`, its tangent space is the preimage under `dπ`
of the tangent space at `π z` of the unstable manifold of `S` for `X`. -/
theorem span_mtangentConeAt_biUnion_unstableSet_preimage (hS : ∀ p ∈ S, f p = c)
    (hSo : ∀ p ∈ S, ∀ᶠ q in 𝓝 p, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0 → q ∈ S)
    (hz : z ∈ ⋃ p ∈ π ⁻¹' S, hY.flow.unstableSet p) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, F) (⋃ p ∈ π ⁻¹' S, hY.flow.unstableSet p) z) =
      (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ q ∈ S, hX.flow.unstableSet q) (π z))).comap
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π z).toLinearMap := by
  obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 hz
  obtain ⟨-, -, hind⟩ := hX.manifoldMorseIndex_comp_of_mfderiv_eq_zero hπ hreg
    (hY.mfderiv_eq_zero_of_mem_unstableSet hzp)
  -- The trajectory of `π z` converges backward to `π p`.
  have hπz : π z ∈ hX.flow.unstableSet (π p) := by
    rw [← hX.unstableEndpoint_eq_iff_mem_unstableSet,
      ← hX.apply_unstableEndpoint hY (hπ.mdifferentiable two_ne_zero) hYX,
      hY.unstableEndpoint_eq_iff_mem_unstableSet.2 hzp]
  have hup := hY.finrank_span_mtangentConeAt_biUnion_unstableSet_add_manifoldMorseIndex_neg
    (fun p hp ↦ hS _ hp) (hX.eventually_mem_preimage hπ hreg hSo) hp hzp
  have hdown :=
    hX.finrank_span_mtangentConeAt_biUnion_unstableSet_add_manifoldMorseIndex_neg hS hSo hp hπz
  exact span_mtangentConeAt_eq_comap ((hπ z).mdifferentiableAt two_ne_zero) (hreg z)
    (hX.biUnion_unstableSet_preimage hY (hπ.mdifferentiable two_ne_zero) hYX S) (by omega)

/-- **Transversality lifts and descends along the submersion.** Let `C` and `D` be pieces of the
critical set of `f`, each on one level and containing every critical point near each of its points.
At a point `z` on a trajectory of `Y` from `π⁻¹ C` to `π⁻¹ D`, the unstable manifold of `π⁻¹ C` and
the stable manifold of `π⁻¹ D` meet transversally exactly when the unstable manifold of `C` and the
stable manifold of `D` meet transversally at `π z`. -/
theorem span_mtangentConeAt_preimage_sup_eq_top_iff (hC : ∀ p ∈ C, f p = c)
    (hCo : ∀ p ∈ C, ∀ᶠ q in 𝓝 p, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0 → q ∈ C)
    (hD : ∀ q ∈ D, f q = d)
    (hDo : ∀ q ∈ D, ∀ᶠ r in 𝓝 q, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f r = 0 → r ∈ D)
    (hz : z ∈ (⋃ p ∈ π ⁻¹' C, hY.flow.unstableSet p) ∩ ⋃ q ∈ π ⁻¹' D, hY.flow.stableSet q) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, F) (⋃ p ∈ π ⁻¹' C, hY.flow.unstableSet p) z) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, F) (⋃ q ∈ π ⁻¹' D, hY.flow.stableSet q) z) = ⊤ ↔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ p ∈ C, hX.flow.unstableSet p) (π z)) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (⋃ q ∈ D, hX.flow.stableSet q) (π z)) = ⊤ := by
  -- The derivative of `π` at `z`, with the tangent spaces read as their model spaces.
  let g : F →ₗ[ℝ] E := (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π z).toLinearMap
  have hsurj : Surjective g := isRegularPoint_iff.1 (hreg z)
  -- Since `dπ` is onto, two preimages under it span exactly when the two subspaces span.
  have key (U V : Submodule ℝ E) : U.comap g ⊔ V.comap g = ⊤ ↔ U ⊔ V = ⊤ := by
    rw [← Submodule.comap_sup_of_surjective hsurj, ← Submodule.comap_top g,
      (Submodule.comap_injective_of_surjective hsurj).eq_iff]
  rw [hX.span_mtangentConeAt_biUnion_unstableSet_preimage hY hπ hYX hreg hC hCo hz.1,
    hX.span_mtangentConeAt_biUnion_stableSet_preimage hY hπ hYX hreg hD hDo hz.2]
  exact key _ _

end IsBottAdaptedPseudoGradient

namespace IsAdaptedPseudoGradient

variable [CompactSpace B] [T2Space B] [CompactSpace Z] [T2Space Z]

/-- **Trajectories between critical fibres lie over trajectories between critical points.** For a
pseudo-gradient `X` adapted to `f` and a lift `Y` adapted to `f ∘ π` in the Morse–Bott sense, the
trajectories of `Y` from the fibre over `a` to the fibre over `b` are the points of `Z` lying over
the trajectories of `X` from `a` to `b`. -/
theorem biUnion_unstableSet_inter_biUnion_stableSet_preimage_singleton
    (hX : IsAdaptedPseudoGradient f X) (hY : IsBottAdaptedPseudoGradient (f ∘ π) Y)
    (hπ : MDifferentiable 𝓘(ℝ, F) 𝓘(ℝ, E) π)
    (hYX : ∀ z, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π z (Y z) = X (π z)) (a b : B) :
    (⋃ p ∈ π ⁻¹' {a}, hY.flow.unstableSet p) ∩ ⋃ q ∈ π ⁻¹' {b}, hY.flow.stableSet q =
      π ⁻¹' (hX.flow.unstableSet a ∩ hX.flow.stableSet b) := by
  rw [hX.isBottAdaptedPseudoGradient.biUnion_unstableSet_preimage hY hπ hYX,
    hX.isBottAdaptedPseudoGradient.biUnion_stableSet_preimage hY hπ hYX, ← preimage_inter]
  simp only [biUnion_singleton, hX.isBottAdaptedPseudoGradient_flow]

namespace IsMorseSmale

omit [FiniteDimensional ℝ E] [CompactSpace B] [T2Space B] in
/-- A critical point of a Morse function is a piece of its critical set. -/
private theorem eventually_mem_singleton (hf : IsMorse 𝓘(ℝ, E) f) (a : B) :
    ∀ p ∈ ({a} : Set B), ∀ᶠ q in 𝓝 p, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0 → q ∈ ({a} : Set B) := by
  rintro p rfl
  exact (hf.eventually_eq_of_mem_criticalPoints p).mono fun q hq h0 ↦
    hq (mem_criticalPoints_iff_mfderiv_eq_zero.2 h0)

variable {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  (hY : IsBottAdaptedPseudoGradient (f ∘ π) Y) (hπ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) 2 π)
  (hreg : ∀ z, IsRegularPoint 𝓘(ℝ, F) 𝓘(ℝ, E) π z)
  (hYX : ∀ z, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π z (Y z) = X (π z))
include h hf hY hπ hreg hYX

/-- **The lift of a Morse–Smale pseudo-gradient is transverse.** If `X` is a Morse–Smale
pseudo-gradient of a Morse function `f` on `B`, and `Y` a lift of `X` along the submersion `π`
adapted to `f ∘ π` in the Morse–Bott sense, then for all critical points `a` and `b` of `f` the
unstable manifold of the fibre over `a` and the stable manifold of the fibre over `b` meet
transversally at each of their common points. -/
theorem span_mtangentConeAt_preimage_sup_eq_top {a b : B}
    (hz : z ∈ (⋃ p ∈ π ⁻¹' {a}, hY.flow.unstableSet p) ∩ ⋃ q ∈ π ⁻¹' {b}, hY.flow.stableSet q) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, F) (⋃ p ∈ π ⁻¹' {a}, hY.flow.unstableSet p) z) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, F) (⋃ q ∈ π ⁻¹' {b}, hY.flow.stableSet q) z) = ⊤ := by
  have hπz : π z ∈ hX.flow.unstableSet a ∩ hX.flow.stableSet b := by
    rwa [← mem_preimage, ← hX.biUnion_unstableSet_inter_biUnion_stableSet_preimage_singleton hY
      (hπ.mdifferentiable two_ne_zero) hYX a b]
  rw [hX.isBottAdaptedPseudoGradient.span_mtangentConeAt_preimage_sup_eq_top_iff hY hπ hYX hreg
    (c := f a) (d := f b) (fun _ hp ↦ by rw [mem_singleton_iff.1 hp])
    (eventually_mem_singleton hf a) (fun _ hq ↦ by rw [mem_singleton_iff.1 hq])
    (eventually_mem_singleton hf b) hz]
  simp only [biUnion_singleton, hX.isBottAdaptedPseudoGradient_flow]
  exact h.span_mtangentConeAt_sup_eq_top hπz

/-- **Trajectory spaces between critical fibres are manifolds.** If `X` is a Morse–Smale
pseudo-gradient of a Morse function `f` on `B`, and `Y` a lift of `X` along the submersion `π`
adapted to `f ∘ π` in the Morse–Bott sense, then for critical points `a` and `b` of `f` the space of
parametrized trajectories of `Y` from the fibre over `a` to the fibre over `b` carries a smooth
manifold structure, modelled on any subspace `L` of dimension `dim Z - dim B + ind a - ind b`, with
its subspace topology, for which the inclusion into `Z` is a smooth embedding. -/
theorem exists_isManifold_isSmoothEmbedding_preimage {a b : B}
    (ha : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f a = 0) (hb : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f b = 0) {L : Submodule ℝ F}
    (hL : Module.finrank ℝ L + Module.finrank ℝ E + manifoldMorseIndex 𝓘(ℝ, E) f b =
      Module.finrank ℝ F + manifoldMorseIndex 𝓘(ℝ, E) f a) :
    ∃ cs : ChartedSpace L
        ↥((⋃ p ∈ π ⁻¹' {a}, hY.flow.unstableSet p) ∩ ⋃ q ∈ π ⁻¹' {b}, hY.flow.stableSet q),
      letI := cs
      IsManifold 𝓘(ℝ, L) ∞
          ↥((⋃ p ∈ π ⁻¹' {a}, hY.flow.unstableSet p) ∩ ⋃ q ∈ π ⁻¹' {b}, hY.flow.stableSet q) ∧
        Manifold.IsSmoothEmbedding 𝓘(ℝ, L) 𝓘(ℝ, F) ∞ (Subtype.val :
          ↥((⋃ p ∈ π ⁻¹' {a}, hY.flow.unstableSet p) ∩ ⋃ q ∈ π ⁻¹' {b}, hY.flow.stableSet q) →
            Z) := by
  have hX' := hX.isBottAdaptedPseudoGradient
  -- Along the fibres the Morse indices of `f ∘ π` and of its negative are those of the base point.
  have hind (x : B) (p : Z) (hp : p ∈ π ⁻¹' {x}) (hx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0) :
      manifoldMorseIndex 𝓘(ℝ, F) (f ∘ π) p = manifoldMorseIndex 𝓘(ℝ, E) f x ∧
        manifoldMorseIndex 𝓘(ℝ, F) (-(f ∘ π)) p = manifoldMorseIndex 𝓘(ℝ, E) (-f) x := by
    rw [mem_preimage, mem_singleton_iff] at hp
    have hp0 : mfderiv 𝓘(ℝ, F) 𝓘(ℝ) (f ∘ π) p = 0 :=
      mem_criticalPoints_iff_mfderiv_eq_zero.1 <| ((hreg p).mem_criticalPoints_comp_iff
        ((hπ p).mdifferentiableAt two_ne_zero) (hX'.mdifferentiable (π p))).2
          (mem_criticalPoints_iff_mfderiv_eq_zero.2 (hp ▸ hx))
    obtain ⟨-, h₁, h₂⟩ := hX'.manifoldMorseIndex_comp_of_mfderiv_eq_zero hπ hreg hp0
    exact hp ▸ ⟨h₁, h₂⟩
  have hna := (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
    (mem_criticalPoints_iff_mfderiv_eq_zero.2 ha))
  replace hna := hna.manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
  exact hY.exists_isManifold_isSmoothEmbedding_biUnion_unstableSet_inter_biUnion_stableSet
    (c := f a) (d := f b) (fun _ hp ↦ by rw [comp_apply, mem_singleton_iff.1 hp])
    (hX'.eventually_mem_preimage hπ hreg (eventually_mem_singleton hf a))
    (fun _ hq ↦ by rw [comp_apply, mem_singleton_iff.1 hq])
    (hX'.eventually_mem_preimage hπ hreg (eventually_mem_singleton hf b))
    (fun p hp ↦ (hind a p hp ha).2) (fun q hq ↦ (hind b q hq hb).1)
    (fun y hy ↦ span_mtangentConeAt_preimage_sup_eq_top h hf hY hπ hreg hYX hy)
    (by omega)

end IsMorseSmale

end IsAdaptedPseudoGradient

/-! ### The trivial bundle -/

section Prod

variable {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
  [CompactSpace B] [T2Space B] [CompactSpace N] [T2Space N]

attribute [local instance low] chartedSpaceProd

attribute [local instance] isManifold_chartedSpaceProd

/-- **Products with a compact manifold are transverse.** If `X` is a Morse–Smale pseudo-gradient
of a Morse function `f` on `B`, then the field `(X, 0)`, adapted to `f ∘ Prod.fst` on `B × N` in
the Morse–Bott sense (`TauCeti.IsBottAdaptedPseudoGradient.comp_fst`), is transverse between the
critical fibres `{a} × N` and `{b} × N`: it is the lift of `X` along the projection `B × N → B`. -/
theorem IsAdaptedPseudoGradient.IsMorseSmale.span_mtangentConeAt_comp_fst_sup_eq_top
    {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    {a b : B} {z : B × N}
    (hz : z ∈ (⋃ p ∈ Prod.fst ⁻¹' {a},
        (hX.isBottAdaptedPseudoGradient.comp_fst (E' := F)).flow.unstableSet p) ∩
      ⋃ q ∈ Prod.fst ⁻¹' {b},
        (hX.isBottAdaptedPseudoGradient.comp_fst (E' := F)).flow.stableSet q) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E × F) (⋃ p ∈ Prod.fst ⁻¹' {a},
        (hX.isBottAdaptedPseudoGradient.comp_fst (E' := F)).flow.unstableSet p) z) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E × F) (⋃ q ∈ Prod.fst ⁻¹' {b},
        (hX.isBottAdaptedPseudoGradient.comp_fst (E' := F)).flow.stableSet q) z) = ⊤ := by
  refine h.span_mtangentConeAt_preimage_sup_eq_top hf _ ?_ (fun p ↦ ?_) (fun p ↦ ?_) hz
  · rw [modelWithCornersSelf_prod]
    exact contMDiff_fst
  · -- The derivative of the projection sends `(v, w)` to `v`, so it is onto.
    rw [isRegularPoint_iff, modelWithCornersSelf_prod]
    exact fun v ↦ ⟨((v, 0) : E × F), mfderiv_fst_apply (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, F)) p _⟩
  · rw [modelWithCornersSelf_prod, mfderiv_fst_apply (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, F)),
      Manifold.prodVectorField_fst]

end Prod

end TauCeti
