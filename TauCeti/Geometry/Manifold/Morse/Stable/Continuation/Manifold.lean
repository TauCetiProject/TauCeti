/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Space
public import TauCeti.Geometry.Manifold.Morse.Stable.Diffeomorph
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.LinearSlice
import TauCeti.Geometry.Manifold.ModelTransport.Finrank
import TauCeti.Geometry.Manifold.Morse.Stable.ParametrizedPair.Basic
import TauCeti.Geometry.Manifold.TangentCone.Preimage

/-!
# Continuation trajectories along a transverse map form a manifold

Let `f₀` be a Morse function on a compact boundaryless manifold `M` and `f₁` a smooth function on
a compact boundaryless manifold `M'`, with adapted pseudo-gradients `X₀` and `X₁`, and let
`φ : M → M'` be a map. The continuation trajectories along `φ` from a critical point `a` of `f₀`
to a critical point `b` of `f₁` are the points of `W^u_{X₀}(a) ∩ φ⁻¹ W^s_{X₁}(b)`; they are the
unbroken part of the continuation spaces
(`TauCeti.IsAdaptedPseudoGradient.morseContinuationSpace`), and their counts are the coefficients
of the direct map `φ_*` of Morse homology.

The map `φ` is **Morse–Smale** for the pair `(X₀, X₁)`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`) when, at every such point `y`, the derivative
of `φ` carries the tangent space of `W^u_{X₀}(a)` onto a subspace which, together with the tangent
space of `W^s_{X₁}(b)` at `φ y`, spans the tangent space of `M'`. For `M' = M` and `φ` the
identity this is the Morse–Smale condition for the pair
(`TauCeti.IsAdaptedPseudoGradient.isMorseSmaleMap_id_iff`), and for a diffeomorphism `σ` it is the
Morse–Smale condition for the pair `(X₀, σ^* X₁)` on `M`
(`TauCeti.IsAdaptedPseudoGradient.isMorseSmaleMap_diffeomorph_iff`).

For a Morse–Smale map of class `C¹`, the following hold:

* **Slice charts.** Near each of its points `y`, `W^u_{X₀}(a) ∩ φ⁻¹ W^s_{X₁}(b)` is flattened by a
  chart of the maximal `C¹` atlas of `M` onto the subspace of the tangent vectors of `W^u_{X₀}(a)`
  that the derivative of `φ` carries into the tangent space of `W^s_{X₁}(b)`
  (`IsMorseSmaleMap.exists_isSliceChart_unstableSet_inter_preimage_stableSet`). This is the cut of
  a flattened set by the transverse preimage of a flattened set
  (`TauCeti.exists_isSliceChart_inter_preimage_of_map_sup_eq_top`), applied to the slice charts of
  `W^u_{X₀}(a)` and of `W^s_{X₁}(b)`.
* **Dimension.** That subspace is the tangent space of the intersection
  (`IsMorseSmaleMap.span_mtangentConeAt_unstableSet_inter_preimage_stableSet`, an instance of
  `TauCeti.span_mtangentConeAt_inter_preimage_of_map_sup_eq_top`), of dimension
  `ind a - ind b`
  (`finrank_span_mtangentConeAt_unstableSet_inter_preimage_stableSet_add_manifoldMorseIndex`),
  so the intersection is a `C¹` manifold of that dimension
  (`IsMorseSmaleMap.exists_unstableSet_inter_preimage_stableSet_isManifold`). In particular it is
  empty unless `ind b ≤ ind a` (`IsMorseSmaleMap.manifoldMorseIndex_le`); this part needs no
  smoothness of `φ`.
* **The interior of the continuation spaces.** The unbroken configurations of the continuation
  space `N(p, r)` along `φ` form a topological manifold modelled on `ℝᵈ`, `d = ind p - ind r`
  (`IsMorseSmaleMap.nonempty_chartedSpace_compl_morseContinuationSpaceBoundary`). These are the
  charts on the interiors of the spaces of a continuation chain system which
  `TauCeti.ContinuationChainSystem.exists_isRepresenting_of_subsingleton_units` asks for.

These are the analogues, for a map `φ`, of the statements for a single pair, the case of the
identity (`IsMorseSmalePair.exists_unstableSet_inter_stableSet_isManifold`), and for a
one-parameter family of pairs, the case of the family `(λ, y) ↦ Φ λ y`
(`IsParametrizedMorseSmalePair.exists_parametrizedPairSlice_fst_mem_Ioo_isManifold`).

## Main declarations

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `IsMorseSmaleMap`: the Morse–Smale condition for a map, with `isMorseSmaleMap_iff`, the case
  of the identity `isMorseSmaleMap_id_iff` and of a diffeomorphism
  `isMorseSmaleMap_diffeomorph_iff`.
* `IsMorseSmaleMap.exists_isSliceChart_unstableSet_inter_preimage_stableSet`: slice charts.
* `IsMorseSmaleMap.span_mtangentConeAt_unstableSet_inter_preimage_stableSet` and, in the same
  namespace,
  `finrank_span_mtangentConeAt_unstableSet_inter_preimage_stableSet_add_manifoldMorseIndex`:
  the tangent space and its dimension `ind a - ind b`.
* `IsMorseSmaleMap.exists_unstableSet_inter_preimage_stableSet_isManifold`: the intersection is a
  `C¹` manifold.
* `IsMorseSmaleMap.manifoldMorseIndex_le` and
  `IsMorseSmaleMap.unstableSet_inter_preimage_stableSet_eq_empty`: the index cannot increase.
* `IsMorseSmaleMap.nonempty_chartedSpace_compl_morseContinuationSpaceBoundary`: the unbroken
  configurations of a continuation space along `φ` form a manifold of dimension `ind p - ind r`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 6 (the spaces of
  continuation trajectories along a map, and the direct maps).
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.1 (the transversality of continuation maps and the
  dimension `ind p - ind q` of their moduli spaces).
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 6, *Transversality* (preimages of embedded submanifolds under
  transverse maps).
-/

public section

open Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {φ : M → M'} {a y : M} {b : M'}

namespace IsAdaptedPseudoGradient

/-- **The Morse–Smale condition for a map** `φ : M → M'` and pseudo-gradients `X₀` on `M` and
`X₁` on `M'`: at each point `y` of the unstable manifold of a point `a` for `X₀` that `φ` sends
into the stable manifold of a point `b` for `X₁`, the derivative of `φ` carries the tangent space
of `W^u_{X₀}(a)` onto a subspace which, together with the tangent space of `W^s_{X₁}(b)` at `φ y`,
spans the tangent space of `M'`. The restriction of `φ` to `W^u_{X₀}(a)` is then transverse to
`W^s_{X₁}(b)`. The condition only concerns critical points `a` of `f₀` and `b` of `f₁`, since the
other unstable and stable manifolds are empty. -/
def IsMorseSmaleMap (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
    (φ : M → M') : Prop :=
  ∀ ⦃a : M⦄ ⦃b : M'⦄ ⦃y : M⦄, y ∈ hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet b →
    ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y)).map
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') φ y).toLinearMap : E →ₗ[ℝ] E') : Submodule ℝ E') ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E') (hX₁.flow.stableSet b) (φ y)) = ⊤

/-- The unfolding of `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`. -/
theorem isMorseSmaleMap_iff {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
    {hX₁ : IsAdaptedPseudoGradient f₁ X₁} :
    IsMorseSmaleMap hX₀ hX₁ φ ↔
      ∀ ⦃a : M⦄ ⦃b : M'⦄ ⦃y : M⦄, y ∈ hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet b →
        ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y)).map
            ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') φ y).toLinearMap : E →ₗ[ℝ] E') : Submodule ℝ E') ⊔
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E') (hX₁.flow.stableSet b) (φ y)) = ⊤ :=
  Iff.rfl

/-- **The identity is Morse–Smale exactly for a Morse–Smale pair.** For pseudo-gradients `X₀` and
`X₁` on the same manifold, the identity of `M` is a Morse–Smale map for `(X₀, X₁)` exactly when
`(X₀, X₁)` is a Morse–Smale pair. -/
@[simp]
theorem isMorseSmaleMap_id_iff {f₁ : M → ℝ} {X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁} :
    IsMorseSmaleMap hX₀ hX₁ id ↔ IsMorseSmalePair hX₀ hX₁ := by
  rw [isMorseSmaleMap_iff, isMorseSmalePair_iff]
  refine forall₃_congr fun a b y ↦ imp_congr_right fun _ ↦ ?_
  -- The derivative of the identity is the identity, which maps the tangent space of `W^u(a)` to
  -- itself.
  have hmap : ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y)).map
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (id : M → M) y).toLinearMap : E →ₗ[ℝ] E) : Submodule ℝ E) =
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y) := by
    have hid : ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (id : M → M) y).toLinearMap : E →ₗ[ℝ] E) =
        (LinearMap.id : E →ₗ[ℝ] E) := by
      simp only [mfderiv_id]
      -- The identity of the tangent space at `y`, which is `E`, coerced to a linear map.
      rfl
    rw [hid]
    exact Submodule.map_id _
  -- The remaining differences, `id y` for `y` and `id ⁻¹' s` for `s`, are by unfolding `id`.
  exact Iff.of_eq (congrArg
    (· ⊔ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) y) = ⊤) hmap)

/-- **A diffeomorphism is Morse–Smale exactly when the pulled-back pair is.** For a diffeomorphism
`σ : M → N` and pseudo-gradients `X₀` on `M` and `Y` on `N`, the map `σ` is Morse–Smale for
`(X₀, Y)` exactly when `(X₀, σ^* Y)` is a Morse–Smale pair on `M`: the stable manifolds of `σ^* Y`
are the preimages under `σ` of those of `Y`, and the differential of `σ` is invertible. -/
theorem isMorseSmaleMap_diffeomorph_iff {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ N] [CompactSpace N] [T2Space N] {g : N → ℝ}
    {Y : (x : N) → TangentSpace 𝓘(ℝ, E) x} {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
    (hY : IsAdaptedPseudoGradient g Y) (σ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N) :
    IsMorseSmaleMap hX₀ hY σ ↔ IsMorseSmalePair hX₀ (hY.mpullback σ) := by
  -- Pointwise, for a set `A` through `y` and a set `B` through `σ y`, transversality of `dσ (T A)`
  -- and `T B` at `σ y` is transversality of `T A` and `T (σ⁻¹ B)` at `y`.
  have key (A : Set M) (B : Set N) (y : M) :
      ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A y)).map
          ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) σ y).toLinearMap : E →ₗ[ℝ] E) : Submodule ℝ E) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) B (σ y)) = ⊤ ↔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A y) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (σ ⁻¹' B) y) = ⊤ := by
    -- The differentials `D` of `σ` at `y` and `D'` of `σ⁻¹` at `σ y` are inverse to each other,
    -- and carry the tangent spaces of `σ⁻¹ B` at `y` and of `B` at `σ y` into each other.
    set D : E →ₗ[ℝ] E := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) σ y).toLinearMap
    set D' : E →ₗ[ℝ] E := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) σ.symm (σ y)).toLinearMap
    have hD'D (v : E) : D' (D v) = v := σ.mfderiv_symm_apply_mfderiv_apply (by simp) y v
    have hDD' (v : E) : D (D' v) = v := σ.mfderiv_apply_mfderiv_symm_apply (by simp) y v
    have hfwd : (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (σ ⁻¹' B) y)).map D ≤
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) B (σ y)) :=
      ((σ.mdifferentiable (by simp) y).hasMFDerivAt.hasMFDerivWithinAt
        |>.map_span_mtangentConeAt_le).trans
        (Submodule.span_mono (mtangentConeAt_mono (image_preimage_subset σ B) _))
    have hbwd : (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) B (σ y))).map D' ≤
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (σ ⁻¹' B) y) := by
      refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 fun t ht ↦ ?_)
      have h := (σ.symm.mdifferentiable (by simp) (σ y)).hasMFDerivAt.hasMFDerivWithinAt
        |>.mapsTo_mtangentConeAt ht
      rw [σ.symm_image_eq_preimage, σ.symm_apply_apply] at h
      exact Submodule.subset_span h
    refine ⟨fun h ↦ eq_top_iff.2 fun w _ ↦ ?_, fun h ↦ eq_top_iff.2 fun w _ ↦ ?_⟩
    · -- Split `D w = D u + t` and apply `D'`: `w = u + D' t`.
      obtain ⟨_, ⟨u, hu, rfl⟩, t, ht, hw⟩ := Submodule.mem_sup.1 (h ▸ Submodule.mem_top (x := D w))
      have hw' : D u + t = D w := hw
      refine Submodule.mem_sup.2 ⟨u, hu, D' t, hbwd (Submodule.mem_map_of_mem ht), ?_⟩
      have h1 := congrArg D' hw'
      rw [map_add, hD'D w] at h1
      rw [← h1, hD'D u]
    · -- Split `D' w = u + t` and apply `D`: `w = D u + D t`.
      obtain ⟨u, hu, t, ht, hw⟩ := Submodule.mem_sup.1 (h ▸ Submodule.mem_top (x := D' w))
      refine Submodule.mem_sup.2 ⟨D u, Submodule.mem_map_of_mem hu, D t,
        hfwd (Submodule.mem_map_of_mem ht), ?_⟩
      rw [← map_add, hw, hDD']
  rw [isMorseSmaleMap_iff, isMorseSmalePair_iff]
  simp_rw [stableSet_mpullback hY σ]
  refine ⟨fun h a b y hy ↦ (key _ _ y).1 (h hy), fun h a b y hy ↦ (key _ _ y).2 ?_⟩
  have h' := @h a (σ.symm b) y
  rw [σ.apply_symm_apply] at h'
  exact h' hy

namespace IsMorseSmaleMap

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}

/-- The subspace of the tangent vectors of `W^u_{X₀}(a)` at `y` that the derivative of `φ` carries
into the tangent space of `W^s_{X₁}(b)` has dimension `ind a - ind b` at a point where `φ` is
transverse: it is the kernel of the onto map from the tangent space of `W^u_{X₀}(a)`, of dimension
`ind a`, to the quotient by the tangent space of `W^s_{X₁}(b)`, of dimension `ind b`. -/
private theorem finrank_inf_comap_add_manifoldMorseIndex (h : IsMorseSmaleMap hX₀ hX₁ φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hy : y ∈ hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet b) :
    Module.finrank ℝ ↥(Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y) ⊓
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E') (hX₁.flow.stableSet b) (φ y))).comap
          ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') φ y).toLinearMap : E →ₗ[ℝ] E')) +
      manifoldMorseIndex 𝓘(ℝ, E') f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₀ a := by
  have hrn := Submodule.finrank_inf_comap_add_finrank_quotient_of_map_sup_eq_top
    (W := Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y)) (h hy)
  rwa [hX₁.finrank_quotient_span_mtangentConeAt_stableSet hy.2,
    hX₀.finrank_span_mtangentConeAt_unstableSet hf₀ hy.1] at hrn

/-- **The index does not increase along a Morse–Smale map.** If `W^u_{X₀}(a)` meets
`φ⁻¹ W^s_{X₁}(b)`, then the index of `b` for `f₁` is at most the index of `a` for `f₀`. -/
theorem manifoldMorseIndex_le (h : IsMorseSmaleMap hX₀ hX₁ φ) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hne : (hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet b).Nonempty) :
    manifoldMorseIndex 𝓘(ℝ, E') f₁ b ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ a := by
  obtain ⟨y, hy⟩ := hne
  have := h.finrank_inf_comap_add_manifoldMorseIndex hf₀ hy
  omega

/-- For a Morse–Smale map `φ`, `W^u_{X₀}(a)` and `φ⁻¹ W^s_{X₁}(b)` are disjoint when the index of
`a` for `f₀` is smaller than the index of `b` for `f₁`. -/
theorem unstableSet_inter_preimage_stableSet_eq_empty (h : IsMorseSmaleMap hX₀ hX₁ φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hab : manifoldMorseIndex 𝓘(ℝ, E) f₀ a < manifoldMorseIndex 𝓘(ℝ, E') f₁ b) :
    hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet b = ∅ :=
  not_nonempty_iff_eq_empty.1 fun hne ↦ (h.manifoldMorseIndex_le hf₀ hne).not_gt hab

/-- **Slice charts of the intersection.** For a Morse–Smale map `φ` of class `C¹`, near each point
`y` of `W^u_{X₀}(a) ∩ φ⁻¹ W^s_{X₁}(b)` a chart of the maximal `C¹` atlas of `M` flattens this
intersection onto the subspace of the tangent vectors of `W^u_{X₀}(a)` at `y` that the derivative
of `φ` carries into the tangent space of `W^s_{X₁}(b)` at `φ y`.

The intersection is the transverse cut of `W^u_{X₀}(a)` by the zero set of the normal coordinates
of `W^s_{X₁}(b)` along `φ`. -/
theorem exists_isSliceChart_unstableSet_inter_preimage_stableSet (h : IsMorseSmaleMap hX₀ hX₁ φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 φ)
    (hy : y ∈ hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet b) :
    ∃ q : OpenPartialHomeomorph M E, y ∈ q.source ∧
      q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M ∧
      IsSliceChart q ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y) ⊓
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E') (hX₁.flow.stableSet b) (φ y))).comap
          ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') φ y).toLinearMap : E →ₗ[ℝ] E') : Submodule ℝ E) : Set E)
        (hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet b) := by
  obtain ⟨hyu, hys⟩ := hy
  obtain ⟨L₁, q₁, -, hyq₁, hq₁, hs₁⟩ :=
    hX₀.exists_isSliceChart_unstableSet hf₀ (hX₀.mfderiv_eq_zero_of_mem_unstableSet hyu) hyu
  obtain ⟨L₂, ψ, -, hyψ, hψ, hs₂⟩ :=
    hX₁.exists_isSliceChart_stableSet (hX₁.mfderiv_eq_zero_of_mem_stableSet hys) hys
  exact exists_isSliceChart_inter_preimage_of_map_sup_eq_top le_rfl hφ
    (IsManifold.maximalAtlas_subset_of_le (by simp) hq₁) hs₁ hyq₁
    (IsManifold.maximalAtlas_subset_of_le (by simp) hψ) hs₂ hyψ hys (h ⟨hyu, hys⟩)

/-- **The tangent space of the intersection.** For a Morse–Smale map `φ` of class `C¹`, at each
point `y` of `W^u_{X₀}(a) ∩ φ⁻¹ W^s_{X₁}(b)` the tangent cone of the intersection spans the
subspace of the tangent vectors of `W^u_{X₀}(a)` that the derivative of `φ` carries into the
tangent space of `W^s_{X₁}(b)`. -/
theorem span_mtangentConeAt_unstableSet_inter_preimage_stableSet (h : IsMorseSmaleMap hX₀ hX₁ φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 φ)
    (hy : y ∈ hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet b) :
    Submodule.span ℝ
        (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet b) y) =
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y) ⊓
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E') (hX₁.flow.stableSet b) (φ y))).comap
          ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') φ y).toLinearMap : E →ₗ[ℝ] E') := by
  obtain ⟨hyu, hys⟩ := hy
  obtain ⟨L₁, q₁, -, hyq₁, hq₁, hs₁⟩ :=
    hX₀.exists_isSliceChart_unstableSet hf₀ (hX₀.mfderiv_eq_zero_of_mem_unstableSet hyu) hyu
  obtain ⟨L₂, ψ, -, hyψ, hψ, hs₂⟩ :=
    hX₁.exists_isSliceChart_stableSet (hX₁.mfderiv_eq_zero_of_mem_stableSet hys) hys
  exact span_mtangentConeAt_inter_preimage_of_map_sup_eq_top le_rfl hφ
    (IsManifold.maximalAtlas_subset_of_le (by simp) hq₁) hs₁ hyq₁ hyu
    (IsManifold.maximalAtlas_subset_of_le (by simp) hψ) hs₂ hyψ hys (h ⟨hyu, hys⟩)

/-- **The intersection has dimension the index difference.** For a Morse–Smale map `φ` of class
`C¹`, the tangent space of `W^u_{X₀}(a) ∩ φ⁻¹ W^s_{X₁}(b)` at each of its points has dimension
`ind a - ind b`, the indices being taken for `f₀` and `f₁`. -/
theorem finrank_span_mtangentConeAt_unstableSet_inter_preimage_stableSet_add_manifoldMorseIndex
    (h : IsMorseSmaleMap hX₀ hX₁ φ) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 φ)
    (hy : y ∈ hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet b) :
    Module.finrank ℝ (Submodule.span ℝ
        (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet b) y)) +
      manifoldMorseIndex 𝓘(ℝ, E') f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₀ a := by
  rw [h.span_mtangentConeAt_unstableSet_inter_preimage_stableSet hf₀ hφ hy]
  exact h.finrank_inf_comap_add_manifoldMorseIndex hf₀ hy

/-- **The intersection is a manifold.** For a Morse–Smale map `φ` of class `C¹`, if `W^u_{X₀}(a)`
meets `φ⁻¹ W^s_{X₁}(b)`, then their intersection carries a `C¹` manifold structure, modelled on a
subspace of dimension `ind a - ind b`, with its subspace topology and a `C¹` inclusion into `M`. -/
theorem exists_unstableSet_inter_preimage_stableSet_isManifold (h : IsMorseSmaleMap hX₀ hX₁ φ)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 φ)
    (hne : (hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet b).Nonempty) :
    ∃ L : Submodule ℝ E,
      Module.finrank ℝ L + manifoldMorseIndex 𝓘(ℝ, E') f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₀ a ∧
      ∃ C : ChartedSpace L ↥(hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet b), letI := C
        IsManifold 𝓘(ℝ, L) 1 ↥(hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet b) ∧
        ContMDiff 𝓘(ℝ, L) 𝓘(ℝ, E) 1
          (Subtype.val : ↥(hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet b) → M) := by
  obtain ⟨y₀, hy₀⟩ := hne
  refine ⟨_, h.finrank_inf_comap_add_manifoldMorseIndex hf₀ hy₀,
    exists_isManifold_of_finrankSubspaceCharts fun y hy ↦ ?_⟩
  obtain ⟨q, hyq, hq, hs⟩ := h.exists_isSliceChart_unstableSet_inter_preimage_stableSet hf₀ hφ hy
  refine ⟨q, _, hyq, fun w hw ↦ contMDiffAt_of_mem_maximalAtlas hq hw,
    fun w hw ↦ contMDiffAt_symm_of_mem_maximalAtlas hq hw, fun w hw ↦ hs.mem_iff hw, ?_⟩
  have h₀ := h.finrank_inf_comap_add_manifoldMorseIndex hf₀ hy₀
  have h₁ := h.finrank_inf_comap_add_manifoldMorseIndex hf₀ hy
  omega

/-- **The unbroken continuation trajectories along a Morse–Smale map form a manifold.** Let `φ`
be a Morse–Smale map of class `C¹` for the pseudo-gradients `X₀` and `X₁`. Then the interior of
the continuation space `N(p, r)` along `φ`, its unbroken configurations, is a topological manifold
modelled on `ℝᵈ`, `d + ind r = ind p`: it is a copy of `W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)`. When
`ind p < ind r` it is empty, and every `d` serves. -/
theorem nonempty_chartedSpace_compl_morseContinuationSpaceBoundary {φ : C(M, M')}
    (h : IsMorseSmaleMap hX₀ hX₁ φ) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 φ) (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {ι : Type*}
    (c₀ c₁ : ι → ℝ) {p : M} {r : M'} {d : ℕ}
    (hd : manifoldMorseIndex 𝓘(ℝ, E') f₁ r ≤ manifoldMorseIndex 𝓘(ℝ, E) f₀ p →
      d + manifoldMorseIndex 𝓘(ℝ, E') f₁ r = manifoldMorseIndex 𝓘(ℝ, E) f₀ p) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d))
      ↥(hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ p r)ᶜ) := by
  obtain ⟨Φ, -⟩ := exists_homeomorph_compl_morseContinuationSpaceBoundary (hX₀ := hX₀) (φ := φ)
    (hX₁ := hX₁) (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) p r
  by_cases hne : (hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r).Nonempty
  · obtain ⟨L, hL, C, -⟩ := h.exists_unstableSet_inter_preimage_stableSet_isManifold hf₀ hφ hne
    have hdL : Module.finrank ℝ L = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
      rw [finrank_euclideanSpace_fin]
      have := hd (h.manifoldMorseIndex_le hf₀ hne)
      omega
    -- Change the model of the intersection from `L` to `ℝᵈ`, and carry its charts to the unbroken
    -- configurations.
    let := C
    let := ChartedSpace.ofFinrankEq (𝕜 := ℝ)
      ↥(hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r) hdL
    exact ⟨Φ.symm.chartedSpace⟩
  · -- Without continuation trajectories from `p` to `r`, every configuration is broken.
    have : IsEmpty ↥(hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r) :=
      ⟨fun w ↦ hne ⟨w, w.property⟩⟩
    have : IsEmpty ↥(hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ p r)ᶜ := Φ.isEmpty
    exact ⟨ChartedSpace.empty _ _⟩

end IsMorseSmaleMap

end IsAdaptedPseudoGradient

end TauCeti
