/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.OrientingCoordinates
public import TauCeti.Geometry.Manifold.Morse.Boundary.TrajectoryOrientation
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import TauCeti.Analysis.Normed.Module.Orientation
import TauCeti.Geometry.Manifold.LocallyFlat.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Morse.Stable.LevelSlice
import TauCeti.Geometry.Manifold.TangentCone.Curve
import TauCeti.LinearAlgebra.Orientation.Breaking
import TauCeti.LinearAlgebra.Prod

/-!
# Orienting coordinates on the spaces of index-two trajectories

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a Morse–Smale
pseudo-gradient adapted to `f`, and `p`, `q` critical points with `ind p = 1 + (1 + ind q)`. For
a value `c`, the level slice `S = W^u(p) ∩ W^s(q) ∩ {f = c}` is a copy of the one-dimensional space
of trajectories from `p` to `q`, and orientations `op` and `oq` of the unstable manifolds of `p`
and `q` orient its tangent line at each point
(`TauCeti.IsAdaptedPseudoGradient.trajectorySpaceOrientation`): the tangent line is the image
under the unstable frame `F_p` of the kernel of the comparison map `C : Vp → ℝ × Vq`, which the
orientations induce with the subspace first. This file turns these pointwise orientations into an
orientation of `S` by local coordinates (`TauCeti.IsOrientingCoordinates`), the form in which the
oriented count of the endpoints of a compact one-manifold
(`TauCeti.ncard_setOf_isLocalMax_eq_ncard_setOf_isLocalMin_of_forall_exists_homeomorph_Ico`)
consumes an orientation.

* **The derivative of a function along the orientation.** For a function `g` which is `C¹` at a
  point `x` of `W^u(p) ∩ W^s(q)`, the derivative `dg ∘ F_p` is a linear form on `Vp`. If it is
  positive on a positive vector of the kernel at `x`, then at every point `y` of `W^u(p) ∩ W^s(q)`
  near `x` a vector of the kernel at `y` is positive exactly when `dg ∘ F_p` is positive on it
  (`IsAdaptedPseudoGradient.eventually_trajectorySpaceOrientation_eq_iff_mvfderiv_pos`). Indeed
  the map `(dg ∘ F_p, C) : Vp → ℝ × (ℝ × Vq)` is an isomorphism at `x`, so it transports `op` near
  `x` as it does at `x` (`Orientation.eventually_map_eq_map_of_continuousAt`), and its sign
  determines the orientation of the kernel
  (`Orientation.basis_orientation_eq_shortExactLeft_ker_snd_comp_iff`).
* **Functions increasing along the same tangent vector order `S` alike.** If two functions `g` and
  `g'` have positive derivatives along the same vector `F_p v` tangent to `S` at `z`, then near
  `z` a point of `S` lies above `z` for `g` exactly when it does for `g'`
  (`IsAdaptedPseudoGradient.IsMorseSmale.eventually_lt_iff_lt_of_mvfderiv_pos`). This reads `S` in
  a chart flattening the level slice onto a line
  (`TauCeti.IsAdaptedPseudoGradient.exists_unstableSet_inter_stableSet_level_chart`,
  `TauCeti.IsSliceChart.eventually_lt_iff_lt_of_mvfderiv_pos`).
* **Orienting coordinates.** At each point `x` of `S`, a linear form read in a chart flattening
  `S` near `x`, with its sign chosen to increase along the orientation at `x`, is a local
  coordinate of `S`. On a neighbourhood of `x` it increases along the orientation, so any two of
  these coordinates order `S` alike where both are defined: they orient `S`
  (`IsAdaptedPseudoGradient.IsMorseSmale.exists_isOrientingCoordinates`).

The compactified space of index-two trajectories adds to `S` the trajectories broken once at a
critical point of intermediate index, its endpoints
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.closure_morseTrajectoryPairs`). Near such an end
the orientation of `S` is `-ε(u) ε(v)` times the gluing direction
(`TauCeti.IsAdaptedPseudoGradient.eventually_trajectorySpaceOrientation_eq_iff_of_broken`), which
points out of `S` (`TauCeti.Geometry.Manifold.Morse.Boundary.Broken.Direction`). Extended to
these ends, the coordinates of this file orient the compactified space, and the oriented count of
its ends compares the signed counts of broken trajectories in the integral `∂ ∘ ∂`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `eventually_trajectorySpaceOrientation_eq_iff_mvfderiv_pos`: near a point where the derivative
  of `g` is positive along the orientation, the positive vectors of the space of index-two
  trajectories are those on which the derivative of `g` is positive.
* `IsMorseSmale.eventually_lt_iff_lt_of_mvfderiv_pos`: functions with positive derivatives along
  the same tangent vector of a level slice of index-two trajectories order it alike near the
  point.
* `IsMorseSmale.exists_isOrientingCoordinates`: the orientations of the spaces of index-two
  trajectories orient each level slice by local coordinates, increasing along the orientation.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations of the spaces of trajectories and the
  boundary of the compactified space of index-two trajectories).
* J. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §5 (oriented one-manifolds and the signed count of their boundary points).
-/

public section

open Filter Function Module Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX : IsAdaptedPseudoGradient f X} {p q : M}
  {φp : MorseChart E f p} {φq : MorseChart E f q}
  (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφq : ∀ y ∈ φq.toChart.source,
    φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X y)) =
      fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
include hφp hφq

/-! ### The derivative of a function along the orientation -/

omit hφp hφq in
/-- Let an isomorphism `F = (l, C) : Vp ≃ ℝ × (ℝ × Vq)`, completing the comparison map `C` by a
linear form `l`, carry `op` to `u` times the orientation `[ℝ][ℝ][oq]`. Then a vector of the kernel
of `C` is positive for the orientation of the space of trajectories exactly when `u l` is positive
on it. -/
private theorem trajectorySpaceOrientation_eq_iff_of_coe_eq
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = 1 + (1 + manifoldMorseIndex 𝓘(ℝ, E) f q)) {y : M}
    (hC : Surjective (hX.trajectoryComparison φp φq y))
    (l : ({i // φp.weight i < 0} → ℝ) →L[ℝ] ℝ)
    (F : ({i // φp.weight i < 0} → ℝ) ≃L[ℝ] ℝ × (ℝ × ({i // φq.weight i < 0} → ℝ)))
    (hF : (F : ({i // φp.weight i < 0} → ℝ) →L[ℝ] ℝ × (ℝ × ({i // φq.weight i < 0} → ℝ))) =
      l.prod (hX.trajectoryComparison φp φq y)) (u : ℝˣ)
    (hu : Orientation.map (Fin (1 + (1 + manifoldMorseIndex 𝓘(ℝ, E) f q))) F.toLinearEquiv
      (Orientation.reindex ℝ _ (finCongr hk) op) =
        u • (Basis.singleton (Fin 1) ℝ).orientation.prod
          ((Basis.singleton (Fin 1) ℝ).orientation.prod oq (finrank_self ℝ)
            φq.finrank_negativeWeight_fun)
          (finrank_self ℝ) φq.finrank_prod_negativeWeight_fun)
    (b : Basis (Fin 1) ℝ (LinearMap.ker (hX.trajectoryComparison φp φq y).toLinearMap)) :
    b.orientation = hX.trajectorySpaceOrientation φp φq op oq hk y hC ↔
      0 < (u : ℝ) * l (b 0) := by
  have hFv (v : {i // φp.weight i < 0} → ℝ) : F v = (l v, hX.trajectoryComparison φp φq y v) :=
    congrArg (fun L ↦ L v) hF
  rw [trajectorySpaceOrientation_def,
    Orientation.basis_orientation_eq_shortExactLeft_ker_snd_comp_iff F.toLinearEquiv
      (G := (hX.trajectoryComparison φp φq y).toLinearMap) (fun v ↦ by simp [hFv]) hC
      (finrank_ker_trajectoryComparison hC hk) φq.finrank_prod_negativeWeight_fun _ _ hu b]
  simp [hFv]

omit hφp hφq in
/-- If an isomorphism `F = (l, C) : Vp ≃ ℝ × (ℝ × Vq)`, completing the comparison map `C` by a
linear form `l`, is positive on a positive vector of the kernel of `C`, then it carries `op` to the
orientation `[ℝ][ℝ][oq]`. -/
private theorem map_eq_of_coe_eq_of_pos
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = 1 + (1 + manifoldMorseIndex 𝓘(ℝ, E) f q)) {y : M}
    (hC : Surjective (hX.trajectoryComparison φp φq y))
    (l : ({i // φp.weight i < 0} → ℝ) →L[ℝ] ℝ)
    (F : ({i // φp.weight i < 0} → ℝ) ≃L[ℝ] ℝ × (ℝ × ({i // φq.weight i < 0} → ℝ)))
    (hF : (F : ({i // φp.weight i < 0} → ℝ) →L[ℝ] ℝ × (ℝ × ({i // φq.weight i < 0} → ℝ))) =
      l.prod (hX.trajectoryComparison φp φq y))
    (b : Basis (Fin 1) ℝ (LinearMap.ker (hX.trajectoryComparison φp φq y).toLinearMap))
    (hb : b.orientation = hX.trajectorySpaceOrientation φp φq op oq hk y hC) (hpos : 0 < l (b 0)) :
    Orientation.map (Fin (1 + (1 + manifoldMorseIndex 𝓘(ℝ, E) f q))) F.toLinearEquiv
        (Orientation.reindex ℝ _ (finCongr hk) op) =
      (1 : ℝˣ) • (Basis.singleton (Fin 1) ℝ).orientation.prod
        ((Basis.singleton (Fin 1) ℝ).orientation.prod oq (finrank_self ℝ)
          φq.finrank_negativeWeight_fun)
        (finrank_self ℝ) φq.finrank_prod_negativeWeight_fun := by
  rw [one_smul]
  have hcard : Nat.card (Fin (1 + (1 + manifoldMorseIndex 𝓘(ℝ, E) f q))) =
      finrank ℝ (ℝ × (ℝ × ({i // φq.weight i < 0} → ℝ))) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, finrank_prod, finrank_self,
      φq.finrank_prod_negativeWeight_fun]
  -- The other orientation, `-[ℝ][ℝ][oq]`, would make `b 0` negative for `l`.
  refine (Orientation.eq_or_eq_neg _ _ hcard).resolve_right fun h ↦ ?_
  have hneg := (trajectorySpaceOrientation_eq_iff_of_coe_eq op oq hk hC l F hF (-1)
    (by rw [h]; exact (Module.Ray.units_smul_of_neg (-1) (by simp) _).symm) b).1 hb
  rw [Units.val_neg, Units.val_one, neg_one_mul, neg_pos] at hneg
  exact hneg.not_gt hpos

/-- **The derivative of a function along the orientation of the space of index-two
trajectories.** Let `x` be a point of `W^u(p) ∩ W^s(q)`, with `ind p = 1 + (1 + ind q)`, at which
the comparison map is onto, and `g` a function which is `C¹` at `x`. If the derivative of `g` along
the unstable frame is positive on a positive vector `b₀ 0` of the kernel of the comparison map at
`x`, then at the points `y` of `W^u(p) ∩ W^s(q)` near `x`, a vector of the kernel at `y` is
positive for the orientation of the space of trajectories exactly when the derivative of `g` along
the unstable frame is positive on it. -/
theorem eventually_trajectorySpaceOrientation_eq_iff_mvfderiv_pos (hf : IsMorse 𝓘(ℝ, E) f)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = 1 + (1 + manifoldMorseIndex 𝓘(ℝ, E) f q)) {x : M}
    (hx : x ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q)
    (hC₀ : Surjective (hX.trajectoryComparison φp φq x)) {g : M → ℝ}
    (hg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 g x)
    (b₀ : Basis (Fin 1) ℝ (LinearMap.ker (hX.trajectoryComparison φp φq x).toLinearMap))
    (hb₀ : b₀.orientation = hX.trajectorySpaceOrientation φp φq op oq hk x hC₀)
    (hpos : 0 < mvfderiv 𝓘(ℝ, E) g x (hX.unstableFrame φp x (b₀ 0))) :
    ∀ᶠ y in 𝓝[hX.flow.unstableSet p ∩ hX.flow.stableSet q] x,
      ∀ (hC : Surjective (hX.trajectoryComparison φp φq y))
        (b : Basis (Fin 1) ℝ (LinearMap.ker (hX.trajectoryComparison φp φq y).toLinearMap)),
        (b.orientation = hX.trajectorySpaceOrientation φp φq op oq hk y hC ↔
          0 < mvfderiv 𝓘(ℝ, E) g y (hX.unstableFrame φp y (b 0))) := by
  set S := hX.flow.unstableSet p ∩ hX.flow.stableSet q
  have hcq := φq.finrank_prod_negativeWeight_fun
  let op' := Orientation.reindex ℝ _ (finCongr hk) op
  -- The derivative of `g` along the frame, next to the comparison map.
  set Λ : M → ({i // φp.weight i < 0} → ℝ) →L[ℝ] ℝ × (ℝ × ({i // φq.weight i < 0} → ℝ)) :=
    fun y ↦ ((mvfderiv 𝓘(ℝ, E) g y).comp (hX.unstableFrame φp y)).prod
      (hX.trajectoryComparison φp φq y)
  have hΛc : ContinuousWithinAt Λ S x :=
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous.continuousAt.comp_continuousWithinAt
      (((hX.continuousWithinAt_mvfderiv_comp_unstableFrame hφp hf hg hx.1).mono
        inter_subset_left).prodMk (continuousWithinAt_trajectoryComparison hφp hφq hf hx))
  -- At `x` it is an isomorphism: it is injective, between spaces of dimension `2 + ind q`.
  have hinj : Injective (Λ x) := LinearMap.injective_prod_of_finrank_ker_eq_one
    (finrank_ker_trajectoryComparison hC₀ hk) (b₀ 0).property hpos.ne'
  have hdim : finrank ℝ ({i // φp.weight i < 0} → ℝ) =
      finrank ℝ (ℝ × (ℝ × ({i // φq.weight i < 0} → ℝ))) := by
    rw [φp.finrank_negativeWeight_fun, finrank_prod, finrank_self, hcq, hk]
  set F₀ : ({i // φp.weight i < 0} → ℝ) ≃L[ℝ] ℝ × (ℝ × ({i // φq.weight i < 0} → ℝ)) :=
    (LinearEquiv.ofInjectiveOfFinrankEq (Λ x).toLinearMap hinj hdim).toContinuousLinearEquiv
  have hF₀ : (F₀ : ({i // φp.weight i < 0} → ℝ) →L[ℝ]
      ℝ × (ℝ × ({i // φq.weight i < 0} → ℝ))) = Λ x :=
    ContinuousLinearMap.ext fun v ↦ by
      simp only [F₀, ContinuousLinearEquiv.coe_coe, LinearEquiv.coe_toContinuousLinearEquiv',
        ← LinearEquiv.coe_toLinearMap, LinearEquiv.coe_ofInjectiveOfFinrankEq,
        ContinuousLinearMap.coe_coe]
  -- At `x` the isomorphism carries `op` to `[ℝ][ℝ][oq]`, since `b₀ 0` is positive.
  have hsign := map_eq_of_coe_eq_of_pos op oq hk hC₀ _ F₀ hF₀ b₀ hb₀ hpos
  -- Near `x` the maps `Λ y` are isomorphisms transporting `op` as `Λ x` does.
  have hev := Orientation.eventually_map_eq_map_of_continuousAt (X := S) (x₀ := ⟨x, hx⟩)
    (by rw [Fintype.card_fin, φp.finrank_negativeWeight_fun, hk]) op'
    (L := fun y : S ↦ Λ y) (fun _ ↦ (continuousWithinAt_iff_continuousAt_domRestrict _ hx).1 hΛc)
    hF₀.symm
  filter_upwards [(eventually_nhds_subtype_iff S ⟨x, hx⟩ (fun y ↦
      ∀ F : ({i // φp.weight i < 0} → ℝ) ≃L[ℝ] ℝ × (ℝ × ({i // φq.weight i < 0} → ℝ)),
        (F : ({i // φp.weight i < 0} → ℝ) →L[ℝ] ℝ × (ℝ × ({i // φq.weight i < 0} → ℝ))) =
          Λ y →
        Orientation.map _ F.toLinearEquiv op' = Orientation.map _ F₀.toLinearEquiv op')).1 hev,
    hΛc.eventually (ContinuousLinearEquiv.isOpen.mem_nhds ⟨F₀, hF₀⟩)] with y hy hyo hC b
  obtain ⟨F, hF⟩ := hyo
  have h := trajectorySpaceOrientation_eq_iff_of_coe_eq op oq hk hC _ F hF 1
    (by rw [hy F hF, hsign]) b
  rwa [Units.val_one, one_mul] at h

/-! ### Orienting coordinates -/

namespace IsMorseSmale

variable {c : ℝ}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] hφp hφq in
/-- The critical points at the ends of index-two trajectories are distinct. -/
private theorem ne_of_manifoldMorseIndex_eq
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = 1 + (1 + manifoldMorseIndex 𝓘(ℝ, E) f q)) : p ≠ q := by
  rintro rfl
  omega

/-- At a point `z` of the level slice `W^u(p) ∩ W^s(q) ∩ {f = c}`, the vectors of the kernel of the
comparison map are carried by the unstable frame to vectors tangent to the slice. -/
private theorem unstableFrame_mem_span_mtangentConeAt_level (h : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f) (hpq : p ≠ q) {z : M}
    (hz : z ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {x | f x = c})
    {v : {i // φp.weight i < 0} → ℝ}
    (hv : v ∈ LinearMap.ker (hX.trajectoryComparison φp φq z).toLinearMap) :
    hX.unstableFrame φp z v ∈ Submodule.span ℝ
      (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {x | f x = c}) z) := by
  have htr := h.span_mtangentConeAt_sup_eq_top hz.1
  obtain ⟨hvT, hvd⟩ := (mem_ker_trajectoryComparison_iff hφp hφq h hf hz.1 v).1 hv
  rw [hX.span_mtangentConeAt_unstableSet_inter_stableSet_level hf hpq hz.1 htr hz.2,
    ← hX.span_mtangentConeAt_unstableSet_inter_stableSet hX hf hz.1 htr]
  -- Membership in the meet with `ker df_z` is the conjunction. `Submodule.mem_inf` fails to
  -- elaborate here, since the span lives in `E` and the kernel in the tangent space at `z`.
  exact ⟨hvT, hvd⟩

omit hφp hφq in
/-- The level slices of index-two trajectories are one-dimensional. -/
private theorem finrank_level_eq_one (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = 1 + (1 + manifoldMorseIndex 𝓘(ℝ, E) f q)) {z : M}
    (hz : z ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {x | f x = c}) :
    finrank ℝ ↥(Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet p) z) ⊓
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet q) z) ⊓
      (mvfderiv 𝓘(ℝ, E) f z).ker) = 1 := by
  have htr := h.span_mtangentConeAt_sup_eq_top hz.1
  have hdim :=
    hX.finrank_span_mtangentConeAt_unstableSet_inter_stableSet_level_add_manifoldMorseIndex hf
      (ne_of_manifoldMorseIndex_eq hk) hz.1 htr hz.2
  rw [hX.span_mtangentConeAt_unstableSet_inter_stableSet_level hf
    (ne_of_manifoldMorseIndex_eq hk) hz.1 htr hz.2] at hdim
  omega

/-- **Functions increasing along the same tangent vector order the space of trajectories alike.**
Let `z` be a point of the level slice `W^u(p) ∩ W^s(q) ∩ {f = c}`, with `ind p = 1 + (1 + ind q)`,
and `v` a vector of the kernel of the comparison map at `z`, so that the unstable frame carries it
to a vector tangent to the slice. If two functions `g` and `g'`, differentiable at `z`, have
positive derivatives along it, then near `z` a point of the slice lies above `z` for `g` exactly
when it lies above `z` for `g'`. -/
theorem eventually_lt_iff_lt_of_mvfderiv_pos (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = 1 + (1 + manifoldMorseIndex 𝓘(ℝ, E) f q)) {z : M}
    (hz : z ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {x | f x = c}) {g g' : M → ℝ}
    (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) g z) (hg' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) g' z)
    {v : {i // φp.weight i < 0} → ℝ}
    (hv : v ∈ LinearMap.ker (hX.trajectoryComparison φp φq z).toLinearMap)
    (hgv : 0 < mvfderiv 𝓘(ℝ, E) g z (hX.unstableFrame φp z v))
    (hg'v : 0 < mvfderiv 𝓘(ℝ, E) g' z (hX.unstableFrame φp z v)) :
    ∀ᶠ w in 𝓝[hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {x | f x = c}] z,
      (g z < g w ↔ g' z < g' w) := by
  have hpq := ne_of_manifoldMorseIndex_eq hk
  obtain ⟨r, hzr, hr, hs⟩ := hX.exists_unstableSet_inter_stableSet_level_chart hf hpq hz.1
    (h.span_mtangentConeAt_sup_eq_top hz.1) hz.2
  exact hs.eventually_lt_iff_lt_of_mvfderiv_pos (by simp) hr (finrank_level_eq_one h hf hk hz)
    hzr hz hg hg' (unstableFrame_mem_span_mtangentConeAt_level hφp hφq h hf hpq hz hv) hgv hg'v

/-- At each point `x` of a level slice of index-two trajectories there are a chart `r` of the
maximal atlas, a linear form `ℓ` and an open neighbourhood `V` of `x` in the source of `r`, such
that `ℓ ∘ r` is injective along the slice on the source of `r`, and, at the points of
`W^u(p) ∩ W^s(q)` in `V`, its derivative along the unstable frame is positive exactly on the
positive vectors of the kernel of the comparison map. -/
private theorem exists_orientingCoordinate (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = 1 + (1 + manifoldMorseIndex 𝓘(ℝ, E) f q)) {x : M}
    (hx : x ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {y | f y = c}) :
    ∃ (r : OpenPartialHomeomorph M E) (ℓ : E →L[ℝ] ℝ) (V : Set M),
      r ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧ IsOpen V ∧ x ∈ V ∧ V ⊆ r.source ∧
      InjOn (ℓ ∘ r) (r.source ∩ (hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {y | f y = c})) ∧
      ∀ z ∈ V ∩ (hX.flow.unstableSet p ∩ hX.flow.stableSet q),
        ∀ (hC : Surjective (hX.trajectoryComparison φp φq z))
          (b : Basis (Fin 1) ℝ (LinearMap.ker (hX.trajectoryComparison φp φq z).toLinearMap)),
          (b.orientation = hX.trajectorySpaceOrientation φp φq op oq hk z hC ↔
            0 < mvfderiv 𝓘(ℝ, E) (ℓ ∘ r) z (hX.unstableFrame φp z (b 0))) := by
  have hpq := ne_of_manifoldMorseIndex_eq hk
  obtain ⟨r, hxr, hr, hs⟩ := hX.exists_unstableSet_inter_stableSet_level_chart hf hpq hx.1
    (h.span_mtangentConeAt_sup_eq_top hx.1) hx.2
  have hL := finrank_level_eq_one h hf hk hx
  have hC₀ := surjective_trajectoryComparison hφp hφq h hf hpq hx.1
  -- A positive vector `b₀ 0` of the kernel at `x`, and its image `τ` tangent to the slice.
  set b₀ := (hX.trajectorySpaceOrientation φp φq op oq hk x hC₀).someBasis
    (by rw [Fintype.card_fin, finrank_ker_trajectoryComparison hC₀ hk])
  have hb₀ : b₀.orientation = hX.trajectorySpaceOrientation φp φq op oq hk x hC₀ :=
    Orientation.someBasis_orientation _ _
  set τ := hX.unstableFrame φp x (b₀ 0)
  have hτ := unstableFrame_mem_span_mtangentConeAt_level hφp hφq h hf hpq hx (b₀ 0).property
  have hτ0 : τ ≠ 0 := by
    rw [ne_eq, ← map_zero (hX.unstableFrame φp x),
      (injective_unstableFrame_of_mem hφp hf hx.1.1).eq_iff]
    exact fun h0 ↦ b₀.ne_zero 0 (Subtype.ext h0)
  -- Read in the chart, `τ` is a nonzero vector `u` of the model line.
  obtain ⟨u, hu⟩ : ∃ u : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) r x τ = u := ⟨_, rfl⟩
  have huL : u ∈ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet p) x) ⊓
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet q) x) ⊓
      (mvfderiv 𝓘(ℝ, E) f x).ker :=
    hu ▸ hs.mfderiv_mem_of_mem_span (by simp) hr (Submodule.isClosed_of_finiteDimensional _) hxr hx
      hτ
  have hrd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) r x :=
    (contMDiffAt_of_mem_maximalAtlas hr hxr).mdifferentiableAt (by simp)
  -- The derivative of the chart is invertible.
  have hrτ : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) r x τ ≠ 0 :=
    (map_ne_zero_iff _ (isInvertible_mfderiv_chart
      (IsManifold.maximalAtlas_subset_of_le (by simp) hr) hxr).injective).2 hτ0
  have hu0 : u ≠ 0 := hu ▸ hrτ
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hu0
  have hg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 (ℓ ∘ r) x :=
    ℓ.contDiff.contMDiff.contMDiffAt.comp x
      ((contMDiffAt_of_mem_maximalAtlas hr hxr).of_le (by simp))
  have hpos : 0 < mvfderiv 𝓘(ℝ, E) (ℓ ∘ r) x τ := by
    rw [ℓ.mvfderiv_comp_apply hrd τ, mvfderiv_apply_eq_mfderiv_apply, hu, hℓ]
    exact one_pos
  obtain ⟨V, hV, hxV, hVS⟩ := mem_nhdsWithin.1
    (eventually_trajectorySpaceOrientation_eq_iff_mvfderiv_pos hφp hφq hf op oq hk hx.1 hC₀ hg b₀
      hb₀ hpos)
  exact ⟨r, ℓ, V ∩ r.source, hr, hV.inter r.open_source, ⟨hxV, hxr⟩, inter_subset_right,
    ContinuousLinearMap.coe_coe ℓ ▸ hs.injOn_comp (ℓ := (ℓ : E →ₗ[ℝ] ℝ)) hL huL
      (by rw [ContinuousLinearMap.coe_coe, hℓ]; exact one_ne_zero),
    fun z hz hC b ↦ hVS ⟨hz.1.1, hz.2⟩ hC b⟩

/-- **Orienting coordinates on the spaces of index-two trajectories.** Let
`ind p = 1 + (1 + ind q)`, and orient the level slice `W^u(p) ∩ W^s(q) ∩ {f = c}`, a copy of the
space of trajectories from `p` to `q`, at each of its points by orientations `op` and `oq` of the
unstable manifolds of `p` and `q` (`TauCeti.IsAdaptedPseudoGradient.trajectorySpaceOrientation`).
Then the slice is oriented by local coordinates (`TauCeti.IsOrientingCoordinates`): the coordinate
`g x` at a point `x` is defined on an open neighbourhood `U x` of `x`, smooth there, and increasing
along the orientation, its derivative along the unstable frame being positive on the positive
vectors of the kernel of the comparison map. -/
theorem exists_isOrientingCoordinates (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = 1 + (1 + manifoldMorseIndex 𝓘(ℝ, E) f q)) (c : ℝ) :
    ∃ (U : ↥(hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {x | f x = c}) →
        Set ↥(hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {x | f x = c}))
      (g : ↥(hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {x | f x = c}) → M → ℝ),
      IsOrientingCoordinates U (fun x z ↦ g x z) ∧
      ∀ x, ∀ z ∈ U x, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (g x) z ∧
        ∀ (hC : Surjective (hX.trajectoryComparison φp φq z))
          (b : Basis (Fin 1) ℝ (LinearMap.ker (hX.trajectoryComparison φp φq z).toLinearMap)),
          b.orientation = hX.trajectorySpaceOrientation φp φq op oq hk z hC →
          0 < mvfderiv 𝓘(ℝ, E) (g x) z (hX.unstableFrame φp z (b 0)) := by
  set S := hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {x | f x = c}
  choose r ℓ V hr hV hxV hVr hinj hpos using fun x : S ↦
    exists_orientingCoordinate hφp hφq h hf op oq hk x.property
  have hC (z : S) := surjective_trajectoryComparison hφp hφq h hf
    (ne_of_manifoldMorseIndex_eq hk) z.property.1
  have hdiff (x z : S) (hz : (z : M) ∈ V x) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (ℓ x ∘ r x) z :=
    (ℓ x).contDiff.contMDiff.contMDiffAt.comp _ (contMDiffAt_of_mem_maximalAtlas (hr x) (hVr x hz))
  refine ⟨fun x ↦ Subtype.val ⁻¹' V x, fun x ↦ ℓ x ∘ r x,
    ⟨fun x ↦ (hV x).preimage continuous_subtypeVal, hxV, fun x ↦ ?_, fun x ↦ ?_,
      fun x y z hz ↦ ?_⟩,
    fun x z hz ↦ ⟨hdiff x z hz, fun hC b hb ↦ (hpos x z ⟨hz, z.property.1⟩ hC b).1 hb⟩⟩
  · exact (ℓ x).continuous.comp_continuousOn
      ((r x).continuousOn.comp continuous_subtypeVal.continuousOn fun z hz ↦ hVr x hz)
  · exact fun z hz z' hz' hzz' ↦
      Subtype.ext (hinj x ⟨hVr x hz, z.property⟩ ⟨hVr x hz', z'.property⟩ hzz')
  · -- Both coordinates increase along a positive vector of the kernel at `z`.
    have hcard : Fintype.card (Fin 1) =
        finrank ℝ (LinearMap.ker (hX.trajectoryComparison φp φq z).toLinearMap) := by
      rw [Fintype.card_fin, finrank_ker_trajectoryComparison (hC z) hk]
    set b := (hX.trajectorySpaceOrientation φp φq op oq hk z (hC z)).someBasis hcard
    have hb := Orientation.someBasis_orientation
      (hX.trajectorySpaceOrientation φp φq op oq hk z (hC z)) hcard
    exact (eventually_nhds_subtype_iff S z (fun w ↦ (ℓ x ∘ r x) z < (ℓ x ∘ r x) w ↔
      (ℓ y ∘ r y) z < (ℓ y ∘ r y) w)).2
      (eventually_lt_iff_lt_of_mvfderiv_pos hφp hφq h hf hk z.property
        ((hdiff x z hz.1).mdifferentiableAt (by simp))
        ((hdiff y z hz.2).mdifferentiableAt (by simp)) (b 0).property
        ((hpos x z ⟨hz.1, z.property.1⟩ _ b).1 hb) ((hpos y z ⟨hz.2, z.property.1⟩ _ b).1 hb))

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
