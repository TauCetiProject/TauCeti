/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Face
import TauCeti.Geometry.Manifold.Instances.Sigma

/-!
# The once-broken trajectories form a manifold of codimension one

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a pseudo-gradient adapted
to `f` satisfying the Morse–Smale condition, and record broken trajectories on countably many
levels `c i` that avoid the critical values and are dense between any two of them. For critical
points `x` and `y`, the trajectory space `L(x, y)`
(`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpace`) is a compact space whose unbroken
trajectories form a manifold of dimension `ind x - ind y - 1`
(`IsMorseSmale.nonempty_chartedSpace_compl_morseBrokenTrajectorySpaceBoundary`), and whose
boundary `∂L(x, y)` (`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceBoundary`) is the
union of the faces, the images of the composition maps `L(x, z) × L(z, y) → L(x, y)`.

This file describes the part of the boundary made of the trajectories broken exactly once, the
union over the critical points `z` of the interiors of the faces: the concatenations at `z` of an
unbroken trajectory from `x` to `z` and an unbroken trajectory from `z` to `y`. In every index
difference:

* it is open in the boundary
  (`IsMorseSmale.isOpen_setOf_exists_mem_image_morseBrokenTrajectorySpaceComp`), as a finite union
  of the open interiors of the faces
  (`IsMorseSmale.isOpenEmbedding_morseBrokenTrajectorySpaceComp_compl_prod_compl`);
* it is the disjoint union over `z` of the products of the spaces of unbroken trajectories from
  `x` to `z` and from `z` to `y`
  (`IsMorseSmale.exists_homeomorph_sigma_setOf_exists_mem_image_morseBrokenTrajectorySpaceComp`),
  since the interior of each face misses every other face
  (`TauCeti.IsAdaptedPseudoGradient.disjoint_range_morseBrokenTrajectorySpaceComp_image`);
* it is therefore a topological manifold of dimension
  `(ind x - ind z - 1) + (ind z - ind y - 1) = ind x - ind y - 2`
  (`IsMorseSmale.nonempty_chartedSpace_setOf_exists_mem_image_morseBrokenTrajectorySpaceComp`).

Its complement in the boundary consists of the trajectories broken at least twice, the corners of
`L(x, y)`. When `ind x ≤ ind y + 3` there are only finitely many of them
(`IsMorseSmale.finite_compl_setOf_exists_mem_image_morseBrokenTrajectorySpaceComp`): a trajectory
broken twice runs through a chain of critical points whose indices drop by one at each step, and
each step is one of the finitely many rigid trajectories. So in index difference three the boundary
of the two-dimensional space `L(x, y)` is a one-dimensional manifold away from finitely many
points.

The existence theorem for representing chain systems of fundamental classes
(`TauCeti.TwistingChainSystem.exists_isRepresenting_of_subsingleton_units`) asks for the whole
boundary to be a manifold of dimension `ind x - ind y - 2`. This file supplies the charts away from
the corners; the charts at a corner need the gluing of trajectories broken several times.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `isOpen_setOf_exists_mem_image_morseBrokenTrajectorySpaceComp`: the once-broken trajectories are
  open in the boundary.
* `exists_homeomorph_sigma_setOf_exists_mem_image_morseBrokenTrajectorySpaceComp`: they form the
  disjoint union of the products of the spaces of unbroken trajectories of their two components.
* `nonempty_chartedSpace_setOf_exists_mem_image_morseBrokenTrajectorySpaceComp`: they form a
  manifold of dimension `ind x - ind y - 2`.
* `finite_compl_setOf_exists_mem_image_morseBrokenTrajectorySpaceComp`: in index difference at most
  three, only finitely many trajectories are broken more than once.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) 166 (2007), 657–722, §2 and Appendix A.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 5 (Theorem 5.2.1, the
  compactified trajectory spaces are manifolds with corners whose codimension-one strata are the
  once-broken trajectories).
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2 (the strata of the compactified spaces of flow lines).
-/

public section

open Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}

namespace IsAdaptedPseudoGradient

namespace IsMorseSmale

variable {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  {c : ι → ℝ} (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))

/-! ### The once-broken trajectories as a disjoint union -/

include h hf hc hdense in
/-- **The once-broken trajectories are open in the boundary.** The concatenations at some critical
point `z` of two unbroken trajectories form an open subset of the boundary of `L(x, y)`: the
interior of each face is open, and there are finitely many critical points. -/
theorem isOpen_setOf_exists_mem_image_morseBrokenTrajectorySpaceComp [Countable ι]
    (x y : criticalPoints 𝓘(ℝ, E) f) :
    IsOpen {w : hX.morseBrokenTrajectorySpaceBoundary c x y | ∃ z,
      (w : hX.morseBrokenTrajectorySpace c x y) ∈ hX.morseBrokenTrajectorySpaceComp hc x z y ''
        ((hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×ˢ
          (hX.morseBrokenTrajectorySpaceBoundary c z y)ᶜ)} := by
  rw [ofPred_exists]
  refine isOpen_iUnion fun z ↦ ?_
  convert (h.isOpenEmbedding_morseBrokenTrajectorySpaceComp_compl_prod_compl hc hf hdense x z y)
    |>.isOpen_range using 1
  ext w
  rw [mem_ofPred_eq, ← hX.range_morseBrokenTrajectorySpaceComp_compl_prod_compl hc]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, Subtype.ext hr⟩, fun ⟨r, hr⟩ ↦ ⟨r, congrArg Subtype.val hr⟩⟩

include h hf hc hdense in
/-- **The once-broken trajectories form a disjoint union of products.** The concatenations at
some critical point `z` of two unbroken trajectories, a subspace of the boundary of `L(x, y)`, are
homeomorphic to the disjoint union over `z` of the products of the spaces of unbroken trajectories
from `x` to `z` and from `z` to `y`, through concatenation at `z`. -/
theorem exists_homeomorph_sigma_setOf_exists_mem_image_morseBrokenTrajectorySpaceComp
    [Countable ι] (x y : criticalPoints 𝓘(ℝ, E) f) :
    ∃ Φ : (Σ z : criticalPoints 𝓘(ℝ, E) f, ↥(hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×
        ↥(hX.morseBrokenTrajectorySpaceBoundary c z y)ᶜ) ≃ₜ
      {w : hX.morseBrokenTrajectorySpaceBoundary c x y | ∃ z,
        (w : hX.morseBrokenTrajectorySpace c x y) ∈ hX.morseBrokenTrajectorySpaceComp hc x z y ''
          ((hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×ˢ
            (hX.morseBrokenTrajectorySpaceBoundary c z y)ᶜ)},
      ∀ r, (((Φ r : hX.morseBrokenTrajectorySpaceBoundary c x y) :
          hX.morseBrokenTrajectorySpace c x y)) =
        hX.morseBrokenTrajectorySpaceComp hc x r.1 y (r.2.1, r.2.2) := by
  -- Concatenation at the critical point of the summand, into the boundary.
  set F : (Σ z : criticalPoints 𝓘(ℝ, E) f, ↥(hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×
      ↥(hX.morseBrokenTrajectorySpaceBoundary c z y)ᶜ) →
      hX.morseBrokenTrajectorySpaceBoundary c x y := fun r ↦
    ⟨hX.morseBrokenTrajectorySpaceComp hc x r.1 y (r.2.1, r.2.2),
      hX.morseBrokenTrajectorySpaceComp_mem_morseBrokenTrajectorySpaceBoundary hc hdense x r.1 y
        _⟩
  have hopen (z : criticalPoints 𝓘(ℝ, E) f) :=
    h.isOpenEmbedding_morseBrokenTrajectorySpaceComp_compl_prod_compl hc hf hdense x z y
  -- Two concatenations of unbroken trajectories that agree break at the same point, and there
  -- concatenation is injective.
  have hinj : Function.Injective F := by
    rintro ⟨z, r⟩ ⟨z', r'⟩ hrr'
    have hval : hX.morseBrokenTrajectorySpaceComp hc x z y (r.1, r.2) =
        hX.morseBrokenTrajectorySpaceComp hc x z' y (r'.1, r'.2) := congrArg Subtype.val hrr'
    obtain rfl : z = z' := by
      by_contra hzz'
      exact disjoint_left.1 (hX.disjoint_range_morseBrokenTrajectorySpaceComp_image hc hdense
        (Ne.symm hzz')) ⟨_, hval.symm⟩ ⟨(r.1, r.2), ⟨r.1.property, r.2.property⟩, rfl⟩
    obtain rfl : r = r' := (hopen z).injective (Subtype.ext hval)
    rfl
  have hF : IsOpenEmbedding F :=
    .of_continuous_injective_isOpenMap (continuous_sigma fun z ↦ (hopen z).continuous) hinj
      (isOpenMap_sigma.2 fun z ↦ (hopen z).isOpenMap)
  have hrange : range F = {w : hX.morseBrokenTrajectorySpaceBoundary c x y | ∃ z,
      (w : hX.morseBrokenTrajectorySpace c x y) ∈ hX.morseBrokenTrajectorySpaceComp hc x z y ''
        ((hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×ˢ
          (hX.morseBrokenTrajectorySpaceBoundary c z y)ᶜ)} := by
    ext w
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨z, r⟩, rfl⟩
      exact ⟨z, (r.1, r.2), ⟨r.1.property, r.2.property⟩, rfl⟩
    · rintro ⟨z, p, ⟨h₁, h₂⟩, hp⟩
      exact ⟨⟨z, ⟨p.1, h₁⟩, ⟨p.2, h₂⟩⟩, Subtype.ext hp⟩
  exact ⟨hF.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange), fun r ↦ rfl⟩

/-! ### Charts -/

include h hf hc hdense in
/-- The product of the spaces of unbroken trajectories from `x` to `z` and from `z` to `y` is a
manifold of dimension `ind x - ind y - 2`. When it is empty every dimension serves. -/
private theorem nonempty_chartedSpace_compl_prod_compl [Countable ι]
    {x z y : criticalPoints 𝓘(ℝ, E) f} {d : ℕ}
    (hd : manifoldMorseIndex 𝓘(ℝ, E) f y + 1 < manifoldMorseIndex 𝓘(ℝ, E) f x →
      d + manifoldMorseIndex 𝓘(ℝ, E) f y + 2 = manifoldMorseIndex 𝓘(ℝ, E) f x) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d))
      (↥(hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×
        ↥(hX.morseBrokenTrajectorySpaceBoundary c z y)ᶜ)) := by
  rcases isEmpty_or_nonempty (↥(hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×
      ↥(hX.morseBrokenTrajectorySpaceBoundary c z y)ᶜ) with hP | ⟨a, b⟩
  · exact ⟨ChartedSpace.empty _ _⟩
  -- Both factors are nonempty, so the index drops along each of them.
  have hxz := h.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf a.val.property
  have hzy := h.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf b.val.property
  have hd' := hd (by omega)
  set d₁ := manifoldMorseIndex 𝓘(ℝ, E) f x - manifoldMorseIndex 𝓘(ℝ, E) f z - 1
  set d₂ := manifoldMorseIndex 𝓘(ℝ, E) f z - manifoldMorseIndex 𝓘(ℝ, E) f y - 1
  obtain ⟨C₁⟩ := h.nonempty_chartedSpace_compl_morseBrokenTrajectorySpaceBoundary hf hc hdense
    (x := x) (y := z) (d := d₁) fun _ ↦ by omega
  obtain ⟨C₂⟩ := h.nonempty_chartedSpace_compl_morseBrokenTrajectorySpaceBoundary hf hc hdense
    (x := z) (y := y) (d := d₂) fun _ ↦ by omega
  -- The product is charted on `ℝ^d₁ × ℝ^d₂`, which is a copy of `ℝ^d`.
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin]
    omega
  let := C₁
  let := C₂
  let : ChartedSpace (EuclideanSpace ℝ (Fin d))
      (ModelProd (EuclideanSpace ℝ (Fin d₁)) (EuclideanSpace ℝ (Fin d₂))) :=
    (ContinuousLinearEquiv.ofFinrankEq hdim).toHomeomorph.chartedSpace
  exact ⟨ChartedSpace.comp (EuclideanSpace ℝ (Fin d))
    (ModelProd (EuclideanSpace ℝ (Fin d₁)) (EuclideanSpace ℝ (Fin d₂))) _⟩

include h hf hc hdense in
/-- **The once-broken trajectories form a manifold of dimension `ind x - ind y - 2`.** For countably
many levels, dense between the critical values and none of which is a critical value, the
concatenations at some critical point `z` of two unbroken trajectories, a subspace of the boundary
of `L(x, y)`, form a topological manifold modelled on `ℝᵈ`, `d + ind y + 2 = ind x`. It is the
disjoint union over `z` of products of manifolds of dimensions `ind x - ind z - 1` and
`ind z - ind y - 1`. When `ind x ≤ ind y + 1` it is empty, and every `d` serves. -/
theorem nonempty_chartedSpace_setOf_exists_mem_image_morseBrokenTrajectorySpaceComp [Countable ι]
    {x y : criticalPoints 𝓘(ℝ, E) f} {d : ℕ}
    (hd : manifoldMorseIndex 𝓘(ℝ, E) f y + 1 < manifoldMorseIndex 𝓘(ℝ, E) f x →
      d + manifoldMorseIndex 𝓘(ℝ, E) f y + 2 = manifoldMorseIndex 𝓘(ℝ, E) f x) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d))
      {w : hX.morseBrokenTrajectorySpaceBoundary c x y | ∃ z,
        (w : hX.morseBrokenTrajectorySpace c x y) ∈ hX.morseBrokenTrajectorySpaceComp hc x z y ''
          ((hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×ˢ
            (hX.morseBrokenTrajectorySpaceBoundary c z y)ᶜ)}) := by
  obtain ⟨Φ, -⟩ :=
    h.exists_homeomorph_sigma_setOf_exists_mem_image_morseBrokenTrajectorySpaceComp hf hc hdense
      x y
  let C (z : criticalPoints 𝓘(ℝ, E) f) := (h.nonempty_chartedSpace_compl_prod_compl hf hc hdense
    (x := x) (z := z) (y := y) hd).some
  exact ⟨Φ.chartedSpace⟩

/-! ### The corners in index difference three -/

include h hf hc hdense in
/-- **In index difference at most three, finitely many trajectories break more than once.** For
countably many levels, dense between the critical values and none of which is a critical value,
if `ind x ≤ ind y + 3` then only finitely many points of the boundary of `L(x, y)` are not the
concatenation of two unbroken trajectories: these corners are concatenations of rigid trajectories
along chains of critical points whose index drops by one at each step. -/
theorem finite_compl_setOf_exists_mem_image_morseBrokenTrajectorySpaceComp [Countable ι]
    {x y : criticalPoints 𝓘(ℝ, E) f}
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x ≤ manifoldMorseIndex 𝓘(ℝ, E) f y + 3) :
    {w : hX.morseBrokenTrajectorySpaceBoundary c x y | ∃ z,
      (w : hX.morseBrokenTrajectorySpace c x y) ∈ hX.morseBrokenTrajectorySpaceComp hc x z y ''
        ((hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×ˢ
          (hX.morseBrokenTrajectorySpaceBoundary c z y)ᶜ)}ᶜ.Finite := by
  have := hf.finite_criticalPoints.to_subtype
  have hcrit (z : criticalPoints 𝓘(ℝ, E) f) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f z = 0 :=
    mem_criticalPoints_iff_mfderiv_eq_zero.1 z.property
  -- The candidates: concatenations at `z` of a trajectory from `x` to `z` with a broken one from
  -- `z` to `y`, for `ind x = ind z + 1` and `ind z = ind y + 2`.
  set S : Set (hX.morseBrokenTrajectorySpaceBoundary c x y) := ⋃ z : criticalPoints 𝓘(ℝ, E) f,
    ⋃ (_ : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f z + 1 ∧
        manifoldMorseIndex 𝓘(ℝ, E) f z = manifoldMorseIndex 𝓘(ℝ, E) f y + 2),
      (fun p : hX.morseBrokenTrajectorySpace c x z × hX.morseBrokenTrajectorySpaceBoundary c z y ↦
        (⟨hX.morseBrokenTrajectorySpaceComp hc x z y (p.1, p.2),
          hX.morseBrokenTrajectorySpaceComp_mem_morseBrokenTrajectorySpaceBoundary hc hdense
            x z y _⟩ : hX.morseBrokenTrajectorySpaceBoundary c x y)) '' univ
  refine Set.Finite.subset (s := S) (finite_iUnion fun z ↦ finite_iUnion fun hz ↦ ?_) ?_
  · -- Both factors are finite: rigid trajectories, and a compact discrete boundary.
    have h₁ : Finite (hX.morseBrokenTrajectorySpace c x z) :=
      (h.finite_morseBrokenTrajectorySpace hf (hcrit x) (hcrit z) hz.1).to_subtype
    have : CompactSpace (hX.morseBrokenTrajectorySpace c z y) :=
      h.compactSpace_morseBrokenTrajectorySpace hf hc z y
    have : CompactSpace (hX.morseBrokenTrajectorySpaceBoundary c z y) :=
      isCompact_iff_compactSpace.1
        (h.isClosed_morseBrokenTrajectorySpaceBoundary hf hc hdense z y).isCompact
    have : DiscreteTopology (hX.morseBrokenTrajectorySpaceBoundary c z y) :=
      h.discreteTopology_morseBrokenTrajectorySpaceBoundary hc hf hdense hz.2.le
    have h₂ : Finite (hX.morseBrokenTrajectorySpaceBoundary c z y) :=
      finite_of_compact_of_discrete
    exact Set.finite_univ.image _
  -- A point that is not broken exactly once breaks first at `z` and again after `z`.
  intro w hw
  rw [mem_compl_iff, mem_ofPred_eq, not_exists] at hw
  obtain ⟨z, a, b, ha, hab⟩ :=
    hX.exists_morseBrokenTrajectorySpaceComp_eq_of_mem_morseBrokenTrajectorySpaceBoundary hc
      w.property
  have hb : b ∈ hX.morseBrokenTrajectorySpaceBoundary c z y := by
    by_contra hb
    exact hw z ⟨(a, b), ⟨ha, hb⟩, hab⟩
  have hxz := h.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf a.property
  -- A nonempty boundary needs an index drop of at least two.
  have hzy : manifoldMorseIndex 𝓘(ℝ, E) f y + 1 < manifoldMorseIndex 𝓘(ℝ, E) f z := by
    by_contra hle
    rw [h.morseBrokenTrajectorySpaceBoundary_eq_empty hf (hcrit z) (hcrit y) (by omega)] at hb
    exact hb
  exact mem_iUnion.2 ⟨z, mem_iUnion.2 ⟨⟨by omega, by omega⟩, ⟨(a, ⟨b, hb⟩), mem_univ _,
    Subtype.ext hab⟩⟩⟩

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
