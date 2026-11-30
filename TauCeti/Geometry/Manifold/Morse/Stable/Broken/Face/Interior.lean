/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Face.Basic
import TauCeti.Geometry.Manifold.Instances.EuclideanProd
import TauCeti.Geometry.Manifold.Instances.Sigma
import TauCeti.Geometry.Manifold.ModelTransport.Finrank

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

This file describes the part of the boundary made of the trajectories broken exactly once
(`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceFaceInterior`), the union over the
critical points `z` of the interiors of the faces: the concatenations at `z` of an unbroken
trajectory from `x` to `z` and an unbroken trajectory from `z` to `y`. In every index difference:

* it is open in the boundary
  (`IsMorseSmale.isOpen_morseBrokenTrajectorySpaceFaceInterior`), as the union of the
  open interiors of the faces
  (`IsMorseSmale.isOpenEmbedding_morseBrokenTrajectorySpaceComp_compl_prod_compl`);
* it is the disjoint union over `z` of the products of the spaces of unbroken trajectories from
  `x` to `z` and from `z` to `y`
  (`IsMorseSmale.exists_homeomorph_sigma_morseBrokenTrajectorySpaceFaceInterior`),
  since the interior of each face misses every other face
  (`TauCeti.IsAdaptedPseudoGradient.disjoint_range_morseBrokenTrajectorySpaceComp_image`);
* it is therefore a topological manifold of dimension
  `(ind x - ind z - 1) + (ind z - ind y - 1) = ind x - ind y - 2`
  (`IsMorseSmale.nonempty_chartedSpace_morseBrokenTrajectorySpaceFaceInterior`).

Its complement in the boundary consists of the trajectories broken at least twice, the corners of
`L(x, y)`. When `ind x ≤ ind y + 3` there are only finitely many of them
(`IsMorseSmale.finite_compl_morseBrokenTrajectorySpaceFaceInterior`): a trajectory
broken twice runs through a chain of critical points whose indices drop by one at each step, and
each step is one of the finitely many rigid trajectories. So in index difference three the boundary
of the two-dimensional space `L(x, y)` is a one-dimensional manifold away from finitely many
points.

The existence theorem for representing chain systems of fundamental classes
(`TauCeti.TwistingChainSystem.exists_isRepresenting_of_subsingleton_units`) asks for the whole
boundary to be a manifold of dimension `ind x - ind y - 2`. This file supplies the charts away from
the corners. In index difference three the corners are where two faces meet, and the collars of the
index-two spaces chart them
(`IsMorseSmale.nonempty_chartedSpace_morseBrokenTrajectorySpaceBoundary`, in
`TauCeti.Geometry.Manifold.Morse.Stable.Broken.Face.Corner`); in higher index differences the
charts at a corner need the gluing of trajectories broken several times.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `isOpen_morseBrokenTrajectorySpaceFaceInterior`: the once-broken trajectories are
  open in the boundary.
* `exists_homeomorph_sigma_morseBrokenTrajectorySpaceFaceInterior`: they form the
  disjoint union of the products of the spaces of unbroken trajectories of their two components.
* `nonempty_chartedSpace_morseBrokenTrajectorySpaceFaceInterior`: they form a
  manifold of dimension `ind x - ind y - 2`.
* `exists_morseBrokenTrajectorySpaceComp_eq_of_notMem_morseBrokenTrajectorySpaceFaceInterior`: a
  trajectory broken more than once is the concatenation of an unbroken and a broken trajectory.
* `finite_compl_morseBrokenTrajectorySpaceFaceInterior`: in index difference at most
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
/-- Concatenation at the critical point of the summand is an open embedding of the disjoint union
over `z` of the products of the spaces of unbroken trajectories from `x` to `z` and from `z` to `y`
into the boundary of `L(x, y)`, with range the once-broken trajectories. -/
private theorem exists_isOpenEmbedding_sigma_compl_prod_compl [Countable ι]
    (x y : criticalPoints 𝓘(ℝ, E) f) :
    ∃ F : (Σ z : criticalPoints 𝓘(ℝ, E) f, ↥(hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×
        ↥(hX.morseBrokenTrajectorySpaceBoundary c z y)ᶜ) →
      hX.morseBrokenTrajectorySpaceBoundary c x y,
      IsOpenEmbedding F ∧ range F = hX.morseBrokenTrajectorySpaceFaceInterior hc x y ∧
        ∀ r, (F r : hX.morseBrokenTrajectorySpace c x y) =
          hX.morseBrokenTrajectorySpaceComp hc x r.1 y (r.2.1, r.2.2) := by
  have hopen (z : criticalPoints 𝓘(ℝ, E) f) :=
    h.isOpenEmbedding_morseBrokenTrajectorySpaceComp_compl_prod_compl hc hf hdense x z y
  refine ⟨fun r ↦ ⟨hX.morseBrokenTrajectorySpaceComp hc x r.1 y (r.2.1, r.2.2),
    hX.morseBrokenTrajectorySpaceComp_mem_morseBrokenTrajectorySpaceBoundary hc hdense x r.1 y
      _⟩, .of_continuous_injective_isOpenMap (continuous_sigma fun z ↦ (hopen z).continuous)
      ?_ (isOpenMap_sigma.2 fun z ↦ (hopen z).isOpenMap), ?_, fun r ↦ rfl⟩
  · -- Two concatenations of unbroken trajectories that agree break at the same point, and there
    -- concatenation is injective.
    rintro ⟨z, r⟩ ⟨z', r'⟩ hrr'
    have hval : hX.morseBrokenTrajectorySpaceComp hc x z y (r.1, r.2) =
        hX.morseBrokenTrajectorySpaceComp hc x z' y (r'.1, r'.2) := congrArg Subtype.val hrr'
    obtain rfl : z = z' := by
      by_contra hzz'
      exact disjoint_left.1 (hX.disjoint_range_morseBrokenTrajectorySpaceComp_image hc hdense
        (Ne.symm hzz')) ⟨_, hval.symm⟩ ⟨(r.1, r.2), ⟨r.1.property, r.2.property⟩, rfl⟩
    obtain rfl : r = r' := (hopen z).injective (Subtype.ext hval)
    rfl
  · ext w
    rw [mem_morseBrokenTrajectorySpaceFaceInterior]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨z, r⟩, rfl⟩
      exact ⟨z, r.1, r.2, r.1.property, r.2.property, rfl⟩
    · rintro ⟨z, a, b, ha, hb, hab⟩
      exact ⟨⟨z, ⟨a, ha⟩, ⟨b, hb⟩⟩, Subtype.ext hab⟩

include h hf hc hdense in
/-- **The once-broken trajectories are open in the boundary.** The concatenations at some critical
point `z` of two unbroken trajectories form an open subset of the boundary of `L(x, y)`: they are
the union of the interiors of the faces, each of which is open. -/
theorem isOpen_morseBrokenTrajectorySpaceFaceInterior [Countable ι]
    (x y : criticalPoints 𝓘(ℝ, E) f) :
    IsOpen (hX.morseBrokenTrajectorySpaceFaceInterior hc x y) := by
  obtain ⟨F, hF, hrange, -⟩ := h.exists_isOpenEmbedding_sigma_compl_prod_compl hf hc hdense x y
  exact hrange ▸ hF.isOpen_range

include h hf hc hdense in
/-- **The once-broken trajectories form a disjoint union of products.** The concatenations at
some critical point `z` of two unbroken trajectories, a subspace of the boundary of `L(x, y)`, are
homeomorphic to the disjoint union over `z` of the products of the spaces of unbroken trajectories
from `x` to `z` and from `z` to `y`, through concatenation at `z`. -/
theorem exists_homeomorph_sigma_morseBrokenTrajectorySpaceFaceInterior
    [Countable ι] (x y : criticalPoints 𝓘(ℝ, E) f) :
    ∃ Φ : (Σ z : criticalPoints 𝓘(ℝ, E) f, ↥(hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×
        ↥(hX.morseBrokenTrajectorySpaceBoundary c z y)ᶜ) ≃ₜ
      hX.morseBrokenTrajectorySpaceFaceInterior hc x y,
      ∀ r, (((Φ r : hX.morseBrokenTrajectorySpaceBoundary c x y) :
          hX.morseBrokenTrajectorySpace c x y)) =
        hX.morseBrokenTrajectorySpaceComp hc x r.1 y (r.2.1, r.2.2) := by
  obtain ⟨F, hF, hrange, hFr⟩ := h.exists_isOpenEmbedding_sigma_compl_prod_compl hf hc hdense x y
  exact ⟨hF.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange), hFr⟩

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
  -- The product is charted on `ℝ^(d₁ + d₂)`, which is a copy of `ℝ^d`.
  let := C₁
  let := C₂
  let := prodEuclideanChartedSpace (𝕜 := ℝ) (n := d₁) (m := d₂)
    (M := ↥(hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ)
    (N := ↥(hX.morseBrokenTrajectorySpaceBoundary c z y)ᶜ)
  exact ⟨ChartedSpace.ofFinrankEq (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin (d₁ + d₂))) _
    (by simp only [finrank_euclideanSpace_fin]; omega)⟩

include h hf hc hdense in
/-- **The once-broken trajectories form a manifold of dimension `ind x - ind y - 2`.** For countably
many levels, dense between the critical values and none of which is a critical value, the
concatenations at some critical point `z` of two unbroken trajectories, a subspace of the boundary
of `L(x, y)`, form a topological manifold modelled on `ℝᵈ`, `d + ind y + 2 = ind x`. It is the
disjoint union over `z` of products of manifolds of dimensions `ind x - ind z - 1` and
`ind z - ind y - 1`. When `ind x ≤ ind y + 1` it is empty, and every `d` serves. -/
theorem nonempty_chartedSpace_morseBrokenTrajectorySpaceFaceInterior [Countable ι]
    {x y : criticalPoints 𝓘(ℝ, E) f} {d : ℕ}
    (hd : manifoldMorseIndex 𝓘(ℝ, E) f y + 1 < manifoldMorseIndex 𝓘(ℝ, E) f x →
      d + manifoldMorseIndex 𝓘(ℝ, E) f y + 2 = manifoldMorseIndex 𝓘(ℝ, E) f x) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d))
      (hX.morseBrokenTrajectorySpaceFaceInterior hc x y)) := by
  obtain ⟨Φ, -⟩ :=
    h.exists_homeomorph_sigma_morseBrokenTrajectorySpaceFaceInterior hf hc hdense x y
  -- Chart each summand on `ℝ^d`; these instances give the disjoint union its charts
  -- (`ChartedSpace.sigma`), which `Φ` transports to the once-broken trajectories.
  let : ∀ z : criticalPoints 𝓘(ℝ, E) f, ChartedSpace (EuclideanSpace ℝ (Fin d))
      (↥(hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×
        ↥(hX.morseBrokenTrajectorySpaceBoundary c z y)ᶜ) := fun z ↦
    (h.nonempty_chartedSpace_compl_prod_compl hf hc hdense hd).some
  exact ⟨Φ.chartedSpace⟩

/-! ### The corners in index difference three -/

include h hf in
/-- **A trajectory broken more than once breaks first at `z` and again after `z`.** A boundary point
of `L(x, y)` that is not the concatenation of two unbroken trajectories is the concatenation `a ⋆ u`
at a critical point `z` of an unbroken trajectory `a` from `x` to `z` and a broken one `u` from `z`
to `y`, so that `ind y + 1 < ind z < ind x`. -/
theorem exists_morseBrokenTrajectorySpaceComp_eq_of_notMem_morseBrokenTrajectorySpaceFaceInterior
    {x y : criticalPoints 𝓘(ℝ, E) f} {w : hX.morseBrokenTrajectorySpaceBoundary c x y}
    (hw : w ∉ hX.morseBrokenTrajectorySpaceFaceInterior hc x y) :
    ∃ (z : criticalPoints 𝓘(ℝ, E) f) (a : hX.morseBrokenTrajectorySpace c x z)
      (u : hX.morseBrokenTrajectorySpace c z y),
      manifoldMorseIndex 𝓘(ℝ, E) f z < manifoldMorseIndex 𝓘(ℝ, E) f x ∧
      manifoldMorseIndex 𝓘(ℝ, E) f y + 1 < manifoldMorseIndex 𝓘(ℝ, E) f z ∧
      a ∉ hX.morseBrokenTrajectorySpaceBoundary c x z ∧
      u ∈ hX.morseBrokenTrajectorySpaceBoundary c z y ∧
      hX.morseBrokenTrajectorySpaceComp hc x z y (a, u) = w := by
  obtain ⟨z, a, u, ha, hau⟩ :=
    hX.exists_morseBrokenTrajectorySpaceComp_eq_of_mem_morseBrokenTrajectorySpaceBoundary hc
      w.property
  -- The second factor is broken, since `w` is not broken exactly once.
  have hu : u ∈ hX.morseBrokenTrajectorySpaceBoundary c z y := by
    by_contra hu
    rw [mem_morseBrokenTrajectorySpaceFaceInterior] at hw
    exact hw ⟨z, a, u, ha, hu, hau⟩
  -- A nonempty boundary needs an index drop of at least two.
  have hzy : manifoldMorseIndex 𝓘(ℝ, E) f y + 1 < manifoldMorseIndex 𝓘(ℝ, E) f z := by
    by_contra hle
    rw [h.morseBrokenTrajectorySpaceBoundary_eq_empty hf
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 z.property)
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 y.property) (by omega)] at hu
    exact hu
  exact ⟨z, a, u, h.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf a.property, hzy, ha,
    hu, hau⟩

include h hf hc hdense in
/-- **In index difference at most three, finitely many trajectories break more than once.** For
countably many levels, dense between the critical values and none of which is a critical value,
if `ind x ≤ ind y + 3` then only finitely many points of the boundary of `L(x, y)` are not the
concatenation of two unbroken trajectories: these corners are concatenations of rigid trajectories
along chains of critical points whose index drops by one at each step. -/
theorem finite_compl_morseBrokenTrajectorySpaceFaceInterior [Countable ι]
    {x y : criticalPoints 𝓘(ℝ, E) f}
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x ≤ manifoldMorseIndex 𝓘(ℝ, E) f y + 3) :
    (hX.morseBrokenTrajectorySpaceFaceInterior hc x y)ᶜ.Finite := by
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
  · -- Both factors are finite: rigid trajectories, and a boundary in index difference two.
    have h₁ : Finite (hX.morseBrokenTrajectorySpace c x z) :=
      (h.finite_morseBrokenTrajectorySpace hf (hcrit x) (hcrit z) hz.1).to_subtype
    have h₂ : Finite (hX.morseBrokenTrajectorySpaceBoundary c z y) :=
      (h.finite_morseBrokenTrajectorySpaceBoundary hc hf hdense hz.2.le).to_subtype
    exact Set.finite_univ.image _
  -- A point that is not broken exactly once breaks first at `z` and again after `z`.
  intro w hw
  obtain ⟨z, a, b, hxz, hzy, -, hb, hab⟩ :=
    h.exists_morseBrokenTrajectorySpaceComp_eq_of_notMem_morseBrokenTrajectorySpaceFaceInterior
      hf hc hw
  exact mem_iUnion.2 ⟨z, mem_iUnion.2 ⟨⟨by omega, by omega⟩, ⟨(a, ⟨b, hb⟩), mem_univ _,
    Subtype.ext hab⟩⟩⟩

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
