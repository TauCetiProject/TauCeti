/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Boundary.Basic
import TauCeti.Data.Set.Prod
import TauCeti.Geometry.Manifold.Morse.Stable.Stratum
import TauCeti.Topology.Maps.IsEmbedding
import TauCeti.Topology.Order.OrderClosed

/-!
# The faces of the spaces of broken trajectories

Let `f` be a Morse function on a compact boundaryless manifold `M`, with an adapted
pseudo-gradient `X`, and record broken trajectories on the levels of a family `c` that avoids the
critical values of `f` and is dense between any two of them. The trajectory space `L(x, y)` from a
critical point `x` to a critical point `y`
(`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpace`) has the boundary `∂L(x, y)` of
the broken trajectories that are not unbroken, and concatenation at a critical point `z` gives
the composition maps `L(x, z) × L(z, y) → L(x, y)`
(`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceComp`). This file shows that the
boundary is assembled from faces, the images of these maps, in the way that representing chain
systems of fundamental classes require
(`TauCeti.TwistingChainSystem.exists_isRepresenting_of_subsingleton_units`), refining the
point-set facts of `TauCeti.Geometry.Manifold.Morse.Stable.Broken.Boundary.Basic`.

* Every point of `∂L(x, y)` is the concatenation, at its first break `z`, of an unbroken
  trajectory and a broken one
  (`exists_morseBrokenTrajectorySpaceComp_eq_of_mem_morseBrokenTrajectorySpaceBoundary`
  in `IsAdaptedPseudoGradient`), and at its last break of a broken trajectory and an unbroken one
  (`exists_last_morseBrokenTrajectorySpaceComp_eq_of_mem_morseBrokenTrajectorySpaceBoundary`),
  refining
  `TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceBoundary_eq_iUnion_range`. This first
  break is unique (`TauCeti.IsAdaptedPseudoGradient.eq_of_morseBrokenTrajectorySpaceComp_eq`), so a
  corner `a ⋆ (r ⋆ b)`, broken at `z₁` and `z₂` into unbroken trajectories, lies on the faces of
  `z₁` and `z₂` only
  (`TauCeti.IsAdaptedPseudoGradient.eq_or_eq_of_morseBrokenTrajectorySpaceComp_eq`).
* Concatenation at any point `z` whose value is not a level is an embedding
  (`TauCeti.IsAdaptedPseudoGradient.isEmbedding_morseBrokenTrajectorySpaceConcat`): restricting a
  record to the levels above and below `f z` recovers its two factors. In particular, so are the
  composition maps (`TauCeti.IsAdaptedPseudoGradient.isEmbedding_morseBrokenTrajectorySpaceComp`).
* The *interior* of the face at `z`, made of the concatenations of two unbroken trajectories, meets
  no face of another critical point
  (`TauCeti.IsAdaptedPseudoGradient.disjoint_range_morseBrokenTrajectorySpaceComp_image`), and
  it is exactly the part of the boundary outside these other faces
  (`TauCeti.IsAdaptedPseudoGradient.image_morseBrokenTrajectorySpaceComp_compl_prod_compl`).

Under the Morse–Smale condition and on countably many levels:

* the Morse index drops from `x` to `y` whenever `L(x, y)` is nonempty
  (`IsMorseSmale.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace`);
* the trajectory spaces are compact (`IsMorseSmale.compactSpace_morseBrokenTrajectorySpace`), so
  the faces are closed (`IsMorseSmale.isClosed_range_morseBrokenTrajectorySpaceComp`);
* concatenation at `z` is an open embedding of the product of the spaces of unbroken trajectories
  into the boundary
  (`IsMorseSmale.isOpenEmbedding_morseBrokenTrajectorySpaceComp_compl_prod_compl`);
* near a corner, the boundary lies in the parts of the two faces through it near the corner
  (`IsMorseSmale.exists_isOpen_forall_mem_image_corner`);
* the interiors of the faces, whose union is the set of once-broken trajectories
  (`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceFaceInterior`), are dense in the
  boundary (`IsMorseSmale.dense_morseBrokenTrajectorySpaceFaceInterior`), since a broken
  trajectory is a limit of unbroken ones
  (`IsMorseSmale.morseBrokenTrajectoryRecords_subset_closure`).

With the unbroken trajectories as the interiors `N x y`, the facts above are the
hypotheses `hj`, `hιj`, `hU` and `hUι` of
`TauCeti.TwistingChainSystem.exists_isRepresenting_of_subsingleton_units` for the trajectory
spaces, and `hUA` follows from the injectivity of concatenation. Of its other hypotheses, the
charts on the unbroken trajectories hold in every index difference
(`IsMorseSmale.nonempty_chartedSpace_compl_morseBrokenTrajectorySpaceBoundary`, in
`TauCeti.Geometry.Manifold.Morse.Stable.Broken.Boundary.Basic`), the charts on the boundary hold in
index difference at most three, and its collar in index difference at most two. In index difference
at most two:

* the boundary is empty when `ind x ≤ ind y + 1`
  (`IsMorseSmale.morseBrokenTrajectorySpaceBoundary_eq_empty`, in
  `TauCeti.Geometry.Manifold.Morse.Stable.Broken.TrajectorySpace`), since then every broken
  trajectory is unbroken;
* when `ind x ≤ ind y + 2`, every broken trajectory breaks once, into two unbroken trajectories
  (`IsMorseSmale.exists_morseBrokenTrajectorySpaceComp_eq_of_le_add_two`), and the boundary is
  discrete (`IsMorseSmale.discreteTopology_morseBrokenTrajectorySpaceBoundary`) and finite
  (`IsMorseSmale.finite_morseBrokenTrajectorySpaceBoundary`);
* the boundary is collared, in fact in every index difference
  (`IsMorseSmale.isCollared_morseBrokenTrajectorySpaceBoundary`, in
  `TauCeti.Geometry.Manifold.Morse.Stable.Broken.Collar`).

`TauCeti.Geometry.Manifold.Morse.Stable.Broken.Representing` puts these together into
representing chain systems in index difference at most two. In index difference three the boundary
is still a manifold at its corners, where two faces meet, charted by the collars of the index-two
spaces (`IsMorseSmale.nonempty_chartedSpace_morseBrokenTrajectorySpaceBoundary`, in
`TauCeti.Geometry.Manifold.Morse.Stable.Broken.Face.Corner`). Its charts
beyond index difference three are not proved here. The trajectory space itself has corner charts at
every trajectory (`IsMorseSmale.exists_homeomorph_cornerBall_morseBrokenTrajectorySpace`, in
`TauCeti.Geometry.Manifold.Morse.Stable.Broken.Corner.Chart`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `exists_morseBrokenTrajectorySpaceComp_eq_of_mem_morseBrokenTrajectorySpaceBoundary`: the
  first break of a broken trajectory.
* `exists_last_morseBrokenTrajectorySpaceComp_eq_of_mem_morseBrokenTrajectorySpaceBoundary`: the
  last break of a broken trajectory.
* `eq_of_morseBrokenTrajectorySpaceComp_eq`: the first break is unique.
* `eq_or_eq_of_morseBrokenTrajectorySpaceComp_eq`: a corner lies only on the faces of its two
  breaks.
* `mem_range_morseBrokenTrajectorySpaceComp_of_fst`,
  `mem_range_morseBrokenTrajectorySpaceComp_of_snd`: a break of a factor is a break of the
  concatenation.
* `isEmbedding_morseBrokenTrajectorySpaceConcat`, `isEmbedding_morseBrokenTrajectorySpaceComp`:
  concatenation is an embedding.
* `image_morseBrokenTrajectorySpaceComp_compl_prod_compl`: the interior of a face.
* `morseBrokenTrajectorySpaceFaceInterior`, `mem_morseBrokenTrajectorySpaceFaceInterior`: the
  once-broken trajectories, the union of the interiors of the faces.
* `IsMorseSmale.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace`: the index drops.
* `IsMorseSmale.isClosed_range_morseBrokenTrajectorySpaceComp`: the faces are closed.
* `IsMorseSmale.isOpenEmbedding_morseBrokenTrajectorySpaceComp_compl_prod_compl`: the interiors
  of the faces are open in the boundary.
* `IsMorseSmale.dense_compl_morseBrokenTrajectorySpaceBoundary`: the unbroken trajectories are
  dense in the space of broken trajectories.
* `IsMorseSmale.dense_morseBrokenTrajectorySpaceFaceInterior`: the interiors of the faces are dense
  in the boundary.
* `IsMorseSmale.exists_isOpen_forall_mem_image_corner`: near a corner, the boundary lies near the
  corner in the two faces through it.
* `IsMorseSmale.exists_morseBrokenTrajectorySpaceComp_eq_of_le_add_two`: in index difference at
  most two, a broken trajectory breaks once, into two unbroken trajectories.
* `IsMorseSmale.discreteTopology_morseBrokenTrajectorySpaceBoundary`: the broken trajectories form
  a discrete space in index difference at most two.
* `IsMorseSmale.finite_morseBrokenTrajectorySpaceBoundary`: there are finitely many of them in
  index difference at most two.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) 166 (2007), 657–722, §2 and Appendix A.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 5.
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 3 (spaces of broken trajectories).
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

variable (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ}
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)

/-! ### The first and last breaks of a broken trajectory -/

include hc in
/-- **A broken trajectory breaks first at a critical point.** A point of the boundary of the
trajectory space from `x` to `y` is the concatenation, at some critical point `z`, of an unbroken
trajectory from `x` to `z` and a broken trajectory from `z` to `y`: the point `z` is the end of the
first component. -/
theorem exists_morseBrokenTrajectorySpaceComp_eq_of_mem_morseBrokenTrajectorySpaceBoundary
    {x y : criticalPoints 𝓘(ℝ, E) f} {w : hX.morseBrokenTrajectorySpace c x y}
    (hw : w ∈ hX.morseBrokenTrajectorySpaceBoundary c x y) :
    ∃ (z : criticalPoints 𝓘(ℝ, E) f) (a : hX.morseBrokenTrajectorySpace c x z)
      (b : hX.morseBrokenTrajectorySpace c z y),
      a ∉ hX.morseBrokenTrajectorySpaceBoundary c x z ∧
        hX.morseBrokenTrajectorySpaceComp hc x z y (a, b) = w := by
  obtain ⟨hxy, hw'⟩ := mem_morseBrokenTrajectorySpace.1 w.property
  obtain ⟨k, xs, zs, hx0, hxk, hxc, hxne, hzs, hrec⟩ :=
    hX.mem_morseBrokenTrajectoryRecords.1 hw'
  obtain _ | _ | k := k
  · -- A broken trajectory with no component joins a point to itself.
    exact absurd (hx0.symm.trans hxk) hxy
  · -- A broken trajectory with one component is unbroken.
    exact absurd (hX.mem_morseTrajectoryRecords_of_chain hx0 hxk hzs hrec fun i ↦ i.property)
      (mem_morseBrokenTrajectorySpaceBoundary.1 hw)
  -- The first component runs from `x` to `z = xs 1`, the others from `z` to `y`.
  have hanti := hX.strictAnti_apply_of_chain hxne hzs
  have hzx : f (xs 1) < f x := hx0 ▸ hanti (by simp)
  have hyz : f y < f (xs 1) := hxk ▸ hanti (by simp [Fin.lt_def])
  have hzcrit : xs 1 ∈ criticalPoints 𝓘(ℝ, E) f :=
    mem_criticalPoints_iff_mfderiv_eq_zero.2 (hxc 1)
  set z : criticalPoints 𝓘(ℝ, E) f := ⟨xs 1, hzcrit⟩
  have hxz : (x : M) ≠ z := fun h ↦ hzx.ne' (congrArg f h)
  have hzy : (z : M) ≠ y := fun h ↦ hyz.ne' (congrArg f h)
  -- The part of the record above the level of `z` records an unbroken trajectory.
  have ha :
      (fun i : c ⁻¹' Ioo (f z) (f x) ↦ w.val ⟨i, hyz.trans i.property.1, i.property.2⟩) ∈
      hX.morseTrajectoryRecords x z ((c ⁻¹' Ioo (f z) (f x)).domRestrict c) :=
    hX.mem_morseTrajectoryRecords_of_chain hx0 rfl hzs (fun i ↦ hrec _) fun i ↦ i.property
  -- The part below the level of `z` records the broken trajectory through `xs 1, …, xs (k + 2)`.
  have hb :
      (fun i : c ⁻¹' Ioo (f y) (f z) ↦ w.val ⟨i, i.property.1, i.property.2.trans hzx⟩) ∈
      hX.morseBrokenTrajectoryRecords z y ((c ⁻¹' Ioo (f y) (f z)).domRestrict c) :=
    hX.mem_morseBrokenTrajectoryRecords_of_chain rfl hxk hxc hxne hzs (fun i ↦ hrec _)
      fun i ↦ i.property.2
  refine ⟨z, ⟨_, mem_morseBrokenTrajectorySpace.2 ⟨hxz,
    hX.morseTrajectoryRecords_subset_morseBrokenTrajectoryRecords
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 x.property) (hxc 1) hxz _ ha⟩⟩,
    ⟨_, mem_morseBrokenTrajectorySpace.2 ⟨hzy, hb⟩⟩,
    notMem_morseBrokenTrajectorySpaceBoundary.2 ha,
    Subtype.ext (funext fun i ↦ ?_)⟩
  rw [coe_morseBrokenTrajectorySpaceComp_apply]
  by_cases h : f z < c i
  · exact concatLevelRecords_of_lt _ _ _ h
  · exact concatLevelRecords_of_gt _ _ _ (lt_of_le_of_ne (not_lt.1 h) (hc i z))

include hc in
/-- **A broken trajectory breaks last at a critical point.** A point of the boundary of the
trajectory space from `x` to `y` is the concatenation, at some critical point `z`, of a broken
trajectory from `x` to `z` and an unbroken trajectory from `z` to `y`: the point `z` is the start
of the last component. -/
theorem exists_last_morseBrokenTrajectorySpaceComp_eq_of_mem_morseBrokenTrajectorySpaceBoundary
    (hf : IsMorse 𝓘(ℝ, E) f) {x y : criticalPoints 𝓘(ℝ, E) f}
    {w : hX.morseBrokenTrajectorySpace c x y}
    (hw : w ∈ hX.morseBrokenTrajectorySpaceBoundary c x y) :
    ∃ (z : criticalPoints 𝓘(ℝ, E) f) (a : hX.morseBrokenTrajectorySpace c x z)
      (b : hX.morseBrokenTrajectorySpace c z y),
      b ∉ hX.morseBrokenTrajectorySpaceBoundary c z y ∧
        hX.morseBrokenTrajectorySpaceComp hc x z y (a, b) = w := by
  have := hf.finite_criticalPoints.to_subtype
  -- Induction on the number of critical points below `x`, which drops at the first break.
  obtain ⟨n, hn⟩ : ∃ n, {q : criticalPoints 𝓘(ℝ, E) f | f q < f x}.ncard = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing x with | _ n ih => ?_
  -- Split off the first break, at `z`, and find the last break of the rest.
  obtain ⟨z, a, w', -, rfl⟩ :=
    hX.exists_morseBrokenTrajectorySpaceComp_eq_of_mem_morseBrokenTrajectorySpaceBoundary hc hw
  by_cases hw' : w' ∈ hX.morseBrokenTrajectorySpaceBoundary c z y
  · have hzx : f z < f x := value_lt_of_mem_morseBrokenTrajectorySpace a.property
    have hlt : {q : criticalPoints 𝓘(ℝ, E) f | f q < f z}.ncard < n :=
      hn ▸ ncard_lt_ncard ((ssubset_iff_of_subset fun q hq ↦ lt_trans hq hzx).2
        ⟨z, hzx, by simp⟩)
    obtain ⟨z', a', b, hb, rfl⟩ := ih _ hlt hw' rfl
    exact ⟨z', hX.morseBrokenTrajectorySpaceComp hc x z z' (a, a'), b, hb,
      hX.morseBrokenTrajectorySpaceComp_assoc hc x z z' y a a' b⟩
  · exact ⟨z, a, w', hw', rfl⟩

/-- **The first break of a broken trajectory is unique.** For levels dense between the critical
values, if the concatenation at `z` of an unbroken trajectory `a` and a broken one `b` is the
concatenation at `z'` of an unbroken trajectory `a'` and a broken one `b'`, then `z = z'`. -/
theorem eq_of_morseBrokenTrajectorySpaceComp_eq
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    {x z z' y : criticalPoints 𝓘(ℝ, E) f} {a : hX.morseBrokenTrajectorySpace c x z}
    {b : hX.morseBrokenTrajectorySpace c z y} {a' : hX.morseBrokenTrajectorySpace c x z'}
    {b' : hX.morseBrokenTrajectorySpace c z' y}
    (ha : a ∉ hX.morseBrokenTrajectorySpaceBoundary c x z)
    (ha' : a' ∉ hX.morseBrokenTrajectorySpaceBoundary c x z')
    (h : hX.morseBrokenTrajectorySpaceComp hc x z y (a, b) =
      hX.morseBrokenTrajectorySpaceComp hc x z' y (a', b')) : z = z' := by
  by_contra hzz'
  -- The concatenation at the critical point of smaller value starts with an unbroken trajectory,
  -- so it misses the face of the other.
  rcases le_or_gt (f z) (f z') with hle | hlt
  · exact disjoint_left.1 (hX.disjoint_range_morseBrokenTrajectorySpaceComp_image_compl_prod_univ
      hc hdense (Ne.symm hzz') hle) ⟨(a', b'), rfl⟩ ⟨(a, b), ⟨ha, mem_univ _⟩, h⟩
  · exact disjoint_left.1 (hX.disjoint_range_morseBrokenTrajectorySpaceComp_image_compl_prod_univ
      hc hdense hzz' hlt.le) ⟨(a, b), rfl⟩ ⟨(a', b'), ⟨ha', mem_univ _⟩, h.symm⟩

/-! ### Concatenation is an embedding -/

/-- **Concatenation at `z` is an embedding.** A concatenation of broken trajectories at `z` is the
first one above the level of `z` and the second one below it, so restricting a record to the levels
above and below `f z` recovers the two factors. -/
theorem isEmbedding_morseBrokenTrajectorySpaceConcat {x z y : M} (hz : ∀ i, c i ≠ f z) :
    IsEmbedding (hX.morseBrokenTrajectorySpaceConcat (x := x) (y := y) hz) := by
  rcases isEmpty_or_nonempty
    (hX.morseBrokenTrajectorySpace c x z × hX.morseBrokenTrajectorySpace c z y) with h | ⟨a, b⟩
  · exact .of_subsingleton _
  have hzx := value_lt_of_mem_morseBrokenTrajectorySpace a.property
  have hyz := value_lt_of_mem_morseBrokenTrajectorySpace b.property
  -- Restriction to the levels above and below `f z`.
  let G (w : c ⁻¹' Ioo (f y) (f x) → M) :
      (c ⁻¹' Ioo (f z) (f x) → M) × (c ⁻¹' Ioo (f y) (f z) → M) :=
    (fun i ↦ w ⟨i, hyz.trans i.property.1, i.property.2⟩,
      fun i ↦ w ⟨i, i.property.1, i.property.2.trans hzx⟩)
  have hG : Continuous G :=
    (continuous_pi fun _ ↦ continuous_apply _).prodMk (continuous_pi fun _ ↦ continuous_apply _)
  have hGcomp : (G ∘ Subtype.val) ∘ hX.morseBrokenTrajectorySpaceConcat hz =
      Prod.map Subtype.val Subtype.val := by
    funext p
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · simp only [Function.comp_apply, coe_morseBrokenTrajectorySpaceConcat_apply, G]
      exact concatLevelRecords_of_lt hz p.1.val p.2.val
        (i := ⟨i, hyz.trans i.property.1, i.property.2⟩) i.property.1
    · simp only [Function.comp_apply, coe_morseBrokenTrajectorySpaceConcat_apply, G]
      exact concatLevelRecords_of_gt hz p.1.val p.2.val
        (i := ⟨i, i.property.1, i.property.2.trans hzx⟩) i.property.2
  exact .of_comp (map_continuous _) (hG.comp continuous_subtypeVal)
    (hGcomp ▸ IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal)

/-- **Concatenation at a critical point is an embedding.** -/
theorem isEmbedding_morseBrokenTrajectorySpaceComp (x z y : criticalPoints 𝓘(ℝ, E) f) :
    IsEmbedding (hX.morseBrokenTrajectorySpaceComp hc x z y) := by
  convert hX.isEmbedding_morseBrokenTrajectorySpaceConcat fun i ↦ hc i z using 1
  funext w
  exact Subtype.ext (by simp)

/-- **The once-broken trajectories** of `∂L(x, y)`, the union over the critical points `z` of the
interiors of the faces: the points of the boundary that are the concatenation at some `z` of an
unbroken trajectory from `x` to `z` and an unbroken trajectory from `z` to `y`. -/
def morseBrokenTrajectorySpaceFaceInterior (x y : criticalPoints 𝓘(ℝ, E) f) :
    Set (hX.morseBrokenTrajectorySpaceBoundary c x y) :=
  {w | ∃ z, (w : hX.morseBrokenTrajectorySpace c x y) ∈
    hX.morseBrokenTrajectorySpaceComp hc x z y ''
      ((hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×ˢ
        (hX.morseBrokenTrajectorySpaceBoundary c z y)ᶜ)}

/-- A point of `∂L(x, y)` is broken exactly once when it is the concatenation at some `z` of two
unbroken trajectories. -/
theorem mem_morseBrokenTrajectorySpaceFaceInterior {x y : criticalPoints 𝓘(ℝ, E) f}
    {w : hX.morseBrokenTrajectorySpaceBoundary c x y} :
    w ∈ hX.morseBrokenTrajectorySpaceFaceInterior hc x y ↔
      ∃ (z : criticalPoints 𝓘(ℝ, E) f) (a : hX.morseBrokenTrajectorySpace c x z)
        (b : hX.morseBrokenTrajectorySpace c z y), a ∉ hX.morseBrokenTrajectorySpaceBoundary c x z ∧
        b ∉ hX.morseBrokenTrajectorySpaceBoundary c z y ∧
        hX.morseBrokenTrajectorySpaceComp hc x z y (a, b) = w := by
  refine ⟨fun ⟨z, p, ⟨ha, hb⟩, hp⟩ ↦ ⟨z, p.1, p.2, ha, hb, hp⟩, ?_⟩
  rintro ⟨z, a, b, ha, hb, hp⟩
  exact ⟨z, (a, b), ⟨ha, hb⟩, hp⟩

/-! ### The breaks of a concatenation -/

/-- **A break of the first factor is a break of the concatenation.** If `a` breaks at `q`, then so
does the concatenation `a ⋆ b` at `q`. -/
theorem mem_range_morseBrokenTrajectorySpaceComp_of_fst {x z y q : criticalPoints 𝓘(ℝ, E) f}
    {a : hX.morseBrokenTrajectorySpace c x z} {b : hX.morseBrokenTrajectorySpace c z y}
    (ha : a ∈ range (hX.morseBrokenTrajectorySpaceComp hc x q z)) :
    hX.morseBrokenTrajectorySpaceComp hc x z y (a, b) ∈
      range (hX.morseBrokenTrajectorySpaceComp hc x q y) := by
  obtain ⟨⟨a₁, a₂⟩, rfl⟩ := ha
  exact ⟨(a₁, hX.morseBrokenTrajectorySpaceComp hc q z y (a₂, b)),
    (hX.morseBrokenTrajectorySpaceComp_assoc hc x q z y a₁ a₂ b).symm⟩

/-- **A break of the second factor is a break of the concatenation.** If `b` breaks at `q`, then so
does the concatenation `a ⋆ b` at `q`. -/
theorem mem_range_morseBrokenTrajectorySpaceComp_of_snd {x z y q : criticalPoints 𝓘(ℝ, E) f}
    {a : hX.morseBrokenTrajectorySpace c x z} {b : hX.morseBrokenTrajectorySpace c z y}
    (hb : b ∈ range (hX.morseBrokenTrajectorySpaceComp hc z q y)) :
    hX.morseBrokenTrajectorySpaceComp hc x z y (a, b) ∈
      range (hX.morseBrokenTrajectorySpaceComp hc x q y) := by
  obtain ⟨⟨b₁, b₂⟩, rfl⟩ := hb
  exact ⟨(hX.morseBrokenTrajectorySpaceComp hc x z q (a, b₁), b₂),
    hX.morseBrokenTrajectorySpaceComp_assoc hc x z q y a b₁ b₂⟩

/-! ### The faces of the boundary -/

section Faces

variable (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))

include hc hdense in
/-- **The interior of a face.** The concatenations at `z` of unbroken trajectories, the
trajectories broken exactly once at `z`, are the points of the boundary that lie on no face of
another critical point. -/
theorem image_morseBrokenTrajectorySpaceComp_compl_prod_compl
    (x z y : criticalPoints 𝓘(ℝ, E) f) :
    hX.morseBrokenTrajectorySpaceComp hc x z y ''
        ((hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×ˢ
          (hX.morseBrokenTrajectorySpaceBoundary c z y)ᶜ) =
      hX.morseBrokenTrajectorySpaceBoundary c x y \
        ⋃ (z' : criticalPoints 𝓘(ℝ, E) f) (_ : z' ≠ z),
          range (hX.morseBrokenTrajectorySpaceComp hc x z' y) := by
  ext w
  simp only [mem_sdiff, mem_iUnion, not_exists]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨hX.morseBrokenTrajectorySpaceComp_mem_morseBrokenTrajectorySpaceBoundary hc hdense
      x z y p, fun z' hz' hw ↦ disjoint_left.1
        (hX.disjoint_range_morseBrokenTrajectorySpaceComp_image hc hdense hz') hw
        ⟨p, hp, rfl⟩⟩
  rintro ⟨hw, hw'⟩
  rw [hX.morseBrokenTrajectorySpaceBoundary_eq_iUnion_range hc hdense] at hw
  obtain ⟨z₀, ⟨a, b⟩, rfl⟩ := mem_iUnion.1 hw
  obtain rfl : z₀ = z := by_contra fun h ↦ hw' z₀ h ⟨_, rfl⟩
  refine ⟨(a, b), ⟨fun ha ↦ ?_, fun hb ↦ ?_⟩, rfl⟩
  · -- A break of the first factor at `z''` is a break of the concatenation at `z''`.
    obtain ⟨z'', a₁, a₂, -, rfl⟩ :=
      hX.exists_morseBrokenTrajectorySpaceComp_eq_of_mem_morseBrokenTrajectorySpaceBoundary hc ha
    exact hw' z''
      (fun h ↦ (mem_morseBrokenTrajectorySpace.1 a₂.property).1 (congrArg Subtype.val h))
      (hX.mem_range_morseBrokenTrajectorySpaceComp_of_fst hc ⟨_, rfl⟩)
  · -- A break of the second factor at `z''` is a break of the concatenation at `z''`.
    obtain ⟨z'', b₁, b₂, -, rfl⟩ :=
      hX.exists_morseBrokenTrajectorySpaceComp_eq_of_mem_morseBrokenTrajectorySpaceBoundary hc hb
    exact hw' z''
      (fun h ↦ (mem_morseBrokenTrajectorySpace.1 b₁.property).1 (congrArg Subtype.val h.symm))
      (hX.mem_range_morseBrokenTrajectorySpaceComp_of_snd hc ⟨_, rfl⟩)

include hc hdense in
/-- **A corner lies only on the faces of its two breaks.** A trajectory `a ⋆ (r ⋆ b)` broken at
`z₁` and `z₂` into unbroken trajectories `a`, `r` and `b` is a concatenation at `z` only for
`z = z₁` and `z = z₂`. -/
theorem eq_or_eq_of_morseBrokenTrajectorySpaceComp_eq
    {x z₁ z₂ y z : criticalPoints 𝓘(ℝ, E) f} {a : hX.morseBrokenTrajectorySpace c x z₁}
    {r : hX.morseBrokenTrajectorySpace c z₁ z₂} {b : hX.morseBrokenTrajectorySpace c z₂ y}
    (ha : a ∉ hX.morseBrokenTrajectorySpaceBoundary c x z₁)
    (hr : r ∉ hX.morseBrokenTrajectorySpaceBoundary c z₁ z₂)
    (hb : b ∉ hX.morseBrokenTrajectorySpaceBoundary c z₂ y)
    {p : hX.morseBrokenTrajectorySpace c x z × hX.morseBrokenTrajectorySpace c z y}
    (hp : hX.morseBrokenTrajectorySpaceComp hc x z y p =
      hX.morseBrokenTrajectorySpaceComp hc x z₁ y
        (a, hX.morseBrokenTrajectorySpaceComp hc z₁ z₂ y (r, b))) :
    z = z₁ ∨ z = z₂ := by
  obtain ⟨a', u'⟩ := p
  by_cases ha' : a' ∈ hX.morseBrokenTrajectorySpaceBoundary c x z
  · -- If `a'` is broken, it breaks first at `z₁`, and the rest `r' ⋆ u'` of `p` is `r ⋆ b`.
    right
    obtain ⟨z', a'', r', ha'', rfl⟩ :=
      hX.exists_morseBrokenTrajectorySpaceComp_eq_of_mem_morseBrokenTrajectorySpaceBoundary hc ha'
    rw [hX.morseBrokenTrajectorySpaceComp_assoc hc] at hp
    obtain rfl := (hX.eq_of_morseBrokenTrajectorySpaceComp_eq hc hdense ha'' ha hp).symm
    have hru := (Prod.mk.inj ((hX.injective_morseBrokenTrajectorySpaceComp hc _ _ _) hp)).2
    by_cases hr' : r' ∈ hX.morseBrokenTrajectorySpaceBoundary c z₁ z
    · -- If `r'` were broken too, it would break first at `z₂`, and `b` would be broken.
      exfalso
      obtain ⟨z'', r'', s, hr'', rfl⟩ :=
        hX.exists_morseBrokenTrajectorySpaceComp_eq_of_mem_morseBrokenTrajectorySpaceBoundary hc
          hr'
      rw [hX.morseBrokenTrajectorySpaceComp_assoc hc] at hru
      obtain rfl := (hX.eq_of_morseBrokenTrajectorySpaceComp_eq hc hdense hr'' hr hru).symm
      have hsb := (Prod.mk.inj ((hX.injective_morseBrokenTrajectorySpaceComp hc _ _ _) hru)).2
      refine hb ?_
      rw [← hsb]
      exact hX.morseBrokenTrajectorySpaceComp_mem_morseBrokenTrajectorySpaceBoundary hc hdense _ _ _
        _
    · exact hX.eq_of_morseBrokenTrajectorySpaceComp_eq hc hdense hr' hr hru
  · exact Or.inl (hX.eq_of_morseBrokenTrajectorySpaceComp_eq hc hdense ha' ha hp)

end Faces

/-! ### Topology of the faces under the Morse–Smale condition -/

namespace IsMorseSmale

variable {hX} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)

include h hf in
/-- **The Morse index drops along a broken trajectory.** Under the Morse–Smale condition, the
trajectory space from `x` to `y` is empty unless the Morse index of `y` is smaller than that of
`x`. -/
theorem manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace {x y : M}
    {w : c ⁻¹' Ioo (f y) (f x) → M} (hw : w ∈ hX.morseBrokenTrajectorySpace c x y) :
    manifoldMorseIndex 𝓘(ℝ, E) f y < manifoldMorseIndex 𝓘(ℝ, E) f x := by
  obtain ⟨hxy, hw⟩ := mem_morseBrokenTrajectorySpace.1 hw
  obtain ⟨k, xs, zs, rfl, rfl, -, hxne, hzs, -⟩ := hX.mem_morseBrokenTrajectoryRecords.1 hw
  exact h.strictAnti_manifoldMorseIndex_of_chain hf hxne hzs
    ((Fin.zero_le _).lt_of_ne fun h ↦ hxy (congrArg xs h))

include h hf hc in
/-- **The faces are closed**, as compact images of compact spaces. -/
theorem isClosed_range_morseBrokenTrajectorySpaceComp [Countable ι]
    (x z y : criticalPoints 𝓘(ℝ, E) f) :
    IsClosed (range (hX.morseBrokenTrajectorySpaceComp hc x z y)) := by
  have := h.compactSpace_morseBrokenTrajectorySpace hf hc x z
  have := h.compactSpace_morseBrokenTrajectorySpace hf hc z y
  exact (isCompact_range (map_continuous _)).isClosed

variable (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))

include h hf hc hdense in
/-- **Concatenation is an open embedding of the products of unbroken trajectory spaces into the
boundary.** Its image, the interior of the face at `z`, is the part of the boundary outside the
finitely many closed faces of the other critical points
(`TauCeti.IsAdaptedPseudoGradient.image_morseBrokenTrajectorySpaceComp_compl_prod_compl`). -/
theorem isOpenEmbedding_morseBrokenTrajectorySpaceComp_compl_prod_compl [Countable ι]
    (x z y : criticalPoints 𝓘(ℝ, E) f) :
    IsOpenEmbedding fun r : ↥(hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×
        ↥(hX.morseBrokenTrajectorySpaceBoundary c z y)ᶜ ↦
      (⟨hX.morseBrokenTrajectorySpaceComp hc x z y (r.1, r.2),
        hX.morseBrokenTrajectorySpaceComp_mem_morseBrokenTrajectorySpaceBoundary hc hdense x z y
          _⟩ : hX.morseBrokenTrajectorySpaceBoundary c x y) := by
  have := hf.finite_criticalPoints.to_subtype
  -- The range is the part of the boundary outside the closed faces of the other critical points.
  exact IsEmbedding.isOpenEmbedding_codRestrict_of_range_eq_sdiff
    ((hX.isEmbedding_morseBrokenTrajectorySpaceComp hc x z y).comp
      (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal)) _
      (isClosed_iUnion_of_finite fun z' ↦ isClosed_iUnion_of_finite fun (_ : z' ≠ z) ↦
        h.isClosed_range_morseBrokenTrajectorySpaceComp hc hf x z' y)
      ((range_restrict_prod _ _ _).trans
        (hX.image_morseBrokenTrajectorySpaceComp_compl_prod_compl hc hdense x z y))

include hc hdense in
/-- A trajectory `a ⋆ (r ⋆ b)` broken at `z₁` and `z₂` into unbroken trajectories `a`, `r` and `b`
lies neither on the face of another critical point, nor on the face of `z₁` outside `U₁ × O₁`, nor
on the face of `z₂` outside `O₂ × U₂`, for any sets `U₁ ∋ a`, `O₁ ∋ r ⋆ b`, `O₂ ∋ a ⋆ r` and
`U₂ ∋ b`. -/
private theorem morseBrokenTrajectorySpaceComp_notMem_corner {x z₁ z₂ y : criticalPoints 𝓘(ℝ, E) f}
    {a : hX.morseBrokenTrajectorySpace c x z₁} {r : hX.morseBrokenTrajectorySpace c z₁ z₂}
    {b : hX.morseBrokenTrajectorySpace c z₂ y}
    (ha : a ∉ hX.morseBrokenTrajectorySpaceBoundary c x z₁)
    (hr : r ∉ hX.morseBrokenTrajectorySpaceBoundary c z₁ z₂)
    (hb : b ∉ hX.morseBrokenTrajectorySpaceBoundary c z₂ y)
    {U₁ : Set (hX.morseBrokenTrajectorySpace c x z₁)} (haU : a ∈ U₁)
    {O₁ : Set (hX.morseBrokenTrajectorySpace c z₁ y)}
    (hrb : hX.morseBrokenTrajectorySpaceComp hc z₁ z₂ y (r, b) ∈ O₁)
    {O₂ : Set (hX.morseBrokenTrajectorySpace c x z₂)}
    (har : hX.morseBrokenTrajectorySpaceComp hc x z₁ z₂ (a, r) ∈ O₂)
    {U₂ : Set (hX.morseBrokenTrajectorySpace c z₂ y)} (hbU : b ∈ U₂) :
    hX.morseBrokenTrajectorySpaceComp hc x z₁ y
        (a, hX.morseBrokenTrajectorySpaceComp hc z₁ z₂ y (r, b)) ∉
      (⋃ z ∈ ({z₁, z₂}ᶜ : Set (criticalPoints 𝓘(ℝ, E) f)),
        range (hX.morseBrokenTrajectorySpaceComp hc x z y)) ∪
      hX.morseBrokenTrajectorySpaceComp hc x z₁ y '' (U₁ ×ˢ O₁)ᶜ ∪
      hX.morseBrokenTrajectorySpaceComp hc x z₂ y '' (O₂ ×ˢ U₂)ᶜ := by
  rintro ((hK₀ | ⟨q, hq, hqw⟩) | ⟨q, hq, hqw⟩)
  · obtain ⟨z, hz, q, hq⟩ := mem_iUnion₂.1 hK₀
    rcases hX.eq_or_eq_of_morseBrokenTrajectorySpaceComp_eq hc hdense ha hr hb hq with
      rfl | rfl <;> simp at hz
  · obtain rfl := hX.injective_morseBrokenTrajectorySpaceComp hc _ _ _ hqw
    exact hq ⟨haU, hrb⟩
  · rw [← hX.morseBrokenTrajectorySpaceComp_assoc hc] at hqw
    obtain rfl := hX.injective_morseBrokenTrajectorySpaceComp hc _ _ _ hqw
    exact hq ⟨har, hbU⟩

include h hf hc hdense in
/-- **Near a corner, a broken trajectory lies near one of the two faces through it.** Let
`a ⋆ (r ⋆ b)` be a trajectory broken at `z₁` and `z₂` into unbroken trajectories `a`, `r` and `b`,
and let `U₁`, `O₁`, `O₂` and `U₂` be open neighbourhoods of `a` in `L(x, z₁)`, of `r ⋆ b` in
`L(z₁, y)`, of `a ⋆ r` in `L(x, z₂)` and of `b` in `L(z₂, y)`. Some open neighbourhood of
`a ⋆ (r ⋆ b)` meets the boundary only in the concatenations `a' ⋆ u'` with `a' ∈ U₁` and
`u' ∈ O₁`, and `v' ⋆ b'` with `v' ∈ O₂` and `b' ∈ U₂`: the other faces and the parts of these two
faces outside `U₁ × O₁` and `O₂ × U₂` form a closed set missing the corner. -/
theorem exists_isOpen_forall_mem_image_corner [Countable ι] {x z₁ z₂ y : criticalPoints 𝓘(ℝ, E) f}
    {a : hX.morseBrokenTrajectorySpace c x z₁} {r : hX.morseBrokenTrajectorySpace c z₁ z₂}
    {b : hX.morseBrokenTrajectorySpace c z₂ y}
    (ha : a ∉ hX.morseBrokenTrajectorySpaceBoundary c x z₁)
    (hr : r ∉ hX.morseBrokenTrajectorySpaceBoundary c z₁ z₂)
    (hb : b ∉ hX.morseBrokenTrajectorySpaceBoundary c z₂ y)
    {U₁ : Set (hX.morseBrokenTrajectorySpace c x z₁)} (hU₁ : IsOpen U₁) (haU : a ∈ U₁)
    {O₁ : Set (hX.morseBrokenTrajectorySpace c z₁ y)} (hO₁ : IsOpen O₁)
    (hrb : hX.morseBrokenTrajectorySpaceComp hc z₁ z₂ y (r, b) ∈ O₁)
    {O₂ : Set (hX.morseBrokenTrajectorySpace c x z₂)} (hO₂ : IsOpen O₂)
    (har : hX.morseBrokenTrajectorySpaceComp hc x z₁ z₂ (a, r) ∈ O₂)
    {U₂ : Set (hX.morseBrokenTrajectorySpace c z₂ y)} (hU₂ : IsOpen U₂) (hbU : b ∈ U₂) :
    ∃ O : Set (hX.morseBrokenTrajectorySpace c x y), IsOpen O ∧
      hX.morseBrokenTrajectorySpaceComp hc x z₁ y
        (a, hX.morseBrokenTrajectorySpaceComp hc z₁ z₂ y (r, b)) ∈ O ∧
      ∀ w ∈ O, w ∈ hX.morseBrokenTrajectorySpaceBoundary c x y →
        w ∈ hX.morseBrokenTrajectorySpaceComp hc x z₁ y '' (U₁ ×ˢ O₁) ∨
        w ∈ hX.morseBrokenTrajectorySpaceComp hc x z₂ y '' (O₂ ×ˢ U₂) := by
  have := hf.finite_criticalPoints.to_subtype
  have := h.compactSpace_morseBrokenTrajectorySpace hf hc x z₁
  have := h.compactSpace_morseBrokenTrajectorySpace hf hc z₁ y
  have := h.compactSpace_morseBrokenTrajectorySpace hf hc x z₂
  have := h.compactSpace_morseBrokenTrajectorySpace hf hc z₂ y
  -- The closed set of the boundary points away from the corner.
  set K : Set (hX.morseBrokenTrajectorySpace c x y) :=
    (⋃ z ∈ ({z₁, z₂}ᶜ : Set (criticalPoints 𝓘(ℝ, E) f)),
      range (hX.morseBrokenTrajectorySpaceComp hc x z y)) ∪
    hX.morseBrokenTrajectorySpaceComp hc x z₁ y '' (U₁ ×ˢ O₁)ᶜ ∪
    hX.morseBrokenTrajectorySpaceComp hc x z₂ y '' (O₂ ×ˢ U₂)ᶜ
  have hK : IsClosed K :=
    (((Set.toFinite _).isClosed_biUnion fun z _ ↦
      h.isClosed_range_morseBrokenTrajectorySpaceComp hc hf x z y).union
      ((hU₁.prod hO₁).isClosed_compl.isCompact.image (map_continuous _)).isClosed).union
      ((hO₂.prod hU₂).isClosed_compl.isCompact.image (map_continuous _)).isClosed
  refine ⟨Kᶜ, hK.isOpen_compl,
    morseBrokenTrajectorySpaceComp_notMem_corner hc hdense ha hr hb haU hrb har hbU,
    fun w hwK hw ↦ ?_⟩
  -- Off `K`, a boundary point lies on the face of `z₁` or `z₂`, in the prescribed part.
  obtain ⟨z, q, rfl⟩ :=
    mem_iUnion.1 (hX.morseBrokenTrajectorySpaceBoundary_subset_iUnion_range hc x y hw)
  by_cases hz₁ : z = z₁
  · subst hz₁
    exact Or.inl ⟨q, not_not.1 fun hq ↦ hwK (Or.inl (Or.inr ⟨q, hq, rfl⟩)), rfl⟩
  by_cases hz₂ : z = z₂
  · subst hz₂
    exact Or.inr ⟨q, not_not.1 fun hq ↦ hwK (Or.inr ⟨q, hq, rfl⟩), rfl⟩
  refine absurd (Or.inl (Or.inl ?_)) hwK
  exact mem_iUnion₂.2 ⟨z, by simp [hz₁, hz₂], q, rfl⟩

include h hf hc in
/-- **In index difference at most two, a broken trajectory breaks once.** When
`ind x ≤ ind y + 2`, every point of the boundary of `L(x, y)` is the concatenation of two unbroken
trajectories, at a critical point `z` with `ind x = ind z + 1 = ind y + 2`. -/
theorem exists_morseBrokenTrajectorySpaceComp_eq_of_le_add_two
    {x y : criticalPoints 𝓘(ℝ, E) f}
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x ≤ manifoldMorseIndex 𝓘(ℝ, E) f y + 2)
    {w : hX.morseBrokenTrajectorySpace c x y}
    (hw : w ∈ hX.morseBrokenTrajectorySpaceBoundary c x y) :
    ∃ (z : criticalPoints 𝓘(ℝ, E) f) (a : hX.morseBrokenTrajectorySpace c x z)
      (b : hX.morseBrokenTrajectorySpace c z y),
      manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f z + 1 ∧
      manifoldMorseIndex 𝓘(ℝ, E) f z = manifoldMorseIndex 𝓘(ℝ, E) f y + 1 ∧
      a ∉ hX.morseBrokenTrajectorySpaceBoundary c x z ∧
      b ∉ hX.morseBrokenTrajectorySpaceBoundary c z y ∧
      hX.morseBrokenTrajectorySpaceComp hc x z y (a, b) = w := by
  obtain ⟨z, a, b, ha, hab⟩ :=
    hX.exists_morseBrokenTrajectorySpaceComp_eq_of_mem_morseBrokenTrajectorySpaceBoundary hc hw
  have hxz := h.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf a.property
  have hzy := h.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf b.property
  refine ⟨z, a, b, by omega, by omega, ha, ?_, hab⟩
  rw [h.morseBrokenTrajectorySpaceBoundary_eq_empty_of_le_add_one hf (by omega)]
  exact notMem_empty b

include h hf hc hdense in
/-- **In index difference at most two, the broken trajectories form a discrete space.** Every
broken trajectory from `x` to `y` breaks once, at a critical point `z` with
`ind x = ind z + 1 = ind y + 2`, and the face of `z` is an open copy of the product of the discrete
spaces of trajectories from `x` to `z` and from `z` to `y`. -/
theorem discreteTopology_morseBrokenTrajectorySpaceBoundary [Countable ι]
    {x y : criticalPoints 𝓘(ℝ, E) f}
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x ≤ manifoldMorseIndex 𝓘(ℝ, E) f y + 2) :
    DiscreteTopology (hX.morseBrokenTrajectorySpaceBoundary c x y) := by
  refine discreteTopology_iff_isOpen_singleton.2 fun w ↦ ?_
  obtain ⟨z, a, b, hxz, hzy, ha, hb, hw⟩ :=
    h.exists_morseBrokenTrajectorySpaceComp_eq_of_le_add_two hc hf hxy w.property
  -- Both factors are rigid.
  obtain ⟨C₁⟩ := h.nonempty_chartedSpace_compl_morseBrokenTrajectorySpaceBoundary hf hc hdense
    (x := x) (y := z) (d := 0) fun _ ↦ by omega
  obtain ⟨C₂⟩ := h.nonempty_chartedSpace_compl_morseBrokenTrajectorySpaceBoundary hf hc hdense
    (x := z) (y := y) (d := 0) fun _ ↦ by omega
  have := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0))
    ↥(hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ
  have := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0))
    ↥(hX.morseBrokenTrajectorySpaceBoundary c z y)ᶜ
  -- The face of `z` is open, and so is the image of a point under it.
  have hopen := h.isOpenEmbedding_morseBrokenTrajectorySpaceComp_compl_prod_compl hc hf hdense
    x z y
  convert hopen.isOpenMap {(⟨a, ha⟩, ⟨b, hb⟩)} (isOpen_discrete _)
  rw [image_singleton]
  exact congrArg singleton (Subtype.ext hw.symm)

include h hf hc hdense in
/-- **In index difference at most two, there are finitely many broken trajectories.** The
boundary of `L(x, y)` is closed in the compact space `L(x, y)` and discrete
(`IsMorseSmale.discreteTopology_morseBrokenTrajectorySpaceBoundary`). -/
theorem finite_morseBrokenTrajectorySpaceBoundary [Countable ι]
    {x y : criticalPoints 𝓘(ℝ, E) f}
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x ≤ manifoldMorseIndex 𝓘(ℝ, E) f y + 2) :
    (hX.morseBrokenTrajectorySpaceBoundary c x y).Finite := by
  have := h.compactSpace_morseBrokenTrajectorySpace hf hc x y
  exact (h.isClosed_morseBrokenTrajectorySpaceBoundary hf hc hdense x y).isCompact.finite
    ⟨h.discreteTopology_morseBrokenTrajectorySpaceBoundary hc hf hdense hxy⟩

include h hf in
/-- **The unbroken trajectories are dense in `L(x, y)`.** Every broken trajectory is a limit of
unbroken ones by gluing
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseBrokenTrajectoryRecords_subset_closure`). -/
theorem dense_compl_morseBrokenTrajectorySpaceBoundary (x y : criticalPoints 𝓘(ℝ, E) f) :
    Dense (hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ := by
  intro b
  obtain ⟨hxy, hb⟩ := mem_morseBrokenTrajectorySpace.1 b.property
  rw [closure_subtype]
  refine closure_mono (fun v hv ↦ ?_)
    (h.morseBrokenTrajectoryRecords_subset_closure hf hxy (fun i ↦ i.property) hb)
  exact ⟨⟨v, mem_morseBrokenTrajectorySpace.2 ⟨hxy,
    hX.morseTrajectoryRecords_subset_morseBrokenTrajectoryRecords
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 x.property)
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 y.property) hxy _ hv⟩⟩,
    notMem_morseBrokenTrajectorySpaceBoundary.2 hv, rfl⟩

include h hf hc hdense in
/-- **The interiors of the faces are dense in the boundary.** A broken trajectory is the
concatenation of an unbroken trajectory and a broken one at its first break, and the broken
factor is a limit of unbroken trajectories
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.dense_compl_morseBrokenTrajectorySpaceBoundary`). -/
theorem dense_morseBrokenTrajectorySpaceFaceInterior (x y : criticalPoints 𝓘(ℝ, E) f) :
    Dense (hX.morseBrokenTrajectorySpaceFaceInterior hc x y) := by
  refine Subtype.dense_iff.2 fun w hw ↦ ?_
  obtain ⟨z, a, b, ha, rfl⟩ :=
    hX.exists_morseBrokenTrajectorySpaceComp_eq_of_mem_morseBrokenTrajectorySpaceBoundary hc hw
  -- The second factor is a limit of unbroken trajectories.
  refine map_mem_closure (f := fun b' ↦ hX.morseBrokenTrajectorySpaceComp hc x z y (a, b'))
    ((map_continuous _).comp (Continuous.prodMk_right a))
    (h.dense_compl_morseBrokenTrajectorySpaceBoundary hf z y b) fun b' hb' ↦ ?_
  exact ⟨⟨_, hX.morseBrokenTrajectorySpaceComp_mem_morseBrokenTrajectorySpaceBoundary hc hdense
    x z y _⟩, ⟨z, (a, b'), ⟨ha, hb'⟩, rfl⟩, rfl⟩

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
