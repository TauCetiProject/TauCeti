/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.DualHull
public import TauCeti.Geometry.Symplectic.Coadjoint.Height.Weyl
-- Proof-only: root-plane decompositions over a maximal torus, and density of the regular
-- elements of `t` by the Baire property of locally compact spaces.
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Geometry.Lie.Subgroup.Torus.Root.Plane
import TauCeti.Topology.Algebra.Module.Baire
-- Proof-only: convexity of projections of moment images, to planes and to the duals of tori.
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Convexity
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.RankTwo
import TauCeti.Topology.Algebra.Group.Quotient.Basic

/-!
# Projected coadjoint orbits and the convex hull of a projected Weyl orbit

Let `T` be a maximal torus of a compact Lie group `G`, with Lie algebra `𝔱` and Weyl group
`W = N(T) / T` acting on `𝔱` by `Subgroup.weylAdjointRepresentation`. Let `B` be an `Ad`-invariant
inner product on `𝔤 = GroupLieAlgebra I G`, let `e : LeftInvariantDerivation I G ≃ 𝔤` be
evaluation at the identity, and let `t = e(𝔱) ⊆ 𝔤`. For `μ ∈ 𝔱` the covector `ν = B (e μ)` is
fixed by `T`, and restricting covectors to `t` is the projection `pr : 𝔤* → t*`. This file proves
**Kostant's convexity theorem**. Its first half is the inclusion

`pr (G · ν) ⊆ conv (pr (W · ν))`,

that is, for every `g ∈ G` the restriction of `Ad*_g ν` to `t` is a convex combination of the
restrictions of the covectors `B (e (w μ))`, `w ∈ W`
(`TauCeti.Lie.domRestrict_coadjointRepresentation_mem_convexHull`). Since `W · ν ⊆ G · ν`, the
two sets have the same convex hull
(`TauCeti.Lie.convexHull_range_domRestrict_coadjointRepresentation`). For connected `G` the
projection `pr (G · ν)` is itself convex, hence equal to that convex hull:

`pr (G · ν) = conv (pr (W · ν))`

for compact connected `G` and a maximal torus of any dimension
(`TauCeti.Lie.range_domRestrict_coadjointRepresentation_eq_convexHull`), and, restricting further,
`pr_s (G · ν) = conv (pr_s (W · ν))` for every subspace `s ⊆ t`
(`TauCeti.Lie.range_domRestrict_coadjointRepresentation_eq_convexHull_of_le`). For a covector
`B p` with `p ∈ t`, the Weyl orbit is the set of points `q ∈ t` with `B q` in the coadjoint orbit
of `B p`, and Kostant's theorem reads `pr (G · B p) = conv (pr (B q | q ∈ t, B q ∈ G · B p))`
(`TauCeti.Lie.range_domRestrict_coadjointRepresentation_eq_convexHull_image`).

Convexity of `pr (G · ν)` comes from the convexity theorem of Atiyah and Guillemin–Sternberg for
torus actions. The negated orbit map `[g] ↦ -Ad*_g ν` is a moment map of the
Kirillov–Kostant–Souriau form on the orbit `G ⧸ G_ν`
(`Module.Dual.isEquivariantMomentMap_coadjointOrbitForm`), which is compact and connected when `G`
is. Restricted to the torus `T`, which acts on the orbit preserving this form, its moment map is
`[g] ↦ -pr (Ad*_g ν)`, so the projection is, up to sign, the image of a torus moment map on a
compact connected symplectic manifold, and is convex
(`TauCeti.SmoothTwoForm.IsMomentMap.convex_range_domRestrict_of_isCompact`,
`Module.Dual.convex_range_domRestrict_coadjointRepresentation_of_isClosed`). This holds for every
closed commutative subgroup of `G`. For a plane `s ⊆ 𝔤`, not necessarily contained in the Lie
algebra of a torus, the projection `pr_s (G · ν)` is convex by Atiyah's argument
(`Module.Dual.convex_range_domRestrict_coadjointRepresentation`,
`TauCeti.SmoothTwoForm.IsMomentMap.convex_range_domRestrict_of_finrank_le_two`): the levels of each
height `f_X` on the orbit are connected, and in a plane `s*` every line is a level set of one of
these heights, so `pr_s (G · ν)` meets every line in an interval.

The inclusion `pr (G · ν) ⊆ conv (pr (W · ν))` is proved as for torus moment maps
(`TauCeti.SmoothTwoForm.IsMomentMap.range_subset_convexHull_image_fixedPoints`), on the coadjoint
orbit `O = G ⧸ G_ν`. The Lie algebra `t` is a maximal abelian subspace of `𝔤`, so it carries a
root-plane decomposition `𝔤 = t + Σ F_i` with roots `α_i ∈ t*`, and an element of `t` at which no
root vanishes (`TauCeti.Lie.IsMaximalTorus.exists_isRootPlaneDecomposition`). For such a regular
`X`, the height `f_X = ⟨·, X⟩` attains its maximum on the compact orbit at a critical point, and
the critical points of `f_X` are the Weyl group points `[n_w]`, whose images are `B (e (w μ))`
(`TauCeti.IsRootPlaneDecomposition.criticalPoints_eq_range_normalizerQuotientToCoadjointOrbit`).
So the maximum of a regular height is attained at a Weyl group point
(`TauCeti.IsRootPlaneDecomposition.exists_forall_orbitMap_coadjointRepresentation_apply_le`). The
regular elements are dense in `t` (`Submodule.dense_setOf_forall_notMem_of_isClosed`), and the
support-function criterion `IsCompact.mem_convexHull_image_of_dense` turns domination in these
directions into membership in the convex hull. In turn, every height `f_X` with `X ∈ t`, regular
or not, attains its maximum at a Weyl group point
(`TauCeti.Lie.exists_forall_coadjointRepresentation_apply_le`).

No connectedness of `G` is used for the inclusion. For `G = O(2)` and its rotation torus, the
orbit of a nonzero `ν` is `{ν, -ν} = W · ν`, whose projection is not convex: the inclusion above
holds, while the convexity theorem needs connectedness.

## Main results

* `TauCeti.IsRootPlaneDecomposition.exists_forall_orbitMap_coadjointRepresentation_apply_le`: the
  height of a regular element of `t` attains its maximum on the coadjoint orbit at a Weyl group
  point.
* `TauCeti.Lie.domRestrict_coadjointRepresentation_mem_convexHull`: the projected coadjoint orbit
  lies in the convex hull of the projected Weyl orbit, `pr (Ad*_g ν) ∈ conv (pr (W · ν))`.
* `TauCeti.Lie.convexHull_range_domRestrict_coadjointRepresentation`: the projected orbit and the
  projected Weyl orbit have the same convex hull.
* `TauCeti.Lie.exists_forall_coadjointRepresentation_apply_le`: every height `f_X`, `X ∈ t`,
  attains its maximum over the orbit at a Weyl group point.
* `Module.Dual.convex_range_domRestrict_coadjointRepresentation`: for compact connected `G`, the
  projection of a coadjoint orbit to a plane `s*` is convex.
* `Module.Dual.convex_range_domRestrict_coadjointRepresentation_of_isClosed`: for compact connected
  `G`, the projection of a coadjoint orbit to the dual of the Lie algebra of a closed commutative
  subgroup is convex.
* `TauCeti.Lie.range_domRestrict_coadjointRepresentation_eq_convexHull`: **Kostant's convexity
  theorem** `pr (G · ν) = conv (pr (W · ν))`.
* `TauCeti.Lie.range_domRestrict_coadjointRepresentation_eq_convexHull_of_le`: the same for the
  projections to subspaces `s ⊆ t`, `pr_s (G · ν) = conv (pr_s (W · ν))`.
* `TauCeti.Lie.range_domRestrict_coadjointRepresentation_eq_convexHull_image`: the same for the
  covector `B p` of a point `p ∈ t`, with the Weyl orbit described as the points of `t` whose
  covectors lie in the coadjoint orbit.

## References

* B. Kostant, *On convexity, the Weyl group and the Iwasawa decomposition*, Ann. Sci. École Norm.
  Sup. (4) 6 (1973), 413–455.
* M. F. Atiyah, *Convexity and commuting Hamiltonians*, Bull. London Math. Soc. 14 (1982), 1–15.
* V. Guillemin and S. Sternberg, *Convexity properties of the moment mapping*, Invent. Math. 67
  (1982), 491–513.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 27.
-/

public section

noncomputable section

open Function Module Set Manifold TauCeti TauCeti.Lie
open scoped Manifold ContDiff

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  {T : Subgroup G} [IsMulCommutative T] {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
  {t : Submodule ℝ (GroupLieAlgebra I G)}

/-! ### Regular heights attain their maxima at Weyl group points -/

namespace TauCeti.IsRootPlaneDecomposition

variable {ι : Type*} {α : ι → Dual ℝ t} {F : ι → Submodule ℝ (GroupLieAlgebra I G)}
  {J : (i : ι) → End ℝ (F i)}

/-- **A regular height attains its maximum at a Weyl group point.** Let `T` be a torus of a
compact Lie group and `B` an `Ad`-invariant form, possibly degenerate. Suppose `t ⊆ e(𝔱)` and no
root of a nonzero plane vanishes at `X ∈ t`. For `μ ∈ 𝔱`, some Weyl group element `w` satisfies
`f_X(y) ≤ ⟨B (e (w μ)), X⟩` for every point `y` of the coadjoint orbit of `B (e μ)`. -/
theorem exists_forall_orbitMap_coadjointRepresentation_apply_le [CompactSpace G]
    (hD : IsRootPlaneDecomposition B t α F J) (hT : IsTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (ht : t ≤ (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule)
    {X : t} (hX : ∀ i, F i ≠ ⊥ → α i X ≠ 0) :
    ∃ w : T.normalizerQuotient, ∀ y,
      (coadjointRepresentation ℝ I G).orbitMap
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ)) y X ≤
        B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint (T.weylAdjointRepresentation (I := I) w μ)) X := by
  -- On the compact orbit the height attains its maximum, at a critical point, which is a Weyl
  -- group point.
  obtain ⟨y₀, -, hy₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (Module.Dual.contMDiff_orbitMap_coadjointRepresentation_apply _ (X : GroupLieAlgebra I G)
      ).continuous.continuousOn
  have hcrit : y₀ ∈ range (normalizerQuotientToCoadjointOrbit B hB μ) := by
    rw [← hD.criticalPoints_eq_range_normalizerQuotientToCoadjointOrbit hT hB ht μ hX]
    exact hy₀.mem_criticalPoints BoundarylessManifold.isInteriorPoint
  obtain ⟨w, rfl⟩ := hcrit
  refine ⟨w, fun y ↦ ?_⟩
  rw [← orbitMap_normalizerQuotientToCoadjointOrbit hB μ w]
  exact hy₀ (mem_univ y)

end TauCeti.IsRootPlaneDecomposition

/-! ### Projections of coadjoint orbits to planes and to the duals of tori are convex -/

namespace Module.Dual

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space G] in
/-- Convexity of a projection of the coadjoint orbit of `ν` may be checked on the orbit
`G ⧸ G_ν`, which is connected when `G` is: the orbit map sends the coset of `g` to `Ad*_g ν`, so
both maps have the same range. -/
private theorem convex_range_domRestrict_coadjointRepresentation_of_orbitMap [ConnectedSpace G]
    (ν : Dual ℝ (GroupLieAlgebra I G)) {s : Submodule ℝ (GroupLieAlgebra I G)}
    (h : IsTopologicalGroup G →
      ConnectedSpace (G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) →
      Convex ℝ (range fun x ↦ ((coadjointRepresentation ℝ I G).orbitMap ν x).domRestrict s)) :
    Convex ℝ (range fun g : G ↦ (coadjointRepresentation ℝ I G g ν).domRestrict s) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have h := h ‹_› inferInstance
  rw [← QuotientGroup.mk_surjective.range_comp] at h
  simpa only [comp_def, Representation.orbitMap_mk] using h

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space G] [LieGroup I ∞ G] in
/-- A projection of the coadjoint orbit has convex image as soon as the projection of the negated
orbit map, which is the moment map of the KKS form, has. -/
private theorem convex_range_domRestrict_of_neg {X : Type*} (f : X → Dual ℝ (GroupLieAlgebra I G))
    {s : Submodule ℝ (GroupLieAlgebra I G)} (h : Convex ℝ (range fun x ↦ (-f x).domRestrict s)) :
    Convex ℝ (range fun x ↦ (f x).domRestrict s) := by
  convert h.neg using 1
  ext φ
  simp only [Set.mem_neg, Set.mem_range]
  refine exists_congr fun x ↦ ?_
  rw [show (-f x).domRestrict s = -(f x).domRestrict s from rfl, neg_inj]

/-- **Planar projections of a coadjoint orbit are convex.** For a compact connected Lie group `G`,
`ν ∈ 𝔤*` and a subspace `s ⊆ 𝔤` of dimension at most two, the restrictions to `s` of the
covectors `Ad*_g ν`, `g ∈ G`, form a convex subset of `s*`. -/
theorem convex_range_domRestrict_coadjointRepresentation [CompactSpace G] [ConnectedSpace G]
    (ν : Dual ℝ (GroupLieAlgebra I G)) {s : Submodule ℝ (GroupLieAlgebra I G)}
    (hs : finrank ℝ s ≤ 2) :
    Convex ℝ (range fun g : G ↦ (coadjointRepresentation ℝ I G g ν).domRestrict s) :=
  -- The negated orbit map is a moment map of the KKS form on the compact connected orbit
  -- `G ⧸ G_ν`.
  convex_range_domRestrict_coadjointRepresentation_of_orbitMap ν fun _ _ ↦
    convex_range_domRestrict_of_neg _ <|
      ν.isEquivariantMomentMap_coadjointOrbitForm.toIsMomentMap
        |>.convex_range_domRestrict_of_finrank_le_two
          ν.isSymplectic_coadjointOrbitForm.isNondegenerate
          (fun g ↦ (ν.isSymplecticMap_smul_coadjointOrbitForm g).apply) hs

/-- **Projections of a coadjoint orbit to the dual of a torus are convex.** Let `T` be a closed
commutative subgroup of a compact connected Lie group `G`, for instance a maximal torus, and let
`t ⊆ 𝔤` be the image of its Lie algebra. For `ν ∈ 𝔤*`, the restrictions to `t` of the covectors
`Ad*_g ν`, `g ∈ G`, form a convex subset of `t*`. -/
theorem convex_range_domRestrict_coadjointRepresentation_of_isClosed [CompactSpace G]
    [ConnectedSpace G] (ν : Dual ℝ (GroupLieAlgebra I G)) (hT : IsClosed (T : Set G))
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap) :
    Convex ℝ (range fun g : G ↦ (coadjointRepresentation ℝ I G g ν).domRestrict t) :=
  -- The negated orbit map is a moment map of the KKS form on the compact connected orbit
  -- `G ⧸ G_ν`, so its restriction to the Lie algebra of the compact commutative subgroup `T` has
  -- convex image.
  convex_range_domRestrict_coadjointRepresentation_of_orbitMap ν fun _ _ ↦
    convex_range_domRestrict_of_neg _ <|
      ν.isEquivariantMomentMap_coadjointOrbitForm.toIsMomentMap
        |>.convex_range_domRestrict_of_isCompact ν.isSymplectic_coadjointOrbitForm
          hT.isCompact (fun g _ ↦ ν.mpullback_smul_coadjointOrbitForm g _) ht

end Module.Dual

/-! ### The projected orbit lies in the convex hull of the projected Weyl orbit -/

namespace TauCeti.Lie

/-- **The projected coadjoint orbit lies in the convex hull of the projected Weyl orbit.** This is
one half of Kostant's convexity theorem. Let `T` be a maximal torus of a compact Lie group `G`, `B`
an `Ad`-invariant inner product on `𝔤`, and `t` the image of the Lie algebra `𝔱` of `T` under the
evaluation `e` at the identity. For `μ ∈ 𝔱` and `g ∈ G`, the restriction to `t` of `Ad*_g ν`,
`ν = B (e μ)`, lies in the convex hull of the restrictions to `t` of the covectors `B (e (w μ))`
for `w` in the Weyl group: `pr (G · ν) ⊆ conv (pr (W · ν))`. -/
theorem domRestrict_coadjointRepresentation_mem_convexHull [CompactSpace G]
    (hT : IsMaximalTorus T) (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hBs : B.IsSymm) (hpos : ∀ a, a ≠ 0 → 0 < B a a)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) (g : G) :
    (coadjointRepresentation ℝ I G g
        (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint μ))).domRestrict t ∈
      convexHull ℝ (range fun w : T.normalizerQuotient ↦
        (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint
            (T.weylAdjointRepresentation (I := I) w μ))).domRestrict t) := by
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  obtain ⟨r, α, F, J, hD, -, X₀, hX₀⟩ := hT.exists_isRootPlaneDecomposition hBs hpos
    (lieInvariant_of_isInvariantForm_adjointRepresentation hB) ht
  -- The regular elements of `t`, at which no root vanishes, are dense: `t` is a finite-dimensional
  -- space, hence locally compact and Baire.
  have : LocallyCompactSpace (GroupLieAlgebra I G) := inferInstanceAs (LocallyCompactSpace E)
  have : LocallyCompactSpace t :=
    t.isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have hdense : Dense {X : t | ∀ k, X ∉ LinearMap.ker (α k)} :=
    Submodule.dense_setOf_forall_notMem_of_isClosed _
      (fun k ↦ (LinearMap.ker (α k)).isClosed_of_finiteDimensional)
      fun k hk ↦ hX₀ k (by rw [← LinearMap.mem_ker, hk]; trivial)
  -- Apply the support-function criterion on the finite set of Weyl group points of the orbit.
  have := hT.finite_normalizerQuotient (I := I)
  have hfin := finite_range (normalizerQuotientToCoadjointOrbit B hB μ)
  have hmem := hfin.isCompact.mem_convexHull_image_of_dense
    (ν := fun y ↦ ((coadjointRepresentation ℝ I G).orbitMap _ y).domRestrict t)
    (p := ((coadjointRepresentation ℝ I G).orbitMap _ (g : G ⧸ _)).domRestrict t)
    (fun X ↦ (Module.Dual.contMDiff_orbitMap_coadjointRepresentation_apply _
      (X : GroupLieAlgebra I G)).continuous.continuousOn) hdense fun X hX ↦ by
      obtain ⟨w, hw⟩ := hD.exists_forall_orbitMap_coadjointRepresentation_apply_le
        hT.isTorus hB ht.le μ fun k _ ↦ by simpa using hX k
      refine ⟨_, mem_range_self w, ?_⟩
      rw [LinearMap.domRestrict_apply, LinearMap.domRestrict_apply,
        orbitMap_normalizerQuotientToCoadjointOrbit]
      exact hw _
  rw [← range_comp] at hmem
  simpa only [Representation.orbitMap_mk, comp_def,
    orbitMap_normalizerQuotientToCoadjointOrbit] using hmem

/-- A Weyl group point of the coadjoint orbit of `ν = B (e μ)` is a point of the orbit: for `w` the
class of `n ∈ N(T)`, `B (e (w μ)) = Ad*_n ν`. -/
private theorem exists_coadjointRepresentation_eq_bilinForm_weylAdjointRepresentation
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) (w : T.normalizerQuotient) :
    ∃ g : G, coadjointRepresentation ℝ I G g
        (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint μ)) =
      B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint (T.weylAdjointRepresentation (I := I) w μ)) := by
  induction w using QuotientGroup.induction_on with | H n =>
  refine ⟨n, ?_⟩
  rw [← orbitMap_normalizerQuotientToCoadjointOrbit hB μ, normalizerQuotientToCoadjointOrbit_mk,
    Representation.orbitMap_mk]

/-- **The projected coadjoint orbit and the projected Weyl orbit have the same convex hull.** Let
`T` be a maximal torus of a compact Lie group `G`, `B` an `Ad`-invariant inner product on `𝔤`, and
`t` the image of the Lie algebra `𝔱` of `T`. For `μ ∈ 𝔱` and `ν = B (e μ)`, the restrictions to
`t` of the covectors `Ad*_g ν`, `g ∈ G`, and of the covectors `B (e (w μ))`, `w` in the Weyl
group, have the same convex hull: `conv (pr (G · ν)) = conv (pr (W · ν))`. -/
theorem convexHull_range_domRestrict_coadjointRepresentation [CompactSpace G]
    (hT : IsMaximalTorus T) (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hBs : B.IsSymm) (hpos : ∀ a, a ≠ 0 → 0 < B a a)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) :
    convexHull ℝ (range fun g : G ↦ (coadjointRepresentation ℝ I G g
        (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint μ))).domRestrict t) =
      convexHull ℝ (range fun w : T.normalizerQuotient ↦
        (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint
            (T.weylAdjointRepresentation (I := I) w μ))).domRestrict t) := by
  refine (convexHull_min ?_ (convex_convexHull ℝ _)).antisymm (convexHull_mono ?_)
  · rintro _ ⟨g, rfl⟩
    exact domRestrict_coadjointRepresentation_mem_convexHull hT hB hBs hpos ht μ g
  · rintro _ ⟨w, rfl⟩
    obtain ⟨g, hg⟩ := exists_coadjointRepresentation_eq_bilinForm_weylAdjointRepresentation hB μ w
    exact ⟨g, congrArg (LinearMap.domRestrict · t) hg⟩

/-- **Heights attain their maxima at Weyl group points.** Let `T` be a maximal torus of a compact
Lie group `G`, `B` an `Ad`-invariant inner product on `𝔤`, and `t` the image of the Lie algebra `𝔱`
of `T`. For `μ ∈ 𝔱`, `ν = B (e μ)` and every `X ∈ t`, regular or not, some Weyl group element `w`
satisfies `(Ad*_g ν) X ≤ ⟨B (e (w μ)), X⟩` for every `g ∈ G`. -/
theorem exists_forall_coadjointRepresentation_apply_le [CompactSpace G]
    (hT : IsMaximalTorus T) (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hBs : B.IsSymm) (hpos : ∀ a, a ≠ 0 → 0 < B a a)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) (X : t) :
    ∃ w : T.normalizerQuotient, ∀ g : G,
      coadjointRepresentation ℝ I G g
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ)) X ≤
        B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint (T.weylAdjointRepresentation (I := I) w μ)) X := by
  have := hT.finite_normalizerQuotient (I := I)
  -- Take `w₀` maximizing `⟨B (e (w μ)), X⟩` over the finite Weyl group; evaluation at `X` is
  -- linear, so its value on the convex hull of the projected Weyl orbit is at most this maximum.
  obtain ⟨w₀, hw₀⟩ := Finite.exists_max fun w : T.normalizerQuotient ↦
    B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint (T.weylAdjointRepresentation (I := I) w μ)) X
  refine ⟨w₀, fun g ↦ ?_⟩
  obtain ⟨_, ⟨w, rfl⟩, hle⟩ :=
    ((Module.Dual.eval ℝ t X).convexOn convex_univ).exists_ge_of_mem_convexHull (subset_univ _)
      (domRestrict_coadjointRepresentation_mem_convexHull hT hB hBs hpos ht μ g)
  exact hle.trans (hw₀ w)

/-- **Kostant's convexity theorem on subspaces of `t*`.** Let `T` be a maximal torus of a compact
connected Lie group `G`, `B` an `Ad`-invariant inner product on `𝔤`, and `t` the image of the Lie
algebra `𝔱` of `T`. For `μ ∈ 𝔱`, `ν = B (e μ)` and every subspace `s ⊆ t`, the restrictions to `s`
of the covectors of the coadjoint orbit of `ν` form exactly the convex hull of the restrictions to
`s` of the covectors `B (e (w μ))`, `w` in the Weyl group:
`pr_s (G · ν) = conv (pr_s (W · ν))`. -/
theorem range_domRestrict_coadjointRepresentation_eq_convexHull_of_le
    [CompactSpace G] [ConnectedSpace G] (hT : IsMaximalTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hBs : B.IsSymm) (hpos : ∀ a, a ≠ 0 → 0 < B a a)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) {s : Submodule ℝ (GroupLieAlgebra I G)}
    (hst : s ≤ t) :
    range (fun g : G ↦ (coadjointRepresentation ℝ I G g
        (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint μ))).domRestrict s) =
      convexHull ℝ (range fun w : T.normalizerQuotient ↦
        (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint
            (T.weylAdjointRepresentation (I := I) w μ))).domRestrict s) := by
  -- Restriction from `t` to `s` is the linear map dual to the inclusion `s → t`.
  have hR (φ : Dual ℝ (GroupLieAlgebra I G)) :
      (Submodule.inclusion hst).dualMap (φ.domRestrict t) = φ.domRestrict s := by
    ext
    simp
  -- So the projection to `s*` of the orbit is a linear image of its convex projection to `t*`.
  have hconv := (Module.Dual.convex_range_domRestrict_coadjointRepresentation_of_isClosed
    (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint μ)) hT.isTorus.isCompact.isClosed ht).linear_image
    (Submodule.inclusion hst).dualMap
  rw [← range_comp] at hconv
  simp only [comp_def, hR] at hconv
  refine subset_antisymm ?_ (convexHull_min ?_ hconv)
  · -- The inclusion `pr_t (G · ν) ⊆ conv (pr_t (W · ν))` restricts to `s`.
    rintro _ ⟨g, rfl⟩
    have hmem := mem_image_of_mem (Submodule.inclusion hst).dualMap
      (domRestrict_coadjointRepresentation_mem_convexHull hT hB hBs hpos ht μ g)
    rw [LinearMap.image_convexHull, ← range_comp] at hmem
    simpa only [comp_def, hR] using hmem
  · rintro _ ⟨w, rfl⟩
    obtain ⟨g, hg⟩ := exists_coadjointRepresentation_eq_bilinForm_weylAdjointRepresentation hB μ w
    exact ⟨g, congrArg (LinearMap.domRestrict · s) hg⟩

/-- **Kostant's convexity theorem.** Let `T` be a maximal torus of a compact connected Lie group
`G`, `B` an `Ad`-invariant inner product on `𝔤`, and `t` the image of the Lie algebra `𝔱` of `T`.
For `μ ∈ 𝔱` and `ν = B (e μ)`, the projection of the coadjoint orbit of `ν` to `t*` is the convex
hull of the projected Weyl orbit: `pr_t (G · ν) = conv (pr_t (W · ν))`. -/
theorem range_domRestrict_coadjointRepresentation_eq_convexHull
    [CompactSpace G] [ConnectedSpace G] (hT : IsMaximalTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hBs : B.IsSymm) (hpos : ∀ a, a ≠ 0 → 0 < B a a)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) :
    range (fun g : G ↦ (coadjointRepresentation ℝ I G g
        (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint μ))).domRestrict t) =
      convexHull ℝ (range fun w : T.normalizerQuotient ↦
        (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint
            (T.weylAdjointRepresentation (I := I) w μ))).domRestrict t) :=
  range_domRestrict_coadjointRepresentation_eq_convexHull_of_le hT hB hBs hpos ht μ le_rfl

/-- **Kostant's convexity theorem for a covector of `t`.** Let `T` be a maximal torus of a compact
connected Lie group `G`, `B` an `Ad`-invariant inner product on `𝔤`, and `t` the image of the Lie
algebra `𝔱` of `T`. For `p ∈ t`, the projection to `t*` of the coadjoint orbit of `B p` is the
convex hull of the projections of the covectors `B q` of the points `q ∈ t` in that orbit. These
points form the Weyl orbit of `p` (`orbitRel_coadjointRepresentation_iff_mem_range_weylOrbitPoint`),
so this is `pr_t (G · B p) = conv (pr_t (W · B p))` without reference to the Weyl group. -/
theorem range_domRestrict_coadjointRepresentation_eq_convexHull_image
    [CompactSpace G] [ConnectedSpace G] (hT : IsMaximalTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hBs : B.IsSymm) (hpos : ∀ a, a ≠ 0 → 0 < B a a)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (p : t) :
    range (fun g : G ↦ (coadjointRepresentation ℝ I G g (B p)).domRestrict t) =
      convexHull ℝ ((fun q : t ↦ (B q).domRestrict t) ''
        {q | (coadjointRepresentation ℝ I G).orbitRel (B p) (B q)}) := by
  have hsep : B.SeparatingLeft := fun a ha ↦ by_contra fun h ↦ (hpos a h).ne' (ha a)
  -- Write `p = e μ` with `μ ∈ 𝔱`; the points of `t` in the orbit of `B p` are the `w μ`.
  obtain ⟨μ, hμ, hμp⟩ := (ht ▸ p.property : (p : GroupLieAlgebra I G) ∈
    (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
  have hp : (p : GroupLieAlgebra I G) = leftInvariantDerivationLieEquivGroupLieAlgebra (I := I)
      (G := G) BoundarylessManifold.isInteriorPoint
        ((⟨μ, hμ⟩ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) :
          LeftInvariantDerivation I G) :=
    hμp.symm
  have hset : {q : t | (coadjointRepresentation ℝ I G).orbitRel (B p) (B q)} =
      range (weylOrbitPoint ht ⟨μ, hμ⟩) := by
    ext q
    rw [mem_ofPred_eq, hp, orbitRel_coadjointRepresentation_iff_mem_range_weylOrbitPoint hT hB hsep]
  rw [hset, ← range_comp, hp]
  simpa only [comp_def, coe_weylOrbitPoint] using
    range_domRestrict_coadjointRepresentation_eq_convexHull hT hB hBs hpos ht ⟨μ, hμ⟩

end TauCeti.Lie
