/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Coadjoint.Height.Chamber
public import TauCeti.Geometry.Symplectic.Coadjoint.Height.Kostant

/-!
# The chamber map of a moment map

Let `T` be a maximal torus of a compact connected Lie group `G`, let `B` be an `Ad`-invariant form
with trivial left radical on `𝔤`, and let `𝔤 = t + Σ F_i` be a root-plane decomposition over the
image `t` of the Lie algebra of `T`, with roots `α_i`. For `X ∈ t` at which no root vanishes, every
coadjoint orbit contains the covector `B p` of exactly one point `p` of the closed Weyl chamber
`C = {p ∈ t | α_i(p) α_i(X) ≥ 0}` (`TauCeti.closedChamber`), and `p ↦ G · B p` is a homeomorphism
from `C` onto the coadjoint orbit space `𝔤* / Ad* G`
(`TauCeti.IsRootPlaneDecomposition.chamberCoadjointOrbitHomeomorph`).

For a map `μ : M → 𝔤*`, for instance the moment map of a Hamiltonian `G`-space, the **chamber map**
`μ₊ : M → C` (`TauCeti.IsRootPlaneDecomposition.chamberMap`) sends `x` to the point of `C` whose
covector lies in the coadjoint orbit of `μ x`. It is the composite of `μ` with the quotient map
`𝔤* → 𝔤* / Ad* G ≃ C`. Kirwan's convexity theorem is a statement about this map: for a compact
connected Hamiltonian `G`-space, its image is a convex polytope and its fibres are connected. This
file develops the map and its basic properties, which hold for every coadjoint-equivariant map:

* **Characterization.** `μ₊ x` is the point of `C` with `B (μ₊ x)` in the coadjoint orbit of `μ x`
  (`orbitRel_chamberMap`, `chamberMap_eq_iff`), and two points have the same image exactly when
  their values lie in one coadjoint orbit (`chamberMap_eq_chamberMap_iff`).
* **Continuity.** `μ₊` is continuous when `μ` is (`continuous_chamberMap`), since it is the
  composite of `μ`, the quotient map and the inverse of the chamber homeomorphism
  (`chamberMap_eq_chamberCoadjointOrbitHomeomorph_symm`). So the points `x` at which `μ x` is the
  covector `B (μ₊ x)` form a closed set (`isClosed_setOf_apply_eq_chamberMap`).
* **Invariance and image.** If `G` acts on `M` and `μ (g • x) = Ad*_g (μ x)`, as for an equivariant
  moment map (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.apply_smul`), then `μ₊` is invariant
  (`chamberMap_smul`), every orbit meets the fibre of `μ` over the covector of its chamber value
  (`exists_apply_smul_eq_chamberMap`), and its image is the set of points of `C` whose covectors
  are values of `μ` (`range_chamberMap`): the image of `μ₊` is `μ(M) ∩ t*₊`, read in `t` through
  `B`. When `M` is compact and `μ` continuous, this set is compact
  (`TauCeti.isCompact_closedChamber_inter_preimage` with `K = μ(M)`, proved for any compact set of
  covectors of any finite-dimensional space in `TauCeti.Geometry.Convex.Cone.ClosedChamber`).
* **Fibres.** The fibre of `μ₊` over `p` is the saturation `G · μ⁻¹(B p)` of the fibre of `μ`
  (`preimage_chamberMap_singleton`). So it is preconnected when the fibre of `μ` is
  (`isPreconnected_preimage_chamberMap_singleton`).
* **Torus projections.** The projection of `μ(M)` to `t*` is the union, over the points `p` of the
  image of `μ₊`, of the convex hulls of the projected Weyl orbits `W · B p`
  (`range_domRestrict_eq_biUnion_convexHull_chamberMap`). This is Kostant's convexity theorem
  (`TauCeti.Lie.range_domRestrict_coadjointRepresentation_eq_convexHull_image`) applied to each
  coadjoint orbit meeting `μ(M)`, in the form for an arbitrary equivariant map
  (`TauCeti.Lie.range_domRestrict_eq_iUnion_convexHull`). So the image of `μ₊` determines the
  image of the torus moment map `pr_t ∘ μ` of the restricted action.

For a coadjoint orbit `O`, with the orbit map `[g] ↦ Ad*_g ν` as moment map, `μ₊` is constant,
with value the unique point of `C` in the orbit (`chamberMap_orbitMap`): the chamber image of a
nonzero coadjoint orbit of `SU(2)`, a sphere, is one point, while by Kostant's theorem its torus
projection is the segment joining the projections of the two points of its Weyl orbit. The full
image `μ(M) ⊆ 𝔤*` of a Hamiltonian `G`-space need not be convex, as this sphere shows, which is why
Kirwan's theorem is stated for `μ₊`.

## Main definitions

* `TauCeti.IsRootPlaneDecomposition.chamberMap`: the chamber map `μ₊ : M → C`.

## Main results

All in the namespace `TauCeti.IsRootPlaneDecomposition`, except the one written in full,
`TauCeti.Lie.range_domRestrict_eq_iUnion_convexHull`.

* `chamberMap_eq_iff`, `orbitRel_chamberMap`: characterization of `μ₊`.
* `chamberMap_eq_chamberMap_iff`: the fibres of `μ₊` are the preimages of coadjoint orbits.
* `continuous_chamberMap`: `μ₊` is continuous.
* `isClosed_setOf_apply_eq_chamberMap`: the points `x` with `μ x = B (μ₊ x)` form a closed set.
* `chamberMap_smul`, `range_chamberMap`, `range_coe_chamberMap`: for an equivariant map, `μ₊` is
  invariant and its image is `μ(M) ∩ t*₊`.
* `exists_apply_smul_eq_chamberMap`: for an equivariant map, some translate `g • x` has
  `μ (g • x) = B (μ₊ x)`.
* `preimage_chamberMap_singleton`, `isPreconnected_preimage_chamberMap_singleton`: the fibres of
  `μ₊` are the saturations of the fibres of `μ`, and are preconnected when those are.
* `chamberMap_orbitMap`: the chamber map of a coadjoint orbit is constant.
* `TauCeti.Lie.range_domRestrict_eq_iUnion_convexHull`,
  `range_domRestrict_eq_biUnion_convexHull_chamberMap`: the torus projection of the image of an
  equivariant map is the union of the Kostant polytopes of the coadjoint orbits it meets.

## References

* F. Kirwan, *Convexity properties of the moment mapping, III*, Invent. Math. 77 (1984), 547–552.
* E. Lerman, E. Meinrenken, S. Tolman and C. Woodward, *Nonabelian convexity by symplectic cuts*,
  Topology 37 (1998), 245–259, Theorem 1.1 (arXiv:dg-ga/9603015).
* V. Guillemin and S. Sternberg, *Convexity properties of the moment mapping, II*, Invent. Math.
  77 (1984), 533–546.
-/

public section

noncomputable section

open Function Module Set Topology TauCeti TauCeti.Lie
open scoped Manifold ContDiff

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G] [ConnectedSpace G]
  {T : Subgroup G} [IsMulCommutative T] {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
  {t : Submodule ℝ (GroupLieAlgebra I G)} {M : Type*}

/-! ### Torus projections of the image of an equivariant map -/

namespace TauCeti.Lie

/-- **The torus projection of the image of an equivariant map.** Let `T` be a maximal torus of a
compact connected Lie group `G`, `B` an `Ad`-invariant inner product on `𝔤`, and `t` the image of
the Lie algebra `𝔱` of `T`. If `G` acts on `M` and `μ : M → 𝔤*` is coadjoint-equivariant, then the
projection of `μ(M)` to `t*` is the union over `x ∈ M` of the convex hulls of the projections of
the covectors `B q`, `q ∈ t`, lying in the coadjoint orbit of `μ x`: the union of the Kostant
polytopes of the coadjoint orbits meeting `μ(M)`. -/
theorem range_domRestrict_eq_iUnion_convexHull [MulAction G M] (hT : IsMaximalTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hBs : B.IsSymm) (hpos : ∀ a, a ≠ 0 → 0 < B a a)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    {μ : M → Dual ℝ (GroupLieAlgebra I G)}
    (hμ : ∀ (g : G) (x : M), μ (g • x) = coadjointRepresentation ℝ I G g (μ x)) :
    range (fun x ↦ (μ x).domRestrict t) =
      ⋃ x, convexHull ℝ ((fun q : t ↦ (B q).domRestrict t) ''
        {q | (coadjointRepresentation ℝ I G).orbitRel (μ x) (B q)}) := by
  have hsep : B.SeparatingLeft := fun a ha ↦ by_contra fun h ↦ (hpos a h).ne' (ha a)
  -- Each `μ x` lies in the coadjoint orbit of `B p` for some `p ∈ t`, and the points of `t` in
  -- that orbit, and the projection of the orbit, depend only on the orbit.
  have hp (x : M) : ∃ p : t, (coadjointRepresentation ℝ I G).orbitRel (μ x) (B p) := by
    obtain ⟨g, Y, hY, hgY⟩ := hT.exists_coadjointRepresentation_apply_eq hB hsep (μ x)
    refine ⟨weylOrbitPoint ht ⟨Y, hY⟩ 1, (coadjointRepresentation ℝ I G).orbitRel.trans
      ((Representation.orbitRel_apply _).mpr ⟨g⁻¹, ?_⟩)
      ((orbitRel_coadjointRepresentation_iff_mem_range_weylOrbitPoint hT hB hsep ht _ _).mpr
        ⟨1, rfl⟩)⟩
    rw [← hgY, Representation.inv_self_apply]
  -- Points of `t` in the orbit of `μ x` are the points in the orbit of any `B p` related to it.
  have hset {x : M} {p : t} (hxp : (coadjointRepresentation ℝ I G).orbitRel (μ x) (B p)) :
      {q : t | (coadjointRepresentation ℝ I G).orbitRel (μ x) (B q)} =
        {q : t | (coadjointRepresentation ℝ I G).orbitRel (B p) (B q)} := by
    simp_rw [← Quotient.eq (r := (coadjointRepresentation ℝ I G).orbitRel), Quotient.sound hxp]
  ext ν
  simp only [mem_range, mem_iUnion]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨p, hxp⟩ := hp x
    refine ⟨x, ?_⟩
    obtain ⟨g, hg⟩ := (Representation.orbitRel_apply _).mp hxp
    rw [hset hxp, ← range_domRestrict_coadjointRepresentation_eq_convexHull_image hT hB hBs hpos ht]
    exact ⟨g, congrArg (LinearMap.domRestrict · t) hg⟩
  · rintro ⟨x, hν⟩
    obtain ⟨p, hxp⟩ := hp x
    obtain ⟨g, hg⟩ := (Representation.orbitRel_apply _).mp hxp
    rw [hset hxp, ← range_domRestrict_coadjointRepresentation_eq_convexHull_image hT hB hBs hpos
      ht] at hν
    -- A covector `Ad*_k (B p)` of the orbit is `Ad*_(k g⁻¹) (μ x) = μ (k g⁻¹ • x)`.
    obtain ⟨k, rfl⟩ := hν
    refine ⟨(k * g⁻¹) • x, ?_⟩
    rw [hμ, ← hg, map_mul, mul_apply_eq_comp, Representation.inv_self_apply]

end TauCeti.Lie

/-! ### The chamber map -/

namespace TauCeti.IsRootPlaneDecomposition

variable {ι : Type*} [Finite ι] {α : ι → Dual ℝ t} {F : ι → Submodule ℝ (GroupLieAlgebra I G)}
  {J : (i : ι) → End ℝ (F i)}

/-- **The chamber map.** In a root-plane decomposition `𝔤 = t + Σ F_i` with planes of dimension two
over the image `t` of the Lie algebra of a maximal torus of a compact connected Lie group, for an
invariant form `B` with trivial left radical and `X ∈ t` at which no root vanishes, a map
`μ : M → 𝔤*` induces the map `μ₊ : M → C_X` to the closed Weyl chamber of `X` which sends `x` to
the unique point `p` of `C_X` with `B p` in the coadjoint orbit of `μ x`. -/
def chamberMap (hD : IsRootPlaneDecomposition B t α F J) (hT : IsMaximalTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    {X : t} (hX : ∀ i, α i X ≠ 0) (μ : M → Dual ℝ (GroupLieAlgebra I G)) (x : M) :
    closedChamber α X :=
  ⟨_, (hD.existsUnique_mem_closedChamber_and_orbitRel_coadjointRepresentation hT hB hsep hF ht hX
    (μ x)).exists.choose_spec.1⟩

variable (hD : IsRootPlaneDecomposition B t α F J) (hT : IsMaximalTorus T)
  (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
  (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
  (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
    (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
  {X : t} (hX : ∀ i, α i X ≠ 0) {μ : M → Dual ℝ (GroupLieAlgebra I G)}

/-- The covector of `μ₊ x` lies in the coadjoint orbit of `μ x`. -/
theorem orbitRel_chamberMap (x : M) :
    (coadjointRepresentation ℝ I G).orbitRel (μ x) (B (hD.chamberMap hT hB hsep hF ht hX μ x)) :=
  (hD.existsUnique_mem_closedChamber_and_orbitRel_coadjointRepresentation hT hB hsep hF ht hX
    (μ x)).exists.choose_spec.2

/-- **Characterization of the chamber map.** `μ₊ x` is the point `p` of the closed chamber whose
covector `B p` lies in the coadjoint orbit of `μ x`. -/
theorem chamberMap_eq_iff {x : M} {p : closedChamber α X} :
    hD.chamberMap hT hB hsep hF ht hX μ x = p ↔
      (coadjointRepresentation ℝ I G).orbitRel (μ x) (B p) := by
  refine ⟨fun h ↦ h ▸ hD.orbitRel_chamberMap hT hB hsep hF ht hX x, fun h ↦ Subtype.ext ?_⟩
  exact (hD.existsUnique_mem_closedChamber_and_orbitRel_coadjointRepresentation hT hB hsep hF ht hX
    (μ x)).unique ⟨(hD.chamberMap hT hB hsep hF ht hX μ x).property,
      hD.orbitRel_chamberMap hT hB hsep hF ht hX x⟩ ⟨p.property, h⟩

/-- **The fibres of the chamber map.** Two points have the same image under `μ₊` exactly when
their values under `μ` lie in one coadjoint orbit. -/
theorem chamberMap_eq_chamberMap_iff {x y : M} :
    hD.chamberMap hT hB hsep hF ht hX μ x = hD.chamberMap hT hB hsep hF ht hX μ y ↔
      (coadjointRepresentation ℝ I G).orbitRel (μ x) (μ y) := by
  rw [chamberMap_eq_iff]
  have hy := hD.orbitRel_chamberMap hT hB hsep hF ht hX (μ := μ) y
  exact ⟨fun h ↦ (coadjointRepresentation ℝ I G).orbitRel.trans h
      ((coadjointRepresentation ℝ I G).orbitRel.symm hy),
    fun h ↦ (coadjointRepresentation ℝ I G).orbitRel.trans h hy⟩

/-- The chamber map is the composite of `μ`, the quotient map onto the coadjoint orbit space and
the inverse of the chamber quotient homeomorphism `chamberCoadjointOrbitHomeomorph`. -/
theorem chamberMap_eq_chamberCoadjointOrbitHomeomorph_symm
    [TopologicalSpace (Dual ℝ (GroupLieAlgebra I G))]
    [IsModuleTopology ℝ (Dual ℝ (GroupLieAlgebra I G))] (x : M) :
    hD.chamberMap hT hB hsep hF ht hX μ x =
      (hD.chamberCoadjointOrbitHomeomorph hT hB hsep hF ht hX).symm
        (Quotient.mk (coadjointRepresentation ℝ I G).orbitRel (μ x)) := by
  rw [chamberMap_eq_iff]
  exact hD.orbitRel_chamberCoadjointOrbitHomeomorph_symm_mk hT hB hsep hF ht hX (μ x)

/-- **The chamber map is continuous**, for a continuous map `μ` into `𝔤*` with its module
topology. -/
theorem continuous_chamberMap [TopologicalSpace M]
    [TopologicalSpace (Dual ℝ (GroupLieAlgebra I G))]
    [IsModuleTopology ℝ (Dual ℝ (GroupLieAlgebra I G))] (hμ : Continuous μ) :
    Continuous (hD.chamberMap hT hB hsep hF ht hX μ) := by
  simp_rw [funext (hD.chamberMap_eq_chamberCoadjointOrbitHomeomorph_symm hT hB hsep hF ht hX
    (μ := μ))]
  exact (hD.chamberCoadjointOrbitHomeomorph hT hB hsep hF ht hX).symm.continuous.comp
    (continuous_quot_mk.comp hμ)

/-- The points at which `μ` is the covector of its chamber map form a closed set, for a continuous
map `μ` into `𝔤*` with its module topology. -/
theorem isClosed_setOf_apply_eq_chamberMap [TopologicalSpace M]
    [TopologicalSpace (Dual ℝ (GroupLieAlgebra I G))]
    [IsModuleTopology ℝ (Dual ℝ (GroupLieAlgebra I G))] (hμ : Continuous μ) :
    IsClosed {y | μ y = B (hD.chamberMap hT hB hsep hF ht hX μ y : t)} := by
  -- Compare in the continuous dual, where the two sides are continuous.
  let e : Dual ℝ (GroupLieAlgebra I G) ≃ₗ[ℝ] StrongDual ℝ E :=
    LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)
  have he : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have hBc : Continuous fun p : t ↦ e (B p) :=
    LinearMap.continuous_of_finiteDimensional (e.toLinearMap ∘ₗ B ∘ₗ t.subtype)
  convert isClosed_eq (he.comp hμ)
    (hBc.comp (continuous_subtypeVal.comp (hD.continuous_chamberMap hT hB hsep hF ht hX hμ)))
    using 1
  ext y
  exact e.injective.eq_iff.symm

/-- **The chamber map of an equivariant map is invariant.** If `μ (g • x) = Ad*_g (μ x)`, then
`μ₊ (g • x) = μ₊ x`. -/
theorem chamberMap_smul [MulAction G M]
    (hμ : ∀ (g : G) (x : M), μ (g • x) = coadjointRepresentation ℝ I G g (μ x)) (g : G) (x : M) :
    hD.chamberMap hT hB hsep hF ht hX μ (g • x) = hD.chamberMap hT hB hsep hF ht hX μ x :=
  (hD.chamberMap_eq_chamberMap_iff hT hB hsep hF ht hX).mpr
    ((Representation.orbitRel_apply _).mpr ⟨g, (hμ g x).symm⟩)

/-- **The chamber value is attained on the orbit.** If `μ (g • x) = Ad*_g (μ x)`, then some
translate `g • x` of `x` has `μ (g • x) = B (μ₊ x)`. -/
theorem exists_apply_smul_eq_chamberMap [MulAction G M]
    (hμ : ∀ (g : G) (x : M), μ (g • x) = coadjointRepresentation ℝ I G g (μ x)) (x : M) :
    ∃ g : G, μ (g • x) = B (hD.chamberMap hT hB hsep hF ht hX μ x : t) := by
  obtain ⟨g, hg⟩ := (Representation.orbitRel_apply _).mp
    ((coadjointRepresentation ℝ I G).orbitRel.symm (hD.orbitRel_chamberMap hT hB hsep hF ht hX x))
  exact ⟨g, by rw [hμ, hg]⟩

/-- **The image of the chamber map.** For a coadjoint-equivariant map `μ`, the image of `μ₊` is
the set of points `p` of the closed chamber whose covectors `B p` are values of `μ`: it is
`μ(M) ∩ t*₊`, read in `t` through `B`. -/
theorem range_chamberMap [MulAction G M]
    (hμ : ∀ (g : G) (x : M), μ (g • x) = coadjointRepresentation ℝ I G g (μ x)) :
    range (hD.chamberMap hT hB hsep hF ht hX μ) =
      {p : closedChamber α X | B ((p : t) : GroupLieAlgebra I G) ∈ range μ} := by
  ext p
  refine ⟨?_, ?_⟩
  · -- `Ad*_g (μ x) = B p` is the value of `μ` at `g • x`.
    rintro ⟨x, rfl⟩
    obtain ⟨g, hg⟩ := hD.exists_apply_smul_eq_chamberMap hT hB hsep hF ht hX hμ x
    exact ⟨g • x, hg⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, (hD.chamberMap_eq_iff hT hB hsep hF ht hX).mpr
      (hx ▸ (coadjointRepresentation ℝ I G).orbitRel.refl _)⟩

/-- **The image of the chamber map, in `t`.** For a coadjoint-equivariant map `μ`, the values of
`μ₊`, read in `t`, are the points `q` of the closed chamber whose covectors `B q` are values of
`μ`. -/
theorem range_coe_chamberMap [MulAction G M]
    (hμ : ∀ (g : G) (x : M), μ (g • x) = coadjointRepresentation ℝ I G g (μ x)) :
    range (fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)) =
      {q : t | q ∈ closedChamber α X ∧ B (q : GroupLieAlgebra I G) ∈ range μ} := by
  rw [range_comp' Subtype.val, hD.range_chamberMap hT hB hsep hF ht hX hμ]
  ext q
  simp [and_comm]

/-- **The fibres of the chamber map are saturated fibres.** For a coadjoint-equivariant map `μ`,
the fibre of `μ₊` over a point `p` of the closed chamber is the saturation `G · μ⁻¹(B p)` of the
fibre of `μ` over `B p`. -/
theorem preimage_chamberMap_singleton [MulAction G M]
    (hμ : ∀ (g : G) (x : M), μ (g • x) = coadjointRepresentation ℝ I G g (μ x))
    (p : closedChamber α X) :
    hD.chamberMap hT hB hsep hF ht hX μ ⁻¹' {p} =
      (fun q : G × M ↦ q.1 • q.2) '' (univ ×ˢ (μ ⁻¹' {B p})) := by
  ext x
  simp only [mem_preimage, mem_singleton_iff, chamberMap_eq_iff, Representation.orbitRel_apply,
    mem_image, mem_prod, mem_univ, true_and, Prod.exists]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨g, g⁻¹ • x, ?_, smul_inv_smul g x⟩, ?_⟩
  · rw [hμ, ← hg, Representation.inv_self_apply]
  · rintro ⟨g, y, hy, rfl⟩
    exact ⟨g, by rw [hμ, hy]⟩

/-- **Connected fibres of `μ` give connected fibres of the chamber map.** For a continuous action
of the connected group `G` and a coadjoint-equivariant map `μ`, if the fibre of `μ` over the
covector `B p` of a point `p` of the closed chamber is preconnected, so is the fibre of `μ₊` over
`p`, its saturation. -/
theorem isPreconnected_preimage_chamberMap_singleton [TopologicalSpace M] [MulAction G M]
    [ContinuousSMul G M]
    (hμ : ∀ (g : G) (x : M), μ (g • x) = coadjointRepresentation ℝ I G g (μ x))
    {p : closedChamber α X} (hp : IsPreconnected (μ ⁻¹' {B p})) :
    IsPreconnected (hD.chamberMap hT hB hsep hF ht hX μ ⁻¹' {p}) := by
  rw [hD.preimage_chamberMap_singleton hT hB hsep hF ht hX hμ]
  exact (isPreconnected_univ.prod hp).image _ continuous_smul.continuousOn

/-- **The chamber map of a coadjoint orbit is constant.** For the orbit map
`G ⧸ G_ν → 𝔤*`, `[g] ↦ Ad*_g ν`, of a covector `ν`, the moment map of the coadjoint orbit of `ν`,
the chamber map is constant, with value the point `p` of the closed chamber with `B p` in the
orbit of `ν`. -/
theorem chamberMap_orbitMap {ν : Dual ℝ (GroupLieAlgebra I G)} {p : closedChamber α X}
    (hp : (coadjointRepresentation ℝ I G).orbitRel ν (B p))
    (y : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) :
    hD.chamberMap hT hB hsep hF ht hX ((coadjointRepresentation ℝ I G).orbitMap ν) y = p := by
  induction y using QuotientGroup.induction_on with | H g => ?_
  rw [chamberMap_eq_iff, Representation.orbitMap_mk]
  exact (coadjointRepresentation ℝ I G).orbitRel.trans
    ((Representation.orbitRel_apply _).mpr ⟨g, rfl⟩) hp

/-- **The torus projection is determined by the chamber image.** Let `T` be a maximal torus of a
compact connected Lie group, `B` an `Ad`-invariant inner product on `𝔤`, `𝔤 = t + Σ F_i` a
root-plane decomposition over the image `t` of the Lie algebra of `T`, and `X ∈ t` regular. For a
coadjoint-equivariant map `μ`, the projection of `μ(M)` to `t*` is the union over the points `p` of
the image of `μ₊` of the convex hulls of the projections of the covectors `B q`, `q ∈ t`, lying in
the coadjoint orbit of `B p`, that is of the projected Weyl orbits `W · B p`. -/
theorem range_domRestrict_eq_biUnion_convexHull_chamberMap [MulAction G M]
    (hBs : B.IsSymm) (hpos : ∀ a, a ≠ 0 → 0 < B a a)
    (hμ : ∀ (g : G) (x : M), μ (g • x) = coadjointRepresentation ℝ I G g (μ x)) :
    range (fun x ↦ (μ x).domRestrict t) =
      ⋃ p ∈ range (hD.chamberMap hT hB hsep hF ht hX μ),
        convexHull ℝ ((fun q : t ↦ (B q).domRestrict t) ''
          {q | (coadjointRepresentation ℝ I G).orbitRel (B (p : t)) (B q)}) := by
  rw [range_domRestrict_eq_iUnion_convexHull hT hB hBs hpos ht hμ, biUnion_range]
  refine iUnion_congr fun x ↦ ?_
  -- The coadjoint orbits of `μ x` and of `B (μ₊ x)` are equal.
  simp_rw [← Quotient.eq (r := (coadjointRepresentation ℝ I G).orbitRel),
    Quotient.sound (hD.orbitRel_chamberMap hT hB hsep hF ht hX (μ := μ) x)]

end TauCeti.IsRootPlaneDecomposition
