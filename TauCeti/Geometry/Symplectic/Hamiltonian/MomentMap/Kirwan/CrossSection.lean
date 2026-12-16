/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.Basic
public import TauCeti.RepresentationTheory.ReflectingHyperplane.FundamentalDomain
import TauCeti.Algebra.Group.Action.Pointwise.Set
import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.Geometry.Lie.Subgroup.Torus.OrbitType

/-!
# The principal cross-section of an equivariant moment map

Let `T` be a maximal torus of a compact connected Lie group `G`, let `B` be an `Ad`-invariant form
with trivial left radical on `𝔤`, and let `𝔤 = t + Σ F_i` be a root-plane decomposition over the
image `t` of the Lie algebra of `T`, with roots `α_i`. Fix `X ∈ t` at which no root vanishes, with
closed Weyl chamber `C = {p ∈ t | α_i(p) α_i(X) ≥ 0}` (`TauCeti.closedChamber`) and open chamber
`C° = {p ∈ t | α_i(p) α_i(X) > 0}` (`TauCeti.openChamber`). For an action of `G` on a set `M` and
a coadjoint-equivariant map `μ : M → 𝔤*`, such as the moment map of a Hamiltonian `G`-space, the
**principal cross-section** is

`Y = μ⁻¹(B(C°)) = {y ∈ M | μ y = B p for some p ∈ C°}`.

Kirwan's convexity theorem is proved by restricting the action to `Y`, which is the symplectic
cross-section of Guillemin–Sternberg for the principal face of the chamber; on it the action of
`G` reduces to an action of `T`. This file proves the group-level comparisons that make this
reduction work, for every coadjoint-equivariant map, with no smooth or symplectic structure on `M`.

* **`Y` is `T`-invariant.** The torus fixes every covector `B p`, `p ∈ t`
  (`TauCeti.Lie.le_stabilizer_coadjointRepresentation_of_mem_lieSubalgebraOfSubgroup`), so
  `μ (g • y) = μ y` for `g ∈ T` whenever `μ y ∈ B(t)`
  (`TauCeti.Lie.apply_smul_eq_of_mem_torus`). For a regular `p`, in particular for `p ∈ C°`, the
  coadjoint stabilizer of `B p` is exactly `T`
  (`TauCeti.IsRootPlaneDecomposition.stabilizer_coadjointRepresentation_apply_eq_iff`).
* **The stabilizer comparison.** If `μ y = B p` and `μ (g • y) = B q` for points `p` and `q` of
  the closed chamber, then `q = p` and `g` fixes `B p` (`eq_of_apply_smul_eq_of_mem_closedChamber`,
  `mem_stabilizer_of_apply_smul_eq_of_mem_closedChamber`). For `y ∈ Y`, that is for `p ∈ C°`, this
  says `g ∈ T` (`mem_torus_of_mem_openChamber_of_apply_smul_eq`):
  the elements of `G` carrying a point of `Y` into `Y` are exactly those of `T`
  (`exists_mem_openChamber_apply_smul_eq_iff`). So two points `g • y` and `h • y'` with
  `y, y' ∈ Y` agree only when `h⁻¹ g ∈ T` (`inv_mul_mem_torus_of_smul_eq_smul`): the map
  `G ×_T Y → M`, `[g, y] ↦ g • y`, is injective.
* **The comparison at a wall point.** For `p ∈ t` on a wall of the chamber, the same argument
  compares with the coadjoint stabilizer `G_p` of `B p`: if `μ y = B q` for `q ∈ C` in the open star
  of `p`, every root not vanishing at `p` not vanishing at `q`, and `μ (g • y) ∈ B(C)`, then
  `g ∈ G_p` (`mem_stabilizer_of_apply_smul_eq_of_forall_apply_ne_zero`), since `G_q ≤ G_p`
  (`TauCeti.IsRootPlaneDecomposition.stabilizer_coadjointRepresentation_apply_le_iff`). So two
  points `g • y` and `h • y'` agree only when `h⁻¹ g ∈ G_p`
  (`inv_mul_mem_stabilizer_of_smul_eq_smul`). This is the group-level comparison for the
  symplectic cross-section at `p` of
  `TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.CrossSection.Wall`.
* **The larger cross-section `{x | μ x ∈ 𝔪°}`.** Write `𝔪 = ⨆ i, F_i` for the sum of the root
  planes. If `μ x = B p` with `p ∈ t` regular, then the stabilizer of `x` in `G` lies in `T`
  (`stabilizer_le_of_apply_eq`). Whenever the chamber map sends `x` into the open chamber and
  `μ x ∈ 𝔪°`, `μ x` is such a covector (`exists_eq_and_forall_apply_ne_zero_of_chamberMap`).
* **The saturation.** The chamber map `μ₊` (`TauCeti.IsRootPlaneDecomposition.chamberMap`) is `p`
  on the fibre `μ⁻¹(B p)` of a point `p` of the chamber (`chamberMap_eq_of_apply_eq`), and the
  saturation `G · Y` is the preimage `μ₊⁻¹(C°)` of the open chamber
  (`chamberMap_mem_openChamber_iff`). For continuous `μ` it is open
  (`isOpen_setOf_chamberMap_mem_openChamber`), and so, for any `p ∈ t`, is the set of points over
  the open star of `p`, where `α_i(μ₊ x) ≠ 0` whenever `α_i(p) ≠ 0`
  (`isOpen_setOf_forall_apply_chamberMap_ne_zero`).

Together, `G · Y = μ₊⁻¹(C°)` is an open `G`-invariant set on which `[g, y] ↦ g • y` identifies
`G ×_T Y` with `G · Y`. The smooth and symplectic structure of `Y` is a separate question: it is the
level of `μ` restricted to the sum of the root planes, which is regular along `Y` because the
Kirillov form of a regular covector is nondegenerate on the root planes
(`TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.CrossSection`).

## Main results

* `TauCeti.Lie.apply_smul_eq_of_mem_torus`: the torus preserves the values of `μ` in `B(t)`.

The remaining results are in the namespace `TauCeti.IsRootPlaneDecomposition`.

* `eq_of_apply_smul_eq_of_mem_closedChamber`,
  `mem_stabilizer_of_apply_smul_eq_of_mem_closedChamber`: the stabilizer comparison over the closed
  chamber.
* `mem_torus_of_mem_openChamber_of_apply_smul_eq`, `exists_mem_openChamber_apply_smul_eq_iff`:
  the stabilizer comparison for the principal cross-section.
* `inv_mul_mem_torus_of_smul_eq_smul`: injectivity of `G ×_T Y → M`.
* `mem_stabilizer_of_apply_smul_eq_of_forall_apply_ne_zero`,
  `inv_mul_mem_stabilizer_of_smul_eq_smul`: the stabilizer comparison at a point of a wall.
* `stabilizer_le_of_apply_eq`, `exists_eq_and_forall_apply_ne_zero_of_chamberMap`: the stabilizer
  comparison on `{x | μ x ∈ 𝔪°}`.
* `chamberMap_eq_of_apply_eq`, `chamberMap_mem_openChamber_of_apply_eq`,
  `chamberMap_mem_openChamber_iff`, `isOpen_setOf_chamberMap_mem_openChamber`: the saturation of
  `Y` is the open set `μ₊⁻¹(C°)`.
* `isOpen_univ_smul_inter_setOf_exists_mem_openChamber_apply_eq`: the saturation of every
  relatively open piece of `Y` is open in `M`. This needs only a torus, since a regular
  covector with stabilizer `T` forces maximality.
* `isOpen_setOf_forall_apply_chamberMap_ne_zero`: the points over the open star of `p` form an open
  set.

## References

* V. Guillemin and S. Sternberg, *Convexity properties of the moment mapping, II*, Invent. Math.
  77 (1984), 533–546 (the symplectic cross-section).
* E. Lerman, E. Meinrenken, S. Tolman and C. Woodward, *Nonabelian convexity by symplectic cuts*,
  Topology 37 (1998), 245–259, Section 3 (arXiv:dg-ga/9603015).
* F. Kirwan, *Convexity properties of the moment mapping, III*, Invent. Math. 77 (1984), 547–552.
-/

public section

noncomputable section

open Module (Dual finrank)
open Set
open scoped Manifold ContDiff Pointwise

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G] [ConnectedSpace G]
  {T : Subgroup G} [IsMulCommutative T] {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
  {t : Submodule ℝ (GroupLieAlgebra I G)} {M : Type*}

namespace TauCeti.Lie

omit [CompactSpace G] [ConnectedSpace G] in
/-- **The cross-section is torus invariant.** If `μ y = B p` for some `p ∈ t`, then every element
of the torus fixes the value of `μ`: `μ (g • y) = μ y` for `g ∈ T`. -/
theorem apply_smul_eq_of_mem_torus [MulAction G M] {μ : M → Dual ℝ (GroupLieAlgebra I G)}
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (hμ : ∀ (g : G) (x : M), μ (g • x) = coadjointRepresentation ℝ I G g (μ x))
    {g : G} (hg : g ∈ T) {y : M} {p : t} (hy : μ y = B p) :
    μ (g • y) = μ y := by
  rw [hμ, hy]
  exact le_stabilizer_coadjointRepresentation_apply hB ht p hg

end TauCeti.Lie

namespace TauCeti.IsRootPlaneDecomposition

open Lie

omit [IsMulCommutative T] in
/-- **The stabilizer comparison.** Let `T` be a torus of the compact connected Lie group `G` and
`μ` a coadjoint-equivariant map. If `μ y = B p` for a point `p ∈ t` at which no root vanishes,
then the stabilizer of `y` in `G` lies in `T`. -/
theorem stabilizer_le_of_apply_eq {ι : Type*} [Finite ι] {α : ι → Dual ℝ t}
    {F : ι → Submodule ℝ (GroupLieAlgebra I G)} {J : (i : ι) → Module.End ℝ (F i)}
    (hD : IsRootPlaneDecomposition B t α F J) (hT : IsTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (hV : ∀ i, F i ≠ ⊥)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    [MulAction G M] {μ : M → Dual ℝ (GroupLieAlgebra I G)}
    (hμ : ∀ (g : G) (x : M), μ (g • x) = coadjointRepresentation ℝ I G g (μ x)) {y : M} {p : t}
    (hy : μ y = B p) (hp : ∀ i, α i p ≠ 0) : MulAction.stabilizer G y ≤ T := by
  -- The coadjoint stabilizer of `B p` is `T`, and every `g` fixing `y` fixes `B p = μ y`.
  rw [← (hD.stabilizer_coadjointRepresentation_apply_eq_iff hT ht hB hsep
    (ne_zero_of_forall_apply_ne_zero hp) hV p).mpr hp]
  intro g hg
  rw [Representation.mem_stabilizer, ← hy, ← hμ, MulAction.mem_stabilizer_iff.mp hg]

end TauCeti.IsRootPlaneDecomposition

namespace TauCeti.IsRootPlaneDecomposition

open Lie

variable {ι : Type*} [Finite ι] {α : ι → Dual ℝ t} {F : ι → Submodule ℝ (GroupLieAlgebra I G)}
  {J : (i : ι) → Module.End ℝ (F i)}
  (hD : IsRootPlaneDecomposition B t α F J) (hT : IsMaximalTorus T)
  (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
  (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
  (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
    (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
  {X : t} (hX : ∀ i, α i X ≠ 0) {μ : M → Dual ℝ (GroupLieAlgebra I G)}

/-! ### The torus action on the cross-section -/

section Action

variable [MulAction G M]
  (hμ : ∀ (g : G) (x : M), μ (g • x) = coadjointRepresentation ℝ I G g (μ x))

include hD hT hB hsep hF ht hX hμ in
/-- **Elements of `G` preserve chamber representatives.** If `μ y = B p` and `μ (g • y) = B q`
for points `p` and `q` of the closed Weyl chamber of `X`, then `q = p`: the two covectors lie in
one coadjoint orbit, which meets the closed chamber once. -/
theorem eq_of_apply_smul_eq_of_mem_closedChamber {g : G} {y : M} {p q : t}
    (hp : p ∈ closedChamber α X) (hq : q ∈ closedChamber α X) (hy : μ y = B p)
    (hgy : μ (g • y) = B q) : q = p :=
  hD.eq_of_mem_closedChamber_of_orbitRel_coadjointRepresentation hT hB hsep hF ht hX hq hp
    ((Representation.orbitRel_apply _).mpr ⟨g, by rw [← hy, ← hμ, hgy]⟩)

include hD hT hB hsep hF ht hX hμ in
/-- **The stabilizer comparison over the chamber.** If `μ y = B p` and `μ (g • y) = B q` for points
`p` and `q` of the closed Weyl chamber of `X`, then `g` fixes `B p` under the coadjoint action. -/
theorem mem_stabilizer_of_apply_smul_eq_of_mem_closedChamber {g : G} {y : M} {p q : t}
    (hp : p ∈ closedChamber α X) (hq : q ∈ closedChamber α X) (hy : μ y = B p)
    (hgy : μ (g • y) = B q) : g ∈ (coadjointRepresentation ℝ I G).stabilizer (B p) := by
  rw [Representation.mem_stabilizer, ← hy, ← hμ, hgy,
    hD.eq_of_apply_smul_eq_of_mem_closedChamber hT hB hsep hF ht hX hμ hp hq hy hgy, hy]

include hD hT hB hsep hF ht hX hμ in
/-- **The stabilizer comparison of the principal cross-section.** If `μ y = B p` for a point `p`
of the open Weyl chamber of `X`, and `μ (g • y) = B q` for a point `q` of the closed chamber,
then `g` lies in the maximal torus `T`: since `p` is regular, `T` is the coadjoint stabilizer of
`B p` (`TauCeti.IsRootPlaneDecomposition.stabilizer_coadjointRepresentation_apply_eq_iff`). -/
theorem mem_torus_of_mem_openChamber_of_apply_smul_eq {g : G} {y : M} {p q : t}
    (hp : p ∈ openChamber α X) (hq : q ∈ closedChamber α X) (hy : μ y = B p)
    (hgy : μ (g • y) = B q) : g ∈ T := by
  have hp' := apply_ne_zero_of_mem_openChamber hp
  have hV (i : ι) : F i ≠ ⊥ := Submodule.one_le_finrank_iff.mp (one_le_two.trans (hF i).ge)
  rw [← (hD.stabilizer_coadjointRepresentation_apply_eq_iff hT.isTorus ht hB hsep
    (ne_zero_of_forall_apply_ne_zero hp') hV p).mpr hp']
  exact hD.mem_stabilizer_of_apply_smul_eq_of_mem_closedChamber hT hB hsep hF ht hX hμ
    (openChamber_subset_closedChamber hp) hq hy hgy

include hD hT hB hsep hF ht hX hμ in
/-- **The elements of `G` keeping a point of the cross-section in it are those of `T`.** If
`μ y = B p` for a point `p` of the open Weyl chamber of `X`, then `μ (g • y) = B q` for some `q`
of the open chamber exactly when `g ∈ T`. -/
theorem exists_mem_openChamber_apply_smul_eq_iff {g : G} {y : M} {p : t}
    (hp : p ∈ openChamber α X) (hy : μ y = B p) :
    (∃ q ∈ openChamber α X, μ (g • y) = B q) ↔ g ∈ T :=
  ⟨fun ⟨_, hq, hgy⟩ ↦ hD.mem_torus_of_mem_openChamber_of_apply_smul_eq hT hB hsep hF ht hX hμ
      hp (openChamber_subset_closedChamber hq) hy hgy,
    fun hg ↦ ⟨p, hp, (apply_smul_eq_of_mem_torus hB ht hμ hg hy).trans hy⟩⟩

include hD hT hB hsep hF ht hX hμ in
/-- **Injectivity of `G ×_T Y → M`.** If `g • y = h • y'` for points `y` and `y'` of the principal
cross-section, with `μ y = B p` and `μ y' = B p'` for points `p` and `p'` of the open Weyl chamber
of `X`, then `h⁻¹ g ∈ T`. -/
theorem inv_mul_mem_torus_of_smul_eq_smul {g h : G} {y y' : M} {p p' : t}
    (hp : p ∈ openChamber α X) (hp' : p' ∈ openChamber α X) (hy : μ y = B p) (hy' : μ y' = B p')
    (hgh : g • y = h • y') : h⁻¹ * g ∈ T := by
  refine hD.mem_torus_of_mem_openChamber_of_apply_smul_eq hT hB hsep hF ht hX hμ hp
    (openChamber_subset_closedChamber hp') hy ?_
  rw [mul_smul, hgh, inv_smul_smul, hy']

include hD hT hB hsep hF ht hX hμ in
/-- **The stabilizer comparison at a wall point.** Let `p ∈ t`, possibly on a wall of the Weyl
chamber of `X`. If `μ y = B q` for a point `q` of the closed chamber in the open star of `p`, that
is with `α_i(q) ≠ 0` whenever `α_i(p) ≠ 0`, and `μ (g • y) = B q'` for a point `q'` of the closed
chamber, then `g` fixes `B p` under the coadjoint action: `g` fixes `B q`, and the stabilizer of
`B q` lies in that of `B p`
(`TauCeti.IsRootPlaneDecomposition.stabilizer_coadjointRepresentation_apply_le_iff`). -/
theorem mem_stabilizer_of_apply_smul_eq_of_forall_apply_ne_zero {g : G} {y : M} {p q q' : t}
    (hpq : ∀ i, α i p ≠ 0 → α i q ≠ 0) (hq : q ∈ closedChamber α X)
    (hq' : q' ∈ closedChamber α X) (hy : μ y = B q) (hgy : μ (g • y) = B q') :
    g ∈ (coadjointRepresentation ℝ I G).stabilizer (B p) := by
  have hV (i : ι) : F i ≠ ⊥ := Submodule.one_le_finrank_iff.mp (one_le_two.trans (hF i).ge)
  exact (hD.stabilizer_coadjointRepresentation_apply_le_iff hB hsep hV q p).2
    (fun i hi ↦ by_contra fun h ↦ hpq i h hi)
    (hD.mem_stabilizer_of_apply_smul_eq_of_mem_closedChamber hT hB hsep hF ht hX hμ hq hq' hy hgy)

include hD hT hB hsep hF ht hX hμ in
/-- **Injectivity of `G ×_{G_p} Y → M` at a wall point.** Let `p ∈ t`. If `g • y = h • y'`, where
`μ y = B q` for a point `q` of the closed Weyl chamber of `X` in the open star of `p` and
`μ y' = B q'` for a point `q'` of the closed chamber, then `h⁻¹ g` fixes `B p` under the coadjoint
action. -/
theorem inv_mul_mem_stabilizer_of_smul_eq_smul {g h : G} {y y' : M} {p q q' : t}
    (hpq : ∀ i, α i p ≠ 0 → α i q ≠ 0) (hq : q ∈ closedChamber α X)
    (hq' : q' ∈ closedChamber α X) (hy : μ y = B q) (hy' : μ y' = B q') (hgh : g • y = h • y') :
    h⁻¹ * g ∈ (coadjointRepresentation ℝ I G).stabilizer (B p) := by
  refine hD.mem_stabilizer_of_apply_smul_eq_of_forall_apply_ne_zero hT hB hsep hF ht hX hμ hpq hq
    hq' hy ?_
  rw [mul_smul, hgh, inv_smul_smul, hy']

end Action

/-! ### The saturation of the cross-section -/

include hD in
/-- **The chamber map on a fibre over the chamber.** If `μ x = B p` for a point `p` of the closed
Weyl chamber of `X`, then `μ₊ x = p`. -/
theorem chamberMap_eq_of_apply_eq {x : M} {p : t} (hp : p ∈ closedChamber α X) (hx : μ x = B p) :
    hD.chamberMap hT hB hsep hF ht hX μ x = ⟨p, hp⟩ :=
  (hD.chamberMap_eq_iff hT hB hsep hF ht hX).mpr
    (hx ▸ (coadjointRepresentation ℝ I G).orbitRel.refl _)

include hD in
/-- If `μ x = B p` for a point `p` of the open Weyl chamber of `X`, then `μ₊ x` lies in the open
chamber. -/
theorem chamberMap_mem_openChamber_of_apply_eq {x : M} {p : t} (hp : p ∈ openChamber α X)
    (hx : μ x = B p) :
    ((hD.chamberMap hT hB hsep hF ht hX μ x : closedChamber α X) : t) ∈ openChamber α X := by
  rw [hD.chamberMap_eq_of_apply_eq hT hB hsep hF ht hX (openChamber_subset_closedChamber hp) hx]
  exact hp

/-- **The saturation of the principal cross-section.** For a coadjoint-equivariant map `μ`, the
chamber map sends `x` into the open Weyl chamber of `X` exactly when some translate `g • x` lies in
the principal cross-section, `μ (g • x) = B q` with `q` in the open chamber. -/
theorem chamberMap_mem_openChamber_iff [MulAction G M]
    (hμ : ∀ (g : G) (x : M), μ (g • x) = coadjointRepresentation ℝ I G g (μ x)) {x : M} :
    ((hD.chamberMap hT hB hsep hF ht hX μ x : closedChamber α X) : t) ∈ openChamber α X ↔
      ∃ g : G, ∃ q ∈ openChamber α X, μ (g • x) = B q := by
  constructor
  · -- `B (μ₊ x)` is a translate `Ad*_g (μ x) = μ (g • x)`.
    intro hx
    obtain ⟨g, hg⟩ := hD.exists_apply_smul_eq_chamberMap hT hB hsep hF ht hX hμ x
    exact ⟨g, _, hx, hg⟩
  · rintro ⟨g, q, hq, hgx⟩
    rw [← hD.chamberMap_smul hT hB hsep hF ht hX hμ g x]
    exact hD.chamberMap_mem_openChamber_of_apply_eq hT hB hsep hF ht hX hq hgx

/-- **The saturation of the principal cross-section is open.** For a continuous map `μ` into `𝔤*`
with its module topology, the set of points whose chamber map lies in the open Weyl chamber of `X`
is open. -/
theorem isOpen_setOf_chamberMap_mem_openChamber [TopologicalSpace M]
    [TopologicalSpace (Dual ℝ (GroupLieAlgebra I G))]
    [IsModuleTopology ℝ (Dual ℝ (GroupLieAlgebra I G))] (hμ : Continuous μ) :
    IsOpen {x | ((hD.chamberMap hT hB hsep hF ht hX μ x : closedChamber α X) : t) ∈
      openChamber α X} :=
  (isOpen_openChamber (x₀ := X) fun i ↦ LinearMap.continuous_of_finiteDimensional (α i)).preimage
    (continuous_subtypeVal.comp (hD.continuous_chamberMap hT hB hsep hF ht hX hμ))

/-- **The points over the open star of `p` form an open set.** For a continuous map `μ` into `𝔤*`
with its module topology and a point `p ∈ t`, the points `x` with `α_i(μ₊ x) ≠ 0` whenever
`α_i(p) ≠ 0` form an open set. For regular `p`, at which no root vanishes, this is the open set
`μ₊⁻¹(C°)` of `isOpen_setOf_chamberMap_mem_openChamber`. -/
theorem isOpen_setOf_forall_apply_chamberMap_ne_zero [TopologicalSpace M]
    [TopologicalSpace (Dual ℝ (GroupLieAlgebra I G))]
    [IsModuleTopology ℝ (Dual ℝ (GroupLieAlgebra I G))] (p : t) (hμ : Continuous μ) :
    IsOpen {x | ∀ i, α i p ≠ 0 →
      α i ((hD.chamberMap hT hB hsep hF ht hX μ x : closedChamber α X) : t) ≠ 0} := by
  have hs : IsOpen {q : t | ∀ i, α i p ≠ 0 → α i q ≠ 0} := by
    simp only [ofPred_forall]
    refine isOpen_iInter_of_finite fun i ↦ ?_
    by_cases hi : α i p = 0
    · simp [hi]
    · simpa [hi] using
        isOpen_ne_fun (LinearMap.continuous_of_finiteDimensional (α i)) continuous_const
  exact hs.preimage
    (continuous_subtypeVal.comp (hD.continuous_chamberMap hT hB hsep hF ht hX hμ))

/-! ### The saturation of an open piece of the principal cross-section -/

section Saturation

variable [MulAction G M]

/-- In the preimage of the open chamber, the translates of a piece `O ∩ Y` of the principal
cross-section `Y` avoid precisely the orbits meeting `Y` outside `T • O`. -/
private theorem univ_smul_inter_setOf_exists_mem_openChamber_apply_eq_eq
    (hμ : ∀ (g : G) (x : M), μ (g • x) = coadjointRepresentation ℝ I G g (μ x)) (O : Set M) :
    (univ : Set G) • (O ∩ {y | ∃ p ∈ openChamber α X, μ y = B p}) =
      {x | ((hD.chamberMap hT hB hsep hF ht hX μ x : closedChamber α X) : t) ∈ openChamber α X} ∩
        ((univ : Set G) • ({y | μ y = B (hD.chamberMap hT hB hsep hF ht hX μ y : t)} ∩
          ((T : Set G) • O)ᶜ))ᶜ := by
  ext x
  rw [mem_univ_smul_iff, mem_inter_iff, mem_compl_iff, mem_univ_smul_iff]
  constructor
  · rintro ⟨g, hgO, p, hp, hgp⟩
    have hx := (hD.chamberMap_mem_openChamber_iff hT hB hsep hF ht hX hμ).mpr ⟨g, p, hp, hgp⟩
    refine ⟨hx, ?_⟩
    rintro ⟨k, hk, hkO⟩
    have hkc : (hD.chamberMap hT hB hsep hF ht hX μ (k • x) : t) ∈ openChamber α X := by
      rw [hD.chamberMap_smul hT hB hsep hF ht hX hμ]
      exact hx
    -- The two principal representatives differ by an element of the torus.
    have hkg : g * k⁻¹ ∈ T :=
      (hD.exists_mem_openChamber_apply_smul_eq_iff hT hB hsep hF ht hX hμ hkc hk).mp
        ⟨p, hp, by rwa [mul_smul, inv_smul_smul]⟩
    exact hkO (Subgroup.mem_smul_set_iff_exists_smul_mem.mpr
      ⟨_, hkg, by rwa [mul_smul, inv_smul_smul]⟩)
  · rintro ⟨hx, hxC⟩
    obtain ⟨g, q, hq, hgx⟩ :=
      (hD.chamberMap_mem_openChamber_iff hT hB hsep hF ht hX hμ).mp hx
    have hgxO : g • x ∈ (T : Set G) • O := by
      by_contra hO'
      refine hxC ⟨g, ?_, hO'⟩
      rw [mem_ofPred_eq, hD.chamberMap_eq_of_apply_eq hT hB hsep hF ht hX
        (openChamber_subset_closedChamber hq) hgx]
      exact hgx
    obtain ⟨k, hk, hkO⟩ := Subgroup.mem_smul_set_iff_exists_smul_mem.mp hgxO
    refine ⟨k * g, ?_⟩
    rw [mul_smul]
    exact ⟨hkO, (hD.exists_mem_openChamber_apply_smul_eq_iff hT hB hsep hF ht hX hμ hq hgx).mpr hk⟩

variable [TopologicalSpace M] [ContinuousSMul G M]
  [TopologicalSpace (Dual ℝ (GroupLieAlgebra I G))]
  [IsModuleTopology ℝ (Dual ℝ (GroupLieAlgebra I G))]

omit [IsMulCommutative T] [Finite ι] in
/-- **Saturations of open pieces of the principal cross-section are open.** The trace of
an open set `O` on the principal cross-section has open saturation under `G`. The trace
need not be invariant under the torus. For singular `X` the chamber is empty. Otherwise
every torus containing `T` fixes `B X`, whose stabilizer is exactly `T`. -/
theorem isOpen_univ_smul_inter_setOf_exists_mem_openChamber_apply_eq
    (hD : IsRootPlaneDecomposition B t α F J) (hT : IsTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (hμc : Continuous μ)
    (hμ : ∀ (g : G) (x : M), μ (g • x) = coadjointRepresentation ℝ I G g (μ x))
    {O : Set M} (hO : IsOpen O) :
    IsOpen ((univ : Set G) • (O ∩ {y | ∃ p ∈ openChamber α X, μ y = B p})) := by
  rcases (openChamber α X).eq_empty_or_nonempty with hempty | ⟨p, hp⟩
  · simp [hempty]
  have hX := apply_ne_zero_of_mem_openChamber_base hp
  have := hT.isMulCommutative
  have hV (i : ι) : F i ≠ ⊥ := Submodule.one_le_finrank_iff.mp (one_le_two.trans (hF i).ge)
  have : Finite ι := WellFoundedGT.finite_of_iSupIndep hD.iSupIndep hV
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hmax : IsMaximalTorus T := by
    refine isMaximalTorus_iff.mpr ⟨hT, ?_⟩
    intro S hS hle
    have := hS.isMulCommutative
    obtain ⟨Z, hZ, hZX⟩ := Submodule.mem_map.mp (ht.le X.property)
    rw [← (hD.stabilizer_coadjointRepresentation_apply_eq_iff hT ht hB hsep
      (ne_zero_of_forall_apply_ne_zero hX) hV X).mpr hX, ← hZX]
    exact le_stabilizer_coadjointRepresentation_of_mem_lieSubalgebraOfSubgroup hB
      (lieSubalgebraOfSubgroup_mono hle hZ)
  rw [hD.univ_smul_inter_setOf_exists_mem_openChamber_apply_eq_eq hmax hB hsep hF ht hX hμ O]
  exact (hD.isOpen_setOf_chamberMap_mem_openChamber hmax hB hsep hF ht hX hμc).inter
    (((hD.isClosed_setOf_apply_eq_chamberMap hmax hB hsep hF ht hX hμc).inter
      hO.smul_left.isClosed_compl).smul_left_of_isCompact isCompact_univ).isOpen_compl

end Saturation

/-! ### Regular values over the open chamber -/

include hD hT hB hsep hF ht hX in
/-- **Regular values on the cross-section over the open chamber.** If the chamber map sends `x`
into the open Weyl chamber of `X` and `μ x` vanishes on the root planes, then `μ x` is the
covector `B p` of a point `p ∈ t` at which no root vanishes. -/
theorem exists_eq_and_forall_apply_ne_zero_of_chamberMap {x : M}
    (hx : ((hD.chamberMap hT hB hsep hF ht hX μ x : closedChamber α X) : t) ∈ openChamber α X)
    (hxμ : μ x ∈ (⨆ i, F i).dualAnnihilator) :
    ∃ p : t, μ x = B p ∧ ∀ i, α i p ≠ 0 := by
  obtain ⟨p, hp⟩ := hD.exists_eq_of_mem_dualAnnihilator
    (lieInvariant_of_isInvariantForm_adjointRepresentation hB) hsep
    (ne_zero_of_forall_apply_ne_zero hX) hxμ
  refine ⟨p, hp, hD.apply_ne_zero_of_orbitRel_coadjointRepresentation hT ht hB hsep
    (fun i ↦ Submodule.one_le_finrank_iff.mp (one_le_two.trans (hF i).ge))
    (apply_ne_zero_of_mem_openChamber hx) ?_⟩
  rw [← hp]
  exact hD.orbitRel_chamberMap hT hB hsep hF ht hX x

end TauCeti.IsRootPlaneDecomposition
