/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.NormalCone.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Isomorphism
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Polytope
import TauCeti.Analysis.Convex.DualHull
import TauCeti.Analysis.Convex.Polyhedron.NormalCone
import TauCeti.Geometry.Manifold.GroupAction.Slice.OrbitType
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Fiber
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Isotropy
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic

/-!
# The labelled moment polytope of a toric orbifold

Lerman and Tolman attach to a compact connected symplectic toric orbifold its moment polytope `Δ`,
with each facet labelled by a positive integer: the order of the orbifold isotropy group at a point
over the relative interior of the facet. This file proves that the label does not depend on the
point, so that the labelled polytope is well defined.

Let `σ`, `π : G → T` and `μ : P → 𝔱*` be a presentation of the toric orbifold `P / K`
(`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation`), where `K` is the kernel of `π` and `T` is
compact, with `P / K` compact and connected. The orbifold isotropy group at the class of `x` is the
stabilizer of `x` in `K`. More precisely, the whole stabilizer in `G` is constant up to conjugacy
over the relative interior of every face of `Δ`, not only of the facets.

## The proof

* The image `dπ(𝔤_x)` of the isotropy algebra at `x` is spanned by the `τ ∈ 𝔱` for which the
  component `⟨μ, τ⟩` attains its minimum at `x`
  (`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.span_setOf_isMinOn_eq_map_isotropy`). These
  `τ` are determined by the normal cone of `Δ` at `μ x`, and `dπ` is injective on `𝔤_x`, so the
  dimension of `𝔤_x` is determined by this normal cone.
* The action of `G` is proper, so a point near `x` has a translate `y` with `G_y ⊆ G_x`. If the
  normal cones of `Δ` at `μ x` and `μ y` are the same, then `G_y` and `G_x` have the same dimension.
  Both are tori (`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.isTorus_stabilizer`), so they
  are equal.
* So the conjugacy class of the stabilizer is locally constant along the points over the set of
  `ν ∈ Δ` with a given normal cone. This set is convex, hence connected, and the invariant open sets
  of `P` are the preimages of open sets of `𝔱*`. So the conjugacy class is constant.

The points of a polytope with the same active constraints have the same normal cone
(`TauCeti.normalCone_polyhedron_eq_of_activeSet_eq`).

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation`:

* `exists_stabilizer_smul_eq_of_normalCone_eq`: points over which the moment image has the same
  normal cone have conjugate stabilizers in `G`.
* `exists_stabilizer_smul_eq_of_activeSet_eq`: points over the relative interior of the same face of
  the moment polytope have conjugate stabilizers in `G`.
* `natCard_stabilizer_ker_eq_of_activeSet_eq`, `map_stabilizer_eq_of_activeSet_eq`: over the
  relative interior of a face, the order of the orbifold isotropy group and the isotropy group in
  `T` are constant.
* `existsUnique_label`: the facets of the moment polytope have unique labels.
* `existsUnique_labeledPolytope`: a compact connected symplectic toric orbifold has a unique
  labelled polytope.

In the namespace `TauCeti.SmoothTwoForm.IsToricOrbifoldIso`:

* `forall_natCard_stabilizer_ker_eq_iff`: isomorphic toric orbifolds have the same labels.

Conversely, `TauCeti.Toric.IsRationalSimple.isToricOrbifoldPresentation_delzantLevel` and
`TauCeti.Toric.IsRationalSimple.natCard_stabilizer_ker_of_activeSet_eq_singleton` show that every
labelled polytope arises in this way.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008, Theorem 1.5 and
  Section 6.
* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*,
  Bull. Soc. Math. France 116 (1988), 315–339.
-/

public section

noncomputable section

open Filter Function Module MulAction Set Topology
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

namespace IsToricOrbifoldPresentation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {ET HT : Type*} [NormedAddCommGroup ET] [NormedSpace ℝ ET] [FiniteDimensional ℝ ET]
  [TopologicalSpace HT] {IT : ModelWithCorners ℝ ET HT}
  {T : Type*} [TopologicalSpace T] [ChartedSpace HT T] [CommGroup T] [LieGroup IT ∞ T]
  [CompactSpace T]
  {EP HP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [IP.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
  [MulAction G P] [ContMDiffSMul I IP ∞ G P]
  {σ : SmoothTwoForm IP P} {π : G →* T} {μ : P → Dual ℝ (GroupLieAlgebra IT T)}
  [CompactSpace (Quotient (orbitRel π.ker P))] [PreconnectedSpace (Quotient (orbitRel π.ker P))]

/-! ### Stabilizers over points with the same normal cone -/

/-- The dimension of the isotropy algebra at `x` only depends on the normal cone of the moment image
at `μ x`: this cone determines the components of `μ` which attain their minimum at `x`, and these
span the image of the isotropy algebra in `𝔱`. -/
private theorem finrank_isotropy_eq_of_normalCone_eq (h : σ.IsToricOrbifoldPresentation I π μ)
    {x y : P}
    (hxy : normalCone (range fun z ↦ (LinearMap.toContinuousLinearMap (μ z) : StrongDual ℝ ET))
        (LinearMap.toContinuousLinearMap (μ x)) =
      normalCone (range fun z ↦ (LinearMap.toContinuousLinearMap (μ z) : StrongDual ℝ ET))
        (LinearMap.toContinuousLinearMap (μ y))) :
    finrank ℝ ((InfinitesimalAction.fundamental I G IP P).isotropy x) =
      finrank ℝ ((InfinitesimalAction.fundamental I G IP P).isotropy y) := by
  -- The component along `τ` is minimal at `x` when minus the evaluation at `τ` is normal at `μ x`.
  have hmin (z : P) (τ : GroupLieAlgebra IT T) : IsMinOn (fun w ↦ μ w τ) univ z ↔
      -ContinuousLinearMap.apply ℝ ℝ (show ET from τ) ∈ normalCone
        (range fun z ↦ (LinearMap.toContinuousLinearMap (μ z) : StrongDual ℝ ET))
        (LinearMap.toContinuousLinearMap (μ z)) := by
    rw [mem_normalCone_iff, forall_mem_range, isMinOn_univ_iff]
    refine forall_congr' fun w ↦ ?_
    rw [map_sub, neg_apply, neg_apply, sub_nonpos, neg_le_neg_iff]
    -- `GroupLieAlgebra IT T` is `ET` by definition, and `LinearMap.toContinuousLinearMap` does not
    -- change values.
    exact Iff.rfl
  have hdim (z : P) : finrank ℝ ((InfinitesimalAction.fundamental I G IP P).isotropy z) =
      finrank ℝ (Submodule.span ℝ {τ | IsMinOn (fun w ↦ μ w τ) univ z}) := by
    rw [h.span_setOf_isMinOn_eq_map_isotropy z, ← LinearMap.range_domRestrict]
    exact (LinearMap.finrank_range_of_inj
      (injOn_iff_injective.1 (h.injOn_groupLieAlgebraMap_isotropy z))).symm
  have hset : {τ | IsMinOn (fun w ↦ μ w τ) univ x} = {τ | IsMinOn (fun w ↦ μ w τ) univ y} :=
    Set.ext fun τ ↦ (hmin x τ).trans (hxy ▸ (hmin y τ).symm)
  rw [hdim, hdim, hset]

/-- **Stabilizers near a point.** Every point `y` has an invariant open neighbourhood `U` such that
the points `x ∈ U` for which the moment image has the same normal cone at `μ x` and at `μ y` have
stabilizers conjugate to that of `y`. Indeed some translate of `x` has its stabilizer contained in
that of `y`, and these stabilizers are tori of the same dimension. -/
private theorem exists_isOpen_forall_exists_stabilizer_smul_eq
    (h : σ.IsToricOrbifoldPresentation I π μ) (y : P) :
    ∃ U : Set P, IsOpen U ∧ y ∈ U ∧ (∀ g : G, ∀ x ∈ U, g • x ∈ U) ∧ ∀ x ∈ U,
      normalCone (range fun z ↦ (LinearMap.toContinuousLinearMap (μ z) : StrongDual ℝ ET))
          (LinearMap.toContinuousLinearMap (μ x)) =
        normalCone (range fun z ↦ (LinearMap.toContinuousLinearMap (μ z) : StrongDual ℝ ET))
          (LinearMap.toContinuousLinearMap (μ y)) →
      ∃ g : G, stabilizer G (g • x) = stabilizer G y := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have := h.properSMul
  obtain ⟨U, hU, hyU, hUG, hle⟩ :=
    ProperSMul.exists_isOpen_forall_exists_stabilizer_smul_le I IP (G := G) y
  refine ⟨U, hU, hyU, hUG, fun x hx hxy ↦ (hle x hx).imp fun g hg ↦ ?_⟩
  refine (h.isTorus_stabilizer _).eq_of_lieSubalgebraOfSubgroup_eq (I := I)
    (h.isTorus_stabilizer _) (LieSubalgebra.toSubmodule_injective ?_)
  refine Submodule.eq_of_le_of_finrank_eq (Lie.lieSubalgebraOfSubgroup_mono hg) ?_
  refine (Lie.finrank_lieSubalgebraOfSubgroup_stabilizer (I' := IP)
    BoundarylessManifold.isInteriorPoint _).trans (.trans ?_
      (Lie.finrank_lieSubalgebraOfSubgroup_stabilizer (I' := IP)
        BoundarylessManifold.isInteriorPoint _).symm)
  exact h.finrank_isotropy_eq_of_normalCone_eq (by rwa [h.apply_smul_eq])

/-- **Stabilizers are conjugate over the points with the same normal cone.** Let `σ`, `π : G → T`
and `μ` be a toric orbifold presentation with `T` compact, such that the orbifold `P / K`, where `K`
is the kernel of `π`, is compact and connected. If the image of `μ`, a convex set, has the same
normal cone at `μ x` and at `μ y`, then some translate `g • x` has the same stabilizer in `G` as
`y`. -/
theorem exists_stabilizer_smul_eq_of_normalCone_eq (h : σ.IsToricOrbifoldPresentation I π μ)
    {x y : P}
    (hxy : normalCone (range fun z ↦ (LinearMap.toContinuousLinearMap (μ z) : StrongDual ℝ ET))
        (LinearMap.toContinuousLinearMap (μ x)) =
      normalCone (range fun z ↦ (LinearMap.toContinuousLinearMap (μ z) : StrongDual ℝ ET))
        (LinearMap.toContinuousLinearMap (μ y))) :
    ∃ g : G, stabilizer G (g • x) = stabilizer G y := by
  set f : P → StrongDual ℝ ET := fun z ↦ LinearMap.toContinuousLinearMap (μ z)
  have hf {a b : P} (hab : f a = f b) : ∃ g : G, g • a = b :=
    h.apply_eq_apply_iff_exists_smul_eq.1
      ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := ET) (F' := ℝ)).injective hab)
  -- The points of the image with the normal cone of `f y` form a convex, hence preconnected, set.
  have hS : IsPreconnected {ν ∈ range f | normalCone (range f) ν = normalCone (range f) (f y)} :=
    ((LinearMap.convex_range_toContinuousLinearMap_iff.2 h.convex_range).setOf_normalCone_eq
      _).isPreconnected
  refine hS.induction₂ (fun ν ν' ↦ ∀ a b, f a = ν → f b = ν' →
    ∃ g : G, stabilizer G (g • a) = stabilizer G b) ?_ ?_ ?_ ⟨mem_range_self x, hxy⟩
      ⟨mem_range_self y, rfl⟩ x y rfl rfl
  · rintro _ ⟨⟨a₀, rfl⟩, ha₀⟩
    obtain ⟨U, hU, haU, hUG, hstab⟩ := h.exists_isOpen_forall_exists_stabilizer_smul_eq a₀
    obtain ⟨W, hW, rfl⟩ := h.exists_isOpen_preimage_eq_of_smul_mem hU hUG
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hW.mem_nhds haU), self_mem_nhdsWithin]
    rintro _ hbW ⟨-, hbS⟩ a b ha rfl
    obtain ⟨g, hg⟩ := hstab b hbW (hbS.trans ha₀.symm)
    obtain ⟨g', rfl⟩ := hf ha
    exact ⟨g⁻¹ * g', stabilizer_mul_smul_eq
      (stabilizer_inv_smul_eq hg) rfl⟩
  · rintro _ _ _ - ⟨⟨b, rfl⟩, -⟩ - h₁ h₂ a d ha hd
    obtain ⟨g, hg⟩ := h₁ a b ha rfl
    obtain ⟨g', hg'⟩ := h₂ b d rfl hd
    exact ⟨g' * g, stabilizer_mul_smul_eq hg' hg⟩
  · intro _ _ _ _ h₁ a b ha hb
    obtain ⟨g, hg⟩ := h₁ b a hb ha
    exact ⟨g⁻¹, stabilizer_inv_smul_eq hg⟩

/-! ### Stabilizers over the open faces of the moment polytope -/

section Polytope

variable {N : Type*} [AddCommGroup N] {i : N →+ ET} {ι : Type*} [Finite ι] {u : ι → N} {c : ι → ℝ}

/-- **Stabilizers are conjugate over an open face of the moment polytope.** Let `σ`, `π : G → T` and
`μ` be a toric orbifold presentation with `T` compact, such that the orbifold `P / K`, where `K` is
the kernel of `π`, is compact and connected. Let the image of `μ` be the polytope cut out by
finitely many inequalities `c j ≤ ⟨ν, i(u j)⟩`. If the same inequalities are equalities at `μ x` and
at `μ y`, that is, if `μ x` and `μ y` lie in the relative interior of the same face, then some
translate `g • x` has the same stabilizer in `G` as `y`. -/
theorem exists_stabilizer_smul_eq_of_activeSet_eq (h : σ.IsToricOrbifoldPresentation I π μ)
    (hΔ : Toric.facetPolyhedron i u c =
      range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET)) {x y : P}
    (hxy : activeSet (Toric.facetPairing i u) c
        (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ ET) =
      activeSet (Toric.facetPairing i u) c
        (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET)) :
    ∃ g : G, stabilizer G (g • x) = stabilizer G y := by
  have hmem (z : P) : (LinearMap.toContinuousLinearMap (μ z) : StrongDual ℝ ET) ∈
      polyhedron (Toric.facetPairing i u) c :=
    (Toric.facetPolyhedron_eq_polyhedron i u c).le (hΔ.ge (mem_range_self z))
  refine h.exists_stabilizer_smul_eq_of_normalCone_eq ?_
  rw [← hΔ, Toric.facetPolyhedron_eq_polyhedron]
  exact normalCone_polyhedron_eq_of_activeSet_eq (hmem x) (hmem y) hxy

/-- **The order of the orbifold isotropy group is constant over an open face of the moment
polytope.** For a point `x` over the relative interior of a facet this order is the label of the
facet, which therefore does not depend on `x`. -/
theorem natCard_stabilizer_ker_eq_of_activeSet_eq (h : σ.IsToricOrbifoldPresentation I π μ)
    (hΔ : Toric.facetPolyhedron i u c =
      range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET)) {x y : P}
    (hxy : activeSet (Toric.facetPairing i u) c
        (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ ET) =
      activeSet (Toric.facetPairing i u) c
        (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET)) :
    Nat.card (stabilizer π.ker x) = Nat.card (stabilizer π.ker y) := by
  obtain ⟨g, hg⟩ := h.exists_stabilizer_smul_eq_of_activeSet_eq hΔ hxy
  have hK : stabilizer π.ker (g • x) = stabilizer π.ker y :=
    Subgroup.ext fun k ↦ SetLike.ext_iff.1 hg (k : G)
  rw [h.natCard_stabilizer_ker_eq (h.apply_smul_eq g x).symm, hK]

/-- **The isotropy group of the torus is constant over an open face of the moment polytope.** The
isotropy group in `T` of the class of `x` in the orbifold `P / K` is the image under `π` of the
stabilizer of `x`. -/
theorem map_stabilizer_eq_of_activeSet_eq (h : σ.IsToricOrbifoldPresentation I π μ)
    (hΔ : Toric.facetPolyhedron i u c =
      range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET)) {x y : P}
    (hxy : activeSet (Toric.facetPairing i u) c
        (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ ET) =
      activeSet (Toric.facetPairing i u) c
        (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET)) :
    (stabilizer G x).map π = (stabilizer G y).map π := by
  obtain ⟨g, hg⟩ := h.exists_stabilizer_smul_eq_of_activeSet_eq hΔ hxy
  rw [h.map_stabilizer_eq_of_apply_eq (h.apply_smul_eq g x).symm, hg]

/-! ### Labels -/

/-- **The facets of the moment polytope of a toric orbifold have well-defined labels**
(Lerman–Tolman). Let `σ`, `π : G → T` and `μ` be a toric orbifold presentation with `T` compact,
such that the orbifold `P / K`, where `K` is the kernel of `π`, is compact and connected. Let the
image of `μ` be the polytope cut out by finitely many inequalities `c j ≤ ⟨ν, i(u j)⟩`, each of
which is the only equality at some point. Then there are unique labels `m j`, which are positive,
such that `m j` is the order of the orbifold isotropy group, the stabilizer of `x` in `K`, at every
point `x` over the relative interior of the `j`-th facet. -/
theorem existsUnique_label (h : σ.IsToricOrbifoldPresentation I π μ)
    (hΔ : Toric.facetPolyhedron i u c =
      range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET))
    (hirr : ∀ j, ∃ ν ∈ Toric.facetPolyhedron i u c,
      activeSet (Toric.facetPairing i u) c ν = {j}) :
    ∃! m : ι → ℕ, (∀ j, m j ≠ 0) ∧ ∀ j x, activeSet (Toric.facetPairing i u) c
      (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ ET) = {j} →
        Nat.card (stabilizer π.ker x) = m j := by
  have hex (j : ι) : ∃ x, activeSet (Toric.facetPairing i u) c
      (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ ET) = {j} := by
    obtain ⟨ν, hν, hνj⟩ := hirr j
    obtain ⟨x, rfl⟩ := hΔ.le hν
    exact ⟨x, hνj⟩
  choose x hx using hex
  refine ⟨fun j ↦ Nat.card (stabilizer π.ker (x j)), ⟨fun j ↦ ?_, fun j y hy ↦ ?_⟩,
    fun m hm ↦ funext fun j ↦ (hm.2 j (x j) (hx j)).symm⟩
  · have := h.finite_stabilizer_ker (x j)
    exact Nat.card_pos.ne'
  · exact h.natCard_stabilizer_ker_eq_of_activeSet_eq hΔ (hy.trans (hx j).symm)

end Polytope

/-- **The labelled polytope of a toric orbifold** (Lerman–Tolman). Let `σ`, `π : G → T` and `μ` be a
toric orbifold presentation with `T` compact and `P` nonempty, such that the orbifold `P / K`, where
`K` is the kernel of `π`, is compact and connected. Then there is a unique finite set `F` of pairs
(inward normal in the period lattice of `T`, support constant) whose presentation is rational simple
and cuts out the image of `μ`, and there are unique labels on `F`, which are positive, such that the
label of a facet is the order of the orbifold isotropy group at every point over its relative
interior. -/
theorem existsUnique_labeledPolytope [Nonempty P] [T2Space T]
    (h : σ.IsToricOrbifoldPresentation I π μ) :
    ∃! F : Set (periodLattice IT T × ℝ), F.Finite ∧
      Toric.IsRationalSimple (periodLatticeMap IT T) (fun j : F ↦ (j : periodLattice IT T × ℝ).1)
        (fun j : F ↦ (j : periodLattice IT T × ℝ).2) ∧
      Toric.facetPolyhedron (periodLatticeMap IT T) (fun j : F ↦ (j : periodLattice IT T × ℝ).1)
        (fun j : F ↦ (j : periodLattice IT T × ℝ).2) =
        range (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET)) ∧
      ∃! m : F → ℕ, (∀ j, m j ≠ 0) ∧ ∀ j x,
        activeSet (Toric.facetPairing (periodLatticeMap IT T)
            fun j : F ↦ (j : periodLattice IT T × ℝ).1) (fun j : F ↦ (j : periodLattice IT T × ℝ).2)
          (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ ET) = {j} →
        Nat.card (stabilizer π.ker x) = m j := by
  obtain ⟨F, ⟨hF, hsimple, hΔ⟩, huniq⟩ :=
    h.existsUnique_isRationalSimple_facetPolyhedron_eq_range_periodLattice
  have := hF.to_subtype
  exact ⟨F, ⟨hF, hsimple, hΔ, h.existsUnique_label hΔ hsimple.irredundant⟩,
    fun F' hF' ↦ huniq F' ⟨hF'.1, hF'.2.1, hF'.2.2.1⟩⟩

end IsToricOrbifoldPresentation

/-! ### Invariance -/

namespace IsToricOrbifoldIso

variable {ET HT : Type*} [NormedAddCommGroup ET] [NormedSpace ℝ ET] [FiniteDimensional ℝ ET]
  [TopologicalSpace HT] {IT : ModelWithCorners ℝ ET HT}
  {T : Type*} [TopologicalSpace T] [ChartedSpace HT T] [CommGroup T] [LieGroup IT ∞ T]
  {EG₁ HG₁ : Type*} [NormedAddCommGroup EG₁] [NormedSpace ℝ EG₁] [FiniteDimensional ℝ EG₁]
  [TopologicalSpace HG₁] {J₁ : ModelWithCorners ℝ EG₁ HG₁} [J₁.Boundaryless]
  {G₁ : Type*} [TopologicalSpace G₁] [ChartedSpace HG₁ G₁] [Group G₁] [LieGroup J₁ ∞ G₁]
  {EG₂ HG₂ : Type*} [NormedAddCommGroup EG₂] [NormedSpace ℝ EG₂] [FiniteDimensional ℝ EG₂]
  [TopologicalSpace HG₂] {J₂ : ModelWithCorners ℝ EG₂ HG₂} [J₂.Boundaryless]
  {G₂ : Type*} [TopologicalSpace G₂] [ChartedSpace HG₂ G₂] [Group G₂] [LieGroup J₂ ∞ G₂]
  {E₁ H₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
  {P₁ : Type*} [TopologicalSpace P₁] [ChartedSpace H₁ P₁] [IsManifold I₁ ∞ P₁]
  [MulAction G₁ P₁] [ContMDiffSMul J₁ I₁ ∞ G₁ P₁]
  {E₂ H₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless]
  {P₂ : Type*} [TopologicalSpace P₂] [ChartedSpace H₂ P₂] [IsManifold I₂ ∞ P₂]
  [MulAction G₂ P₂] [ContMDiffSMul J₂ I₂ ∞ G₂ P₂]
  {σ₁ : SmoothTwoForm I₁ P₁} {π₁ : G₁ →* T} {μ₁ : P₁ → Dual ℝ (GroupLieAlgebra IT T)}
  {σ₂ : SmoothTwoForm I₂ P₂} {π₂ : G₂ →* T} {μ₂ : P₂ → Dual ℝ (GroupLieAlgebra IT T)}
  {φ : Quotient (orbitRel π₁.ker P₁) ≃ Quotient (orbitRel π₂.ker P₂)}

/-- **The labels of the moment polytope are invariants of the toric orbifold.** Isomorphic toric
orbifolds have the same moment image (`TauCeti.SmoothTwoForm.IsToricOrbifoldIso.range_eq`). For
inequalities `c j ≤ ⟨ν, i(u j)⟩` cutting out this polytope, numbers `m j` are the labels of its
facets for one of the orbifolds exactly when they are for the other. -/
theorem forall_natCard_stabilizer_ker_eq_iff
    (hφ : IsToricOrbifoldIso σ₁ π₁ μ₁ σ₂ π₂ μ₂ φ)
    (h₁ : σ₁.IsToricOrbifoldPresentation J₁ π₁ μ₁)
    (h₂ : σ₂.IsToricOrbifoldPresentation J₂ π₂ μ₂)
    {N : Type*} [AddCommGroup N] {i : N →+ ET} {ι : Type*} {u : ι → N} {c : ι → ℝ} {m : ι → ℕ} :
    (∀ j x, activeSet (Toric.facetPairing i u) c
        (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ ET) = {j} →
          Nat.card (stabilizer π₁.ker x) = m j) ↔
      ∀ j x, activeSet (Toric.facetPairing i u) c
        (LinearMap.toContinuousLinearMap (μ₂ x) : StrongDual ℝ ET) = {j} →
          Nat.card (stabilizer π₂.ker x) = m j := by
  refine forall_congr' fun j ↦ ⟨fun H x₂ hx₂ ↦ ?_, fun H x₁ hx₁ ↦ ?_⟩
  · obtain ⟨x₁, hx₁⟩ := Quotient.exists_rep (φ.symm (Quotient.mk _ x₂))
    have hx := φ.symm_apply_eq.1 hx₁.symm
    rw [← hφ.natCard_stabilizer_ker_eq h₁ h₂ hx.symm]
    exact H x₁ (by rwa [hφ.apply_eq hx.symm])
  · obtain ⟨x₂, hx₂⟩ := Quotient.exists_rep (φ (Quotient.mk _ x₁))
    rw [hφ.natCard_stabilizer_ker_eq h₁ h₂ hx₂.symm]
    exact H x₂ (by rwa [← hφ.apply_eq hx₂.symm])

end IsToricOrbifoldIso

end TauCeti.SmoothTwoForm
