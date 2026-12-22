/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.InvariantForm
public import TauCeti.Geometry.Lie.Subgroup.LieAlgebra.GroupLieAlgebra
public import TauCeti.Geometry.Lie.Subgroup.Weyl.AdjointOrbit
public import TauCeti.Geometry.Lie.Subgroup.Weyl.Finite
public import TauCeti.Geometry.Symplectic.Coadjoint.Height.RootPlane
public import TauCeti.RepresentationTheory.OrbitSpace
import TauCeti.Geometry.Lie.Subgroup.Torus.OrbitType
import TauCeti.Geometry.Lie.Subgroup.Weyl.OrbitSpace

/-!
# The Weyl group indexes the critical points of a regular height

Let `T` be a torus of a compact Lie group `G`, with Lie algebra `𝔱` and Weyl group
`W = N(T) / T` acting on `𝔱` by `Subgroup.weylAdjointRepresentation`. Let `B` be an
`Ad`-invariant bilinear form on `𝔤 = GroupLieAlgebra I G`, possibly degenerate, and let
`e : LeftInvariantDerivation I G ≃ 𝔤` be evaluation at the identity. For `μ ∈ 𝔱`, let
`O = G ⧸ G_ν` be the coadjoint orbit of `ν = B (e μ)`, with orbit map `Φ : [g] ↦ Ad*_g ν`.

Since `T` fixes `ν`, a representative `n ∈ N(T)` of `w ∈ W` gives a well-defined point
`[n_w]` of `O` with `Φ [n_w] = B (e (w μ))`. If `T` is maximal, the points `[n_w]` are exactly
the points fixed by `T`, or equivalently the *torus points* of `O`, those with `Φ x = B (e q)`
for some `q ∈ 𝔱`.

Every `[n_w]` is a critical point of the height `f_X(x) = Φ x (e X)` for every `X ∈ 𝔱`.
If `X` is *regular*, in the sense that every element commuting with `X` lies in `𝔱`, then `T` is
maximal and the critical set is precisely the finite set of Weyl group points.

When `B` has trivial left radical, `[n_w] = [n_w']` exactly when `w μ = w' μ`. Thus for regular
`X` the critical points are indexed by `W / W_μ`, where `W_μ` is the stabilizer of `μ` in `W`.
In particular there are `[W : W_μ]` critical points, or `|W|` if this stabilizer is trivial.
For a degenerate form different Weyl orbit points may give the same covector.

In a root-plane decomposition of `𝔤` over `𝔱`, an element `X` at which no root of a nonzero
plane vanishes is regular
(`TauCeti.IsRootPlaneDecomposition.mem_lieSubalgebraOfSubgroup_of_lie_eq_zero`). Thus the range
formula and, for separating forms, the bijection apply
(`TauCeti.IsRootPlaneDecomposition.criticalPoints_eq_range_normalizerQuotientToCoadjointOrbit`,
`TauCeti.IsRootPlaneDecomposition.weylQuotientEquivCriticalPoints`). For two-dimensional planes,
the Morse index of `f_X` at the critical point `[n_w]` is `2 #{i | α_i(w μ) α_i(X) > 0}`
(`manifoldMorseIndex_normalizerQuotientToCoadjointOrbit_eq_two_mul_card`, in the same namespace).

## Main definitions

* `TauCeti.Lie.normalizerQuotientToCoadjointOrbit`: the point `[n_w]` of the coadjoint orbit of
  `B (e μ)` represented by a Weyl group element `w`.
* `TauCeti.Lie.weylQuotientEquivCriticalPoints`: for a regular height, the bijection
  `W / W_μ ≃ Crit(f_X)` for a separating invariant form.
* `TauCeti.IsRootPlaneDecomposition.weylQuotientEquivCriticalPoints`: the same bijection for a
  torus whose Lie algebra contains `t` and an `X ∈ t` at which no root of a nonzero plane vanishes.
* `TauCeti.Lie.weylOrbitPoint`: the point `e (w μ)` of the Weyl orbit of `μ`, read in the image
  `t` of `𝔱`.

## Main results

* `TauCeti.Lie.mem_range_normalizerQuotientToCoadjointOrbit_iff` and
  `TauCeti.Lie.range_normalizerQuotientToCoadjointOrbit`: for a maximal torus the Weyl group
  points are the torus-fixed points and also the torus points of the orbit.
* `TauCeti.Lie.range_normalizerQuotientToCoadjointOrbit_subset_criticalPoints`: for any
  commutative subgroup, the normalizer points are critical for every height from its Lie
  algebra, without compactness or regularity.
* `TauCeti.Lie.mk_mem_criticalPoints_orbitMap_coadjointRepresentation_iff`: for separating `B`,
  the point `[g]` is critical for `f_X` exactly when `⁅X, Ad_g μ⁆ = 0`.
* `TauCeti.Lie.criticalPoints_eq_range_normalizerQuotientToCoadjointOrbit`: for a regular `X`,
  the critical points of `f_X` are the Weyl group points.
* `TauCeti.Lie.finite_criticalPoints_orbitMap_coadjointRepresentation`: for regular `X`, the
  critical set is finite even for a degenerate form.
* `TauCeti.Lie.card_criticalPoints_orbitMap_coadjointRepresentation`: for separating `B` and
  regular `X`, the critical set has `[W : W_μ]` points.
* `TauCeti.IsRootPlaneDecomposition.criticalPoints_eq_range_normalizerQuotientToCoadjointOrbit`,
  `TauCeti.IsRootPlaneDecomposition.card_criticalPoints_orbitMap_coadjointRepresentation`: the
  critical set and its count for such an `X`.
* `manifoldMorseIndex_normalizerQuotientToCoadjointOrbit_eq_two_mul_card`, in the namespace
  `TauCeti.IsRootPlaneDecomposition`: the Morse index at the critical point `[n_w]`.
* `TauCeti.Lie.orbitRel_coadjointRepresentation_iff_mem_range_weylOrbitPoint`: for a maximal
  torus of a compact group and separating `B`, a point `q ∈ t` has `B q` in the coadjoint orbit
  of `B (e μ)` exactly when `q` is a Weyl orbit point of `μ`.

## References

* R. Bott, *An application of the Morse theory to the topology of Lie-groups*, Bull. Soc. Math.
  France 84 (1956), 251–281.
* M. Audin, *Torus Actions on Symplectic Manifolds*, 2nd ed., Progress in Mathematics 93,
  Birkhäuser, 2004, Chapter II.
* J. J. Duistermaat, J. A. C. Kolk and V. S. Varadarajan, *Functions, flows and oscillatory
  integrals on flag manifolds and conjugacy classes in real semisimple Lie groups*, Compositio
  Math. 49 (1983), 309–398.
-/

public section

noncomputable section

open Function Module Manifold TauCeti TauCeti.Lie
open scoped Manifold ContDiff Finset

namespace TauCeti.Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  {T : Subgroup G} [IsMulCommutative T] {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}

/-! ### Weyl group points of a coadjoint orbit -/

section Points

omit [T2Space G] in
/-- The map `a ↦ B (e a)` is injective when `B` has trivial left radical. -/
theorem injective_bilinForm_comp_leftInvariantDerivationLieEquivGroupLieAlgebra
    (hsep : B.SeparatingLeft) :
    Injective fun D : LeftInvariantDerivation I G ↦
      B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint D) :=
  hsep.injective.comp (LieEquiv.injective _)

variable (B) in
/-- **The Weyl group points of a coadjoint orbit.** For an invariant form `B` and `μ` in the Lie
algebra of a commutative subgroup `T`, the class of `n ∈ N(T)` in the Weyl group `N(T) / T` is
sent to the point `[n]` of the coadjoint orbit `G ⧸ G_ν` of `ν = B (e μ)`. It is well defined
because `T ≤ G_ν`. -/
def normalizerQuotientToCoadjointOrbit
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) :
    T.normalizerQuotient → G ⧸ (coadjointRepresentation ℝ I G).stabilizer
      (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint μ)) :=
  Quotient.map' Subtype.val fun _ _ hab ↦ by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    exact le_stabilizer_coadjointRepresentation_of_mem_lieSubalgebraOfSubgroup hB μ.property
      (Subgroup.mem_subgroupOf.mp hab)

/-- The Weyl group point of the class of `n ∈ N(T)` is the coset of `n`. -/
@[simp]
theorem normalizerQuotientToCoadjointOrbit_mk
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) (n : Subgroup.normalizer (T : Set G)) :
    normalizerQuotientToCoadjointOrbit B hB μ (n : T.normalizerQuotient) = ((n : G) : G ⧸ _) :=
  (rfl)

/-- **The image of a Weyl group point.** The orbit map sends the point `[n_w]` of the coadjoint
orbit of `B (e μ)` to `B (e (w μ))`. -/
theorem orbitMap_normalizerQuotientToCoadjointOrbit
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) (w : T.normalizerQuotient) :
    (coadjointRepresentation ℝ I G).orbitMap _ (normalizerQuotientToCoadjointOrbit B hB μ w) =
      B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint (T.weylAdjointRepresentation (I := I) w μ)) := by
  induction w using QuotientGroup.induction_on with | H n =>
  rw [normalizerQuotientToCoadjointOrbit_mk, orbitMap_coadjointRepresentation_bilinForm_mk hB,
    Subgroup.coe_weylAdjointRepresentation_mk_apply]

/-- **Two Weyl group points agree exactly when the Weyl group elements agree on `μ`.** For an
invariant form `B` with trivial left radical, `[n_w] = [n_w']` in the coadjoint orbit of
`B (e μ)` exactly when `w μ = w' μ`. -/
theorem normalizerQuotientToCoadjointOrbit_eq_iff
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule)
    {w w' : T.normalizerQuotient} :
    normalizerQuotientToCoadjointOrbit B hB μ w = normalizerQuotientToCoadjointOrbit B hB μ w' ↔
      T.weylAdjointRepresentation (I := I) w μ = T.weylAdjointRepresentation (I := I) w' μ := by
  rw [← ((coadjointRepresentation ℝ I G).orbitMap_injective _).eq_iff,
    orbitMap_normalizerQuotientToCoadjointOrbit, orbitMap_normalizerQuotientToCoadjointOrbit,
    (injective_bilinForm_comp_leftInvariantDerivationLieEquivGroupLieAlgebra hsep).eq_iff,
    Subtype.ext_iff]

/-- **Weyl group points are exactly the points fixed by the torus.** Let `T` be a maximal
torus of a compact Lie group, `B` an `Ad`-invariant form and `μ ∈ 𝔱`. A point of the coadjoint
orbit of `B (e μ)` has a representative in the normalizer of `T` exactly when `T` stabilizes its
covector. The form may be degenerate. -/
theorem mem_range_normalizerQuotientToCoadjointOrbit_iff [CompactSpace G]
    (hT : IsMaximalTorus T) (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule)
    {x : G ⧸ (coadjointRepresentation ℝ I G).stabilizer
      (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint μ))} :
    x ∈ Set.range (normalizerQuotientToCoadjointOrbit B hB μ) ↔
      T ≤ (coadjointRepresentation ℝ I G).stabilizer
        ((coadjointRepresentation ℝ I G).orbitMap _ x) := by
  constructor
  · rintro ⟨w, rfl⟩
    rw [orbitMap_normalizerQuotientToCoadjointOrbit]
    exact le_stabilizer_coadjointRepresentation_of_mem_lieSubalgebraOfSubgroup hB
      (T.weylAdjointRepresentation (I := I) w μ).property
  · induction x using QuotientGroup.induction_on with | H g =>
    rw [Representation.orbitMap_mk]
    intro hx
    -- Both T and g T g⁻¹ fix the covector, so conjugate them inside its stabilizer.
    obtain ⟨c, hc, hn⟩ := hT.exists_mem_connectedComponentIn_mul_mem_normalizer_of_le I
      (isClosed_stabilizer_coadjointRepresentation I _) hx (g := g) (by
        rw [Representation.stabilizer_conj]
        exact Subgroup.map_mono
          (le_stabilizer_coadjointRepresentation_of_mem_lieSubalgebraOfSubgroup hB μ.property))
    refine ⟨((⟨c * g, hn⟩ : Subgroup.normalizer (T : Set G)) : T.normalizerQuotient), ?_⟩
    rw [normalizerQuotientToCoadjointOrbit_mk]
    apply (coadjointRepresentation ℝ I G).orbitMap_injective
    rw [Representation.orbitMap_mk, Representation.orbitMap_mk, map_mul, mul_apply_eq_comp]
    exact Representation.mem_stabilizer.mp (connectedComponentIn_subset _ _ hc)

/-- **The Weyl group points are the torus points.** Let `T` be a maximal torus of a compact Lie
group, `B` an invariant form and `μ` in the Lie algebra `𝔱` of `T`. A point of the coadjoint orbit
of `B (e μ)` is a Weyl group point `[n_w]` exactly when its image is `B (e q)` for some `q ∈ 𝔱`. -/
theorem range_normalizerQuotientToCoadjointOrbit [CompactSpace G] (hT : IsMaximalTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) :
    Set.range (normalizerQuotientToCoadjointOrbit B hB μ) =
      {x | ∃ q ∈ lieSubalgebraOfSubgroup (I := I) T,
        (coadjointRepresentation ℝ I G).orbitMap _ x =
          B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint q)} := by
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨_, (T.weylAdjointRepresentation (I := I) w μ).property,
      orbitMap_normalizerQuotientToCoadjointOrbit hB μ w⟩
  · rintro ⟨q, hq, hx⟩
    rw [mem_range_normalizerQuotientToCoadjointOrbit_iff hT hB μ, hx]
    exact le_stabilizer_coadjointRepresentation_of_mem_lieSubalgebraOfSubgroup hB hq

end Points

/-! ### Critical points of a regular height -/

section Critical

omit [T2Space G] [IsMulCommutative T] in
/-- **The critical points of a height in coset coordinates.** For an invariant form `B` with trivial
left radical, the point `[g]` of the coadjoint orbit of `B (e μ)` is a critical point of the height
`f_X = ⟨·, e X⟩` exactly when `⁅X, Ad_g μ⁆ = 0`. -/
theorem mk_mem_criticalPoints_orbitMap_coadjointRepresentation_iff
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (μ X : LeftInvariantDerivation I G) (g : G) :
    (g : G ⧸ (coadjointRepresentation ℝ I G).stabilizer
        (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint μ))) ∈
      criticalPoints
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ))))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ)) y
          (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint X)) ↔
      ⁅X, Ad (I := I) g μ⁆ = 0 := by
  rw [Module.Dual.mem_criticalPoints_orbitMap_coadjointRepresentation_apply_iff_lie_eq_zero
    (lieInvariant_of_isInvariantForm_adjointRepresentation hB) hsep
    (orbitMap_coadjointRepresentation_bilinForm_mk hB μ g), ← LieEquiv.map_lie,
    EmbeddingLike.map_eq_zero_iff]

/-- **Every normalizer point is critical for a height from the subgroup.** Let `T` be a
commutative subgroup of a Lie group, `μ, X ∈ Lie(T)` and `B` an invariant form, possibly
degenerate. The points represented by the normalizer of `T` on the coadjoint orbit of
`B (e μ)` are critical for `f_X`, even when `X` is singular. -/
theorem range_normalizerQuotientToCoadjointOrbit_subset_criticalPoints
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule)
    {X : LeftInvariantDerivation I G} (hX : X ∈ lieSubalgebraOfSubgroup (I := I) T) :
    Set.range (normalizerQuotientToCoadjointOrbit B hB μ) ⊆
      criticalPoints
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ))))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap _ y
          (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint X)) := by
  rintro _ ⟨w, rfl⟩
  have hcomm := lie_eq_zero_of_mem_lieSubalgebraOfSubgroup hX
    (T.weylAdjointRepresentation (I := I) w μ).property
  rw [Module.Dual.mem_criticalPoints_orbitMap_coadjointRepresentation_apply_iff,
    orbitMap_normalizerQuotientToCoadjointOrbit,
    (lieInvariant_of_isInvariantForm_adjointRepresentation hB).lie_apply_eq, ← LieEquiv.map_lie]
  simp [hcomm]

/-- **The critical points of a regular height are the Weyl group points.** Let `T` be a
torus of a compact Lie group, `B` an invariant form, possibly degenerate, and `μ` in the Lie
algebra `𝔱` of `T`. If `X` is regular, in the sense that every derivation commuting with `X` lies
in `𝔱`, then the critical points of the height `f_X = ⟨·, e X⟩` on the coadjoint orbit of
`B (e μ)` are exactly the Weyl group points `[n_w]`. -/
theorem criticalPoints_eq_range_normalizerQuotientToCoadjointOrbit [CompactSpace G]
    (hT : IsTorus T) (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule)
    {X : LeftInvariantDerivation I G}
    (hX : ∀ Y : LeftInvariantDerivation I G, ⁅X, Y⁆ = 0 → Y ∈ lieSubalgebraOfSubgroup (I := I) T) :
    criticalPoints
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ))))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap _ y
          (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint X)) =
      Set.range (normalizerQuotientToCoadjointOrbit B hB μ) := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_)
    (range_normalizerQuotientToCoadjointOrbit_subset_criticalPoints hB μ (hX X (lie_self X)))
  rw [mem_range_normalizerQuotientToCoadjointOrbit_iff
    (hT.isMaximalTorus_of_forall_lie_eq_zero hX) hB μ]
  -- The stabilizer of a critical covector has X in its Lie algebra.
  have hstab : X ∈ lieSubalgebraOfSubgroup (I := I)
      ((coadjointRepresentation ℝ I G).stabilizer
        ((coadjointRepresentation ℝ I G).orbitMap _ x)) := by
    rw [lieSubalgebraOfSubgroup_stabilizer_coadjointRepresentation
      BoundarylessManifold.isInteriorPoint, LieSubalgebra.mem_comap, LieEquiv.coe_toLieHom,
      mem_lieAnnihilator]
    exact (Module.Dual.mem_criticalPoints_orbitMap_coadjointRepresentation_apply_iff _ _ _).mp hx
  -- As an adjoint stabilizer it centralizes some Y, which therefore commutes with X.
  obtain ⟨Y, hY⟩ := exists_stabilizer_coadjointRepresentation_eq
    ((coadjointRepresentation ℝ I G).orbitMap _ x)
  rw [hY, stabilizer_adjointRepresentation_eq_stabilizer_continuousAdjointRepresentation]
    at hstab ⊢
  rw [lieSubalgebraOfSubgroup_stabilizer_continuousAdjointRepresentation, mem_lieAnnihilator]
    at hstab
  exact le_stabilizer_continuousAdjointRepresentation (hX _ hstab)

/-- **The critical set of a regular height is finite even for degenerate forms.** -/
theorem finite_criticalPoints_orbitMap_coadjointRepresentation [CompactSpace G]
    (hT : IsTorus T) (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule)
    {X : LeftInvariantDerivation I G}
    (hX : ∀ Y : LeftInvariantDerivation I G, ⁅X, Y⁆ = 0 → Y ∈ lieSubalgebraOfSubgroup (I := I) T) :
    (criticalPoints
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ))))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ)) y
          (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint X))).Finite := by
  have := (hT.isMaximalTorus_of_forall_lie_eq_zero hX).finite_normalizerQuotient (I := I)
  rw [criticalPoints_eq_range_normalizerQuotientToCoadjointOrbit hT hB μ hX]
  exact Set.finite_range _

variable (B) in
/-- **The Weyl indexing of the critical points of a regular height.** Let `T` be a torus
of a compact Lie group, `B` an invariant form with trivial left radical, `μ` in the Lie algebra
`𝔱` of `T`, and `X` regular, in the sense that every derivation commuting with `X` lies in `𝔱`.
Then `w ↦ [n_w]` induces a bijection from `W / W_μ` onto the critical points of the height
`f_X = ⟨·, e X⟩` on the coadjoint orbit of `B (e μ)`, where `W_μ` is the stabilizer of `μ` in the
Weyl group `W`. -/
def weylQuotientEquivCriticalPoints [CompactSpace G] (hT : IsTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule)
    {X : LeftInvariantDerivation I G}
    (hX : ∀ Y : LeftInvariantDerivation I G, ⁅X, Y⁆ = 0 → Y ∈ lieSubalgebraOfSubgroup (I := I) T) :
    T.normalizerQuotient ⧸ (T.weylAdjointRepresentation (I := I)).stabilizer μ ≃
      criticalPoints
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ))))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ)) y
          (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint X)) := by
  refine (Equiv.ofInjective (Quotient.lift (normalizerQuotientToCoadjointOrbit B hB μ)
    fun w w' h ↦ ?_) ?_).trans
      (Set.equivOfEq ((Set.range_quotient_lift (s := QuotientGroup.leftRel _) _).trans
        (criticalPoints_eq_range_normalizerQuotientToCoadjointOrbit hT hB μ hX).symm))
  -- Both obligations are read off the orbit map `W / W_μ → 𝔱`, `[w] ↦ w μ`.
  · simpa only [normalizerQuotientToCoadjointOrbit_eq_iff hB hsep, Representation.orbitMap_mk]
      using congrArg ((T.weylAdjointRepresentation (I := I)).orbitMap μ)
        (QuotientGroup.eq.mpr (QuotientGroup.leftRel_apply.mp h))
  · intro a b hab
    induction a using QuotientGroup.induction_on with | H w =>
    induction b using QuotientGroup.induction_on with | H w' =>
    refine (T.weylAdjointRepresentation (I := I)).orbitMap_injective μ ?_
    simpa only [Representation.orbitMap_mk] using
      (normalizerQuotientToCoadjointOrbit_eq_iff hB hsep μ).mp hab

/-- The Weyl indexing sends the class of `w` modulo `W_μ` to the Weyl group point `[n_w]`. -/
@[simp]
theorem coe_weylQuotientEquivCriticalPoints_mk [CompactSpace G] (hT : IsTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule)
    {X : LeftInvariantDerivation I G}
    (hX : ∀ Y : LeftInvariantDerivation I G, ⁅X, Y⁆ = 0 → Y ∈ lieSubalgebraOfSubgroup (I := I) T)
    (w : T.normalizerQuotient) :
    (weylQuotientEquivCriticalPoints B hT hB hsep μ hX (w : T.normalizerQuotient ⧸ _) :
        G ⧸ (coadjointRepresentation ℝ I G).stabilizer
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ))) =
      normalizerQuotientToCoadjointOrbit B hB μ w :=
  (rfl)

/-- **The critical set of a regular height is finite, with `[W : W_μ]` points.** Let `T` be a
torus of a compact Lie group, `B` an invariant form with trivial left radical, `μ` in the
Lie algebra `𝔱` of `T` and `X` regular. The height `f_X` on the coadjoint orbit of `B (e μ)` has
exactly as many critical points as the index of the stabilizer `W_μ` of `μ` in the Weyl group. -/
theorem card_criticalPoints_orbitMap_coadjointRepresentation [CompactSpace G]
    (hT : IsTorus T) (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule)
    {X : LeftInvariantDerivation I G}
    (hX : ∀ Y : LeftInvariantDerivation I G, ⁅X, Y⁆ = 0 → Y ∈ lieSubalgebraOfSubgroup (I := I) T) :
    Nat.card (criticalPoints
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ))))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ)) y
          (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint X))) =
      ((T.weylAdjointRepresentation (I := I)).stabilizer μ).index :=
  (Nat.card_congr (weylQuotientEquivCriticalPoints B hT hB hsep μ hX)).symm

/-- **A point with trivial Weyl stabilizer gives `|W|` critical points.** If no nontrivial element
of the Weyl group fixes `μ`, the height `f_X` of a regular `X` on the
coadjoint orbit of `B (e μ)` has exactly `|W|` critical points. -/
theorem card_criticalPoints_orbitMap_coadjointRepresentation_of_stabilizer_eq_bot
    [CompactSpace G] (hT : IsTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule)
    (hμ : (T.weylAdjointRepresentation (I := I)).stabilizer μ = ⊥)
    {X : LeftInvariantDerivation I G}
    (hX : ∀ Y : LeftInvariantDerivation I G, ⁅X, Y⁆ = 0 → Y ∈ lieSubalgebraOfSubgroup (I := I) T) :
    Nat.card (criticalPoints
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ))))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ)) y
          (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint X))) =
      Nat.card T.normalizerQuotient := by
  rw [card_criticalPoints_orbitMap_coadjointRepresentation hT hB hsep μ hX, hμ,
    Subgroup.index_bot]

end Critical

/-! ### Weyl orbit points in the image of the torus Lie algebra -/

section OrbitPoint

variable {t : Submodule ℝ (GroupLieAlgebra I G)}

/-- **The Weyl orbit point `w μ`, read in `t`.** When `t` is the image of the Lie algebra `𝔱` of
`T` under `e`, the image `e (w μ)` of a Weyl group element `w` applied to `μ ∈ 𝔱` lies in `t`. -/
def weylOrbitPoint
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) (w : T.normalizerQuotient) : t :=
  ⟨leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint (T.weylAdjointRepresentation (I := I) w μ),
    ht ▸ Submodule.mem_map_of_mem (T.weylAdjointRepresentation (I := I) w μ).property⟩

/-- The Weyl orbit point `w μ`, read in `t`, is `e (w μ)`. -/
@[simp]
theorem coe_weylOrbitPoint
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) (w : T.normalizerQuotient) :
    (weylOrbitPoint ht μ w : GroupLieAlgebra I G) =
      leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint (T.weylAdjointRepresentation (I := I) w μ) :=
  (rfl)

/-- The Weyl orbit point of a product: `(w₁ w₂) μ` is the Weyl orbit point `w₁ μ'` of
`μ' = w₂ μ`. -/
theorem weylOrbitPoint_mul
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) (w₁ w₂ : T.normalizerQuotient) :
    weylOrbitPoint ht μ (w₁ * w₂) =
      weylOrbitPoint ht (T.weylAdjointRepresentation (I := I) w₂ μ) w₁ :=
  Subtype.ext <| by simp only [coe_weylOrbitPoint, map_mul, mul_apply_eq_comp]

/-- The Weyl orbit point of `μ` at the identity is `μ`, read in `t`. -/
@[simp]
theorem weylOrbitPoint_one
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) :
    weylOrbitPoint ht μ 1 = (equivLieSubalgebraOfSubgroup ht).symm μ :=
  Subtype.ext <| by
    rw [coe_weylOrbitPoint, map_one, one_apply_eq_self, coe_equivLieSubalgebraOfSubgroup_symm]

/-- **The coadjoint orbit of `μ` meets `t` in the Weyl orbit of `μ`.** Let `T` be a maximal torus
of a compact Lie group, `B` an invariant form with trivial left radical, and `t` the image of the
Lie algebra `𝔱` of `T` under `e`. For `μ ∈ 𝔱`, the covector `B q` of a point `q ∈ t` lies in the
coadjoint orbit of `B (e μ)` exactly when `q` is a Weyl orbit point `w μ`. -/
theorem orbitRel_coadjointRepresentation_iff_mem_range_weylOrbitPoint [CompactSpace G]
    (hT : IsMaximalTorus T) (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) (q : t) :
    (coadjointRepresentation ℝ I G).orbitRel
        (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint (μ : LeftInvariantDerivation I G))) (B q) ↔
      q ∈ Set.range (weylOrbitPoint ht μ) := by
  refine ⟨fun hq ↦ ?_, ?_⟩
  · -- `q = e Z` for some `Z ∈ 𝔱`, and `Z` is a Weyl translate of `μ`.
    rw [← (equivLieSubalgebraOfSubgroup ht).symm_apply_apply q,
      coe_equivLieSubalgebraOfSubgroup_symm, hT.orbitRel_coadjointRepresentation_iff hB hsep]
      at hq
    obtain ⟨v, hv⟩ := (Representation.orbitRel_apply _).mp hq
    refine ⟨v⁻¹, Subtype.ext ?_⟩
    rw [coe_weylOrbitPoint, ← hv, Representation.inv_self_apply,
      ← coe_equivLieSubalgebraOfSubgroup_symm ht, LinearEquiv.symm_apply_apply]
  · rintro ⟨w, rfl⟩
    rw [coe_weylOrbitPoint, hT.orbitRel_coadjointRepresentation_iff hB hsep]
    exact (Representation.orbitRel_apply _).mpr ⟨w⁻¹, by simp⟩

end OrbitPoint

end TauCeti.Lie

/-! ### Regular heights in a root-plane decomposition -/

namespace TauCeti.IsRootPlaneDecomposition

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  {T : Subgroup G} [IsMulCommutative T] {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
  {ι : Type*} {t : Submodule ℝ (GroupLieAlgebra I G)} {α : ι → Dual ℝ t}
  {F : ι → Submodule ℝ (GroupLieAlgebra I G)} {J : (i : ι) → End ℝ (F i)}

/-- **The critical points of a regular height in a root-plane decomposition.** Let `T` be a
torus of a compact Lie group and `B` an `Ad`-invariant form, possibly degenerate. Suppose
`t ⊆ e(𝔱)` and no root of a nonzero plane vanishes at `X ∈ t`. For `μ ∈ 𝔱`, the critical points of
`f_X` on the coadjoint orbit of `B (e μ)` are exactly the Weyl group points `[n_w]`. -/
theorem criticalPoints_eq_range_normalizerQuotientToCoadjointOrbit [CompactSpace G]
    (hD : IsRootPlaneDecomposition B t α F J) (hT : IsTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (ht : t ≤ (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule)
    {X : t} (hX : ∀ i, F i ≠ ⊥ → α i X ≠ 0) :
    criticalPoints
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ))))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap _ y X) =
      Set.range (normalizerQuotientToCoadjointOrbit B hB μ) := by
  have hDX := LieEquiv.apply_symm_apply (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I)
    (G := G) BoundarylessManifold.isInteriorPoint) X
  rw [← TauCeti.Lie.criticalPoints_eq_range_normalizerQuotientToCoadjointOrbit hT hB μ
    (fun _ ↦ hD.mem_lieSubalgebraOfSubgroup_of_lie_eq_zero ht hX hDX), hDX]

/-- **Weyl indexing of the critical points of a regular height in a root-plane decomposition.**
Let `T` be a torus of a compact Lie group and `B` an `Ad`-invariant form with trivial left radical.
Suppose `t ⊆ e(𝔱)` and no root of a nonzero plane vanishes at `X ∈ t`. For `μ ∈ 𝔱`, the map
`w ↦ [n_w]` induces a bijection from `W / W_μ` onto the critical points of `f_X` on the coadjoint
orbit of `B (e μ)`. -/
def weylQuotientEquivCriticalPoints [CompactSpace G]
    (hD : IsRootPlaneDecomposition B t α F J) (hT : IsTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft)
    (ht : t ≤ (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule)
    {X : t} (hX : ∀ i, F i ≠ ⊥ → α i X ≠ 0) :
    T.normalizerQuotient ⧸ (T.weylAdjointRepresentation (I := I)).stabilizer μ ≃
      criticalPoints
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ))))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ)) y X) :=
  have hDX := LieEquiv.apply_symm_apply (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I)
    (G := G) BoundarylessManifold.isInteriorPoint) X
  (TauCeti.Lie.weylQuotientEquivCriticalPoints B hT hB hsep μ
    fun _ ↦ hD.mem_lieSubalgebraOfSubgroup_of_lie_eq_zero ht hX hDX).trans
      (Set.equivOfEq (by rw [hDX]))

/-- The Weyl indexing in a root-plane decomposition sends the class of `w` modulo `W_μ` to the
Weyl group point `[n_w]`. -/
@[simp]
theorem coe_weylQuotientEquivCriticalPoints_mk [CompactSpace G]
    (hD : IsRootPlaneDecomposition B t α F J) (hT : IsTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft)
    (ht : t ≤ (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule)
    {X : t} (hX : ∀ i, F i ≠ ⊥ → α i X ≠ 0)
    (w : T.normalizerQuotient) :
    (hD.weylQuotientEquivCriticalPoints hT hB hsep ht μ hX (w : T.normalizerQuotient ⧸ _) :
        G ⧸ (coadjointRepresentation ℝ I G).stabilizer
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ))) =
      normalizerQuotientToCoadjointOrbit B hB μ w :=
  (rfl)

/-- **The number of critical points of a regular height in a root-plane decomposition.**
Let `T` be a torus of a compact Lie group and `B` an `Ad`-invariant form with trivial left radical.
Suppose `t ⊆ e(𝔱)` and no root of a nonzero plane vanishes at `X ∈ t`. For `μ ∈ 𝔱`, the number of
critical points of `f_X` on the coadjoint orbit of `B (e μ)` is the index `[W : W_μ]` of the
stabilizer of `μ` in the Weyl group. -/
theorem card_criticalPoints_orbitMap_coadjointRepresentation [CompactSpace G]
    (hD : IsRootPlaneDecomposition B t α F J) (hT : IsTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft)
    (ht : t ≤ (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule)
    {X : t} (hX : ∀ i, F i ≠ ⊥ → α i X ≠ 0) :
    Nat.card (criticalPoints
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ))))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ)) y X)) =
      ((T.weylAdjointRepresentation (I := I)).stabilizer μ).index :=
  (Nat.card_congr (hD.weylQuotientEquivCriticalPoints hT hB hsep ht μ hX)).symm

/-- **The Morse index at a Weyl group point.** In a root-plane decomposition `𝔤 = t + Σ F_i` with
planes of dimension two over the image `t` of the Lie algebra of `T`, for an invariant form `B`,
`μ ∈ 𝔱` and `X ∈ t`, the Morse index of the height `f_X` on the coadjoint orbit of `B (e μ)` at
the Weyl group point `[n_w]` is `2 #{i | α_i(w μ) α_i(X) > 0}`. -/
theorem manifoldMorseIndex_normalizerQuotientToCoadjointOrbit_eq_two_mul_card [Fintype ι]
    (hD : IsRootPlaneDecomposition B t α F J)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hF : ∀ i, finrank ℝ (F i) = 2)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) (X : t) (w : T.normalizerQuotient) :
    manifoldMorseIndex
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ))))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap _ y X)
        (normalizerQuotientToCoadjointOrbit B hB μ w) =
      2 * #{i | 0 < α i (weylOrbitPoint ht μ w) * α i X} :=
  hD.manifoldMorseIndex_orbitMap_coadjointRepresentation_apply_eq_two_mul_card
    (lieInvariant_of_isInvariantForm_adjointRepresentation hB) hF
    (orbitMap_normalizerQuotientToCoadjointOrbit hB μ w)

end TauCeti.IsRootPlaneDecomposition
