/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.Geometry.Manifold.Morse.Bott.Count
public import TauCeti.Geometry.Symplectic.Coadjoint.Height.MorseBott.Basic
import TauCeti.Geometry.Lie.Subgroup.Torus.Stabilizer
import TauCeti.Geometry.Manifold.Morse.CWModel
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Perfect

/-!
# The critical orbits of a height form a Morse–Bott family

Let `T` be a maximal torus of a compact connected Lie group `G`, with Lie algebra `𝔱` and Weyl
group `W = N(T) / T`, let `B` be an `Ad`-invariant bilinear form on `𝔤` with trivial left radical,
and let `O = G ⧸ G_ν` be the coadjoint orbit of `ν = B (e μ)` for `μ ∈ 𝔱`, with its
Kirillov–Kostant–Souriau form and orbit map `Φ`. For `X ∈ 𝔱` the height `f_X(x) = Φ x (e X)` is
a component of the moment map `Φ`. No regularity of `X` is assumed: for `X = 0` or `X` on a wall
the critical set of `f_X` has components of positive dimension.

The critical set of `f_X` is the union of the orbits `Z_G(X) · [n_w]` of the Weyl group points
under the adjoint stabilizer `Z_G(X)`, and these orbits are indexed by the double coset space
`W_X \ W / W_μ` (`TauCeti.Lie.doubleCosetQuotientEquivOrbitCriticalPoints`), where `W_X` and `W_μ`
are the stabilizers of `X` and `μ` in `W`. Each of them is a nondegenerate critical submanifold of
`f_X` (`TauCeti.Lie.exists_isNondegenerateCriticalSubmanifold_orbit_criticalPoints`). This file
assembles them into one **Morse–Bott family** indexed by `W_X \ W / W_μ`
(`TauCeti.Lie.exists_isMorseBottFamily_orbitMap_coadjointRepresentation_apply`): the piece of the
double coset of `w` is the orbit `Z_G(X) · [n_w]`, a smooth embedded submanifold of `O`. Since
`G` is connected so is `Z_G(X)`, so the pieces are connected, and they are the connected
components of the critical set. This is the input that the Morse–Bott theory of
`TauCeti.IsMorseBottFamily` (Euler characteristics, Morse–Bott inequalities, perfection) takes for
the height `f_X`.

Two invariants of the family are computed:

* **Indices.** In a root-plane decomposition `𝔤 = t + Σ F_i` over the image `t` of `𝔱`, with
  planes of dimension two and roots `α_i`, the piece through the Weyl group point `[n_w]` of a
  Morse–Bott family of `f_X` has index `2 #{i | α_i(w μ) α_i(X) > 0}`
  (`TauCeti.IsRootPlaneDecomposition.index_eq_two_mul_card_of_mem_range`).
  The tangent space of `O` at `[n_w]` is the sum of the root planes with `α_i(w μ) ≠ 0`, and the
  Hessian of `f_X` there is diagonal in these planes: it vanishes on those with `α_i(X) = 0`,
  which are tangent to the critical orbit, and it is negative on those with
  `α_i(w μ) α_i(X) > 0`. For a regular `X` this is the Morse index of `f_X` at `[n_w]`.
  Likewise the index of `-f_X` along the piece, the rank of its positive normal bundle, is
  `2 #{i | α_i(w μ) α_i(X) < 0}`
  (`TauCeti.IsRootPlaneDecomposition.index_neg_eq_two_mul_card_of_mem_range`), since `-f_X` is the
  height `f_{-X}`.
* **Euler characteristics.** Every index is even, as for every component of the moment map of a
  compact group acting by symplectomorphisms, so the Euler characteristic of the coadjoint orbit
  is the sum of those of the critical orbits
  (`TauCeti.Lie.eulerChar_quotient_stabilizer_coadjointRepresentation_eq_finsum`):

  `χ(O) = ∑_{[w] ∈ W_X \ W / W_μ} χ(Z_G(X) · [n_w])`.

When the coadjoint stabilizer of `ν` is `T` itself, so that `O` is the full flag manifold `G ⧸ T`,
the critical orbits are homeomorphic to each other
(`TauCeti.Lie.nonempty_homeomorph_doubleCosetQuotientEquivOrbitCriticalPoints`), and the sum has
equal terms: `χ(O) = |W_X \ W / W_μ| · χ(Z_G(X) · [n_w])`
(`TauCeti.Lie.eulerChar_quotient_stabilizer_coadjointRepresentation_eq_natCard_mul`). For
instance, on the full flag manifold `U(3) / T` and `X = diag(i, i, 0)`, the double coset space
`S₂ \ S₃` has three elements, so `6 = 3 · χ` and each critical orbit has the Euler characteristic
`2` of `ℂP¹ = U(2) / T` (`TauCeti.Examples.UnitaryThree.natCard_doubleCosetQuotient_eq_three`,
`TauCeti.Examples.UnitaryThree.eulerChar_doubleCosetQuotientEquivOrbitCriticalPoints_eq_two`). The
Euler characteristic formula is stated for `G` in the lowest universe, where the Euler
characteristic formula of Morse–Bott families applies to the coadjoint orbit and its model space.

## Main results

* `TauCeti.Lie.exists_isMorseBottFamily_orbitMap_coadjointRepresentation_apply`: the critical
  orbits `Z_G(X) · [n_w]`, indexed by `W_X \ W / W_μ`, form a Morse–Bott family of `f_X`.
* `TauCeti.IsRootPlaneDecomposition.index_eq_two_mul_card_of_mem_range`:
  the index of the piece through `[n_w]` is `2 #{i | α_i(w μ) α_i(X) > 0}`.
* `TauCeti.IsRootPlaneDecomposition.index_neg_eq_two_mul_card_of_mem_range`:
  the index of `-f_X` along the piece through `[n_w]` is `2 #{i | α_i(w μ) α_i(X) < 0}`.
* `TauCeti.Lie.eulerChar_quotient_stabilizer_coadjointRepresentation_eq_finsum`: `χ(O)` is the
  sum of the Euler characteristics of the critical orbits.
* `TauCeti.Lie.eulerChar_quotient_stabilizer_coadjointRepresentation_eq_natCard_mul`: on a full
  flag manifold, `χ(O)` is the number of critical orbits times the Euler characteristic of any one
  of them.

## References

* R. Bott, *An application of the Morse theory to the topology of Lie-groups*, Bull. Soc. Math.
  France 84 (1956), 251–281.
* J. J. Duistermaat, J. A. C. Kolk and V. S. Varadarajan, *Functions, flows and oscillatory
  integrals on flag manifolds and conjugacy classes in real semisimple Lie groups*, Compositio
  Math. 49 (1983), 309–398, Section 3.
* M. F. Atiyah, *Convexity and commuting Hamiltonians*, Bull. London Math. Soc. 14 (1982), 1–15,
  § 2 (the components of the moment map are Morse–Bott functions).
-/

public section

noncomputable section

open Function Module Manifold Set TauCeti TauCeti.Lie
open scoped Manifold ContDiff Finset

/-! ### The Morse–Bott family of critical orbits -/

namespace TauCeti.Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold isClosed_stabilizer_coadjointRepresentation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  {T : Subgroup G} [IsMulCommutative T] {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}

/-- Each critical orbit of a height, given as the orbit of a double coset, is a smooth manifold
modelled on a subspace of the model of the coadjoint orbit, whose inclusion is a smooth embedding
and a nondegenerate critical submanifold of the height. -/
private theorem exists_isNondegenerateCriticalSubmanifold_doubleCosetQuotientEquiv
    [CompactSpace G] [IsTopologicalGroup G] (hT : IsMaximalTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (μ X : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule)
    (d : DoubleCoset.Quotient
      ((T.weylAdjointRepresentation (I := I)).stabilizer X : Set T.normalizerQuotient)
      ((T.weylAdjointRepresentation (I := I)).stabilizer μ : Set T.normalizerQuotient)) :
    ∃ (L : Submodule ℝ (Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer
        (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint μ)))))
      (C : ChartedSpace L
        (doubleCosetQuotientEquivOrbitCriticalPoints B hT hB hsep μ X d : Set (G ⧸
          (coadjointRepresentation ℝ I G).stabilizer
            (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
              BoundarylessManifold.isInteriorPoint μ))))),
      IsManifold 𝓘(ℝ, L) ∞
          (doubleCosetQuotientEquivOrbitCriticalPoints B hT hB hsep μ X d : Set (G ⧸
            (coadjointRepresentation ℝ I G).stabilizer
              (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
                BoundarylessManifold.isInteriorPoint μ)))) ∧
        ∃ hi : IsSmoothEmbedding 𝓘(ℝ, L)
          𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer
            (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
              BoundarylessManifold.isInteriorPoint μ)))) ∞
          (Subtype.val : ↥(doubleCosetQuotientEquivOrbitCriticalPoints B hT hB hsep μ X d :
              Set (G ⧸ (coadjointRepresentation ℝ I G).stabilizer
                (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
                  BoundarylessManifold.isInteriorPoint μ)))) →
            G ⧸ (coadjointRepresentation ℝ I G).stabilizer
              (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
                BoundarylessManifold.isInteriorPoint μ))),
          (SmoothEmbedding.ofIsSmoothEmbedding _ hi).IsNondegenerateCriticalSubmanifold
            (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap
              (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
                BoundarylessManifold.isInteriorPoint μ)) y
              (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
                BoundarylessManifold.isInteriorPoint X)) := by
  obtain ⟨x, hx, hxd⟩ := (doubleCosetQuotientEquivOrbitCriticalPoints B hT hB hsep μ X d).property
  -- A subspace of the model of the dimension of the fixed tangent space at `x`.
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank (R := ℝ)
    (Submodule.finrank_le (fixedTangentSubspace
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer
        (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint μ))))
      (closedOneParameterSubgroup (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I)
        (G := G) BoundarylessManifold.isInteriorPoint X)) x))
  have hL := finrank_span_eq_card hv
  rw [Fintype.card_fin] at hL
  obtain ⟨C, hM, hi, hnd, -⟩ :=
    exists_isNondegenerateCriticalSubmanifold_orbit_criticalPoints hT hB hsep μ X hx hL
  rw [← hxd]
  exact ⟨_, C, hM, hi, hnd⟩

/-- **The critical orbits of a height form a Morse–Bott family.** Let `T` be a maximal torus of a
compact connected Lie group `G`, `B` an invariant form with trivial left radical, and `μ`, `X` in
the Lie algebra `𝔱` of `T`. The orbits `Z_G(X) · [n_w]` of the Weyl group points of the coadjoint
orbit `O` of `B (e μ)` under the adjoint stabilizer `Z_G(X)`, indexed by the double coset space
`W_X \ W / W_μ` (`TauCeti.Lie.doubleCosetQuotientEquivOrbitCriticalPoints`), are smooth manifolds,
each modelled on a subspace of the model of `O`, whose inclusions into `O` form a Morse–Bott family
of the height `f_X`. No regularity of `X` is assumed. -/
theorem exists_isMorseBottFamily_orbitMap_coadjointRepresentation_apply [CompactSpace G]
    [ConnectedSpace G] (hT : IsMaximalTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (μ X : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) :
    ∃ (L : DoubleCoset.Quotient
          ((T.weylAdjointRepresentation (I := I)).stabilizer X : Set T.normalizerQuotient)
          ((T.weylAdjointRepresentation (I := I)).stabilizer μ : Set T.normalizerQuotient) →
        Submodule ℝ (Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ)))))
      (_ : ∀ d, ChartedSpace (L d)
        (doubleCosetQuotientEquivOrbitCriticalPoints B hT hB hsep μ X d : Set (G ⧸
          (coadjointRepresentation ℝ I G).stabilizer
            (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
              BoundarylessManifold.isInteriorPoint μ)))))
      (_ : ∀ d, IsManifold 𝓘(ℝ, L d) ∞
        (doubleCosetQuotientEquivOrbitCriticalPoints B hT hB hsep μ X d : Set (G ⧸
          (coadjointRepresentation ℝ I G).stabilizer
            (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
              BoundarylessManifold.isInteriorPoint μ)))))
      (ψ : ∀ d, SmoothEmbedding 𝓘(ℝ, L d)
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ)))) ∞
        (doubleCosetQuotientEquivOrbitCriticalPoints B hT hB hsep μ X d : Set (G ⧸
          (coadjointRepresentation ℝ I G).stabilizer
            (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
              BoundarylessManifold.isInteriorPoint μ))))
        (G ⧸ (coadjointRepresentation ℝ I G).stabilizer
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ)))),
      (∀ d, ⇑(ψ d) = Subtype.val) ∧
        IsMorseBottFamily ψ fun y ↦ (coadjointRepresentation ℝ I G).orbitMap
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ)) y
          (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint X) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  -- `Z_G(X)` is connected since `G` is.
  have := Subtype.connectedSpace
    (isConnected_stabilizer_continuousAdjointRepresentation (X : LeftInvariantDerivation I G))
  choose L C hM hi hnd using exists_isNondegenerateCriticalSubmanifold_doubleCosetQuotientEquiv
    hT hB hsep μ X
  have hψ (d) : ⇑(SmoothEmbedding.ofIsSmoothEmbedding _ (hi d)) = Subtype.val :=
    SmoothEmbedding.coe_ofIsSmoothEmbedding _ _
  -- Each piece is the orbit of a critical point under the connected group `Z_G(X)`.
  choose x _ hx using fun d ↦
    (doubleCosetQuotientEquivOrbitCriticalPoints B hT hB hsep μ X d).property
  refine ⟨L, C, hM, fun d ↦ .ofIsSmoothEmbedding _ (hi d), hψ,
    IsMorseBottFamily.of_forall_eq_orbit (fun _ ↦ continuous_subtypeVal.smul continuous_const)
      (by simp) ((Module.Dual.isEquivariantMomentMap_coadjointOrbitForm _).contMDiff _) hψ hnd x
      (fun d ↦ (hx d).symm)
      (fun d d' h ↦ (doubleCosetQuotientEquivOrbitCriticalPoints B hT hB hsep μ X).injective
        (Subtype.ext h)) fun y hy ↦ ?_⟩
  -- Every critical point lies on the orbit of its own double coset.
  refine mem_iUnion.2 ⟨(doubleCosetQuotientEquivOrbitCriticalPoints B hT hB hsep μ X).symm
    ⟨MulAction.orbit _ y, y, hy, rfl⟩, ?_⟩
  rw [Equiv.apply_symm_apply]
  exact MulAction.mem_orbit_self y

/-! ### The Euler characteristic of a coadjoint orbit from a degenerate height -/

/-- **The Euler characteristic of a coadjoint orbit is that of the critical set of a height.** Let
`T` be a maximal torus of a compact connected Lie group `G`, `B` an invariant form with trivial left
radical, and `μ`, `X` in the Lie algebra `𝔱` of `T`. The critical orbits `Z_G(X) · [n_w]` of the
height `f_X` on the coadjoint orbit `O` of `B (e μ)`, indexed by `W_X \ W / W_μ`, are compact
manifolds, as is `O`, so they all have finite CW type, and

`χ(O) = ∑_{[w] ∈ W_X \ W / W_μ} χ(Z_G(X) · [n_w])`.

The indices of the Morse–Bott family of these orbits are even, so every orbit is counted with a
positive sign. For a regular `X` every critical orbit is a point, and this recovers the count of
critical points of a Morse height. The group `G` lies in the lowest universe, as does the model
space of `O`, which the Euler characteristic formula of Morse–Bott families requires. -/
theorem eulerChar_quotient_stabilizer_coadjointRepresentation_eq_finsum
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
    [CompactSpace G] [ConnectedSpace G] {T : Subgroup G} [IsMulCommutative T]
    {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)} (hT : IsMaximalTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (μ X : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) :
    ∃ (_ : FiniteCWType (G ⧸ (coadjointRepresentation ℝ I G).stabilizer
        (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint μ))))
      (_ : ∀ d, FiniteCWType
        (doubleCosetQuotientEquivOrbitCriticalPoints B hT hB hsep μ X d : Set (G ⧸
          (coadjointRepresentation ℝ I G).stabilizer
            (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
              BoundarylessManifold.isInteriorPoint μ))))),
      eulerChar (G ⧸ (coadjointRepresentation ℝ I G).stabilizer
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ))) =
        ∑ᶠ d, eulerChar
          (doubleCosetQuotientEquivOrbitCriticalPoints B hT hB hsep μ X d : Set (G ⧸
            (coadjointRepresentation ℝ I G).stabilizer
              (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
                BoundarylessManifold.isInteriorPoint μ)))) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  set ν := B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint μ)
  set e := doubleCosetQuotientEquivOrbitCriticalPoints B hT hB hsep μ X
  obtain ⟨L, C, hM, ψ, hψ, hfam⟩ :=
    exists_isMorseBottFamily_orbitMap_coadjointRepresentation_apply hT hB hsep μ X
  have := hT.finite_normalizerQuotient (I := I)
  have : Fintype (DoubleCoset.Quotient
      ((T.weylAdjointRepresentation (I := I)).stabilizer X : Set T.normalizerQuotient)
      ((T.weylAdjointRepresentation (I := I)).stabilizer μ : Set T.normalizerQuotient)) :=
    have : Finite (DoubleCoset.Quotient
        ((T.weylAdjointRepresentation (I := I)).stabilizer X : Set T.normalizerQuotient)
        ((T.weylAdjointRepresentation (I := I)).stabilizer μ : Set T.normalizerQuotient)) :=
      Quotient.finite _
    Fintype.ofFinite _
  have : SecondCountableTopology (G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) :=
    ChartedSpace.secondCountable_of_sigmaCompact
      (Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) _
  -- Each critical orbit is closed in the compact orbit, hence a compact manifold.
  have hcpt (d) : CompactSpace (e d : Set (G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν)) := by
    have h := hfam.isClosed_range d
    rw [hψ, Subtype.range_coe] at h
    exact isCompact_iff_compactSpace.1 h.isCompact
  have : FiniteCWType (G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) :=
    FiniteCWType.of_isManifold _
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
  have hcw (d) : FiniteCWType (e d : Set (G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν)) :=
    FiniteCWType.of_isManifold _ 𝓘(ℝ, L d)
  refine ⟨this, hcw, ?_⟩
  rw [finsum_eq_sum_of_fintype]
  exact (Module.Dual.isEquivariantMomentMap_coadjointOrbitForm ν).toIsMomentMap
    |>.eulerChar_eq_sum_eulerChar
    (Module.Dual.isSymplectic_coadjointOrbitForm ν).isNondegenerate
    (fun g ↦ (Module.Dual.isSymplecticMap_smul_coadjointOrbitForm ν g).apply) hfam

/-- **On a full flag manifold every critical orbit of a height has the same Euler characteristic.**
Let `T` be a maximal torus of a compact connected Lie group `G`, `B` an invariant form with trivial
left radical, and `μ`, `X` in the Lie algebra `𝔱` of `T`, such that the coadjoint stabilizer of
`B (e μ)` is `T`, so that its orbit `O` is the full flag manifold `G ⧸ T`. Then for each critical
orbit `Z_G(X) · [n_w]` of the height `f_X`

`χ(O) = |W_X \ W / W_μ| · χ(Z_G(X) · [n_w])`.

The terms of the sum formula `eulerChar_quotient_stabilizer_coadjointRepresentation_eq_finsum` are
equal because the critical orbits are homeomorphic to each other
(`nonempty_homeomorph_doubleCosetQuotientEquivOrbitCriticalPoints`). -/
theorem eulerChar_quotient_stabilizer_coadjointRepresentation_eq_natCard_mul
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
    [CompactSpace G] [ConnectedSpace G] {T : Subgroup G} [IsMulCommutative T]
    {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)} (hT : IsMaximalTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (μ X : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule)
    (hμ : (coadjointRepresentation ℝ I G).stabilizer
      (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint μ)) = T)
    (d : DoubleCoset.Quotient
      ((T.weylAdjointRepresentation (I := I)).stabilizer X : Set T.normalizerQuotient)
      ((T.weylAdjointRepresentation (I := I)).stabilizer μ : Set T.normalizerQuotient)) :
    ∃ (_ : FiniteCWType (G ⧸ (coadjointRepresentation ℝ I G).stabilizer
        (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint μ))))
      (_ : FiniteCWType
        (doubleCosetQuotientEquivOrbitCriticalPoints B hT hB hsep μ X d : Set (G ⧸
          (coadjointRepresentation ℝ I G).stabilizer
            (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
              BoundarylessManifold.isInteriorPoint μ))))),
      eulerChar (G ⧸ (coadjointRepresentation ℝ I G).stabilizer
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ))) =
        Nat.card (DoubleCoset.Quotient
          ((T.weylAdjointRepresentation (I := I)).stabilizer X : Set T.normalizerQuotient)
          ((T.weylAdjointRepresentation (I := I)).stabilizer μ : Set T.normalizerQuotient)) *
        eulerChar
          (doubleCosetQuotientEquivOrbitCriticalPoints B hT hB hsep μ X d : Set (G ⧸
            (coadjointRepresentation ℝ I G).stabilizer
              (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
                BoundarylessManifold.isInteriorPoint μ)))) := by
  obtain ⟨hO, hcw, h⟩ :=
    eulerChar_quotient_stabilizer_coadjointRepresentation_eq_finsum hT hB hsep μ X
  have := hT.finite_normalizerQuotient (I := I)
  have : Fintype (DoubleCoset.Quotient
      ((T.weylAdjointRepresentation (I := I)).stabilizer X : Set T.normalizerQuotient)
      ((T.weylAdjointRepresentation (I := I)).stabilizer μ : Set T.normalizerQuotient)) :=
    have : Finite (DoubleCoset.Quotient
        ((T.weylAdjointRepresentation (I := I)).stabilizer X : Set T.normalizerQuotient)
        ((T.weylAdjointRepresentation (I := I)).stabilizer μ : Set T.normalizerQuotient)) :=
      Quotient.finite _
    Fintype.ofFinite _
  refine ⟨hO, hcw d, ?_⟩
  -- All critical orbits are homeomorphic to the one of `d`, so the sum has equal terms.
  rw [h, finsum_congr fun d' ↦
      (nonempty_homeomorph_doubleCosetQuotientEquivOrbitCriticalPoints hT hB hsep μ X hμ d'
        d).some.eulerChar_eq,
    finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card]

end TauCeti.Lie

/-! ### Indices of the critical orbits -/

namespace TauCeti.IsRootPlaneDecomposition

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  {T : Subgroup G} [IsMulCommutative T] {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
  {ι : Type*} {t : Submodule ℝ (GroupLieAlgebra I G)} {α : ι → Dual ℝ t}
  {F : ι → Submodule ℝ (GroupLieAlgebra I G)} {J : (i : ι) → Module.End ℝ (F i)}
  {κ : Type*} {E' : κ → Type*} [∀ a, NormedAddCommGroup (E' a)] [∀ a, NormedSpace ℝ (E' a)]
  {H' : κ → Type*} [∀ a, TopologicalSpace (H' a)] {K : ∀ a, ModelWithCorners ℝ (E' a) (H' a)}
  {S : κ → Type*} [∀ a, TopologicalSpace (S a)] [∀ a, ChartedSpace (H' a) (S a)] {n : ℕ∞ω}

/-- **The index of a critical orbit of a height.** In a root-plane decomposition of `𝔤` with
planes of dimension two over the image `t` of the Lie algebra of a maximal torus `T`, for an
invariant form `B`, let `μ ∈ 𝔱` and `X ∈ t`, and let `ψ` be a Morse–Bott family of the height `f_X`
on the coadjoint orbit of `B (e μ)`. The piece of `ψ` through the Weyl group point `[n_w]` has
index `2 #{i | α_i(w μ) α_i(X) > 0}`. No regularity of `X` is assumed. -/
theorem index_eq_two_mul_card_of_mem_range [Fintype ι]
    (hD : IsRootPlaneDecomposition B t α F J)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hF : ∀ i, finrank ℝ (F i) = 2)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) (X : t) (hn : n ≠ 0)
    {ψ : ∀ a, SmoothEmbedding (K a)
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer
        (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint μ)))) n (S a)
      (G ⧸ (coadjointRepresentation ℝ I G).stabilizer
        (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint μ)))}
    (hψ : IsMorseBottFamily ψ fun y ↦ (coadjointRepresentation ℝ I G).orbitMap _ y X)
    {a : κ} {w : T.normalizerQuotient}
    (hw : normalizerQuotientToCoadjointOrbit B hB μ w ∈ range (ψ a)) :
    hψ.index a = 2 * #{i | 0 < α i (weylOrbitPoint ht μ w) * α i X} := by
  obtain ⟨s, hs⟩ := hw
  rw [← hψ.manifoldMorseIndex_eq_index hn a s, hs]
  exact hD.manifoldMorseIndex_normalizerQuotientToCoadjointOrbit_eq_two_mul_card hB hF ht μ X w

/-- **The coindex of a critical orbit of a height.** In a root-plane decomposition of `𝔤` with
planes of dimension two over the image `t` of the Lie algebra of a maximal torus `T`, for an
invariant form `B`, let `μ ∈ 𝔱` and `X ∈ t`, and let `ψ` be a Morse–Bott family of the height `f_X`
on the coadjoint orbit of `B (e μ)`. The piece of `ψ` through the Weyl group point `[n_w]` has
index `2 #{i | α_i(w μ) α_i(X) < 0}` for `-f_X`, the rank of its positive normal bundle. No
regularity of `X` is assumed. -/
theorem index_neg_eq_two_mul_card_of_mem_range [Fintype ι]
    (hD : IsRootPlaneDecomposition B t α F J)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hF : ∀ i, finrank ℝ (F i) = 2)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) (X : t) (hn : n ≠ 0)
    {ψ : ∀ a, SmoothEmbedding (K a)
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer
        (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint μ)))) n (S a)
      (G ⧸ (coadjointRepresentation ℝ I G).stabilizer
        (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint μ)))}
    (hψ : IsMorseBottFamily ψ fun y ↦ (coadjointRepresentation ℝ I G).orbitMap _ y X)
    {a : κ} {w : T.normalizerQuotient}
    (hw : normalizerQuotientToCoadjointOrbit B hB μ w ∈ range (ψ a)) :
    hψ.neg.index a = 2 * #{i | α i (weylOrbitPoint ht μ w) * α i X < 0} := by
  obtain ⟨s, hs⟩ := hw
  rw [← hψ.neg.manifoldMorseIndex_eq_index hn a s, hs]
  -- `-f_X` is the height `f_{-X}`, whose index at `[n_w]` counts the planes with
  -- `α_i(w μ) α_i(-X) > 0`.
  have hneg : (-fun y ↦ (coadjointRepresentation ℝ I G).orbitMap _ y X) =
      fun y ↦ (coadjointRepresentation ℝ I G).orbitMap
        (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint μ)) y (-X : t) := by
    ext y
    rw [Pi.neg_apply, NegMemClass.coe_neg, map_neg]
  rw [hneg,
    hD.manifoldMorseIndex_normalizerQuotientToCoadjointOrbit_eq_two_mul_card hB hF ht μ (-X) w]
  simp only [map_neg, mul_neg, neg_pos]

end TauCeti.IsRootPlaneDecomposition
