/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Coadjoint.Height.MorseBott.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Perfect

/-!
# The homology across the critical levels of a height on a coadjoint orbit

Let `G` be a compact Lie group with Lie algebra `𝔤`, let `ν ∈ 𝔤*`, and let `O = G ⧸ G_ν` be its
coadjoint orbit, with the Kirillov–Kostant–Souriau form and the orbit map `μ : O → 𝔤*`, a moment
map for the action of `G`. For `X ∈ 𝔤` the height `f_X = ⟨μ, X⟩` is a component of `μ`, so it is
a Morse–Bott function, whose critical submanifolds need not be points when `X` is not regular. For
a maximal torus `T` with Lie algebra `𝔱` and `X ∈ 𝔱`, the critical orbits `Z_G(X) · [n_w]` of the
Weyl group points under the adjoint stabilizer of `X`, indexed by the double coset space
`W_X \ W / W_μ`, form a Morse–Bott family of `f_X`
(`TauCeti.Lie.exists_isMorseBottFamily_orbitMap_coadjointRepresentation_apply`), and the piece
through `[n_w]` has index `2 #{i | α_i(w μ) α_i(X) > 0}` in a root-plane decomposition
(`TauCeti.IsRootPlaneDecomposition.index_eq_two_mul_card_of_mem_range`).

This file computes the relative homology of the sublevel sets of `f_X` across each of its critical
values, for every Morse–Bott family of `f_X`, with coefficients in every commutative ring `K`, for
instance `ℤ`: if `c` is the only critical value of `f_X` in `[a, b]` and `a < c < b`, then

`Hₙ({f_X ≤ b}, {f_X ≤ a}; K) ≅ ∐ H_{n - λ_j}(S j; K)`,

the coproduct running over the pieces `S j` on the level `f_X = c` with index `λ_j ≤ n`
(`nonempty_singularHomology_sublevelPair_orbitMap_coadjointRepresentation_apply_iso_sigma`, in the
namespace `Module.Dual`).
This is Bott's description of passing a critical level as attaching the negative disc bundles of
the critical submanifolds, read in homology through their Thom isomorphisms. The negative normal
bundles need no orientability hypothesis: a `G`-invariant almost complex structure compatible with
the Kirillov–Kostant–Souriau form preserves the Hessian of `f_X` along its critical set, which makes
the negative normal bundles complex, hence oriented
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_nonempty_negativeNormalBundleOrientation`). So their Thom
classes exist over every commutative ring, not only in characteristic two.

The statement is made for `G`, the pieces and the coefficients in the lowest universe, where the
Thom isomorphism applies to the coadjoint orbit and its model space.

## Main results

* `nonempty_singularHomology_sublevelPair_orbitMap_coadjointRepresentation_apply_iso_sigma`, in the
  namespace `Module.Dual`: the homology across a critical level of a height on a coadjoint orbit is
  the direct sum of the shifted homologies of the critical submanifolds on that level.

## References

* R. Bott, *An application of the Morse theory to the topology of Lie-groups*, Bull. Soc. Math.
  France 84 (1956), 251–281.
* R. Bott, *Nondegenerate critical manifolds*, Ann. of Math. 60 (1954), 248–261.
* F. C. Kirwan, *Cohomology of quotients in symplectic and algebraic geometry*, Mathematical Notes
  31, Princeton University Press, 1984, § 5.
-/

public section

open AlgebraicTopology CategoryTheory Limits Module Set TauCeti TauCeti.Lie
open scoped Manifold ContDiff

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  isClosed_stabilizer_coadjointRepresentation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [CompactSpace G]

namespace Module.Dual

variable (ν : Module.Dual ℝ (GroupLieAlgebra I G)) {X : GroupLieAlgebra I G}
  {ι : Type*} {F HF : ι → Type*} [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)]
  [∀ j, FiniteDimensional ℝ (F j)] [∀ j, TopologicalSpace (HF j)]
  {J : ∀ j, ModelWithCorners ℝ (F j) (HF j)} [∀ j, (J j).Boundaryless] {S : ι → Type}
  [∀ j, TopologicalSpace (S j)] [∀ j, ChartedSpace (HF j) (S j)] [∀ j, IsManifold (J j) ∞ (S j)]
  {i : ∀ j, SmoothEmbedding (J j)
    𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) ∞ (S j)
    (G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν)}

/-- **The homology across a critical level of a height on a coadjoint orbit.** Let `G` be a
compact Lie group, `ν ∈ 𝔤*`, `X ∈ 𝔤`, and let `i j : S j → O` be a Morse–Bott family of the height
`f_X = ⟨μ, X⟩` on the coadjoint orbit `O = G ⧸ G_ν`, the piece `S j` having index `λ_j`. Let
`a < c < b` be such that `c` is the only critical value of `f_X` in `[a, b]`. Then for every
commutative ring `K`, for instance `ℤ`, `Hₙ({f_X ≤ b}, {f_X ≤ a}; K)` is isomorphic to
`∐ H_{n - λ_j}(S j; K)`, the coproduct running over the pieces on the level `f_X = c` with
`λ_j ≤ n`, in every degree `n`. -/
theorem nonempty_singularHomology_sublevelPair_orbitMap_coadjointRepresentation_apply_iso_sigma
    (hi : IsMorseBottFamily i fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y X)
    (K : Type) [CommRing K] {a b c : ℝ} (hac : a < c) (hcb : c < b)
    (hcrit : ∀ x ∈ criticalPoints
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y X),
      (coadjointRepresentation ℝ I G).orbitMap ν x X ∈ Icc a b →
        (coadjointRepresentation ℝ I G).orbitMap ν x X = c) (n : ℕ) :
    haveI : Finite {j // (∀ s, (coadjointRepresentation ℝ I G).orbitMap ν (i j s) X = c) ∧
        hi.index j ≤ n} :=
      hi.finite_subtype_of_forall_apply_eq
        (isClosed_Icc.preimage hi.contMDiff.continuous).isCompact ⟨hac.le, hcb.le⟩
        fun _ ↦ And.left
    Nonempty ((sublevelPair (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y X)
          (hac.trans hcb).le).singularHomology (ModuleCat.of K K) n ≅
      ∐ fun j : {j // (∀ s, (coadjointRepresentation ℝ I G).orbitMap ν (i j s) X = c) ∧
          hi.index j ≤ n} ↦
        ((singularHomologyFunctor (ModuleCat.{0} K) (n - hi.index j)).obj
          (ModuleCat.of K K)).obj (TopCat.of (S j))) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : SecondCountableTopology (G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) :=
    ChartedSpace.secondCountable_of_sigmaCompact
      (Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) _
  -- The height is a component of the orbit map `μ` of the coadjoint orbit, a moment map of minus
  -- its Kirillov–Kostant–Souriau form, which `G` preserves.
  have hμ := ν.isMomentMap_neg_coadjointOrbitForm
  exact hμ.nonempty_singularHomology_sublevelPair_iso_sigma
    ν.isSymplectic_neg_coadjointOrbitForm.isNondegenerate
    (fun g ↦ (ν.isSymplecticMap_smul_neg_coadjointOrbitForm g).apply) hi K hac hcb
    (isClosed_Icc.preimage hi.contMDiff.continuous).isCompact hcrit n

end Module.Dual
