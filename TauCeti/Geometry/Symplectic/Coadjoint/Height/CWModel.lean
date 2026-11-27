/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Coadjoint.Height.Perfect
public import TauCeti.Geometry.Symplectic.Coadjoint.Height.Weyl
public import TauCeti.Geometry.Manifold.Morse.CWModel.Cohomology

import TauCeti.Geometry.Lie.Subgroup.Torus.Root.Plane

/-!
# The CW model of a coadjoint orbit

Let `T` be a maximal torus of a compact Lie group `G`, with Lie algebra `𝔱` and Weyl group
`W = N(T) / T`, let `B` be an `Ad`-invariant bilinear form on `𝔤` with trivial left radical, and
let `𝔤 = t + Σ F_i` be a root-plane decomposition over the image `t` of `𝔱`, with planes `F_i` of
dimension two and roots `α_i : t → ℝ`. For `μ ∈ 𝔱` let `O_μ = G ⧸ G_ν` be the coadjoint orbit of
`ν = B (e μ)`, let `W_μ` be the stabilizer of `μ` in `W`, and let `X ∈ t` be regular: no root
vanishes at `X`. For `w ∈ W` write

`n(w) = #{i | α_i(w μ) α_i(X) > 0}`,

with `w μ` read in `t` (`TauCeti.Lie.weylOrbitPoint`).

The height `f_X` is a Morse function on `O_μ`, its critical points are the Weyl group points
`[n_w]`, one for each coset `w W_μ` (`weylQuotientEquivCriticalPoints`), and its Morse index at
`[n_w]` is `2 n(w)` (`manifoldMorseIndex_normalizerQuotientToCoadjointOrbit_eq_two_mul_card`).
Following Bott, this file feeds these into Milnor's CW model of a manifold with a Morse function
(`TauCeti.IsMorse.exists_finite_cwComplex_homotopyEquiv`) and into the lacunary principle for its
integral homology and cohomology. Write `S_m ⊆ W / W_μ` for the set of cosets `w W_μ` with
`2 n(w) = m`; it is empty for odd `m`.

* **The CW model.** `O_μ` is homotopy equivalent to a finite CW complex whose `m`-cells are in
  bijection with `S_m`
  (`exists_finite_cwComplex_homotopyEquiv_quotient_stabilizer_coadjointRepresentation`, in the
  namespace `TauCeti.IsRootPlaneDecomposition`). So the cells are indexed by `W / W_μ`, one for
  each critical point of `f_X`, and all of them have even dimension. For an `Ad`-invariant inner
  product, which always admits a root-plane decomposition with a regular element, this gives a
  finite CW model of `O_μ` whose cells are in bijection with `W / W_μ` and which has no cells of
  odd dimension
  (`TauCeti.Lie.exists_finite_cwComplex_homotopyEquiv_quotient_stabilizer_coadjointRepresentation`).
* **Integral homology with the cells as basis.** Since no two indices differ by one, the cellular
  differentials vanish and `H_m(O_μ; ℤ)` is the free abelian group on `S_m`
  (`nonempty_singularHomology_int_linearEquiv_finsupp_quotient_stabilizer_coadjointRepresentation`).
  In particular it vanishes in odd degrees, and in degree `2 j` it is free with one generator for
  each point of the Weyl orbit `W μ` at which exactly `j` roots have the sign they have at `X`.
* **Integral cohomology.** By the universal coefficient theorem, `H^m(O_μ; A)` is the group of
  functions `S_m → A`, for every abelian group `A`
  (`nonempty_singularCohomology_int_linearEquiv_pi_quotient_stabilizer_coadjointRepresentation`).

These are statements about the additive structure: the vanishing of the cellular differentials
does not compute the cohomology ring.

## Main results

In the namespace `TauCeti.IsRootPlaneDecomposition`:

* `criticalPointsManifoldMorseIndexEquivQuotientStabilizer`: the critical points of index `m`
  of `f_X` are in bijection with `S_m`, the inverse sending the class of `w` to `[n_w]`.
* `exists_finite_cwComplex_homotopyEquiv_quotient_stabilizer_coadjointRepresentation`: a finite
  CW model of `O_μ` with `m`-cells indexed by `S_m`.
* `nonempty_singularHomology_int_linearEquiv_finsupp_quotient_stabilizer_coadjointRepresentation`:
  `H_m(O_μ; ℤ) ≃ ℤ^(S_m)`.
* `nonempty_singularCohomology_int_linearEquiv_pi_quotient_stabilizer_coadjointRepresentation`:
  `H^m(O_μ; A) ≃ A^(S_m)`.

In the namespace `TauCeti.Lie`:

* `exists_finite_cwComplex_homotopyEquiv_quotient_stabilizer_coadjointRepresentation`: for an
  `Ad`-invariant inner product, a finite CW model of `O_μ` with cells indexed by `W / W_μ` and no
  cells of odd dimension.

## References

* R. Bott, *An application of the Morse theory to the topology of Lie-groups*, Bull. Soc. Math.
  France 84 (1956), 251–281, Theorem III and Proposition 11.5.
* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.5.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Module Manifold Set Topology Topology.RelCWComplex TauCeti
  TauCeti.Lie
open scoped Manifold ContDiff ContinuousMap Finset

universe u

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  isClosed_stabilizer_coadjointRepresentation

namespace TauCeti.IsRootPlaneDecomposition

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G]
  {T : Subgroup G} [IsMulCommutative T] {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
  {ι : Type*} [Fintype ι] {t : Submodule ℝ (GroupLieAlgebra I G)} {α : ι → Dual ℝ t}
  {F : ι → Submodule ℝ (GroupLieAlgebra I G)} {J : (i : ι) → End ℝ (F i)}

/-- In the Weyl indexing of the critical points of a regular height, a coset `c ∈ W / W_μ` is the
class of some `w` with `2 n(w) = m` exactly when the critical point indexed by `c` has Morse
index `m`. -/
theorem mem_image_mk_iff_manifoldMorseIndex_weylQuotientEquivCriticalPoints
    (hD : IsRootPlaneDecomposition B t α F J) (hT : IsMaximalTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) {X : t} (hX : ∀ i, α i X ≠ 0)
    (m : ℕ) (c : T.normalizerQuotient ⧸ (T.weylAdjointRepresentation (I := I)).stabilizer μ) :
    c ∈ (QuotientGroup.mk '' {w : T.normalizerQuotient |
        2 * #{i | 0 < α i (weylOrbitPoint ht μ w) * α i X} = m} :
          Set (T.normalizerQuotient ⧸ (T.weylAdjointRepresentation (I := I)).stabilizer μ)) ↔
      manifoldMorseIndex
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ))))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ)) y X)
        (hD.weylQuotientEquivCriticalPoints hT hB hsep ht μ hX c) = m := by
  -- The index of the critical point indexed by the class of `w` is `2 n(w)`.
  have hidx (w : T.normalizerQuotient) :
      manifoldMorseIndex
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ))))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ)) y X)
        (hD.weylQuotientEquivCriticalPoints hT hB hsep ht μ hX w) =
        2 * #{i | 0 < α i (weylOrbitPoint ht μ w) * α i X} := by
    rw [hD.coe_weylQuotientEquivCriticalPoints_mk hT hB hsep ht μ hX w]
    exact hD.manifoldMorseIndex_normalizerQuotientToCoadjointOrbit_eq_two_mul_card hB hF ht μ X w
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [hidx]
    exact hw
  · intro hc
    induction c using QuotientGroup.induction_on with
    | H w => exact ⟨w, (hidx w).symm.trans hc, rfl⟩

/-- The critical points of index `m` of a regular height on `O_μ` correspond to the cosets
`w W_μ` with `2 n(w) = m`, through the Weyl indexing `weylQuotientEquivCriticalPoints`: the
inverse sends the class of `w` to the Weyl group point `[n_w]`
(`coe_criticalPointsManifoldMorseIndexEquivQuotientStabilizer_symm_apply_mk`). -/
def criticalPointsManifoldMorseIndexEquivQuotientStabilizer
    (hD : IsRootPlaneDecomposition B t α F J) (hT : IsMaximalTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) {X : t} (hX : ∀ i, α i X ≠ 0)
    (m : ℕ) :
    ↥{x ∈ criticalPoints
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ))))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ)) y X) |
      manifoldMorseIndex
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ))))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ)) y X) x = m} ≃
      ↥(QuotientGroup.mk '' {w : T.normalizerQuotient |
        2 * #{i | 0 < α i (weylOrbitPoint ht μ w) * α i X} = m} :
          Set (T.normalizerQuotient ⧸ (T.weylAdjointRepresentation (I := I)).stabilizer μ)) :=
  ((Equiv.subtypeEquiv (hD.weylQuotientEquivCriticalPoints hT hB hsep ht μ hX)
    (hD.mem_image_mk_iff_manifoldMorseIndex_weylQuotientEquivCriticalPoints hT hB hsep hF ht μ hX
      m)).trans (Equiv.subtypeSubtypeEquivSubtypeInter _ _)).symm

/-- The inverse of `criticalPointsManifoldMorseIndexEquivQuotientStabilizer` is the Weyl indexing
`weylQuotientEquivCriticalPoints`. -/
@[simp]
theorem coe_criticalPointsManifoldMorseIndexEquivQuotientStabilizer_symm_apply
    (hD : IsRootPlaneDecomposition B t α F J) (hT : IsMaximalTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) {X : t} (hX : ∀ i, α i X ≠ 0)
    (m : ℕ)
    (c : ↥(QuotientGroup.mk '' {w : T.normalizerQuotient |
        2 * #{i | 0 < α i (weylOrbitPoint ht μ w) * α i X} = m} :
          Set (T.normalizerQuotient ⧸ (T.weylAdjointRepresentation (I := I)).stabilizer μ))) :
    ((hD.criticalPointsManifoldMorseIndexEquivQuotientStabilizer hT hB hsep hF ht μ hX m).symm c :
        G ⧸ (coadjointRepresentation ℝ I G).stabilizer
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ))) =
      hD.weylQuotientEquivCriticalPoints hT hB hsep ht μ hX c :=
  (rfl)

/-- The inverse of `criticalPointsManifoldMorseIndexEquivQuotientStabilizer` sends the class of
`w` modulo `W_μ`, for `w` with `2 n(w) = m`, to the Weyl group point `[n_w]`. -/
theorem coe_criticalPointsManifoldMorseIndexEquivQuotientStabilizer_symm_apply_mk
    (hD : IsRootPlaneDecomposition B t α F J) (hT : IsMaximalTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) {X : t} (hX : ∀ i, α i X ≠ 0)
    {m : ℕ} (w : T.normalizerQuotient)
    (hw : 2 * #{i | 0 < α i (weylOrbitPoint ht μ w) * α i X} = m) :
    ((hD.criticalPointsManifoldMorseIndexEquivQuotientStabilizer hT hB hsep hF ht μ hX m).symm
        ⟨w, w, hw, rfl⟩ :
        G ⧸ (coadjointRepresentation ℝ I G).stabilizer
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ))) =
      normalizerQuotientToCoadjointOrbit B hB μ w :=
  hD.coe_weylQuotientEquivCriticalPoints_mk hT hB hsep ht μ hX w

/-- **The CW model of a coadjoint orbit** (Bott). In a root-plane decomposition `𝔤 = t + Σ F_i`
with planes of dimension two over the image `t` of the Lie algebra of a maximal torus `T` of a
compact Lie group, for an invariant form `B` with trivial left radical, `μ ∈ 𝔱` and `X ∈ t` at
which no root vanishes, the coadjoint orbit `O_μ` of `B (e μ)` is homotopy equivalent to a finite
CW complex whose `m`-cells are in bijection with the cosets `w W_μ` of the stabilizer `W_μ` of `μ`
in the Weyl group `W` with `2 #{i | α_i(w μ) α_i(X) > 0} = m`. -/
theorem exists_finite_cwComplex_homotopyEquiv_quotient_stabilizer_coadjointRepresentation
    (hD : IsRootPlaneDecomposition B t α F J) (hT : IsMaximalTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) {X : t} (hX : ∀ i, α i X ≠ 0) :
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CWComplex (univ : Set W)),
      RelCWComplex.Finite (univ : Set W) ∧
      Nonempty (W ≃ₕ G ⧸ (coadjointRepresentation ℝ I G).stabilizer
        (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint μ))) ∧
      ∀ m, Nonempty (cell (univ : Set W) m ≃
        ↥(QuotientGroup.mk '' {w : T.normalizerQuotient |
          2 * #{i | 0 < α i (weylOrbitPoint ht μ w) * α i X} = m} :
            Set (T.normalizerQuotient ⧸ (T.weylAdjointRepresentation (I := I)).stabilizer μ))) := by
  obtain ⟨W, _, _, _, hfin, he, hcell⟩ := (hD.isMorse_orbitMap_coadjointRepresentation_apply
    (lieInvariant_of_isInvariantForm_adjointRepresentation hB) hsep
      hX).exists_finite_cwComplex_homotopyEquiv
  exact ⟨W, _, ‹_›, ‹_›, hfin, he, fun m ↦ (hcell m).map fun e ↦
    e.trans (hD.criticalPointsManifoldMorseIndexEquivQuotientStabilizer hT hB hsep hF ht μ hX m)⟩

/-- **The integral homology of a coadjoint orbit is free on the Weyl cosets** (Bott). In a
root-plane decomposition `𝔤 = t + Σ F_i` with planes of dimension two over the image `t` of the Lie
algebra of a maximal torus `T` of a compact Lie group, for an invariant form `B` with trivial left
radical, `μ ∈ 𝔱` and `X ∈ t` at which no root vanishes, the integral homology `H_m(O_μ; ℤ)` of the
coadjoint orbit of `B (e μ)` is the free abelian group on the cosets `w W_μ` of the stabilizer
`W_μ` of `μ` in the Weyl group with `2 #{i | α_i(w μ) α_i(X) > 0} = m`. -/
theorem
    nonempty_singularHomology_int_linearEquiv_finsupp_quotient_stabilizer_coadjointRepresentation
    (hD : IsRootPlaneDecomposition B t α F J) (hT : IsMaximalTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) {X : t} (hX : ∀ i, α i X ≠ 0)
    (m : ℕ) :
    Nonempty (((singularHomologyFunctor (ModuleCat.{u} ℤ) m).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
          (TopCat.of (G ⧸ (coadjointRepresentation ℝ I G).stabilizer
            (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
              BoundarylessManifold.isInteriorPoint μ)))) ≃ₗ[ℤ]
      (↥(QuotientGroup.mk '' {w : T.normalizerQuotient |
        2 * #{i | 0 < α i (weylOrbitPoint ht μ w) * α i X} = m} :
          Set (T.normalizerQuotient ⧸ (T.weylAdjointRepresentation (I := I)).stabilizer μ)) →₀
        ℤ)) := by
  obtain ⟨e⟩ := (hD.isMorse_orbitMap_coadjointRepresentation_apply
    (lieInvariant_of_isInvariantForm_adjointRepresentation hB) hsep hX)
    |>.nonempty_singularHomology_int_linearEquiv_finsupp_of_forall_ne_add_one
      (forall_manifoldMorseIndex_ne_add_one_of_even fun _ ↦
        Module.Dual.even_manifoldMorseIndex_orbitMap_coadjointRepresentation_apply _) m
  exact ⟨e ≪≫ₗ Finsupp.domLCongr
    (hD.criticalPointsManifoldMorseIndexEquivQuotientStabilizer hT hB hsep hF ht μ hX m)⟩

/-- **The integral cohomology of a coadjoint orbit is a product over the Weyl cosets** (Bott). In a
root-plane decomposition `𝔤 = t + Σ F_i` with planes of dimension two over the image `t` of the Lie
algebra of a maximal torus `T` of a compact Lie group, for an invariant form `B` with trivial left
radical, `μ ∈ 𝔱` and `X ∈ t` at which no root vanishes, the cohomology `H^m(O_μ; A)` of the
coadjoint orbit of `B (e μ)` with coefficients in an abelian group `A` is the group of functions to
`A` on the cosets `w W_μ` of the stabilizer `W_μ` of `μ` in the Weyl group with
`2 #{i | α_i(w μ) α_i(X) > 0} = m`. -/
theorem
    nonempty_singularCohomology_int_linearEquiv_pi_quotient_stabilizer_coadjointRepresentation
    (hD : IsRootPlaneDecomposition B t α F J) (hT : IsMaximalTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) {X : t} (hX : ∀ i, α i X ≠ 0)
    (A : Type u) [AddCommGroup A] (m : ℕ) :
    Nonempty ((TopCat.of (G ⧸ (coadjointRepresentation ℝ I G).stabilizer
        (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint μ)))).singularCohomology
          (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ (ModuleCat.of ℤ A) m ≃ₗ[ℤ]
      (↥(QuotientGroup.mk '' {w : T.normalizerQuotient |
        2 * #{i | 0 < α i (weylOrbitPoint ht μ w) * α i X} = m} :
          Set (T.normalizerQuotient ⧸ (T.weylAdjointRepresentation (I := I)).stabilizer μ)) →
        A)) := by
  obtain ⟨e⟩ := (hD.isMorse_orbitMap_coadjointRepresentation_apply
    (lieInvariant_of_isInvariantForm_adjointRepresentation hB) hsep hX)
    |>.nonempty_singularCohomology_int_linearEquiv_pi_of_forall_ne_add_one
      (forall_manifoldMorseIndex_ne_add_one_of_even fun _ ↦
        Module.Dual.even_manifoldMorseIndex_orbitMap_coadjointRepresentation_apply _) A m
  exact ⟨e ≪≫ₗ LinearEquiv.funCongrLeft ℤ A
    (hD.criticalPointsManifoldMorseIndexEquivQuotientStabilizer hT hB hsep hF ht μ hX m).symm⟩

/-- The sets `S_m` of cosets `w W_μ` with `2 n(w) = m` partition `W / W_μ`. -/
private def sigmaImageMkEquiv
    (hD : IsRootPlaneDecomposition B t α F J) (hT : IsMaximalTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) {X : t} (hX : ∀ i, α i X ≠ 0) :
    (Σ m, ↥(QuotientGroup.mk '' {w : T.normalizerQuotient |
        2 * #{i | 0 < α i (weylOrbitPoint ht μ w) * α i X} = m} :
          Set (T.normalizerQuotient ⧸ (T.weylAdjointRepresentation (I := I)).stabilizer μ))) ≃
      T.normalizerQuotient ⧸ (T.weylAdjointRepresentation (I := I)).stabilizer μ :=
  (Equiv.sigmaCongrRight fun m ↦ Equiv.subtypeEquivRight
    (hD.mem_image_mk_iff_manifoldMorseIndex_weylQuotientEquivCriticalPoints hT hB hsep hF ht μ hX
      m)).trans (Equiv.sigmaFiberEquiv _)

end TauCeti.IsRootPlaneDecomposition

namespace TauCeti.Lie

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G]
  {T : Subgroup G} [IsMulCommutative T] {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}

/-- **The CW model of a coadjoint orbit** (Bott). Let `T` be a maximal torus of a compact Lie group
`G`, with Weyl group `W`, and let `B` be an `Ad`-invariant inner product on `𝔤`. For `μ` in the Lie
algebra `𝔱` of `T`, the coadjoint orbit of `B (e μ)` is homotopy equivalent to a finite CW complex
whose cells are in bijection with `W / W_μ`, for the stabilizer `W_μ` of `μ` in `W`, and which has
no cells of odd dimension. -/
theorem exists_finite_cwComplex_homotopyEquiv_quotient_stabilizer_coadjointRepresentation
    (hT : IsMaximalTorus T) (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hBs : B.IsSymm) (hpos : ∀ a, a ≠ 0 → 0 < B a a)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) :
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CWComplex (univ : Set W)),
      RelCWComplex.Finite (univ : Set W) ∧
      Nonempty (W ≃ₕ G ⧸ (coadjointRepresentation ℝ I G).stabilizer
        (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint μ))) ∧
      Nonempty ((Σ m, cell (univ : Set W) m) ≃
        T.normalizerQuotient ⧸ (T.weylAdjointRepresentation (I := I)).stabilizer μ) ∧
      ∀ m, Odd m → IsEmpty (cell (univ : Set W) m) := by
  -- The root planes of `t`, and an element `X ∈ t` at which no root vanishes.
  obtain ⟨r, α, F, J, hD, hF, X, hX⟩ := hT.exists_isRootPlaneDecomposition hBs hpos
    (lieInvariant_of_isInvariantForm_adjointRepresentation hB) rfl
  have hsep : B.SeparatingLeft :=
    LinearMap.BilinForm.separatingLeft_of_anisotropic fun a ha ↦ by_contra fun h ↦ (hpos a h).ne' ha
  obtain ⟨W, _, _, _, hfin, he, hcell⟩ :=
    hD.exists_finite_cwComplex_homotopyEquiv_quotient_stabilizer_coadjointRepresentation hT hB hsep
      hF rfl μ hX
  let c := fun m ↦ (hcell m).some
  refine ⟨W, _, ‹_›, ‹_›, hfin, he,
    ⟨(Equiv.sigmaCongrRight c).trans (hD.sigmaImageMkEquiv hT hB hsep hF rfl μ hX)⟩,
    fun m hm ↦ ⟨fun j ↦ ?_⟩⟩
  -- An `m`-cell gives a Weyl group element `w` with `2 n(w) = m`, so `m` is even.
  obtain ⟨w, hw : 2 * _ = m, -⟩ := (c m j).property
  exact Nat.not_even_iff_odd.mpr hm (hw ▸ even_two_mul _)

end TauCeti.Lie
