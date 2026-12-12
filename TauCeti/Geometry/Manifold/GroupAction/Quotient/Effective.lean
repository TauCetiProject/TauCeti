/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.NormalQuotient
public import TauCeti.Geometry.Manifold.GroupAction.Quotient
public import TauCeti.Topology.Algebra.GroupAction.Effective
import TauCeti.Geometry.Manifold.GroupAction.Quotient.Submersion
import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# Orbit manifolds of proper actions with a single stabilizer

Let a finite-dimensional real Lie group `G` act smoothly and properly on a finite-dimensional
boundaryless manifold `M`, and suppose that every point of `M` has the same stabilizer. That
stabilizer is then the kernel `K` of the action
(`TauCeti.stabilizer_eq_ker_toPermHom_of_forall_stabilizer_eq`), a closed normal subgroup of `G`
(`TauCeti.isClosed_ker_toPermHom`). The action is not free unless `K` is trivial, but the orbit
space `M ⧸ G` is still a smooth manifold, of dimension `dim M - dim G + dim K`, and the orbit
projection `π : M → M ⧸ G` is a smooth submersion whose vertical tangent space at `x` is the orbit
tangent space `𝔤 · x`.

The proof passes to the faithful quotient. The quotient Lie group `G ⧸ K`
(`Subgroup.lieGroup_quotientOfIsClosed`) acts smoothly on `M` by `[g] • x = g • x`
(`TauCeti.contMDiffSMul_quotientKerToPermHom`), properly
(`TauCeti.instProperSMulQuotientKerToPermHom`) and, exactly because every stabilizer of `G` is
`K`, freely (`TauCeti.isCancelSMul_quotientKerToPermHom_iff`). It has the same orbits as `G`
(`TauCeti.effectiveOrbitHomeomorph`), so the quotient manifold theorem for `G ⧸ K`
(`ProperSMul.orbitRelQuotientChartedSpace`) charts `M ⧸ G`
(`ProperSMul.orbitRelQuotientChartedSpaceOfStabilizerEq`). The orbit tangent spaces of `G` and of
`G ⧸ K` agree (`TauCeti.orbitTangent_fundamental_quotientKerToPermHom`): the fundamental vector
field of `ξ ∈ Lie(G)` is that of its image in `Lie(G ⧸ K)`, and the projection of Lie algebras is
onto.

This is the situation of the orbit-type pieces of a proper action. In the theory of singular
symplectic reduction of Lerman–Sjamaar and Bates–Lerman, the points of a moment level with
stabilizer exactly `K` form a manifold on which the normalizer `N(K)` acts with every stabilizer
equal to `K`, and the stratum of type `K` of the singular reduced space is the orbit space of that
action. The orbit projection supplied here is the submersion with vertical directions the orbit
directions that the descent of the restricted symplectic form to the stratum takes as input.

## Main definitions

* `ProperSMul.orbitRelQuotientChartedSpaceOfStabilizerEq`: the charts of `M ⧸ G`, modelled on
  `ℝ^(dim M - dim (G ⧸ K))`.

## Main results

* `ProperSMul.isManifold_orbitRelQuotientOfStabilizerEq`: the orbit space is a smooth manifold.
* `ProperSMul.isSubmersion_orbitRelQuotientMkOfStabilizerEq`: the orbit projection is a smooth
  submersion.
* `ProperSMul.ker_mfderiv_orbitRelQuotientMkOfStabilizerEq`: its vertical tangent vectors at `x`
  are the orbit directions `𝔤 · x`.
* `ProperSMul.finrank_quotientModelSpace_add_finrank_eq_add_of_stabilizer_eq`: for nonempty `M`,
  `dim (M ⧸ G) + dim G = dim M + dim K`.

## References

* J. J. Duistermaat and J. A. C. Kolk, *Lie Groups*, Springer, 2000, Chapter 2 (orbit types of
  proper actions and the manifolds of orbits of a single type).
* E. Lerman and R. Sjamaar, *Stratified symplectic spaces and reduction*, Ann. of Math. (2) 134
  (1991), 375–422, Section 2.
-/

public section

noncomputable section

open Function Manifold Module TauCeti _root_.MulAction
open scoped ContDiff Manifold

namespace ProperSMul

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]

/-! ### The faithful quotient group -/

omit [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ E'] [I'.Boundaryless]
  [IsManifold I' ∞ M] [ContMDiffSMul I I' ∞ G M] in
variable (I G M) in
include I in
/-- The kernel of a proper action of a Lie group is closed: the action is Hausdorff, so the kernel
is an intersection of closed stabilizers. -/
private theorem isClosed_ker_toPermHom [ProperSMul G M] :
    IsClosed ((toPermHom G M).ker : Set G) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  exact TauCeti.isClosed_ker_toPermHom G M fun x ↦ continuous_id.smul continuous_const

variable [ProperSMul G M]

omit [FiniteDimensional ℝ E'] [I'.Boundaryless] [IsManifold I' ∞ M] in
/-- The hypotheses of the quotient manifold theorem for the faithful quotient `G ⧸ K` acting on
`M`, when every stabilizer is the kernel `K`. -/
private theorem quotient_hypotheses (hst : ∀ x : M, stabilizer G x = (toPermHom G M).ker) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I (isClosed_ker_toPermHom I G M)
    LieGroup 𝓘(ℝ, Subgroup.QuotientModelSpace I (toPermHom G M).ker) ∞
        (G ⧸ (toPermHom G M).ker) ∧
      ContMDiffSMul 𝓘(ℝ, Subgroup.QuotientModelSpace I (toPermHom G M).ker) I' ∞
        (G ⧸ (toPermHom G M).ker) M ∧
      ProperSMul (G ⧸ (toPermHom G M).ker) M ∧ IsCancelSMul (G ⧸ (toPermHom G M).ker) M :=
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  ⟨Subgroup.lieGroup_quotientOfIsClosed (I := I) _,
    contMDiffSMul_quotientKerToPermHom (I := I) (I' := I') _, inferInstance,
    isCancelSMul_quotientKerToPermHom_iff.2 hst⟩

omit [TopologicalSpace G] [TopologicalSpace M] [IsManifold I' ∞ M] [ContMDiffSMul I I' ∞ G M]
  [ProperSMul G M] in
/-- The orbits of `G` are those of its faithful quotient. -/
private theorem quotientMk_eq_quotientMk_iff (y y' : M) :
    Quotient.mk (orbitRel G M) y = Quotient.mk (orbitRel G M) y' ↔
      ∃ g : G ⧸ (toPermHom G M).ker, g • y = y' := by
  rw [Quotient.eq, orbitRel_apply, mem_orbit_iff, QuotientGroup.mk_surjective.exists]
  simp only [quotientKerToPermHom_mk_smul]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩,
    fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩⟩

/-! ### The orbit manifold -/

variable (I I' M) in
/-- **The charts of the orbit space of an action with a single stabilizer.** If every point of `M`
has stabilizer the kernel `K` of the action, the faithful quotient `G ⧸ K` acts freely, properly
and smoothly with the same orbits as `G`. These are the charts of the quotient manifold theorem
for that action (`ProperSMul.orbitRelQuotientChartedSpace`), carried to `M ⧸ G` along the
identification of the two orbit spaces (`TauCeti.effectiveOrbitHomeomorph`). They are modelled on
`ℝ^(dim M - dim (G ⧸ K))`. -/
@[instance_reducible]
def orbitRelQuotientChartedSpaceOfStabilizerEq
    (hst : ∀ x : M, stabilizer G x = (toPermHom G M).ker) :
    ChartedSpace (QuotientModelSpace (Subgroup.QuotientModelSpace I (toPermHom G M).ker) E')
      (orbitRel.Quotient G M) :=
  letI := Subgroup.quotientChartedSpaceOfIsClosed I (isClosed_ker_toPermHom I G M)
  haveI := (quotient_hypotheses (I := I) (I' := I') hst).1
  haveI := (quotient_hypotheses (I := I) (I' := I') hst).2.1
  haveI := (quotient_hypotheses (I := I) (I' := I') hst).2.2.1
  haveI := (quotient_hypotheses (I := I) (I' := I') hst).2.2.2
  letI := orbitRelQuotientChartedSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I (toPermHom G M).ker)
    (G ⧸ (toPermHom G M).ker) I' M
  (effectiveOrbitHomeomorph G M).pullbackChartedSpace

variable (hst : ∀ x : M, stabilizer G x = (toPermHom G M).ker)

/-- **The orbit space of an action with a single stabilizer is a smooth manifold**, for the charts
`ProperSMul.orbitRelQuotientChartedSpaceOfStabilizerEq`. -/
theorem isManifold_orbitRelQuotientOfStabilizerEq :
    letI := orbitRelQuotientChartedSpaceOfStabilizerEq I I' M hst
    IsManifold 𝓘(ℝ, QuotientModelSpace (Subgroup.QuotientModelSpace I (toPermHom G M).ker) E') ∞
      (orbitRel.Quotient G M) := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I (isClosed_ker_toPermHom I G M)
  obtain ⟨_, _, _, _⟩ := quotient_hypotheses (I := I) (I' := I') hst
  let _ := orbitRelQuotientChartedSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I (toPermHom G M).ker)
    (G ⧸ (toPermHom G M).ker) I' M
  exact (effectiveOrbitHomeomorph G M).pullback_isManifold _ _

/-- **The orbit projection of an action with a single stabilizer is a smooth submersion**, for
the charts `ProperSMul.orbitRelQuotientChartedSpaceOfStabilizerEq`: it is the orbit projection of
the free action of `G ⧸ K` followed by a diffeomorphism. -/
theorem isSubmersion_orbitRelQuotientMkOfStabilizerEq :
    letI := orbitRelQuotientChartedSpaceOfStabilizerEq I I' M hst
    IsSubmersion I'
      𝓘(ℝ, QuotientModelSpace (Subgroup.QuotientModelSpace I (toPermHom G M).ker) E') ∞
      (Quotient.mk (orbitRel G M)) := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I (isClosed_ker_toPermHom I G M)
  obtain ⟨_, _, _, _⟩ := quotient_hypotheses (I := I) (I' := I') hst
  let _ := orbitRelQuotientChartedSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I (toPermHom G M).ker)
    (G ⧸ (toPermHom G M).ker) I' M
  let _ := orbitRelQuotientChartedSpaceOfStabilizerEq I I' M hst
  have := isManifold_orbitRelQuotientOfStabilizerEq (I := I) (I' := I') hst
  -- The orbit projection of `G` is that of `G ⧸ K` followed by the identification of orbit spaces.
  have h : Quotient.mk (orbitRel G M) =
      ((effectiveOrbitHomeomorph G M).pullbackDiffeomorph
          𝓘(ℝ, QuotientModelSpace (Subgroup.QuotientModelSpace I (toPermHom G M).ker) E') ∞).symm ∘
        Quotient.mk (orbitRel (G ⧸ (toPermHom G M).ker) M) := by
    funext y
    simp
  rw [h]
  exact (isSubmersion_quotientMk (I := 𝓘(ℝ, Subgroup.QuotientModelSpace I (toPermHom G M).ker))
    (G := G ⧸ (toPermHom G M).ker) (I' := I') (M := M)).diffeomorph_comp _ ENat.LEInfty.out

/-- **The vertical tangent vectors of the orbit projection are the orbit directions.** For an
action with a single stabilizer, the kernel of the differential at `x` of the projection
`M → M ⧸ G` is the orbit tangent space `𝔤 · x`. -/
theorem ker_mfderiv_orbitRelQuotientMkOfStabilizerEq (x : M) :
    letI := orbitRelQuotientChartedSpaceOfStabilizerEq I I' M hst
    (mfderiv I' 𝓘(ℝ, QuotientModelSpace (Subgroup.QuotientModelSpace I (toPermHom G M).ker) E')
        (Quotient.mk (orbitRel G M)) x).ker =
      (InfinitesimalAction.fundamental I G I' M).orbitTangent x := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I (isClosed_ker_toPermHom I G M)
  obtain ⟨_, _, _, _⟩ := quotient_hypotheses (I := I) (I' := I') hst
  let _ := orbitRelQuotientChartedSpaceOfStabilizerEq I I' M hst
  rw [← orbitTangent_fundamental_quotientKerToPermHom (I := I) (I' := I')
    (isClosed_ker_toPermHom I G M) x]
  exact ker_mfderiv_eq_orbitTangent_of_isSubmersion
    𝓘(ℝ, Subgroup.QuotientModelSpace I (toPermHom G M).ker)
    (isSubmersion_orbitRelQuotientMkOfStabilizerEq (I := I) (I' := I') hst)
    quotientMk_eq_quotientMk_iff x

variable (I') in
include I' hst in
/-- **Dimension of the orbit manifold.** For an action with a single stabilizer on a nonempty
manifold, `dim (M ⧸ G) + dim G = dim M + dim K` for the kernel `K` of the action. -/
theorem finrank_quotientModelSpace_add_finrank_eq_add_of_stabilizer_eq [Nonempty M] :
    finrank ℝ (QuotientModelSpace (Subgroup.QuotientModelSpace I (toPermHom G M).ker) E') +
        finrank ℝ E =
      letI : T2Space G := I.t2Space_of_lieGroup ∞
      finrank ℝ E' +
        finrank ℝ (Lie.lieSubalgebraOfSubgroup (I := I) (toPermHom G M).ker).toSubmodule := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I (isClosed_ker_toPermHom I G M)
  obtain ⟨_, _, _, _⟩ := quotient_hypotheses (I := I) (I' := I') hst
  let _ := orbitRelQuotientChartedSpaceOfStabilizerEq I I' M hst
  have h := finrank_eq_add_of_isSubmersion
    (I := 𝓘(ℝ, Subgroup.QuotientModelSpace I (toPermHom G M).ker))
    (isSubmersion_orbitRelQuotientMkOfStabilizerEq (I := I) (I' := I') hst)
    quotientMk_eq_quotientMk_iff
  have hK := Subgroup.finrank_quotientModelSpace_add_finrank_lieSubalgebraOfSubgroup I
    (K := (toPermHom G M).ker) (isClosed_ker_toPermHom I G M)
  omega

end ProperSMul
