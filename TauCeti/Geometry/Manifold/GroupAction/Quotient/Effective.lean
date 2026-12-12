/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Quotient
public import TauCeti.Topology.Algebra.GroupAction.Effective
import TauCeti.Geometry.Lie.Subgroup.NormalQuotient
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.Submersion.LocalDiffeomorph

/-!
# Orbit manifolds of proper actions whose stabilizers are the kernel

The quotient manifold theorem (`ProperSMul.instIsManifoldOrbitRelQuotient`) asks for a free action.
This file treats the next simplest case: a smooth proper action of a Lie group `G` on a
boundaryless manifold `M` in which every point has the same stabilizer, necessarily the kernel `K`
of the action. Equivalently every stabilizer `G_x` is contained in `K`, as the kernel is contained
in every stabilizer. Such actions arise when a group acts on the points of a fixed orbit type: in
singular symplectic reduction the normalizer `N(K)` of a compact subgroup `K` acts on the points
with stabilizer exactly `K`.

The faithful quotient `G ⧸ K` is then a Lie group (`K` is closed), acting smoothly
(`TauCeti.contMDiffSMul_quotientKerToPermHom`), properly
(`TauCeti.instProperSMulQuotientKerToPermHom`) and freely
(`TauCeti.isCancelSMul_quotientKerToPermHom_iff`) on `M`, with the same orbits as `G`
(`TauCeti.effectiveOrbitHomeomorph`). The orbit space `M ⧸ G` therefore carries the charts of the
quotient manifold theorem for `G ⧸ K`, transported along that homeomorphism
(`ProperSMul.effectiveOrbitRelQuotientChartedSpace`). For these charts:

* `M ⧸ G` is a smooth manifold of dimension `dim M - (dim G - dim K)`
  (`ProperSMul.isManifold_effectiveOrbitRelQuotient`);
* the orbit projection `M → M ⧸ G` is a smooth submersion
  (`ProperSMul.isSubmersion_quotientMk_effectiveOrbitRelQuotient`);
* the kernel of its differential at `x` is the orbit tangent space `𝔤 · x` of `G`
  (`ProperSMul.ker_mfderiv_quotientMk_effectiveOrbitRelQuotient`).

The last point rests on a general fact about actions through a homomorphism `φ : G →* Q` whose
differential at the identity is surjective: `G` and `Q` have the same orbit tangent spaces
(`MonoidHom.orbitTangent_fundamental_eq_of_surjective`).

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Theorem 21.10
  (the quotient manifold theorem) and Theorem 21.26 (quotients of Lie groups by closed normal
  subgroups).
* J.-P. Ortega, T. S. Ratiu, *Momentum Maps and Hamiltonian Reduction*, Progress in Mathematics
  222, Birkhäuser, 2004, Proposition 2.4.7 (the normalizer `N(K) / K` acts freely on the points of
  isotropy type `K`).
-/

public section

noncomputable section

open Function Manifold MulAction TauCeti
open scoped ContDiff Manifold

/-! ### Orbit directions of an action through a homomorphism -/

namespace MonoidHom

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I (minSmoothness ℝ 3) G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {HQ : Type*} [TopologicalSpace HQ] {J : ModelWithCorners ℝ F HQ}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace HQ Q] [Group Q] [LieGroup J (minSmoothness ℝ 3) Q]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] [MulAction Q M] [ContMDiffSMul J I' ∞ Q M]

/-- **Orbit directions along a homomorphism with surjective differential.** Let `G` act on `M`
through a homomorphism `φ : G →* Q`, `g • x = φ g • x`, differentiable at the identity and with
surjective differential `dφ : Lie(G) → Lie(Q)`. Then `G` and `Q` have the same orbit tangent space
at every point: the fundamental vector field of `ξ ∈ Lie(G)` is that of `dφ ξ`. -/
theorem orbitTangent_fundamental_eq_of_surjective (φ : G →* Q) (hφ : MDifferentiableAt I J φ 1)
    (hsmul : ∀ (g : G) (x : M), g • x = φ g • x) (hsurj : Surjective (φ.groupLieAlgebraMap I J))
    (x : M) :
    (InfinitesimalAction.fundamental I G I' M).orbitTangent x =
      (InfinitesimalAction.fundamental J Q I' M).orbitTangent x := by
  have hfun (ξ : GroupLieAlgebra I G) :
      InfinitesimalAction.fundamental I G I' M ξ x =
        InfinitesimalAction.fundamental J Q I' M (φ.groupLieAlgebraMap I J ξ) x := by
    rw [InfinitesimalAction.fundamental_apply, InfinitesimalAction.fundamental_apply,
      φ.fundamentalVectorField_groupLieAlgebraMap hφ hsmul]
  ext v
  simp only [InfinitesimalAction.mem_orbitTangent_iff]
  constructor
  · rintro ⟨ξ, rfl⟩
    exact ⟨_, (hfun ξ).symm⟩
  · rintro ⟨η, rfl⟩
    obtain ⟨ξ, rfl⟩ := hsurj η
    exact ⟨ξ, hfun ξ⟩

end MonoidHom

/-! ### Freeness of the faithful quotient -/

namespace TauCeti

/-- **The faithful quotient acts freely exactly when every stabilizer is contained in the
kernel**, that is, when all points have the same stabilizer, the kernel `K` of the action: the
stabilizer of `x` in `G ⧸ K` is the image of the stabilizer of `x` in `G`. -/
theorem isCancelSMul_quotientKerToPermHom_iff (G X : Type*) [Group G] [MulAction G X] :
    IsCancelSMul (G ⧸ (toPermHom G X).ker) X ↔ ∀ x : X, stabilizer G x ≤ (toPermHom G X).ker := by
  simp only [isCancelSMul_iff_stabilizer_eq_bot, Subgroup.eq_bot_iff_forall]
  refine forall_congr' fun x ↦ ⟨fun h g hg ↦ ?_, fun h q hq ↦ ?_⟩
  · refine (QuotientGroup.eq_one_iff g).1 (h _ ?_)
    rwa [mem_stabilizer_iff, quotientKerToPermHom_mk_smul]
  · induction q using QuotientGroup.induction_on with | H g =>
    rw [mem_stabilizer_iff, quotientKerToPermHom_mk_smul] at hq
    exact (QuotientGroup.eq_one_iff g).2 (h hq)

end TauCeti

/-! ### The orbit manifold -/

namespace ProperSMul

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] [ProperSMul G M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
variable (I) in
include I in
/-- The kernel of a proper action of a Lie group is closed, since `M` is Hausdorff. -/
private theorem isClosed_ker_toPermHom' : IsClosed ((toPermHom G M).ker : Set G) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  exact isClosed_ker_toPermHom G M fun x ↦ continuous_id.smul continuous_const

omit [FiniteDimensional ℝ E'] [I'.Boundaryless] [IsManifold I' ∞ M] in
/-- The hypotheses of the quotient manifold theorem for the faithful quotient `G ⧸ K`, other than
properness, which is an instance (`TauCeti.instProperSMulQuotientKerToPermHom`). -/
private theorem effective_hypotheses (hstab : ∀ x : M, stabilizer G x ≤ (toPermHom G M).ker) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I (isClosed_ker_toPermHom' I (G := G) (M := M))
    LieGroup 𝓘(ℝ, Subgroup.QuotientModelSpace I (toPermHom G M).ker) ∞
        (G ⧸ (toPermHom G M).ker) ∧
      ContMDiffSMul 𝓘(ℝ, Subgroup.QuotientModelSpace I (toPermHom G M).ker) I' ∞
        (G ⧸ (toPermHom G M).ker) M ∧
      IsCancelSMul (G ⧸ (toPermHom G M).ker) M :=
  ⟨Subgroup.lieGroup_quotientOfIsClosed (I := I) _, contMDiffSMul_quotientKerToPermHom _,
    (isCancelSMul_quotientKerToPermHom_iff G M).2 hstab⟩

variable (I G I' M) in
/-- **The charts of the orbit manifold of an action whose stabilizers are the kernel.** If every
stabilizer of the proper smooth action of `G` on `M` is contained in its kernel `K`, the faithful
quotient `G ⧸ K` acts freely and properly with the same orbits, and the slice charts of
`ProperSMul.orbitRelQuotientChartedSpace` for `G ⧸ K` are carried to `M ⧸ G` along
`TauCeti.effectiveOrbitHomeomorph`. -/
@[instance_reducible]
def effectiveOrbitRelQuotientChartedSpace
    (hstab : ∀ x : M, stabilizer G x ≤ (toPermHom G M).ker) :
    ChartedSpace (QuotientModelSpace (Subgroup.QuotientModelSpace I (toPermHom G M).ker) E')
      (orbitRel.Quotient G M) :=
  letI := Subgroup.quotientChartedSpaceOfIsClosed I (isClosed_ker_toPermHom' I (G := G) (M := M))
  haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  haveI := (effective_hypotheses (I := I) (I' := I') hstab).1
  haveI := (effective_hypotheses (I := I) (I' := I') hstab).2.1
  haveI := (effective_hypotheses (I := I) (I' := I') hstab).2.2
  letI := orbitRelQuotientChartedSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I (toPermHom G M).ker)
    (G ⧸ (toPermHom G M).ker) I' M
  (effectiveOrbitHomeomorph G M).pullbackChartedSpace

variable (hstab : ∀ x : M, stabilizer G x ≤ (toPermHom G M).ker)

/-- The orbit space of `G` and that of its faithful quotient, identified as manifolds. -/
private def effectiveOrbitDiffeomorph :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I (isClosed_ker_toPermHom' I (G := G) (M := M))
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    haveI := (effective_hypotheses (I := I) (I' := I') hstab).1
    haveI := (effective_hypotheses (I := I) (I' := I') hstab).2.1
    haveI := (effective_hypotheses (I := I) (I' := I') hstab).2.2
    letI := orbitRelQuotientChartedSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I (toPermHom G M).ker)
      (G ⧸ (toPermHom G M).ker) I' M
    letI := effectiveOrbitRelQuotientChartedSpace I G I' M hstab
    orbitRel.Quotient G M ≃ₘ⟮𝓘(ℝ, QuotientModelSpace
        (Subgroup.QuotientModelSpace I (toPermHom G M).ker) E'),
      𝓘(ℝ, QuotientModelSpace (Subgroup.QuotientModelSpace I (toPermHom G M).ker) E')⟯
      orbitRel.Quotient (G ⧸ (toPermHom G M).ker) M :=
  letI := Subgroup.quotientChartedSpaceOfIsClosed I (isClosed_ker_toPermHom' I (G := G) (M := M))
  haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  haveI := (effective_hypotheses (I := I) (I' := I') hstab).1
  haveI := (effective_hypotheses (I := I) (I' := I') hstab).2.1
  haveI := (effective_hypotheses (I := I) (I' := I') hstab).2.2
  letI := orbitRelQuotientChartedSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I (toPermHom G M).ker)
    (G ⧸ (toPermHom G M).ker) I' M
  (effectiveOrbitHomeomorph G M).pullbackDiffeomorph _ _

/-- **The orbit space of an action whose stabilizers are the kernel is a smooth manifold**, for the
charts `ProperSMul.effectiveOrbitRelQuotientChartedSpace`. -/
theorem isManifold_effectiveOrbitRelQuotient :
    letI := effectiveOrbitRelQuotientChartedSpace I G I' M hstab
    IsManifold 𝓘(ℝ, QuotientModelSpace (Subgroup.QuotientModelSpace I (toPermHom G M).ker) E') ∞
      (orbitRel.Quotient G M) :=
  letI := Subgroup.quotientChartedSpaceOfIsClosed I (isClosed_ker_toPermHom' I (G := G) (M := M))
  haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  haveI := (effective_hypotheses (I := I) (I' := I') hstab).1
  haveI := (effective_hypotheses (I := I) (I' := I') hstab).2.1
  haveI := (effective_hypotheses (I := I) (I' := I') hstab).2.2
  letI := orbitRelQuotientChartedSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I (toPermHom G M).ker)
    (G ⧸ (toPermHom G M).ker) I' M
  (effectiveOrbitHomeomorph G M).pullback_isManifold _ _

/-- **The orbit projection is a smooth submersion** onto the orbit manifold
`ProperSMul.effectiveOrbitRelQuotientChartedSpace` of an action whose stabilizers are the kernel:
it is the orbit projection of the faithful quotient followed by a diffeomorphism. -/
theorem isSubmersion_quotientMk_effectiveOrbitRelQuotient :
    letI := effectiveOrbitRelQuotientChartedSpace I G I' M hstab
    IsSubmersion I'
      𝓘(ℝ, QuotientModelSpace (Subgroup.QuotientModelSpace I (toPermHom G M).ker) E') ∞
      (Quotient.mk (orbitRel G M)) := by
  let := Subgroup.quotientChartedSpaceOfIsClosed I (isClosed_ker_toPermHom' I (G := G) (M := M))
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨_, _, _⟩ := effective_hypotheses (I := I) (I' := I') hstab
  let := orbitRelQuotientChartedSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I (toPermHom G M).ker)
    (G ⧸ (toPermHom G M).ker) I' M
  let := effectiveOrbitRelQuotientChartedSpace I G I' M hstab
  have := isManifold_effectiveOrbitRelQuotient (I := I) (I' := I') hstab
  -- `[x] = e⁻¹ [x]` for the identification `e` of the two orbit manifolds.
  have hmk : Quotient.mk (orbitRel G M) =
      (effectiveOrbitDiffeomorph (I := I) (I' := I') hstab).symm ∘
        Quotient.mk (orbitRel (G ⧸ (toPermHom G M).ker) M) := by
    funext x
    rw [comp_apply, effectiveOrbitDiffeomorph, Homeomorph.coe_pullbackDiffeomorph_symm,
      effectiveOrbitHomeomorph_symm_mk]
  rw [hmk]
  exact (effectiveOrbitDiffeomorph hstab).symm.isLocalDiffeomorph.comp_isSubmersion
    isSubmersion_quotientMk

/-- **The vertical tangent space of the orbit projection is the orbit tangent space.** For an
action whose stabilizers are the kernel, the kernel of the differential at `x` of the projection
onto the orbit manifold `ProperSMul.effectiveOrbitRelQuotientChartedSpace` is `𝔤 · x`. -/
theorem ker_mfderiv_quotientMk_effectiveOrbitRelQuotient (x : M) :
    letI := effectiveOrbitRelQuotientChartedSpace I G I' M hstab
    (mfderiv I' 𝓘(ℝ, QuotientModelSpace (Subgroup.QuotientModelSpace I (toPermHom G M).ker) E')
      (Quotient.mk (orbitRel G M)) x).ker =
      (InfinitesimalAction.fundamental I G I' M).orbitTangent x := by
  have hK := isClosed_ker_toPermHom' I (G := G) (M := M)
  let := Subgroup.quotientChartedSpaceOfIsClosed I hK
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨_, _, _⟩ := effective_hypotheses (I := I) (I' := I') hstab
  let := orbitRelQuotientChartedSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I (toPermHom G M).ker)
    (G ⧸ (toPermHom G M).ker) I' M
  let := effectiveOrbitRelQuotientChartedSpace I G I' M hstab
  have := isManifold_effectiveOrbitRelQuotient (I := I) (I' := I') hstab
  have hmk : Quotient.mk (orbitRel G M) =
      (effectiveOrbitDiffeomorph (I := I) (I' := I') hstab).symm ∘
        Quotient.mk (orbitRel (G ⧸ (toPermHom G M).ker) M) := by
    funext x
    rw [comp_apply, effectiveOrbitDiffeomorph, Homeomorph.coe_pullbackDiffeomorph_symm,
      effectiveOrbitHomeomorph_symm_mk]
  rw [hmk, ((effectiveOrbitDiffeomorph hstab).symm.isLocalDiffeomorph _).ker_mfderiv_comp
      (by simp) ((isSubmersion_quotientMk (I := 𝓘(ℝ, Subgroup.QuotientModelSpace I
        (toPermHom G M).ker))).contMDiff.mdifferentiableAt (by simp)),
    ker_mfderiv_quotientMk]
  -- `G` acts through the projection `G → G ⧸ K`, whose differential at `1` is onto.
  exact ((QuotientGroup.mk' (toPermHom G M).ker).orbitTangent_fundamental_eq_of_surjective
    ((Subgroup.isSubmersion_quotientMk (I := I) hK).contMDiff.mdifferentiableAt (by simp))
    (fun _ _ ↦ (rfl)) (Subgroup.surjective_groupLieAlgebraMap_mk' hK) x).symm

end ProperSMul
