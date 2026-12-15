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
(`TauCeti.isCancelSMul_quotientKerToPermHom_iff`) on `M`, so its orbit space carries the charts of
the quotient manifold theorem (`ProperSMul.faithfulOrbitRelQuotientChartedSpace`): it is a
manifold (`ProperSMul.isManifold_faithfulOrbitRelQuotient`), onto which the orbit projection is a
submersion (`ProperSMul.isSubmersion_quotientMk_faithfulOrbitRelQuotient`) whose differential has
kernel `𝔤 · x` (`ProperSMul.ker_mfderiv_quotientMk_faithfulOrbitRelQuotient`). It has the same
orbits as `G` (`TauCeti.effectiveOrbitHomeomorph`), and the orbit space `M ⧸ G` carries those
charts transported along that homeomorphism (`ProperSMul.effectiveOrbitRelQuotientChartedSpace`),
which becomes a diffeomorphism (`ProperSMul.effectiveOrbitDiffeomorph`). For these charts:

* `M ⧸ G` is a smooth manifold of dimension `dim M - (dim G - dim K)`
  (`ProperSMul.isManifold_effectiveOrbitRelQuotient`);
* the orbit projection `M → M ⧸ G` is a smooth submersion
  (`ProperSMul.isSubmersion_quotientMk_effectiveOrbitRelQuotient`);
* the kernel of its differential at `x` is the orbit tangent space `𝔤 · x` of `G`
  (`ProperSMul.ker_mfderiv_quotientMk_effectiveOrbitRelQuotient`), since `G` and `G ⧸ K` have the
  same orbit tangent spaces (`MonoidHom.orbitTangent_fundamental_eq_of_surjective`).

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

variable (I G I' M) in
/-- **The charts of the orbit manifold of the faithful quotient.** If every stabilizer of the proper
smooth action of `G` on `M` is contained in its kernel `K`, the Lie group `G ⧸ K` acts smoothly,
properly and freely on `M`, so its orbit space carries the slice charts
`ProperSMul.orbitRelQuotientChartedSpace` of the quotient manifold theorem. -/
@[instance_reducible]
def faithfulOrbitRelQuotientChartedSpace
    (hstab : ∀ x : M, stabilizer G x ≤ (toPermHom G M).ker) :
    ChartedSpace (QuotientModelSpace (Subgroup.QuotientModelSpace I (toPermHom G M).ker) E')
      (orbitRel.Quotient (G ⧸ (toPermHom G M).ker) M) :=
  have hK := isClosed_ker_toPermHom' I (G := G) (M := M)
  letI := Subgroup.quotientChartedSpaceOfIsClosed I hK
  haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  haveI := Subgroup.lieGroup_quotientOfIsClosed (I := I) hK
  haveI := contMDiffSMul_quotientKerToPermHom (I := I) (I' := I') hK
  haveI := (isCancelSMul_quotientKerToPermHom_iff G M).2 hstab
  orbitRelQuotientChartedSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I (toPermHom G M).ker)
    (G ⧸ (toPermHom G M).ker) I' M

/-- The quotient manifold theorem for the faithful quotient `G ⧸ K`: its orbit space is a manifold,
onto which the orbit projection is a submersion whose kernel at `x` is the orbit tangent space
`𝔤 · x` of `G`. -/
private theorem faithfulOrbitRelQuotient_spec
    (hstab : ∀ x : M, stabilizer G x ≤ (toPermHom G M).ker) :
    letI := faithfulOrbitRelQuotientChartedSpace I G I' M hstab
    IsManifold 𝓘(ℝ, QuotientModelSpace (Subgroup.QuotientModelSpace I (toPermHom G M).ker) E') ∞
        (orbitRel.Quotient (G ⧸ (toPermHom G M).ker) M) ∧
      IsSubmersion I'
        𝓘(ℝ, QuotientModelSpace (Subgroup.QuotientModelSpace I (toPermHom G M).ker) E') ∞
        (Quotient.mk (orbitRel (G ⧸ (toPermHom G M).ker) M)) ∧
      ∀ x : M, (mfderiv I'
        𝓘(ℝ, QuotientModelSpace (Subgroup.QuotientModelSpace I (toPermHom G M).ker) E')
        (Quotient.mk (orbitRel (G ⧸ (toPermHom G M).ker) M)) x).ker =
          (InfinitesimalAction.fundamental I G I' M).orbitTangent x := by
  have hK := isClosed_ker_toPermHom' I (G := G) (M := M)
  let := Subgroup.quotientChartedSpaceOfIsClosed I hK
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have := Subgroup.lieGroup_quotientOfIsClosed (I := I) hK
  have := contMDiffSMul_quotientKerToPermHom (I := I) (I' := I') hK
  have := (isCancelSMul_quotientKerToPermHom_iff G M).2 hstab
  let := orbitRelQuotientChartedSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I (toPermHom G M).ker)
    (G ⧸ (toPermHom G M).ker) I' M
  refine ⟨instIsManifoldOrbitRelQuotient, isSubmersion_quotientMk, fun x ↦ ?_⟩
  rw [ker_mfderiv_quotientMk]
  -- `G` acts through the projection `G → G ⧸ K`, whose differential at `1` is onto.
  exact ((QuotientGroup.mk' (toPermHom G M).ker).orbitTangent_fundamental_eq_of_surjective
    ((Subgroup.isSubmersion_quotientMk (I := I) hK).contMDiff.mdifferentiableAt (by simp))
    (fun g y ↦ (quotientKerToPermHom_mk_smul G M g y).symm)
    (Subgroup.surjective_groupLieAlgebraMap_mk' hK) x).symm

/-- **The orbit space of the faithful quotient is a smooth manifold**, for the charts
`ProperSMul.faithfulOrbitRelQuotientChartedSpace`. -/
theorem isManifold_faithfulOrbitRelQuotient
    (hstab : ∀ x : M, stabilizer G x ≤ (toPermHom G M).ker) :
    letI := faithfulOrbitRelQuotientChartedSpace I G I' M hstab
    IsManifold 𝓘(ℝ, QuotientModelSpace (Subgroup.QuotientModelSpace I (toPermHom G M).ker) E') ∞
      (orbitRel.Quotient (G ⧸ (toPermHom G M).ker) M) :=
  (faithfulOrbitRelQuotient_spec hstab).1

/-- **The orbit projection of the faithful quotient is a smooth submersion** onto the orbit manifold
`ProperSMul.faithfulOrbitRelQuotientChartedSpace`. -/
theorem isSubmersion_quotientMk_faithfulOrbitRelQuotient
    (hstab : ∀ x : M, stabilizer G x ≤ (toPermHom G M).ker) :
    letI := faithfulOrbitRelQuotientChartedSpace I G I' M hstab
    IsSubmersion I'
      𝓘(ℝ, QuotientModelSpace (Subgroup.QuotientModelSpace I (toPermHom G M).ker) E') ∞
      (Quotient.mk (orbitRel (G ⧸ (toPermHom G M).ker) M)) :=
  (faithfulOrbitRelQuotient_spec hstab).2.1

/-- The kernel of the differential at `x` of the projection onto the orbit manifold
`ProperSMul.faithfulOrbitRelQuotientChartedSpace` of the faithful quotient is the orbit tangent
space `𝔤 · x` of `G`. -/
theorem ker_mfderiv_quotientMk_faithfulOrbitRelQuotient
    (hstab : ∀ x : M, stabilizer G x ≤ (toPermHom G M).ker) (x : M) :
    letI := faithfulOrbitRelQuotientChartedSpace I G I' M hstab
    (mfderiv I' 𝓘(ℝ, QuotientModelSpace (Subgroup.QuotientModelSpace I (toPermHom G M).ker) E')
      (Quotient.mk (orbitRel (G ⧸ (toPermHom G M).ker) M)) x).ker =
      (InfinitesimalAction.fundamental I G I' M).orbitTangent x :=
  (faithfulOrbitRelQuotient_spec hstab).2.2 x

variable (I G I' M) in
/-- **The charts of the orbit manifold of an action whose stabilizers are the kernel.** If every
stabilizer of the proper smooth action of `G` on `M` is contained in its kernel `K`, the faithful
quotient `G ⧸ K` acts freely and properly with the same orbits, and the slice charts
`ProperSMul.faithfulOrbitRelQuotientChartedSpace` for `G ⧸ K` are carried to `M ⧸ G` along
`TauCeti.effectiveOrbitHomeomorph`. -/
@[instance_reducible]
def effectiveOrbitRelQuotientChartedSpace
    (hstab : ∀ x : M, stabilizer G x ≤ (toPermHom G M).ker) :
    ChartedSpace (QuotientModelSpace (Subgroup.QuotientModelSpace I (toPermHom G M).ker) E')
      (orbitRel.Quotient G M) :=
  letI := faithfulOrbitRelQuotientChartedSpace I G I' M hstab
  (effectiveOrbitHomeomorph G M).pullbackChartedSpace

variable (hstab : ∀ x : M, stabilizer G x ≤ (toPermHom G M).ker)

variable (I G I' M) in
/-- **The orbit manifolds of `G` and of its faithful quotient are diffeomorphic**, for the charts
`ProperSMul.effectiveOrbitRelQuotientChartedSpace` and
`ProperSMul.faithfulOrbitRelQuotientChartedSpace`: the identification
`TauCeti.effectiveOrbitHomeomorph` of the two orbit spaces is a diffeomorphism. -/
def effectiveOrbitDiffeomorph :
    letI := faithfulOrbitRelQuotientChartedSpace I G I' M hstab
    letI := effectiveOrbitRelQuotientChartedSpace I G I' M hstab
    orbitRel.Quotient G M ≃ₘ⟮𝓘(ℝ, QuotientModelSpace
        (Subgroup.QuotientModelSpace I (toPermHom G M).ker) E'),
      𝓘(ℝ, QuotientModelSpace (Subgroup.QuotientModelSpace I (toPermHom G M).ker) E')⟯
      orbitRel.Quotient (G ⧸ (toPermHom G M).ker) M :=
  letI := faithfulOrbitRelQuotientChartedSpace I G I' M hstab
  (effectiveOrbitHomeomorph G M).pullbackDiffeomorph _ _

/-- The diffeomorphism `ProperSMul.effectiveOrbitDiffeomorph` sends the orbit of `x` under `G` to
its orbit under the faithful quotient. -/
@[simp]
theorem effectiveOrbitDiffeomorph_mk (x : M) :
    letI := faithfulOrbitRelQuotientChartedSpace I G I' M hstab
    letI := effectiveOrbitRelQuotientChartedSpace I G I' M hstab
    effectiveOrbitDiffeomorph I G I' M hstab (Quotient.mk _ x) = Quotient.mk _ x := by
  let := faithfulOrbitRelQuotientChartedSpace I G I' M hstab
  rw [effectiveOrbitDiffeomorph, Homeomorph.coe_pullbackDiffeomorph, effectiveOrbitHomeomorph_mk]

/-- The inverse of `ProperSMul.effectiveOrbitDiffeomorph` sends the orbit of `x` under the faithful
quotient to its orbit under `G`. -/
@[simp]
theorem effectiveOrbitDiffeomorph_symm_mk (x : M) :
    letI := faithfulOrbitRelQuotientChartedSpace I G I' M hstab
    letI := effectiveOrbitRelQuotientChartedSpace I G I' M hstab
    (effectiveOrbitDiffeomorph I G I' M hstab).symm (Quotient.mk _ x) = Quotient.mk _ x := by
  let := faithfulOrbitRelQuotientChartedSpace I G I' M hstab
  rw [effectiveOrbitDiffeomorph, Homeomorph.coe_pullbackDiffeomorph_symm,
    effectiveOrbitHomeomorph_symm_mk]

/-- The orbit projection of `G` is that of its faithful quotient followed by the inverse of
`ProperSMul.effectiveOrbitDiffeomorph`. -/
private theorem quotientMk_eq_effectiveOrbitDiffeomorph_symm_comp :
    letI := faithfulOrbitRelQuotientChartedSpace I G I' M hstab
    letI := effectiveOrbitRelQuotientChartedSpace I G I' M hstab
    Quotient.mk (orbitRel G M) = (effectiveOrbitDiffeomorph I G I' M hstab).symm ∘
      Quotient.mk (orbitRel (G ⧸ (toPermHom G M).ker) M) :=
  funext fun x ↦ (effectiveOrbitDiffeomorph_symm_mk (I := I) (I' := I') hstab x).symm

/-- **The orbit space of an action whose stabilizers are the kernel is a smooth manifold**, for the
charts `ProperSMul.effectiveOrbitRelQuotientChartedSpace`. -/
theorem isManifold_effectiveOrbitRelQuotient :
    letI := effectiveOrbitRelQuotientChartedSpace I G I' M hstab
    IsManifold 𝓘(ℝ, QuotientModelSpace (Subgroup.QuotientModelSpace I (toPermHom G M).ker) E') ∞
      (orbitRel.Quotient G M) :=
  letI := faithfulOrbitRelQuotientChartedSpace I G I' M hstab
  haveI := isManifold_faithfulOrbitRelQuotient (I := I) (I' := I') hstab
  (effectiveOrbitHomeomorph G M).pullback_isManifold _ _

/-- **The orbit projection is a smooth submersion** onto the orbit manifold
`ProperSMul.effectiveOrbitRelQuotientChartedSpace` of an action whose stabilizers are the kernel:
it is the orbit projection of the faithful quotient followed by a diffeomorphism. -/
theorem isSubmersion_quotientMk_effectiveOrbitRelQuotient :
    letI := effectiveOrbitRelQuotientChartedSpace I G I' M hstab
    IsSubmersion I'
      𝓘(ℝ, QuotientModelSpace (Subgroup.QuotientModelSpace I (toPermHom G M).ker) E') ∞
      (Quotient.mk (orbitRel G M)) := by
  let := faithfulOrbitRelQuotientChartedSpace I G I' M hstab
  let := effectiveOrbitRelQuotientChartedSpace I G I' M hstab
  have := isManifold_faithfulOrbitRelQuotient (I := I) (I' := I') hstab
  have hsub := isSubmersion_quotientMk_faithfulOrbitRelQuotient (I := I) (I' := I') hstab
  have := isManifold_effectiveOrbitRelQuotient (I := I) (I' := I') hstab
  rw [quotientMk_eq_effectiveOrbitDiffeomorph_symm_comp (I := I) (I' := I') hstab]
  exact (effectiveOrbitDiffeomorph I G I' M hstab).symm.isLocalDiffeomorph.comp_isSubmersion hsub

/-- **The vertical tangent space of the orbit projection is the orbit tangent space.** For an
action whose stabilizers are the kernel, the kernel of the differential at `x` of the projection
onto the orbit manifold `ProperSMul.effectiveOrbitRelQuotientChartedSpace` is `𝔤 · x`. -/
theorem ker_mfderiv_quotientMk_effectiveOrbitRelQuotient (x : M) :
    letI := effectiveOrbitRelQuotientChartedSpace I G I' M hstab
    (mfderiv I' 𝓘(ℝ, QuotientModelSpace (Subgroup.QuotientModelSpace I (toPermHom G M).ker) E')
      (Quotient.mk (orbitRel G M)) x).ker =
      (InfinitesimalAction.fundamental I G I' M).orbitTangent x := by
  let := faithfulOrbitRelQuotientChartedSpace I G I' M hstab
  let := effectiveOrbitRelQuotientChartedSpace I G I' M hstab
  have := isManifold_faithfulOrbitRelQuotient (I := I) (I' := I') hstab
  have hsub := isSubmersion_quotientMk_faithfulOrbitRelQuotient (I := I) (I' := I') hstab
  have hker := ker_mfderiv_quotientMk_faithfulOrbitRelQuotient (I := I) (I' := I') hstab x
  have := isManifold_effectiveOrbitRelQuotient (I := I) (I' := I') hstab
  rw [quotientMk_eq_effectiveOrbitDiffeomorph_symm_comp (I := I) (I' := I') hstab,
    ((effectiveOrbitDiffeomorph I G I' M hstab).symm.isLocalDiffeomorph _).ker_mfderiv_comp
      (by simp) (hsub.contMDiff.mdifferentiableAt (by simp)), hker]

end ProperSMul
