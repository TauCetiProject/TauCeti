/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField
public import TauCeti.Geometry.Lie.RepresentationSpace.GoodLocus.Basic
public import TauCeti.Geometry.Manifold.GroupAction.Quotient.Effective
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Geometry.Lie.Subgroup.Center
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.LinearAlgebra.LinearMap.Ker
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# The smooth moduli space of good representations of a surface group

Let `Γ` be the fundamental group of the closed orientable surface of genus `g`, and let `G` be a
compact connected Lie group with Lie algebra `𝔤`, whose centre is `𝔷`. The good locus of
`Hom(Γ, G)`, the set of the representations whose stabilizer under conjugation is the centre
`Z(G)`, is a smooth manifold of dimension `(2g - 1) dim 𝔤 + dim 𝔷`
(`TauCeti.Lie.homGoodLocusChartedSpace`). This file proves that its quotient by conjugation
(`TauCeti.Lie.homGoodModuli`) is a smooth manifold of dimension

`(2g - 2) dim 𝔤 + 2 dim 𝔷`

(`TauCeti.Lie.homGoodModuliChartedSpace`, `TauCeti.Lie.finrank_homGoodModuliModelSpace`), and that
the projection to the quotient is a submersion. The tangent space of the quotient at the class of
`ρ` is the first cohomology `H¹(Γ; 𝔤_Ad ρ)` (`TauCeti.Lie.homGoodModuliTangentEquiv`), and the
derivative of the projection is the projection `Z¹ → H¹` from cocycles to cohomology classes
(`TauCeti.Lie.homGoodModuliTangentEquiv_mfderiv_mk`).

The action of `G` is not free, since `Z(G)` acts trivially. All stabilizers are equal to `Z(G)`, so
the charts are given by the quotient manifold theorem for actions with a single stabilizer
(`ProperSMul.orbitRelQuotientChartedSpaceOfStabilizerEq`). For the tangent spaces, the derivative at
`1` in the direction `X` of `k ↦ k ρ k⁻¹` corresponds to the cocycle `γ ↦ X - Ad(ρ γ) X`, so the
tangent space of the orbit of `ρ` corresponds to the space of coboundaries.

The quotient is an open subset of the space `Hom(Γ, G) / G` of all conjugacy classes
(`TauCeti.Lie.isOpenEmbedding_homGoodModuliToConjugacyClass`).

## Main definitions

* `TauCeti.Lie.homGoodModuli`: the quotient of the good locus by conjugation.
* `TauCeti.Lie.homGoodModuliChartedSpace`: its smooth atlas.
* `TauCeti.Lie.homGoodModuliTangentEquiv`: its tangent spaces as first cohomology groups.
* `TauCeti.Lie.homGoodModuliToConjugacyClass`: its map to the space of all conjugacy classes.

## Main results

* `TauCeti.Lie.isManifold_homGoodModuli`: the quotient is a smooth manifold.
* `TauCeti.Lie.isSubmersion_homGoodModuli_mk`: the projection is a submersion.
* `TauCeti.Lie.finrank_homGoodModuliModelSpace`: the dimension of the quotient.
* `TauCeti.Lie.coe_homGoodLocusTangentEquiv_mem_coboundaries₁_iff`: tangent vectors to the orbits
  correspond to coboundaries.

## References

* W. M. Goldman, *The symplectic nature of fundamental groups of surfaces*, Advances in
  Mathematics 54 (1984), 200–225, §1 (the tangent spaces `H¹(Γ; 𝔤_Ad ρ)` and the dimension).
* J. Huebschmann, *Symplectic and Poisson structures of certain moduli spaces*, Duke Mathematical
  Journal 80 (1995), 737–756.
-/

public section

noncomputable section

open Function LieAlgebra Manifold Module MulAction Set TauCeti.SurfaceGroup Topology
open scoped ContDiff Manifold TauCeti.PointwiseTopology

namespace TauCeti.Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### The quotient -/

variable (G Γ : Type*) [Group G] [Group Γ] in
/-- The **moduli space of good representations**: the quotient by conjugation of the good locus of
`Hom(Γ, G)`. -/
abbrev homGoodModuli : Type _ := orbitRel.Quotient (ConjAct G) (homGoodLocus G Γ)

variable (G Γ : Type*) [Group G] [Group Γ] in
/-- The map from the moduli space of good representations to the space of all conjugacy classes. -/
def homGoodModuliToConjugacyClass : homGoodModuli G Γ → MonoidHom.ConjugacyClass Γ G :=
  (homGoodLocus G Γ).subtype.orbitRelQuotientMap

@[simp]
theorem homGoodModuliToConjugacyClass_mk {G Γ : Type*} [Group G] [Group Γ]
    (ρ : homGoodLocus G Γ) :
    homGoodModuliToConjugacyClass G Γ (Quotient.mk _ ρ) = ρ.val.conjugacyClass :=
  ((homGoodLocus G Γ).subtype.orbitRelQuotientMap_mk ρ).trans
    (MonoidHom.quotient_mk_eq_conjugacyClass _)

/-- Good representations with the same conjugacy class are the same point of the moduli space. -/
theorem homGoodModuliToConjugacyClass_injective (G Γ : Type*) [Group G] [Group Γ] :
    Injective (homGoodModuliToConjugacyClass G Γ) :=
  (homGoodLocus G Γ).subtype.orbitRelQuotientMap_injective Subtype.val_injective surjective_id

/-- **A conjugacy class comes from the moduli space of good representations exactly when its members
are in the good locus.** -/
theorem conjugacyClass_mem_range_homGoodModuliToConjugacyClass {G Γ : Type*} [Group G] [Group Γ]
    {ρ : Γ →* G} :
    ρ.conjugacyClass ∈ range (homGoodModuliToConjugacyClass G Γ) ↔ ρ ∈ homGoodLocus G Γ := by
  refine ⟨?_, fun hρ ↦ ⟨Quotient.mk _ ⟨ρ, hρ⟩, homGoodModuliToConjugacyClass_mk _⟩⟩
  rintro ⟨q, hq⟩
  induction q using Quotient.inductionOn with | h σ =>
  rw [homGoodModuliToConjugacyClass_mk, ← MonoidHom.quotient_mk_eq_conjugacyClass,
    ← MonoidHom.quotient_mk_eq_conjugacyClass,
    MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq] at hq
  obtain ⟨k, hk⟩ := hq
  exact hk ▸ (homGoodLocus G Γ).smul_mem k σ.property

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {Γ : Type*} [Group Γ]

/-- The centre of the Lie algebra of the conjugation copy of `G` has the dimension of the centre of
the Lie algebra of `G`. -/
private theorem finrank_center_conjAct :
    finrank ℝ (center ℝ (LeftInvariantDerivation I (ConjAct G)) :
      LieSubalgebra ℝ (LeftInvariantDerivation I (ConjAct G))).toSubmodule =
      finrank ℝ (LieSubmodule.toSubmodule (center ℝ (GroupLieAlgebra I G))) :=
  -- The group law and the charts of `ConjAct G` are those of `G`, so the Lie algebras agree.
  (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := ConjAct G)
    (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : ConjAct G))
    ).centerCongr.toLinearEquiv.finrank_eq

section Surface

variable {g : ℕ} {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)} [I.Boundaryless]
  [PreconnectedSpace G] [CompactSpace G]
  (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
  (hB' : B.Nondegenerate) (e : Orientable g 0 ≃* Γ)

include hB hB' e in
/-- **The moduli space of good representations is open in the space of all conjugacy classes** of
representations of a closed surface group. -/
theorem isOpenEmbedding_homGoodModuliToConjugacyClass :
    IsOpenEmbedding (homGoodModuliToConjugacyClass G Γ) := by
  have : ContinuousMul G := continuousMul_of_contMDiffMul I ∞
  refine ⟨(homGoodLocus G Γ).subtype.isEmbedding_orbitRelQuotientMap .subtypeVal surjective_id, ?_⟩
  have h : range (homGoodModuliToConjugacyClass G Γ) =
      Quotient.mk (orbitRel (ConjAct G) (Γ →* G)) '' (homGoodLocus G Γ : Set (Γ →* G)) :=
    (homGoodLocus G Γ).subtype.range_orbitRelQuotientMap.trans
      (congrArg _ Subtype.range_coe)
  rw [h]
  exact isOpenMap_quotient_mk'_mul (Γ := ConjAct G) _ (isOpen_homGoodLocus hB hB' e)

variable (I G Γ g) in
/-- The model space of the moduli space of good representations, a Euclidean space of dimension
`(2g - 2) dim 𝔤 + 2 dim 𝔷` when the good locus is nonempty and `g ≠ 0`
(`TauCeti.Lie.finrank_homGoodModuliModelSpace`). -/
abbrev homGoodModuliModelSpace : Type _ :=
  ProperSMul.QuotientModelSpace (Subgroup.QuotientModelSpace I
    (toPermHom (ConjAct G) (homGoodLocus G Γ)).ker) (Fin (homRegularLocusDim I G g) → ℝ)

local notation "𝓚" => 𝓘(ℝ, Fin (homRegularLocusDim I G g) → ℝ)

/-- **The smooth atlas of the moduli space of good representations** of a closed surface group in a
compact connected Lie group. On the good locus all stabilizers are equal to the centre, so the
quotient manifold theorem for actions with a single stabilizer applies. The atlas is not a global
instance. -/
@[instance_reducible]
def homGoodModuliChartedSpace :
    ChartedSpace (homGoodModuliModelSpace I G Γ g) (homGoodModuli G Γ) :=
  letI := homGoodLocusChartedSpace hB hB' e
  haveI := isManifold_homGoodLocus hB hB' e
  haveI := contMDiffSMul_conjAct_homGoodLocus hB hB' e
  haveI := properSMul_conjAct_homGoodLocus I G Γ
  ProperSMul.orbitRelQuotientChartedSpaceOfStabilizerEq I 𝓚 (homGoodLocus G Γ)
    stabilizer_conjAct_homGoodLocus_eq_ker

/-- **The moduli space of good representations of a closed surface group is a smooth manifold.** -/
theorem isManifold_homGoodModuli :
    letI := homGoodModuliChartedSpace hB hB' e
    IsManifold 𝓘(ℝ, homGoodModuliModelSpace I G Γ g) ∞ (homGoodModuli G Γ) :=
  letI := homGoodLocusChartedSpace hB hB' e
  haveI := isManifold_homGoodLocus hB hB' e
  haveI := contMDiffSMul_conjAct_homGoodLocus hB hB' e
  haveI := properSMul_conjAct_homGoodLocus I G Γ
  ProperSMul.isManifold_orbitRelQuotientOfStabilizerEq stabilizer_conjAct_homGoodLocus_eq_ker

/-- **The projection from the good locus to the moduli space is a submersion.** -/
theorem isSubmersion_homGoodModuli_mk :
    letI := homGoodLocusChartedSpace hB hB' e
    letI := homGoodModuliChartedSpace hB hB' e
    IsSubmersion 𝓚 𝓘(ℝ, homGoodModuliModelSpace I G Γ g) ∞
      (Quotient.mk _ : homGoodLocus G Γ → homGoodModuli G Γ) :=
  letI := homGoodLocusChartedSpace hB hB' e
  haveI := isManifold_homGoodLocus hB hB' e
  haveI := contMDiffSMul_conjAct_homGoodLocus hB hB' e
  haveI := properSMul_conjAct_homGoodLocus I G Γ
  ProperSMul.isSubmersion_orbitRelQuotientMkOfStabilizerEq stabilizer_conjAct_homGoodLocus_eq_ker

/-- The kernel of the derivative at `ρ` of the projection to the moduli space is the tangent space
of the orbit of `ρ`. -/
theorem ker_mfderiv_homGoodModuli_mk (ρ : homGoodLocus G Γ) :
    letI := homGoodLocusChartedSpace hB hB' e
    haveI := isManifold_homGoodLocus hB hB' e
    haveI := contMDiffSMul_conjAct_homGoodLocus hB hB' e
    letI := homGoodModuliChartedSpace hB hB' e
    (mfderiv 𝓚 𝓘(ℝ, homGoodModuliModelSpace I G Γ g)
        (Quotient.mk _ : homGoodLocus G Γ → homGoodModuli G Γ) ρ).ker =
      (InfinitesimalAction.fundamental I (ConjAct G) 𝓚 (homGoodLocus G Γ)).orbitTangent ρ :=
  letI := homGoodLocusChartedSpace hB hB' e
  haveI := isManifold_homGoodLocus hB hB' e
  haveI := contMDiffSMul_conjAct_homGoodLocus hB hB' e
  haveI := properSMul_conjAct_homGoodLocus I G Γ
  ProperSMul.ker_mfderiv_orbitRelQuotientMkOfStabilizerEq
    stabilizer_conjAct_homGoodLocus_eq_ker ρ

include hB hB' e in
/-- **The dimension of the moduli space of good representations** in genus `g ≠ 0` is
`(2g - 2) dim 𝔤 + 2 dim 𝔷`. The dimension of the good locus is `(2g - 1) dim 𝔤 + dim 𝔷`, and the
orbits have the dimension `dim 𝔤 - dim 𝔷` of `G / Z(G)`. -/
theorem finrank_homGoodModuliModelSpace [Nonempty (homGoodLocus G Γ)] (hg : g ≠ 0) :
    finrank ℝ (homGoodModuliModelSpace I G Γ g) = (2 * g - 2) * finrank ℝ E +
      2 * finrank ℝ (LieSubmodule.toSubmodule (center ℝ (GroupLieAlgebra I G))) := by
  let := homGoodLocusChartedSpace hB hB' e
  have := isManifold_homGoodLocus hB hB' e
  have := contMDiffSMul_conjAct_homGoodLocus hB hB' e
  have := properSMul_conjAct_homGoodLocus I G Γ
  have : T2Space (ConjAct G) := I.t2Space_of_lieGroup ∞
  have hK : finrank ℝ (lieSubalgebraOfSubgroup (I := I)
      (toPermHom (ConjAct G) (homGoodLocus G Γ)).ker).toSubmodule =
      finrank ℝ (LieSubmodule.toSubmodule (center ℝ (GroupLieAlgebra I G))) := by
    -- `ConjAct G` has the topology of `G`.
    have : PreconnectedSpace (ConjAct G) := inferInstanceAs (PreconnectedSpace G)
    rw [ker_toPermHom_conjAct_homGoodLocus, lieSubalgebraOfSubgroup_center]
    exact finrank_center_conjAct
  have h : finrank ℝ (homGoodModuliModelSpace I G Γ g) + finrank ℝ E = homRegularLocusDim I G g +
      finrank ℝ (LieSubmodule.toSubmodule (center ℝ (GroupLieAlgebra I G))) :=
    (ProperSMul.finrank_quotientModelSpace_add_finrank_eq_add_of_stabilizer_eq (I := I) 𝓚
      (G := ConjAct G) (M := homGoodLocus G Γ) stabilizer_conjAct_homGoodLocus_eq_ker).trans
        (congrArg₂ (· + ·) (finrank_fin_fun ℝ) hK)
  have hd := homRegularLocusDim_add_finrank (I := I) (G := G) hg
  have hs : (2 * g - 2) * finrank ℝ E + 2 * finrank ℝ E = 2 * g * finrank ℝ E := by
    rw [← add_mul, Nat.sub_add_cancel (by omega)]
  omega

end Surface

/-! ### The orbit directions are the coboundaries -/

section Coboundary

omit [FiniteDimensional ℝ E] in
/-- The derivative at `1` of `k ↦ k a k⁻¹`, translated back to the Lie algebra from the right, is
`X ↦ X - Ad(a) X`. -/
private theorem mulRightInvariantVectorFieldEquiv_symm_mfderiv_conj (a : G)
    (X : GroupLieAlgebra I G) :
    (mulRightInvariantVectorFieldEquiv I (1 * a * 1⁻¹)).symm
      (mfderiv I I (fun k : G ↦ k * a * k⁻¹) 1 X) =
        X - adjointContinuousLinearMap (I := I) a X := by
  have h₁ : MDifferentiableAt I I (id : G → G) 1 := mdifferentiableAt_id
  have h₂ : MDifferentiableAt I I (fun k : G ↦ k * a) 1 :=
    (contMDiff_mul_right (I := I) (n := ∞) (a := a)).mdifferentiableAt (by simp)
  have h₃ : MDifferentiableAt I I (fun k : G ↦ k⁻¹) 1 :=
    (contMDiff_inv I ∞).mdifferentiableAt (by simp)
  have hinv := mulRightInvariantVectorFieldEquiv_symm_mfderiv_inv h₁ X
  simp only [id_eq, mfderiv_id, ContinuousLinearMap.id_apply] at hinv
  refine (mulRightInvariantVectorFieldEquiv_symm_mfderiv_mul h₂ h₃ X).trans ?_
  rw [mulRightInvariantVectorFieldEquiv_symm_mfderiv_mul_right (I := I) 1 a X, hinv, one_mul,
    inv_one, mulRightInvariantVectorFieldEquiv_one, adjointContinuousLinearMap_one, map_neg,
    ← sub_eq_add_neg]
  -- The remaining `.refl` is the identity of the Lie algebra by definition.
  rfl

variable {g : ℕ} {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)} [I.Boundaryless]
  [PreconnectedSpace G] [CompactSpace G]
  (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
  (hB' : B.Nondegenerate) {Γ : Type} [Group Γ] (e : Orientable g 0 ≃* Γ) (ρ : homGoodLocus G Γ)

local notation "𝓚" => 𝓘(ℝ, Fin (homRegularLocusDim I G g) → ℝ)

/-- **The cocycle of an infinitesimal conjugation**: the fundamental vector field at `ρ` of a vector
`X` of the Lie algebra, which is the derivative of `k ↦ k ρ k⁻¹`, corresponds to the cocycle
`γ ↦ X - Ad(ρ γ) X`. -/
theorem homGoodLocusTangentEquiv_fundamentalVectorField_apply
    (X : GroupLieAlgebra I (ConjAct G)) (γ : Γ) :
    letI := homGoodLocusChartedSpace hB hB' e
    -- The Lie algebra of `ConjAct G` is by definition that of `G`.
    letI Y : GroupLieAlgebra I G := X
    homGoodLocusTangentEquiv hB hB' e ρ
      (fundamentalVectorField (I := I) (G := ConjAct G) (M := homGoodLocus G Γ) 𝓚 X ρ) γ =
        Y - adjointContinuousLinearMap (I := I) (ρ.val γ) Y := by
  let := homGoodLocusChartedSpace hB hB' e
  have := contMDiffSMul_conjAct_homGoodLocus hB hB' e
  have hc := mfderiv_comp_apply (1 : ConjAct G) (g := fun σ : homGoodLocus G Γ ↦ σ.val γ)
    ((contMDiff_eval_homGoodLocus hB hB' e γ).mdifferentiableAt (by simp))
    (ContMDiffSMul.mdifferentiableAt_smul_const (I := I) (I' := 𝓚) (n := ∞) (by simp) ρ 1) X
  -- One derivative of the evaluation at `γ` is taken at `ρ`, the other at `1 • ρ`.
  let F (σ : homGoodLocus G Γ) (v : Fin (homRegularLocusDim I G g) → ℝ) : GroupLieAlgebra I G :=
    (mulRightInvariantVectorFieldEquiv I (σ.val γ)).symm
      (mfderiv 𝓚 I (fun σ : homGoodLocus G Γ ↦ σ.val γ) σ v)
  have hF (v) : F ρ v = F ((1 : ConjAct G) • ρ) v := by rw [one_smul]
  rw [homGoodLocusTangentEquiv_apply, fundamentalVectorField_apply]
  refine (hF _).trans ((congrArg (mulRightInvariantVectorFieldEquiv I
    (((1 : ConjAct G) • ρ).val γ)).symm hc.symm).trans ?_)
  -- By definition `(k • ρ) γ = k * ρ γ * k⁻¹`.
  have h (Y : GroupLieAlgebra I G) :=
    mulRightInvariantVectorFieldEquiv_symm_mfderiv_conj (ρ.val γ) Y
  exact h X

/-- **Tangent vectors to the orbits correspond to coboundaries**: the cocycle of a tangent vector
`v` of the good locus at `ρ` is a coboundary exactly when `v` is tangent to the orbit of `ρ`. -/
theorem coe_homGoodLocusTangentEquiv_mem_coboundaries₁_iff :
    letI := homGoodLocusChartedSpace hB hB' e
    haveI := isManifold_homGoodLocus hB hB' e
    haveI := contMDiffSMul_conjAct_homGoodLocus hB hB' e
    ∀ v : TangentSpace 𝓚 ρ, ⇑(homGoodLocusTangentEquiv hB hB' e ρ v) ∈
        groupCohomology.coboundaries₁ (Rep.of ((adjointRepresentation ℝ I G).comp ρ.val)) ↔
      v ∈ (InfinitesimalAction.fundamental I (ConjAct G) 𝓚 (homGoodLocus G Γ)).orbitTangent ρ := by
  let := homGoodLocusChartedSpace hB hB' e
  have := isManifold_homGoodLocus hB hB' e
  have := contMDiffSMul_conjAct_homGoodLocus hB hB' e
  intro v
  -- The fundamental vector field of `X` corresponds to the coboundary of `-X`.
  have hd (Y : GroupLieAlgebra I G) (γ : Γ) :
      (groupCohomology.d₀₁ (Rep.of ((adjointRepresentation ℝ I G).comp ρ.val))).hom (-Y) γ =
        Y - adjointContinuousLinearMap (I := I) (ρ.val γ) Y := by
    rw [groupCohomology.d₀₁_hom_apply, Rep.of_ρ, map_neg, sub_neg_eq_add, neg_add_eq_sub,
      MonoidHom.comp_apply, adjointRepresentation_apply]
  have key (X : GroupLieAlgebra I (ConjAct G)) :
      (groupCohomology.d₀₁ (Rep.of ((adjointRepresentation ℝ I G).comp ρ.val))).hom (-X) =
        ⇑(homGoodLocusTangentEquiv hB hB' e ρ
          (InfinitesimalAction.fundamental I (ConjAct G) 𝓚 (homGoodLocus G Γ) X ρ)) := by
    funext γ
    rw [InfinitesimalAction.fundamental_apply]
    exact (hd X γ).trans
      (homGoodLocusTangentEquiv_fundamentalVectorField_apply hB hB' e ρ X γ).symm
  rw [groupCohomology.coboundaries₁, LinearMap.mem_range, InfinitesimalAction.mem_orbitTangent_iff]
  constructor
  · rintro ⟨X, hX⟩
    refine ⟨-(show GroupLieAlgebra I (ConjAct G) from X),
      (homGoodLocusTangentEquiv hB hB' e ρ).injective
        (DFunLike.coe_injective ((key _).symm.trans ?_))⟩
    rw [neg_neg]
    exact hX
  · rintro ⟨X, rfl⟩
    exact ⟨_, key X⟩

end Coboundary

/-! ### The tangent spaces of the quotient -/

section Tangent

-- Mathlib defines `groupCohomology.H1` when the group and the coefficients are in one universe.
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E H} [LieGroup I ∞ G]
  {g : ℕ} {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)} [I.Boundaryless]
  [PreconnectedSpace G] [CompactSpace G]
  (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
  (hB' : B.Nondegenerate) {Γ : Type} [Group Γ] (e : Orientable g 0 ≃* Γ) (ρ : homGoodLocus G Γ)

local notation "𝓚" => 𝓘(ℝ, Fin (homRegularLocusDim I G g) → ℝ)

/-- The kernel of the derivative of the projection to the moduli space corresponds to the kernel of
the projection from cocycles to cohomology classes. -/
private theorem ker_mfderiv_mk_eq_ker_H1π :
    letI := homGoodLocusChartedSpace hB hB' e
    letI := homGoodModuliChartedSpace hB hB' e
    LinearMap.ker (mfderiv 𝓚 𝓘(ℝ, homGoodModuliModelSpace I G Γ g)
        (Quotient.mk _ : homGoodLocus G Γ → homGoodModuli G Γ) ρ).toLinearMap =
      LinearMap.ker ((groupCohomology.H1π
        (Rep.of ((adjointRepresentation ℝ I G).comp ρ.val))).hom ∘ₗ
          (homGoodLocusTangentEquiv hB hB' e ρ).toLinearMap) := by
  let := homGoodLocusChartedSpace hB hB' e
  let := homGoodModuliChartedSpace hB hB' e
  ext v
  exact (SetLike.ext_iff.1 (ker_mfderiv_homGoodModuli_mk hB hB' e ρ) v).trans
    ((coe_homGoodLocusTangentEquiv_mem_coboundaries₁_iff hB hB' e ρ v).symm.trans
      (groupCohomology.H1π_eq_zero_iff _).symm)

/-- **The tangent spaces of the moduli space of good representations are the first cohomology
groups** `H¹(Γ; 𝔤_Ad ρ)`. The isomorphism is induced by the isomorphism
`TauCeti.Lie.homGoodLocusTangentEquiv` of the tangent spaces of the good locus with the spaces of
cocycles. -/
def homGoodModuliTangentEquiv :
    letI := homGoodModuliChartedSpace hB hB' e
    TangentSpace 𝓘(ℝ, homGoodModuliModelSpace I G Γ g) (Quotient.mk _ ρ : homGoodModuli G Γ) ≃ₗ[ℝ]
      groupCohomology.H1 (Rep.of ((adjointRepresentation ℝ I G).comp ρ.val)) :=
  letI := homGoodLocusChartedSpace hB hB' e
  letI := homGoodModuliChartedSpace hB hB' e
  LinearMap.equivOfSurjectiveOfKerEq _ _
    ((isSubmersion_homGoodModuli_mk hB hB' e).surjective_mfderiv (by simp) ρ)
    ((groupCohomology.H1π_surjective _).comp (homGoodLocusTangentEquiv hB hB' e ρ).surjective)
    (ker_mfderiv_mk_eq_ker_H1π hB hB' e ρ)

/-- **The derivative of the projection from the good locus to the moduli space is the projection
from cocycles to cohomology classes.** -/
@[simp]
theorem homGoodModuliTangentEquiv_mfderiv_mk :
    letI := homGoodLocusChartedSpace hB hB' e
    letI := homGoodModuliChartedSpace hB hB' e
    ∀ v : TangentSpace 𝓚 ρ, homGoodModuliTangentEquiv hB hB' e ρ
        (mfderiv 𝓚 𝓘(ℝ, homGoodModuliModelSpace I G Γ g)
          (Quotient.mk _ : homGoodLocus G Γ → homGoodModuli G Γ) ρ v) =
      groupCohomology.H1π (Rep.of ((adjointRepresentation ℝ I G).comp ρ.val))
        (homGoodLocusTangentEquiv hB hB' e ρ v) :=
  letI := homGoodLocusChartedSpace hB hB' e
  letI := homGoodModuliChartedSpace hB hB' e
  fun v ↦ LinearMap.equivOfSurjectiveOfKerEq_apply _ _ _ _ _ v

end Tangent

end TauCeti.Lie
