/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Conjugation
public import TauCeti.Geometry.Lie.RepresentationSpace.SurfaceGroup
public import TauCeti.GroupTheory.GroupAction.ConjAct.GoodHom
import TauCeti.Algebra.Group.Subgroup.Closure
import TauCeti.Geometry.Lie.Adjoint.Representation.Stabilizer
import TauCeti.Geometry.Lie.Subgroup.Center
import TauCeti.Geometry.Manifold.GroupAction.Slice.OrbitType
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.RepresentationTheory.Rep.ChangeOfGroup
import TauCeti.Topology.Algebra.ProperAction.Basic

/-!
# The good locus of the representations of a surface group is a manifold

Let `Γ` be the fundamental group of the closed orientable surface of genus `g`, and let `G` be a
compact Lie group, connected or not, with Lie algebra `𝔤`. Let `𝔤^G` be the space of the vectors
fixed by `Ad g` for all `g ∈ G`, which is the centre `𝔷` of `𝔤` if `G` is connected
(`TauCeti.Lie.invariants_adjointRepresentation_eq_center`). The good locus of `Hom(Γ, G)`
(`TauCeti.homGoodLocus`) consists of the representations `ρ` whose stabilizer under conjugation is
the centre `Z(G)`. This file proves that it is a smooth manifold of dimension

`(2g - 1) dim 𝔤 + dim 𝔤^G`

(`TauCeti.Lie.homGoodLocusChartedSpace`, `TauCeti.Lie.isManifold_homGoodLocus`), on which `G` acts
smoothly by conjugation (`TauCeti.Lie.contMDiffSMul_conjAct_homGoodLocus`).

* At a good `ρ` the vectors fixed by `Ad ∘ ρ` are those in `𝔤^G`
  (`TauCeti.Lie.invariants_adjointRepresentation_comp_eq_of_mem_homGoodLocus`): if `Ad ∘ ρ` fixes
  `X`, then every `exp (t X)` commutes with the image of `ρ`, so it is central.
* The families `x ∈ G^{2g}` whose elements have only central common centralizers form an open set
  (`TauCeti.Lie.isOpen_setOf_centralizer_range_le_center`), because by the slice theorem the
  stabilizers near `x` which contain the stabilizer of `x` are equal to it. For the same reason the
  good locus is open in `Hom(Γ, G)` for every finitely generated group `Γ`
  (`TauCeti.Lie.isOpen_homGoodLocus`).
* So the surface relator has constant rank `dim 𝔤 - dim 𝔤^G` near the good locus, and
  `TauCeti.Lie.exists_isManifold_isSmoothEmbedding_eval` applies.

The action by conjugation is also proper (`TauCeti.PointwiseTopology.instProperSMulConjAct`,
`SubMulAction.properSMul`). A map into the good locus is smooth exactly when its evaluations at all
elements of `Γ` are (`TauCeti.Lie.contMDiff_homGoodLocus_iff`).

The good locus is contained in the regular locus
(`TauCeti.Lie.homGoodLocus_subset_homRegularLocus`), on which the vectors fixed by `Ad ∘ ρ` are only
required to be central. The inclusion can be strict, since the stabilizer of a regular `ρ` can be a
nontrivial finite extension of `Z(G)`. For connected `G` the inclusion is a local diffeomorphism
(`TauCeti.Lie.isLocalDiffeomorph_inclusion_homGoodLocus`).

Groups which are not connected occur for connected structure groups too: a representation in a
compact group `K` with stabilizer `H` has values in the centralizer `L` of `H` in `K`, which can be
disconnected, and its stabilizer in `L` is the centre `Z(L) = H ∩ L`, so it is good as a
representation in `L`.

## Main definitions

* `TauCeti.Lie.homGoodLocusDim`: the dimension of the good locus.
* `TauCeti.Lie.homGoodLocusChartedSpace`: the smooth atlas of the good locus.
* `TauCeti.Lie.homGoodLocusTangentEquiv`: the tangent spaces as spaces of one-cocycles.

## Main results

* `TauCeti.Lie.homGoodLocus_subset_homRegularLocus`: the good locus is contained in the regular
  locus.
* `TauCeti.Lie.isOpen_homGoodLocus`: the good locus is open.
* `TauCeti.Lie.homGoodLocusDim_add_finrank`: the dimension without subtraction, for `g ≠ 0`.
* `TauCeti.Lie.isManifold_homGoodLocus`: the good locus is a smooth manifold.
* `TauCeti.Lie.isSmoothEmbedding_eval_homGoodLocus`: it is embedded in `G^{2g}`.
* `TauCeti.Lie.contMDiff_homGoodLocus_iff`: smooth maps into the good locus.
* `TauCeti.Lie.contMDiffSMul_conjAct_homGoodLocus`: conjugation is a smooth action on the good
  locus.

## References

* W. M. Goldman, *The symplectic nature of fundamental groups of surfaces*, Advances in
  Mathematics 54 (1984), 200–225, §1.
* D. Johnson and J. J. Millson, *Deformation spaces associated to compact hyperbolic manifolds*, in
  Discrete Groups in Geometry and Analysis, Progress in Mathematics 67, Birkhäuser, 1987, 48–106.
-/

public section

noncomputable section

open Function LieAlgebra Manifold Module MulAction Set TauCeti.SurfaceGroup Topology
open scoped ContDiff Manifold TauCeti.PointwiseTopology

namespace TauCeti.Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {Γ : Type*} [Group Γ]

/-! ### Fixed vectors at a good representation -/

variable [FiniteDimensional ℝ E]

/-- **At a good representation the fixed vectors are the smallest possible**: if the centralizer of
the image of `ρ` is the centre of `G`, then every vector of the Lie algebra fixed by `Ad ∘ ρ` is
fixed by `Ad g` for every `g ∈ G`. -/
theorem invariants_adjointRepresentation_comp_eq_of_mem_homGoodLocus {ρ : Γ →* G}
    (hρ : ρ ∈ homGoodLocus G Γ) :
    Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) =
      (adjointRepresentation ℝ I G).invariants := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  -- The centralizer of the image of `ρ` is the centre, the centralizer of the image of the
  -- identity. Their Lie algebras correspond to the two spaces of fixed vectors.
  have hc : Subgroup.centralizer (range ρ) = Subgroup.centralizer (range (MonoidHom.id G)) := by
    rw [MonoidHom.coe_id, range_id, Subgroup.centralizer_univ]
    exact (mem_homGoodLocus_iff.1 hρ).antisymm (Subgroup.center_le_centralizer _)
  have h := lieSubalgebraOfSubgroup_centralizer_range_eq_comap (I := I) ρ
  rw [hc, lieSubalgebraOfSubgroup_centralizer_range_eq_comap, MonoidHom.comp_id] at h
  exact (Submodule.comap_injective_of_surjective (LinearEquiv.surjective _) h).symm

variable (I G Γ) in
/-- **The good locus is contained in the regular locus**: if the centralizer of the image of `ρ`
is the centre of `G`, then every vector of the Lie algebra fixed by `Ad ∘ ρ` is central. -/
theorem homGoodLocus_subset_homRegularLocus :
    (homGoodLocus G Γ : Set (Γ →* G)) ⊆ homRegularLocus I G Γ := fun _ hρ ↦
  mem_homRegularLocus_iff.2 <|
    (invariants_adjointRepresentation_comp_eq_of_mem_homGoodLocus hρ).le.trans
      (haveI : T2Space G := I.t2Space_of_lieGroup ∞; invariants_adjointRepresentation_le_center)

/-! ### The good locus is open -/

section Open

variable [I.Boundaryless] [CompactSpace G]

variable (I G) in
include I in
/-- For a compact Lie group `G`, the families in `G ^ ι` whose elements have only central common
centralizers form an open set. -/
theorem isOpen_setOf_centralizer_range_le_center (ι : Type*) [Finite ι] :
    IsOpen {x : ι → G | Subgroup.centralizer (range x) ≤ Subgroup.center G} := by
  have := Fintype.ofFinite ι
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T2Space G := I.t2Space_of_lieGroup ∞
  -- Conjugation is a smooth proper action on `G ^ ι`, and the stabilizer of `x` is the centralizer
  -- of its range. By the slice theorem the stabilizers near `x` which contain the stabilizer of `x`
  -- are equal to it, and every stabilizer contains the centre.
  let J := ModelWithCorners.pi fun _ : ι ↦ I
  have hsmul : ContMDiffSMul I J ∞ (ConjAct G) (ι → G) := by
    refine ⟨contMDiff_pi_iff.2 fun i ↦ ?_⟩
    exact (contMDiff_fst (I := I) (M := ConjAct G)).smul
      ((contMDiff_pi_iff.1 (contMDiff_id (I := J)) i).comp contMDiff_snd)
  have : ContinuousSMul (ConjAct G) (ι → G) := hsmul.continuousSMul (I := I) (I' := J) ∞
  have : ProperSMul (ConjAct G) (ι → G) := properSMul_of_compactSpace _ _
  have hstab (x : ι → G) (k : G) :
      ConjAct.toConjAct k ∈ stabilizer (ConjAct G) x ↔ k ∈ Subgroup.centralizer (range x) := by
    simp only [mem_stabilizer_iff, funext_iff, Pi.smul_apply, ConjAct.smul_def,
      ConjAct.ofConjAct_toConjAct, mul_inv_eq_iff_eq_mul, Subgroup.mem_centralizer_iff,
      forall_mem_range]
    exact forall_congr' fun _ ↦ eq_comm
  refine isOpen_iff_mem_nhds.2 fun x hx ↦ ?_
  filter_upwards [ProperSMul.eventually_stabilizer_eq_of_le I J (G := ConjAct G) x] with y hy k hk
  have hle : stabilizer (ConjAct G) x ≤ stabilizer (ConjAct G) y :=
    ConjAct.toConjAct.surjective.forall.2 fun l hl ↦
      (hstab y l).2 (Subgroup.center_le_centralizer _ (hx ((hstab x l).1 hl)))
  exact hx ((hstab x k).1 ((hy hle).le ((hstab y k).2 hk)))

variable (I G Γ) in
include I in
/-- **The good locus is open** in the space of representations of a finitely generated group in a
compact Lie group, connected or not. -/
theorem isOpen_homGoodLocus [Group.FG Γ] : IsOpen (homGoodLocus G Γ : Set (Γ →* G)) := by
  obtain ⟨S, hS, hfin⟩ := Group.fg_iff.1 ‹Group.FG Γ›
  have := hfin.to_subtype
  have hS' : Subgroup.closure (range ((↑) : S → Γ)) = ⊤ := by rwa [Subtype.range_coe]
  convert (isOpen_setOf_centralizer_range_le_center I G S).preimage
    (continuous_pi fun s : S ↦ PointwiseTopology.continuous_eval (N := G) (s : Γ)) using 1
  exact ext fun ρ ↦ mem_homGoodLocus_iff_of_closure_eq_top hS'

variable (I G Γ) in
/-- The good locus is an open subset of the regular locus. -/
theorem isOpenEmbedding_inclusion_homGoodLocus [Group.FG Γ] :
    IsOpenEmbedding (Set.inclusion (homGoodLocus_subset_homRegularLocus I G Γ)) :=
  .inclusion _ ((isOpen_homGoodLocus I G Γ).preimage continuous_subtypeVal)

end Open

/-! ### The smooth structure -/

section Surface

variable {g : ℕ} {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}

variable (I G g) in
/-- The dimension `(2g - 1) dim 𝔤 + dim 𝔤^G` of the good locus of the representations of the closed
surface group of genus `g` in a compact Lie group `G`, where `𝔤^G` is the space of the vectors fixed
by the adjoint action. It is written with a subtraction at the end. For `g = 0` the group is
trivial, and the locus is empty unless `G` is commutative, so the truncation is harmless. For
`g ≠ 0` see `TauCeti.Lie.homGoodLocusDim_add_finrank`. -/
abbrev homGoodLocusDim : ℕ :=
  2 * g * finrank ℝ E + finrank ℝ (adjointRepresentation ℝ I G).invariants - finrank ℝ E

omit [FiniteDimensional ℝ E] in
/-- In positive genus the dimension of the good locus is `(2g - 1) dim 𝔤 + dim 𝔤^G`, stated here
without subtraction. -/
theorem homGoodLocusDim_add_finrank (hg : g ≠ 0) :
    homGoodLocusDim I G g + finrank ℝ E =
      2 * g * finrank ℝ E + finrank ℝ (adjointRepresentation ℝ I G).invariants :=
  Nat.sub_add_cancel <| (Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_add_right _ _)

local notation "𝓚" => 𝓘(ℝ, Fin (homGoodLocusDim I G g) → ℝ)

variable [I.Boundaryless] [CompactSpace G]

/-- **The good locus of the representations of a closed surface group in a compact Lie group is a
manifold**: it has a smooth atlas for which evaluation at the standard generators is a smooth
embedding in `G^{2g}`. The atlas is chosen in `TauCeti.Lie.homGoodLocusChartedSpace`. -/
theorem exists_homGoodLocus_isSmoothEmbedding
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B) (hB' : B.Nondegenerate)
    (e : Orientable g 0 ≃* Γ) :
    ∃ a : ChartedSpace (Fin (homGoodLocusDim I G g) → ℝ) (homGoodLocus G Γ),
      letI := a
      IsManifold 𝓚 ∞ (homGoodLocus G Γ) ∧
      IsSmoothEmbedding 𝓚 (ModelWithCorners.pi fun _ : OrientableGenerator g 0 ↦ I) ∞
        fun (ρ : homGoodLocus G Γ) x ↦ ρ.val (e (PresentedGroup.of x)) := by
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  have hgen : Subgroup.closure (range fun x : OrientableGenerator g 0 ↦ e (PresentedGroup.of x)) =
      ⊤ := (e.closure_range_comp_eq_top_iff _).2 (PresentedGroup.closure_range_of _)
  refine exists_isManifold_isSmoothEmbedding_eval e hB hB'
    (isOpen_setOf_centralizer_range_le_center I G _)
    (Submodule.finrank_le (adjointRepresentation ℝ I G).invariants)
    (fun x _ ↦ Submodule.finrank_mono
      (_root_.Representation.invariants_le_invariants_comp _ (FreeGroup.lift x)))
    (fun ρ ↦ (mem_homGoodLocus_iff_of_closure_eq_top hgen).trans (iff_self_and.2 fun h ↦ ?_))
  rw [invariants_adjointRepresentation_comp_eq_of_mem_homGoodLocus
    ((mem_homGoodLocus_iff_of_closure_eq_top hgen).2 h)]

variable (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
  (hB' : B.Nondegenerate) (e : Orientable g 0 ≃* Γ)

/-- **The smooth atlas of the good locus** of the representations of a closed surface group in a
compact Lie group, connected or not. The atlas is not a global instance. Its smooth structure is
characterized by `TauCeti.Lie.contMDiff_homGoodLocus_iff`, which does not mention the isomorphism
`e` or the invariant form. -/
@[instance_reducible]
def homGoodLocusChartedSpace :
    ChartedSpace (Fin (homGoodLocusDim I G g) → ℝ) (homGoodLocus G Γ) :=
  (exists_homGoodLocus_isSmoothEmbedding hB hB' e).choose

/-- The good locus is a smooth manifold. -/
theorem isManifold_homGoodLocus :
    letI := homGoodLocusChartedSpace hB hB' e
    IsManifold 𝓚 ∞ (homGoodLocus G Γ) :=
  (exists_homGoodLocus_isSmoothEmbedding hB hB' e).choose_spec.1

/-- **Evaluation at the standard generators embeds the good locus in `G^{2g}`.** -/
theorem isSmoothEmbedding_eval_homGoodLocus :
    letI := homGoodLocusChartedSpace hB hB' e
    IsSmoothEmbedding 𝓚 (ModelWithCorners.pi fun _ : OrientableGenerator g 0 ↦ I) ∞
      fun (ρ : homGoodLocus G Γ) x ↦ ρ.val (e (PresentedGroup.of x)) :=
  (exists_homGoodLocus_isSmoothEmbedding hB hB' e).choose_spec.2

section Smooth

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {M : Type*} [TopologicalSpace M] [ChartedSpace K M]

/-- **The universal property of the smooth structure**: a map into the good locus is smooth exactly
when its evaluations at all elements of `Γ` are. -/
theorem contMDiff_homGoodLocus_iff {f : M → homGoodLocus G Γ} :
    letI := homGoodLocusChartedSpace hB hB' e
    ContMDiff J 𝓚 ∞ f ↔ ∀ γ, ContMDiff J I ∞ fun y ↦ (f y).val γ :=
  letI := homGoodLocusChartedSpace hB hB' e
  contMDiff_iff_forall_contMDiff_eval e (isSmoothEmbedding_eval_homGoodLocus hB hB' e)

end Smooth

/-- **Evaluation at every element of `Γ` is smooth on the good locus.** -/
theorem contMDiff_eval_homGoodLocus (γ : Γ) :
    letI := homGoodLocusChartedSpace hB hB' e
    ContMDiff 𝓚 I ∞ fun ρ : homGoodLocus G Γ ↦ ρ.val γ :=
  letI := homGoodLocusChartedSpace hB hB' e
  (contMDiff_homGoodLocus_iff hB hB' e).1 contMDiff_id γ

/-- For connected `G` the inclusion of the good locus in the regular locus is a local
diffeomorphism, for the atlas `TauCeti.Lie.homRegularLocusChartedSpace` of the regular locus. -/
theorem isLocalDiffeomorph_inclusion_homGoodLocus [PreconnectedSpace G] :
    letI := homRegularLocusChartedSpace hB hB' e
    letI := homGoodLocusChartedSpace hB hB' e
    IsLocalDiffeomorph 𝓚 𝓘(ℝ, Fin (homRegularLocusDim I G g) → ℝ) ∞
      (Set.inclusion (homGoodLocus_subset_homRegularLocus I G Γ)) := by
  let := homRegularLocusChartedSpace hB hB' e
  have := isManifold_homRegularLocus hB hB' e
  let := homGoodLocusChartedSpace hB hB' e
  have := isManifold_homGoodLocus hB hB' e
  have : T2Space G := I.t2Space_of_lieGroup ∞
  -- The inclusion is an immersion, since its composite with the evaluation at the standard
  -- generators is, and the two manifolds have the same dimension.
  have hcomp : (fun (ρ : homRegularLocus I G Γ) x ↦ ρ.val (e (PresentedGroup.of x))) ∘
      Set.inclusion (homGoodLocus_subset_homRegularLocus I G Γ) =
        fun (ρ : homGoodLocus G Γ) x ↦ ρ.val (e (PresentedGroup.of x)) :=
    funext fun ρ ↦ by rw [comp_apply, Set.coe_inclusion]
  have himm := (isSmoothEmbedding_eval_homGoodLocus hB hB' e).isImmersion
  rw [← hcomp] at himm
  refine (Manifold.IsSmoothEmbedding.isImmersion_of_isImmersion_comp
    (isSmoothEmbedding_eval_homRegularLocus hB hB' e) (by simp) himm).isLocalDiffeomorph ?_
    (by simp)
  rw [finrank_fin_fun, finrank_fin_fun, homGoodLocusDim, homRegularLocusDim,
    invariants_adjointRepresentation_eq_center]

/-- **Conjugation is a smooth action on the good locus.** -/
theorem contMDiffSMul_conjAct_homGoodLocus :
    letI := homGoodLocusChartedSpace hB hB' e
    ContMDiffSMul I 𝓚 ∞ (ConjAct G) (homGoodLocus G Γ) := by
  let := homGoodLocusChartedSpace hB hB' e
  refine ⟨(contMDiff_homGoodLocus_iff hB hB' e).2 fun γ ↦ ?_⟩
  refine ((contMDiff_fst (I := I) (M := ConjAct G)).smul
    ((contMDiff_eval_homGoodLocus hB hB' e γ).comp contMDiff_snd)).congr fun p ↦ ?_
  rw [SubMulAction.val_smul, MonoidHom.conjAct_smul_apply]
  exact (ConjAct.smul_def p.1 (p.2.val γ)).symm

/-! ### The tangent spaces -/

section Tangent

variable {Γ : Type} [Group Γ] (e : Orientable g 0 ≃* Γ) (ρ : homGoodLocus G Γ)

/-- **The tangent spaces of the good locus are the spaces of one-cocycles** of `Γ` with values in
the Lie algebra, twisted by `Ad ∘ ρ`: the cocycle of a tangent vector `v` at `ρ` is
`γ ↦ d(ev_γ)_ρ(v) · ρ(γ)⁻¹`. -/
def homGoodLocusTangentEquiv :
    letI := homGoodLocusChartedSpace hB hB' e
    TangentSpace 𝓚 ρ ≃ₗ[ℝ]
      groupCohomology.cocycles₁ (Rep.of ((adjointRepresentation ℝ I G).comp ρ.val)) :=
  letI := homGoodLocusChartedSpace hB hB' e
  tangentEquivCocycles hB hB' e (isSmoothEmbedding_eval_homGoodLocus hB hB' e).isImmersion ρ (by
    rw [finrank_fin_fun, invariants_adjointRepresentation_comp_eq_of_mem_homGoodLocus ρ.property])

/-- The cocycle of a tangent vector `v` at `ρ` takes at `γ` the value `d(ev_γ)_ρ(v) · ρ(γ)⁻¹`. -/
theorem homGoodLocusTangentEquiv_apply (γ : Γ) :
    letI := homGoodLocusChartedSpace hB hB' e
    ∀ v : TangentSpace 𝓚 ρ, homGoodLocusTangentEquiv hB hB' e ρ v γ =
      (mulRightInvariantVectorFieldEquiv I (ρ.val γ)).symm
        (mfderiv 𝓚 I (fun σ : homGoodLocus G Γ ↦ σ.val γ) ρ v) := by
  let := homGoodLocusChartedSpace hB hB' e
  intro v
  rw [homGoodLocusTangentEquiv, tangentEquivCocycles_apply, tangentToCocycles_apply]

end Tangent

end Surface

end TauCeti.Lie
