/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Basic
public import TauCeti.Geometry.Symplectic.Manifold.SymplecticMap
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Tangent.Lattice
import TauCeti.Geometry.Lie.FundamentalVectorField.FixedTangentSubspace
import TauCeti.Geometry.Manifold.GroupAction.EquivariantSlice
import TauCeti.Geometry.Manifold.GroupAction.InvariantForm
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocalUniqueness.Presymplectic
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Fiber
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Isotropy
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Slice
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.CharacterAction
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Lattice
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Reindex
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Slice
import TauCeti.Geometry.Symplectic.WittExtension.Presymplectic
import TauCeti.RepresentationTheory.Continuous.Basic
import TauCeti.Topology.OpenPartialHomeomorph.MulAction

/-!
# Local uniqueness of symplectic toric orbifolds

Let `P₁` and `P₂` present compact connected symplectic toric orbifolds `P₁ / K` and `P₂ / K` of a
torus `T`, for the same extension `π : G → T` with kernel `K`, as in
`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation`. This file proves that the two presentations are
isomorphic near points `x₁` and `x₂` with the same stabilizer in `G` and the same moment value `c`,
if the moment images agree near `c`: a `G`-equivariant diffeomorphism from an invariant open subset
of `P₁` onto an open subset of `P₂` sends `x₁` to `x₂` and matches the two-forms and the moment
maps, and its source and target contain the preimages under the moment maps of a neighbourhood of
`c`. This is a statement about the presentations: the map which it induces between open subsets of
the orbifolds is not considered here.

This is the local step in the theorem of Lerman and Tolman that a compact connected symplectic toric
orbifold is determined by its labelled moment polytope: it gives isomorphisms over small open
subsets of the polytope, which are then glued. The label of a facet is the order of the groups
`G_x ∩ K` over the relative interior of the facet; here they enter through the hypothesis that the
stabilizers in `G` are equal.

## The proof

The null directions of the forms on `P₁` and `P₂` are the orbit directions of `K`, so the forms are
degenerate unless `K` is discrete. By the comparison of moment maps for degenerate forms
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_partialDiffeomorph_apply_eq_of_ker_le`) for
the kernel of `dπ`, which is stable under the adjoint action, it is enough to find a linear
isomorphism of the tangent spaces at `x₁` and `x₂` matching the forms, the orbit directions and the
tangent representations of the stabilizer.

The weight models at the two points
(`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.exists_weightModel`) describe the symplectic
slices by characters of the common stabilizer, a torus, whose weights form a basis, and the germs of
the images of small neighbourhoods by the cones of these weights. As the orbifolds are compact and
connected, these are the germs of the whole moment images
(`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.map_nhds_eq_nhdsWithin_range`). The germs
agree, so the cones do, and then the characters agree up to order
(`TauCeti.exists_equiv_apply_eq_of_faithful_of_range_weightMomentMap_eq`). So the symplectic slices
are isomorphic, and the equivariant Witt extension for degenerate forms
(`LinearMap.BilinForm.IsAlt.exists_equivariant_linearEquiv_apply_eq`) gives the isomorphism of the
tangent spaces.

The group `G` is assumed to be compact for the local isomorphism itself, as for the torus `(S¹)^ι`
of Delzant's construction and for `U(n) × T` acting on the bundle of unitary frames; the linear
isomorphism only needs `T`, rather than `G`, to be compact. The local isomorphism from a linear
isomorphism needs neither compactness nor connectedness of the orbifolds `P₁ / K` and `P₂ / K`, and
the linear isomorphism from the germs of the moment maps needs only connectedness; the other results
assume both.

## Main results

All declarations are in the namespace `TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation`.

* `exists_partialDiffeomorph_apply_eq`: the local isomorphism of two presentations, from a linear
  isomorphism of the tangent spaces; the orbifolds need not be compact or connected.
* `exists_continuousLinearEquiv_of_map_nhds_eq`: the linear isomorphism, from equal stabilizers and
  moment maps with the same germs of images near the two points; the orbifolds need only be
  connected.
* `exists_continuousLinearEquiv_of_range_eventuallyEq`: the linear isomorphism, from equal
  stabilizers and moment images with the same germ, for compact connected orbifolds.
* `exists_isOpen_preimage_subset_source_target`: the source and the target of an equivariant local
  isomorphism contain the preimages of an open subset of `𝔱*`, for compact connected orbifolds.
* `exists_partialDiffeomorph_of_range_eventuallyEq`: the local isomorphism over an open subset of
  `𝔱*`, from equal stabilizers and moment images with the same germ, for compact connected
  orbifolds.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008, Section 6 (the
  local models) and Theorem 1.5 (the classification).
-/

public section

open Filter Function MulAction Module Set Topology
open scoped ContDiff IsMulCommutative Manifold Pointwise

namespace TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {ET HT : Type*} [NormedAddCommGroup ET] [NormedSpace ℝ ET] [FiniteDimensional ℝ ET]
  [TopologicalSpace HT] {IT : ModelWithCorners ℝ ET HT}
  {T : Type*} [TopologicalSpace T] [ChartedSpace HT T] [CommGroup T] [LieGroup IT ∞ T]
  {E₁ H₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {P₁ : Type*} [TopologicalSpace P₁] [ChartedSpace H₁ P₁] [IsManifold I₁ ∞ P₁]
  [MulAction G P₁] [ContMDiffSMul I I₁ ∞ G P₁]
  {E₂ H₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {P₂ : Type*} [TopologicalSpace P₂] [ChartedSpace H₂ P₂] [IsManifold I₂ ∞ P₂]
  [MulAction G P₂] [ContMDiffSMul I I₂ ∞ G P₂]
  {σ₁ : SmoothTwoForm I₁ P₁} {σ₂ : SmoothTwoForm I₂ P₂} {π : G →* T}
  {μ₁ : P₁ → Dual ℝ (GroupLieAlgebra IT T)} {μ₂ : P₂ → Dual ℝ (GroupLieAlgebra IT T)}

omit [FiniteDimensional ℝ ET] in
/-- **Local uniqueness of toric orbifold presentations.** Let a compact Lie group `G` with a
homomorphism `π` onto a torus `T` act on `P₁` and `P₂`, and let `(σ₁, μ₁)` and `(σ₂, μ₂)` make them
presentations of symplectic toric orbifolds. Let `x₁ ∈ P₁` and `x₂ ∈ P₂` have the same stabilizer in
`G` and the same moment value, and let `A : T_{x₁} P₁ ≃ T_{x₂} P₂` be a linear isomorphism which
sends `ξ_{P₁}(x₁)` to `ξ_{P₂}(x₂)` for every `ξ ∈ 𝔤`, intertwines the tangent representations of the
stabilizer, and pulls `σ₂` back to `σ₁`. Then there is a `G`-equivariant partial diffeomorphism `Φ`
from a `G`-invariant neighbourhood of `x₁` into `P₂`, with `Φ x₁ = x₂`, which pulls `σ₂` back to
`σ₁` and satisfies `μ₂ ∘ Φ = μ₁` on its source. -/
theorem exists_partialDiffeomorph_apply_eq [I.Boundaryless] [CompactSpace G] [I₁.Boundaryless]
    [I₂.Boundaryless]
    (h₁ : σ₁.IsToricOrbifoldPresentation I π μ₁) (h₂ : σ₂.IsToricOrbifoldPresentation I π μ₂)
    {x₁ : P₁} {x₂ : P₂} (hstab : stabilizer G x₁ = stabilizer G x₂) (hμ : μ₁ x₁ = μ₂ x₂)
    (A : TangentSpace I₁ x₁ ≃L[ℝ] TangentSpace I₂ x₂)
    (hAK : ∀ g ∈ stabilizer G x₁, ∀ v,
      A (mfderiv I₁ I₁ (fun y : P₁ ↦ g • y) x₁ v) = mfderiv I₂ I₂ (fun y : P₂ ↦ g • y) x₂ (A v))
    (hAG : ∀ ξ : GroupLieAlgebra I G, A (InfinitesimalAction.fundamental I G I₁ P₁ ξ x₁) =
      InfinitesimalAction.fundamental I G I₂ P₂ ξ x₂)
    (hA : ∀ v w : TangentSpace I₁ x₁, σ₂.eval₂ x₂ (A v) (A w) = σ₁.eval₂ x₁ v w) :
    ∃ Φ : PartialDiffeomorph I₁ I₂ P₁ P₂ ∞, x₁ ∈ Φ.source ∧ Φ x₁ = x₂ ∧
      (∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x) ∧
      IsSymplecticMapOn σ₁ σ₂ Φ Φ.source ∧ ∀ x ∈ Φ.source, μ₂ (Φ x) = μ₁ x := by
  -- The kernel of `π` acts properly, so `P₁` and `P₂` are Hausdorff.
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have := h₁.properSMul_ker
  have := h₂.properSMul_ker
  have : T2Space P₁ := t2Space_of_properSMul_of_t1Group (G := π.ker)
  have : T2Space P₂ := t2Space_of_properSMul_of_t1Group (G := π.ker)
  have : LieGroup I 1 G := .of_le (n := ∞) (by simp)
  have : LieGroup IT 1 T := .of_le (n := ∞) (by simp)
  -- The kernel of `dπ` is stable under the adjoint action, as `dπ ∘ Ad_g = Ad_{π g} ∘ dπ`.
  have hAd (g : G) (ξ : GroupLieAlgebra I G)
      (hξ : ξ ∈ LinearMap.ker (π.groupLieAlgebraMap I IT).toLinearMap) :
      Lie.adjointContinuousLinearMap g ξ ∈
        LinearMap.ker (π.groupLieAlgebraMap I IT).toLinearMap := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hξ ⊢
    rw [π.groupLieAlgebraMap_adjointContinuousLinearMap (I := IT) (J := I), hξ, map_zero]
  obtain ⟨Φ, hx, hΦx, hΦG, hΦσ, hΦμ⟩ :=
    h₁.isEquivariantMomentMap.exists_partialDiffeomorph_apply_eq_of_ker_le
      h₂.isEquivariantMomentMap h₁.isClosed h₂.isClosed h₁.mpullback_smul h₂.mpullback_smul hAd
      (fun ξ hξ x ↦ (h₁.ker_bilinFormAt x).ge ⟨ξ, hξ, InfinitesimalAction.eval_apply _ _ _⟩)
      (fun ξ hξ x ↦ (h₂.ker_bilinFormAt x).ge ⟨ξ, hξ, InfinitesimalAction.eval_apply _ _ _⟩)
      (h₁.ker_bilinFormAt_le x₁) hstab (by rw [hμ]) A hAK hAG hA
  -- `dπ` is surjective, so the moment maps agree when their pullbacks along `dπ` do.
  exact ⟨Φ, hx, hΦx, hΦG, hΦσ, fun x hx ↦
    (LinearMap.cancel_right h₁.surjective_groupLieAlgebraMap).1 (hΦμ x hx)⟩

/-! ### The linear isomorphism from the moment polytope -/

section TangentRepresentation

variable {σ : SmoothTwoForm I₁ P₁} {μ : P₁ → Dual ℝ (GroupLieAlgebra IT T)}

omit [FiniteDimensional ℝ ET] [LieGroup IT ∞ T] in
/-- The tangent representation at `x` of a compact stabilizer `S`, given up to equality with the
stabilizer, is semisimple and preserves the form, and the orbit map at `x` intertwines it with the
adjoint representation. -/
private theorem exists_tangentRepresentation (h : σ.IsToricOrbifoldPresentation I π μ) {x : P₁}
    {S : Subgroup G} (hS : stabilizer G x = S) (hSc : IsCompact (S : Set G)) :
    ∃ ρ : Representation ℝ S (TangentSpace I₁ x),
      (∀ g v, ρ g v = mfderiv I₁ I₁ (fun y : P₁ ↦ (g : G) • y) x v) ∧
      ρ.IsSemisimpleRepresentation ∧ Representation.IsInvariantForm ρ (σ.bilinFormAt x) ∧
      ∀ g ξ, (InfinitesimalAction.fundamental I G I₁ P₁).eval x
          ((Lie.adjointRepresentation ℝ I G).comp S.subtype g ξ) =
        ρ g ((InfinitesimalAction.fundamental I G I₁ P₁).eval x ξ) := by
  subst hS
  have hd : ∀ g ∈ stabilizer G x, MDifferentiableAt I₁ I₁ (fun y : P₁ ↦ g • y) x :=
    fun g _ ↦ ContMDiffSMul.mdifferentiable_const_smul (I := I) (n := ∞) (by simp) g x
  let ρ : Representation ℝ (stabilizer G x) (TangentSpace I₁ x) :=
    (tangentRepresentation hd).toRepresentation
  have hρ (g : stabilizer G x) (v : TangentSpace I₁ x) :
      ρ g v = mfderiv I₁ I₁ (fun y : P₁ ↦ (g : G) • y) x v := by
    simp only [ρ, ContRepresentation.toRepresentation_apply, tangentRepresentation_apply]
    -- Both sides are the derivative of `y ↦ g • y`, with target written at `x` and at `g • x`.
    rfl
  have : ContMDiffConstSMul I₁ ∞ G P₁ := ContMDiffSMul.contMDiffConstSMul I
  refine ⟨ρ, hρ,
    isSemisimpleRepresentation_tangentRepresentation_of_isCompact_stabilizer I hSc hd,
    Representation.isInvariantForm_iff.2 fun g v w ↦ ?_,
    eval_fundamental_adjointRepresentation hd⟩
  rw [SmoothForm.bilinFormAt_apply, SmoothForm.bilinFormAt_apply]
  exact (congrArg₂ (σ.eval₂ x) (hρ g v) (hρ g w)).trans
    (SmoothForm.eval₂_mfderiv_smul_of_mem_stabilizer (h.mpullback_smul g) g.property v w)

omit [FiniteDimensional ℝ ET] in
/-- The form vanishes on the orbit directions of `G`, given as values of the orbit map. -/
private theorem bilinFormAt_eval_eval_eq_zero
    (h : σ.IsToricOrbifoldPresentation I π μ) {x : P₁} (ξ ζ : GroupLieAlgebra I G) :
    σ.bilinFormAt x ((InfinitesimalAction.fundamental I G I₁ P₁).eval x ξ)
      ((InfinitesimalAction.fundamental I G I₁ P₁).eval x ζ) = 0 :=
  h.bilinFormAt_eq_zero_of_mem_orbitTangent
    ((InfinitesimalAction.mem_orbitTangent_iff _ x).2
      ⟨ξ, (InfinitesimalAction.eval_apply _ _ _).symm⟩)
    ((InfinitesimalAction.mem_orbitTangent_iff _ x).2
      ⟨ζ, (InfinitesimalAction.eval_apply _ _ _).symm⟩)

omit [FiniteDimensional ℝ ET] [LieGroup IT ∞ T] in
/-- The orbit direction `ξ_P(x)` is a null direction of the form exactly when `ξ` lies in the sum of
the kernel of `dπ` and the isotropy algebra. -/
private theorem bilinFormAt_eval_eq_zero_iff (h : σ.IsToricOrbifoldPresentation I π μ) {x : P₁}
    {ξ : GroupLieAlgebra I G} :
    σ.bilinFormAt x ((InfinitesimalAction.fundamental I G I₁ P₁).eval x ξ) = 0 ↔
      ξ ∈ LinearMap.ker (π.groupLieAlgebraMap I IT).toLinearMap ⊔
        LinearMap.ker ((InfinitesimalAction.fundamental I G I₁ P₁).eval x) := by
  rw [← LinearMap.mem_ker, h.ker_bilinFormAt, ← Submodule.mem_comap, Submodule.comap_map_eq]

end TangentRepresentation

omit [FiniteDimensional ℝ ET] in
/-- **Points with the same symplectic slice have isomorphic tangent spaces.** Let `x₁ ∈ P₁` and
`x₂ ∈ P₂` have the same compact stabilizer `S`, and let `V` be a representation of `S` with a
nondegenerate form `η`, identified by equivariant maps `j₁` and `j₂` with the vectors orthogonal to
the orbit directions, modulo orbit directions, at both points. Then some linear isomorphism of the
tangent spaces matches the forms, the orbit directions and the tangent representations of `S`. -/
private theorem exists_continuousLinearEquiv_of_slice
    (h₁ : σ₁.IsToricOrbifoldPresentation I π μ₁) (h₂ : σ₂.IsToricOrbifoldPresentation I π μ₂)
    {x₁ : P₁} {x₂ : P₂} {S : Subgroup G} (hS₁ : stabilizer G x₁ = S) (hS₂ : stabilizer G x₂ = S)
    (hSc : IsCompact (S : Set G)) {V : Type*} [AddCommGroup V] [Module ℝ V]
    {τ : Representation ℝ S V} {η : LinearMap.BilinForm ℝ V} (hη : η.SeparatingLeft)
    {j₁ : V →ₗ[ℝ] TangentSpace I₁ x₁} {j₂ : V →ₗ[ℝ] TangentSpace I₂ x₂}
    (hjS₁ : ∀ g v, j₁ (τ g v) = mfderiv I₁ I₁ (fun y : P₁ ↦ (g : G) • y) x₁ (j₁ v))
    (hjS₂ : ∀ g v, j₂ (τ g v) = mfderiv I₂ I₂ (fun y : P₂ ↦ (g : G) • y) x₂ (j₂ v))
    (hjσ₁ : ∀ v w, σ₁.eval₂ x₁ (j₁ v) (j₁ w) = η v w)
    (hjσ₂ : ∀ v w, σ₂.eval₂ x₂ (j₂ v) (j₂ w) = η v w)
    (hjG₁ : ∀ (ξ : GroupLieAlgebra I G) v,
      σ₁.eval₂ x₁ (fundamentalVectorField I₁ ξ x₁) (j₁ v) = 0)
    (hjG₂ : ∀ (ξ : GroupLieAlgebra I G) v,
      σ₂.eval₂ x₂ (fundamentalVectorField I₂ ξ x₂) (j₂ v) = 0)
    (hjC₁ : ∀ u : TangentSpace I₁ x₁,
      (∀ ξ : GroupLieAlgebra I G, σ₁.eval₂ x₁ (fundamentalVectorField I₁ ξ x₁) u = 0) →
      ∃ v, u - j₁ v ∈ (InfinitesimalAction.fundamental I G I₁ P₁).orbitTangent x₁)
    (hjC₂ : ∀ u : TangentSpace I₂ x₂,
      (∀ ξ : GroupLieAlgebra I G, σ₂.eval₂ x₂ (fundamentalVectorField I₂ ξ x₂) u = 0) →
      ∃ v, u - j₂ v ∈ (InfinitesimalAction.fundamental I G I₂ P₂).orbitTangent x₂) :
    ∃ A : TangentSpace I₁ x₁ ≃L[ℝ] TangentSpace I₂ x₂,
      (∀ v w, σ₂.eval₂ x₂ (A v) (A w) = σ₁.eval₂ x₁ v w) ∧
      (∀ ξ : GroupLieAlgebra I G, A (InfinitesimalAction.fundamental I G I₁ P₁ ξ x₁) =
        InfinitesimalAction.fundamental I G I₂ P₂ ξ x₂) ∧
      ∀ g ∈ stabilizer G x₁, ∀ v, A (mfderiv I₁ I₁ (fun y : P₁ ↦ g • y) x₁ v) =
        mfderiv I₂ I₂ (fun y : P₂ ↦ g • y) x₂ (A v) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  obtain ⟨ρ₁, hρ₁, _, hρσ₁, hρG₁⟩ := h₁.exists_tangentRepresentation hS₁ hSc
  obtain ⟨ρ₂, hρ₂, _, hρσ₂, hρG₂⟩ := h₂.exists_tangentRepresentation hS₂ hSc
  -- Equal stabilizers have equal isotropy algebras, the kernels of the two orbit maps.
  have hker : LinearMap.ker ((InfinitesimalAction.fundamental I G I₁ P₁).eval x₁) =
      LinearMap.ker ((InfinitesimalAction.fundamental I G I₂ P₂).eval x₂) := by
    rw [← InfinitesimalAction.isotropy_toSubmodule, ← InfinitesimalAction.isotropy_toSubmodule,
      Lie.isotropy_fundamental_eq_of_stabilizer_eq (I' := I₁) (I₂ := I₂) (hS₁.trans hS₂.symm)]
  have : FiniteDimensional ℝ (TangentSpace I₁ x₁) := inferInstanceAs (FiniteDimensional ℝ E₁)
  have : FiniteDimensional ℝ (TangentSpace I₂ x₂) := inferInstanceAs (FiniteDimensional ℝ E₂)
  obtain ⟨A, hA, hAG, -, hAS⟩ :=
    (SmoothForm.isAlt_bilinFormAt σ₁ x₁).exists_equivariant_linearEquiv_apply_eq
      (SmoothForm.isAlt_bilinFormAt σ₂ x₂) hρσ₁ hρσ₂ hρG₁ hρG₂ hker
      (fun ξ ζ ↦ (h₂.bilinFormAt_eval_eval_eq_zero ξ ζ).trans
        (h₁.bilinFormAt_eval_eval_eq_zero ξ ζ).symm)
      (fun ξ ↦ by rw [h₁.bilinFormAt_eval_eq_zero_iff, h₂.bilinFormAt_eval_eq_zero_iff, hker])
      hη (fun g z ↦ (hjS₁ g z).trans (hρ₁ g _).symm) (fun g z ↦ (hjS₂ g z).trans (hρ₂ g _).symm)
      (fun z w ↦ (SmoothForm.bilinFormAt_apply _ _ _ _).trans (hjσ₁ z w))
      (fun z w ↦ (SmoothForm.bilinFormAt_apply _ _ _ _).trans (hjσ₂ z w))
      (fun ξ z ↦ by simpa using hjG₁ ξ z) (fun ξ z ↦ by simpa using hjG₂ ξ z)
      (fun u hu ↦ by
        obtain ⟨v, hv⟩ := hjC₁ u fun ξ ↦ by
          simpa using LinearMap.BilinForm.mem_orthogonal_iff.1 hu _ ⟨ξ, rfl⟩
        rw [InfinitesimalAction.orbitTangent_eq_range] at hv
        exact Submodule.mem_sup.2 ⟨_, hv, _, ⟨v, rfl⟩, sub_add_cancel _ _⟩)
      (fun u hu ↦ by
        obtain ⟨v, hv⟩ := hjC₂ u fun ξ ↦ by
          simpa using LinearMap.BilinForm.mem_orthogonal_iff.1 hu _ ⟨ξ, rfl⟩
        rw [InfinitesimalAction.orbitTangent_eq_range] at hv
        exact Submodule.mem_sup.2 ⟨_, hv, _, ⟨v, rfl⟩, sub_add_cancel _ _⟩)
  exact ⟨A.toContinuousLinearEquiv, fun v w ↦ by simpa using hA v w,
    fun ξ ↦ by simpa using hAG ξ, fun g hg v ↦ by
      simpa only [hρ₁, hρ₂, LinearEquiv.coe_toContinuousLinearEquiv'] using hAS ⟨g, hS₁ ▸ hg⟩ v⟩

omit [LieGroup IT ∞ T] in
/-- If two moment maps map the neighbourhood filters of `x₁` and `x₂` to the same filter, they have
the same value at these points, since the filter converges to both values. -/
private theorem apply_eq_of_map_nhds_eq (h₁ : σ₁.IsToricOrbifoldPresentation I π μ₁)
    (h₂ : σ₂.IsToricOrbifoldPresentation I π μ₂) {x₁ : P₁} {x₂ : P₂}
    (hmap : map (fun y ↦ (LinearMap.toContinuousLinearMap (μ₁ y) : StrongDual ℝ ET)) (𝓝 x₁) =
      map (fun y ↦ (LinearMap.toContinuousLinearMap (μ₂ y) : StrongDual ℝ ET)) (𝓝 x₂)) :
    μ₁ x₁ = μ₂ x₂ :=
  (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := ET)).injective <|
    tendsto_nhds_unique (h₁.contMDiff_toContinuousLinearMap.continuous.tendsto x₁)
      (hmap.le.trans (h₂.contMDiff_toContinuousLinearMap.continuous.tendsto x₂))

/-- **The tangent spaces are determined by the germs of the moment images.** Let a Lie group `G`
with a homomorphism `π` onto a compact torus `T` act on `P₁` and `P₂`, and let `(σ₁, μ₁)` and
`(σ₂, μ₂)` make them presentations of connected symplectic toric orbifolds. Let `x₁ ∈ P₁` and
`x₂ ∈ P₂` have the same stabilizer in `G`, and suppose that `μ₁` and `μ₂` map the neighbourhood
filters of `x₁` and `x₂` to the same filter, so that `μ₁ x₁ = μ₂ x₂`. Then some linear isomorphism
`A : T_{x₁} P₁ ≃ T_{x₂} P₂` pulls `σ₂` back to `σ₁`, sends `ξ_{P₁}(x₁)` to `ξ_{P₂}(x₂)` for every
`ξ ∈ 𝔤`, and intertwines the tangent representations of the stabilizer. -/
theorem exists_continuousLinearEquiv_of_map_nhds_eq [I.Boundaryless] [CompactSpace T]
    [I₁.Boundaryless] [I₂.Boundaryless]
    [PreconnectedSpace (orbitRel.Quotient π.ker P₁)]
    [PreconnectedSpace (orbitRel.Quotient π.ker P₂)]
    (h₁ : σ₁.IsToricOrbifoldPresentation I π μ₁) (h₂ : σ₂.IsToricOrbifoldPresentation I π μ₂)
    {x₁ : P₁} {x₂ : P₂} (hstab : stabilizer G x₁ = stabilizer G x₂)
    (hmap : map (fun y ↦ (LinearMap.toContinuousLinearMap (μ₁ y) : StrongDual ℝ ET)) (𝓝 x₁) =
      map (fun y ↦ (LinearMap.toContinuousLinearMap (μ₂ y) : StrongDual ℝ ET)) (𝓝 x₂)) :
    ∃ A : TangentSpace I₁ x₁ ≃L[ℝ] TangentSpace I₂ x₂,
      (∀ v w, σ₂.eval₂ x₂ (A v) (A w) = σ₁.eval₂ x₁ v w) ∧
      (∀ ξ : GroupLieAlgebra I G, A (InfinitesimalAction.fundamental I G I₁ P₁ ξ x₁) =
        InfinitesimalAction.fundamental I G I₂ P₂ ξ x₂) ∧
      ∀ g ∈ stabilizer G x₁, ∀ v, A (mfderiv I₁ I₁ (fun y : P₁ ↦ g • y) x₁ v) =
        mfderiv I₂ I₂ (fun y : P₂ ↦ g • y) x₂ (A v) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have := h₁.properSMul
  have := h₂.properSMul
  -- The common stabilizer `S`, a torus, with its structure of a Lie group.
  obtain ⟨S, hS₁⟩ : ∃ S, stabilizer G x₁ = S := ⟨_, rfl⟩
  have hS₂ : stabilizer G x₂ = S := hstab.symm.trans hS₁
  have hST : Lie.IsTorus S := hS₁ ▸ h₁.isTorus_stabilizer x₁
  have := hST.isMulCommutative
  have : PreconnectedSpace S :=
    isPreconnected_iff_preconnectedSpace.1 hST.isConnected.isPreconnected
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hST.isCompact.isClosed
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.finiteDimensional
  obtain ⟨ι₁, _, χ₁, β₁, j₁, hχ₁, hf₁, hβ₁, hjS₁, hjσ₁, hjG₁, hjC₁, hn₁⟩ :=
    h₁.exists_weightModel hS₁ d
  obtain ⟨ι₂, _, χ₂, β₂, j₂, hχ₂, hf₂, hβ₂, hjS₂, hjσ₂, hjG₂, hjC₂, hn₂⟩ :=
    h₂.exists_weightModel hS₂ d
  -- The cones have the same germ, that of the images of small neighbourhoods, so the characters
  -- agree up to order.
  have hi := (h₁.injective_and_range_groupLieAlgebraMap_comp_subtype (x := x₁) d
    fun ξ ↦ by rw [hS₁]).1
  rw [← h₁.apply_eq_of_map_nhds_eq h₂ hmap] at hn₂
  obtain ⟨e, he⟩ : ∃ e : ι₁ ≃ ι₂, ∀ k g, χ₂ (e k) g = χ₁ k g :=
    exists_equiv_apply_eq_of_faithful_of_range_weightMomentMap_eq
      (χ := fun k ↦ (χ₁ k : S →* Circle)) (χ' := fun k ↦ (χ₂ k : S →* Circle)) (α := β₁)
      (mulInvariantExp_surjective (I := 𝓘(ℝ, _)) (G := S)) hχ₁ hχ₂ hf₁ hf₂ hβ₁
      ((LinearEquiv.ofBijective _ hβ₂).finrank_eq.trans (finrank_fintype_fun_eq_card ℝ)).ge
      (range_weightMomentMap_eq_of_nhdsWithin_eq (𝔱 := ET) hi
        (hn₁.symm.trans (hmap.trans hn₂)))
  -- So `ℂ^ι₁` is the symplectic slice at both points.
  let _ := characterRotationAction χ₁
  have := smulCommClass_characterRotationAction χ₁
  let τ := Representation.ofDistribMulAction ℝ S (EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₁)
  have hτ (g : S) (z) : τ g z = weightRotation (fun k ↦ Complex.arg (χ₁ k g)) z :=
    characterRotationAction_smul_def χ₁ g z
  let j := j₂ ∘ₗ (weightReindex e).toLinearMap
  have hj (z) : j z = j₂ (weightReindex e z) := rfl
  have hjτ (g : S) (z) : j (τ g z) = mfderiv I₂ I₂ (fun y : P₂ ↦ (g : G) • y) x₂ (j z) := by
    have hθ : (fun k ↦ Complex.arg (χ₁ k g)) ∘ e.symm = fun k ↦ Complex.arg (χ₂ k g) :=
      funext fun k ↦ by rw [comp_apply, ← he, e.apply_symm_apply]
    rw [hj, hj, hτ, weightReindex_weightRotation, hθ, hjS₂]
  exact h₁.exists_continuousLinearEquiv_of_slice h₂ hS₁ hS₂ hST.isCompact (τ := τ)
    (stdSymplecticForm (V := EuclideanSpace ℝ ι₁)).nondegenerate.1
    (fun g z ↦ (congrArg j₁ (hτ g z)).trans (hjS₁ g z)) hjτ hjσ₁
    (fun z w ↦ (hjσ₂ _ _).trans (stdSymplecticForm_weightReindex e z w)) hjG₁
    (fun ξ z ↦ hjG₂ ξ _) hjC₁ fun u hu ↦ by
      obtain ⟨z, hz⟩ := hjC₂ u hu
      exact ⟨(weightReindex e).symm z, by rwa [hj, ContinuousLinearEquiv.apply_symm_apply]⟩

/-- **The tangent spaces are determined by the moment image.** Let a Lie group `G` with a
homomorphism `π` onto a compact torus `T` act on `P₁` and `P₂`, and let `(σ₁, μ₁)` and `(σ₂, μ₂)`
make them presentations of compact connected symplectic toric orbifolds. Let `x₁ ∈ P₁` and
`x₂ ∈ P₂` have the same stabilizer in `G` and the same moment value, near which the images of `μ₁`
and `μ₂` agree. Then some linear isomorphism `A : T_{x₁} P₁ ≃ T_{x₂} P₂` pulls `σ₂` back to `σ₁`,
sends `ξ_{P₁}(x₁)` to `ξ_{P₂}(x₂)` for every `ξ ∈ 𝔤`, and intertwines the tangent representations
of the stabilizer. -/
theorem exists_continuousLinearEquiv_of_range_eventuallyEq [I.Boundaryless] [CompactSpace T]
    [I₁.Boundaryless] [I₂.Boundaryless]
    [CompactSpace (orbitRel.Quotient π.ker P₁)] [PreconnectedSpace (orbitRel.Quotient π.ker P₁)]
    [CompactSpace (orbitRel.Quotient π.ker P₂)] [PreconnectedSpace (orbitRel.Quotient π.ker P₂)]
    (h₁ : σ₁.IsToricOrbifoldPresentation I π μ₁) (h₂ : σ₂.IsToricOrbifoldPresentation I π μ₂)
    {x₁ : P₁} {x₂ : P₂} (hstab : stabilizer G x₁ = stabilizer G x₂) (hμ : μ₁ x₁ = μ₂ x₂)
    (hrange : (range fun y ↦ (LinearMap.toContinuousLinearMap (μ₁ y) : StrongDual ℝ ET))
      =ᶠ[𝓝 (LinearMap.toContinuousLinearMap (μ₁ x₁) : StrongDual ℝ ET)]
        range fun y ↦ (LinearMap.toContinuousLinearMap (μ₂ y) : StrongDual ℝ ET)) :
    ∃ A : TangentSpace I₁ x₁ ≃L[ℝ] TangentSpace I₂ x₂,
      (∀ v w, σ₂.eval₂ x₂ (A v) (A w) = σ₁.eval₂ x₁ v w) ∧
      (∀ ξ : GroupLieAlgebra I G, A (InfinitesimalAction.fundamental I G I₁ P₁ ξ x₁) =
        InfinitesimalAction.fundamental I G I₂ P₂ ξ x₂) ∧
      ∀ g ∈ stabilizer G x₁, ∀ v, A (mfderiv I₁ I₁ (fun y : P₁ ↦ g • y) x₁ v) =
        mfderiv I₂ I₂ (fun y : P₂ ↦ g • y) x₂ (A v) := by
  refine h₁.exists_continuousLinearEquiv_of_map_nhds_eq h₂ hstab ?_
  rw [h₁.map_nhds_eq_nhdsWithin_range, h₂.map_nhds_eq_nhdsWithin_range, ← hμ]
  exact nhdsWithin_eq_iff_eventuallyEqSet.2 hrange

/-! ### Local isomorphisms over open subsets of the moment polytope -/

/-- **An equivariant local isomorphism contains full preimages.** Let `Φ` be a partial
diffeomorphism between presentations of compact connected symplectic toric orbifolds over the same
`π : G → T`, `T` compact, which is `G`-equivariant and intertwines the moment maps on its source.
Then for every `x` in the source of `Φ` there is an open neighbourhood `W` of `μ₁ x` in `𝔱*` whose
preimages `μ₁⁻¹(W)` and `μ₂⁻¹(W)` lie in the source and in the target of `Φ`. -/
theorem exists_isOpen_preimage_subset_source_target [I.Boundaryless] [CompactSpace T]
    [I₁.Boundaryless] [I₂.Boundaryless]
    [CompactSpace (orbitRel.Quotient π.ker P₁)] [PreconnectedSpace (orbitRel.Quotient π.ker P₁)]
    [CompactSpace (orbitRel.Quotient π.ker P₂)] [PreconnectedSpace (orbitRel.Quotient π.ker P₂)]
    (h₁ : σ₁.IsToricOrbifoldPresentation I π μ₁) (h₂ : σ₂.IsToricOrbifoldPresentation I π μ₂)
    (Φ : PartialDiffeomorph I₁ I₂ P₁ P₂ ∞)
    (hΦG : ∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x)
    (hΦμ : ∀ x ∈ Φ.source, μ₂ (Φ x) = μ₁ x) {x : P₁} (hx : x ∈ Φ.source) :
    ∃ W : Set (StrongDual ℝ ET), IsOpen W ∧
      (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ ET) ∈ W ∧
      (fun y ↦ (LinearMap.toContinuousLinearMap (μ₁ y) : StrongDual ℝ ET)) ⁻¹' W ⊆ Φ.source ∧
      (fun y ↦ (LinearMap.toContinuousLinearMap (μ₂ y) : StrongDual ℝ ET)) ⁻¹' W ⊆ Φ.target :=
  Φ.toOpenPartialHomeomorph.exists_isOpen_preimage_subset_source_target hΦG
    (fun x hx ↦ congrArg LinearMap.toContinuousLinearMap (hΦμ x hx))
    (fun hU hUg _ hx ↦ let ⟨W, hW, hWU⟩ := h₁.exists_isOpen_preimage_eq_of_smul_mem hU hUg
      ⟨W, hW, hWU.ge hx, hWU.le⟩)
    (fun hU hUg _ hy ↦ let ⟨W, hW, hWU⟩ := h₂.exists_isOpen_preimage_eq_of_smul_mem hU hUg
      ⟨W, hW, hWU.ge hy, hWU.le⟩) hx

/-- **Toric orbifold presentations with the same moment image are locally isomorphic over it.** Let
a compact Lie group `G` with a homomorphism `π` onto a torus `T` act on `P₁` and `P₂`, and let
`(σ₁, μ₁)` and `(σ₂, μ₂)` make them presentations of compact connected symplectic toric orbifolds.
Let `x₁ ∈ P₁` and `x₂ ∈ P₂` have the same stabilizer in `G` and the same moment value `c`, near
which the images of `μ₁` and `μ₂` agree. Then there is a `G`-equivariant partial diffeomorphism `Φ`
from `P₁` to `P₂` with `Φ x₁ = x₂`, which pulls `σ₂` back to `σ₁` and satisfies `μ₂ ∘ Φ = μ₁` on its
source, and an open neighbourhood `W` of `c` in `𝔱*` whose preimages `μ₁⁻¹(W)` and `μ₂⁻¹(W)` lie in
the source and in the target of `Φ`.

The stabilizers are a separate hypothesis: the moment image determines the Lie algebra of the image
of `G_{x₁}` in `T`, but not the finite group `G_{x₁} ∩ ker π`, whose order over the relative
interior of a facet is the label of the facet. -/
theorem exists_partialDiffeomorph_of_range_eventuallyEq [I.Boundaryless] [CompactSpace G]
    [I₁.Boundaryless] [I₂.Boundaryless]
    [CompactSpace (orbitRel.Quotient π.ker P₁)] [PreconnectedSpace (orbitRel.Quotient π.ker P₁)]
    [CompactSpace (orbitRel.Quotient π.ker P₂)] [PreconnectedSpace (orbitRel.Quotient π.ker P₂)]
    (h₁ : σ₁.IsToricOrbifoldPresentation I π μ₁) (h₂ : σ₂.IsToricOrbifoldPresentation I π μ₂)
    {x₁ : P₁} {x₂ : P₂} (hstab : stabilizer G x₁ = stabilizer G x₂) (hμ : μ₁ x₁ = μ₂ x₂)
    (hrange : (range fun y ↦ (LinearMap.toContinuousLinearMap (μ₁ y) : StrongDual ℝ ET))
      =ᶠ[𝓝 (LinearMap.toContinuousLinearMap (μ₁ x₁) : StrongDual ℝ ET)]
        range fun y ↦ (LinearMap.toContinuousLinearMap (μ₂ y) : StrongDual ℝ ET)) :
    ∃ Φ : PartialDiffeomorph I₁ I₂ P₁ P₂ ∞, x₁ ∈ Φ.source ∧ Φ x₁ = x₂ ∧
      (∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x) ∧
      IsSymplecticMapOn σ₁ σ₂ Φ Φ.source ∧ (∀ x ∈ Φ.source, μ₂ (Φ x) = μ₁ x) ∧
      ∃ W : Set (StrongDual ℝ ET), IsOpen W ∧
        (LinearMap.toContinuousLinearMap (μ₁ x₁) : StrongDual ℝ ET) ∈ W ∧
        (fun y ↦ (LinearMap.toContinuousLinearMap (μ₁ y) : StrongDual ℝ ET)) ⁻¹' W ⊆ Φ.source ∧
        (fun y ↦ (LinearMap.toContinuousLinearMap (μ₂ y) : StrongDual ℝ ET)) ⁻¹' W ⊆ Φ.target := by
  have : CompactSpace T := h₁.surjective_hom.compactSpace h₁.contMDiff_hom.continuous
  obtain ⟨A, hA, hAG, hAS⟩ :=
    h₁.exists_continuousLinearEquiv_of_range_eventuallyEq h₂ hstab hμ hrange
  obtain ⟨Φ, hx, hΦx, hΦG, hΦσ, hΦμ⟩ :=
    h₁.exists_partialDiffeomorph_apply_eq h₂ hstab hμ A hAS hAG hA
  exact ⟨Φ, hx, hΦx, hΦG, hΦσ, hΦμ,
    h₁.exists_isOpen_preimage_subset_source_target h₂ Φ hΦG hΦμ hx⟩

end TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation
