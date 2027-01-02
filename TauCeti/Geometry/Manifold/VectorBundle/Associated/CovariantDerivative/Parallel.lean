/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Group
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Smooth
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.Scalar
public import TauCeti.Topology.FiberBundle.Associated.Section
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Extension
import TauCeti.Geometry.Manifold.FiberBundle.Associated.Section
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.TotalSpace
import TauCeti.Geometry.Manifold.VectorBundle.Associated.Section
import TauCeti.Topology.VectorBundle.Associated.Section

/-!
# Parallel sections of associated bundles are the holonomy invariants

Let `A` be a connection form on a smooth principal `G`-bundle `P → B` and let `F` be a
finite-dimensional representation of `G`. The form `A` induces a covariant derivative `∇` on the
associated bundle `P ×_G F` (`TauCeti.AssociatedBundle.covariantDerivative`). A section `σ` of
`P ×_G F` is the same as a function `u : P → F` with `u(p · g) = g⁻¹ • u(p)`, through
`σ(b) = [p, u(p)]` (`TauCeti.AssociatedBundle.sectionFunction`). This file determines the parallel
sections, those with `∇σ = 0`: they are the sections for which `du` vanishes on horizontal vectors
(`TauCeti.AssociatedBundle.covariantDerivative_eq_zero_iff`).

The smooth parallel sections form a vector space (`TauCeti.AssociatedBundle.parallelSections`),
over every complete field of scalars commuting with the action of `G`: over `ℝ` always, and over `ℂ`
for a complex representation. For every Lie group `G` and every base, the holonomy group of `A` at
`x₀` fixes the value `u(x₀)` of a parallel section
(`TauCeti.AssociatedBundle.holonomyGroup_le_stabilizer_evalParallelSections`). Now assume that the
model space of `G` is complete, which is automatic when `G` is finite-dimensional. Over a connected
Banach base without boundary and for a smooth action, evaluation of `u` at a point `x₀` of the total
space then identifies the parallel sections with the vectors of `F` fixed by the holonomy group of
`A` at `x₀` (`TauCeti.AssociatedBundle.range_evalParallelSections`,
`TauCeti.AssociatedBundle.parallelSectionsEquivInvariants`). No invariant inner product on `F` is
needed, so orthogonal and unitary representations are special cases.

Equivalently, under the same assumptions, a vector `v` of `F` is the value at `x₀` of a parallel
section exactly when the holonomy group at `x₀` is contained in the stabilizer of `v`
(`TauCeti.AssociatedBundle.exists_evalParallelSections_eq_iff`). The value of a parallel section
does not change along horizontal lifts
(`TauCeti.AssociatedBundle.evalParallelSections_horizontalLift`), and at `x₀ · g` it is `g⁻¹` times
the value at `x₀` (`TauCeti.AssociatedBundle.evalParallelSections_op_smul`).

For the adjoint representation this is the description of the parallel sections of the adjoint
bundle in
`TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative.Parallel.Holonomy`.

## Main definitions

* `TauCeti.AssociatedBundle.parallelSections 𝕜 A`: the `𝕜`-vector space of smooth sections `σ` of
  `P ×_G F` with `∇σ = 0`.
* `TauCeti.AssociatedBundle.evalParallelSections 𝕜 A x₀`: the value at `x₀` of the representing
  function of a parallel section, as a linear map.
* `TauCeti.AssociatedBundle.parallelSectionsEquivInvariants`: evaluation at `x₀` as a linear
  isomorphism from the parallel sections onto the vectors fixed by the holonomy group at `x₀`.

## Main results

* `TauCeti.AssociatedBundle.holonomyGroup_le_stabilizer_evalParallelSections`: the holonomy group at
  `x₀` fixes the value at `x₀` of every parallel section.
* `TauCeti.AssociatedBundle.evalParallelSections_injective`: over a connected base and for a
  complete group model, a parallel section is determined by its value at `x₀`.
* `TauCeti.AssociatedBundle.range_evalParallelSections`: the values at `x₀` of the parallel sections
  are the vectors fixed by the holonomy group at `x₀`.
* `TauCeti.AssociatedBundle.exists_evalParallelSections_eq_iff`: `v` is the value at `x₀` of a
  parallel section exactly when the holonomy group at `x₀` stabilizes `v`.
* `TauCeti.AssociatedBundle.finrank_parallelSections_eq`: the dimension of the space of parallel
  sections.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §§3–4 (parallel displacement and the holonomy group) and §5 (tensorial forms and
  covariant differentiation), and Chapter III, §1 (connections in associated vector bundles).
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  §11.8 and §11.10 (connections induced on associated bundles, and their covariant derivatives).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite
open scoped ContDiff Manifold

namespace TauCeti.AssociatedBundle

open PrincipalBundle

variable {B G F : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [DistribMulAction G F] [ContinuousSMul G F]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  [FiniteDimensional ℝ F] [SMulCommClass G ℝ F] [ContMDiffSMul IG 𝓘(ℝ, F) 1 G F]
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-! ### The space of parallel sections and its evaluation at a point -/

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAlgebra ℝ 𝕜]
  [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] [SMulCommClass G 𝕜 F] [FiniteDimensional 𝕜 F]

variable (𝕜) in
/-- The space of **parallel sections** of the associated bundle `P ×_G F`: the smooth sections `σ`
with `∇σ = 0`, for the covariant derivative `∇` induced by `A`. It is a vector space over every
complete normed field `𝕜` over `ℝ` for which the action of `G` on `F` is linear. -/
def parallelSections (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) :
    Submodule 𝕜 Cₛ^∞⟮IB; F, AssociatedBundle G P F⟯ where
  carrier := {σ | ∀ b, covariantDerivative A σ b = 0}
  add_mem' {σ τ} hσ hτ b :=
    ((covariantDerivative A).isCovariantDerivativeOnUniv.add σ.mdifferentiableAt
      τ.mdifferentiableAt).trans ((congrArg₂ (· + ·) (hσ b) (hτ b)).trans (add_zero _))
  zero_mem' b := (covariantDerivative A).isCovariantDerivativeOnUniv.zero
  smul_mem' c σ hσ b := ContinuousLinearMap.ext fun v ↦
    (congrArg (fun τ : ∀ y, AssociatedBundle G P F y ↦ covariantDerivative A τ b v)
      (ContMDiffSection.coe_smul_of_normedAlgebra c σ)).trans
      ((covariantDerivative_const_smul A σ.mdifferentiableAt c v).trans
        ((congrArg (c • ·) (DFunLike.congr_fun (hσ b) v)).trans (smul_zero c)))

/-- A smooth section is parallel when its covariant derivative vanishes at every point. -/
@[simp]
theorem mem_parallelSections {σ : Cₛ^∞⟮IB; F, AssociatedBundle G P F⟯} :
    σ ∈ parallelSections 𝕜 A ↔ ∀ b, covariantDerivative A σ b = 0 :=
  Iff.rfl

variable (𝕜) in
/-- **Evaluation of the parallel sections at a point** `x₀` of the total space: the linear map
sending a parallel section `σ` of `P ×_G F` to the vector `v` of `F` with `σ(b₀) = [x₀, v]`, where
`b₀` is the base point of `x₀`. -/
def evalParallelSections (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (x₀ : ManifoldTotalSpace G P) :
    parallelSections (F := F) 𝕜 A →ₗ[𝕜] F where
  toFun σ := sectionFunction (σ : Cₛ^∞⟮IB; F, AssociatedBundle G P F⟯)
    ((ManifoldTotalSpace.homeomorph G P).symm x₀)
  map_add' σ τ := sectionFunction_add
    (σ : Cₛ^∞⟮IB; F, AssociatedBundle G P F⟯) (τ : Cₛ^∞⟮IB; F, AssociatedBundle G P F⟯) _
  map_smul' c σ :=
    (congrArg (fun τ : ∀ y, AssociatedBundle G P F y ↦
        sectionFunction τ ((ManifoldTotalSpace.homeomorph G P).symm x₀))
      (ContMDiffSection.coe_smul_of_normedAlgebra c
        (σ : Cₛ^∞⟮IB; F, AssociatedBundle G P F⟯))).trans (sectionFunction_const_smul c _ _)

/-- Evaluation of a parallel section at `x₀` is the value at `x₀` of its representing function. -/
@[simp]
theorem evalParallelSections_apply (x₀ : ManifoldTotalSpace G P)
    (σ : parallelSections (F := F) 𝕜 A) :
    evalParallelSections 𝕜 A x₀ σ =
      sectionFunction (σ : Cₛ^∞⟮IB; F, AssociatedBundle G P F⟯)
        ((ManifoldTotalSpace.homeomorph G P).symm x₀) :=
  (rfl)

/-- **Change of the point of the fibre**: the value of a parallel section at `x₀ · g` is `g⁻¹` times
its value at `x₀`. -/
theorem evalParallelSections_op_smul (x₀ : ManifoldTotalSpace G P) (g : G)
    (σ : parallelSections (F := F) 𝕜 A) :
    evalParallelSections 𝕜 A (op g • x₀) σ = g⁻¹ • evalParallelSections 𝕜 A x₀ σ :=
  (evalParallelSections_apply _ σ).trans ((sectionFunction_homeomorph_symm_op_smul _ x₀ g).trans
    (congrArg (g⁻¹ • ·) (evalParallelSections_apply x₀ σ).symm))

/-! ### Parallel sections and the holonomy group -/

/-- A smooth section of `P ×_G F` is parallel exactly when the derivative of its representing
function vanishes on every horizontal vector. -/
theorem mem_parallelSections_iff_mfderiv_apply_eq_zero (hA : IsConnectionForm A)
    {σ : Cₛ^∞⟮IB; F, AssociatedBundle G P F⟯} :
    σ ∈ parallelSections 𝕜 A ↔
      ∀ x, ∀ w ∈ horizontalDistribution A x, mfderiv (IB.prod IG) 𝓘(ℝ, F)
        (fun y ↦ sectionFunction σ ((ManifoldTotalSpace.homeomorph G P).symm y)) x w = 0 :=
  mem_parallelSections.trans (covariantDerivative_eq_zero_iff hA
    (σ.mdifferentiable_sectionFunction (by simp)))

/-- The parallel sections are the kernel of the induced covariant derivative, as an operator on
smooth sections (`CovariantDerivative.smoothCovariantDerivative`). -/
theorem mem_parallelSections_iff_smoothCovariantDerivative_eq_zero [FiniteDimensional ℝ EB]
    [ContMDiffSMul IG 𝓘(ℝ, F) ∞ G F] (hA : IsConnectionForm A)
    {σ : Cₛ^∞⟮IB; F, AssociatedBundle G P F⟯} :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := F) hA ⊤
    σ ∈ parallelSections 𝕜 A ↔
      (covariantDerivative (F := F) A).smoothCovariantDerivative σ = 0 := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := F) hA ⊤
  simp only [mem_parallelSections, ContMDiffSection.ext_iff,
    CovariantDerivative.coe_smoothCovariantDerivative, ContMDiffSection.coe_zero, Pi.zero_apply]

/-- **Parallel sections are invariant under parallel transport**: a parallel section takes the same
value at every point of the horizontal lift `TauCeti.PrincipalBundle.horizontalLift` of a path
through `x₀` as at `x₀`. -/
theorem evalParallelSections_horizontalLift (hA : IsConnectionForm A) (γ : ℝ → B) (s : ℝ)
    (x₀ : ManifoldTotalSpace G P) (t : ℝ) (σ : parallelSections (F := F) 𝕜 A) :
    evalParallelSections 𝕜 A (horizontalLift A γ s x₀ t) σ = evalParallelSections 𝕜 A x₀ σ := by
  rw [evalParallelSections_apply, evalParallelSections_apply]
  exact apply_horizontalLift_of_mfderiv_apply_eq_zero A γ s x₀
    (f := fun y ↦ sectionFunction (σ : Cₛ^∞⟮IB; F, AssociatedBundle G P F⟯)
      ((ManifoldTotalSpace.homeomorph G P).symm y))
    (ContMDiffSection.mdifferentiable_sectionFunction _ (by simp))
    ((mem_parallelSections_iff_mfderiv_apply_eq_zero hA).1 σ.property) t

/-- **The holonomy group fixes the values of parallel sections**: the holonomy group of `A` at `x₀`
is contained in the stabilizer of the value at `x₀` of every parallel section of `P ×_G F`. -/
theorem holonomyGroup_le_stabilizer_evalParallelSections (hA : IsConnectionForm A)
    (x₀ : ManifoldTotalSpace G P) (σ : parallelSections (F := F) 𝕜 A) :
    holonomyGroup A x₀ ≤ MulAction.stabilizer G (evalParallelSections 𝕜 A x₀ σ) := by
  rw [holonomyGroup_def, Subgroup.closure_le, evalParallelSections_apply]
  exact fun h hh ↦ MulAction.mem_stabilizer_iff.2 (MDifferentiable.smul_apply_eq_of_mem_holonomySet
    (IF := 𝓘(ℝ, F))
    (u := fun y ↦ sectionFunction (σ : Cₛ^∞⟮IB; F, AssociatedBundle G P F⟯)
      ((ManifoldTotalSpace.homeomorph G P).symm y))
    (ContMDiffSection.mdifferentiable_sectionFunction _ (by simp))
    ((mem_parallelSections_iff_mfderiv_apply_eq_zero hA).1 σ.property)
    (sectionFunction_homeomorph_symm_op_smul _ x₀) hh)

variable [CompleteSpace EG] [PreconnectedSpace B]

/-- **A parallel section is determined by its value at one point** of the total space, over a
preconnected base. -/
theorem evalParallelSections_injective (hA : IsConnectionForm A) (x₀ : ManifoldTotalSpace G P) :
    Injective (evalParallelSections (F := F) 𝕜 A x₀) := by
  intro σ τ h
  rw [evalParallelSections_apply, evalParallelSections_apply] at h
  have hu := hA.eq_of_apply_eq_of_mfderiv_apply_eq_zero (IF := 𝓘(ℝ, F)) (x₀ := x₀)
    (u := fun y ↦ sectionFunction (σ : Cₛ^∞⟮IB; F, AssociatedBundle G P F⟯)
      ((ManifoldTotalSpace.homeomorph G P).symm y))
    (u' := fun y ↦ sectionFunction (τ : Cₛ^∞⟮IB; F, AssociatedBundle G P F⟯)
      ((ManifoldTotalSpace.homeomorph G P).symm y))
    (ContMDiffSection.mdifferentiable_sectionFunction _ (by simp))
    (ContMDiffSection.mdifferentiable_sectionFunction _ (by simp))
    ((mem_parallelSections_iff_mfderiv_apply_eq_zero hA).1 σ.property)
    ((mem_parallelSections_iff_mfderiv_apply_eq_zero hA).1 τ.property)
    (sectionFunction_homeomorph_symm_op_smul _) (sectionFunction_homeomorph_symm_op_smul _) h
  exact Subtype.ext (ContMDiffSection.coe_injective (sectionFunction_injective
    ((ManifoldTotalSpace.homeomorph G P).symm.surjective.injective_comp_right hu)))

variable [BoundarylessManifold IB B] [CompleteSpace EB] [ContMDiffSMul IG 𝓘(ℝ, F) ∞ G F]

/-- **The holonomy principle.** Over a connected Banach base without boundary, a vector `v` of the
representation `F` is the value at `x₀` of a parallel section of `P ×_G F` exactly when the
holonomy group of `A` at `x₀` is contained in the stabilizer of `v`. -/
theorem exists_evalParallelSections_eq_iff (hA : IsConnectionForm A) (x₀ : ManifoldTotalSpace G P)
    (v : F) :
    (∃ σ : parallelSections (F := F) 𝕜 A, evalParallelSections 𝕜 A x₀ σ = v) ↔
      holonomyGroup A x₀ ≤ MulAction.stabilizer G v := by
  constructor
  · rintro ⟨σ, rfl⟩
    exact holonomyGroup_le_stabilizer_evalParallelSections hA x₀ σ
  · intro hv
    -- Extend `v` to a smooth equivariant function `u` with derivative zero on horizontal vectors.
    obtain ⟨u, hus, hug, huA, hux₀⟩ := hA.exists_contMDiff_apply_eq_of_forall_smul_eq
      le_rfl (ContMDiffSMul.contMDiff_smul_const (I := IG) (I' := 𝓘(ℝ, F)) (n := ∞) v) fun h hh ↦
        MulAction.mem_stabilizer_iff.1 (hv (hA.mem_holonomyGroup.2 hh))
    obtain ⟨σ, hσ⟩ := hus.exists_contMDiffSection_sectionFunction_eq hug
    have hσu : (fun y ↦ sectionFunction σ ((ManifoldTotalSpace.homeomorph G P).symm y)) = u :=
      funext hσ
    refine ⟨⟨σ, (mem_parallelSections_iff_mfderiv_apply_eq_zero hA).2 fun x w hw ↦ ?_⟩, ?_⟩
    · rw [hσu]
      exact huA x w hw
    · rw [evalParallelSections_apply]
      exact (hσ x₀).trans hux₀

/-- **The parallel sections of an associated bundle are the holonomy invariants.** Over a connected
Banach base without boundary, the values at `x₀` of the parallel sections of `P ×_G F`
are exactly the vectors of `F` fixed by the holonomy group of `A` at `x₀`. -/
theorem range_evalParallelSections (hA : IsConnectionForm A) (x₀ : ManifoldTotalSpace G P) :
    LinearMap.range (evalParallelSections (F := F) 𝕜 A x₀) =
      (Representation.ofDistribMulAction 𝕜 (holonomyGroup A x₀) F).invariants := by
  ext v
  rw [LinearMap.mem_range, exists_evalParallelSections_eq_iff (𝕜 := 𝕜) hA x₀ v,
    ← MulAction.mem_fixedPoints_iff_le_stabilizer, MulAction.mem_fixedPoints,
    Representation.mem_invariants]
  simp only [Representation.ofDistribMulAction_apply_apply]

/-- **Evaluation identifies the parallel sections with the holonomy invariants.** Over a connected
Banach base without boundary, evaluation at a point `x₀` of the total space is a linear
isomorphism from the parallel sections of `P ×_G F` onto the vectors of `F` fixed by the holonomy
group of `A` at `x₀`. -/
def parallelSectionsEquivInvariants (hA : IsConnectionForm A) (x₀ : ManifoldTotalSpace G P) :
    parallelSections (F := F) 𝕜 A ≃ₗ[𝕜]
      (Representation.ofDistribMulAction 𝕜 (holonomyGroup A x₀) F).invariants :=
  (LinearEquiv.ofInjective _
    (evalParallelSections_injective (𝕜 := 𝕜) (F := F) hA x₀)).trans
    (LinearEquiv.ofEq _ _ (range_evalParallelSections hA x₀))

/-- The isomorphism of the parallel sections with the holonomy invariants is evaluation at `x₀`. -/
@[simp]
theorem coe_parallelSectionsEquivInvariants_apply (hA : IsConnectionForm A)
    (x₀ : ManifoldTotalSpace G P) (σ : parallelSections (F := F) 𝕜 A) :
    (parallelSectionsEquivInvariants hA x₀ σ : F) = evalParallelSections 𝕜 A x₀ σ := by
  simp only [parallelSectionsEquivInvariants, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    LinearEquiv.ofInjective_apply]

/-- The parallel section corresponding to a holonomy invariant `v` has the value `v` at `x₀`. -/
-- High priority, so that `simp` uses this before `evalParallelSections_apply`.
@[simp high]
theorem evalParallelSections_parallelSectionsEquivInvariants_symm (hA : IsConnectionForm A)
    (x₀ : ManifoldTotalSpace G P)
    (v : (Representation.ofDistribMulAction 𝕜 (holonomyGroup A x₀) F).invariants) :
    evalParallelSections 𝕜 A x₀ ((parallelSectionsEquivInvariants hA x₀).symm v) = (v : F) := by
  rw [← coe_parallelSectionsEquivInvariants_apply hA, LinearEquiv.apply_symm_apply]

/-- Over a connected Banach base without boundary, the space of parallel sections of
`P ×_G F` has the dimension of the space of vectors fixed by the holonomy group at a point. -/
theorem finrank_parallelSections_eq (hA : IsConnectionForm A) (x₀ : ManifoldTotalSpace G P) :
    Module.finrank 𝕜 (parallelSections (F := F) 𝕜 A) =
      Module.finrank 𝕜 (Representation.ofDistribMulAction 𝕜 (holonomyGroup A x₀) F).invariants :=
  (parallelSectionsEquivInvariants hA x₀).finrank_eq

/-- **Trivial holonomy makes evaluation surjective**: when the holonomy group at `x₀` is trivial,
every vector of `F` is the value at `x₀` of a parallel section of `P ×_G F`. -/
theorem evalParallelSections_surjective_of_holonomyGroup_eq_bot (hA : IsConnectionForm A)
    {x₀ : ManifoldTotalSpace G P} (h : holonomyGroup A x₀ = ⊥) :
    Surjective (evalParallelSections (F := F) 𝕜 A x₀) := fun v ↦
  (exists_evalParallelSections_eq_iff hA x₀ v).2 (h.trans_le bot_le)

end TauCeti.AssociatedBundle
