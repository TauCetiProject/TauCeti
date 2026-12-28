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
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.LeftAction
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Associated.Section
import TauCeti.Topology.VectorBundle.Associated.Section

/-!
# Parallel sections of associated bundles are the holonomy invariants

Let `A` be a connection form on a smooth principal `G`-bundle `P → B` and let `F` be a
finite-dimensional representation of `G`. The form `A` induces a covariant derivative `∇` on the
associated bundle `P ×_G F` (`TauCeti.AssociatedBundle.covariantDerivative`). A section `σ` of
`P ×_G F` is the same as a function `u : P → F` with `u(p · g) = g⁻¹ • u(p)`, through
`σ(b) = [p, u(p)]` (`TauCeti.AssociatedBundle.sectionFunction`). This file describes `∇σ` through
`u` and determines the parallel sections, those with `∇σ = 0`.

**The covariant derivative on the total space.** For a tangent vector `w` of `P` at `p`,

`∇σ (dπ w) = [p, du(w) + A(w)_F u(p)]`

(`TauCeti.AssociatedBundle.covariantDerivative_apply_mfderiv_proj`), where `ξ ↦ ξ_F` is the
infinitesimal action of the Lie algebra. On a horizontal vector, `A(w) = 0`, this is `[p, du(w)]`,
so `σ` is parallel exactly when `du` vanishes on horizontal vectors
(`TauCeti.AssociatedBundle.covariantDerivative_eq_zero_iff`).

**Parallel sections.** The smooth parallel sections form a vector space
(`TauCeti.AssociatedBundle.parallelSections`), over every complete field of scalars commuting with
the action of `G`: over `ℝ` always, and over `ℂ` for a complex representation. Over a connected
finite-dimensional base without boundary, evaluation of `u` at a point `x₀` of the total space
identifies them with the vectors of `F` fixed by the holonomy group of `A` at `x₀`
(`TauCeti.AssociatedBundle.range_evalParallelSections`,
`TauCeti.AssociatedBundle.parallelSectionsEquivInvariants`). No invariant inner product on `F` is
needed, so orthogonal and unitary representations are special cases.

Equivalently, a vector `v` of `F` is the value at `x₀` of a parallel section exactly when the
holonomy group at `x₀` is contained in the stabilizer of `v`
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

* `TauCeti.AssociatedBundle.covariantDerivative_apply_mfderiv_proj`: the covariant derivative of a
  section in terms of its representing function.
* `TauCeti.AssociatedBundle.covariantDerivative_eq_zero_iff`: a section is parallel exactly when its
  representing function has derivative zero on horizontal vectors.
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
open scoped ContDiff Manifold Topology
open TauCeti.ManifoldTotalSpace (proj)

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

/-! ### The covariant derivative in terms of the representing function -/

variable [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  [FiniteDimensional ℝ F] [SMulCommClass G ℝ F] [ContMDiffSMul IG 𝓘(ℝ, F) 1 G F]

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] [FiniteDimensional ℝ F] in
/-- **The vertical derivative of the representing function.** The representing function `u` of a
section of `P ×_G F` has derivative `-ξ_F u(x)` along the fundamental vector field of `ξ`. -/
theorem mvfderiv_sectionFunction_rightFundamentalVectorField
    {σ : ∀ y, AssociatedBundle G P F y} {x : ManifoldTotalSpace G P}
    (hσ : MDifferentiableAt (IB.prod IG) 𝓘(ℝ, F)
      (fun y ↦ sectionFunction σ ((ManifoldTotalSpace.homeomorph G P).symm y)) x)
    (ξ : GroupLieAlgebra IG G) :
    mvfderiv (IB.prod IG) (fun y ↦ sectionFunction σ ((ManifoldTotalSpace.homeomorph G P).symm y)) x
        (rightFundamentalVectorField (IB.prod IG) ξ x) =
      -fundamentalLinearMap IG G F ξ
        (sectionFunction σ ((ManifoldTotalSpace.homeomorph G P).symm x)) := by
  have horbit : MDifferentiableAt IG 𝓘(ℝ, F)
      (fun g : G ↦ g • sectionFunction σ ((ManifoldTotalSpace.homeomorph G P).symm x)) 1 :=
    (ContMDiffSMul.contMDiff_smul_const (I := IG) (I' := 𝓘(ℝ, F)) (n := 1) _).mdifferentiableAt
      one_ne_zero
  have h := mfderiv_rightFundamentalVectorField_of_apply_op_smul_eq_inv_smul hσ horbit
    (sectionFunction_homeomorph_symm_op_smul σ x) ξ
  exact (mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply _ x _).trans
    ((congrArg (NormedSpace.fromTangentSpace _) h).trans
      ((map_neg _ _).trans
        (congrArg Neg.neg (fundamentalLinearMap_apply_eq_fundamentalVectorField ξ _).symm)))

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

omit [PrincipalBundle G P] [ContinuousSMul G F] [FiniteDimensional ℝ F] in
/-- The infinitesimal action on `F` of the value of a connection form changes by `ξ_F` when the
fundamental vector field of `ξ` is added to the tangent vector. -/
private theorem fundamentalLinearMap_apply_add_rightFundamentalVectorField
    (hA : IsConnectionForm A) {x : ManifoldTotalSpace G P} (w : TangentSpace (IB.prod IG) x)
    (ξ : GroupLieAlgebra IG G) (f : F) :
    fundamentalLinearMap IG G F
        (A.val x ![w + rightFundamentalVectorField (IB.prod IG) ξ x]) f =
      fundamentalLinearMap IG G F (A.val x ![w]) f + fundamentalLinearMap IG G F ξ f := by
  -- The values of `A` lie in the model space `EG`, which is the Lie algebra by definition.
  let a : GroupLieAlgebra IG G := A.val x ![w]
  have hAw : A.val x ![w + rightFundamentalVectorField (IB.prod IG) ξ x] = a + ξ :=
    (ContinuousAlternatingMap.vecCons_add (A.val x) ![] _ _).trans
      (congrArg (A.val x ![w] + ·) (hA.apply_rightFundamentalVectorField x ξ))
  exact (LinearMap.congr_fun ((congrArg (fundamentalLinearMap IG G F) hAw).trans
    (map_add (fundamentalLinearMap IG G F) a ξ)) f).trans (LinearMap.add_apply _ _ _)

/-- **The induced covariant derivative on the total space.** Let `A` be a connection form, `σ` a
section of `P ×_G F` whose representing function `u` is differentiable at a point `p` of `P` over
`b`. For every tangent vector `w` of the total space at `p`,

`∇σ (dπ w) = [p, du(w) + A(w)_F u(p)]`,

where `ξ_F` is the infinitesimal action of `ξ` on `F`. -/
theorem covariantDerivative_apply_mfderiv_proj (hA : IsConnectionForm A)
    {σ : ∀ y, AssociatedBundle G P F y} {b : B} (p : P b)
    (hσ : MDifferentiableAt (IB.prod IG) 𝓘(ℝ, F)
      (fun y ↦ sectionFunction σ ((ManifoldTotalSpace.homeomorph G P).symm y))
      (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩))
    (w : TangentSpace (IB.prod IG) (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩)) :
    covariantDerivative A σ b
        (mfderiv (IB.prod IG) IB (proj G P) (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩) w) =
      mk G p (mvfderiv (IB.prod IG)
          (fun y ↦ sectionFunction σ ((ManifoldTotalSpace.homeomorph G P).symm y))
          (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩) w +
        fundamentalLinearMap IG G F (A.val (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩) ![w])
          (sectionFunction σ ⟨b, p⟩)) := by
  -- Choose a smooth local section `s` of `P` through `p`, and write `σ = [s, u ∘ s]`.
  obtain ⟨U, s, hU, hb, hs, rfl⟩ :=
    ManifoldTotalSpace.exists_contMDiffOn_section_apply_eq (F := G) (n := ∞) (IB := IB)
      (IF := IG) b p
  let S : B → ManifoldTotalSpace G P := fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩
  let u : ManifoldTotalSpace G P → F :=
    fun y ↦ sectionFunction σ ((ManifoldTotalSpace.homeomorph G P).symm y)
  have hS : MDifferentiableAt IB (IB.prod IG) S b :=
    (hs.contMDiffAt (hU.mem_nhds hb)).mdifferentiableAt (by simp)
  have huS (y : B) : u (S y) = sectionFunction σ ⟨y, s y⟩ :=
    congrArg (sectionFunction σ) ((ManifoldTotalSpace.homeomorph G P).symm_apply_apply _)
  -- The tangent vector `dπ w`, at the point `b = π p`.
  let v : TangentSpace IB b := mfderiv (IB.prod IG) IB (proj G P) (S b) w
  have hloc : covariantDerivative A σ b v = mk G (s b) (mvfderiv IB (u ∘ S) b v +
      fundamentalLinearMap IG G F (mpullback (F := EG) IB (IB.prod IG) S A.val b ![v])
        (u (S b))) :=
    covariantDerivative_apply_of_eventuallyEq_mk hA hS (hσ.comp b hS)
      (Filter.Eventually.of_forall fun y ↦
        ((congrArg (mk G (s y)) (huS y)).trans (mk_sectionFunction σ (s y))).symm) v
  -- The vector `w` is `ds (dπ w)` plus the value of a fundamental vector field.
  obtain ⟨ξ, hξ⟩ := exists_eq_mfderiv_add_rightFundamentalVectorField hS
    (Filter.Eventually.of_forall fun y ↦ ManifoldTotalSpace.proj_homeomorph G y (s y)) w
  have hdu : mvfderiv (IB.prod IG) u (S b) w =
      mvfderiv IB (u ∘ S) b v + -fundamentalLinearMap IG G F ξ (u (S b)) :=
    (congrArg (mvfderiv (IB.prod IG) u (S b)) hξ).trans
      ((map_add _ _ _).trans (congrArg₂ (· + ·) (mvfderiv_comp_apply b hσ hS v).symm
        (mvfderiv_sectionFunction_rightFundamentalVectorField hσ ξ)))
  have hAF : fundamentalLinearMap IG G F (A.val (S b) ![w]) (sectionFunction σ ⟨b, s b⟩) =
      fundamentalLinearMap IG G F (mpullback (F := EG) IB (IB.prod IG) S A.val b ![v])
          (u (S b)) +
        fundamentalLinearMap IG G F ξ (u (S b)) := by
    have hA₁ := congrArg (fun a : EG ↦ fundamentalLinearMap IG G F a (u (S b)))
      (mpullback_apply_one (F := EG) (I := IB) (I' := IB.prod IG) S A.val b v)
    rw [← huS b]
    exact (congrArg (fun z ↦ fundamentalLinearMap IG G F (A.val (S b) ![z]) (u (S b))) hξ).trans
      ((fundamentalLinearMap_apply_add_rightFundamentalVectorField hA _ ξ _).trans
        (congrArg (· + fundamentalLinearMap IG G F ξ (u (S b))) hA₁.symm))
  -- The two vertical contributions cancel.
  have key : ∀ d₁ d₂ f₁ f₂ f₃ : F, d₂ = d₁ + -f₃ → f₂ = f₁ + f₃ → d₁ + f₁ = d₂ + f₂ := by
    intro d₁ d₂ f₁ f₂ f₃ h₁ h₂
    rw [h₁, h₂]
    abel
  exact hloc.trans (congrArg (mk G (s b)) (key _ _ _ _ _ hdu hAF))

/-- **The induced covariant derivative along horizontal vectors.** For a horizontal vector `w` at a
point `p` of `P` and a section `σ` of `P ×_G F` with representing function `u`, `∇σ (dπ w)` is the
class `[p, du(w)]`. -/
theorem covariantDerivative_apply_mfderiv_proj_of_mem_horizontalDistribution
    (hA : IsConnectionForm A) {σ : ∀ y, AssociatedBundle G P F y} {b : B} (p : P b)
    (hσ : MDifferentiableAt (IB.prod IG) 𝓘(ℝ, F)
      (fun y ↦ sectionFunction σ ((ManifoldTotalSpace.homeomorph G P).symm y))
      (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩))
    {w : TangentSpace (IB.prod IG) (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩)}
    (hw : w ∈ horizontalDistribution A (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩)) :
    covariantDerivative A σ b
        (mfderiv (IB.prod IG) IB (proj G P) (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩) w) =
      mk G p (mvfderiv (IB.prod IG)
          (fun y ↦ sectionFunction σ ((ManifoldTotalSpace.homeomorph G P).symm y))
        (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩) w) := by
  have h : fundamentalLinearMap IG G F
      (A.val (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩) ![w]) = 0 :=
    -- The values of `A` lie in the model space `EG`, which is the Lie algebra by definition.
    (congrArg (fun ξ : EG ↦ fundamentalLinearMap IG G F ξ)
      (mem_horizontalDistribution.1 hw)).trans (map_zero (fundamentalLinearMap IG G F))
  refine (covariantDerivative_apply_mfderiv_proj hA p hσ w).trans (congrArg (mk G p) ?_)
  exact (congrArg (_ + ·) ((LinearMap.congr_fun h _).trans (LinearMap.zero_apply _))).trans
    (add_zero _)

/-- **Parallel sections are the horizontally constant ones.** For a connection form `A`, a section
`σ` of `P ×_G F` with differentiable representing function `u` has `∇σ = 0` exactly when the
derivative of `u` vanishes on every horizontal vector. -/
theorem covariantDerivative_eq_zero_iff (hA : IsConnectionForm A)
    {σ : ∀ y, AssociatedBundle G P F y}
    (hσ : MDifferentiable (IB.prod IG) 𝓘(ℝ, F)
      fun y : ManifoldTotalSpace G P ↦
        sectionFunction σ ((ManifoldTotalSpace.homeomorph G P).symm y)) :
    (∀ b, covariantDerivative A σ b = 0) ↔
      ∀ x, ∀ w ∈ horizontalDistribution A x, mfderiv (IB.prod IG) 𝓘(ℝ, F)
        (fun y ↦ sectionFunction σ ((ManifoldTotalSpace.homeomorph G P).symm y)) x w = 0 := by
  constructor
  · intro h x w hw
    obtain ⟨⟨b, p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective x
    have h₀ := (covariantDerivative_apply_mfderiv_proj_of_mem_horizontalDistribution hA p
      (hσ _) hw).symm.trans (DFunLike.congr_fun (h b) _)
    have h₁ := (mk_eq_zero_iff p _).1 h₀
    exact (NormedSpace.fromTangentSpace _).injective
      (((mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply _ _ w).symm.trans h₁).trans
        (map_zero _).symm)
  · intro h b
    let p : P b := (FiberBundle.homeomorphAt G P b).symm 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    -- Lift `v` to a horizontal vector `w` at `p`.
    obtain ⟨w, hw, hwv⟩ := hA.exists_mem_horizontalDistribution_mfderiv_proj_eq
      (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩) v
    have hdw : mvfderiv (IB.prod IG)
        (fun y ↦ sectionFunction σ ((ManifoldTotalSpace.homeomorph G P).symm y))
        (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩) w = 0 :=
      (mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply _ _ w).trans
        ((congrArg (NormedSpace.fromTangentSpace _) (h _ w hw)).trans (map_zero _))
    exact (congrArg (covariantDerivative A σ b) hwv).symm.trans
      ((covariantDerivative_apply_mfderiv_proj_of_mem_horizontalDistribution hA p (hσ _) hw).trans
        ((congrArg (mk G p) hdw).trans (mk_zero p)))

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

variable [ContMDiffSMul IG 𝓘(ℝ, F) ∞ G F]

/-- A smooth section of `P ×_G F` is parallel exactly when the derivative of its representing
function vanishes on every horizontal vector. -/
theorem mem_parallelSections_iff_mfderiv_apply_eq_zero (hA : IsConnectionForm A)
    {σ : Cₛ^∞⟮IB; F, AssociatedBundle G P F⟯} :
    σ ∈ parallelSections 𝕜 A ↔
      ∀ x, ∀ w ∈ horizontalDistribution A x, mfderiv (IB.prod IG) 𝓘(ℝ, F)
        (fun y ↦ sectionFunction σ ((ManifoldTotalSpace.homeomorph G P).symm y)) x w = 0 :=
  mem_parallelSections.trans (covariantDerivative_eq_zero_iff hA
    ((contMDiff_sectionFunction_coe σ).mdifferentiable (by simp)))

/-- The parallel sections are the kernel of the induced covariant derivative, as an operator on
smooth sections (`CovariantDerivative.smoothCovariantDerivative`). -/
theorem mem_parallelSections_iff_smoothCovariantDerivative_eq_zero [FiniteDimensional ℝ EB]
    (hA : IsConnectionForm A) {σ : Cₛ^∞⟮IB; F, AssociatedBundle G P F⟯} :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := F) hA ⊤
    σ ∈ parallelSections 𝕜 A ↔
      (covariantDerivative (F := F) A).smoothCovariantDerivative σ = 0 := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := F) hA ⊤
  refine mem_parallelSections.trans ⟨fun h ↦ ContMDiffSection.ext fun b ↦ ?_, fun h b ↦ ?_⟩
  · exact ((covariantDerivative A).smoothCovariantDerivative_apply σ b).trans (h b)
  · exact ((covariantDerivative A).smoothCovariantDerivative_apply σ b).symm.trans
      (DFunLike.congr_fun h b)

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
    ((contMDiff_sectionFunction_coe _).mdifferentiable (by simp))
    ((mem_parallelSections_iff_mfderiv_apply_eq_zero hA).1 σ.property) t

/-- **The holonomy group fixes the values of parallel sections**: the holonomy group of `A` at `x₀`
is contained in the stabilizer of the value at `x₀` of every parallel section of `P ×_G F`. -/
theorem holonomyGroup_le_stabilizer_evalParallelSections (hA : IsConnectionForm A)
    (x₀ : ManifoldTotalSpace G P) (σ : parallelSections (F := F) 𝕜 A) :
    holonomyGroup A x₀ ≤ MulAction.stabilizer G (evalParallelSections 𝕜 A x₀ σ) := by
  rw [holonomyGroup_def, Subgroup.closure_le, evalParallelSections_apply]
  exact fun h hh ↦ MulAction.mem_stabilizer_iff.2 (smul_apply_eq_of_mem_holonomySet
    (IF := 𝓘(ℝ, F))
    (u := fun y ↦ sectionFunction (σ : Cₛ^∞⟮IB; F, AssociatedBundle G P F⟯)
      ((ManifoldTotalSpace.homeomorph G P).symm y))
    ((contMDiff_sectionFunction_coe _).mdifferentiable (by simp))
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
    ((contMDiff_sectionFunction_coe _).mdifferentiable (by simp))
    ((contMDiff_sectionFunction_coe _).mdifferentiable (by simp))
    ((mem_parallelSections_iff_mfderiv_apply_eq_zero hA).1 σ.property)
    ((mem_parallelSections_iff_mfderiv_apply_eq_zero hA).1 τ.property)
    (sectionFunction_homeomorph_symm_op_smul _) (sectionFunction_homeomorph_symm_op_smul _) h
  refine Subtype.ext (ContMDiffSection.coe_injective (sectionFunction_injective ?_))
  funext q
  have hq := congrFun hu (ManifoldTotalSpace.homeomorph G P q)
  beta_reduce at hq
  rwa [Homeomorph.symm_apply_apply] at hq

variable [IB.Boundaryless] [FiniteDimensional ℝ EB]

/-- **The holonomy principle.** Over a connected finite-dimensional base without boundary, a vector
`v` of the representation `F` is the value at `x₀` of a parallel section of `P ×_G F` exactly when
the holonomy group of `A` at `x₀` is contained in the stabilizer of `v`. -/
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
      (IF := 𝓘(ℝ, F)) (v := v) fun h hh ↦
        MulAction.mem_stabilizer_iff.1 (hv (hA.mem_holonomyGroup.2 hh))
    obtain ⟨σ, hσ⟩ := exists_contMDiffSection_sectionFunction_eq hus hug
    have hσu : (fun y ↦ sectionFunction σ ((ManifoldTotalSpace.homeomorph G P).symm y)) = u :=
      funext hσ
    refine ⟨⟨σ, (mem_parallelSections_iff_mfderiv_apply_eq_zero hA).2 fun x w hw ↦ ?_⟩, ?_⟩
    · rw [hσu]
      exact huA x w hw
    · rw [evalParallelSections_apply]
      exact (hσ x₀).trans hux₀

/-- **The parallel sections of an associated bundle are the holonomy invariants.** Over a connected
finite-dimensional base without boundary, the values at `x₀` of the parallel sections of `P ×_G F`
are exactly the vectors of `F` fixed by the holonomy group of `A` at `x₀`. -/
theorem range_evalParallelSections (hA : IsConnectionForm A) (x₀ : ManifoldTotalSpace G P) :
    LinearMap.range (evalParallelSections (F := F) 𝕜 A x₀) =
      (Representation.ofDistribMulAction 𝕜 (holonomyGroup A x₀) F).invariants := by
  ext v
  rw [LinearMap.mem_range, exists_evalParallelSections_eq_iff (𝕜 := 𝕜) hA x₀ v,
    Representation.mem_invariants]
  -- The holonomy group acts on `F` as a subgroup of `G`.
  exact ⟨fun hv h ↦ (Representation.ofDistribMulAction_apply_apply h v).trans
      ((Subgroup.smul_def h v).trans (MulAction.mem_stabilizer_iff.1 (hv h.property))),
    fun hv h hh ↦ MulAction.mem_stabilizer_iff.2
      ((Subgroup.smul_def (⟨h, hh⟩ : holonomyGroup A x₀) v).symm.trans
        ((Representation.ofDistribMulAction_apply_apply (k := 𝕜) (⟨h, hh⟩ : holonomyGroup A x₀)
          v).symm.trans (hv ⟨h, hh⟩)))⟩

/-- **Evaluation identifies the parallel sections with the holonomy invariants.** Over a connected
finite-dimensional base without boundary, evaluation at a point `x₀` of the total space is a linear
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

/-- Over a connected finite-dimensional base without boundary, the space of parallel sections of
`P ×_G F` has the dimension of the space of vectors fixed by the holonomy group at a point. -/
theorem finrank_parallelSections_eq (hA : IsConnectionForm A) (x₀ : ManifoldTotalSpace G P) :
    Module.finrank 𝕜 (parallelSections (F := F) 𝕜 A) =
      Module.finrank 𝕜 (Representation.ofDistribMulAction 𝕜 (holonomyGroup A x₀) F).invariants :=
  (parallelSectionsEquivInvariants hA x₀).finrank_eq

/-- **Trivial holonomy gives a parallel frame**: when the holonomy group at `x₀` is trivial, every
vector of `F` is the value at `x₀` of a parallel section of `P ×_G F`. -/
theorem evalParallelSections_surjective_of_holonomyGroup_eq_bot (hA : IsConnectionForm A)
    {x₀ : ManifoldTotalSpace G P} (h : holonomyGroup A x₀ = ⊥) :
    Surjective (evalParallelSections (F := F) 𝕜 A x₀) := fun v ↦
  (exists_evalParallelSections_eq_iff hA x₀ v).2 (h.trans_le bot_le)

end TauCeti.AssociatedBundle
