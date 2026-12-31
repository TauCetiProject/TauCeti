/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Horizontal.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative
public import TauCeti.Topology.FiberBundle.Associated.Section
import TauCeti.Geometry.Manifold.FiberBundle.Associated.Section
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.LeftAction
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The induced covariant derivative on the total space of the principal bundle

Let `A` be a connection form on a smooth principal `G`-bundle `P → B` and let `F` be a
finite-dimensional representation of `G`. The form `A` induces a covariant derivative `∇` on the
associated bundle `P ×_G F` (`TauCeti.AssociatedBundle.covariantDerivative`). A section `σ` of
`P ×_G F` is the same as a function `u : P → F` with `u(p · g) = g⁻¹ • u(p)`, through
`σ(b) = [p, u(p)]` (`TauCeti.AssociatedBundle.sectionFunction`). This file describes `∇σ` through
`u`. For a tangent vector `w` of `P` at `p`,

`∇σ (dπ w) = [p, du(w) + A(w)_F u(p)]`

(`TauCeti.AssociatedBundle.covariantDerivative_apply_mfderiv_proj`), where `ξ ↦ ξ_F` is the
infinitesimal action of the Lie algebra. On a horizontal vector, `A(w) = 0`, this is `[p, du(w)]`
(`TauCeti.AssociatedBundle.covariantDerivative_apply_mfderiv_proj_of_mem_horizontalDistribution`),
so `∇σ = 0` exactly when `du` vanishes on horizontal vectors
(`TauCeti.AssociatedBundle.covariantDerivative_eq_zero_iff`).

## Main results

* `MDifferentiableAt.mvfderiv_sectionFunction_rightFundamentalVectorField`: the derivative of the
  representing function along a fundamental vector field.
* `TauCeti.AssociatedBundle.covariantDerivative_apply_mfderiv_proj`: the covariant derivative of a
  section in terms of its representing function.
* `TauCeti.AssociatedBundle.covariantDerivative_apply_mfderiv_proj_of_mem_horizontalDistribution`:
  the same along horizontal vectors.
* `TauCeti.AssociatedBundle.covariantDerivative_eq_zero_iff`: a section is parallel exactly when its
  representing function has derivative zero on horizontal vectors.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §5 (tensorial forms and covariant differentiation), and Chapter III, §1 (connections
  in associated vector bundles).
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  §11.8 and §11.10 (connections induced on associated bundles, and their covariant derivatives).
-/

public section

noncomputable section

open Bundle Manifold MulOpposite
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
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  [FiniteDimensional ℝ F] [SMulCommClass G ℝ F] [ContMDiffSMul IG 𝓘(ℝ, F) 1 G F]

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] [FiniteDimensional ℝ F] in
/-- **The vertical derivative of the representing function.** The representing function `u` of a
section of `P ×_G F` has derivative `-ξ_F u(x)` along the fundamental vector field of `ξ`. -/
theorem _root_.MDifferentiableAt.mvfderiv_sectionFunction_rightFundamentalVectorField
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
        (hσ.mvfderiv_sectionFunction_rightFundamentalVectorField ξ)))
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

end TauCeti.AssociatedBundle
