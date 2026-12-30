/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ScalarOneForm
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# The endomorphism connection of a connection twisted by a scalar one-form

Let `V` be a real vector bundle with a connection `∇`, let `J` be a field of endomorphisms of `V`
and `θ` a real one-form, and let `∇' = ∇ + θ ⊗ J` be the twisted connection
(`CovariantDerivative.smulRightOneForm`). On the endomorphisms of `V`, the induced connections
(`CovariantDerivative.hom`) differ by the commutator with `θ ⊗ J`:
`(∇'_v A) u = (∇_v A) u + θ(v) (J A u - A J u)`. So they agree on every endomorphism field that
commutes with `J` (`CovariantDerivative.hom_addOneForm_smulRightOneForm_apply`,
`CovariantDerivative.hom_addOneForm_smulRightOneForm`).

If `J` is moreover parallel for `∇`, the covariant derivatives of an endomorphism field commuting
with `J` again commute with `J` (`CovariantDerivative.hom_apply_comp_comm`), so the second
covariant derivatives
(`CovariantDerivative.secondCovariantDerivative_hom_addOneForm_smulRightOneForm`),
and hence the rough Laplacians, of such a field for `∇'` and for `∇` agree as well
(`CovariantDerivative.roughLaplacian_hom_addOneForm_smulRightOneForm`). They again commute with `J`
(`CovariantDerivative.roughLaplacian_hom_comp_comm`), so the comparison can be iterated.

For a complex vector bundle with `J` the multiplication by `i`, `∇'` is `∇ + i θ`, and the fields
commuting with `J` are the complex-linear endomorphisms. On the spinor bundle of a `Spinᶜ`
structure, changing the connection on the determinant line changes the spin connection in this
way, so the derivatives of a complex-linear bundle map, such as Clifford multiplication by a fixed
two-form, do not depend on that connection. This is what makes the constants in Taubes's
pointwise estimates for the large-parameter Seiberg–Witten equations independent of the solution.

## Main results

* `CovariantDerivative.hom_addOneForm_smulRightOneForm_apply`: `∇' A = ∇ A` at a point where `A`
  commutes with `J`, and `CovariantDerivative.hom_addOneForm_smulRightOneForm` if `A` commutes
  with `J` everywhere.
* `CovariantDerivative.hom_apply_comp_comm`: if `J` is parallel and `A` commutes with `J`, so does
  `∇_v A`.
* `CovariantDerivative.secondCovariantDerivative_hom_addOneForm_smulRightOneForm`: then
  `∇'²A = ∇²A`.
* `CovariantDerivative.roughLaplacian_hom_addOneForm_smulRightOneForm`: then `∇'*∇' A = ∇*∇ A`.
* `CovariantDerivative.secondCovariantDerivative_hom_comp_comm`,
  `CovariantDerivative.roughLaplacian_hom_comp_comm`: `∇²A(u, w)` and `∇*∇A` commute with `J`.
-/

public section

noncomputable section

open Bundle FiberBundle TauCeti
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)] [FiberBundle F V]
  [VectorBundle ℝ F V]

section Point

variable [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I]
  (cov : _root_.CovariantDerivative I F V)

/-- **Twisting by `θ ⊗ J` does not change the derivative of an endomorphism commuting with `J`.**
If `A` is differentiable at `x` and `A x` commutes with `J x`, then the connections induced on the
endomorphisms by `∇ + θ ⊗ J` and by `∇` agree on `A` at `x`. -/
theorem hom_addOneForm_smulRightOneForm_apply (θ : SmoothForm I M ℝ 1)
    (J : Π x : M, V x →L[ℝ] V x) {A : Π x : M, V x →L[ℝ] V x} {x : M}
    (hA : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (A y)) x)
    (hAJ : (A x).comp (J x) = (J x).comp (A x)) :
    (cov.addOneForm (smulRightOneForm θ J)).hom (cov.addOneForm (smulRightOneForm θ J)) A x =
      cov.hom cov A x := by
  ext v u
  have hu := DFunLike.congr_fun hAJ u
  simp only [ContinuousLinearMap.comp_apply] at hu
  rw [hom_apply_eq_extend _ _ hA, hom_apply_eq_extend _ _ hA, addOneForm_smulRightOneForm_apply,
    addOneForm_smulRightOneForm_apply, extend_apply_self, map_add, map_smul, hu]
  abel

/-- If the differentiable field `A` of endomorphisms commutes with `J` everywhere, then the
connections induced on the endomorphisms by `∇ + θ ⊗ J` and by `∇` agree on `A`. -/
theorem hom_addOneForm_smulRightOneForm (θ : SmoothForm I M ℝ 1) (J : Π x : M, V x →L[ℝ] V x)
    {A : Π x : M, V x →L[ℝ] V x}
    (hA : MDiff (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (A x)))
    (hAJ : ∀ x, (A x).comp (J x) = (J x).comp (A x)) :
    (cov.addOneForm (smulRightOneForm θ J)).hom (cov.addOneForm (smulRightOneForm θ J)) A =
      cov.hom cov A :=
  funext fun x ↦ hom_addOneForm_smulRightOneForm_apply cov θ J (hA x) (hAJ x)

/-- **The derivatives of an endomorphism commuting with a parallel `J` commute with `J`.** If `J`
is parallel at `x` for `∇` and the endomorphism field `A`, differentiable at `x`, commutes with
`J` everywhere, then `∇_v A` commutes with `J x` for every tangent vector `v` at `x`. -/
theorem hom_apply_comp_comm {A J : Π x : M, V x →L[ℝ] V x} {x : M}
    (hA : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (A y)) x)
    (hJ : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)) x)
    (hJp : cov.hom cov J x = 0) (hAJ : ∀ y, (A y).comp (J y) = (J y).comp (A y))
    (v : TangentSpace I x) :
    (cov.hom cov A x v).comp (J x) = (J x).comp (cov.hom cov A x v) := by
  ext u
  set s := extend F u
  have hs : MDiffAt (T% s) x := mdifferentiableAt_extend ..
  have hsx : s x = u := extend_apply_self ..
  have hJs := hJ.clm_bundle_apply hs
  have hAs := hA.clm_bundle_apply hs
  -- Differentiate `A (J s) = J (A s)` by the Leibniz rule; `J` is parallel at `x`.
  have hfun : (fun y ↦ A y (J y (s y))) = fun y ↦ J y (A y (s y)) :=
    funext fun y ↦ DFunLike.congr_fun (hAJ y) (s y)
  have h := congrArg (fun f ↦ cov f x v) hfun
  rw [covariantDerivative_clm_apply cov cov hA hJs,
    covariantDerivative_clm_apply_of_hom_eq_zero cov cov hJ hs hJp,
    covariantDerivative_clm_apply_of_hom_eq_zero cov cov hJ hAs hJp,
    covariantDerivative_clm_apply cov cov hA hs, map_add] at h
  have hx := DFunLike.congr_fun (hAJ x) (cov s x v)
  simp only [ContinuousLinearMap.comp_apply] at hx ⊢
  rw [hx, add_left_inj, hsx] at h
  exact h

end Point

section SecondDerivative

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [ContMDiffVectorBundle ∞ F V I]
  (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))

/-- **Twisting by `θ ⊗ J` does not change the second derivative of an endomorphism commuting with
`J`.** If `J` is a smooth field of endomorphisms parallel for `∇`, then for every smooth
endomorphism field `A` commuting with `J` the second covariant derivatives of `A` for the
connections induced by `∇ + θ ⊗ J` and by `∇` agree, for any connection `∇ᵀ` on the tangent
bundle. -/
theorem secondCovariantDerivative_hom_addOneForm_smulRightOneForm (θ : SmoothForm I M ℝ 1)
    {J : Π x : M, V x →L[ℝ] V x}
    (hJ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
    (hJp : ∀ x, cov.hom cov J x = 0) {A : Π x : M, V x →L[ℝ] V x}
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (A x)))
    (hAJ : ∀ y, (A y).comp (J y) = (J y).comp (A y)) :
    haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJ
    ((cov.addOneForm (smulRightOneForm θ J)).hom
        (cov.addOneForm (smulRightOneForm θ J))).secondCovariantDerivative covT A =
      (cov.hom cov).secondCovariantDerivative covT A := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJ
  set cov' := cov.addOneForm (smulRightOneForm θ J)
  have hdiff {B : Π x : M, V x →L[ℝ] V x}
      (hB : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
        (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (B x))) (x : M) :
      MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (B y)) x :=
    (hB x).mdifferentiableAt (by simp)
  -- The first derivatives of `A` agree everywhere.
  have h₁ : cov'.hom cov' A = cov.hom cov A :=
    hom_addOneForm_smulRightOneForm cov θ J (hdiff hA) hAJ
  have hA' : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) (∞ + 1)
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (A x)) := by
    simpa using hA
  funext x
  refine ((eq_secondCovariantDerivative_iff _ covT hA x _).2 fun Y hY u ↦ ?_).symm
  rw [secondCovariantDerivative_apply _ covT hA x hY u, h₁]
  -- The second derivatives differentiate `∇_Y A`, which again commutes with `J`.
  congr 1
  exact (DFunLike.congr_fun (hom_addOneForm_smulRightOneForm_apply cov θ J
    (hdiff ((cov.hom cov).contMDiff_apply hY hA') x)
    (hom_apply_comp_comm cov (hdiff hA x) (hdiff hJ x) (hJp x) hAJ (Y x))) u).symm

/-- **The second derivatives of an endomorphism commuting with a parallel `J` commute with `J`.**
If `J` is a smooth parallel field of endomorphisms and the smooth endomorphism field `A` commutes
with `J` everywhere, then so does `∇²A(u, w)` for all tangent vectors `u` and `w`. -/
theorem secondCovariantDerivative_hom_comp_comm {A J : Π x : M, V x →L[ℝ] V x}
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (A x)))
    (hJ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
    (hJp : ∀ x, cov.hom cov J x = 0) (hAJ : ∀ y, (A y).comp (J y) = (J y).comp (A y)) (x : M)
    (u w : TangentSpace I x) :
    ((cov.hom cov).secondCovariantDerivative covT A x u w).comp (J x) =
      (J x).comp ((cov.hom cov).secondCovariantDerivative covT A x u w) := by
  have hA' : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) (∞ + 1)
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (A x)) := by
    simpa using hA
  have hJd (y : M) := (hJ y).mdifferentiableAt (by simp)
  have h₁ (y : M) := hom_apply_comp_comm cov ((hA y).mdifferentiableAt (by simp)) (hJd y) (hJp y)
    hAJ
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  have h₂ := hom_apply_comp_comm cov
    (((cov.hom cov).contMDiff_apply hY hA' x).mdifferentiableAt (by simp)) (hJd x) (hJp x)
    (fun y ↦ h₁ y (Y y)) u
  rw [secondCovariantDerivative_apply _ covT hA x hY u, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.comp_sub, h₂, h₁ x]

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **Twisting by `θ ⊗ J` does not change the rough Laplacian of an endomorphism commuting with
`J`.** If `J` is a smooth field of endomorphisms parallel for `∇`, then for every smooth
endomorphism field `A` commuting with `J` the rough Laplacians of `A` for the connections induced
by `∇ + θ ⊗ J` and by `∇` agree, for any connection `∇ᵀ` on the tangent bundle. -/
theorem roughLaplacian_hom_addOneForm_smulRightOneForm (θ : SmoothForm I M ℝ 1)
    {J : Π x : M, V x →L[ℝ] V x}
    (hJ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
    (hJp : ∀ x, cov.hom cov J x = 0) {A : Π x : M, V x →L[ℝ] V x}
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (A x)))
    (hAJ : ∀ y, (A y).comp (J y) = (J y).comp (A y)) :
    haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJ
    ((cov.addOneForm (smulRightOneForm θ J)).hom
        (cov.addOneForm (smulRightOneForm θ J))).roughLaplacian covT A =
      (cov.hom cov).roughLaplacian covT A := by
  funext x
  rw [roughLaplacian_def, roughLaplacian_def,
    secondCovariantDerivative_hom_addOneForm_smulRightOneForm cov covT θ hJ hJp hA hAJ]

/-- **The rough Laplacian of an endomorphism commuting with a parallel `J` commutes with `J`.** -/
theorem roughLaplacian_hom_comp_comm {A J : Π x : M, V x →L[ℝ] V x}
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (A x)))
    (hJ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
    (hJp : ∀ x, cov.hom cov J x = 0) (hAJ : ∀ y, (A y).comp (J y) = (J y).comp (A y)) (x : M) :
    ((cov.hom cov).roughLaplacian covT A x).comp (J x) =
      (J x).comp ((cov.hom cov).roughLaplacian covT A x) := by
  rw [roughLaplacian_eq_sum _ covT _ x (stdOrthonormalBasis ℝ (TangentSpace I x)),
    ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, ContinuousLinearMap.finsetSum_comp,
    ContinuousLinearMap.comp_finsetSum]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦
    secondCovariantDerivative_hom_comp_comm cov covT hA hJ hJp hAJ x _ _)

end SecondDerivative

end CovariantDerivative
