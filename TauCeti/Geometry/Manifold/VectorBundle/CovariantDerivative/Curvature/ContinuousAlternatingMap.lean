/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ContinuousAlternatingMap
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContinuousMultilinearMap
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondCovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Trivial
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Flat
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Curvature of the induced connection on alternating maps

Connections `∇` on vector bundles `V` and `W` induce a connection on the bundle `⋀^ι(V, W)` of
continuous alternating maps `(V x)^ι → W x` (`CovariantDerivative.continuousAlternatingMap`), the
bundle of `W`-valued exterior forms on `V`. Its curvature `R^Λ` is the exterior curvature action:

`(R^Λ(u, v) B)(w₁, …, wₖ) = Rᵂ(u, v) (B(w₁, …, wₖ)) - ∑ᵢ B(w₁, …, Rⱽ(u, v) wᵢ, …, wₖ)`

(`CovariantDerivative.curvatureTensor_continuousAlternatingMap_apply`). The connection on
`⋀^ι(V, W)` is the restriction of the connection on all continuous multilinear maps
(`CovariantDerivative.toContinuousMultilinearMap_continuousAlternatingMap_apply`), so its curvature
is the restriction of theirs, `CovariantDerivative.curvatureTensor_continuousMultilinearMap_apply`.

For real differential forms, `V = TM` and `W` is the trivial line with its flat connection, which
contributes no curvature: `(R^Λ(u, v) B)(w₁, …, wₖ) = -∑ᵢ B(w₁, …, R(u, v) wᵢ, …, wₖ)`
(`CovariantDerivative.curvatureTensor_continuousAlternatingMap_trivial_apply`). Combined with the
Ricci identity, this commutes covariant derivatives of a form: for a torsion-free connection `∇ᵀ`
on the tangent bundle, the second covariant derivative of a smooth `W`-valued form `A` satisfies

`∇²A(u, v)(w) - ∇²A(v, u)(w) = Rᵂ(u, v) (A(w)) - ∑ᵢ A(w₁, …, Rⱽ(u, v) wᵢ, …, wₖ)`

(`secondCovariantDerivative_continuousAlternatingMap_sub_swap_apply_of_isTorsionFree`, in the
namespace `CovariantDerivative`). This is the curvature action entering the Weitzenböck formula
`Δ = ∇*∇ + ℛ` on forms, where `ℛ = -∑_{i,j} eⁱ ∧ ι_{eⱼ} R^Λ(eᵢ, eⱼ)`.

A parallel form intertwines the curvatures
(`CovariantDerivative.curvatureTensor_apply_of_continuousAlternatingMap_eq_zero`). For instance,
for a parallel scalar form `A` the operators `R(u, v)` act as derivations killing `A`:
`∑ᵢ A(w₁, …, R(u, v) wᵢ, …, wₖ) = 0`.

## Main results

* `CovariantDerivative.curvatureOperator_continuousAlternatingMap_apply`: the curvature identity on
  smooth sections and vector fields.
* `CovariantDerivative.curvatureTensor_continuousAlternatingMap_apply`: the curvature tensor of the
  induced connection on alternating maps.
* `CovariantDerivative.curvatureTensor_continuousAlternatingMap_trivial_apply`: the curvature tensor
  on forms with values in a trivial bundle.
* `CovariantDerivative.curvatureTensor_apply_of_continuousAlternatingMap_eq_zero`: a parallel
  alternating map intertwines the curvatures of `V` and `W`.
* `secondCovariantDerivative_continuousAlternatingMap_sub_swap_apply_of_isTorsionFree`, in the
  namespace `CovariantDerivative`: the Ricci identity for forms.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, GTM 176, Springer, 2018,
  Chapters 4 and 7 (induced connections on tensor bundles, their curvature and the Ricci
  identities).
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Chapter III
  (connections induced on exterior bundles).
* Y. Homma, *Bochner–Weitzenböck formulas and curvature actions on Riemannian manifolds*,
  Trans. Amer. Math. Soc. 358 (2006); arXiv:math/0307022 (the curvature action on forms in the
  Weitzenböck formula).
-/

public noncomputable section

open Bundle FiberBundle Function VectorField
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul ℝ (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (covV : CovariantDerivative I F V) (covW : CovariantDerivative I G W)
  [ContMDiffCovariantDerivative covV ∞] [ContMDiffCovariantDerivative covW ∞]
  {A : Π x : M, V x [⋀^ι]→L[ℝ] W x} {s : ι → Π x : M, V x}
  {X Y : Π x : M, TangentSpace I x}

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [FiniteDimensional ℝ G]
  [ContMDiffVectorBundle ∞ G W I] [DecidableEq ι] [ContMDiffCovariantDerivative covV ∞]
  [ContMDiffCovariantDerivative covW ∞] in
/-- The covariant derivative of a smooth section of the bundle of alternating maps along a smooth
vector field, read as a section of the bundle of multilinear maps, is the covariant derivative of
the section read in that bundle. -/
private theorem toContinuousMultilinearMap_continuousAlternatingMap_apply_eq
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F [⋀^ι]→L[ℝ] G)) ∞
      (fun x ↦ TotalSpace.mk' (F [⋀^ι]→L[ℝ] G) (E := fun z ↦ V z [⋀^ι]→L[ℝ] W z) x (A x)))
    (Z : Π x : M, TangentSpace I x) :
    (fun y ↦ (covV.continuousAlternatingMap ι covW A y (Z y)).toContinuousMultilinearMap) =
      fun y ↦ covV.continuousMultilinearMap ι covW
        (fun z ↦ (A z).toContinuousMultilinearMap) y (Z y) :=
  funext fun y ↦ toContinuousMultilinearMap_continuousAlternatingMap_apply covV covW
    ((hA y).mdifferentiableAt (by simp)) (Z y)

omit [FiniteDimensional ℝ G] in
/-- **Curvature of the induced connection on alternating maps**, evaluated on smooth sections and
vector fields: `(R(X, Y) A)(s) = Rᵂ(X, Y) (A s) - ∑ᵢ A(s₁, …, Rⱽ(X, Y) sᵢ, …, sₖ)`. -/
theorem curvatureOperator_continuousAlternatingMap_apply
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F [⋀^ι]→L[ℝ] G)) ∞
      (fun x ↦ TotalSpace.mk' (F [⋀^ι]→L[ℝ] G) (E := fun z ↦ V z [⋀^ι]→L[ℝ] W z) x (A x)))
    (hs : ∀ i, CMDiff ∞ (T% (s i))) (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    curvatureOperator (covV.continuousAlternatingMap ι covW) X Y A x (fun i ↦ s i x) =
      curvatureOperator covW X Y (fun y ↦ A y (fun i ↦ s i y)) x -
        ∑ i, A x (update (fun j ↦ s j x) i (curvatureOperator covV X Y (s i) x)) := by
  set covA := covV.continuousAlternatingMap ι covW
  have hA' : ContMDiff I (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : ι ↦ F) G)) ∞
      (fun y ↦ TotalSpace.mk' (ContinuousMultilinearMap ℝ (fun _ : ι ↦ F) G)
        (E := fun z ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ V z) (W z)) y
        (A y).toContinuousMultilinearMap) := fun y ↦ (hA y).toContinuousMultilinearMap_bundle
  -- Each covariant derivative of the alternating section agrees with the multilinear one.
  have hcomp {B : Π x : M, V x [⋀^ι]→L[ℝ] W x}
      (hB : ContMDiff I (I.prod 𝓘(ℝ, F [⋀^ι]→L[ℝ] G)) ∞
        (fun x ↦ TotalSpace.mk' (F [⋀^ι]→L[ℝ] G) (E := fun z ↦ V z [⋀^ι]→L[ℝ] W z) x (B x)))
      (v : TangentSpace I x) (w : ι → V x) :
      covA B x v w = covV.continuousMultilinearMap ι covW
        (fun z ↦ (B z).toContinuousMultilinearMap) x v w := by
    rw [← toContinuousMultilinearMap_continuousAlternatingMap_apply covV covW
      ((hB x).mdifferentiableAt (by simp)) v,
      ContinuousAlternatingMap.coe_toContinuousMultilinearMap]
  have h := curvatureOperator_continuousMultilinearMap_apply covV covW hA' hs hX hY x
  rw [curvatureOperator_apply, sub_apply, sub_apply, hcomp (covA.contMDiff_apply hY hA),
    hcomp (covA.contMDiff_apply hX hA), hcomp hA,
    toContinuousMultilinearMap_continuousAlternatingMap_apply_eq covV covW hA,
    toContinuousMultilinearMap_continuousAlternatingMap_apply_eq covV covW hA]
  rw [curvatureOperator_apply, sub_apply, sub_apply] at h
  simpa only [ContinuousAlternatingMap.coe_toContinuousMultilinearMap] using h

/-- **Curvature of the induced connection on alternating maps.** The pointwise curvature tensor of
the connection induced on continuous alternating maps acts on the values by the curvature of `W`
and on each argument by the curvature of `V`:
`(R(u, v) B)(w₁, …, wₖ) = Rᵂ(u, v) (B(w₁, …, wₖ)) - ∑ᵢ B(w₁, …, Rⱽ(u, v) wᵢ, …, wₖ)`. -/
@[simp]
theorem curvatureTensor_continuousAlternatingMap_apply (x : M) (u v : TangentSpace I x)
    (B : V x [⋀^ι]→L[ℝ] W x) (w : ι → V x) :
    (covV.continuousAlternatingMap ι covW).curvatureTensor x u v B w =
      covW.curvatureTensor x u v (B w) -
        ∑ i, B (update w i (covV.curvatureTensor x u v (w i))) := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨A, hA, rfl⟩ := exists_contMDiff_section_eq
    (V := fun y ↦ V y [⋀^ι]→L[ℝ] W y) I (F [⋀^ι]→L[ℝ] G) ∞ B
  choose s hs hsx using fun i ↦ exists_contMDiff_section_eq I F ∞ (w i)
  obtain rfl : w = fun i ↦ s i x := funext fun i ↦ (hsx i).symm
  have hAs : CMDiff ∞ (T% (fun y ↦ A y (fun i ↦ s i y))) :=
    hA.continuousAlternatingMap_bundle_apply hs
  rw [curvatureTensor_apply _ x hX hY hA, curvatureTensor_apply _ x hX hY hAs]
  simp only [curvatureTensor_apply _ x hX hY (hs _)]
  exact curvatureOperator_continuousAlternatingMap_apply covV covW hA hs hX hY x

/-- **Curvature on forms with values in a trivial bundle.** For the trivial connection on the
target, which is flat, the curvature of the induced connection on alternating maps only acts on the
arguments: `(R(u, v) B)(w₁, …, wₖ) = -∑ᵢ B(w₁, …, Rⱽ(u, v) wᵢ, …, wₖ)`. For `V = TM` and `G = ℝ`
this is the curvature of the connection induced on real differential forms. -/
theorem curvatureTensor_continuousAlternatingMap_trivial_apply (x : M) (u v : TangentSpace I x)
    (B : V x [⋀^ι]→L[ℝ] Bundle.Trivial M G x) (w : ι → V x) :
    (covV.continuousAlternatingMap ι (trivial (I := I) G)).curvatureTensor x u v B w =
      -∑ i, B (update w i (covV.curvatureTensor x u v (w i))) := by
  rw [curvatureTensor_continuousAlternatingMap_apply, curvatureTensor_trivial,
    LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply, zero_sub]

/-- **A parallel alternating map intertwines the curvatures.** If the field `A` of continuous
alternating maps is smooth and parallel on an open neighbourhood `U` of `x`, then
`Rᵂ(u, v) (A(w₁, …, wₖ)) = ∑ᵢ A(w₁, …, Rⱽ(u, v) wᵢ, …, wₖ)` at `x`. -/
theorem curvatureTensor_apply_of_continuousAlternatingMap_eq_zero {U : Set M} (hU : IsOpen U)
    {x : M} (hx : x ∈ U)
    (hA : ContMDiffOn I (I.prod 𝓘(ℝ, F [⋀^ι]→L[ℝ] G)) ∞
      (fun y ↦ TotalSpace.mk' (F [⋀^ι]→L[ℝ] G) (E := fun z ↦ V z [⋀^ι]→L[ℝ] W z) y (A y)) U)
    (hpar : ∀ y ∈ U, covV.continuousAlternatingMap ι covW A y = 0) (u v : TangentSpace I x)
    (w : ι → V x) :
    covW.curvatureTensor x u v (A x w) =
      ∑ i, A x (update w i (covV.curvatureTensor x u v (w i))) := by
  have h := (covV.continuousAlternatingMap ι covW).curvatureTensor_apply_eq_zero_of_cov_eq_zero
    hU hx (hA.of_le (by simp)) hpar u v
  rw [← sub_eq_zero, ← curvatureTensor_continuousAlternatingMap_apply, h,
    zero_apply]

/-- **The Ricci identity for forms.** For a torsion-free connection `∇ᵀ` on the tangent bundle and
a smooth field `A` of continuous alternating maps, the second covariant derivative of `A` commutes
up to the curvature action:
`∇²A(u, v)(w) - ∇²A(v, u)(w) = Rᵂ(u, v) (A(w)) - ∑ᵢ A(w₁, …, Rⱽ(u, v) wᵢ, …, wₖ)`. -/
theorem secondCovariantDerivative_continuousAlternatingMap_sub_swap_apply_of_isTorsionFree
    (covT : CovariantDerivative I E (TangentSpace I : M → Type _)) (ht : covT.IsTorsionFree)
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F [⋀^ι]→L[ℝ] G)) ∞
      (fun x ↦ TotalSpace.mk' (F [⋀^ι]→L[ℝ] G) (E := fun z ↦ V z [⋀^ι]→L[ℝ] W z) x (A x)))
    (x : M) (u v : TangentSpace I x) (w : ι → V x) :
    (covV.continuousAlternatingMap ι covW).secondCovariantDerivative covT A x u v w -
        (covV.continuousAlternatingMap ι covW).secondCovariantDerivative covT A x v u w =
      covW.curvatureTensor x u v (A x w) -
        ∑ i, A x (update w i (covV.curvatureTensor x u v (w i))) := by
  rw [← sub_apply, secondCovariantDerivative_sub_swap_of_isTorsionFree _
    covT ht hA, curvatureTensor_continuousAlternatingMap_apply]

end CovariantDerivative
