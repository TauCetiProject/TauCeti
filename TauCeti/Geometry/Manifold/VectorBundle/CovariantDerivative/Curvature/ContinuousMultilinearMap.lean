/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ContinuousMultilinearMap
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Flat
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Curvature of the induced connection on multilinear maps

Connections `∇` on vector bundles `V` and `W` induce a connection on the bundle of continuous
multilinear maps `(V x)^ι → W x` (`CovariantDerivative.continuousMultilinearMap`), by the
evaluation rule `(∇_v A)(s₁, …, sₖ) = ∇_v (A(s₁, …, sₖ)) - ∑ᵢ A(s₁, …, ∇_v sᵢ, …, sₖ)`. Its
curvature acts on the values as the curvature of `W` and on each argument as the curvature of `V`:

`(R(X, Y) A)(w₁, …, wₖ) = Rᵂ(X, Y) (A(w₁, …, wₖ)) - ∑ᵢ A(w₁, …, Rⱽ(X, Y) wᵢ, …, wₖ)`

(`CovariantDerivative.curvatureTensor_continuousMultilinearMap_apply`). For one argument this is
the same formula as for the induced Hom connection, `CovariantDerivative.curvatureTensor_hom_apply`.
No metric or torsion assumption is needed.

The proof expands both second covariant derivatives `∇_X ∇_Y A` and `∇_Y ∇_X A` by the evaluation
rule (`curvatureOperator_continuousMultilinearMap_apply`). The terms differentiating `A` once and
one argument once appear in both and cancel. So do the terms differentiating two different
arguments once each, since replacing `wᵢ` by `∇_X wᵢ` and `wⱼ` by `∇_Y wⱼ` gives the same family
in either order. The terms differentiating one argument twice give the curvature of `V`.

A parallel multilinear map therefore intertwines the curvatures,
`Rᵂ(u, v) (A(w₁, …, wₖ)) = ∑ᵢ A(w₁, …, Rⱽ(u, v) wᵢ, …, wₖ)`
(`CovariantDerivative.curvatureTensor_apply_of_continuousMultilinearMap_eq_zero`).

## Main results

* `CovariantDerivative.curvatureOperator_continuousMultilinearMap_apply`: the curvature identity
  on smooth sections and vector fields.
* `CovariantDerivative.curvatureTensor_continuousMultilinearMap_apply`: the same identity for the
  pointwise curvature tensor, on arbitrary fibre vectors.
* `CovariantDerivative.curvatureTensor_apply_of_continuousMultilinearMap_eq_zero`: a parallel
  multilinear map intertwines the curvatures of `V` and `W`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, GTM 176, Springer, 2018,
  Chapters 4 and 7 (induced connections on tensor bundles and their curvature).
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Chapter III
  (curvature of connections induced on tensor bundles).
-/

public noncomputable section

open Bundle FiberBundle Function VectorField
open scoped ContDiff Manifold

namespace CovariantDerivative

section Update

variable {P Q : Type*} [AddCommMonoid Q] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Splitting a double sum of twice updated families into its diagonal, where the second update
overwrites the first, and the rest. -/
private theorem sum_sum_update_update (B : (ι → P) → Q) (u a : ι → P) (c : ι → ι → P) :
    ∑ i, ∑ k, B (update (update u i (a i)) k (c i k)) =
      ∑ i, B (update u i (c i i)) +
        ∑ i, ∑ k, if k = i then 0 else B (update (update u i (a i)) k (c i k)) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h (k : ι) : B (update (update u i (a i)) k (c i k)) =
      (if k = i then B (update (update u i (a i)) k (c i k)) else 0) +
        (if k = i then 0 else B (update (update u i (a i)) k (c i k))) := by
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun k _ ↦ h k, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- Updating two different slots by `a` and `b` does not depend on which slot carries which
family. -/
private theorem sum_sum_ite_update_update_comm (B : (ι → P) → Q) (u a b : ι → P) :
    ∑ i, ∑ k, (if k = i then 0 else B (update (update u i (a i)) k (b k))) =
      ∑ i, ∑ k, (if k = i then 0 else B (update (update u i (b i)) k (a k))) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rcases eq_or_ne k i with rfl | hki
  · simp
  · simp only [hki, hki.symm, ↓reduceIte]
    rw [update_comm hki.symm]

end Update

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
  {A : Π x : M, ContinuousMultilinearMap ℝ (fun _ : ι ↦ V x) (W x)} {s : ι → Π x : M, V x}
  {X Y : Π x : M, TangentSpace I x}

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [FiniteDimensional ℝ F]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [Fintype ι] in
/-- Replacing one member of a family of smooth sections by a smooth section keeps it smooth. -/
private theorem contMDiff_update (hs : ∀ i, CMDiff ∞ (T% (s i))) {t : Π x : M, V x}
    (ht : CMDiff ∞ (T% t)) (i j : ι) : CMDiff ∞ (T% (update s i t j)) := by
  rcases eq_or_ne j i with rfl | hji
  · simpa using ht
  · simpa [hji] using hs j

omit [FiniteDimensional ℝ G] in
/-- Expand the covariant derivative along `X` of the covariant derivative along `Y` of a smooth
section of the bundle of multilinear maps, evaluated on a family of smooth sections. -/
private theorem continuousMultilinearMap_covariantDerivative_apply
    (hA : ContMDiff I (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : ι ↦ F) G)) ∞
      (fun x ↦ TotalSpace.mk' (ContinuousMultilinearMap ℝ (fun _ : ι ↦ F) G)
        (E := fun z ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ V z) (W z)) x (A x)))
    (hs : ∀ i, CMDiff ∞ (T% (s i))) (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    covV.continuousMultilinearMap ι covW
        (fun y ↦ covV.continuousMultilinearMap ι covW A y (Y y)) x (X x) (fun i ↦ s i x) =
      covW (fun y ↦ covW (fun z ↦ A z (fun i ↦ s i z)) y (Y y)) x (X x) -
        ∑ i, covW (fun y ↦ A y (fun j ↦ update s i (fun z ↦ covV (s i) z (Y z)) j y)) x (X x) -
        ∑ i, covW (fun y ↦ A y (fun j ↦ update s i (fun z ↦ covV (s i) z (X z)) j y)) x (Y x) +
        ∑ i, ∑ k, A x (update (update (fun j ↦ s j x) i (covV (s i) x (X x))) k
          (covV (update s i (fun z ↦ covV (s i) z (X z)) k) x (Y x))) := by
  set covM := covV.continuousMultilinearMap ι covW
  -- Evaluating a family of sections with one member replaced at a point.
  have update_apply_eq (σ : ι → Π x : M, V x) (i : ι) (t : Π x : M, V x) (y : M) :
      (fun j ↦ update σ i t j y) = update (fun j ↦ σ j y) i (t y) :=
    funext fun j ↦ apply_update (fun _ τ ↦ τ y) σ i t j
  have hB := covM.contMDiff_apply hY hA
  have hsd (y : M) (i : ι) : MDiffAt (T% (s i)) y := ((hs i) y).mdifferentiableAt (by simp)
  have hAs := hA.continuousMultilinearMap_bundle_apply hs
  have hupd (Z : Π x : M, TangentSpace I x) (hZ : CMDiff ∞ (T% Z)) (i : ι) :
      ∀ j, CMDiff ∞ (T% (update s i (fun z ↦ covV (s i) z (Z z)) j)) :=
    contMDiff_update hs (covV.contMDiff_apply hZ (hs i)) i
  -- At every point, `(∇_Y A)(s)` is `∇_Y (A s)` minus the terms differentiating one argument.
  have hBs : (fun y ↦ covM A y (Y y) (fun i ↦ s i y)) =
      (fun y ↦ covW (fun z ↦ A z (fun i ↦ s i z)) y (Y y)) -
        ∑ i, fun y ↦ A y (fun j ↦ update s i (fun z ↦ covV (s i) z (Y z)) j y) := by
    funext y
    rw [continuousMultilinearMap_apply covV covW ((hA y).mdifferentiableAt (by simp)) (hsd y)
      (Y y)]
    simp only [Pi.sub_apply, Finset.sum_apply, update_apply_eq]
  -- The arguments `(s₁, …, ∇_X sᵢ, …, sₖ)` form a family of smooth sections.
  have hBupd (i : ι) : covM A x (Y x) (update (fun j ↦ s j x) i (covV (s i) x (X x))) =
      covW (fun y ↦ A y (fun j ↦ update s i (fun z ↦ covV (s i) z (X z)) j y)) x (Y x) -
        ∑ k, A x (update (update (fun j ↦ s j x) i (covV (s i) x (X x))) k
          (covV (update s i (fun z ↦ covV (s i) z (X z)) k) x (Y x))) := by
    rw [← update_apply_eq s i (fun z ↦ covV (s i) z (X z)) x,
      continuousMultilinearMap_apply covV covW ((hA x).mdifferentiableAt (by simp))
        (fun j ↦ ((hupd X hX i j) x).mdifferentiableAt (by simp)) (Y x),
      update_apply_eq s i (fun z ↦ covV (s i) z (X z)) x]
  have hterm (i : ι) : MDiffAt (T% (fun y ↦
      A y (fun j ↦ update s i (fun z ↦ covV (s i) z (Y z)) j y))) x :=
    ((hA.continuousMultilinearMap_bundle_apply (hupd Y hY i)) x).mdifferentiableAt (by simp)
  have hsum : MDiffAt (T% (∑ i, fun y ↦
      A y (fun j ↦ update s i (fun z ↦ covV (s i) z (Y z)) j y))) x := by
    simpa only [Finset.sum_apply] using MDifferentiableAt.sum_section
      (t := fun i (y : M) ↦ A y (fun j ↦ update s i (fun z ↦ covV (s i) z (Y z)) j y))
      (s := Finset.univ) fun i _ ↦ hterm i
  rw [continuousMultilinearMap_apply covV covW ((hB x).mdifferentiableAt (by simp)) (hsd x) (X x),
    hBs, covW.isCovariantDerivativeOnUniv.sub
      (((covW.contMDiff_apply hY hAs) x).mdifferentiableAt (by simp)) hsum,
    covW.isCovariantDerivativeOnUniv.sum fun i _ ↦ hterm i]
  simp only [sub_apply, sum_apply, hBupd,
    Finset.sum_sub_distrib]
  abel

omit [FiniteDimensional ℝ G] in
/-- **Curvature of the induced connection on multilinear maps**, evaluated on smooth sections and
vector fields: `(R(X, Y) A)(s) = Rᵂ(X, Y) (A s) - ∑ᵢ A(s₁, …, Rⱽ(X, Y) sᵢ, …, sₖ)`. -/
theorem curvatureOperator_continuousMultilinearMap_apply
    (hA : ContMDiff I (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : ι ↦ F) G)) ∞
      (fun x ↦ TotalSpace.mk' (ContinuousMultilinearMap ℝ (fun _ : ι ↦ F) G)
        (E := fun z ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ V z) (W z)) x (A x)))
    (hs : ∀ i, CMDiff ∞ (T% (s i))) (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    curvatureOperator (covV.continuousMultilinearMap ι covW) X Y A x (fun i ↦ s i x) =
      curvatureOperator covW X Y (fun y ↦ A y (fun i ↦ s i y)) x -
        ∑ i, A x (update (fun j ↦ s j x) i (curvatureOperator covV X Y (s i) x)) := by
  set u : ι → V x := fun j ↦ s j x
  rw [curvatureOperator_apply, sub_apply, sub_apply,
    continuousMultilinearMap_covariantDerivative_apply covV covW hA hs hX hY,
    continuousMultilinearMap_covariantDerivative_apply covV covW hA hs hY hX,
    continuousMultilinearMap_apply covV covW ((hA x).mdifferentiableAt (by simp))
      (fun i ↦ ((hs i) x).mdifferentiableAt (by simp)),
    sum_sum_update_update, sum_sum_update_update]
  -- Off the diagonal, the second update only differentiates an undisturbed argument.
  have hoff (Z₁ Z₂ : Π x : M, TangentSpace I x) :
      (∑ i, ∑ k, if k = i then 0 else
        A x (update (update u i (covV (s i) x (Z₁ x))) k
          (covV (update s i (fun z ↦ covV (s i) z (Z₁ z)) k) x (Z₂ x)))) =
        ∑ i, ∑ k, if k = i then 0 else
          A x (update (update u i (covV (s i) x (Z₁ x))) k (covV (s k) x (Z₂ x))) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rcases eq_or_ne k i with rfl | hki
    · simp
    · simp only [hki, ↓reduceIte]
      rw [update_of_ne hki]
  rw [hoff X Y, hoff Y X,
    sum_sum_ite_update_update_comm (A x) u (fun i ↦ covV (s i) x (Y x))
      (fun i ↦ covV (s i) x (X x))]
  simp only [update_self, curvatureOperator_apply, ContinuousMultilinearMap.map_update_sub,
    Finset.sum_sub_distrib]
  abel

/-- **Curvature of the induced connection on multilinear maps.** The pointwise curvature tensor of
the connection induced on continuous multilinear maps acts on the values by the curvature of `W`
and on each argument by the curvature of `V`:
`(R(u, v) B)(w₁, …, wₖ) = Rᵂ(u, v) (B(w₁, …, wₖ)) - ∑ᵢ B(w₁, …, Rⱽ(u, v) wᵢ, …, wₖ)`. -/
@[simp]
theorem curvatureTensor_continuousMultilinearMap_apply (x : M) (u v : TangentSpace I x)
    (B : ContinuousMultilinearMap ℝ (fun _ : ι ↦ V x) (W x)) (w : ι → V x) :
    (covV.continuousMultilinearMap ι covW).curvatureTensor x u v B w =
      covW.curvatureTensor x u v (B w) -
        ∑ i, B (update w i (covV.curvatureTensor x u v (w i))) := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨A, hA, rfl⟩ := exists_contMDiff_section_eq
    (V := fun y ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ V y) (W y)) I
    (ContinuousMultilinearMap ℝ (fun _ : ι ↦ F) G) ∞ B
  choose s hs hsx using fun i ↦ exists_contMDiff_section_eq I F ∞ (w i)
  obtain rfl : w = fun i ↦ s i x := funext fun i ↦ (hsx i).symm
  rw [curvatureTensor_apply _ x hX hY hA,
    curvatureTensor_apply _ x hX hY (hA.continuousMultilinearMap_bundle_apply hs)]
  simp only [curvatureTensor_apply _ x hX hY (hs _)]
  exact curvatureOperator_continuousMultilinearMap_apply covV covW hA hs hX hY x

/-- **A parallel multilinear map intertwines the curvatures.** If the field `A` of continuous
multilinear maps is smooth and parallel on an open neighbourhood `U` of `x`, then
`Rᵂ(u, v) (A(w₁, …, wₖ)) = ∑ᵢ A(w₁, …, Rⱽ(u, v) wᵢ, …, wₖ)` at `x`. -/
theorem curvatureTensor_apply_of_continuousMultilinearMap_eq_zero {U : Set M} (hU : IsOpen U)
    {x : M} (hx : x ∈ U)
    (hA : ContMDiffOn I (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : ι ↦ F) G)) ∞
      (fun y ↦ TotalSpace.mk' (ContinuousMultilinearMap ℝ (fun _ : ι ↦ F) G)
        (E := fun z ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ V z) (W z)) y (A y)) U)
    (hpar : ∀ y ∈ U, covV.continuousMultilinearMap ι covW A y = 0) (u v : TangentSpace I x)
    (w : ι → V x) :
    covW.curvatureTensor x u v (A x w) =
      ∑ i, A x (update w i (covV.curvatureTensor x u v (w i))) := by
  have h := (covV.continuousMultilinearMap ι covW).curvatureTensor_apply_eq_zero_of_cov_eq_zero
    hU hx hA hpar u v
  rw [← sub_eq_zero, ← curvatureTensor_continuousMultilinearMap_apply, h,
    zero_apply]

end CovariantDerivative
