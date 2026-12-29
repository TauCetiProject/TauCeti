/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import TauCeti.Geometry.Manifold.ContMDiff.Pi
public import TauCeti.Geometry.Manifold.IsManifold.Pi

/-!
# Coordinate maps of finite products of manifolds

On a finite product `∀ i, M i` of manifolds, modelled on `ModelWithCorners.pi I`, the tangent space
at `x` is the product `∀ i, E i` of the model spaces of the factors. This file identifies the
derivatives of the two families of coordinate maps with the structure maps of this product:

* the coordinate projection `x ↦ x i` has derivative the projection `ContinuousLinearMap.proj i`
  (`TauCeti.mfderiv_apply`);
* the coordinate insertion `Function.update x i : M i → ∀ j, M j`, the inclusion of the
  coordinate fiber through `x`, has derivative the inclusion `ContinuousLinearMap.single i` of the
  `i`-th factor (`TauCeti.mfderiv_update`), so the slice `y ↦ f (update x i y)` of a map `f` on the
  product has derivative that of `f` composed with this inclusion (`TauCeti.mfderiv_comp_update`).

These are the finite-product analogues of Mathlib's `mfderiv_fst` and `mfderiv_prodMk_left`. They
read forms and vector fields on a product, such as the coordinate time forms of a torus, through
the factors. The smoothness of the coordinate insertions is `TauCeti.contMDiff_update`.

A map into the product has derivative the product of the derivatives of its components
(`TauCeti.hasMFDerivAt_pi`, `TauCeti.mfderiv_pi`), and so a product map `Pi.map f` has derivative
the product of the derivatives of its factors (`TauCeti.hasMFDerivAt_piMap`,
`TauCeti.mfderiv_piMap`). On `∀ i, E i`, read as the product of the model spaces `E i`, the
manifold derivative of a map into a normed space is its Fréchet derivative
(`TauCeti.hasMFDerivAt_pi_modelWithCornersSelf_iff`). Appending a differentiable component to a
differentiable family of maps into normed spaces with `Fin.snoc` gives a differentiable family
(`MDifferentiableAt.finSnoc`). A map on the product has vanishing derivative exactly when each of
its coordinate slices does (`TauCeti.mfderiv_eq_zero_iff_forall_mfderiv_comp_update_eq_zero`).

## Main declarations

* `TauCeti.hasMFDerivAt_apply`, `TauCeti.mfderiv_apply`: the derivative of a coordinate
  projection.
* `TauCeti.hasMFDerivAt_apply_fst`, `TauCeti.mfderiv_apply_fst`, `TauCeti.hasMFDerivAt_apply_snd`,
  `TauCeti.mfderiv_apply_snd`: on a finite product of product manifolds, the derivatives of the
  two entries of a coordinate.
* `TauCeti.hasMFDerivAt_update`, `TauCeti.mfderiv_update`: the derivative of a coordinate
  insertion.
* `TauCeti.mfderiv_comp_update`: the derivative of a coordinate slice.
* `TauCeti.hasMFDerivAt_pi`, `TauCeti.mfderiv_pi`: the derivative of a map into a product.
* `TauCeti.hasMFDerivAt_piMap`, `TauCeti.mfderiv_piMap`: the derivative of a product map.
* `TauCeti.injective_mfderiv_piMap`: a product map whose factors have injective derivatives at a
  point has injective derivative there.
* `TauCeti.hasMFDerivAt_pi_modelWithCornersSelf_iff`: on a finite product of normed spaces,
  manifold derivatives into a normed space are Fréchet derivatives.
* `MDifferentiableAt.finSnoc`: appending a differentiable component with `Fin.snoc`.
* `TauCeti.mfderiv_eq_zero_iff_forall_mfderiv_comp_update_eq_zero`: a derivative on a finite product
  vanishes exactly when the derivatives of its coordinate slices do.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Proposition 3.14 (the tangent space of a product manifold).
-/

public section

open Set Function
open scoped Manifold Topology

section FinSnoc

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  {k : ℕ} {E' : Fin (k + 1) → Type*} [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace 𝕜 (E' i)]
  {F : M → ∀ j : Fin k, E' j.castSucc} {g : M → E' (Fin.last k)}

/-- Appending a differentiable component `g` to a differentiable family `F` with `Fin.snoc` gives
a differentiable family. -/
theorem MDifferentiableAt.finSnoc {x : M}
    (hF : MDifferentiableAt I 𝓘(𝕜, ∀ j : Fin k, E' j.castSucc) F x)
    (hg : MDifferentiableAt I 𝓘(𝕜, E' (Fin.last k)) g x) :
    MDifferentiableAt I 𝓘(𝕜, ∀ i, E' i) (fun y ↦ Fin.snoc (α := E') (F y) (g y)) x := by
  refine mdifferentiableAt_pi_space.2 fun i ↦ ?_
  induction i using Fin.lastCases with
  | last => simpa using hg
  | cast j => simpa using mdifferentiableAt_pi_space.1 hF j

end FinSnoc

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {ι : Type*} [Fintype ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  {H : ι → Type*} [∀ i, TopologicalSpace (H i)] {I : ∀ i, ModelWithCorners 𝕜 (E i) (H i)}
  {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (H i) (M i)]

/-- The coordinate projection `x ↦ x i` of a finite product of manifolds has derivative the
projection `ContinuousLinearMap.proj i` of the product of the model spaces. -/
theorem hasMFDerivAt_apply (i : ι) (x : ∀ i, M i) :
    HasMFDerivAt (ModelWithCorners.pi I) (I i) (fun x : ∀ i, M i ↦ x i) x
      (ContinuousLinearMap.proj i) := by
  refine ⟨(continuous_apply i).continuousAt, ?_⟩
  -- Read in the extended charts at `x` and `x i`, the projection is the projection of the model
  -- spaces, on the target of the product chart.
  have h : writtenInExtChartAt (ModelWithCorners.pi I) (I i) x (fun x : ∀ i, M i ↦ x i)
      =ᶠ[𝓝[range (ModelWithCorners.pi I)] extChartAt (ModelWithCorners.pi I) x x]
        fun y ↦ y i := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := ModelWithCorners.pi I) x] with y hy
    rw [extChartAt_pi] at hy
    simp only [writtenInExtChartAt, extChartAt_pi, Function.comp_apply, PartialEquiv.pi_symm,
      PartialEquiv.pi_apply]
    exact (extChartAt (I i) (x i)).right_inv (hy i (mem_univ i))
  convert (hasFDerivAt_apply i _).hasFDerivWithinAt.congr_of_eventuallyEq h ?_ using 1
  · -- The tangent spaces are the model spaces, identified by `tangentSpaceCastModel`, which is
    -- the identity by definition.
    ext
    rfl
  · rw [writtenInExtChartAt, comp_apply, comp_apply, extChartAt_to_inv, extChartAt_pi]
    rfl

/-- The derivative of the coordinate projection `x ↦ x i` of a finite product of manifolds is the
projection `ContinuousLinearMap.proj i`. -/
@[simp]
theorem mfderiv_apply (i : ι) (x : ∀ i, M i) :
    mfderiv (ModelWithCorners.pi I) (I i) (fun x : ∀ i, M i ↦ x i) x = ContinuousLinearMap.proj i :=
  (hasMFDerivAt_apply i x).mfderiv

section Prod

variable {E' : ι → Type*} [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace 𝕜 (E' i)]
  {H' : ι → Type*} [∀ i, TopologicalSpace (H' i)] {J : ∀ i, ModelWithCorners 𝕜 (E' i) (H' i)}
  {N : ι → Type*} [∀ i, TopologicalSpace (N i)] [∀ i, ChartedSpace (H' i) (N i)]

/-- On a finite product `∀ i, M i × N i` of product manifolds, the first entry `x ↦ (x i).1` of the
`i`-th coordinate has derivative the first projection of the `i`-th coordinate of the product of
the model spaces. -/
theorem hasMFDerivAt_apply_fst (i : ι) (x : ∀ i, M i × N i) :
    HasMFDerivAt (ModelWithCorners.pi fun i ↦ (I i).prod (J i)) (I i)
      (fun x : ∀ i, M i × N i ↦ (x i).1) x
      (ContinuousLinearMap.fst 𝕜 (E i) (E' i) ∘L ContinuousLinearMap.proj i) :=
  (hasMFDerivAt_fst (x i)).comp x (hasMFDerivAt_apply i x)

/-- On a finite product `∀ i, M i × N i` of product manifolds, the second entry `x ↦ (x i).2` of
the `i`-th coordinate has derivative the second projection of the `i`-th coordinate of the product
of the model spaces. -/
theorem hasMFDerivAt_apply_snd (i : ι) (x : ∀ i, M i × N i) :
    HasMFDerivAt (ModelWithCorners.pi fun i ↦ (I i).prod (J i)) (J i)
      (fun x : ∀ i, M i × N i ↦ (x i).2) x
      (ContinuousLinearMap.snd 𝕜 (E i) (E' i) ∘L ContinuousLinearMap.proj i) :=
  (hasMFDerivAt_snd (x i)).comp x (hasMFDerivAt_apply i x)

/-- The derivative of the first entry `x ↦ (x i).1` of the `i`-th coordinate of a finite product of
product manifolds is the first projection of the `i`-th coordinate. -/
@[simp]
theorem mfderiv_apply_fst (i : ι) (x : ∀ i, M i × N i) :
    mfderiv (ModelWithCorners.pi fun i ↦ (I i).prod (J i)) (I i)
      (fun x : ∀ i, M i × N i ↦ (x i).1) x =
        ContinuousLinearMap.fst 𝕜 (E i) (E' i) ∘L ContinuousLinearMap.proj i :=
  (hasMFDerivAt_apply_fst i x).mfderiv

/-- The derivative of the second entry `x ↦ (x i).2` of the `i`-th coordinate of a finite product
of product manifolds is the second projection of the `i`-th coordinate. -/
@[simp]
theorem mfderiv_apply_snd (i : ι) (x : ∀ i, M i × N i) :
    mfderiv (ModelWithCorners.pi fun i ↦ (I i).prod (J i)) (J i)
      (fun x : ∀ i, M i × N i ↦ (x i).2) x =
        ContinuousLinearMap.snd 𝕜 (E i) (E' i) ∘L ContinuousLinearMap.proj i :=
  (hasMFDerivAt_apply_snd i x).mfderiv

end Prod

section Pi

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- A map into a finite product of manifolds has derivative the product of the derivatives of its
components. -/
theorem hasMFDerivAt_pi {f : N → ∀ i, M i} {y : N} {f' : ∀ i, TangentSpace J y →L[𝕜] E i}
    (hf : ∀ i, HasMFDerivAt J (I i) (fun z ↦ f z i) y (f' i)) :
    HasMFDerivAt J (ModelWithCorners.pi I) f y (ContinuousLinearMap.pi f') := by
  have hd : MDifferentiableAt J (ModelWithCorners.pi I) f y :=
    mdifferentiableAt_pi_iff.2 fun i ↦ (hf i).mdifferentiableAt
  -- Each component of `mfderiv f y` is the derivative of the corresponding component of `f`.
  have h : mfderiv J (ModelWithCorners.pi I) f y = ContinuousLinearMap.pi f' := by
    ext v
    funext i
    have h := mfderiv_comp (I' := ModelWithCorners.pi I) y
      (hasMFDerivAt_apply i (f y)).mdifferentiableAt hd
    rw [mfderiv_apply, Function.comp_def, (hf i).mfderiv] at h
    exact (DFunLike.congr_fun h v).symm
  exact h ▸ hd.hasMFDerivAt

/-- The derivative of a map into a finite product of manifolds is the product of the derivatives
of its components. -/
theorem mfderiv_pi {f : N → ∀ i, M i} {y : N}
    (hf : ∀ i, MDifferentiableAt J (I i) (fun z ↦ f z i) y) :
    mfderiv J (ModelWithCorners.pi I) f y =
      ContinuousLinearMap.pi fun i ↦ mfderiv J (I i) (fun z ↦ f z i) y :=
  (hasMFDerivAt_pi fun i ↦ (hf i).hasMFDerivAt).mfderiv

end Pi

/-- A product map `Pi.map f` of finite products of manifolds has derivative the product of the
derivatives of its factors, each applied to the corresponding component. -/
theorem hasMFDerivAt_piMap {E' : ι → Type*} [∀ i, NormedAddCommGroup (E' i)]
    [∀ i, NormedSpace 𝕜 (E' i)] {H' : ι → Type*} [∀ i, TopologicalSpace (H' i)]
    {I' : ∀ i, ModelWithCorners 𝕜 (E' i) (H' i)} {M' : ι → Type*} [∀ i, TopologicalSpace (M' i)]
    [∀ i, ChartedSpace (H' i) (M' i)] {f : ∀ i, M i → M' i} {x : ∀ i, M i}
    {f' : ∀ i, TangentSpace (I i) (x i) →L[𝕜] E' i}
    (hf : ∀ i, HasMFDerivAt (I i) (I' i) (f i) (x i) (f' i)) :
    HasMFDerivAt (ModelWithCorners.pi I) (ModelWithCorners.pi I') (Pi.map f) x
      (ContinuousLinearMap.piMap f') :=
  hasMFDerivAt_pi fun i ↦ (hf i).comp x (hasMFDerivAt_apply i x)

/-- The derivative of a product map `Pi.map f` of finite products of manifolds is the product of
the derivatives of its factors, each applied to the corresponding component. -/
theorem mfderiv_piMap {E' : ι → Type*} [∀ i, NormedAddCommGroup (E' i)]
    [∀ i, NormedSpace 𝕜 (E' i)] {H' : ι → Type*} [∀ i, TopologicalSpace (H' i)]
    {I' : ∀ i, ModelWithCorners 𝕜 (E' i) (H' i)} {M' : ι → Type*} [∀ i, TopologicalSpace (M' i)]
    [∀ i, ChartedSpace (H' i) (M' i)] {f : ∀ i, M i → M' i} {x : ∀ i, M i}
    (hf : ∀ i, MDifferentiableAt (I i) (I' i) (f i) (x i)) :
    mfderiv (ModelWithCorners.pi I) (ModelWithCorners.pi I') (Pi.map f) x =
      ContinuousLinearMap.piMap fun i ↦ mfderiv (I i) (I' i) (f i) (x i) :=
  (hasMFDerivAt_piMap fun i ↦ (hf i).hasMFDerivAt).mfderiv

/-- A product map `Pi.map f` of finite products of manifolds whose factors have injective
derivatives has injective derivative. -/
theorem injective_mfderiv_piMap {E' : ι → Type*} [∀ i, NormedAddCommGroup (E' i)]
    [∀ i, NormedSpace 𝕜 (E' i)] {H' : ι → Type*} [∀ i, TopologicalSpace (H' i)]
    {I' : ∀ i, ModelWithCorners 𝕜 (E' i) (H' i)} {M' : ι → Type*} [∀ i, TopologicalSpace (M' i)]
    [∀ i, ChartedSpace (H' i) (M' i)] {f : ∀ i, M i → M' i} {x : ∀ i, M i}
    (hf : ∀ i, MDifferentiableAt (I i) (I' i) (f i) (x i))
    (hinj : ∀ i, Function.Injective (mfderiv (I i) (I' i) (f i) (x i))) :
    Function.Injective (mfderiv (ModelWithCorners.pi I) (ModelWithCorners.pi I') (Pi.map f) x) := by
  rw [mfderiv_piMap hf]
  exact Function.Injective.piMap hinj

/-- The reindexing `x ↦ (j ↦ x (σ j))` of a finite product of manifolds along `σ : ι' → ι` has
derivative the same reindexing `Pi.compRightL` of the product of the model spaces. -/
theorem hasMFDerivAt_precomp {ι' : Type*} [Fintype ι'] (σ : ι' → ι) (x : ∀ i, M i) :
    HasMFDerivAt (ModelWithCorners.pi I) (ModelWithCorners.pi fun j ↦ I (σ j))
      (fun x : ∀ i, M i ↦ fun j ↦ x (σ j)) x (Pi.compRightL 𝕜 E σ) :=
  hasMFDerivAt_pi fun j ↦ hasMFDerivAt_apply (σ j) x

/-- The derivative of the reindexing `x ↦ (j ↦ x (σ j))` of a finite product of manifolds along
`σ : ι' → ι` is the same reindexing `Pi.compRightL` of the product of the model spaces. -/
@[simp]
theorem mfderiv_precomp {ι' : Type*} [Fintype ι'] (σ : ι' → ι) (x : ∀ i, M i) :
    mfderiv (ModelWithCorners.pi I) (ModelWithCorners.pi fun j ↦ I (σ j))
      (fun x : ∀ i, M i ↦ fun j ↦ x (σ j)) x = Pi.compRightL 𝕜 E σ :=
  (hasMFDerivAt_precomp σ x).mfderiv

variable [DecidableEq ι]

/-- The coordinate insertion `Function.update x i` has derivative the inclusion of the `i`-th
factor of the product of the model spaces. -/
theorem hasMFDerivAt_update (x : ∀ i, M i) (i : ι) (y : M i) :
    HasMFDerivAt (I i) (ModelWithCorners.pi I) (update x i) y
      (ContinuousLinearMap.single 𝕜 E i) := by
  refine ⟨(contMDiff_update (I := I) (n := 0) x i).continuous.continuousAt, ?_⟩
  -- Read in the charts at `y` and at `update x i y`, the insertion is the insertion
  -- `update c i` of the model spaces, where `c` is the image of `update x i y`.
  set c := extChartAt (ModelWithCorners.pi I) (update x i y) (update x i y)
  have h : writtenInExtChartAt (I i) (ModelWithCorners.pi I) y (update x i)
      =ᶠ[𝓝[range (I i)] extChartAt (I i) y y] update c i := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I i) y] with z hz
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp only [writtenInExtChartAt, comp_apply, extChartAt_pi, PartialEquiv.pi_apply,
        Pi.map_apply, update_self]
      exact (extChartAt (I j) y).right_inv hz
    · simp [writtenInExtChartAt, c, hj]
  convert (hasFDerivAt_update c _).hasFDerivWithinAt.congr_of_eventuallyEq h ?_ using 1
  · -- The tangent spaces are the model spaces, identified by `tangentSpaceCastModel`, which is
    -- the identity by definition, and the derivative of the insertion in Mathlib's
    -- `hasFDerivAt_update` is the inclusion `ContinuousLinearMap.single` written as a `pi` map.
    ext w j
    change Pi.single i w j = ContinuousLinearMap.pi (Pi.single i (.id 𝕜 (E i))) w j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]
  · funext j
    rcases eq_or_ne j i with rfl | hj
    · simp [writtenInExtChartAt, c]
    · simp [writtenInExtChartAt, c, hj]

/-- The derivative of the coordinate insertion `Function.update x i` is the inclusion of the `i`-th
factor of the product of the model spaces. -/
@[simp]
theorem mfderiv_update (x : ∀ i, M i) (i : ι) (y : M i) :
    mfderiv (I i) (ModelWithCorners.pi I) (update x i) y = ContinuousLinearMap.single 𝕜 E i :=
  (hasMFDerivAt_update x i y).mfderiv

/-- The slice `y ↦ f (update x i y)` through `x` in the direction of the `i`-th factor of a map on a
finite product of manifolds, differentiable at `x`, has derivative at `x i` the derivative of `f`
at `x` restricted to that factor by `ContinuousLinearMap.single`. -/
theorem mfderiv_comp_update {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] {f : (∀ i, M i) → N} {x : ∀ i, M i}
    (hf : MDifferentiableAt (ModelWithCorners.pi I) J f x) (i : ι) :
    mfderiv (I i) J (fun y ↦ f (update x i y)) (x i) =
      mfderiv (ModelWithCorners.pi I) J f x ∘L ContinuousLinearMap.single 𝕜 E i := by
  have h := mfderiv_comp_of_eq hf (hasMFDerivAt_update x i (x i)).mdifferentiableAt
    (update_eq_self i x)
  -- The base point `update x i (x i)` of the derivative of `f` occurs in the type of its tangent
  -- space, so `simp` cannot replace it by `x`; `rw` can.
  rwa [update_eq_self, mfderiv_update] at h

/-- A map on a finite product of manifolds, differentiable at `x`, has vanishing derivative there
exactly when each of its coordinate slices `y ↦ f (update x i y)` has vanishing derivative at
`x i`. This is the finite-product analogue of the vanishing of a derivative on `M × M'` through
its two slices. -/
theorem mfderiv_eq_zero_iff_forall_mfderiv_comp_update_eq_zero {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {f : (∀ i, M i) → N} {x : ∀ i, M i}
    (hf : MDifferentiableAt (ModelWithCorners.pi I) J f x) :
    mfderiv (ModelWithCorners.pi I) J f x = 0 ↔
      ∀ i, mfderiv (I i) J (fun y ↦ f (update x i y)) (x i) = 0 := by
  simp only [mfderiv_comp_update hf]
  refine ⟨fun h i ↦ by rw [h]; exact ContinuousLinearMap.zero_comp _, fun h ↦ ?_⟩
  -- A tangent vector of the product is the sum of its components, each inserted in its factor.
  refine ContinuousLinearMap.ext fun v ↦ ?_
  refine (ContinuousLinearMap.sum_comp_single (L := mfderiv (ModelWithCorners.pi I) J f x)
    (v := v)).symm.trans ?_
  -- Each summand is the slice derivative `h i`, evaluated through the tangent-space synonyms.
  exact Finset.sum_eq_zero fun i _ ↦ (DFunLike.congr_fun (h i) (v i)).trans rfl

section ModelSpace

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']

omit [DecidableEq ι] in
/-- On `∀ i, E i`, read as the finite product of the model spaces `E i`, manifold derivatives of
maps into a normed space are Fréchet derivatives: `f` has derivative `f'` for the product model
exactly when it has Fréchet derivative `f'`, the tangent spaces being identified with the model
spaces by `tangentSpaceCastModel`. -/
theorem hasMFDerivAt_pi_modelWithCornersSelf_iff {f : (∀ i, E i) → F'} {x : ∀ i, E i}
    {f' : (∀ i, E i) →L[𝕜] F'} :
    HasMFDerivAt (ModelWithCorners.pi fun i ↦ 𝓘(𝕜, E i)) 𝓘(𝕜, F') f x
      ((tangentSpaceCastModel 𝓘(𝕜, F') (f x)).symm.toContinuousLinearMap ∘L f' ∘L
        (tangentSpaceCastModel (ModelWithCorners.pi fun i ↦ 𝓘(𝕜, E i)) x).toContinuousLinearMap) ↔
      HasFDerivAt f f' x := by
  -- The extended chart of the product model at `x` is the identity, like that of each factor.
  have hext : extChartAt (ModelWithCorners.pi fun i ↦ 𝓘(𝕜, E i)) x = PartialEquiv.refl _ := by
    rw [extChartAt_pi]
    simp only [extChartAt_model_space_eq_id]
    exact PartialEquiv.pi_refl
  rw [HasMFDerivAt, writtenInExtChartAt, hext, extChartAt_model_space_eq_id,
    ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ]
  -- What remains differs from the claim only by the casts `tangentSpaceCastModel`, which are
  -- identities by definition, and by the continuity that a Fréchet derivative implies.
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.continuousAt, h⟩⟩

end ModelSpace

end TauCeti
