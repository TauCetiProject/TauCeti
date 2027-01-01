/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Algebra.Monoid
public import TauCeti.Geometry.Manifold.Algebra.Pi
public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.InfinitePoints.Basic
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.NormedAlgebra
public import TauCeti.Topology.Algebra.PointTopology.Smooth.Group.Manifold
import TauCeti.Geometry.Lie.RestrictScalars
import TauCeti.Geometry.Manifold.Algebra.LieGroup
import TauCeti.Geometry.Manifold.ContMDiff.Pi
import TauCeti.Geometry.Manifold.ContMDiff.Pullback

/-!
# The infinite adelic points of a smooth affine group are a real Lie group

Let `K` be a number field and `G = Spec H` a smooth affine group over `K`; by Cartier's theorem
every affine group of finite type over `K` is smooth. The group `G(K_∞)` of points over the
infinite adeles `K_∞ = ∏_{w | ∞} K_w` is the product of the groups `G(K_w)` over the infinite
places `w` of `K`. Each `G(K_w)` is an analytic Lie group over `K_w`, hence over `ℝ`, so `G(K_∞)`
is an analytic real Lie group. Its topology is the point topology.

The atlas is canonical: it consists of products of analytic charts of the groups `G(K_w)`. The
manifold structure is characterized by the evaluations: a map from a real manifold to `G(K_∞)` is
`C^r` exactly when, for every `h ∈ H` and every `w`, the `w`-component of its value at `h` is a
`C^r` function (`TauCeti.AdelicPoints.contMDiff_infinitePoints_iff_apply`).

With this structure, smooth functions on the archimedean component of the adelic points make
sense, among them the test functions `TauCeti.LieTestFunction` on `G(K_∞)` and the adelic test
functions `TauCeti.AdelicTestFunction` on `G(K_∞) × G(𝔸_{K,f})`.

## Main definitions

* `TauCeti.AdelicPoints.infinitePointsModel`: the real model with corners of `G(K_∞)`.
* `TauCeti.AdelicPoints.instChartedSpaceInfinitePoints`: the charts on `G(K_∞)`.
* `BialgHom.mapInfinitePoints`: the smooth homomorphism `∏_w G'(K_w) → ∏_w G(K_w)` given by a
  homomorphism `G' → G` of smooth affine groups.

## Main results

* `TauCeti.AdelicPoints.instLieGroupInfiniteLocalPoints`: `G(K_w)` is a real Lie group.
* `TauCeti.AdelicPoints.instLieGroupPiInfiniteLocalPoints`: `∏_w G(K_w)` is a real Lie group of
  every order of smoothness.
* `TauCeti.AdelicPoints.instLieGroupInfinitePoints`: `G(K_∞)` is a real Lie group.
* `TauCeti.AdelicPoints.infinitePointsDiffeomorph`: `G(K_∞)` is diffeomorphic to the product of
  the groups `G(K_w)`.
* `TauCeti.AdelicPoints.contMDiff_infinitePoints_iff`,
  `TauCeti.AdelicPoints.contMDiff_infinitePoints_iff_apply`: smoothness of maps to `G(K_∞)` in terms
  of the local components and of evaluations.
* `BialgHom.contMDiff_mapDomain_infinitePoints`: homomorphisms of smooth affine groups are analytic
  on infinite points.

## References

* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Enseign. Math. (2) 58 (2012),
  §4, p. 11.
* V. Platonov, A. Rapinchuk and I. Rapinchuk, *Algebraic Groups and Number Theory*, vol. 1,
  second edition, §3.1.
-/

public section

open NumberField WithConv

open scoped ContDiff Manifold NumberField.InfinitePlace.Completion

namespace TauCeti.AdelicPoints

open TauCeti.PointTopology

variable (K H : Type*) [Field K]

variable [CommRing H] [HopfAlgebra K H] [Algebra.Smooth K H]

/-! ### The Lie group of points at an infinite place -/

/-- **The points at an infinite place are a real Lie group.** For a complex place it is the real
Lie group underlying the complex Lie group `G(K_w)`. -/
instance instLieGroupInfiniteLocalPoints (w : InfinitePlace K) :
    LieGroup 𝓘(ℝ, ModelSpace K H w.Completion) ω (InfiniteLocalPoints K H w) :=
  LieGroup.restrictScalars_self ℝ (𝕜 := w.Completion)

/-! ### The Lie group of infinite points -/

variable [NumberField K]

/-- The real model with corners of the Lie group `G(K_∞)`: the product over the infinite places `w`
of the real vector spaces `K_w^d`, for `d` the dimension of `G`. -/
noncomputable abbrev infinitePointsModel :
    ModelWithCorners ℝ (∀ w : InfinitePlace K, ModelSpace K H w.Completion)
      (ModelPi fun w : InfinitePlace K ↦ ModelSpace K H w.Completion) :=
  .pi fun w : InfinitePlace K ↦ 𝓘(ℝ, ModelSpace K H w.Completion)

/-! The product `∏_w G(K_w)` is an analytic Lie group by instance search. For functions on it and
for its Lie algebra lower orders of smoothness are needed: search does not find these consequences
within the default limits, because it unfolds the normed structures on the completions `K_w`. -/

instance instLieGroupPiInfiniteLocalPoints (n : ℕ∞ω) :
    LieGroup (infinitePointsModel K H) n (∀ w, InfiniteLocalPoints K H w) :=
  .of_le (n := ω) le_top

instance instContMDiffMulPiInfiniteLocalPoints (n : ℕ∞ω) :
    ContMDiffMul (infinitePointsModel K H) n (∀ w, InfiniteLocalPoints K H w) :=
  (instLieGroupPiInfiniteLocalPoints K H n).toContMDiffMul

/-- The charts on `G(K_∞)` are the products of analytic charts on the groups `G(K_w)`. -/
noncomputable instance instChartedSpaceInfinitePoints :
    ChartedSpace (ModelPi fun w : InfinitePlace K ↦ ModelSpace K H w.Completion)
      (InfinitePoints K H) :=
  (infinitePointsContinuousMulEquiv K H).toHomeomorph.pullbackChartedSpace

/-- **The infinite adelic points of a smooth affine group over a number field are a real Lie
group**, with the point topology. -/
instance instLieGroupInfinitePoints :
    LieGroup (infinitePointsModel K H) ω (InfinitePoints K H) :=
  (infinitePointsContinuousMulEquiv K H).lieGroup_pullbackChartedSpace

/-- The isomorphism of `G(K_∞)` with the product of the groups `G(K_w)` is an analytic
diffeomorphism. -/
noncomputable def infinitePointsDiffeomorph :
    InfinitePoints K H ≃ₘ^ω⟮infinitePointsModel K H, infinitePointsModel K H⟯
      ∀ w, InfiniteLocalPoints K H w :=
  (infinitePointsContinuousMulEquiv K H).toHomeomorph.pullbackDiffeomorph _ ω

@[simp]
theorem coe_infinitePointsDiffeomorph :
    ⇑(infinitePointsDiffeomorph K H) = infinitePointsContinuousMulEquiv K H :=
  Homeomorph.coe_pullbackDiffeomorph ..

@[simp]
theorem coe_infinitePointsDiffeomorph_symm :
    ⇑(infinitePointsDiffeomorph K H).symm = (infinitePointsContinuousMulEquiv K H).symm :=
  Homeomorph.coe_pullbackDiffeomorph_symm ..

variable {K H}

section Smoothness

variable {E P M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P]
  {I : ModelWithCorners ℝ E P} [TopologicalSpace M] [ChartedSpace P M] {r : ℕ∞ω}
  {f : M → InfinitePoints K H} {x : M}

/-- A map to `G(K_∞)` is `C^r` at a point if and only if its components in the groups `G(K_w)`
are. -/
theorem contMDiffAt_infinitePoints_iff :
    ContMDiffAt I (infinitePointsModel K H) r f x ↔ ∀ w : InfinitePlace K,
      ContMDiffAt I 𝓘(ℝ, ModelSpace K H w.Completion) r
        (fun y ↦ infiniteLocalProjection K H w (f y)) x := by
  refine ((infinitePointsContinuousMulEquiv K
    H).toHomeomorph.contMDiffAt_pullbackChartedSpace_right_iff).trans ?_
  simp [contMDiffAt_pi_iff]

/-- A map to `G(K_∞)` is `C^r` if and only if its components in the groups `G(K_w)` are. -/
theorem contMDiff_infinitePoints_iff :
    ContMDiff I (infinitePointsModel K H) r f ↔ ∀ w : InfinitePlace K,
      ContMDiff I 𝓘(ℝ, ModelSpace K H w.Completion) r
        fun y ↦ infiniteLocalProjection K H w (f y) :=
  ⟨fun hf w x ↦ contMDiffAt_infinitePoints_iff.1 (hf x) w,
    fun hf x ↦ contMDiffAt_infinitePoints_iff.2 fun w ↦ hf w x⟩

/-- **Smoothness is tested on evaluations.** A map to `G(K_∞)` is `C^r` at a point if and only if
the components of its values at all `h ∈ H` are. -/
theorem contMDiffAt_infinitePoints_iff_apply :
    ContMDiffAt I (infinitePointsModel K H) r f x ↔ ∀ (w : InfinitePlace K) (h : H),
      ContMDiffAt I 𝓘(ℝ, w.Completion) r (fun y ↦ f y h w) x := by
  simp only [contMDiffAt_infinitePoints_iff, contMDiffAt_iff_ofConv,
    ← infiniteLocalProjection_apply_apply]

/-- **Smoothness is tested on evaluations.** A map to `G(K_∞)` is `C^r` if and only if the
components of its values at all `h ∈ H` are. -/
theorem contMDiff_infinitePoints_iff_apply :
    ContMDiff I (infinitePointsModel K H) r f ↔ ∀ (w : InfinitePlace K) (h : H),
      ContMDiff I 𝓘(ℝ, w.Completion) r fun y ↦ f y h w :=
  ⟨fun hf w h x ↦ contMDiffAt_infinitePoints_iff_apply.1 (hf x) w h,
    fun hf x ↦ contMDiffAt_infinitePoints_iff_apply.2 fun w h ↦ hf w h x⟩

/-- The component of an infinite point at an infinite place is an analytic function. -/
theorem contMDiff_infiniteLocalProjection (w : InfinitePlace K) :
    ContMDiff (infinitePointsModel K H) 𝓘(ℝ, ModelSpace K H w.Completion) r
      (infiniteLocalProjection K H w) :=
  contMDiff_infinitePoints_iff.1 contMDiff_id w

/-- The components of the evaluations of infinite points are analytic functions. -/
theorem contMDiff_infinitePoints_apply (w : InfinitePlace K) (h : H) :
    ContMDiff (infinitePointsModel K H) 𝓘(ℝ, w.Completion) r fun x : InfinitePoints K H ↦ x h w :=
  contMDiff_infinitePoints_iff_apply.1 contMDiff_id w h

end Smoothness

/-- Homomorphisms of smooth affine groups are analytic on infinite points. -/
theorem _root_.BialgHom.contMDiff_mapDomain_infinitePoints {H' : Type*} [CommRing H']
    [HopfAlgebra K H'] [Algebra.Smooth K H'] {r : ℕ∞ω} (φ : H →ₐc[K] H') :
    ContMDiff (infinitePointsModel K H') (infinitePointsModel K H) r
      (BialgHom.mapDomain (A := InfiniteAdeleRing K) φ) :=
  contMDiff_infinitePoints_iff_apply.2 fun w h ↦ by
    simpa only [BialgHom.mapDomain_apply_apply] using contMDiff_infinitePoints_apply w (φ h)

section Map

variable {H' : Type*} [CommRing H'] [HopfAlgebra K H'] [Algebra.Smooth K H']

/-- The smooth homomorphism `∏_w G'(K_w) → ∏_w G(K_w)` given by a homomorphism `G' → G` of smooth
affine groups, that is, by a homomorphism `φ` of Hopf algebras in the other direction. -/
noncomputable def _root_.BialgHom.mapInfinitePoints (φ : H →ₐc[K] H') :
    ContMDiffMonoidMorphism (infinitePointsModel K H') (infinitePointsModel K H) ∞
      (∀ w, InfiniteLocalPoints K H' w) (∀ w, InfiniteLocalPoints K H w) where
  toMonoidHom := MonoidHom.piMap fun w ↦ BialgHom.mapDomain (A := w.Completion) φ
  contMDiff_toFun := ContMDiff.piMap fun _ ↦ BialgHom.contMDiff_mapDomain ℝ φ

@[simp]
theorem _root_.BialgHom.mapInfinitePoints_apply (φ : H →ₐc[K] H')
    (x : ∀ w, InfiniteLocalPoints K H' w) (w : InfinitePlace K) :
    φ.mapInfinitePoints x w = BialgHom.mapDomain (A := w.Completion) φ (x w) :=
  (rfl)

@[simp]
theorem _root_.BialgHom.mapInfinitePoints_id :
    (BialgHom.id K H).mapInfinitePoints = ContMDiffMonoidMorphism.id :=
  DFunLike.ext _ _ fun x ↦ funext fun w ↦ by simp

/-- The map given by `G'' → G' → G` is the composite of the maps given by `G'' → G'` and
`G' → G`. -/
theorem _root_.BialgHom.mapInfinitePoints_comp {H'' : Type*} [CommRing H''] [HopfAlgebra K H'']
    [Algebra.Smooth K H''] (ψ : H' →ₐc[K] H'') (φ : H →ₐc[K] H') :
    (ψ.comp φ).mapInfinitePoints = φ.mapInfinitePoints.comp ψ.mapInfinitePoints :=
  DFunLike.ext _ _ fun x ↦ funext fun w ↦ by simp [BialgHom.mapDomain_comp]

end Map

end TauCeti.AdelicPoints
