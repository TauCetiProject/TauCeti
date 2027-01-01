/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Tangent images on open submanifolds

Restriction to an open source preserves the tangent image at each point. Inclusion of an open
target maps the tangent image by the canonical tangent-space equivalence. These identities let
pointwise conditions on tangent images be checked in open submanifolds. Since the differential of
the inclusion of an open subset is the identity of the model space, restricting a map to an open
source, or following a map into an open target by the inclusion, does not change its differential
applied to a tangent vector. As a linear map, the differential of the restriction is that of the map
composed with that of the inclusion (`TauCeti.Manifold.mfderiv_comp_subtype_val`).
Differentiability itself is local, so a map and its restriction to an open source have vanishing
differentials at the same points, with no differentiability assumption. The same holds for the
differential `mvfderiv` of a vector-valued function
(`TauCeti.Manifold.mvfderiv_comp_subtype_val`), which for a function of two coordinates on an open
subset of a Euclidean space is given by the two partial derivatives
(`TauCeti.Manifold.mvfderiv_comp_apply_apply`). For a map of normed spaces, the differential of the
restriction is the Fréchet derivative of the map
(`TauCeti.Manifold.mfderiv_comp_subtype_val_apply_eq_fderiv`). Conversely, extending a map on an
open subset to the whole manifold, by arbitrary values off the subset, changes neither its
smoothness nor its differential at the points of the subset
(`TauCeti.contMDiffAt_extend_subtypeVal_iff`, `TauCeti.Manifold.mvfderiv_extend_subtype_val`). The
differential of a `C¹` map on an open subset of a normed space depends continuously on the point
(`TauCeti.Manifold.continuous_mfderiv_of_contMDiff_opens`). For a map between open subsets, an
ambient representative computes its differential by the ordinary Fréchet derivative
(`TauCeti.Manifold.exists_fderiv_eq_mfderiv_of_opens`). Likewise the restriction `f⁻¹(U) → U` of a
map to the preimage of an open subset has the differential of the map
(`TauCeti.Manifold.mfderiv_restrictPreimage`), and so the same tangent image
(`TauCeti.Manifold.mem_range_mfderiv_restrictPreimage_iff`). This restriction also preserves
manifold differentiability (`TauCeti.Manifold.mdifferentiable_restrictPreimage`). Precomposing a
linear map with the differential of the inclusion of an open subset leaves it unchanged
(`ContinuousLinearMap.comp_mfderiv_subtype_val`), and the restriction of a continuous linear map to
an open subset of its domain has that map as its differential
(`ContinuousLinearMap.mvfderiv_comp_subtype_val`).

For a map `f` from a normed space and a scalar `c ≠ 0`, the map `t ↦ f (a + c • t)` on an open
subset has surjective differential at every point `x` where `f` has surjective differential at
`a + c • x` (`TauCeti.Manifold.surjective_mfderiv_comp_const_add_smul_subtype_val`).

A map read in the coordinate of a chart of the maximal atlas, `x ↦ g (e x)`, is differentiable on
every open subset of the chart's source where `g` is differentiable at the chart image
(`TauCeti.Manifold.mdifferentiable_restrict_comp_chart`).

The inverse of a preferred extended chart of an open subset has the derivative of the inverse of
the ambient preferred extended chart (`TopologicalSpace.Opens.mfderivWithin_extChartAt_symm`). For
an open subset of a normed space it is the identity
(`TopologicalSpace.Opens.mfderiv_extChartAt_opens_model_space_symm_apply`).
-/

public section

open TopologicalSpace
open scoped Manifold

namespace TauCeti.Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  [TopologicalSpace N] [ChartedSpace H' N]

/-- The differential of the restriction of a map to an open source is the differential of the map
composed with that of the inclusion. No differentiability is assumed: where the map is not
differentiable, neither is its restriction. -/
theorem mfderiv_comp_subtype_val {U : Opens N} (f : N → M) (x : U) :
    mfderiv J I (f ∘ (Subtype.val : U → N)) x =
      (mfderiv J I f (x : N)).comp (mfderiv J J (Subtype.val : U → N) x) :=
  ContinuousLinearMap.ext fun v ↦ (mfderiv_comp_subtype_val_apply v).trans
    (congrArg (mfderiv J I f (x : N)) (mfderiv_subtype_val_apply x v).symm)

/-- Restricting a map to an open source preserves its tangent image. No differentiability is
assumed: where the map is not differentiable, neither is its restriction. -/
theorem range_mfderiv_comp_subtype_val {U : Opens N} {f : N → M} (x : U) :
    LinearMap.range (mfderiv J I (f ∘ (Subtype.val : U → N)) x).toLinearMap =
      LinearMap.range (mfderiv J I f (x : N)).toLinearMap := by
  ext w
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  exact exists_congr fun v ↦ by rw [mfderiv_comp_subtype_val_apply]

/-- Restricting a map to an open source preserves injectivity of its differential at each point. -/
@[simp↓]
theorem injective_mfderiv_comp_subtype_val_iff {U : Opens N} {f : N → M} {x : U} :
    Function.Injective (mfderiv J I (f ∘ (Subtype.val : U → N)) x) ↔
      Function.Injective (mfderiv J I f (x : N)) := by
  simp only [Function.Injective, mfderiv_comp_subtype_val_apply]
  -- The tangent spaces at the subtype point and its ambient point are definitionally equal.
  exact Iff.rfl

/-- If a map `f` from a normed space has surjective differential at `a + c • x`, where `c ≠ 0`, then
the map `t ↦ f (a + c • t)` on an open subset has surjective differential at `x`. -/
theorem surjective_mfderiv_comp_const_add_smul_subtype_val {U : Opens E} {f : E → N} {a : E}
    {c : 𝕜} {x : U} (hf : Function.Surjective (mfderiv 𝓘(𝕜, E) J f (a + c • (x : E))))
    (hc : c ≠ 0) :
    Function.Surjective (mfderiv 𝓘(𝕜, E) J (fun t : U ↦ f (a + c • (t : E))) x) := by
  refine LinearMap.range_eq_top.1 ((range_mfderiv_comp_subtype_val
    (f := fun t : E ↦ f (a + c • t)) x).trans (LinearMap.range_eq_top.2 fun w ↦ ?_))
  obtain ⟨u, hu⟩ := hf (c⁻¹ • w)
  exact ⟨u, (mfderiv_comp_const_add_smul_apply f a (x : E) c u).trans
    ((congrArg (c • ·) hu).trans (smul_inv_smul₀ hc w))⟩

/-- Inclusion of an open target transports the tangent image by the canonical tangent-space
equivalence. No differentiability is assumed: where the map is not differentiable, neither is
its composition with the inclusion. -/
theorem range_mfderiv_subtype_val_comp {U : Opens M} {f : N → U} (x : N) :
    LinearMap.range (mfderiv J I ((Subtype.val : U → M) ∘ f) x).toLinearMap =
      (LinearMap.range (mfderiv J I f x).toLinearMap).map
        (tangentSpaceOpenEquiv (I := I) (f x)).toLinearEquiv.toLinearMap := by
  ext w
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, Submodule.mem_map]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨mfderiv J I f x v, ⟨v, rfl⟩, by
      rw [mfderiv_subtype_val_comp_apply]; exact tangentSpaceOpenEquiv_apply _ _⟩
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨v, by rw [mfderiv_subtype_val_comp_apply]; exact (tangentSpaceOpenEquiv_apply _ _).symm⟩

/-- A map between open subsets of normed spaces has an ambient representative whose derivative
at the chosen point agrees with the manifold derivative of the original map. -/
theorem exists_fderiv_eq_mfderiv_of_opens {U : Opens E} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {V : Opens F} (t : U → V) (x : U) :
    ∃ q : E → F, Subtype.val ∘ t = q ∘ Subtype.val ∧
      ∀ v, fderiv 𝕜 q x v = mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) t x v := by
  let q : E → F := Function.extend Subtype.val (Subtype.val ∘ t) 0
  have hq : Subtype.val ∘ t = q ∘ Subtype.val :=
    (Function.extend_comp Subtype.val_injective _ _).symm
  refine ⟨q, hq, fun v ↦ ?_⟩
  have h := mfderiv_apply_of_subtype_val_comp_eq (I := 𝓘(𝕜, E)) (I' := 𝓘(𝕜, F))
    (x := x) hq v
  rw [mfderiv_eq_fderiv] at h
  exact h.symm

/-- The differential of a map vanishes at a point of an open subset exactly when the differential
of its restriction to that subset does. No differentiability is assumed: where the map is not
differentiable, neither is its restriction, and both differentials are zero by convention. -/
@[simp]
theorem mfderiv_comp_subtype_val_eq_zero_iff {U : Opens N} {f : N → M} {x : U} :
    mfderiv J I (f ∘ (Subtype.val : U → N)) x = 0 ↔ mfderiv J I f (x : N) = 0 := by
  simp only [ContinuousLinearMap.ext_iff, zero_apply, mfderiv_comp_subtype_val_apply]
  -- The tangent spaces at `x` in `U` and at `(x : N)` in `N` are both the model space `E'`.
  exact Iff.rfl

/-- Restricting a vector-valued function to an open source does not change its differential. No
differentiability is assumed: where the function is not differentiable, neither is its
restriction. -/
theorem mvfderiv_comp_subtype_val {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {U : Opens N} (f : N → F) (x : U) :
    mvfderiv J (f ∘ (Subtype.val : U → N)) x = mvfderiv J f (x : N) := by
  ext v
  simp only [mvfderiv, ContinuousLinearMap.comp_apply, mfderiv_comp_subtype_val_apply]
  -- The tangent spaces at `x` in `U` and at `(x : N)` in `N` are both the model space `E'`, and
  -- `fromTangentSpace` is the identity of it at either base point.
  rfl

/-- The differential of a function `y ↦ f (y i) (y j)` of two coordinates on an open subset of a
Euclidean space, in terms of the partial derivatives of `f`. The coordinates may coincide. -/
theorem mvfderiv_comp_apply_apply {𝕜 ι F : Type*} [RCLike 𝕜] [Fintype ι] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {U : Opens (EuclideanSpace 𝕜 ι)} {f : 𝕜 → 𝕜 → F} {i j : ι} {x : U}
    (hf : DifferentiableAt 𝕜 (fun p : 𝕜 × 𝕜 ↦ f p.1 p.2)
      ((x : EuclideanSpace 𝕜 ι) i, (x : EuclideanSpace 𝕜 ι) j)) (v : EuclideanSpace 𝕜 ι) :
    mvfderiv 𝓘(𝕜, EuclideanSpace 𝕜 ι)
        (fun y : U ↦ f ((y : EuclideanSpace 𝕜 ι) i) ((y : EuclideanSpace 𝕜 ι) j)) x v =
      v i • deriv (fun s ↦ f s ((x : EuclideanSpace 𝕜 ι) j)) ((x : EuclideanSpace 𝕜 ι) i) +
        v j • deriv (f ((x : EuclideanSpace 𝕜 ι) i)) ((x : EuclideanSpace 𝕜 ι) j) := by
  have h : HasFDerivAt (fun y : EuclideanSpace 𝕜 ι ↦ f (y i) (y j)) _ (x : EuclideanSpace 𝕜 ι) :=
    HasFDerivAt.comp (x : EuclideanSpace 𝕜 ι) (f := fun y : EuclideanSpace 𝕜 ι ↦ (y i, y j))
      hf.hasFDerivAt ((EuclideanSpace.proj i : EuclideanSpace 𝕜 ι →L[𝕜] 𝕜).hasFDerivAt.prodMk
        (EuclideanSpace.proj j : EuclideanSpace 𝕜 ι →L[𝕜] 𝕜).hasFDerivAt)
  -- The function is by definition the restriction to `U` of `y ↦ f (y i) (y j)`, and the tangent
  -- spaces at `x` in `U` and at `(x : EuclideanSpace 𝕜 ι)` are both the model space.
  refine (congr($(mvfderiv_comp_subtype_val (J := 𝓘(𝕜, EuclideanSpace 𝕜 ι))
    (fun y : EuclideanSpace 𝕜 ι ↦ f (y i) (y j)) x) v)).trans
      ((mvfderiv_eq_fderiv_apply _ _ _).trans ?_)
  rw [h.fderiv]
  exact (fderiv_uncurry_apply hf (v i, v j)).trans (by rw [fderiv_eq_smul_deriv])

/-- The differential of the restriction of a map `ψ` of normed spaces to an open subset is the
Fréchet derivative of `ψ`. No differentiability is assumed: where `ψ` is not differentiable,
neither is its restriction, and both derivatives are zero by convention. -/
theorem mfderiv_comp_subtype_val_apply_eq_fderiv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {U : Opens E} (ψ : E → F) (x : U) (v : TangentSpace 𝓘(𝕜, E) x) :
    mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) (ψ ∘ (Subtype.val : U → E)) x v = fderiv 𝕜 ψ x v :=
  -- The tangent spaces at `x` in `U` and at `(x : E)` in `E` are both the model space `E`.
  (mfderiv_comp_subtype_val_apply v).trans (DFunLike.congr_fun mfderiv_eq_fderiv v)

/-- The differential of the restriction of a continuous linear map `φ` on a normed space to an
open subset is `φ` itself at every point. -/
theorem _root_.ContinuousLinearMap.mvfderiv_comp_subtype_val {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] (φ : E →L[𝕜] F) {U : Opens E} (x : U) :
    mvfderiv 𝓘(𝕜, E) (φ ∘ (Subtype.val : U → E)) x = φ := by
  refine ContinuousLinearMap.ext fun w ↦ ?_
  rw [TauCeti.Manifold.mvfderiv_comp_subtype_val]
  refine (mvfderiv_eq_fderiv_apply (𝕜 := 𝕜) φ _ w).trans ?_
  -- The tangent space at a point of `U` is the model space `E` itself.
  rw [φ.fderiv]
  rfl

/-- Precomposing a continuous linear map on the tangent space at a point `x` of an open subset `U`
with the differential at `x` of the inclusion of `U` does not change it: that differential is the
identity of the model space. -/
theorem _root_.ContinuousLinearMap.comp_mfderiv_subtype_val {G : Type*} [TopologicalSpace G]
    [AddCommMonoid G] [Module 𝕜 G] {U : Opens N} {x : U} (α : TangentSpace J (x : N) →L[𝕜] G) :
    α.comp (mfderiv J J (Subtype.val : U → N) x) = α :=
  ContinuousLinearMap.ext fun v ↦ congrArg α (mfderiv_subtype_val_apply x v)

/-- Extending a vector-valued function `f` on an open subset `U` to the whole manifold, by any
values `g` off `U`, does not change its differential at the points of `U`. No differentiability is
assumed. -/
theorem mvfderiv_extend_subtype_val {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {U : Opens N} (f : U → F) (g : N → F) (x : U) :
    mvfderiv J (Function.extend Subtype.val f g) (x : N) = mvfderiv J f x := by
  rw [← mvfderiv_comp_subtype_val]
  exact congrArg (mvfderiv J · x) (funext (Subtype.val_injective.extend_apply f g))

/-- The differential of a `C¹` map `a` on an open subset `U` of a normed space depends
continuously on the point of `U`, as a continuous linear map `E →L[𝕜] F`. -/
theorem continuous_mfderiv_of_contMDiff_opens {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {U : Opens E} {a : U → F} {n : WithTop ℕ∞}
    (ha : ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, F) n a) (hn : n ≠ 0) :
    Continuous (Y := E →L[𝕜] F) fun x : U ↦ mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) a x := by
  -- Extend `a` from `U` to `E`, where its differential is a Fréchet derivative.
  let ã : E → F := Function.extend Subtype.val a 0
  have hãa : (fun x : U ↦ ã x) = a := funext (Subtype.val_injective.extend_apply a 0)
  have hda (x : U) : (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) a x : E →L[𝕜] F) = fderiv 𝕜 ã x := by
    refine ContinuousLinearMap.ext fun w ↦ ?_
    rw [← hãa]
    exact mfderiv_comp_subtype_val_apply_eq_fderiv ã x w
  simp only [hda]
  exact continuous_iff_continuousAt.2 fun x ↦ ContinuousAt.comp (g := fderiv 𝕜 ã)
    ((contMDiffAt_iff_contDiffAt.1 (contMDiffAt_subtype_iff.1 (hãa ▸ ha x))).continuousAt_fderiv
      hn) continuous_subtypeVal.continuousAt

/-- Restricting a map `f : N → M` to the preimage `f⁻¹(U) → U` of an open subset `U` does not
change its differential. No differentiability is assumed. -/
theorem mfderiv_restrictPreimage_apply {f : N → M} (hf : Continuous f) (U : Opens M)
    {x : (⟨f ⁻¹' U, U.isOpen.preimage hf⟩ : Opens N)} (v : TangentSpace J x) :
    mfderiv (M := (⟨f ⁻¹' U, U.isOpen.preimage hf⟩ : Opens N)) (M' := U) J I
      ((U : Set M).restrictPreimage f) x v = mfderiv J I f x v :=
  mfderiv_apply_of_subtype_val_comp_eq (A := f) rfl v

/-- The differential of a map restricted to the preimage of an open subset is unchanged. -/
theorem mfderiv_restrictPreimage {f : N → M} (hf : Continuous f) (U : Opens M)
    {x : Opens.comap ⟨f, hf⟩ U} :
    mfderiv (M := Opens.comap ⟨f, hf⟩ U) (M' := U) J I
      ((U : Set M).restrictPreimage f) x = mfderiv J I f x :=
  ContinuousLinearMap.ext (mfderiv_restrictPreimage_apply hf U)

/-- Restricting a manifold-differentiable map `f` to `f⁻¹(U) → U` for `U` open
preserves manifold differentiability. -/
theorem mdifferentiable_restrictPreimage {f : N → M} (hf : MDifferentiable J I f) (U : Opens M) :
    MDifferentiable (M := Opens.comap ⟨f, hf.continuous⟩ U) (M' := U) J I
      ((U : Set M).restrictPreimage f) := by
  let V := Opens.comap ⟨f, hf.continuous⟩ U
  have hcomp : Subtype.val ∘ ((U : Set M).restrictPreimage f : V → U) =
      f ∘ (Subtype.val : V → N) := rfl
  intro x
  have hx : MDifferentiableAt J I (f ∘ (Subtype.val : V → N)) x :=
    mdifferentiableAt_comp_subtype_val_iff.mpr (hf x)
  exact mdifferentiableAt_subtype_val_comp_iff.mp
    (Eq.mpr (congrArg (fun g : V → M ↦ MDifferentiableAt J I g x) hcomp) hx)

/-- The restriction `f⁻¹(U) → U` of a map `f` to the preimage of an open subset `U` has injective
differential at a point exactly when `f` does. -/
theorem injective_mfderiv_restrictPreimage_iff {f : N → M} (hf : Continuous f) (U : Opens M)
    {x : (⟨f ⁻¹' U, U.isOpen.preimage hf⟩ : Opens N)} :
    Function.Injective (mfderiv (M := (⟨f ⁻¹' U, U.isOpen.preimage hf⟩ : Opens N)) (M' := U) J I
      ((U : Set M).restrictPreimage f) x) ↔ Function.Injective (mfderiv J I f x) := by
  simp only [Function.Injective, mfderiv_restrictPreimage_apply hf U]
  -- The tangent spaces at `x` in `f⁻¹(U)` and at `(x : N)` in `N` are both the model space `E'`.
  exact Iff.rfl

/-- The restriction `f⁻¹(U) → U` of a map `f` to the preimage of an open subset `U` has the same
tangent image at a point as `f`. -/
theorem mem_range_mfderiv_restrictPreimage_iff {f : N → M} (hf : Continuous f) (U : Opens M)
    {x : (⟨f ⁻¹' U, U.isOpen.preimage hf⟩ : Opens N)} {v : TangentSpace I (f x)} :
    v ∈ (mfderiv (M := (⟨f ⁻¹' U, U.isOpen.preimage hf⟩ : Opens N)) (M' := U) J I
      ((U : Set M).restrictPreimage f) x).range ↔ v ∈ (mfderiv J I f x).range := by
  -- Membership in a range unfolds to an existential, and the tangent spaces at the images in `U`
  -- and in `M` are both the model space `E`.
  exact exists_congr fun w ↦ iff_of_eq (congrArg (· = v) (mfderiv_restrictPreimage_apply hf U w))

/-- A map read in the coordinate of a chart `e` of the maximal atlas, `x ↦ g (e x)`, is
differentiable on every open subset `W` of the chart's source on which `g` is differentiable at the
chart image of each point. -/
theorem mdifferentiable_restrict_comp_chart {e : OpenPartialHomeomorph N H'}
    (he : e ∈ IsManifold.maximalAtlas J 1 N) {W : Opens N} (hW : (W : Set N) ⊆ e.source)
    {g : H' → M} (hg : ∀ x ∈ W, MDifferentiableAt J I g (e x)) :
    MDifferentiable J I fun x : W ↦ g (e x) := fun x ↦
  mdifferentiableAt_comp_subtype_val_iff.2
    ((hg x x.property).comp (x : N) (mdifferentiableAt_of_mem_maximalAtlas he (hW x.property)))

end TauCeti.Manifold

namespace TopologicalSpace.Opens

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- The inverse of the preferred extended chart of an open subset `U` at `x` has the same derivative
as the inverse of the preferred extended chart of `M` at `x`, at every point of its target. Both
are maps from the model space to the common tangent space. -/
theorem mfderivWithin_extChartAt_symm [IsManifold I 1 M] (U : Opens M) (x : U) {z : E}
    (hz : z ∈ (extChartAt I x).target) :
    mfderivWithin 𝓘(𝕜, E) I (extChartAt I x).symm (Set.range I) z =
      mfderivWithin 𝓘(𝕜, E) I (extChartAt I (x : M)).symm (Set.range I) z := by
  have hzM := U.extChartAt_target_subset x hz
  rw [(mdifferentiableWithinAt_extChartAt_symm hz).mfderivWithin_abuse,
    (mdifferentiableWithinAt_extChartAt_symm hzM).mfderivWithin_abuse]
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    Set.preimage_id_eq, id_eq, modelWithCornersSelf_coe, Set.range_id, Set.inter_univ]
  -- Read in charts, both inverse charts are the identity near `z`, since the inverse chart of `U`
  -- followed by the inclusion is the inverse chart of `M` on the target of the chart of `U`.
  refine Filter.EventuallyEq.fderivWithin_eq ?_ ?_
  · filter_upwards [extChartAt_target_mem_nhdsWithin_of_mem hz] with w hw
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Function.comp_apply, id_eq, U.extChartAt_apply,
      U.coe_extChartAt_symm_apply x hw, U.coe_extChartAt_symm_apply x hz]
  · simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Function.comp_apply, id_eq, U.extChartAt_apply,
      U.coe_extChartAt_symm_apply x hz]

/-- The inverse of an inherited chart of an open subset `U` of a normed space has the identity as
differential at every point of `U`, the tangent spaces of `U` being read as the normed space. -/
theorem mfderiv_extChartAt_opens_model_space_symm_apply (U : Opens E) (x : U) {z : E} (hz : z ∈ U)
    (v : E) : mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) (extChartAt 𝓘(𝕜, E) x).symm z v = v := by
  have h := U.mfderivWithin_extChartAt_symm (I := 𝓘(𝕜, E)) x (z := z)
    (by rwa [extChartAt_opens_target])
  rw [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ, mfderivWithin_univ,
    extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, mfderiv_id] at h
  exact DFunLike.congr_fun h v

end TopologicalSpace.Opens
