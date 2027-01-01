/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Topology.VectorBundle.FiniteDimensional
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.OpensModelSpace
import TauCeti.Topology.VectorBundle.Coordinates.Apply
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Nondegenerate metrics on a manifold

This file bundles a field of symmetric nondegenerate real bilinear forms on the tangent bundle of
a smooth manifold, of a regularity class `C^k` with `k : ℕ∞ω`; omitting `k` gives smooth metrics.
Positivity is not required, the model space is an arbitrary normed space, and the manifold may
have boundary or corners.

The metric is stored as a native `ContMDiffSection` of the bundle of continuous bilinear forms.
A metric of class `C^k` is also one of every class `C^l` with `l ≤ k`. When the model space is
finite-dimensional, its pointwise nondegeneracy produces flat and sharp musical isomorphisms
through `LinearMap.BilinForm.toDual`. Every Riemannian metric of class `C^k` gives such a
nondegenerate metric, which connects this general carrier to Mathlib's positive-definite
Riemannian carrier.

These objects are the algebraic and differentiable carrier needed to state the Koszul
construction of the Levi-Civita connection for an indefinite metric.

## Main definitions and results

* `TauCeti.Manifold.ContMDiffNondegenerateMetric`: a symmetric nondegenerate tangent bilinear
  form of class `C^k`.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.toContMDiffSection_apply`: evaluation of the
  underlying smooth section agrees with evaluation of the metric.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.apply_congr`: the pairing at two equal points of
  vectors which are equal in the model space.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.hasDerivAt_apply_add_smul_self`: the derivative
  at `0` of the squared length along an affine line of a tangent space.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.ofLE`: the same metric read at a lower
  regularity, with `ofLE_refl` and `ofLE_ofLE`.
* `TauCeti.Manifold.tangentBilinFormInCoordinates`: a tangent bilinear form read in a
  tangent-bundle trivialization, with its symmetry and nondegeneracy on the base set.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.inCoordinates`: the metric read in a
  tangent-bundle trivialization, with its symmetry, nondegeneracy and regularity on the base set.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.chartMetric`: the metric read in the chart at a
  point, a field of symmetric nondegenerate bilinear forms on the chart target, of class `C^k`
  there for `k ≤ ∞`, with `apply_eq_chartMetric_continuousLinearMapAt` (the metric in terms of
  the chart metric) and `contDiffWithinAt_chartMetric` (its regularity within `range I` at any
  point of the chart domain).
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.flat`: its fibrewise flat musical equivalence,
  for a finite-dimensional model space.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.sharp`: the inverse musical equivalence, for a
  finite-dimensional model space.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle`: the metric of a smooth
  Riemannian bundle instance on the tangent bundle, as a smooth nondegenerate metric.
* `Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric`: the positive-definite specialization,
  at every regularity, compatible with lowering the regularity.
* `Bundle.ContMDiffRiemannianMetric.chartMetric_opens_model_space`: on an open subset of a normed
  space, the chart metric of a Riemannian metric is the metric itself.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapters 2 and 5.
-/

public section

noncomputable section

open Bundle FiberBundle
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A field of symmetric nondegenerate real bilinear forms on the tangent bundle, of class `C^k`.
Omitting `k` gives a smooth metric.

The form is a native `C^k` section of the continuous-bilinear-form bundle. Nondegeneracy is the
native algebraic predicate on its underlying `LinearMap.BilinForm`, injectivity of the form into
the algebraic dual; it does not impose positivity or choose any signature, and in infinite
dimensions it does not make the form a continuous linear isomorphism onto the continuous dual. -/
structure ContMDiffNondegenerateMetric (k : ℕ∞ω := ∞) where
  /-- The `C^k` section of continuous bilinear forms. -/
  toContMDiffSection :
    Cₛ^k⟮I; E →L[ℝ] E →L[ℝ] ℝ,
      fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ⟯
  /-- The bilinear form in every tangent fibre is symmetric. -/
  symm (x : M) : (toContMDiffSection x).toBilinForm.IsSymm
  /-- The bilinear form in every tangent fibre is nondegenerate. -/
  nondegenerate (x : M) : (toContMDiffSection x).toBilinForm.Nondegenerate

variable {k : ℕ∞ω}

namespace ContMDiffNondegenerateMetric

instance : CoeFun (ContMDiffNondegenerateMetric (I := I) (M := M) k) fun _ ↦
    (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ where
  coe g := g.toContMDiffSection

/-- Evaluating the underlying smooth section gives the metric's bilinear field. -/
@[simp]
theorem toContMDiffSection_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)
    (x : M) : g.toContMDiffSection x = g x := by
  rfl

/-- The underlying field of bilinear forms is of class `C^k`. -/
theorem contMDiff (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) k
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g x)) :=
  g.toContMDiffSection.contMDiff

/-- Pairing two differentiable vector fields with a nondegenerate metric of class `C^k`, `k ≠ 0`,
is differentiable. -/
theorem mdifferentiableAt_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)
    (hk : k ≠ 0) {Y Z : Π x : M, TangentSpace I x} {x : M}
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    MDiffAt (fun y ↦ g y (Y y) (Z y)) x := by
  have h := (g.contMDiff.mdifferentiable hk).mdifferentiableAt.clm_bundle_apply₂ hY hZ
  simpa [mdifferentiableAt_section_iff] using h

/-- Pairing two sections of the tangent bundle along a map `F`, `C^n` at a point within a set, with
a metric of class `C^k`, `n ≤ k`, gives a function that is `C^n` there. -/
theorem contMDiffWithinAt_apply_along (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)
    {n : ℕ∞ω} (hn : n ≤ k) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H' X] {F : X → M}
    {Y Z : (y : X) → TangentSpace I (F y)} {s : Set X} {y : X}
    (hY : ContMDiffWithinAt J I.tangent n (fun y ↦ TotalSpace.mk' E (F y) (Y y)) s y)
    (hZ : ContMDiffWithinAt J I.tangent n (fun y ↦ TotalSpace.mk' E (F y) (Z y)) s y) :
    ContMDiffWithinAt J 𝓘(ℝ) n (fun y ↦ g (F y) (Y y) (Z y)) s y := by
  have hF : ContMDiffWithinAt J I n F s y := (contMDiffWithinAt_totalSpace_iff.1 hY).1
  have h := ContMDiffWithinAt.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ)
    (E₃ := Bundle.Trivial M ℝ)
    ((g.contMDiff.contMDiffAt.of_le hn).comp_contMDiffWithinAt y hF) hY hZ
  simpa using (contMDiffWithinAt_totalSpace_iff.1 h).2

/-- Pairing two sections of the tangent bundle along a map `F`, `C^n` at a point, with a metric of
class `C^k`, `n ≤ k`, gives a function that is `C^n` there. -/
theorem contMDiffAt_apply_along (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)
    {n : ℕ∞ω} (hn : n ≤ k) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H' X] {F : X → M}
    {Y Z : (y : X) → TangentSpace I (F y)} {y : X}
    (hY : ContMDiffAt J I.tangent n (fun y ↦ TotalSpace.mk' E (F y) (Y y)) y)
    (hZ : ContMDiffAt J I.tangent n (fun y ↦ TotalSpace.mk' E (F y) (Z y)) y) :
    ContMDiffAt J 𝓘(ℝ) n (fun y ↦ g (F y) (Y y) (Z y)) y :=
  contMDiffWithinAt_univ.1 <| g.contMDiffWithinAt_apply_along hn
    (contMDiffWithinAt_univ.2 hY) (contMDiffWithinAt_univ.2 hZ)

/-- Pairing two `C^n` vector fields with a metric of class `C^k`, `n ≤ k`, gives a `C^n`
function. -/
theorem contMDiffAt_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) {n : ℕ∞ω}
    (hn : n ≤ k) {Y Z : Π x : M, TangentSpace I x} {x : M}
    (hY : CMDiffAt n (T% Y) x) (hZ : CMDiffAt n (T% Z) x) :
    CMDiffAt n (fun y ↦ g y (Y y) (Z y)) x :=
  g.contMDiffAt_apply_along hn (F := fun y ↦ y) hY hZ

/-- Pairing two sections of the tangent bundle along a map `F`, continuous at a point within a set,
with a nondegenerate metric of any class `C^k`, continuous metrics included, gives a function
continuous there. -/
theorem continuousWithinAt_apply_along (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)
    {X : Type*} [TopologicalSpace X] {F : X → M} {Y Z : (y : X) → TangentSpace I (F y)}
    {s : Set X} {y : X}
    (hY : ContinuousWithinAt (fun y ↦ TotalSpace.mk' E (E := TangentSpace I) (F y) (Y y)) s y)
    (hZ : ContinuousWithinAt (fun y ↦ TotalSpace.mk' E (E := TangentSpace I) (F y) (Z y)) s y) :
    ContinuousWithinAt (fun y ↦ g (F y) (Y y) (Z y)) s y := by
  have hF : ContinuousWithinAt F s y :=
    (FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.comp_continuousWithinAt hY
  have h := (Trivial.homeomorphProd M ℝ).continuous.continuousAt.comp_continuousWithinAt <|
    ContinuousWithinAt.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (E₃ := Trivial M ℝ)
      (g.contMDiff.continuous.continuousAt.comp_continuousWithinAt hF) hY hZ
  simpa only [Function.comp_def, Trivial.homeomorphProd_apply] using
    continuous_snd.continuousAt.comp_continuousWithinAt h

/-- Pairing two vector fields continuous at a point with a nondegenerate metric of any class
`C^k`, continuous metrics included, gives a function continuous at that point. -/
protected theorem continuousAt_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)
    {Y Z : Π x : M, TangentSpace I x} {x : M}
    (hY : ContinuousAt (fun x ↦ TotalSpace.mk' E (E := TangentSpace I) x (Y x)) x)
    (hZ : ContinuousAt (fun x ↦ TotalSpace.mk' E (E := TangentSpace I) x (Z x)) x) :
    ContinuousAt (fun x ↦ g x (Y x) (Z x)) x :=
  continuousWithinAt_univ _ _ |>.mp <| g.continuousWithinAt_apply_along (F := id)
    (continuousWithinAt_univ _ _ |>.mpr hY) (continuousWithinAt_univ _ _ |>.mpr hZ)

/-- Pairing two continuous vector fields with a nondegenerate metric of any class `C^k`,
continuous metrics included, gives a continuous function. -/
protected theorem continuous_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)
    {Y Z : Π x : M, TangentSpace I x}
    (hY : Continuous fun x ↦ TotalSpace.mk' E (E := TangentSpace I) x (Y x))
    (hZ : Continuous fun x ↦ TotalSpace.mk' E (E := TangentSpace I) x (Z x)) :
    Continuous fun x ↦ g x (Y x) (Z x) :=
  continuous_iff_continuousAt.mpr fun _ ↦ g.continuousAt_apply hY.continuousAt hZ.continuousAt

/-- Pairing the fibre component of a point of the tangent bundle with a continuous field along the
projection, for a nondegenerate metric of any class `C^k`, continuous metrics included, gives a
continuous function on the tangent bundle. -/
theorem continuous_apply_snd (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)
    {Z : (p : TangentBundle I M) → TangentSpace I p.proj}
    (hZ : Continuous fun p ↦ TotalSpace.mk' E (E := TangentSpace I) p.proj (Z p)) :
    Continuous fun p : TangentBundle I M ↦ g p.proj p.snd (Z p) :=
  continuous_iff_continuousAt.mpr fun _ ↦ continuousWithinAt_univ _ _ |>.mp <|
    g.continuousWithinAt_apply_along (F := TotalSpace.proj)
      continuous_id.continuousWithinAt hZ.continuousWithinAt

/-- Evaluation of a nondegenerate metric is symmetric in its tangent arguments. -/
theorem apply_comm (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)
    (x : M) (v w : TangentSpace I x) : g x v w = g x w v :=
  (g.symm x).eq v w

/-- The pairings of a metric at two equal points agree on vectors which are equal in the model
space. -/
theorem apply_congr (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) {x y : M} (h : x = y)
    {v w : TangentSpace I x} {v' w' : TangentSpace I y} (hv : (v : E) = v') (hw : (w : E) = w') :
    g x v w = g y v' w' := by
  subst h hv hw
  rfl

/-- The derivative at `0` of the squared length along an affine line of a tangent space. -/
theorem hasDerivAt_apply_add_smul_self
    (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) {p : M} (v w : TangentSpace I p) :
    HasDerivAt (fun u : ℝ ↦ g p (v + u • w) (v + u • w)) (2 * g p v w) 0 := by
  -- The tangent space carries no norm, so differentiate in the model space `E`, which it is by
  -- definition.
  let B : E →L[ℝ] E →L[ℝ] ℝ := g p
  let a : E := v
  let b : E := w
  have hB : HasDerivAt (fun u : ℝ ↦ B (a + u • b) (a + u • b)) (B b a + B a b) 0 := by
    simpa only [add_apply, ContinuousLinearMap.flip_apply] using
      (B.hasFDerivAt_apply_self a).hasDerivAt_add_smul_zero b
  rw [two_mul]
  nth_rw 1 [g.apply_comm p v w]
  exact hB

/-- Nondegenerate metrics of the same class are equal when all their fibrewise pairings agree. -/
@[ext]
theorem ext {g h : ContMDiffNondegenerateMetric (I := I) (M := M) k}
    (heq : ∀ x v w, g x v w = h x v w) : g = h := by
  cases g with
  | mk gs gsymm gnond =>
    cases h with
    | mk hs hsymm hnond =>
      congr 1
      apply ContMDiffSection.ext
      intro x
      ext v w
      exact heq x v w

/-! ### Lowering the regularity -/

/-- A nondegenerate metric of class `C^k`, read as one of class `C^l` for `l ≤ k`: the same field
of symmetric nondegenerate forms with the weaker regularity. -/
def ofLE (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) {l : ℕ∞ω} (hlk : l ≤ k) :
    ContMDiffNondegenerateMetric (I := I) (M := M) l where
  toContMDiffSection := ⟨fun x ↦ g x, g.contMDiff.of_le hlk⟩
  symm := g.symm
  nondegenerate := g.nondegenerate

/-- Lowering the regularity of a metric does not change its values. -/
@[simp]
theorem ofLE_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) {l : ℕ∞ω}
    (hlk : l ≤ k) (x : M) : g.ofLE hlk x = g x :=
  (rfl)

/-- Lowering the regularity of a metric of class `C^k` to `C^k` gives the same metric. -/
@[simp]
theorem ofLE_refl (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) (hkk : k ≤ k) :
    g.ofLE hkk = g :=
  ext fun _ _ _ ↦ rfl

/-- Lowering the regularity of a metric in two steps is lowering it in one step. -/
@[simp]
theorem ofLE_ofLE (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) {l m : ℕ∞ω}
    (hlk : l ≤ k) (hml : m ≤ l) : (g.ofLE hlk).ofLE hml = g.ofLE (hml.trans hlk) :=
  ext fun _ _ _ ↦ rfl

end ContMDiffNondegenerateMetric

/-! ### Tangent bilinear forms read in a trivialization -/

/-- A bilinear form `ϕ` on the tangent space at `x`, read in the trivialization of the tangent
bundle at `a`: a continuous bilinear form on the model space. It is meaningful for `x` in the base
set of that trivialization. -/
def tangentBilinFormInCoordinates (a x : M)
    (ϕ : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  ContinuousLinearMap.inCoordinates E (fun y : M ↦ TangentSpace I y)
    (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) a x a x ϕ

/-- The tangent bilinear-form coordinate map is the canonical coordinate map for hom bundles. -/
theorem tangentBilinFormInCoordinates_def (a x : M)
    (ϕ : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    tangentBilinFormInCoordinates a x ϕ =
      ContinuousLinearMap.inCoordinates E (TangentSpace I) (E →L[ℝ] ℝ)
        (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) a x a x ϕ := by
  rfl

/-- On the base set of the trivialization at `a`, a tangent bilinear form read in that
trivialization pairs two vectors of the model space as the form pairs the tangent vectors with
these coordinates. -/
theorem tangentBilinFormInCoordinates_apply (a : M) {x : M}
    (hx : x ∈ (trivializationAt E (fun y : M ↦ TangentSpace I y) a).baseSet)
    (ϕ : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (v w : E) :
    tangentBilinFormInCoordinates a x ϕ v w =
      ϕ ((trivializationAt E (fun y : M ↦ TangentSpace I y) a).symm x v)
        ((trivializationAt E (fun y : M ↦ TangentSpace I y) a).symm x w) := by
  rw [tangentBilinFormInCoordinates, ContinuousLinearMap.inCoordinates_apply_apply hx hx]

/-- On the base set of the trivialization at `a`, a tangent bilinear form read in that
trivialization is the congruence of the form by the trivialization's linear equivalence. -/
theorem tangentBilinFormInCoordinates_toBilinForm (a : M) {x : M}
    (hx : x ∈ (trivializationAt E (fun y : M ↦ TangentSpace I y) a).baseSet)
    (ϕ : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    (tangentBilinFormInCoordinates a x ϕ).toBilinForm =
      LinearMap.BilinForm.congr
        ((trivializationAt E (fun y : M ↦ TangentSpace I y) a).continuousLinearEquivAt ℝ x hx
          |>.toLinearEquiv) ϕ.toBilinForm := by
  ext v w
  rw [ContinuousLinearMap.toBilinForm_apply, LinearMap.BilinForm.congr_apply,
    tangentBilinFormInCoordinates_apply a hx, ContinuousLinearMap.toBilinForm_apply,
    ContinuousLinearEquiv.coe_symm_toLinearEquiv,
    Trivialization.continuousLinearEquivAt_symm_apply]

/-- A symmetric tangent bilinear form read in a trivialization is symmetric on its base set. -/
theorem isSymm_tangentBilinFormInCoordinates (a : M) {x : M}
    (hx : x ∈ (trivializationAt E (fun y : M ↦ TangentSpace I y) a).baseSet)
    {ϕ : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} (hϕ : ϕ.toBilinForm.IsSymm) :
    (tangentBilinFormInCoordinates a x ϕ).toBilinForm.IsSymm := by
  constructor
  intro v w
  simpa only [ContinuousLinearMap.toBilinForm_apply, tangentBilinFormInCoordinates_apply a hx]
    using hϕ.eq _ _

/-- A nondegenerate tangent bilinear form read in a trivialization is nondegenerate on its base
set. -/
theorem nondegenerate_tangentBilinFormInCoordinates (a : M) {x : M}
    (hx : x ∈ (trivializationAt E (fun y : M ↦ TangentSpace I y) a).baseSet)
    {ϕ : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} (hϕ : ϕ.toBilinForm.Nondegenerate) :
    (tangentBilinFormInCoordinates a x ϕ).toBilinForm.Nondegenerate := by
  rw [tangentBilinFormInCoordinates_toBilinForm a hx]
  exact hϕ.congr _

/-- A family of tangent bilinear forms that is continuous at `y₀`, as a map into the total space
of the tangent bilinear-form bundle, is continuous at `y₀` when read in the trivialization at its
base point at `y₀`. -/
theorem continuousAt_tangentBilinFormInCoordinates {X : Type*} [TopologicalSpace X]
    {q : X → TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
      fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {y₀ : X} (hq : ContinuousAt q y₀) :
    ContinuousAt (fun y ↦ tangentBilinFormInCoordinates (q y₀).proj (q y).proj (q y).snd) y₀ := by
  simpa only [tangentBilinFormInCoordinates, hom_trivializationAt_apply] using
    ((FiberBundle.continuousAt_totalSpace (E →L[ℝ] E →L[ℝ] ℝ) q).mp hq).2

namespace ContMDiffNondegenerateMetric

/-! ### The metric read in a trivialization -/

/-- The metric `g` at `x`, read in the trivialization of the tangent bundle at `a`: a continuous
bilinear form on the model space. It is meaningful for `x` in the base set of that
trivialization. -/
def inCoordinates (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) (a x : M) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  tangentBilinFormInCoordinates a x (g x)

/-- Reading the metric in a trivialization is the general tangent bilinear-form coordinate
construction applied to its value at the point. -/
theorem inCoordinates_eq_tangentBilinFormInCoordinates
    (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) (a x : M) :
    g.inCoordinates a x = tangentBilinFormInCoordinates a x (g x) :=
  (rfl)

/-- On the base set of the trivialization at `a`, the metric read in that trivialization pairs two
vectors of the model space as `g` pairs the tangent vectors with these coordinates. -/
theorem inCoordinates_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) (a : M) {x : M}
    (hx : x ∈ (trivializationAt E (fun y : M ↦ TangentSpace I y) a).baseSet) (v w : E) :
    g.inCoordinates a x v w =
      g x ((trivializationAt E (fun y : M ↦ TangentSpace I y) a).symm x v)
        ((trivializationAt E (fun y : M ↦ TangentSpace I y) a).symm x w) :=
  tangentBilinFormInCoordinates_apply a hx (g x) v w

/-- On the base set of the trivialization at `a`, the metric read in that trivialization is the
congruence of the metric by the trivialization's linear equivalence. -/
theorem inCoordinates_toBilinForm
    (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) (a : M) {x : M}
    (hx : x ∈ (trivializationAt E (fun y : M ↦ TangentSpace I y) a).baseSet) :
    (g.inCoordinates a x).toBilinForm =
      LinearMap.BilinForm.congr
        ((trivializationAt E (fun y : M ↦ TangentSpace I y) a).continuousLinearEquivAt ℝ x hx
          |>.toLinearEquiv) (g x).toBilinForm :=
  tangentBilinFormInCoordinates_toBilinForm a hx (g x)

/-- The metric read in a trivialization is symmetric on its base set. -/
theorem isSymm_inCoordinates
    (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) (a : M) {x : M}
    (hx : x ∈ (trivializationAt E (fun y : M ↦ TangentSpace I y) a).baseSet) :
    (g.inCoordinates a x).toBilinForm.IsSymm :=
  isSymm_tangentBilinFormInCoordinates a hx (g.symm x)

/-- The metric read in a trivialization is nondegenerate on its base set. -/
theorem nondegenerate_inCoordinates
    (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) (a : M) {x : M}
    (hx : x ∈ (trivializationAt E (fun y : M ↦ TangentSpace I y) a).baseSet) :
    (g.inCoordinates a x).toBilinForm.Nondegenerate :=
  nondegenerate_tangentBilinFormInCoordinates a hx (g.nondegenerate x)

/-- The metric, as a section of the bundle of bilinear forms read in the preferred trivialization of
that bundle at `a`, is `inCoordinates`. -/
theorem snd_trivializationAt_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)
    (a y : M) :
    (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) a ⟨y, g y⟩).2 =
      g.inCoordinates a y := by
  rw [hom_trivializationAt_apply, inCoordinates_eq_tangentBilinFormInCoordinates,
    tangentBilinFormInCoordinates_def]

/-- The metric read in the trivialization at `a` is of class `C^k` at every point of its base
set, for `k ≤ ∞`: the tangent-bundle trivializations of a smooth manifold are only smoothly
compatible. -/
theorem contMDiffAt_inCoordinates [ENat.LEInfty k]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) (a : M) {x : M}
    (hx : x ∈ (trivializationAt E (fun y : M ↦ TangentSpace I y) a).baseSet) :
    ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) k (g.inCoordinates a) x := by
  have hsec := ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) a).contMDiffAt_section_iff
      (IB := I) (n := k) (s := fun y ↦ g y) (by simpa using hx)).1 (g.contMDiff x)
  simp only [hom_trivializationAt_apply] at hsec
  exact hsec

/-- Lowering the regularity of a metric does not change it as read in the trivialization at `a`. -/
@[simp]
theorem inCoordinates_ofLE (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) {l : ℕ∞ω}
    (hlk : l ≤ k) (a : M) : (g.ofLE hlk).inCoordinates a = g.inCoordinates a := by
  funext y
  simp only [inCoordinates_eq_tangentBilinFormInCoordinates, ofLE_apply]

/-! ### The metric read in a chart -/

section Chart

variable (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) {x₀ y : M}

/-- The metric `g` read in the chart at `x₀`: at a point `z` of the model space, the bilinear form
on `E` obtained by reading `g` at `(extChartAt I x₀).symm z` in the trivialization of the tangent
bundle at `x₀`. It is meaningful on the chart target `(extChartAt I x₀).target`. -/
def chartMetric (x₀ : M) (z : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  g.inCoordinates x₀ ((extChartAt I x₀).symm z)

/-- The chart metric is the tangent coordinate metric composed with the inverse base chart. -/
theorem chartMetric_def (x₀ : M) (z : E) :
    g.chartMetric x₀ z = g.inCoordinates x₀ ((extChartAt I x₀).symm z) := by
  rfl

/-- At a point `z` of the chart target, the chart metric pairs two vectors of the model space as
`g` pairs the tangent vectors at `(extChartAt I x₀).symm z` with these coordinates. -/
theorem chartMetric_apply {z : E} (hz : z ∈ (extChartAt I x₀).target) (u w : E) :
    g.chartMetric x₀ z u w =
      g ((extChartAt I x₀).symm z)
        ((trivializationAt E (TangentSpace I) x₀).symm ((extChartAt I x₀).symm z) u)
        ((trivializationAt E (TangentSpace I) x₀).symm ((extChartAt I x₀).symm z) w) :=
  g.inCoordinates_apply x₀ (by simpa using (extChartAt I x₀).map_target hz) u w

/-- At the chart image of a point `y` of the chart domain, the chart metric pairs two vectors of
the model space as `g` pairs the tangent vectors at `y` with these coordinates. -/
theorem chartMetric_extChartAt_apply (hy : y ∈ (extChartAt I x₀).source) (u w : E) :
    g.chartMetric x₀ (extChartAt I x₀ y) u w =
      g y ((trivializationAt E (TangentSpace I) x₀).symm y u)
        ((trivializationAt E (TangentSpace I) x₀).symm y w) := by
  rw [chartMetric, (extChartAt I x₀).left_inv hy]
  exact g.inCoordinates_apply x₀ (by simpa using hy) u w

/-- At a point `y` of the chart domain, the metric is the chart metric at `x₀` on the coordinates
of the vectors in the trivialization of the tangent bundle at `x₀`. This is the inverse form of
`chartMetric_extChartAt_apply`. -/
theorem apply_eq_chartMetric_continuousLinearMapAt (hy : y ∈ (extChartAt I x₀).source)
    (p q : TangentSpace I y) :
    g y p q = g.chartMetric x₀ (extChartAt I x₀ y)
      ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ y p)
      ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ y q) := by
  have hyb : y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by simpa using hy
  rw [g.chartMetric_extChartAt_apply hy, ← Trivialization.symmL_apply (R := ℝ) _ hyb,
    ← Trivialization.symmL_apply (R := ℝ) _ hyb, Trivialization.symmL_continuousLinearMapAt _ hyb,
    Trivialization.symmL_continuousLinearMapAt _ hyb]

/-- At the chart image of a point `y` of the chart domain, the chart metric pairs two vectors of a
basis `b` of the model space as `g` pairs the corresponding vectors at `y` of the coordinate frame
of `b`. -/
theorem chartMetric_extChartAt_apply_basis {ι : Type*} (b : Module.Basis ι ℝ E)
    (hy : y ∈ (extChartAt I x₀).source) (i j : ι) :
    g.chartMetric x₀ (extChartAt I x₀ y) (b i) (b j) =
      g y ((trivializationAt E (TangentSpace I) x₀).localFrame b i y)
        ((trivializationAt E (TangentSpace I) x₀).localFrame b j y) := by
  have hbase : y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by simpa using hy
  simp only [g.chartMetric_extChartAt_apply hy, ← symmL_basis_eq_localFrame b,
    Trivialization.symmL_apply _ hbase]

/-- At the centre of its chart, the chart metric is the metric itself. -/
theorem chartMetric_extChartAt_self_apply (x₀ : M) (u w : E) :
    g.chartMetric x₀ (extChartAt I x₀ x₀) u w = g x₀ u w := by
  have hbase : x₀ ∈ (trivializationAt E (TangentSpace I) x₀).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' x₀
  rw [g.chartMetric_extChartAt_apply (mem_extChartAt_source x₀),
    ← Trivialization.symmL_apply (R := ℝ) _ hbase, ← Trivialization.symmL_apply (R := ℝ) _ hbase,
    symmL_trivializationAt_self, symmL_trivializationAt_self]

/-- At the centre of its chart, the chart metric is the metric itself, as a bilinear form. -/
theorem chartMetric_extChartAt_self (x₀ : M) :
    g.chartMetric x₀ (extChartAt I x₀ x₀) = g x₀ :=
  ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun w ↦
    g.chartMetric_extChartAt_self_apply x₀ u w

/-- Lowering the regularity of a metric does not change its chart metric. -/
@[simp]
theorem chartMetric_ofLE {l : ℕ∞ω} (hlk : l ≤ k) (x₀ : M) :
    (g.ofLE hlk).chartMetric x₀ = g.chartMetric x₀ := by
  funext z
  simp only [chartMetric_def, inCoordinates_ofLE]

/-- At the centre of its chart, the Gram matrix of the chart metric in a basis `b` of the model
space is the Gram matrix of the metric. -/
theorem toMatrix₂_chartMetric_extChartAt_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) (x₀ : M) :
    LinearMap.toMatrix₂ b b (g.chartMetric x₀ (extChartAt I x₀ x₀)).toBilinForm =
      Matrix.of fun i j ↦ g x₀ (b i) (b j) := by
  ext i j
  rw [LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply, Matrix.of_apply,
    g.chartMetric_extChartAt_self_apply]

/-- The chart metric is symmetric at every point of the chart target. -/
theorem isSymm_chartMetric {z : E} (hz : z ∈ (extChartAt I x₀).target) :
    LinearMap.IsSymm (g.chartMetric x₀ z).toBilinForm :=
  LinearMap.BilinForm.isSymm_iff.1 <|
    g.isSymm_inCoordinates x₀ (by simpa using (extChartAt I x₀).map_target hz)

/-- Near the chart image of any point of the chart domain, within `range I`, the chart metric is
symmetric. -/
theorem eventually_isSymm_chartMetric (hy : y ∈ (extChartAt I x₀).source) :
    ∀ᶠ z in 𝓝[Set.range I] extChartAt I x₀ y, (g.chartMetric x₀ z).toBilinForm.IsSymm :=
  Filter.eventually_of_mem (extChartAt_target_mem_nhdsWithin' hy) fun _ hz ↦
    LinearMap.BilinForm.isSymm_iff.mpr (g.isSymm_chartMetric hz)

/-- At the chart image of an interior point, the chart metric is symmetric in an ambient
neighborhood. -/
theorem eventually_isSymm_chartMetric_nhds (hy : y ∈ (extChartAt I x₀).source)
    (hi : extChartAt I x₀ y ∈ interior (Set.range I)) :
    ∀ᶠ z in 𝓝 (extChartAt I x₀ y), (g.chartMetric x₀ z).toBilinForm.IsSymm := by
  rw [← nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hi)]
  exact g.eventually_isSymm_chartMetric hy

/-- The chart metric is nondegenerate at every point of the chart target. -/
theorem nondegenerate_chartMetric {z : E} (hz : z ∈ (extChartAt I x₀).target) :
    (g.chartMetric x₀ z).toBilinForm.Nondegenerate :=
  g.nondegenerate_inCoordinates x₀ (by simpa using (extChartAt I x₀).map_target hz)

/-- At a point of the chart target, the matrix of the chart metric has nonzero determinant
in every finite basis of the model space. -/
theorem det_toMatrix₂_chartMetric_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) {z : E} (hz : z ∈ (extChartAt I x₀).target) :
    (LinearMap.toMatrix₂ b b (g.chartMetric x₀ z).toBilinForm).det ≠ 0 :=
  (LinearMap.nondegenerate_iff_det_ne_zero b).1 (g.nondegenerate_chartMetric hz)

/-- The chart metric is of class `C^k` on the chart target, for `k ≤ ∞`. -/
theorem contDiffOn_chartMetric [ENat.LEInfty k] (x₀ : M) :
    ContDiffOn ℝ k (g.chartMetric x₀) (extChartAt I x₀).target := by
  rw [← contMDiffOn_iff_contDiffOn]
  intro z hz
  exact (g.contMDiffAt_inCoordinates x₀ (by simpa using (extChartAt I x₀).map_target hz))
    |>.comp_contMDiffWithinAt z (contMDiffOn_extChartAt_symm x₀ z hz)

/-- The chart metric is of class `C^n` on the chart target for `n ≤ k` and `n ≤ ∞`. -/
theorem contDiffOn_chartMetric_of_le {n : ℕ∞ω} [ENat.LEInfty n] (hnk : n ≤ k) (x₀ : M) :
    ContDiffOn ℝ n (g.chartMetric x₀) (extChartAt I x₀).target :=
  g.chartMetric_ofLE hnk x₀ ▸ (g.ofLE hnk).contDiffOn_chartMetric x₀

/-- The chart metric at `x₀` is of class `C^n`, for `n ≤ k` and `n ≤ ∞`, within `range I` at the
chart image of any point of the chart domain. -/
theorem contDiffWithinAt_chartMetric {n : ℕ∞ω} [ENat.LEInfty n] (hnk : n ≤ k)
    (hy : y ∈ (extChartAt I x₀).source) :
    ContDiffWithinAt ℝ n (g.chartMetric x₀) (Set.range I) (extChartAt I x₀ y) :=
  (g.contDiffOn_chartMetric_of_le hnk x₀ _
    ((extChartAt I x₀).map_source hy)).mono_of_mem_nhdsWithin
      (extChartAt_target_mem_nhdsWithin' hy)

/-- The chart metric is of class `C^n`, for `n ≤ k` and `n ≤ ∞`, at interior points of the
chart target. -/
theorem contDiffAt_chartMetric_of_le {n : ℕ∞ω} [ENat.LEInfty n] (hnk : n ≤ k)
    (hy : y ∈ (extChartAt I x₀).source) (hint : extChartAt I x₀ y ∈ interior (Set.range I)) :
    ContDiffAt ℝ n (g.chartMetric x₀) (extChartAt I x₀ y) :=
  (g.contDiffOn_chartMetric_of_le hnk x₀).contDiffAt
    (TauCeti.extChartAt_target_mem_nhds_of_mem_interior ((extChartAt I x₀).map_source hy) hint)

/-- The chart metric is of class `C^k`, for `k ≤ ∞`, at the chart image of every point of the
chart domain lying in the interior of the model. -/
theorem contDiffAt_chartMetric [ENat.LEInfty k] (hy : y ∈ (extChartAt I x₀).source)
    (hint : extChartAt I x₀ y ∈ interior (Set.range I)) :
    ContDiffAt ℝ k (g.chartMetric x₀) (extChartAt I x₀ y) :=
  g.contDiffAt_chartMetric_of_le le_rfl hy hint

end Chart

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- The flat musical isomorphism induced by a nondegenerate metric at `x`. Its inverse is
the sharp musical isomorphism. -/
noncomputable def flat (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) (x : M) :
    TangentSpace I x ≃ₗ[ℝ] Module.Dual ℝ (TangentSpace I x) :=
  (g x).toBilinForm.toDual (g.nondegenerate x)

/-- The flat musical isomorphism is Mathlib's dual equivalence of the fibrewise bilinear form. -/
theorem flat_eq_toDual (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) (x : M) :
    g.flat x = (g x).toBilinForm.toDual (g.nondegenerate x) := by
  rw [flat]

/-- The sharp musical isomorphism induced by a nondegenerate metric at `x`. -/
noncomputable def sharp (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) (x : M) :
    Module.Dual ℝ (TangentSpace I x) ≃ₗ[ℝ] TangentSpace I x :=
  (g.flat x).symm

/-- The inverse of the flat musical isomorphism is the sharp musical isomorphism. -/
@[simp]
theorem flat_symm (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) (x : M) :
    (g.flat x).symm = g.sharp x := by
  rw [sharp]

/-- Flat undoes sharp. -/
@[simp]
theorem flat_sharp_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)
    (x : M) (f : Module.Dual ℝ (TangentSpace I x)) : g.flat x (g.sharp x f) = f :=
  (g.flat x).apply_symm_apply f

/-- Sharp undoes flat. -/
@[simp]
theorem sharp_flat_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)
    (x : M) (v : TangentSpace I x) : g.sharp x (g.flat x v) = v :=
  (g.flat x).symm_apply_apply v

/-- The flat musical isomorphism evaluates as the metric pairing. -/
@[simp]
theorem flat_apply_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)
    (x : M) (v w : TangentSpace I x) : g.flat x v w = g x v w := by
  rw [flat_eq_toDual, LinearMap.BilinForm.toDual_def, ContinuousLinearMap.toBilinForm_apply]

/-- The sharp representative of a covector pairs against every vector to give that covector. -/
@[simp]
theorem apply_sharp_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)
    (x : M) (f : Module.Dual ℝ (TangentSpace I x)) (w : TangentSpace I x) :
    g x (g.sharp x f) w = f w := by
  rw [← g.flat_apply_apply, flat_sharp_apply]

/-- By symmetry, the sharp representative also represents a covector in the second argument. -/
@[simp]
theorem apply_apply_sharp (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)
    (x : M) (f : Module.Dual ℝ (TangentSpace I x)) (w : TangentSpace I x) :
    g x w (g.sharp x f) = f w := by
  rw [g.apply_comm, g.apply_sharp_apply]

/-- A vector is the sharp representative of a covector exactly when contraction with the metric
gives that covector. -/
theorem eq_sharp_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)
    (x : M) (v : TangentSpace I x) (f : Module.Dual ℝ (TangentSpace I x)) :
    v = g.sharp x f ↔ ∀ w, g x v w = f w := by
  constructor
  · rintro rfl w
    exact g.apply_sharp_apply x f w
  · intro h
    apply (g.flat x).injective
    ext w
    rw [g.flat_apply_apply, h, flat_sharp_apply]

end FiniteDimensional

end ContMDiffNondegenerateMetric

end TauCeti.Manifold

namespace Bundle.ContMDiffRiemannianMetric

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ∞ω}

/-- A positive-definite Riemannian metric of class `C^n`, viewed as a symmetric nondegenerate
metric of class `C^n` without forgetting its fibrewise values. -/
def toNondegenerateMetric
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) :
    Manifold.ContMDiffNondegenerateMetric (I := I) (M := M) n where
  toContMDiffSection := ⟨g.inner, g.contMDiff⟩
  symm x := ⟨g.symm x⟩
  nondegenerate x := by
    constructor <;>
    · intro v hv
      by_contra hv0
      exact (g.pos x v hv0).ne' (hv v)

/-- Viewing a Riemannian metric as a nondegenerate metric preserves its pointwise pairing. -/
theorem toNondegenerateMetric_apply
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (x : M) (v w : TangentSpace I x) :
    g.toNondegenerateMetric x v w = g.inner x v w :=
  (rfl)

/-- Viewing a Riemannian metric as a nondegenerate metric preserves the bilinear form on each
tangent space. -/
@[simp]
theorem toNondegenerateMetric_eq_inner
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (x : M) :
    g.toNondegenerateMetric x = g.inner x :=
  (rfl)

/-- The chart metric of a Riemannian metric is nonnegative on the diagonal in the chart target. -/
theorem chartMetric_apply_self_nonneg
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (x : M) {z : E} (hz : z ∈ (extChartAt I x).target) (v : E) :
    0 ≤ g.toNondegenerateMetric.chartMetric x z v v := by
  rw [Manifold.ContMDiffNondegenerateMetric.chartMetric_apply _ hz, toNondegenerateMetric_apply]
  exact g.toRiemannianMetric.inner_self_nonneg _ _

/-- Viewing a Riemannian metric as a nondegenerate metric commutes with lowering the
regularity. -/
@[simp]
theorem toNondegenerateMetric_ofLE
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) {m : ℕ∞ω} (h : m ≤ n) :
    (g.ofLE h).toNondegenerateMetric = g.toNondegenerateMetric.ofLE h :=
  Manifold.ContMDiffNondegenerateMetric.ext fun _ _ _ ↦ by simp

/-- A Riemannian metric has a positive chart metric on the chart target. -/
theorem chartMetric_pos
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {x₀ : M} {z : E} (hz : z ∈ (extChartAt I x₀).target) {v : E} (hv : v ≠ 0) :
    0 < g.toNondegenerateMetric.chartMetric x₀ z v v := by
  let e := trivializationAt E (TangentSpace I) x₀
  let x := (extChartAt I x₀).symm z
  have hbase : x ∈ e.baseSet :=
    TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hz
  rw [Manifold.ContMDiffNondegenerateMetric.chartMetric_apply _ hz,
    toNondegenerateMetric_apply]
  apply g.pos
  intro hzero
  apply hv
  have hinj := (e.continuousLinearEquivAt ℝ x hbase).symm.injective
  apply hinj
  simpa only [map_zero, Trivialization.symm_continuousLinearEquivAt_eq,
    Trivialization.symmL_apply _ hbase] using hzero

open TopologicalSpace in
/-- On an open subset of a normed space, the chart metric of a metric at a point of the subset is
the value of the metric there. -/
theorem chartMetric_opens_model_space {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Opens V} (g : ContMDiffRiemannianMetric 𝓘(ℝ, V) n V (fun x : U ↦ TangentSpace 𝓘(ℝ, V) x))
    (x₀ : U) {z : V} (hz : z ∈ U) :
    g.toNondegenerateMetric.chartMetric x₀ z = g.inner ⟨z, hz⟩ := by
  ext u w
  rw [Manifold.ContMDiffNondegenerateMetric.chartMetric_apply _
      (by rwa [Opens.extChartAt_opens_target]), Opens.extChartAt_opens_model_space_symm_apply x₀ hz,
    ← Trivialization.symmL_apply (R := ℝ) _
      (Manifold.mem_trivializationAt_opens_model_space_baseSet _ _),
    ← Trivialization.symmL_apply (R := ℝ) _
      (Manifold.mem_trivializationAt_opens_model_space_baseSet _ _),
    Manifold.trivializationAt_opens_model_space_symmL,
    Manifold.trivializationAt_opens_model_space_symmL]
  exact toNondegenerateMetric_apply g ⟨z, hz⟩ u w

end Bundle.ContMDiffRiemannianMetric

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section RiemannianBundle

variable (I M) [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The metric of a smooth Riemannian bundle structure on the tangent bundle, viewed as a smooth
symmetric nondegenerate metric. -/
def ofRiemannianBundle : ContMDiffNondegenerateMetric (I := I) (M := M) :=
  (Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)).toNondegenerateMetric

/-- The metric of a Riemannian bundle structure pairs tangent vectors by their inner product. -/
@[simp]
theorem ofRiemannianBundle_apply (x : M) (v w : TangentSpace I x) :
    ofRiemannianBundle I M x v w = inner ℝ v w := by
  simp only [ofRiemannianBundle,
    Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
    Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
  rfl

end RiemannianBundle

end TauCeti.Manifold.ContMDiffNondegenerateMetric
