/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Orientation.OpenSubset
public import TauCeti.Geometry.Manifold.Orientation.Preserving
public import TauCeti.Geometry.Manifold.Orientation.Prod
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ComplexTangentBundle
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Restriction
public import TauCeti.Geometry.Symplectic.Manifold.Prod
public import TauCeti.Geometry.Symplectic.Manifold.Rescale
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
public import TauCeti.Geometry.Symplectic.Orientation
public import TauCeti.Topology.VectorBundle.Complex.Orientation

import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Analysis.Normed.Module.Alternating.Tame
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
import TauCeti.Geometry.Symplectic.ExistsCompatible

/-!
# The symplectic orientation of a symplectic manifold and the complex orientation of an almost
complex manifold

A fiberwise nondegenerate smooth two-form `σ` on a manifold `M` makes each tangent space a
symplectic vector space, which carries its symplectic orientation
(`TauCeti.SymplecticForm.orientation`, the orientation of its Darboux bases). These tangent
orientations form an orientation of `M`, the **symplectic orientation**
`TauCeti.SmoothTwoForm.IsNondegenerate.orientation`. Classically it is the orientation in which the
volume form `σⁿ` is positive. Closedness of `σ` plays no role, so the construction applies to any
almost symplectic manifold, and in particular to every symplectic manifold.

The tangent orientations are locally constant because the linear symplectic orientation is locally
constant in the form. Read in a trivialization of the tangent bundle near `b`, the forms `σ_x` are
symplectic forms on the model space depending continuously on `x`. An almost complex structure `J`
tamed by `σ_b` is still tamed by `σ_x` for `x` near `b`, because taming a fixed `J` is an open
condition on alternating two-forms (`ContinuousAlternatingMap.isOpen_setOf_forall_ne_zero_pos`).
Symplectic forms taming a common almost complex structure have the same orientation
(`TauCeti.SymplecticForm.Tames.orientation_eq`).

A smooth map between manifolds of the same dimension pulling one nondegenerate form back to
another preserves their symplectic orientations
(`TauCeti.SmoothTwoForm.IsNondegenerate.isOrientationPreservingAt_orientation`): its differential
is injective, because the pulled back form is nondegenerate, and hence invertible. In particular
symplectomorphisms, and local diffeomorphisms pulling one form back to the other, preserve the
symplectic orientation.

An almost complex structure `J` on `M` orients each tangent space by its complex orientation
(`TauCeti.AlmostComplexStructure.orientation`), in which the `J`-adapted bases
`(v₁, J v₁, …, vₙ, J vₙ)` are positive. These form the **complex orientation**
`TauCeti.SmoothAlmostComplexStructure.orientation` of `M`: it is the complex orientation
`TauCeti.Bundle.ContinuousComplexStructure.orientation` of the tangent bundle, whose local
constancy uses only the continuity of `J`. The symplectic orientation of any two-form taming `J`
is the complex orientation (`TauCeti.SmoothTwoForm.Tames.orientation_eq`), and on a complex
manifold the complex orientation is the canonical orientation
(`TauCeti.SmoothAlmostComplexStructure.orientation_ofComplexManifold`). The complex orientation of
a constant structure on a vector space is its constant linear complex orientation
(`TauCeti.AlmostComplexStructure.orientation_constSmooth`). A map between almost
complex manifolds of the same dimension whose differential is injective and complex linear
preserves the complex orientations
(`TauCeti.SmoothAlmostComplexStructure.isOrientationPreservingAt_orientation`), since complex
linear equivalences carry complex orientations to complex orientations
(`TauCeti.AlmostComplexStructure.map_orientation`). More generally, a map out of a product
`M × N` of almost complex manifolds into `M₂` whose differential is injective, with
`dim M + dim N = dim M₂`, preserves the complex orientations when its differential is complex
linear along `M` and complex linear modulo the image of `M` along `N`
(`TauCeti.SmoothAlmostComplexStructure.isOrientationPreservingAt_prod_orientation`); for a vector
space `N` with a linear complex structure this is
`TauCeti.SmoothAlmostComplexStructure.isOrientationPreservingAt_prod_model_orientation`. For a tube
around a pseudoholomorphic curve this compares the complex orientation of the ambient manifold
with the orientations of the curve and of the normal fibre. The complex orientation restricts to
the complex orientation of each open subset
(`TauCeti.SmoothAlmostComplexStructure.restrict_orientation`).

Rescaling `σ` by `c > 0` keeps its symplectic orientation, and so does rescaling by `c < 0` in
dimension `4 m`, while in dimension `4 m + 2` a negative factor reverses it
(`TauCeti.SmoothTwoForm.IsNondegenerate.orientation_smul_of_neg_of_odd`), as for the linear
rescaling `TauCeti.SymplecticForm.orientation_rescale`.

The symplectic orientation of a product form `σ ⊕ τ` on `M × N` is the product orientation of the
symplectic orientations of `σ` and `τ`
(`TauCeti.SmoothTwoForm.IsNondegenerate.orientation_prod`), and the symplectic orientation of a
constant symplectic form on a vector space is its constant linear symplectic orientation
(`TauCeti.SymplecticForm.orientation_constSmooth`).

## Main definitions

* `TauCeti.SmoothTwoForm.IsNondegenerate.orientation`: the symplectic orientation of a manifold
  with a fiberwise nondegenerate two-form.
* `TauCeti.SmoothAlmostComplexStructure.orientation`: the complex orientation of an almost complex
  manifold.

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.orientationAt_orientation`: its tangent orientation at
  `x` is the symplectic orientation of the tangent space at `x`.
* `TauCeti.SmoothAlmostComplexStructure.orientation_reindex_eq_orientationAt`: the `J`-adapted
  bases are positive for the complex orientation.
* `TauCeti.SmoothAlmostComplexStructure.toVectorBundleOrientation_orientation`: the underlying
  tangent bundle orientation is the complex orientation of the complex vector bundle `(TM, J)`.
* `TauCeti.AlmostComplexStructure.orientation_constSmooth`: the complex orientation of a constant
  almost complex structure on a vector space is constant.
* `TauCeti.SmoothAlmostComplexStructure.isOrientationPreservingAt_orientation`: maps with
  injective complex-linear differentials between almost complex manifolds of the same dimension
  preserve the complex orientations.
* `TauCeti.SmoothAlmostComplexStructure.isOrientationPreservingAt_prod_orientation`: a map
  `M × N → M₂` with injective differential, complex linear along `M` and complex linear modulo
  the image of `M` along `N`, carries the product of the complex orientations of `M` and `N` to
  the complex orientation of `M₂`.
* `TauCeti.SmoothAlmostComplexStructure.isOrientationPreservingAt_prod_model_orientation`: the
  same for a vector space `V` with a linear complex structure in place of `N`.
* `TauCeti.SmoothAlmostComplexStructure.restrict_orientation`: the complex orientation restricts
  to the complex orientation of each open subset.
* `TauCeti.SmoothTwoForm.Tames.orientation_eq`: the symplectic orientation of a form taming `J`
  is the complex orientation of `J`. So all almost complex structures tamed by one form induce the
  same orientation (`TauCeti.SmoothTwoForm.Tames.orientation_congr`).
* `TauCeti.SmoothAlmostComplexStructure.orientation_ofComplexManifold`: on a complex manifold, the
  complex orientation is the canonical orientation `TauCeti.complexManifoldOrientation`.
* `TauCeti.SmoothTwoForm.IsNondegenerate.isOrientationPreservingAt_orientation`: smooth maps
  between manifolds of the same dimension pulling one nondegenerate form back to another preserve
  the symplectic orientations.
* `TauCeti.SmoothTwoForm.IsNondegenerate.orientation_smul_of_pos`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.orientation_smul_of_neg_of_even`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.orientation_smul_of_neg_of_odd`: rescaling by `c ≠ 0`
  keeps the symplectic orientation, except for `c < 0` when half the dimension is odd, which
  reverses it.
* `TauCeti.SmoothTwoForm.IsNondegenerate.orientation_prod`: the symplectic orientation of a
  product form is the product of the symplectic orientations.
* `TauCeti.SymplecticForm.orientation_constSmooth`: the symplectic orientation of a constant
  symplectic form is constant.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Sections 2.1 and 3.1 (the symplectic volume form and the orientation of a symplectic manifold),
  and Chapter 4 (almost complex structures).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 1.1 and Homework 1.
-/

public section

noncomputable section

open Bundle Filter Module
open scoped Manifold Topology ContDiff

namespace TauCeti

namespace SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (J : SmoothAlmostComplexStructure I M) {k : ℕ} (hk : finrank ℝ E = k)

/-- The **complex orientation** of an almost complex manifold `(M, J)`: at each point it is the
complex orientation of the tangent space, in which the `J`-adapted bases
`(v₁, J v₁, …, vₙ, J vₙ)` are positive. -/
def orientation : Manifold.Orientation I M (Fin k) :=
  Manifold.Orientation.ofVectorBundleOrientation (Module.finBasisOfFinrankEq ℝ E hk).orientation
    ((Fintype.card_fin k).trans hk.symm)
    ((J.toContMDiff 0).toContinuousComplexStructure.orientation hk)

/-- The tangent orientation of the complex orientation at `x` is the complex orientation of the
tangent space at `x`. -/
@[simp]
theorem orientationAt_orientation (x : M) :
    (J.orientation hk).orientationAt x = (J.almostComplexStructureAt x).orientation hk := by
  rw [orientation, Manifold.Orientation.orientationAt_ofVectorBundleOrientation,
    Bundle.ContinuousComplexStructure.orientation_apply,
    ContMDiffAlmostComplexStructure.toContinuousComplexStructure_almostComplexStructureAt]
  -- Changing the regularity of `J` leaves its pointwise structures unchanged.
  congr 1
  ext v
  rw [ContMDiffAlmostComplexStructure.almostComplexStructureAt_apply, toContMDiff_apply,
    almostComplexStructureAt_apply]

/-- The orientation of the tangent bundle underlying the complex orientation is the complex
orientation of the complex vector bundle `(TM, J)`, with `J` read at any regularity `n`. -/
theorem toVectorBundleOrientation_orientation (n : ℕ∞) :
    (J.orientation hk).toVectorBundleOrientation =
      (J.toContMDiff n).toContinuousComplexStructure.orientation hk := by
  ext x
  rw [Manifold.Orientation.toVectorBundleOrientation_apply, orientationAt_orientation,
    Bundle.ContinuousComplexStructure.orientation_apply,
    ContMDiffAlmostComplexStructure.toContinuousComplexStructure_almostComplexStructureAt,
    toContMDiff_almostComplexStructureAt]

/-- **`J`-adapted bases are positive for the complex orientation.** Every `J`-adapted basis
`(v₁, J v₁, …, vₙ, J vₙ)` of the tangent space at `x`, listed in this interleaved order, is
positive. -/
theorem orientation_reindex_eq_orientationAt {x : M} {n : ℕ}
    {b : Basis (Fin n × Fin 2) ℝ (TangentSpace I x)} (hb : ∀ i, b (i, 1) = J x (b (i, 0)))
    (h : n * 2 = k) :
    (b.reindex (finProdFinEquiv.trans (finCongr h))).orientation =
      (J.orientation hk).orientationAt x := by
  rw [orientationAt_orientation]
  exact (J.almostComplexStructureAt x).orientation_reindex
    (fun i ↦ (hb i).trans (J.almostComplexStructureAt_apply x _).symm) hk h

/-- The complex orientation does not depend on the proof of the dimension that indexes it: for
`e : k₁ = k₂`, reindexing the complex orientation along `Fin k₁ ≃ Fin k₂` gives the complex
orientation indexed by `k₂`. -/
theorem orientation_reindex_finCongr {k₁ k₂ : ℕ} (h₁ : finrank ℝ E = k₁)
    (h₂ : finrank ℝ E = k₂) (e : k₁ = k₂) :
    (J.orientation h₁).reindex (finCongr e) = J.orientation h₂ := by
  subst e
  ext x
  simp

/-- **`J`-adapted frames of a surface are positive for the complex orientation.** On a surface,
every basis `(v, J v)` of the tangent space at `x` is positive. -/
theorem orientation_eq_orientationAt_of_apply_one_eq (h2 : finrank ℝ E = 2) {x : M}
    {b : Basis (Fin 2) ℝ (TangentSpace I x)} (hb : b 1 = J x (b 0)) :
    b.orientation = (J.orientation h2).orientationAt x := by
  have h : 1 * 2 = 2 := rfl
  have hb' : ∀ i, b.reindex (finProdFinEquiv.trans (finCongr h)).symm (i, 1) =
      J x (b.reindex (finProdFinEquiv.trans (finCongr h)).symm (i, 0)) := fun i ↦ by
    rw [Subsingleton.elim i 0, Basis.reindex_apply, Basis.reindex_apply, Equiv.symm_symm]
    exact hb
  rw [← J.orientation_reindex_eq_orientationAt h2 hb' h]
  congr 1
  exact Basis.eq_of_apply_eq fun i ↦ by simp

/-- The complex orientation of a constant almost complex structure on a vector space `V` is the
constant orientation given at every point by the linear complex orientation of the structure. -/
@[simp]
theorem _root_.TauCeti.AlmostComplexStructure.orientation_constSmooth {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (K : AlmostComplexStructure V)
    {n : ℕ} (hn : finrank ℝ V = n) :
    K.constSmooth.orientation hn =
      Manifold.Orientation.model (K.orientation hn) (by rw [Fintype.card_fin, hn]) :=
  Manifold.Orientation.ext fun x ↦ by
    rw [orientationAt_orientation, Manifold.Orientation.orientationAt_model]
    -- At every point, the constant structure given by `K` is `K`.
    exact congrArg (AlmostComplexStructure.orientation · hn)
      (K.constSmooth_almostComplexStructureAt x)

section Transport

variable {E₂ H₂ M₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [IsManifold I₂ ∞ M₂] {J₂ : SmoothAlmostComplexStructure I₂ M₂}

/-- **Complex-linear differentials preserve the complex orientations.** A map `f` between almost
complex manifolds of the same dimension whose differential at `x` is injective and intertwines
`J` and `J₂` preserves the complex orientations at `x`. -/
theorem isOrientationPreservingAt_orientation (hk₂ : finrank ℝ E₂ = k) {f : M → M₂} {x : M}
    (hD : ∀ v, mfderiv I I₂ f x (J x v) = J₂ (f x) (mfderiv I I₂ f x v))
    (hinj : Function.Injective (mfderiv I I₂ f x)) :
    Manifold.Orientation.IsOrientationPreservingAt (J.orientation hk) (J₂.orientation hk₂) f x := by
  -- The differential is invertible, since the two tangent spaces have the same dimension.
  rw [Manifold.Orientation.isOrientationPreservingAt_iff_of_injective _ _ hinj
      (hk.trans hk₂.symm), orientationAt_orientation, orientationAt_orientation]
  -- The differential intertwines the two almost complex structures.
  refine AlmostComplexStructure.map_orientation
    ((isComplexLinearMap_iff_apply _ _ _).2 fun v ↦ ?_) hk
  simp only [almostComplexStructureAt_toLinearMap, ContinuousLinearMap.coe_coe]
  exact hD v

/-- **Maps out of a product complex linear along the first factor, and modulo it along the
second, preserve the complex orientations.** Let `(N, J')` be an almost complex manifold and let
`τ : M × N → M₂` have injective differential at `(x, y)` (so `τ` is differentiable there), with
`dim M + dim N = dim M₂`. Suppose that the derivative `i` of the core `z ↦ τ (z, y)` at `x`
intertwines `J` and `J₂`, and that the derivative `l` of the fibre `z ↦ τ (x, z)` at `y`
intertwines `J'` and `J₂` modulo the range of `i`: every `J₂ (l ν) - l (J' ν)` is some `i w`. Then
`τ` carries the product of the complex orientations of `M` and `N` to the complex orientation of
`M₂` at `(x, y)`.

For a tube `τ` around a pseudoholomorphic curve, this says that the complex orientation of the
ambient manifold along the curve is the complex orientation of the curve followed by that of the
normal fibre, as soon as the fibre derivative of the tube is complex linear modulo the tangent
space of the curve. When the fibre derivative is exactly complex linear, take `w = 0`. -/
theorem isOrientationPreservingAt_prod_orientation {F H' N : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    (J' : SmoothAlmostComplexStructure I' N) {n : ℕ} (hn : finrank ℝ F = n)
    (hk₂ : finrank ℝ E₂ = k + n) {τ : M × N → M₂} {x : M} {y : N}
    (hD : ∀ w, mfderiv I I₂ (fun z ↦ τ (z, y)) x (J x w) =
      J₂ (τ (x, y)) (mfderiv I I₂ (fun z ↦ τ (z, y)) x w))
    (hl : ∀ ν, ∃ w, mfderiv I I₂ (fun z ↦ τ (z, y)) x w =
      J₂ (τ (x, y)) (mfderiv I' I₂ (fun z ↦ τ (x, z)) y ν) -
        mfderiv I' I₂ (fun z ↦ τ (x, z)) y (J' y ν))
    (hinj : Function.Injective (mfderiv (I.prod I') I₂ τ (x, y))) :
    Manifold.Orientation.IsOrientationPreservingAt ((J.orientation hk).prod (J'.orientation hn))
      (J₂.orientation hk₂) τ (x, y) := by
  -- The differential is invertible, since the two tangent spaces have the same dimension.
  have hdim : finrank ℝ (E × F) = finrank ℝ E₂ := by rw [finrank_prod, hk, hn, hk₂]
  rw [Manifold.Orientation.isOrientationPreservingAt_iff_of_injective _ _ hinj hdim,
    Manifold.Orientation.orientationAt_prod, orientationAt_orientation, orientationAt_orientation,
    orientationAt_orientation]
  -- The differential is the sum of the partial derivatives along the two factors.
  refine AlmostComplexStructure.map_prod_orientation_of_sub_mem_range
    (LinearEquiv.ofInjectiveOfFinrankEq (mfderiv (I.prod I') I₂ τ (x, y)).toLinearMap hinj
      hdim : (TangentSpace I x × TangentSpace I' y) ≃ₗ[ℝ] TangentSpace I₂ (τ (x, y)))
    (i := (mfderiv I I₂ (fun z ↦ τ (z, y)) x).toLinearMap)
    (l := (mfderiv I' I₂ (fun z ↦ τ (x, z)) y).toLinearMap)
    (fun (p : E × F) ↦
      mfderiv_prod_eq_add_apply (v := p) (mdifferentiableAt_of_mfderiv_injective hinj))
    ((isComplexLinearMap_iff_apply _ _ _).2 fun w ↦ ?_) (fun ν ↦ ?_) hk hn hk₂
  · simpa only [almostComplexStructureAt_toLinearMap, ContinuousLinearMap.coe_coe] using hD w
  · obtain ⟨w, hw⟩ := hl ν
    refine ⟨w, ?_⟩
    simpa only [almostComplexStructureAt_toLinearMap, ContinuousLinearMap.coe_coe] using hw

/-- **Maps out of `M × V` complex linear along `M`, and modulo it along `V`, preserve the complex
orientations.** The case of
`TauCeti.SmoothAlmostComplexStructure.isOrientationPreservingAt_prod_orientation` in which the
second factor is a real vector space `V` with a linear almost complex structure `K`, oriented by
the constant orientation given by `K`: let `τ : M × V → M₂` have injective differential at
`(x, v)`, with `dim M + dim V = dim M₂`, let the derivative `i` of the core `y ↦ τ (y, v)` at `x`
intertwine `J` and `J₂`, and let every `J₂ (l ν) - l (K ν)` be some `i w`, where `l` is the
derivative of the fibre `z ↦ τ (x, z)` at `v`. Then `τ` carries the product of the complex
orientation of `M` with the constant orientation of `V` given by `K` to the complex orientation of
`M₂` at `(x, v)`. -/
theorem isOrientationPreservingAt_prod_model_orientation {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (K : AlmostComplexStructure V) {n : ℕ}
    (hn : finrank ℝ V = n) (hk₂ : finrank ℝ E₂ = k + n) {τ : M × V → M₂} {x : M} {v : V}
    (hD : ∀ w, mfderiv I I₂ (fun y ↦ τ (y, v)) x (J x w) =
      J₂ (τ (x, v)) (mfderiv I I₂ (fun y ↦ τ (y, v)) x w))
    (hl : ∀ ν, ∃ w, mfderiv I I₂ (fun y ↦ τ (y, v)) x w =
      J₂ (τ (x, v)) (mfderiv 𝓘(ℝ, V) I₂ (fun z ↦ τ (x, z)) v ν) -
        mfderiv 𝓘(ℝ, V) I₂ (fun z ↦ τ (x, z)) v (K ν))
    (hinj : Function.Injective (mfderiv (I.prod 𝓘(ℝ, V)) I₂ τ (x, v))) :
    Manifold.Orientation.IsOrientationPreservingAt
      ((J.orientation hk).prod
        (Manifold.Orientation.model (I := 𝓘(ℝ, V)) (K.orientation hn) (by simp [hn])))
      (J₂.orientation hk₂) τ (x, v) := by
  rw [← K.orientation_constSmooth hn]
  exact J.isOrientationPreservingAt_prod_orientation hk K.constSmooth hn hk₂ hD
    (fun ν ↦ (hl ν).imp fun w hw ↦ hw.trans (congrArg
      (_ - mfderiv 𝓘(ℝ, V) I₂ (fun z ↦ τ (x, z)) v ·) (K.constSmooth_apply v ν).symm)) hinj

/-- **Maps out of `M × ℂ` complex linear along `M`, and modulo it along `ℂ`, preserve the complex
orientations.** The case of the fibre `ℂ` of
`TauCeti.SmoothAlmostComplexStructure.isOrientationPreservingAt_prod_model_orientation`, with the
constant orientation `Complex.orientation` of `ℂ`: let `τ : M × ℂ → M₂` have injective
differential at `(x, v)`, with `dim M + 2 = dim M₂`, let the
derivative `d` of the core `y ↦ τ (y, v)` at `x` intertwine `J` and `J₂`, and let the derivative
`l` of the fibre `z ↦ τ (x, z)` at `v` satisfy `J₂ (l 1) - l Complex.I = d w` for some `w`. Then
`τ` carries the product of the complex orientations of `M` and `ℂ` to the complex orientation of
`M₂` at `(x, v)`.
Since the range of `d` is `J₂`-invariant, the condition on the one vector `1` gives the same
condition on every vector of `ℂ`. -/
theorem isOrientationPreservingAt_prod_model_complex (hk₂ : finrank ℝ E₂ = k + 2)
    {τ : M × ℂ → M₂} {x : M} {v : ℂ}
    (hD : ∀ w, mfderiv I I₂ (fun y ↦ τ (y, v)) x (J x w) =
      J₂ (τ (x, v)) (mfderiv I I₂ (fun y ↦ τ (y, v)) x w))
    (hl : ∃ w, mfderiv I I₂ (fun y ↦ τ (y, v)) x w =
      J₂ (τ (x, v)) (mfderiv 𝓘(ℝ, ℂ) I₂ (fun z ↦ τ (x, z)) v (1 : ℂ)) -
        mfderiv 𝓘(ℝ, ℂ) I₂ (fun z ↦ τ (x, z)) v Complex.I)
    (hinj : Function.Injective (mfderiv (I.prod 𝓘(ℝ, ℂ)) I₂ τ (x, v))) :
    Manifold.Orientation.IsOrientationPreservingAt
      ((J.orientation hk).prod
        (Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) Complex.orientation (by simp)))
      (J₂.orientation hk₂) τ (x, v) := by
  have key := J.isOrientationPreservingAt_prod_model_orientation hk
    (AlmostComplexStructure.ofComplexModule ℂ) Complex.finrank_real_complex hk₂ hD ?_ hinj
  · rwa [AlmostComplexStructure.orientation_ofComplexModule_complex] at key
  -- The range of `i` is invariant under `J₂`, and the fibre condition at `1` gives it everywhere.
  set P := LinearMap.range (mfderiv I I₂ (fun y ↦ τ (y, v)) x).toLinearMap
  have hP : ∀ u ∈ P, J₂ (τ (x, v)) u ∈ P := by
    rintro _ ⟨w, rfl⟩
    exact ⟨J x w, hD w⟩
  obtain ⟨w, hw⟩ := hl
  intro (ν : ℂ)
  obtain ⟨u, hu⟩ := ((mfderiv 𝓘(ℝ, ℂ) I₂ (fun z ↦ τ (x, z)) v :
      ℂ →L[ℝ] TangentSpace I₂ (τ (x, v))).toLinearMap.forall_apply_sub_apply_I_mul_mem_iff
    (A := (J₂.toEndomorphism (τ (x, v))).toLinearMap) (J₂.apply_apply _) hP).2 ⟨w, hw⟩ ν
  refine ⟨u, ?_⟩
  -- `hu` reads the fibre derivative as a linear map on `ℂ`, the tangent space of `ℂ` at `v`,
  -- and writes `ofComplexModule ℂ` as multiplication by `I`.
  convert hu using 3
  exact congrArg _ ((AlmostComplexStructure.ofComplexModule_apply ν).trans (smul_eq_mul _ _))

end Transport

/-- The complex orientation of an almost complex manifold restricts to the complex orientation of
each open subset. -/
@[simp]
theorem restrict_orientation (U : TopologicalSpace.Opens M) :
    (J.orientation hk).restrict U = (J.restrictOpen U).orientation hk :=
  (Manifold.Orientation.eq_restrict_iff.2 fun x ↦
    (J.restrictOpen U).isOrientationPreservingAt_orientation hk hk
      (isPseudoholomorphic_iff.1 (J.isPseudoholomorphic_subtype_val U) x).mfderiv_apply_commute
      (Manifold.mfderiv_subtype_val_injective x)).symm

section ComplexManifold

open scoped ComplexManifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- **The complex orientation of a complex manifold.** The complex orientation of the almost
complex structure of a complex manifold is its canonical orientation
`TauCeti.complexManifoldOrientation`. -/
theorem orientation_ofComplexManifold :
    (ofComplexManifold E M).orientation (finrank_real_of_complex E) =
      complexManifoldOrientation E M :=
  Manifold.Orientation.ext fun x ↦ by
    -- On every tangent space, which is `E`, the structure is multiplication by `i`.
    have h : (ofComplexManifold E M).almostComplexStructureAt x =
        AlmostComplexStructure.ofComplexModule E :=
      AlmostComplexStructure.ext fun v ↦ (almostComplexStructureAt_apply _ x v).trans
        ((ofComplexManifold_apply (E := E) (M := M) x v).trans
          (AlmostComplexStructure.ofComplexModule_apply (V := E) v).symm)
    rw [orientationAt_orientation, orientationAt_complexManifoldOrientation_eq_complexOrientation,
      h]
    exact (AlmostComplexStructure.orientation_ofComplexModule E _).trans (by simp)

end ComplexManifold

end SmoothAlmostComplexStructure

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {k : ℕ}

namespace IsNondegenerate

variable (hσ : σ.IsNondegenerate) (hk : finrank ℝ E = k)

omit [FiniteDimensional ℝ E] in
/-- Read in the preferred trivialization of the tangent bundle at `b`, the tangent symplectic form
at `x` is the coordinate expression of `σ` in the chart at `b`. -/
private theorem transport_symplecticFormAt_apply {b x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) b).baseSet) (u v : E) :
    (hσ.symplecticFormAt x).transport
        ((trivializationAt E (TangentSpace I) b).linearEquivAt ℝ x hx) u v =
      RoughForm.inChartAt (I := I) σ.val b (extChartAt I b x) ![u, v] := by
  have hx' : x ∈ (chartAt H b).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hx
  rw [SymplecticForm.transport_apply, symplecticFormAt_apply, SmoothBundleForm.eval₂_apply,
    RoughForm.inChartAt_apply,
    (extChartAt I b).left_inv (by simpa only [extChartAt_source] using hx'),
    ← TangentBundle.symmL_trivializationAt hx']
  congr 1
  ext i
  fin_cases i <;> simp only [Trivialization.linearEquivAt_symm_apply] <;>
    exact (Trivialization.symmL_apply (R := ℝ) _ hx _).symm

/-- The tangent symplectic orientations are locally constant in the preferred trivializations of
the tangent bundle. -/
private theorem eventually_mapOrientation_orientation_eq (b : M) :
    ∀ᶠ x in 𝓝 b, ∀ hx : x ∈ (trivializationAt E (TangentSpace I) b).baseSet,
      (trivializationAt E (TangentSpace I) b).mapOrientation (Fin k) hx
          ((hσ.symplecticFormAt x).orientation hk) =
        (trivializationAt E (TangentSpace I) b).mapOrientation (Fin k)
          (FiberBundle.mem_baseSet_trivializationAt' b)
          ((hσ.symplecticFormAt b).orientation hk) := by
  set e := trivializationAt E (TangentSpace I) b
  have hb : b ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' b
  -- The tangent symplectic forms, transported to the model space `E`.
  set ωE : ∀ x, x ∈ e.baseSet → SymplecticForm E := fun x hx ↦
    (hσ.symplecticFormAt x).transport (e.linearEquivAt ℝ x hx)
  have hmap (x : M) (hx : x ∈ e.baseSet) :
      e.mapOrientation (Fin k) hx ((hσ.symplecticFormAt x).orientation hk) =
        (ωE x hx).orientation hk := by
    rw [Trivialization.mapOrientation_apply]
    exact (SymplecticForm.isSymplectomorphism_iff_transport_eq.2 rfl).map_orientation hk
  -- An almost complex structure on `E` tamed by the form at `b` is tamed nearby.
  obtain ⟨J, hJ⟩ := (ωE b hb).exists_tames
  set g : M → E [⋀^Fin 2]→L[ℝ] ℝ := fun x ↦ RoughForm.inChartAt (I := I) σ.val b (extChartAt I b x)
  have hgc : ContinuousAt g b :=
    (((SmoothForm.isSmoothForm σ).continuousOn_inChartAt b).comp (continuousOn_extChartAt b)
      (extChartAt I b).mapsTo).continuousAt (extChartAt_source_mem_nhds b)
  have hpos := hgc.eventually_mem <| (ContinuousAlternatingMap.isOpen_setOf_forall_ne_zero_pos
    (LinearMap.toContinuousLinearMap J.toLinearMap)).mem_nhds fun u hu ↦ by
      rw [LinearMap.coe_toContinuousLinearMap', ← transport_symplecticFormAt_apply hσ hb]
      exact hJ u hu
  filter_upwards [hpos, e.open_baseSet.mem_nhds hb] with x hx _ hxe'
  rw [hmap, hmap]
  refine SymplecticForm.Tames.orientation_eq (fun u hu ↦ ?_) hJ hk
  have := hx u hu
  rwa [LinearMap.coe_toContinuousLinearMap', ← transport_symplecticFormAt_apply hσ hxe'] at this

/-- The **symplectic orientation** of a manifold `M` carrying a fiberwise nondegenerate smooth
two-form `σ`, for instance a symplectic form: at each point it is the symplectic orientation of the
tangent space, in which the Darboux bases `(q₁, p₁, …, qₙ, pₙ)` of `σ_x` are positive. -/
def orientation : Manifold.Orientation I M (Fin k) :=
  Manifold.Orientation.ofVectorBundleOrientation (Module.finBasisOfFinrankEq ℝ E hk).orientation
    ((Fintype.card_fin k).trans hk.symm)
    ⟨fun x ↦ (hσ.symplecticFormAt x).orientation hk,
      hσ.eventually_mapOrientation_orientation_eq hk⟩

/-- The tangent orientation of the symplectic orientation at `x` is the symplectic orientation of
the tangent space at `x`. -/
@[simp]
theorem orientationAt_orientation (x : M) :
    (hσ.orientation hk).orientationAt x = (hσ.symplecticFormAt x).orientation hk := by
  rw [orientation, Manifold.Orientation.orientationAt_ofVectorBundleOrientation,
    VectorBundleOrientation.coe_mk]

section Rescale

variable {c : ℝ}

/-- **Positive rescaling preserves the symplectic orientation.** For `c > 0` the symplectic
orientation of `c • σ` is that of `σ`. -/
theorem orientation_smul_of_pos (hc : 0 < c) :
    (hσ.smul c hc.ne').orientation hk = hσ.orientation hk :=
  Manifold.Orientation.ext fun x ↦ by
    rw [orientationAt_orientation, orientationAt_orientation, hσ.symplecticFormAt_smul c _ x]
    exact (hσ.symplecticFormAt x).orientation_rescale_of_pos hc hk

/-- **Negative rescaling in dimension `4 m`.** For `c < 0`, the symplectic orientation of `c • σ`
is that of `σ` when half the dimension, `k / 2`, is even: the volume form `(c • σ)^(k / 2)` is
`c^(k / 2) σ^(k / 2)`, a positive multiple of `σ^(k / 2)`. -/
theorem orientation_smul_of_neg_of_even (hc : c < 0) (he : Even (k / 2)) :
    (hσ.smul c hc.ne).orientation hk = hσ.orientation hk :=
  Manifold.Orientation.ext fun x ↦ by
    rw [orientationAt_orientation, orientationAt_orientation, hσ.symplecticFormAt_smul c _ x]
    exact (hσ.symplecticFormAt x).orientation_rescale_of_neg_of_even hc he hk

/-- **Negative rescaling in dimension `4 m + 2`.** For `c < 0`, the symplectic orientation of
`c • σ` is the opposite of that of `σ` when half the dimension, `k / 2`, is odd: the volume form
`(c • σ)^(k / 2)` is `c^(k / 2) σ^(k / 2)`, a negative multiple of `σ^(k / 2)`. -/
theorem orientation_smul_of_neg_of_odd (hc : c < 0) (ho : Odd (k / 2)) :
    (hσ.smul c hc.ne).orientation hk = -hσ.orientation hk :=
  Manifold.Orientation.ext fun x ↦ by
    rw [orientationAt_orientation, Manifold.Orientation.orientationAt_neg,
      orientationAt_orientation, hσ.symplecticFormAt_smul c _ x]
    exact (hσ.symplecticFormAt x).orientation_rescale_of_neg_of_odd hc ho hk

end Rescale

section Transport

variable {E₂ H₂ M₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [IsManifold I₂ ∞ M₂] {σ₂ : SmoothTwoForm I₂ M₂}

/-- **Symplectic maps preserve the symplectic orientation.** A smooth map `f` between manifolds of
the same dimension which pulls a nondegenerate two-form `σ₂` back to `σ` preserves the symplectic
orientations at every point. This applies to symplectomorphisms and to local diffeomorphisms such
as covering maps; no global injectivity of `f` is needed. -/
theorem isOrientationPreservingAt_orientation (hσ₂ : σ₂.IsNondegenerate)
    (hk₂ : finrank ℝ E₂ = k) {f : M → M₂} (hf : ContMDiff I I₂ ∞ f)
    (hfσ : SmoothForm.mpullback f hf σ₂ = σ) (x : M) :
    Manifold.Orientation.IsOrientationPreservingAt (hσ.orientation hk) (hσ₂.orientation hk₂) f
      x := by
  have hD (v w : TangentSpace I x) : hσ₂.symplecticFormAt (f x) (mfderiv I I₂ f x v)
      (mfderiv I I₂ f x w) = hσ.symplecticFormAt x v w := by
    rw [symplecticFormAt_apply, symplecticFormAt_apply, ← hfσ, SmoothForm.eval₂_mpullback]
  -- The differential is injective since it pulls the nondegenerate `σ₂` back to `σ`, and the two
  -- tangent spaces have the same dimension, so it is invertible.
  have hinj : Function.Injective (mfderiv I I₂ f x) :=
    (injective_iff_map_eq_zero _).2 fun v hv ↦ (hσ.symplecticFormAt x).separatingLeft v
      fun w ↦ (hD v w).symm.trans (by simp [hv])
  rw [Manifold.Orientation.isOrientationPreservingAt_iff_of_injective _ _ hinj
      (hk.trans hk₂.symm), orientationAt_orientation, orientationAt_orientation]
  exact ((SymplecticForm.isSymplectomorphism_iff
    (e := LinearEquiv.ofInjectiveOfFinrankEq _ hinj (hk.trans hk₂.symm))).2 hD).map_orientation hk

end Transport

section Prod

variable {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] {τ : SmoothTwoForm J N} {m n : ℕ}

/-- **The symplectic orientation of a product.** The symplectic orientation of the product form
`σ ⊕ τ` on `M × N` is the product of the symplectic orientations of `σ` and `τ`, with the tangent
directions of `M` first. -/
theorem orientation_prod (hτ : τ.IsNondegenerate) (hm : finrank ℝ E = m) (hn : finrank ℝ F = n) :
    (hσ.prod hτ).orientation (by rw [Module.finrank_prod, hm, hn]) =
      (hσ.orientation hm).prod (hτ.orientation hn) := by
  ext x
  rw [Manifold.Orientation.orientationAt_prod, orientationAt_orientation,
    orientationAt_orientation, orientationAt_orientation]
  -- The identification `T_x (M × N) = T_x₁ M × T_x₂ N` is the identity of `E × F`, and it
  -- carries the tangent form of the product to the linear direct sum of the tangent forms.
  have hid : (Manifold.tangentSpaceProdEquiv (I := I) (J := J) x).toLinearEquiv =
      LinearEquiv.refl ℝ (E × F) :=
    LinearEquiv.ext (Manifold.tangentSpaceProdEquiv_apply x)
  have h := (SymplecticForm.isSymplectomorphism_iff_transport_eq.2
    (hσ.symplecticFormAt_prod hτ x)).map_orientation
      (by rw [Module.finrank_prod, hm, hn] : finrank ℝ (E × F) = m + n)
  rw [hid, SymplecticForm.orientation_prod (hσ.symplecticFormAt x.1) (hτ.symplecticFormAt x.2) hm
    hn] at h
  -- Both tangent spaces are the model space `E × F`, so mapping by its identity changes nothing.
  exact (DFunLike.congr_fun (Orientation.map_refl (R := ℝ) (M := E × F) (Fin (m + n))) _).symm.trans
    h

end Prod

end IsNondegenerate

/-- **Forms taming `J` induce its complex orientation.** The symplectic orientation of a two-form
`σ` taming an almost complex structure `J`, which is nondegenerate, is the complex orientation of
`J`. -/
theorem Tames.orientation_eq {J : SmoothAlmostComplexStructure I M} (hJ : σ.Tames J)
    (hk : finrank ℝ E = k) : hJ.isNondegenerate.orientation hk = J.orientation hk :=
  Manifold.Orientation.ext fun x ↦ by
    rw [IsNondegenerate.orientationAt_orientation,
      SmoothAlmostComplexStructure.orientationAt_orientation]
    exact (AlmostComplexStructure.orientation_eq_of_tames
      ((hJ.isNondegenerate.tames_iff).1 hJ x) hk).symm

/-- **Almost complex structures tamed by one form induce the same orientation**, the symplectic
orientation of the form. -/
theorem Tames.orientation_congr {J J' : SmoothAlmostComplexStructure I M} (hJ : σ.Tames J)
    (hJ' : σ.Tames J') (hk : finrank ℝ E = k) : J.orientation hk = J'.orientation hk :=
  (hJ.orientation_eq hk).symm.trans (hJ'.orientation_eq hk)

end SmoothTwoForm

namespace SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ}

/-- The symplectic orientation of a constant symplectic form on a vector space `V` is the constant
orientation given at every point by the linear symplectic orientation of the form. -/
@[simp]
theorem orientation_constSmooth (omegaForm : SymplecticForm V) (hk : finrank ℝ V = k) :
    (isNondegenerate_constSmooth omegaForm).orientation hk =
      Manifold.Orientation.model (omegaForm.orientation hk) (by rw [Fintype.card_fin, hk]) := by
  ext x
  rw [SmoothTwoForm.IsNondegenerate.orientationAt_orientation,
    isNondegenerate_constSmooth_symplecticFormAt, Manifold.Orientation.orientationAt_model]
  -- The two sides differ only in reading `V` as its own tangent space at `x`.
  rfl

end SymplecticForm

end TauCeti
