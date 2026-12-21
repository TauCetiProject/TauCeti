/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import TauCeti.Analysis.Calculus.NormalForm.LyapunovSchmidt
public import TauCeti.Analysis.Fredholm.Basic
public import TauCeti.Analysis.Normed.Operator.GeneralizedInverse.Operators
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Local normal form of a Fredholm map

This file gives the Lyapunov--Schmidt finite-dimensional reduction of a nonlinear map at a point
where its derivative is Fredholm. A Fredholm package splits the domain and codomain into
essential parts, on which the derivative is invertible, and finite-dimensional inessential
parts. Projecting the nonlinear map to the essential codomain and retaining the inessential
domain coordinate gives a local homeomorphism. When the original map is `C^k`, the inverse
coordinates and the finite-dimensional obstruction are `C^k` as germs at the base point. In
these coordinates the original map has the form

`(r, k) ↦ r + q(r, k)`,

where `q` takes values in the finite-dimensional codomain complement. Thus all failure of
surjectivity is confined to the finite-dimensional codomain complement; after fixing `r`, the
remaining variable `k` also ranges over a finite-dimensional space. This is the normal-form
ingredient of the Sard--Smale argument.

The construction follows S. Smale, *An infinite dimensional version of Sard's theorem*,
Amer. J. Math. 87 (1965), 861--866, and McDuff--Salamon, *J-holomorphic Curves and Symplectic
Topology*, Appendix A; the linear splittings are Mathlib's `ContinuousLinearMap.FredholmPackage`.
The chart is a special case of the Lyapunov--Schmidt chart of
`TauCeti.Analysis.Calculus.NormalForm.LyapunovSchmidt`, see [DR, Remark 3.4]. A package of `T`
fixes the complements `pkg.decDom.X₁` of the kernel and `pkg.decCodom.X₀` of the range, and it
gives `T` a generalized inverse (`ContinuousLinearMap.FredholmPackage.hasGeneralizedInverse`).
The local chart is the Lyapunov--Schmidt chart `HasStrictFDerivAt.lyapunovSchmidtChart` for these
complements, followed by the affine isomorphism `y ↦ (pkg.decCodom.proj (f a), 0) + Φ₀ y` onto
`pkg.decCodom.X₁ × pkg.decDom.X₀`, where `Φ₀` is the linear coordinate change
`ContinuousLinearMap.FredholmPackage.normalFormEquivL`. The inverse chart is therefore as regular
as the inverse Lyapunov--Schmidt chart, and the obstruction is the cokernel component of `f` in
these coordinates.

## Main declarations

* `ContinuousLinearMap.FredholmPackage.normalFormEquivL`: the linear coordinate change
  determined by a Fredholm package.
* `ContinuousLinearMap.FredholmPackage.normalFormMap`: the nonlinear coordinate map.
* `ContinuousLinearMap.FredholmPackage.normalFormMap_eq`: it is the Lyapunov--Schmidt map
  `ContinuousLinearMap.HasGeneralizedInverse.lyapunovSchmidtMap` for the complements fixed by the
  package, followed by the affine isomorphism above.
* `ContinuousLinearMap.FredholmPackage.normalFormOpenPartialHomeomorph`: the local homeomorphism
  defined by that map, the Lyapunov--Schmidt chart followed by the affine isomorphism
  (`ContinuousLinearMap.FredholmPackage.normalFormOpenPartialHomeomorph_def`).
* `ContinuousLinearMap.FredholmPackage.obstructionMap`: the remainder valued in the
  finite-dimensional complementary codomain direction.
* `ContinuousLinearMap.FredholmPackage.obstructionSlice`: the finite-dimensional obstruction
  obtained by fixing the essential coordinate.
* `ContinuousLinearMap.FredholmPackage.apply_normalFormOpenPartialHomeomorph_symm`:
  reconstruction of the original map from its essential coordinate and obstruction map.
* `ContinuousLinearMap.FredholmPackage.apply_normalFormOpenPartialHomeomorph_symm_eq_iff`: the
  solutions of `f x = v` in the chart are the points over the essential part of `v` where the
  obstruction equals the complementary part of `v`; this is the Lyapunov--Schmidt reduction.
* `ContinuousLinearMap.FredholmPackage.hasFDerivAt_comp_normalFormOpenPartialHomeomorph_symm`: the
  derivative of the map in normal-form coordinates, `w ↦ w.1 + Dq(y) w`.
* `ContinuousLinearMap.FredholmPackage.hasStrictFDerivAt_obstructionMap_self`: the obstruction has
  zero derivative at the base point.
* `ContinuousLinearMap.FredholmPackage.hasStrictFDerivAt_obstructionSlice_self`: the same for the
  finite-dimensional slice of the obstruction through the base point.
* `ContinuousLinearMap.FredholmPackage.hasFDerivAt_obstructionSlice`: at any point where the
  obstruction has a derivative, its slice derivative is the restriction of that derivative to
  the kernel direction.
* `ContinuousLinearMap.FredholmPackage.contDiffAt_normalFormOpenPartialHomeomorph_symm_self`: the
  inverse normal-form coordinates have the same `C^k` regularity as the original map, at the
  normal-form coordinate of the base point.
* `ContinuousLinearMap.FredholmPackage.contDiffAt_obstructionMap_self`: the obstruction has the
  same `C^k` regularity as the original map, at the normal-form coordinate of the base point.
* `ContinuousLinearMap.FredholmPackage.eventually_mem_target_contDiffAt_normalForm`: near the
  coordinate of the base point, the chart, the obstruction and the map are all `C^k` and the chart
  has invertible derivative.
* `ContinuousLinearMap.FredholmPackage.contDiffAt_obstructionSlice_self`: the finite-dimensional
  obstruction slice through the base point has that same `C^k` regularity; this is the input
  finite-dimensional Sard needs.

## References

* S. Smale, *An infinite dimensional version of Sard's theorem*, Amer. J. Math. 87 (1965),
  861--866.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, Appendix A.
* [DR] T. Diez and G. Rudolph, *Normal form of equivariant maps in infinite dimensions*, Ann.
  Global Anal. Geom. (2021), doi:10.1007/s10455-021-09777-2, Remark 3.4.
-/

public section

noncomputable section

open Filter Set

open scoped ContDiff Topology

namespace ContinuousLinearMap.FredholmPackage

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {T : E →L[𝕜] F} (pkg : ContinuousLinearMap.FredholmPackage T)

/-! ### Linear and nonlinear coordinates -/

/-- The linear coordinate change associated to a Fredholm package. It first splits the domain as
the essential summand and the finite-dimensional kernel summand, then uses the package's
equivalence on the essential coordinate. -/
def normalFormEquivL :
    E ≃L[𝕜] (pkg.decCodom.X₁ × pkg.decDom.X₀) :=
  (Submodule.prodEquivOfIsTopCompl _ _ pkg.decDom.isTopCompl).symm.trans
    (pkg.equiv.prodCongr (ContinuousLinearEquiv.refl 𝕜 pkg.decDom.X₀))

/-- The essential coordinate of the linear normal form is the projection of `T x` to the
essential codomain summand. -/
@[simp]
theorem normalFormEquivL_fst (x : E) :
    (pkg.normalFormEquivL x).1 = pkg.decCodom.proj (T x) := by
  simp [normalFormEquivL, pkg.eq_equiv]

/-- The inessential coordinate of the linear normal form is the projection of `x` to the
finite-dimensional kernel summand. -/
@[simp]
theorem normalFormEquivL_snd (x : E) :
    (pkg.normalFormEquivL x).2 =
      pkg.decDom.X₀.projectionOntoL pkg.decDom.X₁ pkg.decDom.isTopCompl.symm x := by
  simp [normalFormEquivL]

/-- The inverse linear normal-form coordinates reassemble the essential and inessential domain
components. -/
@[simp]
theorem normalFormEquivL_symm_apply (y : pkg.decCodom.X₁ × pkg.decDom.X₀) :
    pkg.normalFormEquivL.symm y = (pkg.equiv.symm y.1 : E) + (y.2 : E) := by
  simp [normalFormEquivL]

/-- The nonlinear normal-form coordinate map at `a`. Its first coordinate is the projection of
`f x` to the essential codomain summand; its second remembers the finite-dimensional kernel
coordinate of `x - a`. -/
def normalFormMap (f : E → F) (a : E) (x : E) :
    pkg.decCodom.X₁ × pkg.decDom.X₀ :=
  (pkg.decCodom.proj (f x),
    pkg.decDom.X₀.projectionOntoL pkg.decDom.X₁ pkg.decDom.isTopCompl.symm (x - a))

/-- The two components of the nonlinear normal-form coordinate map. -/
@[simp]
theorem normalFormMap_apply (f : E → F) (a x : E) :
    pkg.normalFormMap f a x =
      (pkg.decCodom.proj (f x),
        pkg.decDom.X₀.projectionOntoL pkg.decDom.X₁ pkg.decDom.isTopCompl.symm (x - a)) :=
  (rfl)

/-- The normal-form coordinate map evaluated at its base point. Not a `simp` lemma: the general
`normalFormMap_apply` already rewrites the left-hand side. -/
theorem normalFormMap_self (f : E → F) (a : E) :
    pkg.normalFormMap f a a = (pkg.decCodom.proj (f a), 0) := by
  simp [normalFormMap]

/-- The derivative of the nonlinear normal-form coordinate map at any point is the product of the
projected derivative of `f` and the fixed projection onto the inessential domain summand. -/
theorem hasStrictFDerivAt_normalFormMap_of_hasStrictFDerivAt
    {f : E → F} {a x : E} {T' : E →L[𝕜] F}
    (hf : HasStrictFDerivAt f T' x) :
    HasStrictFDerivAt (pkg.normalFormMap f a)
      ((pkg.decCodom.proj.comp T').prod
        (pkg.decDom.X₀.projectionOntoL pkg.decDom.X₁ pkg.decDom.isTopCompl.symm)) x := by
  have hfst : HasStrictFDerivAt (fun x ↦ pkg.decCodom.proj (f x))
      (pkg.decCodom.proj.comp T') x :=
    pkg.decCodom.proj.hasStrictFDerivAt.comp x hf
  let P := pkg.decDom.X₀.projectionOntoL pkg.decDom.X₁ pkg.decDom.isTopCompl.symm
  have hsnd : HasStrictFDerivAt
      (fun x ↦ P (x - a)) P x := by
    simpa only [map_sub] using P.hasStrictFDerivAt.sub_const (P a)
  exact hfst.prodMk hsnd

/-- The derivative of the nonlinear normal-form coordinate map at its base point is precisely the
linear coordinate equivalence associated to the Fredholm package. -/
theorem hasStrictFDerivAt_normalFormMap {f : E → F} {a : E}
    (hf : HasStrictFDerivAt f T a) :
    HasStrictFDerivAt (pkg.normalFormMap f a)
      (pkg.normalFormEquivL : E →L[𝕜] pkg.decCodom.X₁ × pkg.decDom.X₀) a :=
  (pkg.hasStrictFDerivAt_normalFormMap_of_hasStrictFDerivAt hf).congr_fderiv <| by
    ext x <;> simp

/-- The nonlinear normal-form coordinate map has the same `C^k` regularity as the original map,
at every point where the latter is `C^k`. -/
theorem contDiffAt_normalFormMap {f : E → F} {a x : E} {n : ℕ∞ω}
    (hf : ContDiffAt 𝕜 n f x) :
    ContDiffAt 𝕜 n (pkg.normalFormMap f a) x := by
  unfold normalFormMap
  fun_prop

/-- The nonlinear normal-form coordinate map is the Lyapunov--Schmidt map for the complements
fixed by the package, `pkg.decDom.X₁` of the kernel and `pkg.decCodom.X₀` of the range, followed
by the affine isomorphism `y ↦ (pkg.decCodom.proj (f a), 0) + pkg.normalFormEquivL y`. Its two
components are `pkg.decCodom.proj (f a) + pkg.decCodom.proj (T y)` and the projection of `y` onto
the kernel `pkg.decDom.X₀` along `pkg.decDom.X₁`. -/
theorem normalFormMap_eq (f : E → F) (a : E) :
    pkg.normalFormMap f a =
      (fun y ↦ (pkg.decCodom.proj (f a), 0) + pkg.normalFormEquivL y) ∘
        HasGeneralizedInverse.lyapunovSchmidtMap f a pkg.hasGeneralizedInverse
          pkg.isTopCompl_ker_decDom_X₁ pkg.isTopCompl_decCodom_X₀_range := by
  have hQ := pkg.isTopCompl_decCodom_X₀_range
  ext x : 1
  simp only [Prod.ext_iff, normalFormMap_apply, Function.comp_apply, Prod.fst_add, Prod.snd_add,
    normalFormEquivL_fst, normalFormEquivL_snd, zero_add]
  refine ⟨?_, ?_⟩
  · -- `pkg.decCodom.proj` kills the component of `f x - f a` in the complement of the range.
    have hw := Submodule.projectionL_add_projectionL_eq_self hQ.symm (f x - f a)
    have h₀ : pkg.decCodom.proj (pkg.decCodom.X₀.projectionL T.range hQ (f x - f a)) = 0 :=
      Submodule.projectionOntoL_apply_eq_zero_of_mem_right _ (Submodule.projectionL_apply_mem hQ _)
    rw [HasGeneralizedInverse.apply_lyapunovSchmidtMap, eq_sub_of_add_eq hw,
      map_sub pkg.decCodom.proj (f x - f a), h₀, sub_zero, map_sub pkg.decCodom.proj (f x) (f a),
      add_sub_cancel]
  · rw [HasGeneralizedInverse.apply_lyapunovSchmidtMap_of_le_ker _ _ _ _ _
      (Submodule.ker_projectionOntoL _).ge]

/-! ### The normal-form chart -/

section Chart

variable [CompleteSpace E]

/-- The local homeomorphism putting a map into Fredholm normal-form coordinates near a point where
its derivative is represented by `pkg`: the Lyapunov--Schmidt chart for the complements
`pkg.decDom.X₁` of the kernel and `pkg.decCodom.X₀` of the range, followed by the affine
isomorphism `y ↦ (pkg.decCodom.proj (f a), 0) + pkg.normalFormEquivL y`. -/
def normalFormOpenPartialHomeomorph {f : E → F} {a : E} (hf : HasStrictFDerivAt f T a) :
    OpenPartialHomeomorph E (pkg.decCodom.X₁ × pkg.decDom.X₀) :=
  (hf.lyapunovSchmidtChart pkg.hasGeneralizedInverse pkg.isTopCompl_ker_decDom_X₁
    pkg.isTopCompl_decCodom_X₀_range).transHomeomorph
    (pkg.normalFormEquivL.toHomeomorph.trans (.addLeft (pkg.decCodom.proj (f a), 0)))

/-- The Fredholm normal-form chart is the Lyapunov--Schmidt chart for the complements
`pkg.decDom.X₁` of the kernel and `pkg.decCodom.X₀` of the range, followed by the affine
isomorphism `y ↦ (pkg.decCodom.proj (f a), 0) + pkg.normalFormEquivL y`. -/
theorem normalFormOpenPartialHomeomorph_def {f : E → F} {a : E} (hf : HasStrictFDerivAt f T a) :
    pkg.normalFormOpenPartialHomeomorph hf =
      (hf.lyapunovSchmidtChart pkg.hasGeneralizedInverse pkg.isTopCompl_ker_decDom_X₁
        pkg.isTopCompl_decCodom_X₀_range).transHomeomorph
        (pkg.normalFormEquivL.toHomeomorph.trans (.addLeft (pkg.decCodom.proj (f a), 0))) := by
  rw [normalFormOpenPartialHomeomorph]

/-- The Fredholm normal-form homeomorphism agrees with the normal-form coordinate map everywhere;
its source only controls where the inverse laws apply. -/
@[simp]
theorem normalFormOpenPartialHomeomorph_apply {f : E → F} {a : E}
    (hf : HasStrictFDerivAt f T a) (x : E) :
    pkg.normalFormOpenPartialHomeomorph hf x = pkg.normalFormMap f a x := by
  rw [normalFormOpenPartialHomeomorph_def, OpenPartialHomeomorph.transHomeomorph_apply,
    HasStrictFDerivAt.coe_lyapunovSchmidtChart, normalFormMap_eq, Function.comp_apply,
    Function.comp_apply, Homeomorph.trans_apply, ContinuousLinearEquiv.coe_toHomeomorph,
    Homeomorph.coe_addLeft]

/-- The inverse of the Fredholm normal-form chart undoes the affine isomorphism
`y ↦ (pkg.decCodom.proj (f a), 0) + pkg.normalFormEquivL y` and then applies the inverse of the
Lyapunov--Schmidt chart. -/
theorem normalFormOpenPartialHomeomorph_symm_apply {f : E → F} {a : E}
    (hf : HasStrictFDerivAt f T a) (y : pkg.decCodom.X₁ × pkg.decDom.X₀) :
    (pkg.normalFormOpenPartialHomeomorph hf).symm y =
      (hf.lyapunovSchmidtChart pkg.hasGeneralizedInverse pkg.isTopCompl_ker_decDom_X₁
        pkg.isTopCompl_decCodom_X₀_range).symm
        (pkg.normalFormEquivL.symm (y - (pkg.decCodom.proj (f a), 0))) := by
  simp only [normalFormOpenPartialHomeomorph_def, OpenPartialHomeomorph.transHomeomorph_symm_apply,
    Function.comp_apply, Homeomorph.symm_trans_apply, Homeomorph.addLeft_symm,
    Homeomorph.coe_addLeft, ← ContinuousLinearEquiv.toHomeomorph_symm,
    ContinuousLinearEquiv.coe_toHomeomorph, neg_add_eq_sub]

/-- The base point belongs to the source of the Fredholm normal-form homeomorphism. -/
theorem mem_normalFormOpenPartialHomeomorph_source {f : E → F} {a : E}
    (hf : HasStrictFDerivAt f T a) :
    a ∈ (pkg.normalFormOpenPartialHomeomorph hf).source := by
  rw [normalFormOpenPartialHomeomorph_def, OpenPartialHomeomorph.transHomeomorph_source]
  exact hf.mem_lyapunovSchmidtChart_source _ _ _

/-- The normal-form coordinate of the base point belongs to the target of the local
homeomorphism. -/
theorem normalFormOpenPartialHomeomorph_self_mem_target {f : E → F} {a : E}
    (hf : HasStrictFDerivAt f T a) :
    (pkg.decCodom.proj (f a), 0) ∈ (pkg.normalFormOpenPartialHomeomorph hf).target := by
  simpa only [normalFormOpenPartialHomeomorph_apply, normalFormMap_self] using
    (pkg.normalFormOpenPartialHomeomorph hf).map_source
      (pkg.mem_normalFormOpenPartialHomeomorph_source hf)

/-- Applying the inverse normal-form coordinate map to the coordinate of the base point returns
the base point. -/
@[simp]
theorem normalFormOpenPartialHomeomorph_symm_self {f : E → F} {a : E}
    (hf : HasStrictFDerivAt f T a) :
    (pkg.normalFormOpenPartialHomeomorph hf).symm
      (pkg.decCodom.X₁.projectionOnto pkg.decCodom.X₀ pkg.decCodom.isTopCompl.isCompl (f a), 0) =
        a := by
  rw [← Submodule.coe_projectionOntoL pkg.decCodom.isTopCompl,
    ← pkg.normalFormMap_self f a, ← pkg.normalFormOpenPartialHomeomorph_apply hf]
  exact (pkg.normalFormOpenPartialHomeomorph hf).left_inv
    (pkg.mem_normalFormOpenPartialHomeomorph_source hf)

/-- `normalFormOpenPartialHomeomorph_symm_self` with the essential coordinate written as
`pkg.decCodom.proj (f a)`, the form in which the base coordinate appears in the rest of the
normal-form API. Not a `simp` lemma: `simp` rewrites `pkg.decCodom.proj (f a)` to the
`projectionOnto` form by `Submodule.coe_projectionOntoL`, after which
`normalFormOpenPartialHomeomorph_symm_self` applies. -/
theorem normalFormOpenPartialHomeomorph_symm_proj_self {f : E → F} {a : E}
    (hf : HasStrictFDerivAt f T a) :
    (pkg.normalFormOpenPartialHomeomorph hf).symm (pkg.decCodom.proj (f a), 0) = a := by
  simpa only [Submodule.coe_projectionOntoL] using pkg.normalFormOpenPartialHomeomorph_symm_self hf

/-- Near the coordinate of the base point, the inverse normal-form chart takes values in any
prescribed neighbourhood of `a`: a property holding eventually near `a` holds eventually for the
inverse chart near `(pkg.decCodom.proj (f a), 0)`. -/
theorem eventually_normalFormOpenPartialHomeomorph_symm {f : E → F} {a : E}
    (hf : HasStrictFDerivAt f T a) {p : E → Prop} (hp : ∀ᶠ x in 𝓝 a, p x) :
    ∀ᶠ y in 𝓝 (pkg.decCodom.proj (f a), (0 : pkg.decDom.X₀)),
      p ((pkg.normalFormOpenPartialHomeomorph hf).symm y) := by
  refine ((pkg.normalFormOpenPartialHomeomorph hf).continuousAt_symm
    (pkg.normalFormOpenPartialHomeomorph_self_mem_target hf)).eventually ?_
  rwa [pkg.normalFormOpenPartialHomeomorph_symm_proj_self hf]

/-! ### The finite-dimensional obstruction map -/

/-- The inessential-codomain component of `f` in Fredholm normal-form coordinates. Its codomain is
finite dimensional by `pkg.decCodom.finite_X₀`; fixing the first coordinate gives
`pkg.obstructionSlice`, a map between the finite-dimensional spaces `pkg.decDom.X₀` and
`pkg.decCodom.X₀`, whose neighborhood regularity at the base coordinate — the remaining input for
Sard — is `pkg.contDiffAt_obstructionSlice_self`. Values outside the target of
`pkg.normalFormOpenPartialHomeomorph hf` are irrelevant, as for any
`OpenPartialHomeomorph` inverse. -/
def obstructionMap {f : E → F} {a : E} (hf : HasStrictFDerivAt f T a)
    (y : pkg.decCodom.X₁ × pkg.decDom.X₀) : pkg.decCodom.X₀ :=
  pkg.decCodom.X₀.projectionOntoL pkg.decCodom.X₁ pkg.decCodom.isTopCompl.symm
    (f ((pkg.normalFormOpenPartialHomeomorph hf).symm y))

/-- The finite-dimensional obstruction map obtained by fixing the essential codomain coordinate.
Both its domain and codomain are finite dimensional. This is the map to which finite-dimensional
Sard is applied in the Lyapunov--Schmidt proof of Sard--Smale. -/
def obstructionSlice {f : E → F} {a : E} (hf : HasStrictFDerivAt f T a)
    (y : pkg.decCodom.X₁) (z : pkg.decDom.X₀) : pkg.decCodom.X₀ :=
  pkg.obstructionMap hf (y, z)

/-- The obstruction map is the complementary-codomain projection of `f` after applying the
inverse normal-form coordinates. -/
@[simp]
theorem obstructionMap_apply {f : E → F} {a : E} (hf : HasStrictFDerivAt f T a)
    (y : pkg.decCodom.X₁ × pkg.decDom.X₀) :
    pkg.obstructionMap hf y =
      pkg.decCodom.X₀.projectionOntoL pkg.decCodom.X₁ pkg.decCodom.isTopCompl.symm
        (f ((pkg.normalFormOpenPartialHomeomorph hf).symm y)) :=
  (rfl)

/-- The obstruction slice is the obstruction map with its essential coordinate fixed. -/
@[simp]
theorem obstructionSlice_apply {f : E → F} {a : E} (hf : HasStrictFDerivAt f T a)
    (y : pkg.decCodom.X₁) (z : pkg.decDom.X₀) :
    pkg.obstructionSlice hf y z = pkg.obstructionMap hf (y, z) :=
  (rfl)

/-- Fixing the essential coordinate differentiates the obstruction along the inclusion of the
inessential domain summand as the second normal-form factor: if the obstruction map has
derivative `q'` at `y`, the obstruction slice through `y` has derivative `q'` precomposed with
`ContinuousLinearMap.inr`. -/
theorem hasFDerivAt_obstructionSlice {f : E → F} {a : E}
    (hf : HasStrictFDerivAt f T a) {y : pkg.decCodom.X₁ × pkg.decDom.X₀}
    {q' : (pkg.decCodom.X₁ × pkg.decDom.X₀) →L[𝕜] pkg.decCodom.X₀}
    (hq : HasFDerivAt (pkg.obstructionMap hf) q' y) :
    HasFDerivAt (pkg.obstructionSlice hf y.1)
      (q'.comp (ContinuousLinearMap.inr 𝕜 pkg.decCodom.X₁ pkg.decDom.X₀)) y.2 := by
  rw [funext (pkg.obstructionSlice_apply hf y.1)]
  exact hq.comp y.2 (hasFDerivAt_prodMk_right (𝕜 := 𝕜) y.1 y.2)

/-- At the coordinate of the base point the obstruction is the inessential-codomain component
of `f a`. Not a `simp` lemma: `obstructionMap_apply` and
`normalFormOpenPartialHomeomorph_symm_self` already rewrite the left-hand side. -/
theorem obstructionMap_self {f : E → F} {a : E} (hf : HasStrictFDerivAt f T a) :
    pkg.obstructionMap hf (pkg.decCodom.proj (f a), 0) =
      pkg.decCodom.X₀.projectionOntoL pkg.decCodom.X₁ pkg.decCodom.isTopCompl.symm (f a) := by
  simp

/-- In normal-form coordinates, the essential component of `f` is the first coordinate. -/
theorem proj_apply_normalFormOpenPartialHomeomorph_symm {f : E → F} {a : E}
    (hf : HasStrictFDerivAt f T a)
    {y : pkg.decCodom.X₁ × pkg.decDom.X₀}
    (hy : y ∈ (pkg.normalFormOpenPartialHomeomorph hf).target) :
    pkg.decCodom.proj (f ((pkg.normalFormOpenPartialHomeomorph hf).symm y)) = y.1 := by
  have hright := (pkg.normalFormOpenPartialHomeomorph hf).right_inv hy
  rw [pkg.normalFormOpenPartialHomeomorph_apply hf] at hright
  exact congrArg Prod.fst hright

/-- **Fredholm local normal form.** On the target of the normal-form chart, the original map is
the sum of its essential coordinate and the finite-dimensional obstruction. -/
theorem apply_normalFormOpenPartialHomeomorph_symm {f : E → F} {a : E}
    (hf : HasStrictFDerivAt f T a)
    {y : pkg.decCodom.X₁ × pkg.decDom.X₀}
    (hy : y ∈ (pkg.normalFormOpenPartialHomeomorph hf).target) :
    f ((pkg.normalFormOpenPartialHomeomorph hf).symm y) =
      (y.1 : F) + (pkg.obstructionMap hf y : F) := by
  rw [pkg.obstructionMap_apply, ← pkg.proj_apply_normalFormOpenPartialHomeomorph_symm hf hy]
  simpa only [Submodule.coe_projectionOntoL_apply] using
    (Submodule.projectionL_add_projectionL_eq_self pkg.decCodom.isTopCompl
      (f ((pkg.normalFormOpenPartialHomeomorph hf).symm y))).symm

/-- **Zeros in normal-form coordinates.** On the target of the normal-form chart, `f` takes the
value `v` exactly when the essential coordinate is the essential part of `v` and the obstruction
is the complementary part of `v`. -/
theorem apply_normalFormOpenPartialHomeomorph_symm_eq_iff {f : E → F} {a : E}
    (hf : HasStrictFDerivAt f T a) {y : pkg.decCodom.X₁ × pkg.decDom.X₀}
    (hy : y ∈ (pkg.normalFormOpenPartialHomeomorph hf).target) (v : F) :
    f ((pkg.normalFormOpenPartialHomeomorph hf).symm y) = v ↔
      y.1 = pkg.decCodom.proj v ∧
        pkg.obstructionMap hf y =
          pkg.decCodom.X₀.projectionOntoL pkg.decCodom.X₁ pkg.decCodom.isTopCompl.symm v := by
  have hv : ((pkg.decCodom.proj v : pkg.decCodom.X₁) : F) +
      (pkg.decCodom.X₀.projectionOntoL pkg.decCodom.X₁ pkg.decCodom.isTopCompl.symm v : F) = v := by
    simpa only [Submodule.coe_projectionOntoL_apply] using
      Submodule.projectionL_add_projectionL_eq_self pkg.decCodom.isTopCompl v
  rw [pkg.apply_normalFormOpenPartialHomeomorph_symm hf hy, ← Prod.mk.injEq,
    ← (Submodule.prodEquivOfIsCompl _ _ pkg.decCodom.isTopCompl.isCompl).injective.eq_iff,
    Submodule.coe_prodEquivOfIsCompl', Submodule.coe_prodEquivOfIsCompl', hv]

/-- **Derivative of the local normal form.** At a point of the chart's target where the
obstruction is differentiable, `f ∘ Φ⁻¹ = (y ↦ y.1 + q y)` has derivative
`w ↦ w.1 + Dq(y) w`. -/
theorem hasFDerivAt_comp_normalFormOpenPartialHomeomorph_symm {f : E → F} {a : E}
    (hf : HasStrictFDerivAt f T a) {y : pkg.decCodom.X₁ × pkg.decDom.X₀}
    (hy : y ∈ (pkg.normalFormOpenPartialHomeomorph hf).target)
    (hq : DifferentiableAt 𝕜 (pkg.obstructionMap hf) y) :
    HasFDerivAt (f ∘ (pkg.normalFormOpenPartialHomeomorph hf).symm)
      (pkg.decCodom.X₁.subtypeL.comp (ContinuousLinearMap.fst 𝕜 _ _) +
        pkg.decCodom.X₀.subtypeL.comp (fderiv 𝕜 (pkg.obstructionMap hf) y)) y := by
  refine ((pkg.decCodom.X₁.subtypeL.hasFDerivAt.comp y hasFDerivAt_fst).add
    (pkg.decCodom.X₀.subtypeL.hasFDerivAt.comp y hq.hasFDerivAt)).congr_of_eventuallyEq ?_
  filter_upwards [(pkg.normalFormOpenPartialHomeomorph hf).open_target.mem_nhds hy] with y' hy'
  exact pkg.apply_normalFormOpenPartialHomeomorph_symm hf hy'

/-- The inverse normal-form coordinates have derivative inverse to the linear normal-form
equivalence at the coordinate of the base point. -/
theorem hasStrictFDerivAt_normalFormOpenPartialHomeomorph_symm_self {f : E → F} {a : E}
    (hf : HasStrictFDerivAt f T a) :
    HasStrictFDerivAt (pkg.normalFormOpenPartialHomeomorph hf).symm
      (pkg.normalFormEquivL.symm :
        (pkg.decCodom.X₁ × pkg.decDom.X₀) →L[𝕜] E)
      (pkg.decCodom.proj (f a), 0) := by
  refine (pkg.normalFormOpenPartialHomeomorph hf).hasStrictFDerivAt_symm
    (pkg.normalFormOpenPartialHomeomorph_self_mem_target hf) ?_
  rw [pkg.normalFormOpenPartialHomeomorph_symm_proj_self hf,
    funext (pkg.normalFormOpenPartialHomeomorph_apply hf)]
  exact pkg.hasStrictFDerivAt_normalFormMap hf

/-- The finite-dimensional obstruction has zero derivative at the coordinate of the base point.
This is the differential statement that the chosen essential coordinate absorbs the entire
linear part of `f`. -/
theorem hasStrictFDerivAt_obstructionMap_self {f : E → F} {a : E}
    (hf : HasStrictFDerivAt f T a) :
    HasStrictFDerivAt (pkg.obstructionMap hf)
      (0 : (pkg.decCodom.X₁ × pkg.decDom.X₀) →L[𝕜] pkg.decCodom.X₀)
      (pkg.decCodom.proj (f a), 0) := by
  let P := pkg.decCodom.X₀.projectionOntoL pkg.decCodom.X₁ pkg.decCodom.isTopCompl.symm
  have hinv := pkg.hasStrictFDerivAt_normalFormOpenPartialHomeomorph_symm_self hf
  have hf' : HasStrictFDerivAt f T
      ((pkg.normalFormOpenPartialHomeomorph hf).symm (pkg.decCodom.proj (f a), 0)) := by
    rwa [pkg.normalFormOpenPartialHomeomorph_symm_proj_self hf]
  have hcomp : HasStrictFDerivAt
      (fun y ↦ P (f ((pkg.normalFormOpenPartialHomeomorph hf).symm y)))
      (P.comp (T.comp (pkg.normalFormEquivL.symm :
        (pkg.decCodom.X₁ × pkg.decDom.X₀) →L[𝕜] E)))
      (pkg.decCodom.proj (f a), 0) :=
    P.hasStrictFDerivAt.comp _ (hf'.comp _ hinv)
  have hzero : P.comp (T.comp (pkg.normalFormEquivL.symm :
      (pkg.decCodom.X₁ × pkg.decDom.X₀) →L[𝕜] E)) = 0 := by
    refine ContinuousLinearMap.ext fun y ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, _root_.zero_apply, P]
    exact Submodule.projectionOntoL_apply_eq_zero_of_mem_right _ <|
      pkg.range_eq.le (LinearMap.mem_range_self (T : E →ₗ[𝕜] F) _)
  rw [funext (pkg.obstructionMap_apply hf)]
  exact hcomp.congr_fderiv hzero

/-- The finite-dimensional obstruction slice through the base point has zero derivative at the
base coordinate: this is the statement `hasStrictFDerivAt_obstructionMap_self` reduced to the
finite-dimensional kernel direction, which is where Sard is applied. -/
theorem hasStrictFDerivAt_obstructionSlice_self {f : E → F} {a : E}
    (hf : HasStrictFDerivAt f T a) :
    HasStrictFDerivAt (pkg.obstructionSlice hf (pkg.decCodom.proj (f a)))
      (0 : pkg.decDom.X₀ →L[𝕜] pkg.decCodom.X₀) 0 := by
  have hcomp := (pkg.hasStrictFDerivAt_obstructionMap_self hf).comp (0 : pkg.decDom.X₀)
    ((hasStrictFDerivAt_const (pkg.decCodom.proj (f a)) (0 : pkg.decDom.X₀)).prodMk
      (hasStrictFDerivAt_id (0 : pkg.decDom.X₀)))
  rw [funext (pkg.obstructionSlice_apply hf (pkg.decCodom.proj (f a)))]
  exact hcomp.congr_fderiv (ContinuousLinearMap.zero_comp _)

/-! ### Smoothness of the finite-dimensional reduction -/

/-- The normal-form chart has the same `C^k` regularity as the original map, at every point where
the latter is `C^k`. -/
theorem contDiffAt_normalFormOpenPartialHomeomorph {f : E → F} {a x : E} {n : ℕ∞ω}
    (hfd : HasStrictFDerivAt f T a) (hf : ContDiffAt 𝕜 n f x) :
    ContDiffAt 𝕜 n (pkg.normalFormOpenPartialHomeomorph hfd) x := by
  rw [funext (pkg.normalFormOpenPartialHomeomorph_apply hfd)]
  exact pkg.contDiffAt_normalFormMap hf

/-- If `f` is `C^k` at the base point, then the inverse normal-form coordinates are `C^k` at the
coordinate of that point. Here `n` may be any value in `ℕ∞ω`, including `0` and `ω`. -/
theorem contDiffAt_normalFormOpenPartialHomeomorph_symm_self {f : E → F} {a : E} {n : ℕ∞ω}
    (hfd : HasStrictFDerivAt f T a) (hf : ContDiffAt 𝕜 n f a) :
    ContDiffAt 𝕜 n (pkg.normalFormOpenPartialHomeomorph hfd).symm
      (pkg.decCodom.proj (f a), 0) := by
  set φ := hfd.lyapunovSchmidtChart pkg.hasGeneralizedInverse pkg.isTopCompl_ker_decDom_X₁
    pkg.isTopCompl_decCodom_X₀_range
  set y₀ : pkg.decCodom.X₁ × pkg.decDom.X₀ := (pkg.decCodom.proj (f a), 0)
  have hφ : ContDiffAt 𝕜 n φ.symm (pkg.normalFormEquivL.symm (y₀ - y₀)) := by
    rw [sub_self, map_zero]
    exact hfd.contDiffAt_lyapunovSchmidtChart_symm _ _ _
      (hfd.zero_mem_lyapunovSchmidtChart_target _ _ _) (by rwa [hfd.lyapunovSchmidtChart_symm_zero])
  have hA : ContDiffAt 𝕜 n (fun y ↦ pkg.normalFormEquivL.symm (y - y₀)) y₀ :=
    pkg.normalFormEquivL.symm.contDiff.contDiffAt.comp _ (contDiffAt_id.sub contDiffAt_const)
  rw [funext (pkg.normalFormOpenPartialHomeomorph_symm_apply hfd)]
  exact hφ.comp y₀ hA

/-- If `f` is `C^k` at a point with Fredholm derivative, then its finite-dimensional obstruction
in Lyapunov--Schmidt coordinates is `C^k` at the corresponding normal-form coordinate. -/
theorem contDiffAt_obstructionMap_self {f : E → F} {a : E} {n : ℕ∞ω}
    (hfd : HasStrictFDerivAt f T a) (hf : ContDiffAt 𝕜 n f a) :
    ContDiffAt 𝕜 n (pkg.obstructionMap hfd) (pkg.decCodom.proj (f a), 0) := by
  let P := pkg.decCodom.X₀.projectionOntoL pkg.decCodom.X₁ pkg.decCodom.isTopCompl.symm
  have hinv := pkg.contDiffAt_normalFormOpenPartialHomeomorph_symm_self hfd hf
  have hf' : ContDiffAt 𝕜 n f
      ((pkg.normalFormOpenPartialHomeomorph hfd).symm (pkg.decCodom.proj (f a), 0)) := by
    rwa [pkg.normalFormOpenPartialHomeomorph_symm_proj_self hfd]
  rw [funext (pkg.obstructionMap_apply hfd)]
  exact P.contDiff.contDiffAt.comp _ (hf'.comp _ hinv)

/-- **Normal-form regularity near the base point.** Near the base coordinate of the normal-form
chart of a `C^k` map with Fredholm derivative, `k ≥ 1`, the chart, the obstruction and the map
itself are all `C^k` and the chart has invertible derivative. -/
theorem eventually_mem_target_contDiffAt_normalForm {f : E → F} {a : E}
    (hT : HasStrictFDerivAt f T a) {k : ℕ} (hk : 1 ≤ k) (hf : ContDiffAt 𝕜 (k : ℕ∞ω) f a) :
    ∀ᶠ y in 𝓝 (pkg.decCodom.proj (f a), (0 : pkg.decDom.X₀)),
      y ∈ (pkg.normalFormOpenPartialHomeomorph hT).target ∧
      ContDiffAt 𝕜 (k : ℕ∞ω) (pkg.obstructionMap hT) y ∧
      ContDiffAt 𝕜 (k : ℕ∞ω) (pkg.normalFormOpenPartialHomeomorph hT).symm y ∧
      (∃ e : (pkg.decCodom.X₁ × pkg.decDom.X₀) ≃L[𝕜] E,
        (e : (pkg.decCodom.X₁ × pkg.decDom.X₀) →L[𝕜] E) =
          fderiv 𝕜 (pkg.normalFormOpenPartialHomeomorph hT).symm y) ∧
      ContDiffAt 𝕜 (k : ℕ∞ω) f ((pkg.normalFormOpenPartialHomeomorph hT).symm y) := by
  have hk1 : (1 : ℕ∞ω) ≤ (k : ℕ∞ω) := by exact_mod_cast hk
  have hk0 : ((k : ℕ∞ω)) ≠ 0 := by
    intro h
    exact absurd (h ▸ hk1) (by simp)
  have hkω : ((k : ℕ∞ω)) ≠ ∞ := by simp
  have : CompleteSpace pkg.decDom.X₀ := pkg.decDom.isTopCompl.isClosed'.completeSpace_coe
  have : CompleteSpace pkg.decDom.X₁ := pkg.decDom.isTopCompl.isClosed.completeSpace_coe
  have : CompleteSpace pkg.decCodom.X₁ :=
    ContinuousLinearMap.completeSpace_of_isInvertible
      (ContinuousLinearMap.isInvertible_equiv (f := pkg.equiv.symm))
  set Φ := pkg.normalFormOpenPartialHomeomorph hT
  set y₀ : pkg.decCodom.X₁ × pkg.decDom.X₀ := (pkg.decCodom.proj (f a), 0)
  have hy₀ : y₀ ∈ Φ.target := pkg.normalFormOpenPartialHomeomorph_self_mem_target hT
  have hsymy₀ : Φ.symm y₀ = a := pkg.normalFormOpenPartialHomeomorph_symm_proj_self hT
  have hqC : ContDiffAt 𝕜 (k : ℕ∞ω) (pkg.obstructionMap hT) y₀ :=
    pkg.contDiffAt_obstructionMap_self hT hf
  have hsymC : ContDiffAt 𝕜 (k : ℕ∞ω) Φ.symm y₀ :=
    pkg.contDiffAt_normalFormOpenPartialHomeomorph_symm_self hT hf
  have h₄ : ∀ᶠ y in 𝓝 y₀, ∃ e : (pkg.decCodom.X₁ × pkg.decDom.X₀) ≃L[𝕜] E,
      (e : (pkg.decCodom.X₁ × pkg.decDom.X₀) →L[𝕜] E) = fderiv 𝕜 Φ.symm y := by
    have hcont : ContinuousAt (fderiv 𝕜 Φ.symm) y₀ := hsymC.continuousAt_fderiv hk0
    have hmem : Set.range ((↑) : ((pkg.decCodom.X₁ × pkg.decDom.X₀) ≃L[𝕜] E) →
        ((pkg.decCodom.X₁ × pkg.decDom.X₀) →L[𝕜] E)) ∈ 𝓝 (fderiv 𝕜 Φ.symm y₀) := by
      rw [(pkg.hasStrictFDerivAt_normalFormOpenPartialHomeomorph_symm_self hT).hasFDerivAt.fderiv]
      exact ContinuousLinearEquiv.nhds _
    exact hcont hmem
  have h₅ : ∀ᶠ y in 𝓝 y₀, ContDiffAt 𝕜 (k : ℕ∞ω) f (Φ.symm y) := by
    have hev := hf.eventually hkω
    rw [← hsymy₀] at hev
    exact hsymC.continuousAt hev
  filter_upwards [Φ.open_target.mem_nhds hy₀, hqC.eventually hkω, hsymC.eventually hkω, h₄, h₅]
    with y c₁ c₂ c₃ c₄ c₅ using ⟨c₁, c₂, c₃, c₄, c₅⟩

/-- The finite-dimensional obstruction slice through the base point inherits the `C^k`
regularity of the original map. This is the regularity input for finite-dimensional Sard. -/
theorem contDiffAt_obstructionSlice_self {f : E → F} {a : E} {n : ℕ∞ω}
    (hfd : HasStrictFDerivAt f T a) (hf : ContDiffAt 𝕜 n f a) :
    ContDiffAt 𝕜 n (pkg.obstructionSlice hfd (pkg.decCodom.proj (f a))) 0 := by
  rw [funext (pkg.obstructionSlice_apply hfd (pkg.decCodom.proj (f a)))]
  exact (pkg.contDiffAt_obstructionMap_self hfd hf).comp 0
    (contDiffAt_const.prodMk contDiffAt_id)

end Chart

end ContinuousLinearMap.FredholmPackage

end
