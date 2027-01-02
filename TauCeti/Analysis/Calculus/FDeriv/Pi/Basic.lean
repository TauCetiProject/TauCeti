/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Calculus.Deriv.Add
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.LinearAlgebra.Pi.Swap
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Pi.Basic
import TauCeti.Topology.Algebra.Module.Equiv.Pi

/-!
# Differentiability of the coordinate slices of a function on a product

A function `f` on a product `∀ i, E i` which is differentiable at `y` is differentiable in
each variable separately: the slice `x ↦ f (update y i x)` through `y` in the `i`-th coordinate is
differentiable at `y i`.

The product may be infinite and the factors any topological vector spaces.

Conversely, for a finite family of functions `φ i : 𝕜 → 𝕜`, the *separated sum*
`z ↦ ∑ i, φ i (z i)` on `ι → 𝕜` has derivative `∑ i, φ i' (y i) • dzᵢ` at `y`, so its critical
points are the points whose coordinates are critical points of the summands. The *separated
product* `z ↦ ∏ i, φ i (z i)`, such as a multivariable Hermite function, has partial derivative in
the `i`-th variable the separated product with the `i`-th factor replaced by its derivative.

A map `z ↦ (φ i (z i))ᵢ` which acts on each coordinate has derivative `v ↦ (φ i' (y i) (v i))ᵢ` at
`y`, which is invertible if every `φ i' (y i)` is.

## Main declarations

* `HasFDerivWithinAt.comp_update`, `DifferentiableWithinAt.comp_update`: the derivative of the slice
  of a function differentiable within a set, within any set of coordinates which `update y i` maps
  into it.
* `HasFDerivAt.comp_update`, `DifferentiableAt.comp_update`: the derivative of the slice of a
  function differentiable at a point.
* `HasDerivAt.hasFDerivAt_comp_eval`: the derivative of a function `z ↦ χ (z i)` of one coordinate.
* `TauCeti.hasFDerivAt_piMap`: the derivative of `Pi.map φ` is `ContinuousLinearMap.piMap` of those
  of the `φ i`.
* `TauCeti.isInvertible_fderiv_piMap`: the derivative of `Pi.map φ` is invertible if those of the
  `φ i` are.
* `TauCeti.hasFDerivAt_sum_comp_eval`, `TauCeti.fderiv_sum_comp_eval`: the derivative of a
  separated sum.
* `TauCeti.fderiv_sum_comp_eval_eventuallyEq`: the same formula for the derivative near a point at
  which the summands are continuously differentiable.
* `TauCeti.fderiv_sum_comp_eval_eq_zero_iff`: the critical points of a separated sum.
* `TauCeti.sum_smul_proj_apply`: the covector `∑ i, a i • dzᵢ` is `v ↦ a ⬝ᵥ v`.
* `TauCeti.sum_apply_single_smul_proj`: every covector `L` on `ι → 𝕜` is `∑ i, L eᵢ • dzᵢ`.
* `TauCeti.fderiv_sum_apply_single`: the partial derivatives of the coordinate sum are all `1`.
* `TauCeti.hasFDerivAt_prod_comp_eval`, `TauCeti.fderiv_prod_comp_eval_apply_single`: the derivative
  of a separated product `z ↦ ∏ i, φ i (z i)`, whose partial derivative in the `i`-th variable
  replaces the `i`-th factor by its derivative.
* `TauCeti.hasFDerivAt_const_mul_prod_const_sub`: the derivative of `z ↦ c * ∏ i, (a - z i)` at a
  point with no coordinate equal to `a`.
* `TauCeti.fderiv_prod_apply_single`: the partial derivatives of the coordinate product.
* `TauCeti.fderiv_apply_single_eq_of_comp_swap`: a function locally invariant under swapping two
  coordinates has equal partial derivatives in them at points where these coordinates agree.
* `TauCeti.fderiv_comp_perm_apply_single`, `TauCeti.prod_fderiv_comp_perm_apply_single`: the
  partial derivatives of a function locally invariant under a permutation of coordinates permute
  with the point, so their product is invariant.

The derivative of coordinate replacement is the identity derivative with one row replaced
(`HasFDerivAt.update_self`). Its scalar instance is adapted from
[KLS](https://github.com/human-ai-mathematics/kls-lean), commit
`65810c73f9dd7945fc646ab484cb19d673f5291d`,
`formalization/FunctionalInequalities/Analysis/Sard/CoordinateChange.lean`.
-/

public section

open Filter Function Topology ContinuousLinearMap

namespace TauCeti

section Update

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [DecidableEq ι] {E : ι → Type*}
  [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, TopologicalSpace (E i)]
  {F : Type*} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  {f : (∀ i, E i) → F} {y : ∀ i, E i}

/-- **The derivative of a slice.** If `f` has derivative `f'` within `s` at `y`, then the slice
`x ↦ f (update y i x)` has derivative `v ↦ f' (Pi.single i v)` at `y i` within any set `t` that
`update y i` maps into `s`. -/
theorem _root_.HasFDerivWithinAt.comp_update {f' : (∀ i, E i) →L[𝕜] F} {s : Set (∀ i, E i)}
    (h : HasFDerivWithinAt f f' s y) (i : ι) {t : Set (E i)}
    (hst : Set.MapsTo (update y i) t s) :
    HasFDerivWithinAt (fun x ↦ f (update y i x)) (f' ∘L ContinuousLinearMap.single 𝕜 E i) t
      (y i) := by
  have hsub (x : E i) : update y i x - y = ContinuousLinearMap.single 𝕜 E i (x - y i) := by
    rw [ContinuousLinearMap.single_apply, Pi.update_eq_sub_add_single i y x, Pi.single_sub]
    abel
  have hlim : Tendsto (update y i) (𝓝[t] (y i)) (𝓝[s] y) := by
    simpa only [update_eq_self] using
      (continuous_const.update i continuous_id :
        Continuous (update y i)).continuousWithinAt (x := y i)
        |>.tendsto_nhdsWithin hst
  rw [hasFDerivWithinAt_iff_isLittleOTVS]
  refine (((h.isLittleOTVS.comp_tendsto hlim).congr_left fun x ↦ ?_).congr_right hsub)
    |>.trans_isBigOTVS (ContinuousLinearMap.single 𝕜 E i).isBigOTVS_comp
  rw [Function.comp_apply, hsub, update_eq_self, ContinuousLinearMap.comp_apply]

/-- **The derivative of a slice at a point.** If `f` has derivative `f'` at `y`, then the slice
`x ↦ f (update y i x)` has derivative `v ↦ f' (Pi.single i v)` at `y i`. -/
theorem _root_.HasFDerivAt.comp_update {f' : (∀ i, E i) →L[𝕜] F} (h : HasFDerivAt f f' y) (i : ι) :
    HasFDerivAt (fun x ↦ f (update y i x)) (f' ∘L ContinuousLinearMap.single 𝕜 E i) (y i) := by
  simpa only [hasFDerivWithinAt_univ] using
    h.hasFDerivWithinAt.comp_update i (Set.mapsTo_univ _ Set.univ)

/-- A function differentiable within `s` at `y` is differentiable in its `i`-th variable: the slice
`x ↦ f (update y i x)` is differentiable at `y i` within any set `t` that `update y i` maps into
`s`. -/
theorem _root_.DifferentiableWithinAt.comp_update {s : Set (∀ i, E i)}
    (h : DifferentiableWithinAt 𝕜 f s y) (i : ι) {t : Set (E i)}
    (hst : Set.MapsTo (update y i) t s) :
    DifferentiableWithinAt 𝕜 (fun x => f (update y i x)) t (y i) :=
  (h.hasFDerivWithinAt.comp_update i hst).differentiableWithinAt

/-- A function differentiable at `y` is differentiable in its `i`-th variable: the slice
`x ↦ f (update y i x)` is differentiable at `y i`. -/
theorem _root_.DifferentiableAt.comp_update (h : DifferentiableAt 𝕜 f y) (i : ι) :
    DifferentiableAt 𝕜 (fun x => f (update y i x)) (y i) :=
  (h.hasFDerivAt.comp_update i).differentiableAt

end Update

section PiMap

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [Finite ι]
  {E F : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)] {φ : ∀ i, E i → F i}
  {x : ∀ i, E i}

/-- **Maps acting on each coordinate.** If every `φ i` has derivative `φ' i` at `x i`, then the map
`y ↦ (φ i (y i))ᵢ` has derivative `v ↦ (φ' i (v i))ᵢ` at `x`. -/
theorem hasFDerivAt_piMap {φ' : ∀ i, E i →L[𝕜] F i} (hφ : ∀ i, HasFDerivAt (φ i) (φ' i) (x i)) :
    HasFDerivAt (Pi.map φ) (ContinuousLinearMap.piMap φ') x := by
  have := Fintype.ofFinite ι
  exact hasFDerivAt_pi'' fun i => (hφ i).comp x (hasFDerivAt_apply i x)

/-- If every `φ i` has an invertible derivative at `x i`, then the map `y ↦ (φ i (y i))ᵢ` has an
invertible derivative at `x`. -/
theorem isInvertible_fderiv_piMap (hφ : ∀ i, (fderiv 𝕜 (φ i) (x i)).IsInvertible) :
    (fderiv 𝕜 (Pi.map φ) x).IsInvertible := by
  rw [(hasFDerivAt_piMap fun i =>
    (differentiableAt_of_isInvertible_fderiv (hφ i)).hasFDerivAt).fderiv]
  choose A hA using hφ
  exact ⟨.piCongrRight A, by ext v i; simp [← hA]⟩

end PiMap

section SumCompEval

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] {φ : ι → 𝕜 → 𝕜} {y : ι → 𝕜}

/-- **A coordinate covector.** The covector `∑ⱼ aⱼ dzⱼ` on `ι → 𝕜` is `v ↦ a ⬝ v`. -/
theorem sum_smul_proj_apply (a v : ι → 𝕜) :
    (∑ j, a j • (proj j : (ι → 𝕜) →L[𝕜] 𝕜)) v = a ⬝ᵥ v := by
  simp [dotProduct]

/-- **Covectors in coordinates.** Every continuous linear functional `L` on `ι → 𝕜` is the
coordinate covector `∑ⱼ L(eⱼ) dzⱼ`. -/
theorem sum_apply_single_smul_proj [DecidableEq ι] (L : (ι → 𝕜) →L[𝕜] 𝕜) :
    ∑ j, L (Pi.single j 1) • (proj j : (ι → 𝕜) →L[𝕜] 𝕜) = L := by
  ext v
  rw [sum_smul_proj_apply, dotProduct, congrFun L.coe_eq_sum_mul_apply_single v]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

omit [Fintype ι] in
/-- **A function of one coordinate.** The derivative of `z ↦ χ (z i)` at `y` is `χ' (y i) • dzᵢ`. -/
theorem _root_.HasDerivAt.hasFDerivAt_comp_eval {χ : 𝕜 → 𝕜} {χ' : 𝕜} {i : ι}
    (hχ : HasDerivAt χ χ' (y i)) :
    HasFDerivAt (fun z : ι → 𝕜 ↦ χ (z i)) (χ' • (proj i : (ι → 𝕜) →L[𝕜] 𝕜)) y :=
  (hχ.hasFDerivAt.comp y (hasFDerivAt_apply i y)).congr_fderiv (by ext v; simp [mul_comm])

/-- The derivative of the separated sum `z ↦ ∑ i, φ i (z i)` at `y` is `∑ i, φ i' (y i) • dzᵢ`. -/
theorem hasFDerivAt_sum_comp_eval {φ' : ι → 𝕜} (hφ : ∀ i, HasDerivAt (φ i) (φ' i) (y i)) :
    HasFDerivAt (fun z : ι → 𝕜 ↦ ∑ i, φ i (z i)) (∑ i, φ' i • (proj i : (ι → 𝕜) →L[𝕜] 𝕜)) y :=
  HasFDerivAt.fun_sum fun i _ ↦ (hφ i).hasFDerivAt_comp_eval

/-- The derivative of a separated sum of differentiable functions. -/
theorem fderiv_sum_comp_eval (hφ : ∀ i, DifferentiableAt 𝕜 (φ i) (y i)) :
    fderiv 𝕜 (fun z : ι → 𝕜 ↦ ∑ i, φ i (z i)) y =
      ∑ i, deriv (φ i) (y i) • (proj i : (ι → 𝕜) →L[𝕜] 𝕜) :=
  (hasFDerivAt_sum_comp_eval fun i ↦ (hφ i).hasDerivAt).fderiv

/-- **Critical points of a separated sum.** For differentiable summands, `y` is a critical point
of `z ↦ ∑ i, φ i (z i)` exactly when every `y i` is a critical point of `φ i`. -/
theorem fderiv_sum_comp_eval_eq_zero_iff (hφ : ∀ i, DifferentiableAt 𝕜 (φ i) (y i)) :
    fderiv 𝕜 (fun z : ι → 𝕜 ↦ ∑ i, φ i (z i)) y = 0 ↔ ∀ i, deriv (φ i) (y i) = 0 := by
  classical
  rw [fderiv_sum_comp_eval hφ]
  refine ⟨fun h i ↦ ?_, fun h ↦ by ext; simp [h]⟩
  simpa [Pi.single_apply] using DFunLike.congr_fun h (Pi.single i 1)

/-- Near a point at which every summand is continuously differentiable, the derivative of a
separated sum is given by the formula of `TauCeti.fderiv_sum_comp_eval`. -/
theorem fderiv_sum_comp_eval_eventuallyEq (hφ : ∀ i, ContDiffAt 𝕜 1 (φ i) (y i)) :
    fderiv 𝕜 (fun z : ι → 𝕜 ↦ ∑ i, φ i (z i)) =ᶠ[𝓝 y]
      fun z ↦ ∑ i, deriv (φ i) (z i) • (proj i : (ι → 𝕜) →L[𝕜] 𝕜) := by
  have hdiff : ∀ i, ∀ᶠ z : ι → 𝕜 in 𝓝 y, DifferentiableAt 𝕜 (φ i) (z i) := fun i ↦
    (continuous_apply i).continuousAt.eventually
      (((hφ i).eventually (by simp)).mono fun t ht ↦ ht.differentiableAt (by simp))
  filter_upwards [eventually_all.2 hdiff] with z hz
  exact fderiv_sum_comp_eval hz

/-- Every partial derivative of the coordinate sum `z ↦ ∑ i, z i` is `1`. -/
@[simp]
theorem fderiv_sum_apply_single [DecidableEq ι] (j : ι) :
    fderiv 𝕜 (fun z : ι → 𝕜 ↦ ∑ i, z i) y (Pi.single j 1) = 1 := by
  rw [(HasFDerivAt.fun_sum fun i _ ↦ hasFDerivAt_apply i y).fderiv]
  simp [Pi.single_apply]

end SumCompEval

section ProdCompEval

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] [DecidableEq ι] {φ : ι → 𝕜 → 𝕜}
  {y : ι → 𝕜}

/-- The derivative of the separated product `z ↦ ∏ i, φ i (z i)` at `y` is
`∑ i, (∏ j ≠ i, φ j (y j)) • φ i' (y i) • dzᵢ`. -/
theorem hasFDerivAt_prod_comp_eval {φ' : ι → 𝕜} (hφ : ∀ i, HasDerivAt (φ i) (φ' i) (y i)) :
    HasFDerivAt (fun z : ι → 𝕜 ↦ ∏ i, φ i (z i))
      (∑ i, (∏ j ∈ Finset.univ.erase i, φ j (y j)) • φ' i • (proj i : (ι → 𝕜) →L[𝕜] 𝕜)) y :=
  HasFDerivAt.finsetProd fun i _ ↦ (hφ i).hasFDerivAt_comp_eval

omit [DecidableEq ι] in
/-- The derivative of `z ↦ c * ∏ i, (a - z i)`, a multiple of the value at `a` of the monic
polynomial with the roots `z i`, at a point `y` with no coordinate equal to `a`. It is
`-(c * ∏ j, (a - y j)) * ∑ i, (a - y i)⁻¹ • dzᵢ`. -/
theorem hasFDerivAt_const_mul_prod_const_sub (c : 𝕜) {a : 𝕜} (h : ∀ i, y i ≠ a) :
    HasFDerivAt (fun z : ι → 𝕜 ↦ c * ∏ i, (a - z i))
      (∑ i, (-(c * ∏ j, (a - y j)) * (a - y i)⁻¹) • (proj i : (ι → 𝕜) →L[𝕜] 𝕜)) y := by
  classical
  refine ((hasFDerivAt_prod_comp_eval fun i ↦ (hasDerivAt_id' (y i)).const_sub a).const_mul
    c).congr_fderiv ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : a - y i ≠ 0 := sub_ne_zero.2 (h i).symm
  rw [smul_smul, smul_smul, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1
  field_simp

/-- **The partial derivative of a separated product.** Differentiating `z ↦ ∏ j, φ j (z j)` in the
`i`-th variable replaces the factor `φ i` by its derivative. -/
theorem fderiv_prod_comp_eval_apply_single (hφ : ∀ i, DifferentiableAt 𝕜 (φ i) (y i)) (i : ι) :
    fderiv 𝕜 (fun z : ι → 𝕜 ↦ ∏ j, φ j (z j)) y (Pi.single i 1) =
      ∏ j, update φ i (deriv (φ i)) j (y j) := by
  rw [(hasFDerivAt_prod_comp_eval fun j ↦ (hφ j).hasDerivAt).fderiv,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [sum_apply, smul_apply, proj_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, update_self]
  rw [mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by rw [update_of_ne (Finset.ne_of_mem_erase hj)]

/-- The partial derivative of the coordinate product `z ↦ ∏ i, z i` in the `j`-th variable is the
product `∏ i ≠ j, y i` of the other coordinates. -/
theorem fderiv_prod_apply_single (j : ι) :
    fderiv 𝕜 (fun z : ι → 𝕜 ↦ ∏ i, z i) y (Pi.single j 1) = ∏ i ∈ Finset.univ.erase j, y i := by
  have := fderiv_prod_comp_eval_apply_single (φ := fun _ ↦ id) (y := y)
    (fun _ ↦ differentiableAt_id) j
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), update_self, deriv_id,
    one_mul] at this
  refine this.trans (Finset.prod_congr rfl fun i hi ↦ ?_)
  rw [update_of_ne (Finset.ne_of_mem_erase hi), id]

end ProdCompEval

section Swap

variable {𝕜 ι E F : Type*} [NontriviallyNormedField 𝕜] [DecidableEq ι]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousAdd F] [ContinuousSMul 𝕜 F]
  [T2Space F]

/-- **Partial derivatives of a function locally invariant under a permutation of coordinates.**
If `f (ν ∘ σ) = f ν` for all `ν` near `μ`, then the partial derivative of `f` at `μ ∘ σ` in the
`j`-th coordinate is its partial derivative at `μ` in the `σ j`-th coordinate. Precomposition with
`σ` is a continuous linear automorphism, so no differentiability is assumed. -/
theorem fderiv_comp_perm_apply_single {f : (ι → E) → F} {σ : Equiv.Perm ι} {μ : ι → E}
    (hf : (fun ν ↦ f (ν ∘ σ)) =ᶠ[𝓝 μ] f) (j : ι) (c : E) :
    fderiv 𝕜 f (μ ∘ σ) (Pi.single j c) = fderiv 𝕜 f μ (Pi.single (σ j) c) := by
  -- Precomposition with `σ` as a continuous linear automorphism.
  set L : (ι → E) ≃L[𝕜] (ι → E) := (ContinuousLinearEquiv.piCongrLeft 𝕜 (fun _ ↦ E) σ).symm
  have hL (v : ι → E) : L v = v ∘ σ :=
    funext (ContinuousLinearEquiv.piCongrLeft_symm_apply 𝕜 (fun _ ↦ E) σ v)
  -- A topological vector space is a topological additive group: negation is scaling by `-1`.
  have : IsTopologicalAddGroup E := { toContinuousNeg := .of_continuousConstSMul 𝕜 E }
  have : IsTopologicalAddGroup F := { toContinuousNeg := .of_continuousConstSMul 𝕜 F }
  have h := (L : (ι → E) →L[𝕜] ι → E).fderiv_comp_right_of_rightInverse
    (L.symm : (ι → E) →L[𝕜] ι → E)
    (fun v ↦ by simp only [ContinuousLinearEquiv.coe_coe, L.apply_symm_apply]) f μ
  have hcomp : f ∘ (L : (ι → E) →L[𝕜] ι → E) = fun ν ↦ f (ν ∘ σ) :=
    funext fun v ↦ by rw [Function.comp_apply, ContinuousLinearEquiv.coe_coe, hL]
  rw [hcomp, hf.fderiv_eq, ContinuousLinearEquiv.coe_coe, hL] at h
  rw [h, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hL]
  rw [Pi.single_comp_equiv, Equiv.symm_apply_apply]

/-- **Partial derivatives of a function invariant under a transposition of coordinates.** If `f`
is invariant near `μ` under swapping the `i`-th and `j`-th coordinates and `μ i = μ j`, then the
partial derivatives of `f` at `μ` in the `i`-th and `j`-th coordinates agree. Where `f` is not
differentiable both sides vanish, so no differentiability is assumed. -/
theorem fderiv_apply_single_eq_of_comp_swap {f : (ι → E) → F} {i j : ι} {μ : ι → E}
    (hf : (fun ν ↦ f (ν ∘ Equiv.swap i j)) =ᶠ[𝓝 μ] f) (hμ : μ i = μ j) (c : E) :
    fderiv 𝕜 f μ (Pi.single i c) = fderiv 𝕜 f μ (Pi.single j c) := by
  have h := fderiv_comp_perm_apply_single (𝕜 := 𝕜) (σ := Equiv.swap i j) hf i c
  rwa [comp_swap_eq_self_iff.mpr hμ, Equiv.swap_apply_left] at h

/-- The product of the partial derivatives of a function locally invariant under a permutation `σ`
of coordinates near `μ` is the same at `μ ∘ σ` as at `μ`. -/
theorem prod_fderiv_comp_perm_apply_single [Fintype ι] [CommMonoid F] {f : (ι → E) → F}
    {σ : Equiv.Perm ι} {μ : ι → E} (hf : (fun ν ↦ f (ν ∘ σ)) =ᶠ[𝓝 μ] f) (c : E) :
    ∏ j, fderiv 𝕜 f (μ ∘ σ) (Pi.single j c) = ∏ j, fderiv 𝕜 f μ (Pi.single j c) := by
  simp_rw [fderiv_comp_perm_apply_single hf]
  exact Equiv.prod_comp σ fun j ↦ fderiv 𝕜 f μ (Pi.single j c)

end Swap

end TauCeti

/-- The derivative of a map that replaces one coordinate of its argument by a scalar or
coordinate-valued function is obtained by replacing that row of the identity derivative. -/
theorem HasFDerivAt.update_self {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {ι : Type*} [DecidableEq ι] {E : ι → Type*} [∀ j, AddCommGroup (E j)] [∀ j, Module 𝕜 (E j)]
    [∀ j, TopologicalSpace (E j)]
    (i : ι) {w : (∀ j, E j) → E i} {w' : (∀ j, E j) →L[𝕜] E i} {x : ∀ j, E j}
    (hw : HasFDerivAt w w' x) :
    HasFDerivAt (fun x ↦ Function.update x i (w x))
      (ContinuousLinearMap.pi (Function.update (fun j ↦
        (ContinuousLinearMap.proj j : (∀ k, E k) →L[𝕜] E j)) i w')) x := by
  rw [hasFDerivAt_iff_isLittleOTVS]
  refine ((ContinuousLinearMap.single 𝕜 E i).isBigOTVS_comp.trans_isLittleOTVS
    hw.isLittleOTVS).congr_left fun x' ↦ ?_
  funext j
  rcases eq_or_ne j i with rfl | hj
  · simp
  · simp [hj]
