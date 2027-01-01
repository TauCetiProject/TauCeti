/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.Along
public import TauCeti.Topology.Algebra.Module.Alternating.Bidegree
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import TauCeti.Analysis.Calculus.DifferentialForm.Wedge
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Topology.Algebra.ContinuousAffineMap

/-!
# Superforms

A *superform* of bidegree `(p, q)` on an open subset `U` of a finite-dimensional real vector space
`E` is a smooth section over `U` of `Λ^p E^* ⊗ Λ^q E^*`. In coordinates it is
`∑ α_IJ d'x_I ∧ d''x_J` with smooth real coefficients `α_IJ`, for `I` of size `p` and `J` of size
`q`. Superforms are the differential forms of tropical geometry: they are defined on tropical
varieties, and pulled back along tropicalization maps they give the smooth forms on Berkovich
spaces.

The exterior algebra on the symbols `d'xᵢ` and `d''xⱼ` is the algebra of alternating forms on
`E × E`, the first factor carrying the `d'xᵢ` and the second the `d''xⱼ`. So a superform of total
degree `n` is here a function `α : E → (E × E) [⋀^Fin n]→L[𝕜] F`, just as Mathlib represents a
differential form as a function `E → E [⋀^Fin n]→L[𝕜] F`. This definition makes sense for a normed
space `E` of any dimension over a nontrivially normed field `𝕜`, with values in a normed space `F`,
and the bidegree is defined by the vanishing of values (`ContinuousAlternatingMap.bidegree`); the
descriptions by tensor products and by coordinates above are for `𝕜 = F = ℝ` and `E` of finite
dimension, which is the case considered in the literature.

The operators `d'` and `d''` are the exterior derivatives along the two projections `E × E → E`
(`ContinuousLinearMap.extDerivAlong`). For superforms that are `C²` over `ℝ` or `ℂ`, or analytic
over another field, `d' ∘ d' = 0`, `d'' ∘ d'' = 0` and `d' ∘ d'' = -d'' ∘ d'`. At a point where a
superform has this regularity, these are cases of
`ContinuousLinearMap.extDerivAlong_extDerivAlong_self_apply` and
`ContinuousLinearMap.extDerivAlong_anticomm_apply`.

Wedge products are the pointwise ones, and are available for `𝕜 = ℝ`: the product
`ContinuousAlternatingMap.pairedWedge` of superforms with values in `F₁` and `F₂` along a continuous
bilinear pairing `F₁ × F₂ → F₃`, and its special case `ContinuousAlternatingMap.wedge` for
real-valued superforms. For differentiable superforms over `ℝ` the Leibniz rule is
`ContinuousLinearMap.extDerivAlong_pairedWedge`.

## Main definitions

* `TauCeti.extDerivFst`, `TauCeti.extDerivSnd`: the operators `d'` and `d''`.
* `TauCeti.IsSuperformOn`: a function is a superform of bidegree `(p, q)` on a set.
* `ContinuousAffineMap.superformPullback`: the pullback of a superform along an affine map.

## Main results

* `TauCeti.extDerivFst_extDerivFst`, `TauCeti.extDerivSnd_extDerivSnd`,
  `TauCeti.extDerivFst_extDerivSnd`: `d'` and `d''` square to zero and anticommute.
* `TauCeti.IsSuperformOn.extDerivFst`, `TauCeti.IsSuperformOn.extDerivSnd`: on open sets, `d'`
  has bidegree `(1, 0)` and `d''` has bidegree `(0, 1)`.
* `TauCeti.IsSuperformOn.pairedWedge`: bidegrees add under wedge products of superforms over `ℝ`.
* `ContinuousAffineMap.superformPullback_id`, `ContinuousAffineMap.superformPullback_comp`,
  `ContinuousAffineMap.superformPullback_pairedWedge`: pullbacks are functorial and compatible with
  wedge products.
* `ContinuousAffineMap.extDerivFst_superformPullback`,
  `ContinuousAffineMap.extDerivSnd_superformPullback`: `d'` and `d''` of differentiable superforms
  commute with pullbacks along affine maps.
* `TauCeti.extDerivFst_extDerivSnd_constOfIsEmpty_apply`: for a function `f`,
  `d'd''f = ∑ ∂ᵢ∂ⱼf d'xᵢ ∧ d''xⱼ`.

## References

* A. Lagerberg, *Super currents and tropical geometry*, Math. Z. 270 (2012), §1.
* W. Gubler, *Forms and currents on the analytification of an algebraic variety (after
  Chambert-Loir and Ducros)*, in: Nonarchimedean and Tropical Geometry, Springer, 2016, §2.
* A. Chambert-Loir, A. Ducros, *Formes différentielles réelles et courants sur les espaces de
  Berkovich*, arXiv:1204.6277, §1.
-/

public section

noncomputable section

open ContinuousAlternatingMap Set TauCeti
open scoped ContDiff Topology

namespace TauCeti

section Def

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n p q : ℕ} {α β : E → (E × E) [⋀^Fin n]→L[𝕜] F} {U : Set E} {x : E}

/-- The operator `d'` on superforms, `d'(f d'x_I ∧ d''x_J) = ∑ᵢ ∂ᵢf d'xᵢ ∧ d'x_I ∧ d''x_J`: the
exterior derivative along the first projection `E × E → E`. -/
abbrev extDerivFst (α : E → (E × E) [⋀^Fin n]→L[𝕜] F) :
    E → (E × E) [⋀^Fin (n + 1)]→L[𝕜] F :=
  (ContinuousLinearMap.fst 𝕜 E E).extDerivAlong α

/-- The operator `d''` on superforms, `d''(f d'x_I ∧ d''x_J) = ∑ᵢ ∂ᵢf d''xᵢ ∧ d'x_I ∧ d''x_J`: the
exterior derivative along the second projection `E × E → E`. -/
abbrev extDerivSnd (α : E → (E × E) [⋀^Fin n]→L[𝕜] F) :
    E → (E × E) [⋀^Fin (n + 1)]→L[𝕜] F :=
  (ContinuousLinearMap.snd 𝕜 E E).extDerivAlong α

/-- `d' ∘ d' = 0` on superforms that are `C²` over `ℝ` or `ℂ`, or analytic over another field. -/
theorem extDerivFst_extDerivFst {r : WithTop ℕ∞} (hα : ContDiff 𝕜 r α)
    (hr : minSmoothness 𝕜 2 ≤ r) : extDerivFst (extDerivFst α) = 0 :=
  ContinuousLinearMap.extDerivAlong_extDerivAlong_self _ hα hr

/-- `d'' ∘ d'' = 0` on superforms that are `C²` over `ℝ` or `ℂ`, or analytic over another field. -/
theorem extDerivSnd_extDerivSnd {r : WithTop ℕ∞} (hα : ContDiff 𝕜 r α)
    (hr : minSmoothness 𝕜 2 ≤ r) : extDerivSnd (extDerivSnd α) = 0 :=
  ContinuousLinearMap.extDerivAlong_extDerivAlong_self _ hα hr

/-- `d' ∘ d'' = -d'' ∘ d'` on superforms that are `C²` over `ℝ` or `ℂ`, or analytic over another
field. -/
theorem extDerivFst_extDerivSnd {r : WithTop ℕ∞} (hα : ContDiff 𝕜 r α)
    (hr : minSmoothness 𝕜 2 ≤ r) :
    extDerivFst (extDerivSnd α) = -extDerivSnd (extDerivFst α) :=
  ContinuousLinearMap.extDerivAlong_anticomm _ _ hα hr

/-- For a function `f`, the superform `d'd''f` is `∑ ∂ᵢ∂ⱼf d'xᵢ ∧ d''xⱼ`: on vectors `v` and `w` of
`E × E` it is `D²f(v₁, w₂) - D²f(w₁, v₂)`. -/
theorem extDerivFst_extDerivSnd_constOfIsEmpty_apply (f : E → F) (x : E) (v : Fin 2 → E × E) :
    extDerivFst (extDerivSnd fun y ↦ constOfIsEmpty 𝕜 (E × E) (Fin 0) (f y)) x v =
      fderiv 𝕜 (fderiv 𝕜 f) x (v 0).1 (v 1).2 - fderiv 𝕜 (fderiv 𝕜 f) x (v 1).1 (v 0).2 := by
  -- The one-form `d''f` is the image of the derivative of `f` under a continuous linear map `T`,
  -- and `S` is a left inverse of `T`.
  let T : (E →L[𝕜] F) →L[𝕜] (E × E) [⋀^Fin 1]→L[𝕜] F :=
    ((ofSubsingletonLIE (𝕜 := 𝕜) (E := E × E) (F := F) (0 : Fin 1)).toContinuousLinearEquiv :
      (E × E →L[𝕜] F) →L[𝕜] (E × E) [⋀^Fin 1]→L[𝕜] F) ∘L
      (ContinuousLinearMap.compL 𝕜 (E × E) E F).flip (.snd 𝕜 E E)
  have hT : (extDerivSnd fun y ↦ constOfIsEmpty 𝕜 (E × E) (Fin 0) (f y)) =
      T ∘ fderiv 𝕜 f := by
    funext y
    simp [T, ContinuousLinearMap.extDerivAlong_constOfIsEmpty]
  let S : ((E × E) [⋀^Fin 1]→L[𝕜] F) →L[𝕜] E →L[𝕜] F :=
    (ContinuousLinearMap.compL 𝕜 E (E × E) F).flip (.inr 𝕜 E E) ∘L
      ((ofSubsingletonLIE (𝕜 := 𝕜) (E := E × E) (F := F) (0 : Fin 1)).symm.toContinuousLinearEquiv :
        ((E × E) [⋀^Fin 1]→L[𝕜] F) →L[𝕜] (E × E →L[𝕜] F))
  have hST (A : E →L[𝕜] F) : S (T A) = A := by
    ext
    simp [S, T]
  rw [ContinuousLinearMap.extDerivAlong_apply, hT, T.fderiv_comp_left_of_leftInverse S hST]
  simp [T, Fin.sum_univ_two, Fin.removeNth, sub_eq_add_neg]

/-- A function `α` is a *superform of bidegree `(p, q)`* on a set `U`, usually open, if it is smooth
on `U` and its values at the points of `U` have bidegree `(p, q)`. -/
structure IsSuperformOn (p q : ℕ) (α : E → (E × E) [⋀^Fin n]→L[𝕜] F) (U : Set E) : Prop where
  /-- A superform is smooth. -/
  contDiffOn : ContDiffOn 𝕜 ∞ α U
  /-- The values of a superform of bidegree `(p, q)` have bidegree `(p, q)`. -/
  mem_bidegree : ∀ x ∈ U, α x ∈ bidegree 𝕜 E E F (Fin n) p q

namespace IsSuperformOn

theorem mono {V : Set E} (h : IsSuperformOn p q α U) (hV : V ⊆ U) : IsSuperformOn p q α V :=
  ⟨h.contDiffOn.mono hV, fun x hx ↦ h.mem_bidegree x (hV hx)⟩

/-- Being a superform on `U` depends only on the values on `U`. -/
theorem congr (hα : IsSuperformOn p q α U) (h : EqOn β α U) : IsSuperformOn p q β U :=
  ⟨hα.contDiffOn.congr h, fun x hx ↦ h hx ▸ hα.mem_bidegree x hx⟩

theorem zero : IsSuperformOn p q (0 : E → (E × E) [⋀^Fin n]→L[𝕜] F) U :=
  ⟨contDiffOn_const, fun _ _ ↦ Submodule.zero_mem _⟩

theorem add (hα : IsSuperformOn p q α U) (hβ : IsSuperformOn p q β U) :
    IsSuperformOn p q (fun x ↦ α x + β x) U :=
  ⟨hα.contDiffOn.add hβ.contDiffOn, fun x hx ↦
    Submodule.add_mem _ (hα.mem_bidegree x hx) (hβ.mem_bidegree x hx)⟩

theorem neg (hα : IsSuperformOn p q α U) : IsSuperformOn p q (fun x ↦ -α x) U :=
  ⟨hα.contDiffOn.neg, fun x hx ↦ Submodule.neg_mem _ (hα.mem_bidegree x hx)⟩

theorem sub (hα : IsSuperformOn p q α U) (hβ : IsSuperformOn p q β U) :
    IsSuperformOn p q (fun x ↦ α x - β x) U :=
  ⟨hα.contDiffOn.sub hβ.contDiffOn, fun x hx ↦
    Submodule.sub_mem _ (hα.mem_bidegree x hx) (hβ.mem_bidegree x hx)⟩

theorem sum {κ : Type*} {s : Finset κ} {α : κ → E → (E × E) [⋀^Fin n]→L[𝕜] F}
    (hα : ∀ i ∈ s, IsSuperformOn p q (α i) U) : IsSuperformOn p q (fun x ↦ ∑ i ∈ s, α i x) U :=
  ⟨.sum fun i hi ↦ (hα i hi).contDiffOn, fun x hx ↦
    Submodule.sum_mem _ fun i hi ↦ (hα i hi).mem_bidegree x hx⟩

/-- The product of a superform with a smooth function is a superform of the same bidegree. The
function may take values in any normed field `𝕜'` acting on the coefficients compatibly with
`𝕜`. -/
theorem smul {𝕜' : Type*} [NormedField 𝕜'] [NormedAlgebra 𝕜 𝕜'] [NormedSpace 𝕜' F]
    [IsScalarTower 𝕜 𝕜' F] {f : E → 𝕜'} (hα : IsSuperformOn p q α U) (hf : ContDiffOn 𝕜 ∞ f U) :
    IsSuperformOn p q (fun x ↦ f x • α x) U :=
  ⟨hf.smul hα.contDiffOn, fun x hx ↦ mem_bidegree_iff.2 fun s v w h ↦ by
    rw [smul_apply, mem_bidegree_iff.1 (hα.mem_bidegree x hx) s v w h, smul_zero]⟩

end IsSuperformOn

/-- A smooth function is a superform of bidegree `(0, 0)`. -/
theorem _root_.ContDiffOn.isSuperformOn_constOfIsEmpty {f : E → F} (hf : ContDiffOn 𝕜 ∞ f U) :
    IsSuperformOn 0 0 (fun x ↦ constOfIsEmpty 𝕜 (E × E) (Fin 0) (f x)) U :=
  ⟨(constOfIsEmptyLIE 𝕜 (E × E) F (Fin 0)).contDiff.comp_contDiffOn hf,
    fun x _ ↦ mem_bidegree_iff.2 fun s v w h ↦ (h <| by simp [Finset.eq_empty_of_isEmpty]).elim⟩

/-- Let `P` be a linear map `E × E → E` which is multiplied by `c s t` when the first factor is
scaled by `s` and the second by `t`. If the product of `c s t` with the weight `s ^ p * t ^ q` of
bidegree `(p, q)` is that of bidegree `(p', q')`, then on an open set the exterior derivative along
`P` maps superforms of bidegree `(p, q)` to superforms of bidegree `(p', q')`. -/
private theorem IsSuperformOn.extDerivAlong {P : E × E →L[𝕜] E} {c : 𝕜 → 𝕜 → 𝕜} {p' q' : ℕ}
    (hα : IsSuperformOn p q α U) (hU : IsOpen U)
    (hP : ∀ s t, P ∘L (s • ContinuousLinearMap.id 𝕜 E).prodMap (t • ContinuousLinearMap.id 𝕜 E) =
      c s t • P)
    (hc : ∀ s t, c s t * (s ^ p * t ^ q) = s ^ p' * t ^ q') :
    IsSuperformOn p' q' (P.extDerivAlong α) U := by
  have hd {x : E} (hx : x ∈ U) := hα.contDiffOn.contDiffAt (hU.mem_nhds hx)
  refine ⟨fun x hx ↦ ((hd hx).extDerivAlong P (by simp)).contDiffWithinAt,
    fun x hx ↦ mem_bidegree_iff_forall_smul.2 fun s t ↦ ?_⟩
  rw [ContinuousLinearMap.extDerivAlong_compContinuousLinearMap_eq_smul
    ((hU.eventually_mem hx).mono fun y hy ↦
      compContinuousLinearMap_smul_of_mem_bidegree (hα.mem_bidegree y hy) s t) (hP s t), hc]

/-- **On an open set, the operator `d'` maps superforms of bidegree `(p, q)` to superforms of
bidegree `(p + 1, q)`.** -/
theorem IsSuperformOn.extDerivFst (hα : IsSuperformOn p q α U) (hU : IsOpen U) :
    IsSuperformOn (p + 1) q (extDerivFst α) U :=
  hα.extDerivAlong (c := fun s _ ↦ s) hU (fun s t ↦ by ext <;> simp) fun s t ↦ by ring

/-- **On an open set, the operator `d''` maps superforms of bidegree `(p, q)` to superforms of
bidegree `(p, q + 1)`.** -/
theorem IsSuperformOn.extDerivSnd (hα : IsSuperformOn p q α U) (hU : IsOpen U) :
    IsSuperformOn p (q + 1) (extDerivSnd α) U :=
  hα.extDerivAlong (c := fun _ t ↦ t) hU (fun s t ↦ by ext <;> simp) fun s t ↦ by ring

end Def

/-- **Bidegrees of superforms add under wedge products.** -/
theorem IsSuperformOn.pairedWedge {E F₁ F₂ F₃ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] {k l p q p' q' : ℕ} {U : Set E}
    {α : E → (E × E) [⋀^Fin k]→L[ℝ] F₁} {β : E → (E × E) [⋀^Fin l]→L[ℝ] F₂}
    (hα : IsSuperformOn p q α U) (hβ : IsSuperformOn p' q' β U) (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) :
    IsSuperformOn (p + p') (q + q')
      (fun x ↦ ContinuousAlternatingMap.pairedWedge μ μ.continuous₂ (α x) (β x)) U :=
  ⟨contDiffOn_const.pairedWedge hα.contDiffOn hβ.contDiffOn, fun _ hx ↦
    pairedWedge_mem_bidegree μ μ.continuous₂ (hα.mem_bidegree _ hx) (hβ.mem_bidegree _ hx)⟩

end TauCeti

/-! ### Pullback along affine maps -/

namespace ContinuousAffineMap

section Pullback

variable {𝕜 E E' E'' F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : ℕ}

/-- The pullback of a superform along an affine map `f : E' → E`: the linear part of `f` acts on
both sets of variables. -/
def superformPullback (f : E' →ᴬ[𝕜] E) (α : E → (E × E) [⋀^Fin n]→L[𝕜] F) (x : E') :
    (E' × E') [⋀^Fin n]→L[𝕜] F :=
  (α (f x)).compContinuousLinearMap (f.contLinear.prodMap f.contLinear)

theorem superformPullback_def (f : E' →ᴬ[𝕜] E) (α : E → (E × E) [⋀^Fin n]→L[𝕜] F) (x : E') :
    f.superformPullback α x =
      (α (f x)).compContinuousLinearMap (f.contLinear.prodMap f.contLinear) :=
  (rfl)

@[simp]
theorem superformPullback_apply (f : E' →ᴬ[𝕜] E) (α : E → (E × E) [⋀^Fin n]→L[𝕜] F) (x : E')
    (v : Fin n → E' × E') :
    f.superformPullback α x v = α (f x) fun i ↦ (f.contLinear (v i).1, f.contLinear (v i).2) := by
  simp [superformPullback, Function.comp_def, Prod.map]

/-- The pullback along the identity is the identity. -/
@[simp]
theorem superformPullback_id (α : E → (E × E) [⋀^Fin n]→L[𝕜] F) :
    (ContinuousAffineMap.id 𝕜 E).superformPullback α = α := by
  ext x v
  simp

/-- The pullback along a composite is the composite of the pullbacks, in the opposite order. -/
theorem superformPullback_comp (f : E' →ᴬ[𝕜] E) (g : E'' →ᴬ[𝕜] E')
    (α : E → (E × E) [⋀^Fin n]→L[𝕜] F) :
    (f.comp g).superformPullback α = g.superformPullback (f.superformPullback α) := by
  ext x v
  simp

@[simp]
theorem superformPullback_zero (f : E' →ᴬ[𝕜] E) :
    f.superformPullback (0 : E → (E × E) [⋀^Fin n]→L[𝕜] F) = 0 := by
  ext x v
  simp

@[simp]
theorem superformPullback_add (f : E' →ᴬ[𝕜] E) (α β : E → (E × E) [⋀^Fin n]→L[𝕜] F) :
    f.superformPullback (α + β) = f.superformPullback α + f.superformPullback β := by
  ext x v
  simp

@[simp]
theorem superformPullback_neg (f : E' →ᴬ[𝕜] E) (α : E → (E × E) [⋀^Fin n]→L[𝕜] F) :
    f.superformPullback (-α) = -f.superformPullback α := by
  ext x v
  simp

@[simp]
theorem superformPullback_sub (f : E' →ᴬ[𝕜] E) (α β : E → (E × E) [⋀^Fin n]→L[𝕜] F) :
    f.superformPullback (α - β) = f.superformPullback α - f.superformPullback β := by
  ext x v
  simp

@[simp]
theorem superformPullback_const_smul {S : Type*} [Monoid S] [DistribMulAction S F]
    [SMulCommClass 𝕜 S F] [ContinuousConstSMul S F] (f : E' →ᴬ[𝕜] E) (c : S)
    (α : E → (E × E) [⋀^Fin n]→L[𝕜] F) :
    f.superformPullback (c • α) = c • f.superformPullback α := by
  ext x v
  simp

/-- The pullback of the product of a superform with a function `g` is the product of the pullback
with `g ∘ f`. -/
theorem superformPullback_fun_smul {S : Type*} [Monoid S] [DistribMulAction S F]
    [SMulCommClass 𝕜 S F] [ContinuousConstSMul S F] (f : E' →ᴬ[𝕜] E) (g : E → S)
    (α : E → (E × E) [⋀^Fin n]→L[𝕜] F) :
    f.superformPullback (fun y ↦ g y • α y) = fun x ↦ g (f x) • f.superformPullback α x := by
  ext x v
  simp

/-- The operator `d'` commutes with pullbacks along affine maps, for a superform differentiable at
the image point. -/
theorem extDerivFst_superformPullback (f : E' →ᴬ[𝕜] E) {α : E → (E × E) [⋀^Fin n]→L[𝕜] F} {x : E'}
    (hα : DifferentiableAt 𝕜 α (f x)) :
    extDerivFst (f.superformPullback α) x = f.superformPullback (extDerivFst α) x :=
  hα.extDerivAlong_pullback f.hasFDerivAt (by ext <;> simp)

/-- The operator `d''` commutes with pullbacks along affine maps, for a superform differentiable at
the image point. -/
theorem extDerivSnd_superformPullback (f : E' →ᴬ[𝕜] E) {α : E → (E × E) [⋀^Fin n]→L[𝕜] F} {x : E'}
    (hα : DifferentiableAt 𝕜 α (f x)) :
    extDerivSnd (f.superformPullback α) x = f.superformPullback (extDerivSnd α) x :=
  hα.extDerivAlong_pullback f.hasFDerivAt (by ext <;> simp)

/-- The pullback of a superform along an affine map is a superform of the same bidegree. -/
theorem _root_.TauCeti.IsSuperformOn.superformPullback {p q : ℕ}
    {α : E → (E × E) [⋀^Fin n]→L[𝕜] F} {U : Set E} (hα : IsSuperformOn p q α U)
    (f : E' →ᴬ[𝕜] E) : IsSuperformOn p q (f.superformPullback α) (f ⁻¹' U) :=
  ⟨(compContinuousLinearMapCLM (𝕜 := 𝕜) (F := F) (ι := Fin n)
      (f.contLinear.prodMap f.contLinear)).contDiff.comp_contDiffOn
      (hα.contDiffOn.comp f.contDiff.contDiffOn (mapsTo_preimage f U)),
    fun _ hx ↦ compContinuousLinearMap_prodMap_mem_bidegree (hα.mem_bidegree _ hx) _ _⟩

end Pullback

/-- The pullback along an affine map is compatible with wedge products. -/
theorem superformPullback_pairedWedge {E E' F₁ F₂ F₃ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃]
    [NormedSpace ℝ F₃] {k l : ℕ} (f : E' →ᴬ[ℝ] E) (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (α : E → (E × E) [⋀^Fin k]→L[ℝ] F₁) (β : E → (E × E) [⋀^Fin l]→L[ℝ] F₂) :
    f.superformPullback (fun y ↦ pairedWedge μ μ.continuous₂ (α y) (β y)) =
      fun x ↦ pairedWedge μ μ.continuous₂ (f.superformPullback α x) (f.superformPullback β x) := by
  funext x
  simp only [superformPullback_def, pairedWedge_compContinuousLinearMap]

end ContinuousAffineMap
