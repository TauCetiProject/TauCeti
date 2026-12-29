/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.Along
public import TauCeti.Topology.Algebra.Module.Alternating.Bidegree
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Calculus.FDeriv.Affine
import TauCeti.Analysis.Calculus.DifferentialForm.Wedge

/-!
# Superforms

A *superform* of bidegree `(p, q)` on an open subset `U` of a real vector space `E` is a smooth
section over `U` of `Λ^p E^* ⊗ Λ^q E^*`. In coordinates it is
`∑ α_IJ d'x_I ∧ d''x_J` with smooth coefficients `α_IJ`, for `I` of size `p` and `J` of size `q`.
Superforms are the differential forms of tropical geometry: they are defined on tropical varieties,
and pulled back along tropicalization maps they give the smooth forms on Berkovich spaces.

The exterior algebra on the symbols `d'xᵢ` and `d''xⱼ` is the algebra of alternating forms on
`E × E`, the first factor carrying the `d'xᵢ` and the second the `d''xⱼ`. So a superform of total
degree `n` is here a function `α : E → (E × E) [⋀^Fin n]→L[𝕜] F`, just as Mathlib represents a
differential form as a function `E → E [⋀^Fin n]→L[𝕜] F`, and its wedge products are the pointwise
ones, `ContinuousAlternatingMap.wedge` and `ContinuousAlternatingMap.pairedWedge`. The operators
`d'` and `d''` are the exterior derivatives along the two projections `E × E → E`
(`TauCeti.extDerivAlong`). Hence `d' ∘ d' = 0` and `d'' ∘ d'' = 0` are cases of
`TauCeti.extDerivAlong_extDerivAlong_self`, `d' ∘ d'' = -d'' ∘ d'` is a case of
`TauCeti.extDerivAlong_anticomm`, and `TauCeti.extDerivAlong_pairedWedge` is the Leibniz rule.

The coefficients are taken in a nontrivially normed field `𝕜`, and the values in a normed space `F`;
superforms in the literature have `𝕜 = F = ℝ`.

## Main definitions

* `TauCeti.extDerivFst`, `TauCeti.extDerivSnd`: the operators `d'` and `d''`.
* `TauCeti.IsSuperformOn`: a function is a superform of bidegree `(p, q)` on a set.
* `TauCeti.superformPullback`: the pullback of a superform along an affine map.

## Main results

* `TauCeti.IsSuperformOn.extDerivFst`, `TauCeti.IsSuperformOn.extDerivSnd`: `d'` has bidegree
  `(1, 0)` and `d''` has bidegree `(0, 1)`.
* `TauCeti.IsSuperformOn.pairedWedge`: bidegrees add under wedge products.
* `TauCeti.extDerivFst_superformPullback`, `TauCeti.extDerivSnd_superformPullback`: `d'` and `d''`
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

open ContinuousAlternatingMap Set
open scoped ContDiff Topology

namespace TauCeti

section Def

variable {𝕜 E E' F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n p q : ℕ} {α β : E → (E × E) [⋀^Fin n]→L[𝕜] F} {U : Set E} {x : E}

/-- The operator `d'` on superforms, `d'(f d'x_I ∧ d''x_J) = ∑ᵢ ∂ᵢf d'xᵢ ∧ d'x_I ∧ d''x_J`: the
exterior derivative along the first projection `E × E → E`. -/
abbrev extDerivFst (α : E → (E × E) [⋀^Fin n]→L[𝕜] F) :
    E → (E × E) [⋀^Fin (n + 1)]→L[𝕜] F :=
  extDerivAlong (.fst 𝕜 E E) α

/-- The operator `d''` on superforms, `d''(f d'x_I ∧ d''x_J) = ∑ᵢ ∂ᵢf d''xᵢ ∧ d'x_I ∧ d''x_J`: the
exterior derivative along the second projection `E × E → E`. -/
abbrev extDerivSnd (α : E → (E × E) [⋀^Fin n]→L[𝕜] F) :
    E → (E × E) [⋀^Fin (n + 1)]→L[𝕜] F :=
  extDerivAlong (.snd 𝕜 E E) α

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
    simp [T, extDerivAlong_constOfIsEmpty]
  let S : ((E × E) [⋀^Fin 1]→L[𝕜] F) →L[𝕜] E →L[𝕜] F :=
    (ContinuousLinearMap.compL 𝕜 E (E × E) F).flip (.inr 𝕜 E E) ∘L
      ((ofSubsingletonLIE (𝕜 := 𝕜) (E := E × E) (F := F) (0 : Fin 1)).symm.toContinuousLinearEquiv :
        ((E × E) [⋀^Fin 1]→L[𝕜] F) →L[𝕜] (E × E →L[𝕜] F))
  have hST (A : E →L[𝕜] F) : S (T A) = A := by
    ext
    simp [S, T]
  have hd : fderiv 𝕜 (T ∘ fderiv 𝕜 f) x = T ∘L fderiv 𝕜 (fderiv 𝕜 f) x := by
    by_cases hf : DifferentiableAt 𝕜 (fderiv 𝕜 f) x
    · exact (T.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
    · have hf' : ¬DifferentiableAt 𝕜 (T ∘ fderiv 𝕜 f) x := fun h ↦ hf <| by
        simpa [Function.comp_def, hST] using S.differentiableAt.comp x h
      rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hf',
        ContinuousLinearMap.comp_zero]
  rw [extDerivAlong_apply, hT, hd]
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

theorem add (hα : IsSuperformOn p q α U) (hβ : IsSuperformOn p q β U) :
    IsSuperformOn p q (fun x ↦ α x + β x) U :=
  ⟨hα.contDiffOn.add hβ.contDiffOn, fun x hx ↦
    Submodule.add_mem _ (hα.mem_bidegree x hx) (hβ.mem_bidegree x hx)⟩

/-- The product of a superform with a smooth function is a superform of the same bidegree. -/
theorem smul {f : E → 𝕜} (hf : ContDiffOn 𝕜 ∞ f U) (hα : IsSuperformOn p q α U) :
    IsSuperformOn p q (fun x ↦ f x • α x) U :=
  ⟨hf.smul hα.contDiffOn, fun x hx ↦ Submodule.smul_mem _ _ (hα.mem_bidegree x hx)⟩

end IsSuperformOn

/-- A smooth function is a superform of bidegree `(0, 0)`. -/
theorem isSuperformOn_constOfIsEmpty {f : E → F} (hf : ContDiffOn 𝕜 ∞ f U) :
    IsSuperformOn 0 0 (fun x ↦ constOfIsEmpty 𝕜 (E × E) (Fin 0) (f x)) U :=
  ⟨(constOfIsEmptyLIE 𝕜 (E × E) F (Fin 0)).contDiff.comp_contDiffOn hf,
    fun x _ ↦ mem_bidegree_iff.2 fun s v w h ↦ (h <| by simp [Finset.eq_empty_of_isEmpty]).elim⟩

/-- If the linear map `L` multiplies the values of `α` near `x` by `c`, and `P ∘ L = d • P`, then
`L` multiplies the exterior derivative of `α` along `P` at `x` by `d * c`. -/
private theorem extDerivAlong_compContinuousLinearMap_of_eventually {P : E × E →L[𝕜] E}
    {L : E × E →L[𝕜] E × E} {c d : 𝕜} (hα : DifferentiableAt 𝕜 α x)
    (hc : ∀ᶠ y in 𝓝 x, (α y).compContinuousLinearMap L = c • α y) (hL : P ∘L L = d • P) :
    (extDerivAlong P α x).compContinuousLinearMap L = (d * c) • extDerivAlong P α x := by
  have h := extDerivAlong_pullback (P' := d • P) (f := id) hα (hasFDerivAt_id x) (by simpa using hL)
  simp only [id_eq] at h
  rw [← h, Filter.EventuallyEq.extDerivAlong_eq _ hc, extDerivAlong_smul_left,
    extDerivAlong_fun_const_smul, smul_smul]

/-- **The operator `d'` maps superforms of bidegree `(p, q)` to superforms of bidegree
`(p + 1, q)`.** -/
theorem IsSuperformOn.extDerivFst (hα : IsSuperformOn p q α U) (hU : IsOpen U) :
    IsSuperformOn (p + 1) q (extDerivFst α) U := by
  refine ⟨fun x hx ↦ ((hα.contDiffOn.contDiffAt (hU.mem_nhds hx)).extDerivAlong _
    (by simp)).contDiffWithinAt, fun x hx ↦ mem_bidegree_iff_forall_smul.2 fun s t ↦ ?_⟩
  rw [extDerivAlong_compContinuousLinearMap_of_eventually (c := s ^ p * t ^ q) (d := s)
    ((hα.contDiffOn.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
    ((hU.eventually_mem hx).mono fun y hy ↦
      compContinuousLinearMap_smul_of_mem_bidegree (hα.mem_bidegree y hy) s t) (by ext <;> simp)]
  congr 1
  ring

/-- **The operator `d''` maps superforms of bidegree `(p, q)` to superforms of bidegree
`(p, q + 1)`.** -/
theorem IsSuperformOn.extDerivSnd (hα : IsSuperformOn p q α U) (hU : IsOpen U) :
    IsSuperformOn p (q + 1) (extDerivSnd α) U := by
  refine ⟨fun x hx ↦ ((hα.contDiffOn.contDiffAt (hU.mem_nhds hx)).extDerivAlong _
    (by simp)).contDiffWithinAt, fun x hx ↦ mem_bidegree_iff_forall_smul.2 fun s t ↦ ?_⟩
  rw [extDerivAlong_compContinuousLinearMap_of_eventually (c := s ^ p * t ^ q) (d := t)
    ((hα.contDiffOn.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
    ((hU.eventually_mem hx).mono fun y hy ↦
      compContinuousLinearMap_smul_of_mem_bidegree (hα.mem_bidegree y hy) s t) (by ext <;> simp)]
  congr 1
  ring

/-! ### Pullback along affine maps -/

/-- The pullback of a superform along an affine map `f : E' → E`: the linear part of `f` acts on
both sets of variables. -/
def superformPullback (f : E' →ᴬ[𝕜] E) (α : E → (E × E) [⋀^Fin n]→L[𝕜] F) (x : E') :
    (E' × E') [⋀^Fin n]→L[𝕜] F :=
  (α (f x)).compContinuousLinearMap (f.contLinear.prodMap f.contLinear)

theorem superformPullback_def (f : E' →ᴬ[𝕜] E) (α : E → (E × E) [⋀^Fin n]→L[𝕜] F) (x : E') :
    superformPullback f α x =
      (α (f x)).compContinuousLinearMap (f.contLinear.prodMap f.contLinear) :=
  (rfl)

@[simp]
theorem superformPullback_apply (f : E' →ᴬ[𝕜] E) (α : E → (E × E) [⋀^Fin n]→L[𝕜] F) (x : E')
    (v : Fin n → E' × E') :
    superformPullback f α x v = α (f x) fun i ↦ (f.contLinear (v i).1, f.contLinear (v i).2) := by
  simp [superformPullback, Function.comp_def, Prod.map]

/-- The operator `d'` commutes with pullbacks along affine maps. -/
theorem extDerivFst_superformPullback (f : E' →ᴬ[𝕜] E) {x : E'}
    (hα : DifferentiableAt 𝕜 α (f x)) :
    extDerivFst (superformPullback f α) x = superformPullback f (extDerivFst α) x :=
  extDerivAlong_pullback hα f.hasFDerivAt (by ext <;> simp)

/-- The operator `d''` commutes with pullbacks along affine maps. -/
theorem extDerivSnd_superformPullback (f : E' →ᴬ[𝕜] E) {x : E'}
    (hα : DifferentiableAt 𝕜 α (f x)) :
    extDerivSnd (superformPullback f α) x = superformPullback f (extDerivSnd α) x :=
  extDerivAlong_pullback hα f.hasFDerivAt (by ext <;> simp)

/-- The pullback of a superform along an affine map is a superform of the same bidegree. -/
theorem IsSuperformOn.superformPullback (hα : IsSuperformOn p q α U) (f : E' →ᴬ[𝕜] E) :
    IsSuperformOn p q (superformPullback f α) (f ⁻¹' U) :=
  ⟨(compContinuousLinearMapCLM (𝕜 := 𝕜) (F := F) (ι := Fin n)
      (f.contLinear.prodMap f.contLinear)).contDiff.comp_contDiffOn
      (hα.contDiffOn.comp f.contDiff.contDiffOn (mapsTo_preimage f U)),
    fun _ hx ↦ compContinuousLinearMap_prodMap_mem_bidegree (hα.mem_bidegree _ hx) _ _⟩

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
