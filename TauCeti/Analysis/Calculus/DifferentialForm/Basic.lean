/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic

import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Normed.Module.Alternating.Uncurry.Fin

/-!
# Locality and linear pullback of the exterior derivative

The exterior derivative `extDerivWithin ω s x` of a differential form on a normed space is the
alternatization of `fderivWithin 𝕜 ω s x`, so, like the derivative, it only sees the set `s`
near `x`. These are the exterior-derivative versions of `fderivWithin_congr_set'` and
`fderivWithin_congr_set`; they are what makes the exterior derivative of forms on manifolds,
computed in charts, insensitive to the set away from the base point.

`ContinuousLinearMap.extDerivWithin_pullback` also proves naturality under a fixed linear map
using only within-set differentiability, with no second derivative or interior-density hypothesis.
Its global form `ContinuousLinearMap.extDeriv_pullback` holds at each point where the form is
differentiable, so pullback along a continuous linear map preserves closedness
(`ContinuousLinearMap.extDeriv_pullback_eq_zero`), and it preserves regularity on the preimage of
the domain (`TauCeti.contDiffOn_pullback_continuousLinearMap`) and at a point
(`TauCeti.contDiffAt_pullback_continuousLinearMap`,
`TauCeti.differentiableAt_pullback_continuousLinearMap`).
`ContinuousLinearMap.extDerivWithin_compContinuousAlternatingMap` is the corresponding naturality
in the coefficient space, and `TauCeti.extDerivWithin_smul_field` extends `extDerivWithin_smul` to
scalars, such as `ℂ`, that act on the coefficients but not on the domain, and
`TauCeti.extDerivWithin_function_smul` is the Leibniz rule for multiplication by a scalar
function, again with values in any normed field acting on the coefficients;
`TauCeti.extDeriv_smul_const` is its case of a constant form.
`DifferentiableAt.extDerivWithin` is the exterior-derivative version of
`DifferentiableAt.fderivWithin`, and `TauCeti.tsupport_extDeriv_subset` and
`HasCompactSupport.extDeriv` are the versions of `tsupport_fderiv_subset` and
`HasCompactSupport.fderiv`. `TauCeti.extDerivWithin_of_isOpen` is the version of
`fderivWithin_of_isOpen`. `TauCeti.extDeriv_comp_add_smul` says that precomposing the
coefficients with an affine dilation `z ↦ x₀ + c • z` multiplies the exterior derivative by `c`,
so blowing a form up to `z ↦ c • ω (x₀ + c • z)` multiplies the norm of its exterior derivative
by `‖c‖²` (`TauCeti.norm_extDeriv_comp_add_smul`).
`TauCeti.extDeriv_apply_pair`, `TauCeti.extDeriv_ofSubsingletonLIE_apply_pair`, and
`TauCeti.extDeriv_apply_triple` evaluate the exterior derivative of a one-form, a covector field,
and a two-form in terms of the derivative of the form, and
`TauCeti.extDeriv_apply_pair_eq_sum` writes the exterior derivative of a
one-form `∑ᵢ ωᵢ dxᵢ` on `ι → 𝕜` as `∑ᵢ dωᵢ ∧ dxᵢ`. By
`TauCeti.fderiv_fderiv_apply_sub_add_eq_zero`, the second derivative of a two-form that is closed
near a point satisfies the closedness relation in each direction.
-/

public section

open Filter Set
open scoped Topology

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : ℕ} {ω : E → E [⋀^Fin n]→L[𝕜] F} {s t : Set E} {x : E}

/-- The alternatization of a continuous linear map into one-forms, on an ordered pair:
`alternatizeUncurryFin f (v, w) = f v (w) - f w (v)`. -/
theorem ContinuousAlternatingMap.alternatizeUncurryFin_apply_pair
    (f : E →L[𝕜] E [⋀^Fin 1]→L[𝕜] F) (v w : E) :
    alternatizeUncurryFin f ![v, w] = f v (fun _ ↦ w) - f w (fun _ ↦ v) := by
  have h₀ : (0 : Fin 2).removeNth ![v, w] = (fun _ : Fin 1 ↦ w) := by
    funext i; fin_cases i; rfl
  have h₁ : (1 : Fin 2).removeNth ![v, w] = (fun _ : Fin 1 ↦ v) := by
    funext i; fin_cases i; rfl
  simp [alternatizeUncurryFin_apply, h₀, h₁, sub_eq_add_neg]

namespace TauCeti

/-- The exterior derivative of a form vanishes at a point where the form is not differentiable,
because `fderiv` takes the junk value `0` there. -/
theorem extDeriv_zero_of_not_differentiableAt (h : ¬ DifferentiableAt 𝕜 ω x) :
    extDeriv ω x = 0 := by
  rw [extDeriv, fderiv_zero_of_not_differentiableAt h,
    ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_zero]

/-- The exterior derivative of a form vanishes at a point where the derivative of the form does. -/
theorem extDeriv_eq_zero_of_fderiv_eq_zero (h : fderiv 𝕜 ω x = 0) : extDeriv ω x = 0 := by
  rw [extDeriv, h, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_zero]

/-- **The exterior derivative under an affine dilation of the domain.** Precomposing the
coefficients of a form with `z ↦ x₀ + c • z` multiplies its exterior derivative by `c`. No
differentiability is needed: both sides use the junk value `0` of `fderiv` at the same points. -/
theorem extDeriv_comp_add_smul (x₀ : E) (c : 𝕜) (ω : E → E [⋀^Fin n]→L[𝕜] F) (y : E) :
    extDeriv (fun z ↦ ω (x₀ + c • z)) y = c • extDeriv ω (x₀ + c • y) := by
  rw [extDeriv, fderiv_comp_add_smul, ContinuousAlternatingMap.alternatizeUncurryFin_smul,
    extDeriv]

/-- **The size of the exterior derivative of a blown-up form.** Blowing a form `ω` up about `x₀`
by `c`, which turns it into `z ↦ c • ω (x₀ + c • z)`, multiplies the norm of its exterior
derivative by `‖c‖²`; for a connection form this is the scaling of its curvature. -/
theorem norm_extDeriv_comp_add_smul (x₀ : E) (c : 𝕜) (ω : E → E [⋀^Fin n]→L[𝕜] F) (y : E) :
    ‖extDeriv (fun z ↦ c • ω (x₀ + c • z)) y‖ = ‖c‖ ^ 2 * ‖extDeriv ω (x₀ + c • y)‖ := by
  rw [← Pi.smul_def, extDeriv_fun_smul, extDeriv_comp_add_smul, smul_smul, ← sq, norm_smul,
    norm_pow]

/-- The exterior derivative of a one-form on an ordered pair is the alternating part of its
Fréchet derivative. This formula also respects the derivative's junk-value convention. -/
theorem extDeriv_apply_pair {ω : E → E [⋀^Fin 1]→L[𝕜] F} (x v w : E) :
    extDeriv ω x ![v, w] = (fderiv 𝕜 ω x v) (fun _ ↦ w) -
      (fderiv 𝕜 ω x w) (fun _ ↦ v) := by
  rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply_pair]

/-- The exterior derivative of a two-form on three vectors:
`dω(u, v, w) = ∂_u ω(v, w) - ∂_v ω(u, w) + ∂_w ω(u, v)`. This formula also respects the
derivative's junk-value convention. -/
theorem extDeriv_apply_triple {ω : E → E [⋀^Fin 2]→L[𝕜] F} (x u v w : E) :
    extDeriv ω x ![u, v, w] = fderiv 𝕜 ω x u ![v, w] - fderiv 𝕜 ω x v ![u, w] +
      fderiv 𝕜 ω x w ![u, v] := by
  have h₀ : (0 : Fin 3).removeNth ![u, v, w] = ![v, w] := by funext i; fin_cases i <;> rfl
  have h₁ : (1 : Fin 3).removeNth ![u, v, w] = ![u, w] := by funext i; fin_cases i <;> rfl
  have h₂ : (2 : Fin 3).removeNth ![u, v, w] = ![u, v] := by funext i; fin_cases i <;> rfl
  simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_three, h₀,
    h₁, h₂, sub_eq_add_neg]

/-- The exterior derivative of a zero-form on a single vector is its Fréchet derivative in that
direction. This formula also respects the derivative's junk-value convention. -/
theorem extDeriv_apply_fin_one {ω : E → E [⋀^Fin 0]→L[𝕜] F} (x v : E) :
    extDeriv ω x ![v] = fderiv 𝕜 ω x v ![] := by
  simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    Subsingleton.elim (Fin.removeNth 0 ![v]) ![]]

/-- The exterior derivative of a one-form differentiable at `x`, on an ordered pair, in terms of
the derivatives of its coefficient functions `ω(w)` and `ω(v)`. This is the two-vector case of
`extDeriv_apply`; it is the curl identity that turns the divergence theorem into Stokes' formula
on a rectangle. -/
theorem extDeriv_apply_pair_of_differentiableAt {ω : E → E [⋀^Fin 1]→L[𝕜] F}
    (hω : DifferentiableAt 𝕜 ω x) (v w : E) :
    extDeriv ω x ![v, w] = fderiv 𝕜 (fun y ↦ ω y (fun _ ↦ w)) x v -
      fderiv 𝕜 (fun y ↦ ω y (fun _ ↦ v)) x w := by
  simp [extDeriv_apply_pair, fderiv_continuousAlternatingMap_apply_const_apply hω]

/-- **The exterior derivative of a covector field.** The one-form `β = ofSubsingletonLIE 0 ∘ L` of
a covector field `L : E → E →L[𝕜] F` has exterior derivative `dβ(v, w) = dL(v)(w) - dL(w)(v)`.
This formula also respects the derivative's junk-value convention. -/
theorem extDeriv_ofSubsingletonLIE_apply_pair {L : E → E →L[𝕜] F} (x v w : E) :
    extDeriv (fun y ↦ ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) (L y)) x ![v, w] =
      fderiv 𝕜 L x v w - fderiv 𝕜 L x w v := by
  have hβ : fderiv 𝕜 (fun y ↦ ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) (L y)) x = _ :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := 𝕜) (E := E) (F := F) (0 : Fin 1)).comp_fderiv
  rw [extDeriv_apply_pair, hβ]
  simp

/-- The exterior derivative of a one-form `ω = ∑ᵢ ωᵢ dxᵢ` on `ι → 𝕜`, differentiable at `x`, in
terms of its coefficient functions `ωᵢ = ω(eᵢ)` on the standard basis: `dω = ∑ᵢ dωᵢ ∧ dxᵢ`. -/
theorem extDeriv_apply_pair_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ω : (ι → 𝕜) → (ι → 𝕜) [⋀^Fin 1]→L[𝕜] F} {x : ι → 𝕜} (hω : DifferentiableAt 𝕜 ω x)
    (v w : ι → 𝕜) :
    extDeriv ω x ![v, w] = ∑ i, (w i • fderiv 𝕜 (fun y ↦ ω y fun _ ↦ Pi.single i 1) x v -
      v i • fderiv 𝕜 (fun y ↦ ω y fun _ ↦ Pi.single i 1) x w) := by
  -- Expand a one-form in the standard basis: `f(u) = ∑ᵢ uᵢ f(eᵢ)`.
  have h (f : (ι → 𝕜) [⋀^Fin 1]→L[𝕜] F) (u : ι → 𝕜) :
      f (fun _ ↦ u) = ∑ i, u i • f (fun _ ↦ Pi.single i 1) := by
    have h := ((ContinuousAlternatingMap.ofSubsingleton 𝕜 (ι → 𝕜) F (0 : Fin 1)).symm
      f).toLinearMap.pi_apply_eq_sum_univ u
    simp only [ContinuousLinearMap.coe_coe,
      ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply] at h
    rw [h]
    congr! with i _ _ j
    simp [Pi.single_apply, eq_comm]
  simp only [extDeriv_apply_pair, fderiv_continuousAlternatingMap_apply_const_apply hω,
    h (fderiv 𝕜 ω x v) w, h (fderiv 𝕜 ω x w) v, Finset.sum_sub_distrib]

/-- The exterior derivative of a difference of two forms differentiable at `x` is the difference of
their exterior derivatives. -/
theorem extDeriv_sub {ω₁ ω₂ : E → E [⋀^Fin n]→L[𝕜] F} (hω₁ : DifferentiableAt 𝕜 ω₁ x)
    (hω₂ : DifferentiableAt 𝕜 ω₂ x) : extDeriv (ω₁ - ω₂) x = extDeriv ω₁ x - extDeriv ω₂ x := by
  rw [extDeriv, fderiv_sub hω₁ hω₂, ContinuousAlternatingMap.alternatizeUncurryFin_sub,
    extDeriv, extDeriv]

/-- The exterior derivative of the negative of a form is the negative of its exterior derivative;
no differentiability is needed. -/
theorem extDeriv_neg (ω : E → E [⋀^Fin n]→L[𝕜] F) :
    extDeriv (-ω) x = -extDeriv ω x := by
  simpa using extDeriv_smul (x := x) (-1 : 𝕜) ω

/-- The exterior derivative within a set does not change when the set is modified away from a
point `y`, as long as it is unchanged near the base point (punctured at `y`). -/
theorem extDerivWithin_congr_set' (y : E) (h : s =ᶠ[𝓝[{y}ᶜ] x] t) :
    extDerivWithin ω s x = extDerivWithin ω t x := by
  rw [extDerivWithin, extDerivWithin, fderivWithin_congr_set' y h]

/-- The exterior derivative within a set only depends on the germ of the set at the base
point. -/
theorem extDerivWithin_congr_set (h : s =ᶠ[𝓝 x] t) :
    extDerivWithin ω s x = extDerivWithin ω t x :=
  extDerivWithin_congr_set' x <| h.filter_mono inf_le_left

/-- The exterior derivative within a neighbourhood of the base point is the exterior
derivative. -/
theorem extDerivWithin_of_mem_nhds (h : s ∈ 𝓝 x) : extDerivWithin ω s x = extDeriv ω x := by
  rw [extDerivWithin, extDeriv, fderivWithin_of_mem_nhds h]

/-- The exterior derivative within an open set containing the base point is the exterior
derivative. -/
theorem extDerivWithin_of_isOpen (hs : IsOpen s) (hx : x ∈ s) :
    extDerivWithin ω s x = extDeriv ω x :=
  extDerivWithin_of_mem_nhds (hs.mem_nhds hx)

/-- Iterating the exterior derivative within a set still depends only on the germ of that set. -/
theorem extDerivWithin_extDerivWithin_congr_set (h : s =ᶠ[𝓝 x] t) :
    extDerivWithin (extDerivWithin ω s) s x = extDerivWithin (extDerivWithin ω t) t x := by
  rw [extDerivWithin_congr_set h]
  apply Filter.EventuallyEq.extDerivWithin_eq
  · filter_upwards [(Filter.Eventually.eventually_nhds h).filter_mono nhdsWithin_le_nhds] with y hy
    exact extDerivWithin_congr_set hy
  · exact extDerivWithin_congr_set h

/-- The exterior derivative within a set commutes with multiplication of the coefficients by a
scalar from a division semiring acting on the coefficient space, such as `ℂ` acting on a complex
space regarded over `ℝ`. No differentiability is needed. -/
theorem extDerivWithin_smul_field {R : Type*} [DivisionSemiring R] [Module R F]
    [SMulCommClass 𝕜 R F] [ContinuousConstSMul R F] (c : R) (ω : E → E [⋀^Fin n]→L[𝕜] F)
    (hs : UniqueDiffWithinAt 𝕜 s x) :
    extDerivWithin (c • ω) s x = c • extDerivWithin ω s x := by
  have h := fderivWithin_const_smul_field (f := ω) c hs
  rw [extDerivWithin, extDerivWithin, h]
  exact ContinuousAlternatingMap.alternatizeUncurryFin_smul c _

/-- The exterior derivative commutes with multiplication of the coefficients by a scalar from a
division semiring acting on the coefficient space. -/
theorem extDeriv_smul_field {R : Type*} [DivisionSemiring R] [Module R F]
    [SMulCommClass 𝕜 R F] [ContinuousConstSMul R F] (c : R) (ω : E → E [⋀^Fin n]→L[𝕜] F) :
    extDeriv (c • ω) x = c • extDeriv ω x := by
  simp only [← extDerivWithin_univ, extDerivWithin_smul_field c ω uniqueDiffWithinAt_univ]

/-- The **Leibniz rule** for the exterior derivative within a set of a form multiplied by a
scalar function: `d (c • ω) = c • dω + dc ∧ ω`. The term `dc ∧ ω` is the alternatization of
`v ↦ dc(v) • ω`, which evaluates as `∑ i, (-1) ^ i • dc(vᵢ) • ω(v₀, …, v̂ᵢ, …, vₙ)`. The function
`c` may take values in any normed field `𝕜'` acting on the coefficients compatibly with `𝕜`, such
as a complex-valued function multiplying a complex-valued form on a real space. -/
theorem extDerivWithin_function_smul {𝕜' : Type*} [NormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
    [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F] {c : E → 𝕜'} (hs : UniqueDiffWithinAt 𝕜 s x)
    (hc : DifferentiableWithinAt 𝕜 c s x) (hω : DifferentiableWithinAt 𝕜 ω s x) :
    extDerivWithin (c • ω) s x = c x • extDerivWithin ω s x +
      ContinuousAlternatingMap.alternatizeUncurryFin ((fderivWithin 𝕜 c s x).smulRight (ω x)) := by
  rw [extDerivWithin, fderivWithin_smul hs hc hω,
    ContinuousAlternatingMap.alternatizeUncurryFin_add,
    ContinuousAlternatingMap.alternatizeUncurryFin_smul, extDerivWithin]

/-- The **Leibniz rule** for the exterior derivative of a form multiplied by a scalar function
with values in a normed field `𝕜'` acting on the coefficients: `d (c • ω) = c • dω + dc ∧ ω`,
where `dc ∧ ω` is the alternatization of `v ↦ dc(v) • ω`. -/
theorem extDeriv_function_smul {𝕜' : Type*} [NormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
    [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F] {c : E → 𝕜'} (hc : DifferentiableAt 𝕜 c x)
    (hω : DifferentiableAt 𝕜 ω x) :
    extDeriv (c • ω) x = c x • extDeriv ω x +
      ContinuousAlternatingMap.alternatizeUncurryFin ((fderiv 𝕜 c x).smulRight (ω x)) := by
  simpa only [extDerivWithin_univ, fderivWithin_univ] using
    extDerivWithin_function_smul uniqueDiffWithinAt_univ hc.differentiableWithinAt
      hω.differentiableWithinAt

/-- The exterior derivative of a constant form `θ` multiplied by a scalar function `c` with values
in a normed field `𝕜'` acting on the coefficients: `d (c θ) = dc ∧ θ`, where `dc ∧ θ` is the
alternatization of `v ↦ dc(v) • θ`. -/
theorem extDeriv_smul_const {𝕜' : Type*} [NormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
    [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F] {c : E → 𝕜'} (hc : DifferentiableAt 𝕜 c x)
    (θ : E [⋀^Fin n]→L[𝕜] F) :
    extDeriv (fun y ↦ c y • θ) x =
      ContinuousAlternatingMap.alternatizeUncurryFin ((fderiv 𝕜 c x).smulRight θ) := by
  rw [extDeriv, (hc.hasFDerivAt.smul_const θ).fderiv]

/-- The exterior derivative of a form vanishes wherever the form vanishes near the point, so its
topological support lies in that of the form. -/
theorem tsupport_extDeriv_subset : tsupport (extDeriv ω) ⊆ tsupport ω :=
  (tsupport_comp_subset (ContinuousAlternatingMap.alternatizeUncurryFinCLM 𝕜 E F).map_zero
    (fderiv 𝕜 ω)).trans (tsupport_fderiv_subset 𝕜)

/-- The exterior derivative of a compactly supported form is compactly supported. -/
theorem _root_.HasCompactSupport.extDeriv (hω : HasCompactSupport ω) :
    HasCompactSupport (extDeriv ω) :=
  hω.mono' (subset_tsupport _ |>.trans tsupport_extDeriv_subset)

end TauCeti

/-- The exterior derivative within a set of a form differentiable at a point of unique
differentiability is its exterior derivative. -/
protected theorem DifferentiableAt.extDerivWithin (h : DifferentiableAt 𝕜 ω x)
    (hxs : UniqueDiffWithinAt 𝕜 s x) : extDerivWithin ω s x = extDeriv ω x := by
  rw [extDerivWithin, extDeriv, h.fderivWithin hxs]

namespace ContinuousLinearMap

/-- The exterior derivative of a continuous linear differential form is its alternatization. -/
@[simp]
lemma extDeriv_eq (ω : E →L[𝕜] E [⋀^Fin n]→L[𝕜] F) (x : E) :
    extDeriv ω x = ContinuousAlternatingMap.alternatizeUncurryFin ω := by
  simp [extDeriv]

/-- Exterior differentiation commutes with pullback by a continuous linear map, with only
within-set differentiability of the form. -/
theorem extDerivWithin_pullback {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    (L : E →L[𝕜] E') {ω : E' → E' [⋀^Fin n]→L[𝕜] F}
    {s : Set E} {t : Set E'} {x : E} (hs : UniqueDiffWithinAt 𝕜 s x)
    (hω : DifferentiableWithinAt 𝕜 ω t (L x)) (hL : MapsTo L s t) :
    extDerivWithin (fun y ↦ (ω (L y)).compContinuousLinearMap L) s x =
      (extDerivWithin ω t (L x)).compContinuousLinearMap L := by
  let C := ContinuousAlternatingMap.compContinuousLinearMapCLM (F := F) (ι := Fin n) L
  have hd := (C.hasFDerivAt.comp_hasFDerivWithinAt x
    (hω.hasFDerivWithinAt.comp x L.hasFDerivAt.hasFDerivWithinAt hL)).fderivWithin hs
  -- Express the flat pullback as a composite with the continuous-linear pullback operator.
  change fderivWithin 𝕜 (fun y ↦ (ω (L y)).compContinuousLinearMap L) s x =
    C.comp ((fderivWithin 𝕜 ω t (L x)).comp L) at hd
  rw [extDerivWithin, hd, extDerivWithin,
    ContinuousAlternatingMap.alternatizeUncurryFin_compContinuousLinearMap]

/-- Exterior differentiation commutes with pullback along a continuous linear map `A`, for a form
differentiable at `A x`. -/
theorem extDeriv_pullback {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    (A : E →L[𝕜] E') {ω : E' → E' [⋀^Fin n]→L[𝕜] F} {x : E}
    (hω : DifferentiableAt 𝕜 ω (A x)) :
    extDeriv (fun x ↦ (ω (A x)).compContinuousLinearMap A) x =
      (extDeriv ω (A x)).compContinuousLinearMap A := by
  rw [← extDerivWithin_univ, A.extDerivWithin_pullback uniqueDiffWithinAt_univ
    hω.differentiableWithinAt (mapsTo_univ _ _), extDerivWithin_univ]

/-- Pulling back along a continuous linear map `A` a form that is differentiable and closed at
`A x` gives a form closed at `x`. -/
theorem extDeriv_pullback_eq_zero {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    (A : E →L[𝕜] E') {ω : E' → E' [⋀^Fin n]→L[𝕜] F} {x : E}
    (hω : DifferentiableAt 𝕜 ω (A x)) (hdω : extDeriv ω (A x) = 0) :
    extDeriv (fun x ↦ (ω (A x)).compContinuousLinearMap A) x = 0 := by
  rw [A.extDeriv_pullback hω, hdω]
  ext _
  simp

/-- Pulling a `C^r` form on `t` back along a continuous linear map `A` gives a `C^r` form on
`A ⁻¹' t`. -/
theorem _root_.TauCeti.contDiffOn_pullback_continuousLinearMap {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {r : WithTop ℕ∞}
    {ω : E' → E' [⋀^Fin n]→L[𝕜] F} {t : Set E'} (hω : ContDiffOn 𝕜 r ω t) (A : E →L[𝕜] E') :
    ContDiffOn 𝕜 r (fun x ↦ (ω (A x)).compContinuousLinearMap A) (A ⁻¹' t) := by
  have h := (ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin n) (F := F)
    A).contDiff.comp_contDiffOn (hω.comp A.contDiff.contDiffOn (mapsTo_preimage A t))
  exact h.congr fun x _ ↦ (ContinuousAlternatingMap.compContinuousLinearMapCLM_apply _ _).symm

/-- Pulling a form that is `C^r` at `A x` back along a continuous linear map `A` gives a form that
is `C^r` at `x`. -/
theorem _root_.TauCeti.contDiffAt_pullback_continuousLinearMap {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {r : WithTop ℕ∞}
    {ω : E' → E' [⋀^Fin n]→L[𝕜] F} (A : E →L[𝕜] E') {x : E} (hω : ContDiffAt 𝕜 r ω (A x)) :
    ContDiffAt 𝕜 r (fun x ↦ (ω (A x)).compContinuousLinearMap A) x :=
  (ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin n) (F := F)
    A).contDiff.contDiffAt.comp x (hω.comp x A.contDiff.contDiffAt)

/-- Pulling a form that is differentiable at `A x` back along a continuous linear map `A` gives a
form that is differentiable at `x`. -/
theorem _root_.TauCeti.differentiableAt_pullback_continuousLinearMap {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {ω : E' → E' [⋀^Fin n]→L[𝕜] F} (A : E →L[𝕜] E')
    {x : E} (hω : DifferentiableAt 𝕜 ω (A x)) :
    DifferentiableAt 𝕜 (fun x ↦ (ω (A x)).compContinuousLinearMap A) x :=
  (ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin n) (F := F)
    A).differentiableAt.comp x (hω.comp x A.differentiableAt)

/-- Exterior differentiation commutes with a fixed continuous linear map of coefficients, for a
form differentiable within the set. -/
theorem extDerivWithin_compContinuousAlternatingMap {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] (L : F →L[𝕜] G) {ω : E → E [⋀^Fin n]→L[𝕜] F} {s : Set E} {x : E}
    (hs : UniqueDiffWithinAt 𝕜 s x) (hω : DifferentiableWithinAt 𝕜 ω s x) :
    extDerivWithin (fun y ↦ L.compContinuousAlternatingMap (ω y)) s x =
      L.compContinuousAlternatingMap (extDerivWithin ω s x) := by
  let C := compContinuousAlternatingMapCLM 𝕜 E F G (Fin n) L
  have hd : fderivWithin 𝕜 (fun y ↦ L.compContinuousAlternatingMap (ω y)) s x =
      C.comp (fderivWithin 𝕜 ω s x) :=
    (C.hasFDerivAt.comp_hasFDerivWithinAt x hω.hasFDerivWithinAt).fderivWithin hs
  ext v
  simp [extDerivWithin, hd, C, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

/-- Exterior differentiation commutes with a fixed continuous linear map of coefficients, for a
differentiable form. -/
theorem extDeriv_compContinuousAlternatingMap {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] (L : F →L[𝕜] G) {ω : E → E [⋀^Fin n]→L[𝕜] F} {x : E}
    (hω : DifferentiableAt 𝕜 ω x) :
    extDeriv (fun y ↦ L.compContinuousAlternatingMap (ω y)) x =
      L.compContinuousAlternatingMap (extDeriv ω x) := by
  simp only [← extDerivWithin_univ]
  exact L.extDerivWithin_compContinuousAlternatingMap uniqueDiffWithinAt_univ
    hω.differentiableWithinAt

end ContinuousLinearMap

namespace TauCeti

/-- If a two-form `ω`, whose derivative is differentiable at `x`, is closed near `x`, then so is
each directional derivative of its derivative at `x`:
`D²ω(u, a)(p, q) - D²ω(u, p)(a, q) + D²ω(u, q)(a, p) = 0`. -/
theorem fderiv_fderiv_apply_sub_add_eq_zero {ω : E → E [⋀^Fin 2]→L[𝕜] F}
    (hω : DifferentiableAt 𝕜 (fderiv 𝕜 ω) x) (hdω : ∀ᶠ y in 𝓝 x, extDeriv ω y = 0)
    (u a p q : E) :
    fderiv 𝕜 (fderiv 𝕜 ω) x u a ![p, q] - fderiv 𝕜 (fderiv 𝕜 ω) x u p ![a, q] +
      fderiv 𝕜 (fderiv 𝕜 ω) x u q ![a, p] = 0 := by
  have H (a : E) (m : Fin 2 → E) :=
    (hω.hasFDerivAt.clm_apply (hasFDerivAt_const a x)).continuousAlternatingMap_apply_const m
  have hev : (fun y ↦ fderiv 𝕜 ω y a ![p, q] - fderiv 𝕜 ω y p ![a, q] +
      fderiv 𝕜 ω y q ![a, p]) =ᶠ[𝓝 x] fun _ ↦ 0 :=
    hdω.mono fun y hy ↦ by
      dsimp only
      rw [← extDeriv_apply_triple, hy, FunLike.coe_zero, Pi.zero_apply]
  have h := congrArg (· u) ((((H a ![p, q]).sub (H p ![a, q])).add (H q ![a, p])).unique
    ((hasFDerivAt_const 0 x).congr_of_eventuallyEq hev))
  simpa using h

end TauCeti

end
