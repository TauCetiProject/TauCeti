/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.Parametric

/-!
# Lipschitz-small perturbations of the identity are diffeomorphisms

If `u : E → E` is `K`-Lipschitz with `K < 1`, on a Banach space `E` over a nontrivially normed
field, then `x ↦ x + u x` is a homeomorphism of `E` (`LipschitzWith.idAddHomeomorph`), because it
approximates the identity (`ApproximatesLinearOn.toHomeomorph`); its inverse is
`(1 - K)⁻¹`-Lipschitz. Its derivative `1 + Du` is invertible everywhere
(`LipschitzWith.idAddFDerivEquiv`), so when `u` is also `C^n`, `1 ≤ n`, the inverse is `C^n`
(`Homeomorph.contDiff_symm`) and `x ↦ x + u x` is a `C^n` diffeomorphism of `E`
(`LipschitzWith.idAddDiffeomorph`).

Cutting off a translation in this way gives the standard local motions of a finite-dimensional
real normed space `E`: for a ball `B(c, r)`, the maps `p ↦ p + ρ(p) • d`, with `ρ` a bump function
supported in `B(c, r)` and equal to `1` near `c`, are `C^n` diffeomorphisms of `E` for `d` small,
fix every point outside `B(c, r)` and carry `c` to `c + d`. After a further cut-off in `d`, they
form a family of diffeomorphisms indexed by all of `E`, depending jointly smoothly on `d` and the
point (`TauCeti.exists_diffeomorph_family_apply_eq_add`). Read in a chart, these are the local
motions that move a point of a manifold continuously to every nearby point.

## Main results

* `LipschitzWith.idAddHomeomorph`, `LipschitzWith.idAddDiffeomorph`: a map `u` which is
  `K`-Lipschitz with `K < 1` makes `x ↦ x + u x` a homeomorphism, and a `C^n` diffeomorphism when
  `u` is `C^n`; `LipschitzWith.hasFDerivAt_idAddHomeomorph_symm` gives the derivative of the
  inverse.
* `LipschitzWith.continuous_idAddHomeomorph_symm`: for a jointly continuous family `v p` of
  `K`-Lipschitz maps, `K < 1`, the inverses of `x ↦ x + v p x` depend jointly continuously on
  `(p, y)`.
* `LipschitzWith.idAddSmulHomeomorph`, `LipschitzWith.continuous_idAddSmulHomeomorph_symm`,
  `LipschitzWith.contDiffAt_idAddSmulHomeomorph_symm`: for scalars `‖w p‖ ≤ 1` depending on a
  parameter `p`, the homeomorphisms `x ↦ x + w p • u x`, whose inverses depend jointly continuously
  on `(p, y)`, and jointly `C^n` where `w` is `C^n` and `u` is `C^n` on an open set, by the
  parametric inverse function theorem `ContDiffOn.parametric_invFunOn`.
* `LipschitzWith.exists_diffeomorph_family_add_smul`: for a `C^n` vector field `ξ` with Lipschitz
  constant `L`, for instance a compactly supported one, the maps `x ↦ x + t • ξ x` with `|t| ≤ ε`,
  where `ε * L < 1`, belong to a family of `C^n` diffeomorphisms with jointly continuous inverses.
* `ContDiff.exists_diffeomorph_apply_eq_of_norm_fderiv_sub_id_le`: a uniformly small derivative
  error supplies a global diffeomorphism over a real-like scalar field.
* `ContDiffBump.exists_diffeomorph_apply_eq_add_smul`: a translation `x ↦ x + ρ x • v` cut off by
  a bump function `ρ` is a `C^n` diffeomorphism when `v` is small.
* `TauCeti.exists_diffeomorph_family_apply_eq_add`: a jointly smooth family of diffeomorphisms of
  `E` supported in a ball `B(c, r)` and carrying `c` to `c + d` for every small `d`.
* `TauCeti.exists_diffeomorph_smul_eq_smul`: a compactly supported diffeomorphism of `E`, in a
  given neighbourhood of `0`, which slides the ray from `0` through `v` along itself.
-/

public section

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff NNReal

namespace LipschitzWith

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [CompleteSpace E] {u : E → E} {K : ℝ≥0}

omit [CompleteSpace E] in
variable {𝕜} in
/-- `x ↦ x + u x` approximates the identity with the Lipschitz constant of `u`. -/
theorem approximatesLinearOn_id_add (hlip : LipschitzWith K u) :
    ApproximatesLinearOn (fun x ↦ x + u x)
      ((ContinuousLinearEquiv.refl 𝕜 E : E ≃L[𝕜] E) : E →L[𝕜] E) univ K := by
  rw [ApproximatesLinearOn.approximatesLinearOn_iff_lipschitzOnWith]
  convert hlip.lipschitzOnWith (s := univ) using 1
  ext x
  simp

omit [NormedSpace 𝕜 E] [CompleteSpace E] in
/-- `x ↦ x + u x` is `(1 - K)⁻¹`-antilipschitz when `u` is `K`-Lipschitz with `K < 1`. -/
theorem antilipschitzWith_id_add (hlip : LipschitzWith K u) (hK : K < 1) :
    AntilipschitzWith (1 - K)⁻¹ fun x ↦ x + u x := by
  simpa using AntilipschitzWith.id.add_lipschitzWith hlip (by simpa using hK)

/-- **A Lipschitz-small perturbation of the identity is a homeomorphism.** If `u : E → E` is
`K`-Lipschitz with `K < 1` on a Banach space `E`, then `x ↦ x + u x` is a homeomorphism of `E`.
The field `𝕜` only enters the proof, through Mathlib's `ApproximatesLinearOn.toHomeomorph`. -/
def idAddHomeomorph (hlip : LipschitzWith K u) (hK : K < 1) : E ≃ₜ E :=
  (approximatesLinearOn_id_add (𝕜 := 𝕜) hlip).toHomeomorph _ (by
    rcases subsingleton_or_nontrivial E with hE | hE
    · exact Or.inl hE
    · right
      simpa using hK)

@[simp]
theorem coe_idAddHomeomorph (hlip : LipschitzWith K u) (hK : K < 1) :
    ⇑(hlip.idAddHomeomorph 𝕜 hK) = fun x ↦ x + u x :=
  (rfl)

/-- The inverse of `x ↦ x + u x` is `(1 - K)⁻¹`-Lipschitz. -/
theorem lipschitzWith_idAddHomeomorph_symm (hlip : LipschitzWith K u)
    (hK : K < 1) : LipschitzWith (1 - K)⁻¹ (hlip.idAddHomeomorph 𝕜 hK).symm :=
  (hlip.antilipschitzWith_id_add hK).to_rightInverse (hlip.idAddHomeomorph 𝕜 hK).apply_symm_apply

/-- The derivative `1 + Du a` of `x ↦ x + u x` at `a`, as a continuous linear equivalence: it is
`1 - (-Du a)` with `‖Du a‖ ≤ K < 1`. -/
def idAddFDerivEquiv (hlip : LipschitzWith K u) (hK : K < 1) (a : E) : E ≃L[𝕜] E :=
  ContinuousLinearEquiv.unitsEquiv 𝕜 E (Units.oneSub (-fderiv 𝕜 u a) (by
    rw [norm_neg]
    exact (norm_fderiv_le_of_lipschitz 𝕜 hlip).trans_lt (by exact_mod_cast hK)))

theorem coe_idAddFDerivEquiv (hlip : LipschitzWith K u) (hK : K < 1) (a : E) :
    (hlip.idAddFDerivEquiv 𝕜 hK a : E →L[𝕜] E) = ContinuousLinearMap.id 𝕜 E + fderiv 𝕜 u a := by
  ext v
  simp [idAddFDerivEquiv, Units.oneSub, sub_eq_add_neg]

@[simp]
theorem idAddFDerivEquiv_apply (hlip : LipschitzWith K u) (hK : K < 1) (a v : E) :
    hlip.idAddFDerivEquiv 𝕜 hK a v = v + fderiv 𝕜 u a v := by
  rw [← ContinuousLinearEquiv.coe_coe, coe_idAddFDerivEquiv]
  simp

variable {𝕜}

/-- The derivative of `x ↦ x + u x` at a point where `u` is differentiable is
`idAddFDerivEquiv`. -/
theorem hasFDerivAt_id_add (hlip : LipschitzWith K u) (hK : K < 1) {a : E}
    (hu : DifferentiableAt 𝕜 u a) :
    HasFDerivAt (fun x ↦ x + u x) (hlip.idAddFDerivEquiv 𝕜 hK a : E →L[𝕜] E) a := by
  rw [coe_idAddFDerivEquiv]
  exact (hasFDerivAt_id a).add hu.hasFDerivAt

/-- The derivative of the inverse of `x ↦ x + u x` at `y` is the inverse of `1 + Du w`, where
`w` is the preimage of `y`. -/
theorem hasFDerivAt_idAddHomeomorph_symm (hlip : LipschitzWith K u)
    (hK : K < 1) {y : E} (hu : DifferentiableAt 𝕜 u ((hlip.idAddHomeomorph 𝕜 hK).symm y)) :
    HasFDerivAt (hlip.idAddHomeomorph 𝕜 hK).symm
      ((hlip.idAddFDerivEquiv 𝕜 hK ((hlip.idAddHomeomorph 𝕜 hK).symm y)).symm : E →L[𝕜] E) y :=
  HasFDerivAt.of_local_left_inverse (hlip.idAddHomeomorph 𝕜 hK).symm.continuous.continuousAt
    (hlip.hasFDerivAt_id_add hK hu)
    (Filter.Eventually.of_forall (hlip.idAddHomeomorph 𝕜 hK).apply_symm_apply)

/-- The inverse of `x ↦ x + u x` is `C^n` when `u` is `C^n`, `1 ≤ n`. -/
theorem contDiff_idAddHomeomorph_symm {n : WithTop ℕ∞}
    (hlip : LipschitzWith K u) (hK : K < 1) (hu : ContDiff 𝕜 n u) (hn : 1 ≤ n) :
    ContDiff 𝕜 n (hlip.idAddHomeomorph 𝕜 hK).symm :=
  (hlip.idAddHomeomorph 𝕜 hK).contDiff_symm
    (fun a ↦ hlip.hasFDerivAt_id_add hK (hu.differentiable (zero_lt_one.trans_le hn).ne' a))
    (contDiff_id.add hu)

/-- **A Lipschitz-small perturbation of the identity is a diffeomorphism.** If `u : E → E` is
`C^n`, `1 ≤ n`, and `K`-Lipschitz with `K < 1`, on a Banach space `E`, then `x ↦ x + u x` is a
`C^n` diffeomorphism of `E`. -/
def idAddDiffeomorph {n : WithTop ℕ∞} (hlip : LipschitzWith K u) (hK : K < 1)
    (hu : ContDiff 𝕜 n u) (hn : 1 ≤ n) : E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, E)⟯ E where
  toEquiv := (hlip.idAddHomeomorph 𝕜 hK).toEquiv
  contMDiff_toFun := contMDiff_iff_contDiff.2 (contDiff_id.add hu)
  contMDiff_invFun := contMDiff_iff_contDiff.2 (hlip.contDiff_idAddHomeomorph_symm hK hu hn)

@[simp]
theorem coe_idAddDiffeomorph {n : WithTop ℕ∞} (hlip : LipschitzWith K u)
    (hK : K < 1) (hu : ContDiff 𝕜 n u) (hn : 1 ≤ n) :
    ⇑(hlip.idAddDiffeomorph hK hu hn) = fun x ↦ x + u x :=
  (rfl)

@[simp]
theorem idAddDiffeomorph_symm_apply {n : WithTop ℕ∞}
    (hlip : LipschitzWith K u) (hK : K < 1) (hu : ContDiff 𝕜 n u) (hn : 1 ≤ n) (y : E) :
    (hlip.idAddDiffeomorph hK hu hn).symm y = (hlip.idAddHomeomorph 𝕜 hK).symm y :=
  (rfl)

end LipschitzWith

/-! ### Families of perturbations -/

namespace LipschitzWith

section Family

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {u : E → E} {K : ℝ≥0}

/-- Scaling a `K`-Lipschitz map by a scalar of norm at most one keeps it `K`-Lipschitz. -/
theorem const_smul_of_norm_le_one (hlip : LipschitzWith K u) {a : 𝕜} (ha : ‖a‖ ≤ 1) :
    LipschitzWith K fun x ↦ a • u x :=
  ((lipschitzWith_smul a).comp hlip).weaken
    (mul_le_of_le_one_left zero_le (by exact_mod_cast ha))

variable [CompleteSpace E]

/-- For a scalar `a` with `‖a‖ ≤ 1`, the homeomorphism `x ↦ x + a • u x` of `E` given by
`LipschitzWith.idAddHomeomorph`, since `a • u` is again `K`-Lipschitz. -/
def idAddSmulHomeomorph (hlip : LipschitzWith K u) (hK : K < 1) (a : 𝕜) (ha : ‖a‖ ≤ 1) :
    E ≃ₜ E :=
  (hlip.const_smul_of_norm_le_one ha).idAddHomeomorph 𝕜 hK

/-- `LipschitzWith.idAddSmulHomeomorph` is `LipschitzWith.idAddHomeomorph` for the perturbation
`a • u`, so the API of the latter applies to it. -/
theorem idAddSmulHomeomorph_def (hlip : LipschitzWith K u) (hK : K < 1) (a : 𝕜) (ha : ‖a‖ ≤ 1) :
    hlip.idAddSmulHomeomorph hK a ha = (hlip.const_smul_of_norm_le_one ha).idAddHomeomorph 𝕜 hK :=
  (rfl)

@[simp]
theorem coe_idAddSmulHomeomorph (hlip : LipschitzWith K u) (hK : K < 1) (a : 𝕜)
    (ha : ‖a‖ ≤ 1) : ⇑(hlip.idAddSmulHomeomorph hK a ha) = fun x ↦ x + a • u x :=
  (rfl)

/-- The inverse of `x ↦ x + a • u x` solves `x + a • u x = y`. -/
theorem idAddSmulHomeomorph_symm_add_smul (hlip : LipschitzWith K u) (hK : K < 1) (a : 𝕜)
    (ha : ‖a‖ ≤ 1) (y : E) :
    (hlip.idAddSmulHomeomorph hK a ha).symm y +
      a • u ((hlip.idAddSmulHomeomorph hK a ha).symm y) = y :=
  (hlip.idAddSmulHomeomorph hK a ha).apply_symm_apply y

/-- **The inverses of a continuous family of perturbations depend continuously on the parameter
and the point.** For maps `v p`, all `K`-Lipschitz with `K < 1` and jointly continuous in the
parameter and the point, the map `(p, y) ↦ (x ↦ x + v p x)⁻¹ y` is continuous. By the antilipschitz
bound, `‖(x ↦ x + v p x)⁻¹ y - a‖ ≤ (1 - K)⁻¹ ‖y - (a + v p a)‖` for every `a`. -/
theorem continuous_idAddHomeomorph_symm {X : Type*} [TopologicalSpace X] {v : X → E → E}
    (hlip : ∀ p, LipschitzWith K (v p)) (hK : K < 1)
    (hv : Continuous fun q : X × E ↦ v q.1 q.2) :
    Continuous fun q : X × E ↦ ((hlip q.1).idAddHomeomorph 𝕜 hK).symm q.2 := by
  refine continuous_iff_continuousAt.2 fun q₀ ↦ ?_
  set a₀ := ((hlip q₀.1).idAddHomeomorph 𝕜 hK).symm q₀.2
  have hsymm (q : X × E) : ((hlip q.1).idAddHomeomorph 𝕜 hK).symm q.2 +
      v q.1 (((hlip q.1).idAddHomeomorph 𝕜 hK).symm q.2) = q.2 :=
    ((hlip q.1).idAddHomeomorph 𝕜 hK).apply_symm_apply q.2
  have hle (q : X × E) : ‖((hlip q.1).idAddHomeomorph 𝕜 hK).symm q.2 - a₀‖ ≤
      ((1 - K)⁻¹ : ℝ≥0) * ‖q.2 - (a₀ + v q.1 a₀)‖ := by
    have h := ((hlip q.1).antilipschitzWith_id_add hK).le_mul_dist
      (((hlip q.1).idAddHomeomorph 𝕜 hK).symm q.2) a₀
    rwa [dist_eq_norm, dist_eq_norm, hsymm] at h
  have hc : Continuous fun q : X × E ↦ q.2 - (a₀ + v q.1 a₀) :=
    continuous_snd.sub (continuous_const.add (hv.comp (continuous_fst.prodMk continuous_const)))
  have h0 : q₀.2 - (a₀ + v q₀.1 a₀) = 0 := by rw [hsymm, sub_self]
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) hle ?_)
  simpa using ((hc.tendsto q₀).mono_right (congrArg nhds h0).le).norm.const_mul
    (((1 - K)⁻¹ : ℝ≥0) : ℝ)

/-- **The inverses of a continuous family of perturbations depend continuously on the parameter
and the point.** For a continuous `w : X → 𝕜` with `‖w p‖ ≤ 1`, the map
`(p, y) ↦ (x ↦ x + w p • u x)⁻¹ y` is continuous: the case `v p = w p • u` of
`LipschitzWith.continuous_idAddHomeomorph_symm`. -/
theorem continuous_idAddSmulHomeomorph_symm {X : Type*} [TopologicalSpace X]
    (hlip : LipschitzWith K u) (hK : K < 1) {w : X → 𝕜} (hw : Continuous w)
    (hw₁ : ∀ p, ‖w p‖ ≤ 1) :
    Continuous fun q : X × E ↦ (hlip.idAddSmulHomeomorph hK (w q.1) (hw₁ q.1)).symm q.2 :=
  continuous_idAddHomeomorph_symm (fun p ↦ hlip.const_smul_of_norm_le_one (hw₁ p)) hK
    ((hw.comp continuous_fst).smul (hlip.continuous.comp continuous_snd))

end Family

section VectorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {ξ : E → E}
  {L ε : ℝ≥0} {n : WithTop ℕ∞}

/-- **The diffeomorphisms `x ↦ x + t • ξ x` of a vector field.** Let `ξ` be a `C^n` vector field,
`1 ≤ n`, with Lipschitz constant `L` on a real Banach space, for instance a compactly supported one
(`ContDiff.lipschitzWith_of_hasCompactSupport`), and let `ε * L < 1`. There is a family `Φ` of `C^n`
diffeomorphisms, indexed by all real `t`, with `Φ t x = x + t • ξ x` for `|t| ≤ ε`, whose inverses
are jointly continuous in `(t, y)`, and all of which fix the zeros of `ξ`. -/
theorem exists_diffeomorph_family_add_smul (hL : LipschitzWith L ξ) (hξ : ContDiff ℝ n ξ)
    (hn : 1 ≤ n) (hε : ε * L < 1) :
    ∃ Φ : ℝ → E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E,
      (∀ t : ℝ, |t| ≤ ε → ∀ x, Φ t x = x + t • ξ x) ∧
      (Continuous fun q : ℝ × E ↦ (Φ q.1).symm q.2) ∧ ∀ t x, ξ x = 0 → Φ t x = x := by
  -- For all `t`, use the parameter clamped to `[-ε, ε]`.
  have hεε : -(ε : ℝ) ≤ ε := neg_le_self ε.coe_nonneg
  let w (t : ℝ) : ℝ := projIcc (-(ε : ℝ)) ε hεε t
  have hw (t : ℝ) : ‖w t‖₊ ≤ ε := abs_le.2 (projIcc (-(ε : ℝ)) ε hεε t).property
  have hlip (t : ℝ) : LipschitzWith (ε * L) fun x ↦ w t • ξ x :=
    ((lipschitzWith_smul (w t)).comp hL).weaken (by gcongr; exact hw t)
  have hwξ : Continuous fun q : ℝ × E ↦ w q.1 • ξ q.2 :=
    ((continuous_subtypeVal.comp continuous_projIcc).comp continuous_fst).smul
      (hL.continuous.comp continuous_snd)
  refine ⟨fun t ↦ (hlip t).idAddDiffeomorph hε (contDiff_const.smul hξ) hn, fun t ht x ↦ ?_, ?_,
    fun t x hx ↦ ?_⟩
  · simp only [coe_idAddDiffeomorph, w, projIcc_of_mem hεε (abs_le.1 ht)]
  · simpa only [idAddDiffeomorph_symm_apply] using
      continuous_idAddHomeomorph_symm (𝕜 := ℝ) hlip hε hwξ
  · simp only [coe_idAddDiffeomorph, hx, smul_zero, add_zero]

end VectorField

section SmoothFamily

variable {𝕂 : Type*} [RCLike 𝕂] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E]
  [CompleteSpace E] {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕂 P] [CompleteSpace P]
  {u : E → E} {K : ℝ≥0} {n : WithTop ℕ∞}

/-- **The inverses of a smooth family of perturbations are jointly smooth.** Let `w : P → 𝕂` be
`C^n`, `1 ≤ n`, with `‖w p‖ ≤ 1`, and let `u` be `C^n` on an open set `U`. Then
`(p, y) ↦ (x ↦ x + w p • u x)⁻¹ y` is `C^n` at every point `(p, y)` for which this inverse lies
in `U`. This is the parametric inverse function theorem `ContDiffOn.parametric_invFunOn`, applied
to `(p, x) ↦ x + w p • u x` on `P × U`. -/
theorem contDiffAt_idAddSmulHomeomorph_symm (hlip : LipschitzWith K u) (hK : K < 1)
    {w : P → 𝕂} (hw : ContDiff 𝕂 n w) (hw₁ : ∀ p, ‖w p‖ ≤ 1) {U : Set E} (hU : IsOpen U)
    (hu : ContDiffOn 𝕂 n u U) (hn : 1 ≤ n) {q : P × E}
    (hq : (hlip.idAddSmulHomeomorph hK (w q.1) (hw₁ q.1)).symm q.2 ∈ U) :
    ContDiffAt 𝕂 n (fun q : P × E ↦ (hlip.idAddSmulHomeomorph hK (w q.1) (hw₁ q.1)).symm q.2)
      q := by
  set φ := fun q : P × E ↦ (hlip.idAddSmulHomeomorph hK (w q.1) (hw₁ q.1)).symm q.2
  set g : P × E → E := fun q ↦ q.2 + w q.1 • u q.2
  have hS : IsOpen (univ ×ˢ U : Set (P × E)) := isOpen_univ.prod hU
  have hg : ContDiffOn 𝕂 n g (univ ×ˢ U) := contDiffOn_snd.add
    ((hw.comp_contDiffOn contDiffOn_fst).smul (hu.comp contDiffOn_snd fun _ hq ↦ hq.2))
  have hinj (p : P) : InjOn (fun x ↦ g (p, x)) (Prod.mk p ⁻¹' (univ ×ˢ U)) :=
    (hlip.idAddSmulHomeomorph hK (w p) (hw₁ p)).injective.injOn
  have hinv (q : P × E) (hq : q ∈ univ ×ˢ U) :
      (fderiv 𝕂 (fun x ↦ g (q.1, x)) q.2).IsInvertible := by
    have hd : DifferentiableAt 𝕂 (fun x ↦ w q.1 • u x) q.2 :=
      ((hu.contDiffAt (hU.mem_nhds hq.2)).differentiableAt
        (zero_lt_one.trans_le hn).ne').const_smul (w q.1)
    rw [((hlip.const_smul_of_norm_le_one (hw₁ q.1)).hasFDerivAt_id_add hK hd).fderiv]
    exact ⟨_, rfl⟩
  have happly (q : P × E) : g (q.1, φ q) = q.2 :=
    hlip.idAddSmulHomeomorph_symm_add_smul hK (w q.1) (hw₁ q.1) q.2
  -- Near `q`, the inverse stays in `U`, so it is the inverse of the slice on `U`.
  have hnhds : {q' | φ q' ∈ U} ∈ nhds q :=
    (hU.preimage (continuous_idAddSmulHomeomorph_symm hlip hK hw.continuous hw₁)).mem_nhds hq
  refine ((hg.parametric_invFunOn hS hn hinj hinv).contDiffAt (Filter.mem_of_superset hnhds
    fun q' hq' ↦ ⟨(q'.1, φ q'), ⟨mem_univ _, hq'⟩, Prod.ext rfl (happly q')⟩)
    ).congr_of_eventuallyEq ?_
  filter_upwards [hnhds] with q' hq'
  calc φ q' = Function.invFunOn (fun x ↦ g (q'.1, x)) (Prod.mk q'.1 ⁻¹' (univ ×ˢ U))
        (g (q'.1, φ q')) :=
      ((hinj q'.1).leftInvOn_invFunOn (x := φ q') ⟨mem_univ _, hq'⟩).symm
    _ = _ := by rw [happly q']

end SmoothFamily

end LipschitzWith

namespace ContDiff

/-- A map whose derivative is uniformly within a constant less than one of the identity
is a global diffeomorphism. -/
theorem exists_diffeomorph_apply_eq_of_norm_fderiv_sub_id_le {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {n : WithTop ℕ∞} {f : E → E} (hf : ContDiff 𝕜 n f) (hn : 1 ≤ n)
    {c : ℝ≥0} (hc : c < 1)
    (hclose : ∀ x, ‖fderiv 𝕜 f x - ContinuousLinearMap.id 𝕜 E‖ ≤ c) :
    ∃ e : E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, E)⟯ E, ∀ x, e x = f x := by
  have hu := hf.sub contDiff_id
  have hd := hf.differentiable (zero_lt_one.trans_le hn).ne'
  have hlip : LipschitzWith c (fun x ↦ f x - x) :=
    lipschitzWith_of_nnNorm_fderiv_le (hd.sub differentiable_id) fun x ↦ by
      rw [fderiv_fun_sub (hd x) differentiableAt_fun_id, fderiv_fun_id]
      exact_mod_cast hclose x
  exact ⟨hlip.idAddDiffeomorph hc hu hn, fun x ↦ by
    simp only [LipschitzWith.coe_idAddDiffeomorph, add_sub_cancel]⟩

end ContDiff

namespace ContDiffBump

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A cut-off translation.** For a smooth bump function `ρ` on a finite-dimensional real normed
space `E` there is `δ > 0` such that, for every vector `v` with `‖v‖ < δ`, the map
`x ↦ x + ρ x • v` is a `C^n` diffeomorphism of `E`, `1 ≤ n`. -/
theorem exists_diffeomorph_apply_eq_add_smul {c : E} (ρ : ContDiffBump c) {n : ℕ∞} (hn : 1 ≤ n) :
    ∃ δ > 0, ∀ v : E, ‖v‖ < δ →
      ∃ Θ : E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, ∀ x, Θ x = x + ρ x • v := by
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport ρ.hasCompactSupport
    (ρ.contDiff (n := 1)) one_ne_zero
  refine ⟨1 / (L + 1), by positivity, fun v hv ↦ ?_⟩
  -- `x ↦ ρ x • v` is a perturbation of the identity of Lipschitz constant `L * ‖v‖ < 1`.
  have hlip : LipschitzWith (L * ‖v‖₊) fun x ↦ ρ x • v := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm, NNReal.coe_mul, coe_nnNorm,
      mul_right_comm]
    exact mul_le_mul_of_nonneg_right (hL.dist_le_mul x y) (norm_nonneg _)
  have hlt : L * ‖v‖₊ < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, coe_nnNorm, NNReal.coe_one]
    calc (L : ℝ) * ‖v‖ ≤ L * (1 / (L + 1)) := by gcongr
      _ < 1 := by
        rw [mul_one_div, div_lt_one (by positivity)]
        linarith
  exact ⟨hlip.idAddDiffeomorph hlt (ρ.contDiff.smul contDiff_const) (by exact_mod_cast hn),
    fun x ↦ by simp only [LipschitzWith.coe_idAddDiffeomorph]⟩

end ContDiffBump

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Compactly supported translations.** Let `c` be a point of a finite-dimensional real normed
space `E` and `r > 0`. There are `δ > 0` and a family `τ d`, `d ∈ E`, of `C^n` diffeomorphisms of
`E`, `1 ≤ n`, such that `(d, p) ↦ τ d p` is `C^n`, every `τ d` fixes each point outside the ball
`B(c, r)`, `τ 0` is the identity, and `τ d c = c + d` whenever `‖d‖ < δ`. -/
theorem exists_diffeomorph_family_apply_eq_add (c : E) {r : ℝ} (hr : 0 < r) {n : ℕ∞}
    (hn : 1 ≤ n) :
    ∃ δ > 0, ∃ τ : E → E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E,
      ContDiff ℝ n (fun q : E × E ↦ τ q.1 q.2) ∧ (∀ d, ∀ p ∉ ball c r, τ d p = p) ∧
        τ 0 = Diffeomorph.refl 𝓘(ℝ, E) E n ∧ ∀ d, ‖d‖ < δ → τ d c = c + d := by
  -- The bump `ρ` in the point, supported in `B(c, r)`, and the size `B` of the translations it
  -- cuts off to diffeomorphisms.
  let ρ : ContDiffBump c := ⟨r / 2, r, by positivity, by linarith⟩
  obtain ⟨B, hB0, hρ⟩ := ρ.exists_diffeomorph_apply_eq_add_smul hn
  -- The bump `χ` in the parameter, of radius `B`.
  let χ : ContDiffBump (0 : E) := ⟨B / 2, B, by positivity, by linarith⟩
  let κ : E → E := fun d ↦ χ d • d
  have hκ (d : E) : ‖κ d‖ < B := by
    by_cases hd : ‖d‖ < B
    · calc ‖κ d‖ = χ d * ‖d‖ := by rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
        _ ≤ 1 * ‖d‖ := mul_le_mul_of_nonneg_right χ.le_one (norm_nonneg d)
        _ < B := by rwa [one_mul]
    · simp [κ, χ.zero_of_le_dist (by simpa using hd), hB0]
  choose τ hτ using fun d ↦ hρ (κ d) (hκ d)
  refine ⟨B / 2, by positivity, τ, ?_, fun d p hp ↦ ?_, ?_, fun d hd ↦ ?_⟩
  · simp only [hτ]
    exact contDiff_snd.add ((ρ.contDiff.comp contDiff_snd).smul
      ((χ.contDiff.smul contDiff_id).comp contDiff_fst))
  · rw [hτ, ρ.zero_of_le_dist (by simpa [mem_ball] using hp), zero_smul, add_zero]
  · ext p
    simp [hτ, κ]
  · have hdB : d ∈ closedBall 0 (B / 2) := mem_closedBall_zero_iff.2 hd.le
    rw [hτ, ρ.one_of_mem_closedBall (mem_closedBall_self (by positivity)), one_smul]
    simp only [κ, χ.one_of_mem_closedBall hdB, one_smul]

/-- **Sliding a ray along itself.** In every neighbourhood of `0` some compactly supported
diffeomorphism of `E` slides the ray from `0` through `v` along itself, and moves its end `0` into
the ray: it carries `t • v`, for `0 ≤ t < 1`, to `t' • v` with `0 < t' < 1`. -/
theorem exists_diffeomorph_smul_eq_smul (v : E) {U : Set E} (hU : U ∈ 𝓝 0) :
    ∃ (ψ : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) (C : Set E), IsCompact C ∧ C ⊆ U ∧ (∀ z ∉ C, ψ z = z) ∧
      ∀ t ∈ Ico (0 : ℝ) 1, ∃ t' ∈ Ioo (0 : ℝ) 1, ψ (t • v) = t' • v := by
  -- For `v = 0` the identity will do.
  rcases eq_or_ne v 0 with rfl | hv
  · exact ⟨Diffeomorph.refl _ _ _, ∅, isCompact_empty, empty_subset _, fun _ _ ↦ rfl,
      fun _ _ ↦ ⟨1 / 2, by norm_num, by simp⟩⟩
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem hU (ball_mem_nhds (0 : E) (norm_pos_iff.2 hv)))
  let ρ : ContDiffBump (0 : E) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hCr : closedBall (0 : E) (r / 2) ⊆ ball 0 r := closedBall_subset_ball (by linarith)
  have hρ₀ (z : E) (hz : z ∉ closedBall (0 : E) (r / 2)) : ρ z = 0 :=
    ρ.zero_of_le_dist (not_le.1 hz).le
  -- For small `ε > 0` the map `z ↦ z + ε ρ(z) • v` is a diffeomorphism.
  have hg : ContDiff ℝ ∞ fun z ↦ ρ z • v := ρ.contDiff.smul contDiff_const
  obtain ⟨C, hC⟩ := hg.lipschitzWith_of_hasCompactSupport ρ.hasCompactSupport.smul_right (by simp)
  obtain ⟨ε, hε, hεC⟩ : ∃ ε : ℝ, 0 < ε ∧ ‖ε‖₊ * C < 1 := by
    refine ⟨((C + 1)⁻¹ : NNReal), by positivity, ?_⟩
    rw [NNReal.nnNorm_eq, inv_mul_lt_iff₀ (by positivity), mul_one]
    exact lt_add_one C
  let ψ := ((lipschitzWith_smul ε).comp hC).idAddDiffeomorph hεC (hg.const_smul ε) (by simp)
  have hψ (z : E) : ψ z = z + ε • ρ z • v :=
    congrFun (LipschitzWith.coe_idAddDiffeomorph _ _ _ _) z
  have hψ₀ (z : E) (hz : z ∉ closedBall (0 : E) (r / 2)) : ψ z = z := by
    rw [hψ, hρ₀ z hz, zero_smul, smul_zero, add_zero]
  refine ⟨ψ, _, isCompact_closedBall _ _, hCr.trans (hrU.trans inter_subset_left), hψ₀,
    fun t ht ↦ ?_⟩
  have hψt : ψ (t • v) = (t + ε * ρ (t • v)) • v := by rw [hψ, smul_smul, ← add_smul]
  have hpos : 0 < t + ε * ρ (t • v) := by
    rcases ht.1.eq_or_lt with rfl | ht₀
    · rw [zero_smul, ρ.one_of_mem_closedBall (mem_closedBall_self ρ.rIn_pos.le)]
      linarith
    · exact add_pos_of_pos_of_nonneg ht₀ (mul_nonneg hε.le ρ.nonneg)
  refine ⟨_, ⟨hpos, ?_⟩, hψt⟩
  by_cases hmem : ψ (t • v) ∈ closedBall (0 : E) (r / 2)
  · -- The image lies in a ball which does not contain `v`.
    have := (hrU (hCr hmem)).2
    rw [hψt, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hpos.le] at this
    exact (mul_lt_iff_lt_one_left (norm_pos_iff.2 hv)).1 this
  · -- The image is not in the support, so the point was not moved.
    have : ψ (t • v) = t • v := ψ.injective (hψ₀ _ hmem)
    rw [hψt] at this
    rw [smul_left_injective ℝ hv this]
    exact ht.2

end TauCeti
