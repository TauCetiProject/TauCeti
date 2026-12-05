/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
public import TauCeti.Geometry.Manifold.ContMDiff.Prod
public import TauCeti.Geometry.Manifold.MFDeriv.Variation
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Energy
public import TauCeti.Geometry.Manifold.Riemannian.VariationField
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The first variation of energy

The *energy* `E(γ) = ½ ∫_a^b ‖γ'(t)‖² dt` of a curve `γ` in a Riemannian manifold between the
parameters `a` and `b` is `TauCeti.Manifold.energy`, defined in
`TauCeti.Geometry.Manifold.Riemannian.Energy`.  A *variation* of `γ` is a two-parameter family
`F` with `F 0 = γ`, with *variation field* `V = TauCeti.Manifold.variationField I F`, the
transverse velocity `V(t) = ∂F/∂s (0, t)`.  This file computes the derivative at `s = 0` of the
energy of the curves `F s`:

`d/ds E(F s) |₀ = ⟪V(b), γ'(b)⟫ - ⟪V(a), γ'(a)⟫ - ∫_a^b ⟪V(t), D_t γ'(t)⟫ dt`,

where `D_t γ'` is the covariant acceleration of `γ` for the Levi-Civita connection.  When the
curves near `s = 0` share the endpoints of `γ`, the boundary terms vanish.  The same formula holds
at every parameter `u` of the family, with `γ = F u` and `V(t) = ∂F/∂s (u, t)`.

The formula holds for a family which is `C²` at the points of `{0} × [a, b]`, for the tangent
bundle of a `C²` manifold carrying a `C¹` Riemannian metric; its integrand is then continuous on
`[a, b]`.  It is the tool for studying the critical points of the energy, the `C^n` curves for which
this derivative vanishes for every `C^n` variation with fixed endpoints
(`TauCeti.Manifold.IsFixedEndpointVariation`), for a regularity `2 ≤ n`.  On a boundaryless
`C^n` manifold, for `2 ≤ n ≤ ∞`, a `C^n` curve is critical exactly when it is a geodesic on
`uIoo a b` (`TauCeti.Geometry.Manifold.Riemannian.Geodesic.FirstVariation`).

## Main definitions and results

* `TauCeti.Manifold.hasDerivAt_energy`: **the first variation formula** for the energy, with
  boundary terms.
* `TauCeti.Manifold.IsFixedEndpointVariation.hasDerivAt_energy`: the first variation formula for a
  `C²` variation with fixed endpoints.
* `TauCeti.Manifold.hasDerivAt_energy_curveVelocity_fst`: the first variation formula at any
  parameter `u` of the family, and `TauCeti.Manifold.eventually_differentiableAt_energy`: the
  energy of `F s` is differentiable for `s` near any parameter `u` at which `F` is `C²` along
  `{u} × [a, b]`.
* `TauCeti.Manifold.continuousAt_inner_variationField_acceleration`: the integrand
  `⟪V(t), D_t γ'(t)⟫` of the first variation formula is continuous where the family is `C²`.
* `TauCeti.Manifold.IsEnergyCritical`: critical points of the energy among `C^n` variations with
  fixed endpoints, which are `C^n` curves by definition; for `2 ≤ n`, criticality is characterized
  through the first variation formula by
  `TauCeti.Manifold.isEnergyCritical_iff_integral_inner_eq_zero`.
* `TauCeti.Manifold.exists_isOpen_prod_contDiffOn_norm_sq_curveVelocity`: the squared speed of a
  `C^n` family `F : P → ℝ → M` over any normed-space parameter is jointly `C^(n-1)` near
  `{w₀} × [a, b]`, the input to differentiating the energy and the length under the integral sign.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 9, §2, Proposition 2.4.
* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton, 1963, §12, the energy
  of a path and its first variation.
* J. M. Lee, *Introduction to Riemannian Manifolds*, GTM 176, 2nd ed., 2018, Ch. 6, the first
  variation formula for length, whose proof follows the same scheme.
-/

public section

open Bundle CovariantDerivative Filter MeasureTheory Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-! ### The first variation of energy -/

variable {F : ℝ → ℝ → M}

/-- The squared speed of a curve of the family, written through the differential of the uncurried
family. -/
private theorem inner_mfderiv_snd_self_eq_norm_sq_curveVelocity
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {F : P → ℝ → M} {s : P} {t : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, P × ℝ) I (fun z : P × ℝ ↦ F z.1 z.2) (s, t)) :
    inner ℝ (mfderiv 𝓘(ℝ, P × ℝ) I (fun z : P × ℝ ↦ F z.1 z.2) (s, t) ((0 : P), (1 : ℝ)))
        (mfderiv 𝓘(ℝ, P × ℝ) I (fun z : P × ℝ ↦ F z.1 z.2) (s, t) ((0 : P), (1 : ℝ))) =
      ‖curveVelocity I (F s) t‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, curveVelocity_eq_mfderiv_snd hf]

/-- The pairing of the variation field with the velocity of the central curve, written through
the differential of the uncurried family. -/
private theorem inner_mfderiv_fst_snd_eq_inner_variationField_curveVelocity {t : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t)) :
    inner ℝ (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t) ((1 : ℝ), (0 : ℝ)))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t) ((0 : ℝ), (1 : ℝ))) =
      inner ℝ (variationField I F t) (curveVelocity I (F 0) t) := by
  rw [variationField_eq_mfderiv hf, curveVelocity_eq_mfderiv_snd hf]

variable [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- **The squared speed is jointly smooth near `{w₀} × [a, b]`.** If the family is `C^n` at every
point of `{w₀} × [a, b]`, for an order `n ≠ ∞` with `m + 1 ≤ n`, and the metric is `C^m`,
then there are open sets `U ∋ w₀` and `V ⊇ [a, b]` such that the family is `C^n` on
`U ×ˢ V` and the squared speed `(w, t) ↦ ‖∂_t F (w, t)‖²` is `C^m` there. -/
theorem exists_isOpen_prod_contDiffOn_norm_sq_curveVelocity
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {F : P → ℝ → M} {w₀ : P}
    {m n : ℕ∞ω} [IsManifold I 1 M] [IsManifold I n M]
    [IsContMDiffRiemannianBundle I m E (fun x : M ↦ TangentSpace I x)]
    (hmn : m + 1 ≤ n) (hn : n ≠ ∞) {a b : ℝ}
    (hF : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, P × ℝ) I n (fun z : P × ℝ ↦ F z.1 z.2) (w₀, t)) :
    ∃ U V, IsOpen U ∧ IsOpen V ∧ w₀ ∈ U ∧ uIcc a b ⊆ V ∧
      ContMDiffOn 𝓘(ℝ, P × ℝ) I n (fun z : P × ℝ ↦ F z.1 z.2) (U ×ˢ V) ∧
      ContDiffOn ℝ m (fun z : P × ℝ ↦ ‖curveVelocity I (F z.1) z.2‖ ^ 2) (U ×ˢ V) := by
  obtain ⟨U, V, hUo, hVo, h0U, hV, hfUV⟩ :=
    TauCeti.exists_isOpen_prod_contMDiffOn isCompact_uIcc hn hF
  have hUVo : IsOpen (U ×ˢ V) := hUo.prod hVo
  refine ⟨U, V, hUo, hVo, h0U, hV, hfUV,
    (hfUV.contDiffOn_inner_mfderiv hmn hUVo (0, 1) (0, 1)).congr fun z hz ↦ ?_⟩
  exact (inner_mfderiv_snd_self_eq_norm_sq_curveVelocity
    ((hfUV.contMDiffAt (hUVo.mem_nhds hz)).mdifferentiableAt
      (ne_of_gt (lt_of_lt_of_le (by simp) hmn)))).symm

/-- **The integrand of the first variation.** At a parameter `t` where the family is `C²`, half
the `s`-derivative at `s = 0` of the squared speed `‖∂_t F (s, t)‖²` is the `t`-derivative of
`⟪∂_s F (0, t), ∂_t F (0, t)⟫ = ⟪V(t), γ'(t)⟫` minus `⟪V(t), D_t γ'(t)⟫`.  This is the pointwise
form of the integration by parts in the first variation formula, with the partial velocities
written through the differential of the uncurried family. -/
private theorem fderiv_inner_mfderiv_fst_eq {t : ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t)) :
    fderiv ℝ (fun z : ℝ × ℝ ↦
        inner ℝ (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ F z.1 z.2) z ((0 : ℝ), (1 : ℝ)))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ F z.1 z.2) z ((0 : ℝ), (1 : ℝ))))
        (0, t) (1, 0) / 2 =
      deriv (fun r ↦
        inner ℝ (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, r) ((1 : ℝ), (0 : ℝ)))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, r) ((0 : ℝ), (1 : ℝ)))) t -
      inner ℝ (variationField I F t)
        (acceleration (leviCivitaConnection I M) (F 0) t) := by
  -- the family is `C²` on the open set `W` of points where it is `C²`, which contains a product
  -- neighbourhood `U ×ˢ V` of `(0, t)`
  have hWo : IsOpen {z : ℝ × ℝ | ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) z} :=
    TauCeti.isOpen_setOfPred_contMDiffAt (by simp)
  have hfW : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2)
      {z : ℝ × ℝ | ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) z} :=
    fun _ hz ↦ hz.contMDiffWithinAt
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp (hWo.mem_nhds hf)
  set G : ℝ × ℝ → ℝ := fun z ↦
    inner ℝ (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ F z.1 z.2) z ((0 : ℝ), (1 : ℝ)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ F z.1 z.2) z ((0 : ℝ), (1 : ℝ)))
  set K : ℝ × ℝ → ℝ := fun z ↦
    inner ℝ (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ F z.1 z.2) z ((1 : ℝ), (0 : ℝ)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ F z.1 z.2) z ((0 : ℝ), (1 : ℝ)))
  have hGz : HasFDerivAt G (fderiv ℝ G (0, t)) (0, t) :=
    (((hfW.contDiffOn_inner_mfderiv (by norm_num) hWo _ _).differentiableOn one_ne_zero _ hf)
      |>.differentiableAt (hWo.mem_nhds hf)).hasFDerivAt
  have hKz : HasFDerivAt K (fderiv ℝ K (0, t)) (0, t) :=
    (((hfW.contDiffOn_inner_mfderiv (by norm_num) hWo _ _).differentiableOn one_ne_zero _ hf)
      |>.differentiableAt (hWo.mem_nhds hf)).hasFDerivAt
  have hpathG : HasDerivAt (fun s : ℝ ↦ (s, t)) ((1 : ℝ), (0 : ℝ)) 0 :=
    (hasDerivAt_id' (x := (0 : ℝ))).prodMk (hasDerivAt_const (0 : ℝ) t)
  have hpathK : HasDerivAt (fun r : ℝ ↦ ((0 : ℝ), r)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id' (x := t))
  have hGs : HasDerivAt (fun s ↦ G (s, t)) (fderiv ℝ G (0, t) (1, 0)) 0 := by
    exact hGz.comp_hasDerivAt (0 : ℝ) hpathG
  have hKt : HasDerivAt (fun r ↦ K (0, r)) (fderiv ℝ K (0, t) (0, 1)) t := by
    exact hKz.comp_hasDerivAt t hpathK
  -- on `U ×ˢ V`, `G` is the squared speed and `K (0, ·)` is `⟪V, γ'⟫`
  have hGeq : (fun s ↦ G (s, t)) =ᶠ[𝓝 0] fun s ↦ ‖curveVelocity I (F s) t‖ ^ 2 := by
    filter_upwards [hU] with s hs
    exact inner_mfderiv_snd_self_eq_norm_sq_curveVelocity
      ((hUV ⟨hs, mem_of_mem_nhds hV⟩ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 _ (s, t)).mdifferentiableAt
        two_ne_zero)
  have hKeq : (fun r ↦ K (0, r)) =ᶠ[𝓝 t]
      fun r ↦ inner ℝ (variationField I F r) (curveVelocity I (F 0) r) := by
    filter_upwards [hV] with r hr
    exact inner_mfderiv_fst_snd_eq_inner_variationField_curveVelocity
      ((hUV ⟨mem_of_mem_nhds hU, hr⟩ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 _ ((0 : ℝ), r))
        |>.mdifferentiableAt two_ne_zero)
  have h1 := hGs.unique ((hasDerivAt_norm_sq_curveVelocity hf).congr_of_eventuallyEq hGeq)
  rw [← variationField_def] at h1
  have h2 := hKt.unique
    ((hasDerivAt_inner_variationField_curveVelocity hf).congr_of_eventuallyEq hKeq)
  rw [h1, hKt.deriv, h2]
  ring

/-- **Continuity of the first-variation integrand.** At a parameter `t` where the family is `C²`,
the integrand `r ↦ ⟪V(r), D_r γ'(r)⟫` of the first variation formula is continuous, where `V` is
the variation field and `D_r γ'` is the covariant acceleration of `γ = F 0`. -/
theorem continuousAt_inner_variationField_acceleration {t : ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t)) :
    ContinuousAt (fun r ↦ inner ℝ (variationField I F r)
      (acceleration (leviCivitaConnection I M) (F 0) r)) t := by
  -- the family is `C²` on an open product neighbourhood `U ×ˢ V` of `(0, t)`
  have hWo : IsOpen {z : ℝ × ℝ | ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) z} :=
    TauCeti.isOpen_setOfPred_contMDiffAt (by simp)
  obtain ⟨U, V, hUo, hVo, h0U, htV, hUV⟩ := isOpen_prod_iff.mp hWo 0 t hf
  have hUVo : IsOpen (U ×ˢ V) := hUo.prod hVo
  have hfUV : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (U ×ˢ V) :=
    fun z hz ↦ (hUV hz).contMDiffWithinAt
  set G : ℝ × ℝ → ℝ := fun z ↦
    inner ℝ (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ F z.1 z.2) z ((0 : ℝ), (1 : ℝ)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ F z.1 z.2) z ((0 : ℝ), (1 : ℝ)))
  set K : ℝ × ℝ → ℝ := fun z ↦
    inner ℝ (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ F z.1 z.2) z ((1 : ℝ), (0 : ℝ)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ F z.1 z.2) z ((0 : ℝ), (1 : ℝ)))
  have hG : ContDiffOn ℝ 1 G (U ×ˢ V) := hfUV.contDiffOn_inner_mfderiv (by norm_num) hUVo _ _
  have hK0 : ContDiffOn ℝ 1 (fun r ↦ K (0, r)) V :=
    (hfUV.contDiffOn_inner_mfderiv (by norm_num) hUVo _ _).comp
      (contDiff_prodMk_right (0 : ℝ)).contDiffOn fun r hr ↦ ⟨h0U, hr⟩
  -- on `V`, the integrand is `d/dr K (0, r) - ½ ∂_s G (0, r)`, which is continuous there
  have hpt : ∀ r ∈ V, fderiv ℝ G (0, r) (1, 0) / 2 =
      deriv (fun r ↦ K (0, r)) r - inner ℝ (variationField I F r)
        (acceleration (leviCivitaConnection I M) (F 0) r) :=
    fun r hr ↦ fderiv_inner_mfderiv_fst_eq (hUV ⟨h0U, hr⟩)
  have hGcont : ContinuousAt (fun r ↦ fderiv ℝ G (0, r) (1, 0)) t :=
    (((hG.continuousOn_fderiv_of_isOpen hUVo le_rfl).continuousAt
      (hUVo.mem_nhds ⟨h0U, htV⟩)).comp (Continuous.prodMk_right (0 : ℝ)).continuousAt).clm_apply
      continuousAt_const
  refine (((hK0.continuousOn_deriv_of_isOpen hVo le_rfl).continuousAt (hVo.mem_nhds htV)).sub
    (hGcont.div_const 2)).congr ?_
  filter_upwards [hVo.mem_nhds htV] with r hr
  simp only [Pi.sub_apply, hpt r hr]
  ring

/-- **The first variation of energy.** Let `F` be a two-parameter family which is `C²` at every
point of `{0} × [a, b]`, with central curve `γ = F 0` and variation field `V`.  Then the energy
of `F s` between `a` and `b` is differentiable at `s = 0`, with derivative

`⟪V(b), γ'(b)⟫ - ⟪V(a), γ'(a)⟫ - ∫_a^b ⟪V(t), D_t γ'(t)⟫ dt`,

where `D_t γ'` is the covariant acceleration of `γ` for the Levi-Civita connection. -/
theorem hasDerivAt_energy {a b : ℝ}
    (hF : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t)) :
    HasDerivAt (fun s ↦ energy I (F s) a b)
      (inner ℝ (variationField I F b) (curveVelocity I (F 0) b) -
        inner ℝ (variationField I F a) (curveVelocity I (F 0) a) -
        ∫ t in a..b, inner ℝ (variationField I F t)
          (acceleration (leviCivitaConnection I M) (F 0) t)) 0 := by
  obtain ⟨U, V, hUo, hVo, h0U, hV, hfUV⟩ :=
    TauCeti.exists_isOpen_prod_contMDiffOn isCompact_uIcc (by simp) hF
  have hUVo : IsOpen (U ×ˢ V) := hUo.prod hVo
  have hsurf : ∀ {s t : ℝ}, s ∈ U → t ∈ V →
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (s, t) :=
    fun hs ht ↦ hfUV.contMDiffAt (hUVo.mem_nhds ⟨hs, ht⟩)
  -- The squared speed `G` and the inner product `K` of the partial velocities, as jointly `C¹`
  -- functions of `(s, t)` on `U ×ˢ V`.
  set G : ℝ × ℝ → ℝ := fun z ↦
    inner ℝ (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ F z.1 z.2) z ((0 : ℝ), (1 : ℝ)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ F z.1 z.2) z ((0 : ℝ), (1 : ℝ)))
  set K : ℝ × ℝ → ℝ := fun z ↦
    inner ℝ (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ F z.1 z.2) z ((1 : ℝ), (0 : ℝ)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ F z.1 z.2) z ((0 : ℝ), (1 : ℝ)))
  have hG : ContDiffOn ℝ 1 G (U ×ˢ V) := hfUV.contDiffOn_inner_mfderiv (by norm_num) hUVo _ _
  have hK0 : ContDiffOn ℝ 1 (fun r ↦ K (0, r)) V :=
    (hfUV.contDiffOn_inner_mfderiv (by norm_num) hUVo _ _).comp
      (contDiff_prodMk_right (0 : ℝ)).contDiffOn fun r hr ↦ ⟨h0U, hr⟩
  have hGeq : ∀ {s t : ℝ}, s ∈ U → t ∈ V → G (s, t) = ‖curveVelocity I (F s) t‖ ^ 2 :=
    fun hs ht ↦ inner_mfderiv_snd_self_eq_norm_sq_curveVelocity
      ((hsurf hs ht).mdifferentiableAt two_ne_zero)
  have hKeq : ∀ t ∈ V, K (0, t) = inner ℝ (variationField I F t) (curveVelocity I (F 0) t) :=
    fun t ht ↦ inner_mfderiv_fst_snd_eq_inner_variationField_curveVelocity
      ((hsurf h0U ht).mdifferentiableAt two_ne_zero)
  -- Differentiation under the integral sign: near `s = 0` the energy is `½ ∫ G (s, t) dt`.
  have henergy : (fun s ↦ energy I (F s) a b) =ᶠ[𝓝 0] fun s ↦ (∫ t in a..b, G (s, t)) / 2 := by
    filter_upwards [hUo.mem_nhds h0U] with s hs
    rw [energy_def]
    congr 1
    exact intervalIntegral.integral_congr fun t ht ↦ (hGeq hs (hV ht)).symm
  obtain ⟨_, hGderiv⟩ := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hUVo hG
    (prod_mono (singleton_subset_iff.mpr h0U) hV)
  have hmain : HasDerivAt (fun s ↦ energy I (F s) a b)
      ((∫ t in a..b, fderiv ℝ G (0, t) (1, 0)) / 2) 0 :=
    (hGderiv.div_const 2).congr_of_eventuallyEq henergy
  -- Pointwise on `V`, the integrand is `d/dt K (0, t) - ⟪V(t), D_t γ'(t)⟫`; both terms are
  -- continuous on `V`, and the fundamental theorem of calculus evaluates the first at the
  -- endpoints.
  have hpt : ∀ t ∈ V, fderiv ℝ G (0, t) (1, 0) / 2 =
      deriv (fun r ↦ K (0, r)) t - inner ℝ (variationField I F t)
        (acceleration (leviCivitaConnection I M) (F 0) t) :=
    fun t ht ↦ fderiv_inner_mfderiv_fst_eq (hsurf h0U ht)
  have hK0cont : ContinuousOn (deriv fun r ↦ K (0, r)) V :=
    hK0.continuousOn_deriv_of_isOpen hVo le_rfl
  have hK'int : IntervalIntegrable (deriv fun r ↦ K (0, r)) volume a b :=
    (hK0cont.mono hV).intervalIntegrable
  have hVAint : IntervalIntegrable (fun t ↦ inner ℝ (variationField I F t)
      (acceleration (leviCivitaConnection I M) (F 0) t)) volume a b :=
    ContinuousOn.intervalIntegrable fun t ht ↦
      (continuousAt_inner_variationField_acceleration (hF t ht)).continuousWithinAt
  have hFTC : ∫ t in a..b, deriv (fun r ↦ K (0, r)) t = K (0, b) - K (0, a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ ((hK0.differentiableOn one_ne_zero t (hV ht)).differentiableAt
        (hVo.mem_nhds (hV ht))).hasDerivAt) hK'int
  refine hmain.congr_deriv ?_
  calc (∫ t in a..b, fderiv ℝ G (0, t) (1, 0)) / 2
      = ∫ t in a..b, fderiv ℝ G (0, t) (1, 0) / 2 := (intervalIntegral.integral_div 2 _).symm
    _ = ∫ t in a..b, (deriv (fun r ↦ K (0, r)) t - inner ℝ (variationField I F t)
          (acceleration (leviCivitaConnection I M) (F 0) t)) :=
        intervalIntegral.integral_congr fun t ht ↦ hpt t (hV ht)
    _ = (∫ t in a..b, deriv (fun r ↦ K (0, r)) t) -
          ∫ t in a..b, inner ℝ (variationField I F t)
            (acceleration (leviCivitaConnection I M) (F 0) t) :=
        intervalIntegral.integral_sub hK'int hVAint
    _ = _ := by rw [hFTC, hKeq b (hV right_mem_uIcc), hKeq a (hV left_mem_uIcc)]

/-- **The first variation of energy for a variation with fixed endpoints.** For a `C²` variation
`F` of `γ = F 0` with fixed endpoints between `a` and `b`, the derivative at `s = 0` of the energy
is `-∫_a^b ⟪V(t), D_t γ'(t)⟫ dt`. -/
theorem IsFixedEndpointVariation.hasDerivAt_energy {a b : ℝ}
    (hF : IsFixedEndpointVariation I 2 F a b) :
    HasDerivAt (fun s ↦ energy I (F s) a b)
      (-∫ t in a..b, inner ℝ (variationField I F t)
        (acceleration (leviCivitaConnection I M) (F 0) t)) 0 := by
  refine (TauCeti.Manifold.hasDerivAt_energy hF.contMDiffAt).congr_deriv ?_
  rw [hF.variationField_left_eq_zero, hF.variationField_right_eq_zero, inner_zero_left,
    inner_zero_left]
  ring

/-- **The first variation of energy at any parameter of the family.** Let `F` be a two-parameter
family which is `C²` at every point of `{u} × [a, b]`, and let `γ = F u`. Then the energy of
`F s` between `a` and `b` is differentiable at `s = u`, with derivative

`⟪W(b), γ'(b)⟫ - ⟪W(a), γ'(a)⟫ - ∫_a^b ⟪W(t), D_t γ'(t)⟫ dt`,

where `W(t) = ∂F/∂s (u, t)` is the velocity at `u` of the transverse curve `q ↦ F q t`. For
`u = 0`, `W` is the variation field and this is `TauCeti.Manifold.hasDerivAt_energy`. -/
theorem hasDerivAt_energy_curveVelocity_fst {a b u : ℝ}
    (hF : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (u, t)) :
    HasDerivAt (fun s ↦ energy I (F s) a b)
      (inner ℝ (curveVelocity I (fun q ↦ F q b) u) (curveVelocity I (F u) b) -
        inner ℝ (curveVelocity I (fun q ↦ F q a) u) (curveVelocity I (F u) a) -
        ∫ t in a..b, inner ℝ (curveVelocity I (fun q ↦ F q t) u)
          (acceleration (leviCivitaConnection I M) (F u) t)) u := by
  have hG (t : ℝ) (ht : t ∈ uIcc a b) :
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F (u + z.1) z.2) (0, t) :=
    (hF t ht).comp_of_eq
      ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contMDiff.contMDiffAt (by simp)
  have hW (t : ℝ) (ht : t ∈ uIcc a b) :
      variationField I (fun r ↦ F (u + r)) t = curveVelocity I (fun q ↦ F q t) (u + 0) := by
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun q ↦ F q t) (u + 0) := by
      rw [add_zero]
      exact ((hF t ht).comp u (contDiff_prodMk_left t).contMDiff.contMDiffAt).mdifferentiableAt
        two_ne_zero
    rw [variationField_apply]
    exact (curveVelocity_comp ((hasDerivAt_id' (0 : ℝ)).const_add u) hd).trans (one_smul ℝ _)
  have h := hasDerivAt_energy (F := fun r ↦ F (u + r)) hG
  beta_reduce at h
  rw [hW b right_mem_uIcc, hW a left_mem_uIcc,
    intervalIntegral.integral_congr fun t ht ↦ congrArg (fun v ↦ inner ℝ v
      (acceleration (leviCivitaConnection I M) (F (u + 0)) t)) (hW t ht), add_zero] at h
  convert h.comp_of_eq u ((hasDerivAt_id u).sub_const u) (sub_self u).symm using 1
  · funext s
    simp only [Function.comp_apply, id_eq, add_sub_cancel]
  · rw [mul_one]

/-- If a two-parameter family is `C²` at every point of `{u} × [a, b]`, then the energy of `F s`
between `a` and `b` is differentiable at every `s` near `u`. -/
theorem eventually_differentiableAt_energy {a b u : ℝ}
    (hF : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (u, t)) :
    ∀ᶠ s in 𝓝 u, DifferentiableAt ℝ (fun s ↦ energy I (F s) a b) s := by
  obtain ⟨U, V, hUo, hVo, huU, hV, hFUV⟩ :=
    TauCeti.exists_isOpen_prod_contMDiffOn isCompact_uIcc (by simp) hF
  filter_upwards [hUo.mem_nhds huU] with s hs
  exact (hasDerivAt_energy_curveVelocity_fst fun t ht ↦
    hFUV.contMDiffAt ((hUo.prod hVo).mem_nhds ⟨hs, hV ht⟩)).differentiableAt

/-! ### Critical points of the energy -/

section Critical

variable (I) in
/-- A curve `γ` is a **critical point of the energy among `C^n` variations** between the
parameters `a` and `b` when it is `C^n` at every point of `[a, b]` and every `C^n` variation of
`γ` with fixed endpoints leaves the energy stationary to first order: for every `C^n`
fixed-endpoint variation `F` between `a` and `b` (`TauCeti.Manifold.IsFixedEndpointVariation`)
with `F 0 = γ`, the energy of `F s` between `a` and `b` has derivative `0` at `s = 0`.  The
regularity of `γ` is part of the definition: a curve which is not `C^n` on `[a, b]` admits no such
variation, and is not critical.

The regularity `n` is meant to be at least `2`, where the first variation formula applies; the
usual notion is `n = ∞`, criticality of a smooth curve among smooth variations.  On a
boundaryless `C^n` manifold, for `2 ≤ n ≤ ∞`, a curve which is `C^n` on `[a, b]` is critical
exactly when it is a geodesic; this is `TauCeti.Manifold.isEnergyCritical_iff_isGeodesicCurveOn`
in `TauCeti.Geometry.Manifold.Riemannian.Geodesic.FirstVariation`.  Hence, on a boundaryless
`C^n` manifold with `n ≤ ∞`, criticality among `C^m` variations is the same for every
`2 ≤ m ≤ n`, for curves which are `C^n` on `[a, b]`; it is not independent of the regularity in
general, since it requires `γ` itself to be `C^m`. -/
structure IsEnergyCritical (n : WithTop ℕ∞) (γ : ℝ → M) (a b : ℝ) : Prop where
  /-- A critical point of the energy among `C^n` variations is `C^n` at every point of
  `[a, b]`. -/
  contMDiffAt : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ t
  /-- The energy of a `C^n` fixed-endpoint variation of a critical point has derivative `0` at
  `s = 0`. -/
  hasDerivAt : ∀ {F : ℝ → ℝ → M}, F 0 = γ → IsFixedEndpointVariation I n F a b →
    HasDerivAt (fun s ↦ energy I (F s) a b) 0 0

variable {n : WithTop ℕ∞} {γ : ℝ → M} {a b : ℝ}

/-- **Criticality through the first variation formula.** For `2 ≤ n`, a curve `γ` which is `C^n`
at every point of `[a, b]` is a critical point of the energy among `C^n` variations between `a`
and `b` exactly when `∫_a^b ⟪V(t), D_t γ'(t)⟫ dt = 0` for the variation field `V` of every `C^n`
variation `F` of `γ = F 0` with fixed endpoints between `a` and `b`. -/
theorem isEnergyCritical_iff_integral_inner_eq_zero (hn : 2 ≤ n)
    (hγ : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ t) :
    IsEnergyCritical I n γ a b ↔ ∀ F : ℝ → ℝ → M, F 0 = γ → IsFixedEndpointVariation I n F a b →
      ∫ t in a..b, inner ℝ (variationField I F t)
        (acceleration (leviCivitaConnection I M) (F 0) t) = 0 := by
  refine ⟨fun h F hF0 hF ↦ ?_, fun h ↦ ⟨hγ, fun {F} hF0 hF ↦ ?_⟩⟩
  · exact neg_eq_zero.mp ((hF.of_le hn).hasDerivAt_energy.unique (h.hasDerivAt hF0 hF))
  · simpa only [h F hF0 hF, neg_zero] using (hF.of_le hn).hasDerivAt_energy

end Critical

end TauCeti.Manifold

end
