/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Operations
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Growth
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.MahlerCriterion.Reduction

/-!
# Theta kernels and their moderate growth

Let `E` be a CM field and `S`, `T` hermitian spaces with adelic frames of signs `s` and `t`, with
adelic unitary groups `G(s)`, `G(t)` and rational points `Γ_S`, `Γ_T`. A *theta kernel* for `S`
and `T` on a complex normed space `X` is a representation `ω` of `G(s) × G(t)` on `X` whose action
`(p, φ) ↦ ω p φ` is jointly continuous (a `TauCeti.ContinuousRep`), together with a continuous
linear form `θ` such that `θ (ω (γ g, γ' h) φ) = θ (ω (g, h) φ)` for `γ ∈ Γ_S` and `γ' ∈ Γ_T`.

Joint continuity of the action bounds the operators `ω p` uniformly on compact sets, without
completeness of `X`. Reduction theory writes a rational translate `γ h` as a point of a compact
set times at most `log₂ ht_T(h)` archimedean points from a fixed compact set, which bounds
`‖ω (g₀, γ h)‖` by `(2 ht_T(h)) ^ a` for all large `a`. With the invariance of `θ`, the kernel
`θ (ω (g, h) φ)` then grows at most like `‖φ‖ (ht_S(g) ht_T(h)) ^ A`.

## Main definitions

* `TauCeti.FramedHermitianSpace.ThetaKernel S T X`: a theta kernel for `S` and `T` on `X`.
* `TauCeti.FramedHermitianSpace.ThetaKernel.swap`: the kernel for `T` and `S`, with the two groups
  exchanged.

## Main results

* `TauCeti.FramedHermitianSpace.ThetaKernel.eventually_exists_norm_omega_le_two_pow_mul_height_pow`:
  for fixed `g₀` and all large `a`, every `h` has `γ ∈ Γ_T` with
  `‖ω (g₀, γ h)‖ ≤ 2 ^ a ht_T(h) ^ a`.
* `TauCeti.FramedHermitianSpace.ThetaKernel.exists_norm_theta_omega_le`: moderate growth,
  `|θ (ω (g, h) φ)| ≤ C ‖φ‖ (ht_S(g) ht_T(h)) ^ A`.
* `TauCeti.FramedHermitianSpace.ThetaKernel.hasModerateGrowth_theta_omega`: for fixed `h` and `φ`,
  the kernel has moderate growth on `G(s)`.

## Attribution

Ported from `New.ThetaKernel` in `src/Lib/Adelic/AutomorphicForms/Basic.lean` and from
`New.ThetaKernel.exists_norm_le_of_isCompact`,
`New.ThetaKernel.eventually_exists_norm_omega_le_mul_height_pow`, `New.ThetaKernel.swap`,
`New.ThetaKernel.moderate_growth` and `New.ThetaKernel.isModerate` in
`src/Lib/Weil/DualPair/ThetaLiftConvergence.lean`, of leanprover-community/riemann-hypothesis at
`bc0e48a9c6` (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended
from https://github.com/lsernau/grh-lean).
-/

public section

noncomputable section

open Filter NumberField Topology

namespace TauCeti.FramedHermitianSpace

variable {E ι κ : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {s : ι → ℤˣ} {t : κ → ℤˣ}

/-- A **theta kernel** `(g, h, φ) ↦ θ (ω (g, h) φ)` for hermitian spaces `S` and `T` on a complex
normed space `X`: a representation `ω` of `G(s) × G(t)` on `X` with jointly continuous action and
a continuous linear form `θ` on `X`, such that the kernel is left invariant under the rational
points `Γ_S × Γ_T`. -/
structure ThetaKernel (S : FramedHermitianSpace E s) (T : FramedHermitianSpace E t) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℂ X] where
  /-- The jointly continuous representation of `G(s) × G(t)` on `X`. -/
  ω : ContinuousRep (adelicUnitaryGroup E s × adelicUnitaryGroup E t) ℂ X
  /-- The linear form `θ` on `X`. -/
  θ : X →L[ℂ] ℂ
  /-- The kernel is invariant under left multiplication by rational points of both groups. -/
  theta_rationalPoints_mul : ∀ γ ∈ S.rationalPoints, ∀ γ' ∈ T.rationalPoints,
    ∀ (g : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E t) (φ : X),
      θ (ω (γ * g, γ' * h) φ) = θ (ω (g, h) φ)

namespace ThetaKernel

variable {S : FramedHermitianSpace E s} {T : FramedHermitianSpace E t} {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] (Θ : ThetaKernel S T X)

/-- The theta kernel for `T` and `S`: the representation `(h, g) ↦ ω (g, h)` with the same linear
form `θ`. -/
@[expose]
def swap : ThetaKernel T S X where
  ω := Θ.ω.res (ContinuousMonoidHom.swap _ _)
  θ := Θ.θ
  theta_rationalPoints_mul γ hγ γ' hγ' h g φ := by
    simpa using Θ.theta_rationalPoints_mul γ' hγ' γ hγ g h φ

@[simp]
theorem swap_omega_apply (p : adelicUnitaryGroup E t × adelicUnitaryGroup E s) :
    Θ.swap.ω p = Θ.ω (p.2, p.1) := by
  simp [swap]

@[simp]
theorem swap_theta : Θ.swap.θ = Θ.θ :=
  (rfl)

/-- **Local uniform boundedness.** The operators `ω p` are uniformly bounded for `p` in a compact
subset of `G(s) × G(t)`. This follows from joint continuity of the action, without completeness
of `X`. -/
theorem exists_norm_omega_le_of_isCompact
    {K : Set (adelicUnitaryGroup E s × adelicUnitaryGroup E t)} (hK : IsCompact K) :
    ∃ C : ℝ, ∀ p ∈ K, ‖Θ.ω.toContRepresentation p‖ ≤ C := by
  -- Joint continuity at the points `(0, p)` and compactness of `K` give `ε > 0` with
  -- `‖ω p φ‖ < 1` for all `p ∈ K` and `‖φ‖ < ε`; rescaling then bounds `‖ω p‖` by `2 / ε`.
  have hev : ∀ᶠ φ in 𝓝 (0 : X), ∀ p ∈ K, ‖Θ.ω p φ‖ < 1 :=
    hK.eventually_forall_of_forall_eventually fun p _ ↦ by
      have hlim := ((Θ.ω.continuous_action.comp continuous_swap).tendsto (0, p)).norm
      simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap,
        ContinuousRep.coe_toRepresentation, map_zero, norm_zero] at hlim
      exact hlim.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨2 / ε, fun p hp ↦ ContinuousLinearMap.opNorm_le_of_shell hε (by positivity)
    (c := (2 : ℂ)) (by norm_num) fun φ hφε hφ ↦ ?_⟩
  rw [Complex.norm_ofNat, div_le_iff₀ two_pos] at hφε
  rw [ContinuousRep.toContRepresentation_apply]
  refine (hball (by simpa using hφ) p hp).le.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hε]
  linarith

/-- **Bounds along reduction.** Fix `g₀ ∈ G(s)`. For all large `a`, every `h ∈ G(t)` has a
rational point `γ ∈ Γ_T` with `‖ω (g₀, γ h)‖ ≤ 2 ^ a ht_T(h) ^ a`. -/
theorem eventually_exists_norm_omega_le_two_pow_mul_height_pow (g₀ : adelicUnitaryGroup E s) :
    ∀ᶠ a : ℕ in atTop, ∀ h : adelicUnitaryGroup E t, ∃ γ ∈ T.rationalPoints,
      ‖Θ.ω.toContRepresentation (g₀, γ * h)‖ ≤ 2 ^ a * T.height h ^ a := by
  -- Write `γ h = z k₁ ⋯ k_m` with `z` in a compact set `Ω` and archimedean `kᵢ` of norm at most
  -- `2`, where `2 ^ m ≤ ht_T(h)`. Each of the `m + 1` factors acts with norm at most `2 ^ a`.
  obtain ⟨Ω, hΩ, hred⟩ := T.exists_isCompact_forall_exists_rationalPoints_mul_mul_inv_mem
  obtain ⟨C, hC⟩ := Θ.exists_norm_omega_le_of_isCompact <|
    ((isCompact_singleton (x := g₀)).insert 1).prod
      (hΩ.union (isCompact_setOf_finitePart_eq_one_and_norm_archMatrixAt_le E t 2))
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop C]
    with a ha h
  obtain ⟨γ, hγ, l, hl, hlen, hmem⟩ := hred h
  set ρ := Θ.ω.toContRepresentation
  -- `ω (1, ∏ l)` is the product of the factors `ω (1, k)`, each of norm at most `2 ^ a`.
  let f := ρ.toMonoidHom.comp (MonoidHom.inr (adelicUnitaryGroup E s) (adelicUnitaryGroup E t))
  have hprod : ‖ρ (1, l.prod)‖ ≤ (2 ^ a) ^ l.length := by
    rcases eq_or_ne l [] with rfl | hne
    · rw [List.prod_nil, Prod.mk_one_one, map_one]
      exact ContinuousLinearMap.norm_id_le
    refine (map_list_prod f l ▸ List.norm_prod_le' (by simpa using hne)).trans ?_
    rw [List.map_map]
    refine (List.prod_map_le_prod_map₀ _ (fun _ ↦ (2 : ℝ) ^ a) (fun _ _ ↦ norm_nonneg _)
      fun k hk ↦ (hC _ ⟨by simp, Or.inr (hl k hk)⟩).trans ha).trans_eq ?_
    simp [List.map_const', List.prod_replicate]
  refine ⟨γ, hγ, ?_⟩
  have hz : ‖ρ (g₀, γ * h * l.prod⁻¹)‖ ≤ 2 ^ a :=
    (hC _ ⟨by simp, Or.inl hmem⟩).trans ha
  calc ‖ρ (g₀, γ * h)‖ = ‖ρ (g₀, γ * h * l.prod⁻¹) * ρ (1, l.prod)‖ := by
        rw [← map_mul, Prod.mk_mul_mk, mul_one, inv_mul_cancel_right]
    _ ≤ 2 ^ a * (2 ^ a) ^ l.length :=
        (norm_mul_le _ _).trans (mul_le_mul hz hprod (norm_nonneg _) (by positivity))
    _ = 2 ^ a * (2 ^ l.length) ^ a := by ring
    _ ≤ 2 ^ a * T.height h ^ a := by gcongr

/-- **Moderate growth of theta kernels.** There are `C` and `A` with
`|θ (ω (g, h) φ)| ≤ C ‖φ‖ (ht_S(g) ht_T(h)) ^ A` for all `g`, `h` and `φ`. -/
theorem exists_norm_theta_omega_le :
    ∃ (C : ℝ) (A : ℕ), ∀ (g : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E t) (φ : X),
      ‖Θ.θ (Θ.ω (g, h) φ)‖ ≤ C * ‖φ‖ * (S.height g * T.height h) ^ A := by
  -- Reduce both variables with one exponent `A`: the kernel is unchanged under a rational pair
  -- `(γ, δ)`, and `ω (γ g, δ h) = ω (γ g, 1) ω (1, δ h)`.
  obtain ⟨A, hleft, hright⟩ :=
    ((Θ.swap.eventually_exists_norm_omega_le_two_pow_mul_height_pow 1).and
      (Θ.eventually_exists_norm_omega_le_two_pow_mul_height_pow 1)).exists
  refine ⟨‖Θ.θ‖ * 2 ^ A * 2 ^ A, A, fun g h φ ↦ ?_⟩
  obtain ⟨γ, hγ, hγ_le⟩ := hleft g
  obtain ⟨δ, hδ, hδ_le⟩ := hright h
  set ρ := Θ.ω.toContRepresentation
  have hswap : Θ.swap.ω.toContRepresentation (1, γ * g) = ρ (γ * g, 1) := by
    ext φ
    simp [ρ]
  rw [hswap] at hγ_le
  calc ‖Θ.θ (Θ.ω (g, h) φ)‖ = ‖Θ.θ ((ρ (γ * g, 1) * ρ (1, δ * h)) φ)‖ := by
        rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul, ContinuousRep.toContRepresentation_apply,
          Θ.theta_rationalPoints_mul γ hγ δ hδ]
    _ ≤ ‖Θ.θ‖ * ((2 ^ A * S.height g ^ A) * (2 ^ A * T.height h ^ A) * ‖φ‖) := by
        refine (Θ.θ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        exact ((ρ (γ * g, 1) * ρ (1, δ * h)).le_opNorm φ).trans
          (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
            (mul_le_mul hγ_le hδ_le (norm_nonneg _)
              (mul_nonneg (by positivity) (pow_nonneg (S.height_pos g).le A)))) (norm_nonneg _))
    _ = ‖Θ.θ‖ * 2 ^ A * 2 ^ A * ‖φ‖ * (S.height g * T.height h) ^ A := by ring

/-- For fixed `h` and `φ`, the kernel `g ↦ θ (ω (g, h) φ)` has moderate growth on `G(s)`. -/
theorem hasModerateGrowth_theta_omega (φ : X) (h : adelicUnitaryGroup E t) :
    S.HasModerateGrowth fun g ↦ Θ.θ (Θ.ω (g, h) φ) := by
  obtain ⟨C, A, hgrowth⟩ := Θ.exists_norm_theta_omega_le
  exact S.hasModerateGrowth_iff.2
    ⟨C * ‖φ‖ * T.height h ^ A, A, fun g ↦ (hgrowth g h φ).trans_eq (by ring)⟩

end ThetaKernel

end TauCeti.FramedHermitianSpace
