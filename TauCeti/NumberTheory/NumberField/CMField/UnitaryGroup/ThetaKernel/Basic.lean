/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Operations
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Growth
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.MahlerCriterion.Reduction
import TauCeti.RepresentationTheory.Continuous.StronglyContinuous

/-!
# Theta kernels and their moderate growth

Let `E` be a CM field and `S`, `T` hermitian spaces with adelic frames of signs `s` and `t`, with
adelic unitary groups `G(s)`, `G(t)` and rational points `Γ_S`, `Γ_T`. A *theta kernel* for `S`
and `T` on a complex normed space `X` is a representation `ω` of `G(s) × G(t)` on `X` whose action
`(p, φ) ↦ ω p φ` is jointly continuous (a `TauCeti.ContinuousRep`), together with a continuous
linear form `θ` such that `θ (ω (γ g, γ' h) φ) = θ (ω (g, h) φ)` for `γ ∈ Γ_S` and `γ' ∈ Γ_T`.

Joint continuity of the action bounds the operators `ω p` uniformly on compact sets, without
completeness of `X` (`ContRepresentation.exists_norm_le_of_isCompact_of_continuous_apply_prod`).
Reduction theory writes a rational translate `γ h` as a point of a compact set times at most
`log₂ ht_T(h)` archimedean points from a fixed compact set, which bounds `‖ω (g₀, γ h)‖` by
`(2 ht_T(h)) ^ a` for all large `a`; this uses only the joint continuity of `ω`. With the
invariance of `θ`, the kernel `θ (ω (g, h) φ)` then grows at most like `‖φ‖ (ht_S(g) ht_T(h)) ^ A`.

## Main definitions

* `TauCeti.FramedHermitianSpace.ThetaKernel S T X`: a theta kernel for `S` and `T` on `X`.
* `TauCeti.FramedHermitianSpace.ThetaKernel.swap`: the kernel for `T` and `S`, with the two groups
  exchanged; `TauCeti.FramedHermitianSpace.ThetaKernel.swap_swap` says it is an involution.

## Main results

* `TauCeti.FramedHermitianSpace.eventually_exists_norm_le_two_pow_mul_height_pow`:
  for a jointly continuous representation `ρ` of `G(s) × G(t)`, fixed `g₀` and all large `a`,
  every `h` has `γ ∈ Γ_T` with `‖ρ (g₀, γ h)‖ ≤ 2 ^ a ht_T(h) ^ a`; for instance for the Weil
  representation `ω_{a,b}` of a pair (`TauCeti.WeilData.pairWeilRep`), with no theta functional.
* `TauCeti.FramedHermitianSpace.ThetaKernel.exists_norm_theta_omega_le`: moderate growth,
  `|θ (ω (g, h) φ)| ≤ C ‖φ‖ (ht_S(g) ht_T(h)) ^ A`.
* `TauCeti.FramedHermitianSpace.ThetaKernel.hasModerateGrowth_theta_omega`: for fixed `h` and `φ`,
  the kernel has moderate growth on `G(s)`.
* `TauCeti.FramedHermitianSpace.ThetaKernel.isAutomorphicFunction_theta_omega`: for fixed `h` and
  `φ`, the kernel is an automorphic function on `G(s)`.

## Attribution

Ported from `New.ThetaKernel` in `src/Lib/Adelic/AutomorphicForms/Basic.lean` and from
`New.ThetaKernel.eventually_exists_norm_omega_le_mul_height_pow`, `New.ThetaKernel.swap`,
`New.ThetaKernel.moderate_growth` and `New.ThetaKernel.isModerate` in
`src/Lib/Weil/DualPair/ThetaLiftConvergence.lean`, and, for the bound for representations without
a theta functional, from `New.exists_mem_norm_pairWeil_le_mul_height_pow` in
`src/Lib/Weil/DualPair/ThetaIntegrals.lean`, of leanprover-community/riemann-hypothesis at
`bc0e48a9c6` (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended
from https://github.com/lsernau/grh-lean).
-/

public section

noncomputable section

open Filter NumberField Topology

namespace TauCeti.FramedHermitianSpace

variable {E ι κ : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {s : ι → ℤˣ} {t : κ → ℤˣ}

/-- **Bounds along reduction.** Let `ρ` be a representation of `G(s) × G(t)` on `X` with jointly
continuous action, and fix `g₀ ∈ G(s)`. For all large `a`, every `h ∈ G(t)` has a rational point
`γ ∈ Γ_T` with `‖ρ (g₀, γ h)‖ ≤ 2 ^ a ht_T(h) ^ a`. -/
theorem eventually_exists_norm_le_two_pow_mul_height_pow
    (T : FramedHermitianSpace E t) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (ρ : ContinuousRep (adelicUnitaryGroup E s × adelicUnitaryGroup E t) ℂ X)
    (g₀ : adelicUnitaryGroup E s) :
    ∀ᶠ a : ℕ in atTop, ∀ h : adelicUnitaryGroup E t, ∃ γ ∈ T.rationalPoints,
      ‖ρ.toContRepresentation (g₀, γ * h)‖ ≤ 2 ^ a * T.height h ^ a := by
  -- Write `γ h = z k₁ ⋯ k_m` with `z` in a compact set `Ω` and archimedean `kᵢ` of norm at most
  -- `2`, where `2 ^ m ≤ ht_T(h)`. Each of the `m + 1` factors acts with norm at most `2 ^ a`.
  obtain ⟨Ω, hΩ, hred⟩ := T.exists_isCompact_forall_exists_rationalPoints_mul_mul_inv_mem
  obtain ⟨C, hC⟩ := ρ.toContRepresentation.exists_norm_le_of_isCompact_of_continuous_apply_prod
    (by simpa using ρ.continuous_action) <| ((isCompact_singleton (x := g₀)).insert 1).prod
      (hΩ.union (isCompact_setOf_finitePart_eq_one_and_norm_archMatrixAt_le E t 2))
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop C]
    with a ha h
  obtain ⟨γ, hγ, l, hl, hlen, hmem⟩ := hred h
  set π := ρ.toContRepresentation
  -- `π (1, ∏ l)` is the product of the factors `π (1, k)`, each of norm at most `2 ^ a`.
  let f := π.toMonoidHom.comp (MonoidHom.inr (adelicUnitaryGroup E s) (adelicUnitaryGroup E t))
  have hprod : ‖π (1, l.prod)‖ ≤ (2 ^ a) ^ l.length := by
    rcases eq_or_ne l [] with rfl | hne
    · rw [List.prod_nil, Prod.mk_one_one, map_one]
      exact ContinuousLinearMap.norm_id_le
    refine (map_list_prod f l ▸ List.norm_prod_le' (by simpa using hne)).trans ?_
    rw [List.map_map]
    refine (List.prod_map_le_prod_map₀ _ (fun _ ↦ (2 : ℝ) ^ a) (fun _ _ ↦ norm_nonneg _)
      fun k hk ↦ (hC _ ⟨by simp, Or.inr (hl k hk)⟩).trans ha).trans_eq ?_
    simp [List.map_const', List.prod_replicate]
  refine ⟨γ, hγ, ?_⟩
  have hz : ‖π (g₀, γ * h * l.prod⁻¹)‖ ≤ 2 ^ a :=
    (hC _ ⟨by simp, Or.inl hmem⟩).trans ha
  calc ‖π (g₀, γ * h)‖ = ‖π (g₀, γ * h * l.prod⁻¹) * π (1, l.prod)‖ := by
        rw [← map_mul, Prod.mk_mul_mk, mul_one, inv_mul_cancel_right]
    _ ≤ 2 ^ a * (2 ^ a) ^ l.length :=
        (norm_mul_le _ _).trans (mul_le_mul hz hprod (norm_nonneg _) (by positivity))
    _ = 2 ^ a * (2 ^ l.length) ^ a := by ring
    _ ≤ 2 ^ a * T.height h ^ a := by gcongr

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

/-- Two theta kernels with the same representation and the same linear form are equal. -/
@[ext]
theorem ext {Θ Θ' : ThetaKernel S T X} (hω : Θ.ω = Θ'.ω) (hθ : Θ.θ = Θ'.θ) : Θ = Θ' := by
  cases Θ
  cases Θ'
  subst hω hθ
  rfl

/-- The theta kernel for `T` and `S`: the representation `(h, g) ↦ ω (g, h)` with the same linear
form `θ`. -/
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

/-- Swapping twice gives back the original kernel. -/
@[simp]
theorem swap_swap : Θ.swap.swap = Θ := by
  ext : 1
  · ext p φ
    simp
  · simp

/-- **Moderate growth of theta kernels.** There are `C` and `A` with
`|θ (ω (g, h) φ)| ≤ C ‖φ‖ (ht_S(g) ht_T(h)) ^ A` for all `g`, `h` and `φ`. -/
theorem exists_norm_theta_omega_le :
    ∃ (C : ℝ) (A : ℕ), ∀ (g : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E t) (φ : X),
      ‖Θ.θ (Θ.ω (g, h) φ)‖ ≤ C * ‖φ‖ * (S.height g * T.height h) ^ A := by
  -- Reduce both variables with one exponent `A`: the kernel is unchanged under a rational pair
  -- `(γ, δ)`, and `ω (γ g, δ h) = ω (γ g, 1) ω (1, δ h)`.
  obtain ⟨A, hleft, hright⟩ :=
    ((S.eventually_exists_norm_le_two_pow_mul_height_pow Θ.swap.ω 1).and
      (T.eventually_exists_norm_le_two_pow_mul_height_pow Θ.ω 1)).exists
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

/-- The kernel is left invariant under the rational points of `S` alone. -/
theorem theta_omega_rationalPoints_mul {γ : adelicUnitaryGroup E s} (hγ : γ ∈ S.rationalPoints)
    (g : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E t) (φ : X) :
    Θ.θ (Θ.ω (γ * g, h) φ) = Θ.θ (Θ.ω (g, h) φ) := by
  simpa using Θ.theta_rationalPoints_mul γ hγ 1 (one_mem _) g h φ

/-- For fixed `h` and `φ`, the kernel `g ↦ θ (ω (g, h) φ)` is an automorphic function on `G(s)`. -/
theorem isAutomorphicFunction_theta_omega (φ : X) (h : adelicUnitaryGroup E t) :
    S.IsAutomorphicFunction fun g ↦ Θ.θ (Θ.ω (g, h) φ) :=
  ⟨Θ.θ.continuous.comp (Θ.ω.continuous_action.comp
      ((continuous_id.prodMk continuous_const).prodMk continuous_const)),
    fun _ hγ g ↦ Θ.theta_omega_rationalPoints_mul hγ g h φ⟩

/-- For `y` of rapid decay on `G(s)`, `‖θ (ω (g, h) φ) y(g)‖ ≤ C ‖φ‖ ht_T(h) ^ A` for all `g`, `h`
and `φ`. -/
theorem exists_norm_theta_omega_mul_le {y : adelicUnitaryGroup E s → ℂ}
    (hy : S.HasRapidDecay y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ A : ℕ, ∀ (φ : X) g h,
      ‖Θ.θ (Θ.ω (g, h) φ) * y g‖ ≤ C * ‖φ‖ * T.height h ^ A := by
  -- The kernel grows like `(ht_S(g) ht_T(h)) ^ A`, and the decay of `y` absorbs `ht_S(g) ^ A`.
  obtain ⟨C, A, hgrowth⟩ := Θ.exists_norm_theta_omega_le
  obtain ⟨D, hD⟩ := S.hasRapidDecay_iff.1 hy A
  refine ⟨max C 0 * max D 0, by positivity, A, fun φ g h ↦ ?_⟩
  have hg := (S.height_pos g).le
  have hh := (T.height_pos h).le
  calc ‖Θ.θ (Θ.ω (g, h) φ) * y g‖
      ≤ max C 0 * ‖φ‖ * (S.height g * T.height h) ^ A * ‖y g‖ := by
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ((hgrowth g h φ).trans ?_) (norm_nonneg _)
        gcongr
        exact le_max_left _ _
    _ = max C 0 * ‖φ‖ * T.height h ^ A * (‖y g‖ * S.height g ^ A) := by ring
    _ ≤ max C 0 * ‖φ‖ * T.height h ^ A * max D 0 := by
        gcongr
        exact (hD g).trans (le_max_left _ _)
    _ = max C 0 * max D 0 * ‖φ‖ * T.height h ^ A := by ring

end ThetaKernel

end TauCeti.FramedHermitianSpace
