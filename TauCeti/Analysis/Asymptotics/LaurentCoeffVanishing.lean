/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import TauCeti.Algebra.MonoidAlgebra.CharEval.Basic
public import TauCeti.LinearAlgebra.Basis.DiagonalTorus.Basic

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.StdBasis

/-!
# Vanishing of Laurent coefficients of low level from decay along rays

A Laurent polynomial `P = ∑ γ, p_γ x ^ γ` in the variables `x : ι → ℂˣ` is an element of
`AddMonoidAlgebra ℂ (ι → ℤ)`, evaluated at `t : ι → ℂˣ` by the algebra map
`(Pi.basisFun ℤ ι).addMonoidAlgebraLift t`. Fix a unit `b` with `1 < ‖b‖`, a twist `u : ι → ℂˣ`
and `o : ι → ℤ`, and consider the points `rayPoint b u o s e`, with coordinates
`u a * b ^ (-(s * o a + e a))`, for `s : ℕ` and `e : ι → ℤ`. The monomial `x ^ γ` has size
`‖u ^ γ‖ * ‖b‖ ^ (-(e ⬝ᵥ γ)) * ‖b‖ ^ (-(s * (o ⬝ᵥ γ)))` there; call `o ⬝ᵥ γ` its *level*. If, for
every `e`, `P` is `O(‖b‖ ^ (-(s * N)))` at these points as `s → ∞`, then every coefficient of level
below `N` vanishes. The twist is fixed as `s` grows, so it needs no size condition.

The proof compares orders of growth. Let `L` be the least level in the support of `P`, and suppose
`L < N`. Then `b ^ (s * L)` times the value of `P` tends to
`F(e) = ∑_{o ⬝ᵥ γ = L} p_γ u ^ γ b ^ (-(e ⬝ᵥ γ))`, and also to `0`, so `F` vanishes on `ℤ ^ ι`. The
maps `e ↦ b ^ (-(e ⬝ᵥ γ))` are distinct characters of `ℤ ^ ι`, linearly independent by Dedekind's
theorem (`linearIndependent_monoidHom`), so the coefficients of level `L` vanish (as `u ^ γ ≠ 0`):
a contradiction.

## Main results

* `TauCeti.coeff_eq_zero_of_norm_addMonoidAlgebraLift_rayPoint_le`: if `P` is
  `O(‖b‖ ^ (-(s * N)))` along the ray points for every `e`, then `P.coeff γ = 0` whenever
  `o ⬝ᵥ γ < N`.
* `TauCeti.coeff_eq_zero_of_addMonoidAlgebraLift_rayPoint_eq_mul`: if `P = Q * f` at the ray
  points and `f` is `O(‖b‖ ^ (-(s * K)))` there for every `e`, then `P.coeff γ = 0` whenever
  `o ⬝ᵥ γ < K + o ⬝ᵥ β` for every `β` in the support of `Q`.
* `TauCeti.norm_addMonoidAlgebraLift_rayPoint_le`: if every level of `Q` is at least `m`, then
  `Q` is `O(‖b‖ ^ (-(s * m)))` along every ray.

## Provenance

§7.3 (c) of the roadmap ShortGRH/HolomorphicDiscreteSeriesOfUnitaryGroups, in a general form with
an arbitrary function `f` in place of `off_l`, an arbitrary base `b` in place of `2` and an
arbitrary twist `u`. For `J = diag ε` with a sign vector `ε`, (c) is the quotient form with
`b = 2`, `u = ε` and `f = off_l ∘ (J · diag)`: then `J · diag (rayPoint 2 ε o s e)` is
`diag (2 ^ (-(s * o a + e a)))`, which is accretive and is where (b) bounds `off_l`.
Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`New.Orbital.coeff_eq_zero_of_low_level`, which has no twist.
-/

public section

open Filter Finset Matrix
open scoped Topology

variable {ι : Type*} [Fintype ι]

namespace Module.Basis

variable {R : Type*} [CommSemiring R]

/-- At `t : ι → Rˣ`, the monomial `x ^ γ` evaluates to `∏ a, t a ^ γ a`. -/
theorem addMonoidAlgebraLift_basisFun_single (t : ι → Rˣ) (γ : ι → ℤ) :
    (Pi.basisFun ℤ ι).addMonoidAlgebraLift t (AddMonoidAlgebra.single γ 1) =
      ∏ a, ((t a ^ γ a : Rˣ) : R) := by
  simp [constr_apply_fintype]

/-- The value of a Laurent polynomial `P` at `t : ι → Rˣ` is `∑ γ, P_γ ∏ a, t a ^ γ a`. -/
theorem addMonoidAlgebraLift_basisFun_apply (t : ι → Rˣ) (P : AddMonoidAlgebra R (ι → ℤ)) :
    (Pi.basisFun ℤ ι).addMonoidAlgebraLift t P =
      P.coeff.sum fun γ p ↦ p * ∏ a, ((t a ^ γ a : Rˣ) : R) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single P]
  simp only [Finsupp.sum, map_sum]
  refine sum_congr rfl fun γ _ ↦ ?_
  rw [← mul_one (P.coeff γ), ← AddMonoidAlgebra.smul_single', map_smul,
    addMonoidAlgebraLift_basisFun_single, smul_eq_mul, mul_one]

end Module.Basis

namespace TauCeti

/-- The point with coordinates `u a * b ^ (-(s * o a + e a))`: the ray point with base `b`,
twisted by `u`. The twist `u = 1` gives the plain ray points `b ^ (-(s * o a + e a))`. -/
def rayPoint (b : ℂˣ) (u : ι → ℂˣ) (o : ι → ℤ) (s : ℕ) (e : ι → ℤ) : ι → ℂˣ :=
  u * fun a ↦ b ^ (-(s * o a + e a))

/-- The value of a Laurent polynomial at a twisted ray point, sorted by levels. -/
theorem addMonoidAlgebraLift_rayPoint (b : ℂˣ) (u : ι → ℂˣ) (P : AddMonoidAlgebra ℂ (ι → ℤ))
    (o e : ι → ℤ) (s : ℕ) : (Pi.basisFun ℤ ι).addMonoidAlgebraLift (rayPoint b u o s e) P =
      ∑ γ ∈ P.coeff.support, P.coeff γ * (torusCharacter u γ : ℂ) * (b : ℂ) ^ (-(e ⬝ᵥ γ)) *
        ((b : ℂ) ^ (-(o ⬝ᵥ γ))) ^ s := by
  rw [Module.Basis.addMonoidAlgebraLift_basisFun_apply]
  refine sum_congr rfl fun γ _ ↦ ?_
  have h : ∑ a, -(s * o a + e a) * γ a = -(o ⬝ᵥ γ) * s + -(e ⬝ᵥ γ) := by
    rw [dotProduct, dotProduct, neg_mul, sum_mul, ← sum_neg_distrib, ← sum_neg_distrib,
      ← sum_add_distrib]
    exact sum_congr rfl fun a _ ↦ by ring
  dsimp only
  rw [← Units.coe_prod, ← torusCharacter_def, rayPoint, torusCharacter_mul, torusCharacter_zpow,
    h, Units.val_mul, Units.val_zpow_eq_zpow_val, zpow_add₀ b.ne_zero, zpow_mul, zpow_natCast]
  ring

variable {b : ℂˣ} {u : ι → ℂˣ}

/-- If the coefficients of `P` all have level at least `L < N` and `P` is `O(‖b‖ ^ (-(s * N)))`
along the twisted ray, then the part of `P` of level `L`, twisted by `u`, vanishes at `b ^ (-e)`.
-/
private lemma sum_level_eq_zero (hb : 1 < ‖(b : ℂ)‖) {P : AddMonoidAlgebra ℂ (ι → ℤ)}
    {o e : ι → ℤ} {L N : ℤ} (hLN : L < N) (hmin : ∀ β ∈ P.coeff.support, L ≤ o ⬝ᵥ β) {c : ℝ}
    (hc : ∀ᶠ s : ℕ in atTop, ‖(Pi.basisFun ℤ ι).addMonoidAlgebraLift (rayPoint b u o s e) P‖ ≤
      c * ‖(b : ℂ)‖ ^ (-(s * N))) :
    ∑ β ∈ P.coeff.support with o ⬝ᵥ β = L,
      P.coeff β * (torusCharacter u β : ℂ) * (b : ℂ) ^ (-(e ⬝ᵥ β)) = 0 := by
  set w : ℕ → ℂ := fun s ↦ ∑ β ∈ P.coeff.support, P.coeff β * (torusCharacter u β : ℂ) *
    (b : ℂ) ^ (-(e ⬝ᵥ β)) * ((b : ℂ) ^ (-(o ⬝ᵥ β - L))) ^ s
  have hw (s : ℕ) : w s = ((b : ℂ) ^ L) ^ s *
      (Pi.basisFun ℤ ι).addMonoidAlgebraLift (rayPoint b u o s e) P := by
    rw [addMonoidAlgebraLift_rayPoint, mul_sum]
    refine sum_congr rfl fun β _ ↦ ?_
    rw [neg_sub, sub_eq_add_neg, zpow_add₀ b.ne_zero, mul_pow]
    ring
  have h1 : Tendsto w atTop (𝓝 (∑ β ∈ P.coeff.support with o ⬝ᵥ β = L,
      P.coeff β * (torusCharacter u β : ℂ) * (b : ℂ) ^ (-(e ⬝ᵥ β)))) := by
    rw [sum_filter]
    refine tendsto_finsetSum _ fun β hβ ↦ ?_
    split_ifs with hβL
    · simp [hβL]
    · have hlt : ‖(b : ℂ) ^ (-(o ⬝ᵥ β - L))‖ < 1 := by
        rw [norm_zpow]
        exact zpow_lt_one_of_neg₀ hb (by have := hmin β hβ; omega)
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt).const_mul
        (P.coeff β * (torusCharacter u β : ℂ) * (b : ℂ) ^ (-(e ⬝ᵥ β)))
  have h2 : Tendsto w atTop (𝓝 0) := by
    have hg : Tendsto (fun s : ℕ ↦ c * (‖(b : ℂ)‖ ^ (L - N)) ^ s) atTop (𝓝 0) := by
      have hlt : ‖(b : ℂ)‖ ^ (L - N) < 1 := zpow_lt_one_of_neg₀ hb (by omega)
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt).const_mul c
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [hc] with s hs
    rw [hw, norm_mul, norm_pow, norm_zpow]
    calc _ ≤ (‖(b : ℂ)‖ ^ L) ^ s * (c * ‖(b : ℂ)‖ ^ (-(s * N))) := by gcongr
      _ = c * (‖(b : ℂ)‖ ^ (L - N)) ^ s := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_left_comm,
          ← zpow_add₀ (norm_ne_zero_iff.2 b.ne_zero)]
        ring_nf
  exact tendsto_nhds_unique h1 h2

/-- The character `e ↦ b ^ (-(e ⬝ᵥ γ))` of `ℤ ^ ι`. -/
private noncomputable def baseChar (b : ℂˣ) (γ : ι → ℤ) : Multiplicative (ι → ℤ) →* ℂ where
  toFun e := (b : ℂ) ^ (-(e.toAdd ⬝ᵥ γ))
  map_one' := by simp
  map_mul' e e' := by simp [add_dotProduct, zpow_add₀, mul_comm]

private lemma baseChar_injective (hb : 1 < ‖(b : ℂ)‖) :
    Function.Injective (baseChar (ι := ι) b) := by
  classical
  intro β β' h
  funext a
  have := congrArg norm (DFunLike.congr_fun h (Multiplicative.ofAdd (Pi.single a 1)))
  simpa [baseChar, zpow_right_inj₀ (norm_pos_iff.2 b.ne_zero) hb.ne'] using this

/-- **Vanishing of coefficients of low level.** Let `‖b‖ > 1` and `u : ι → ℂˣ`. If for every
`e : ι → ℤ` the Laurent polynomial `P` is `O(‖b‖ ^ (-(s * N)))` at the points `rayPoint b u o s e`
as `s → ∞`, then every coefficient `P.coeff γ` of level `o ⬝ᵥ γ < N` vanishes. -/
theorem coeff_eq_zero_of_norm_addMonoidAlgebraLift_rayPoint_le (hb : 1 < ‖(b : ℂ)‖)
    {P : AddMonoidAlgebra ℂ (ι → ℤ)} {o : ι → ℤ} {N : ℤ} (h : ∀ e : ι → ℤ, ∃ c : ℝ,
      ∀ᶠ s : ℕ in atTop, ‖(Pi.basisFun ℤ ι).addMonoidAlgebraLift (rayPoint b u o s e) P‖ ≤
        c * ‖(b : ℂ)‖ ^ (-(s * N)))
    {γ : ι → ℤ} (hγ : o ⬝ᵥ γ < N) : P.coeff γ = 0 := by
  classical
  by_contra hne
  obtain ⟨γ₀, hγ₀, hmin⟩ :=
    P.coeff.support.exists_min_image (o ⬝ᵥ ·) ⟨γ, Finsupp.mem_support_iff.2 hne⟩
  have hLN : o ⬝ᵥ γ₀ < N := (hmin γ (Finsupp.mem_support_iff.2 hne)).trans_lt hγ
  have hF (e : ι → ℤ) : ∑ β ∈ P.coeff.support with o ⬝ᵥ β = o ⬝ᵥ γ₀,
      (P.coeff β * (torusCharacter u β : ℂ)) * baseChar b β (Multiplicative.ofAdd e) = 0 := by
    obtain ⟨c, hc⟩ := h e
    exact sum_level_eq_zero hb hLN hmin hc
  have hli := (linearIndependent_monoidHom (Multiplicative (ι → ℤ)) ℂ).comp _
    (baseChar_injective hb)
  have h0 := linearIndependent_iff'.1 hli {β ∈ P.coeff.support | o ⬝ᵥ β = o ⬝ᵥ γ₀}
    (fun β ↦ P.coeff β * (torusCharacter u β : ℂ)) (funext fun e ↦ by simpa using hF e.toAdd) γ₀
    (mem_filter.2 ⟨hγ₀, rfl⟩)
  exact Finsupp.mem_support_iff.1 hγ₀ ((mul_eq_zero.1 h0).resolve_right (Units.ne_zero _))

/-- If the coefficients of `Q` all have level at least `m`, then `Q` is `O(‖b‖ ^ (-(s * m)))`
along every twisted ray, uniformly in `s`. -/
theorem norm_addMonoidAlgebraLift_rayPoint_le (hb : 1 ≤ ‖(b : ℂ)‖)
    {Q : AddMonoidAlgebra ℂ (ι → ℤ)} {o : ι → ℤ} {m : ℤ} (hm : ∀ β ∈ Q.coeff.support, m ≤ o ⬝ᵥ β)
    (e : ι → ℤ) : ∃ C : ℝ, ∀ s : ℕ,
      ‖(Pi.basisFun ℤ ι).addMonoidAlgebraLift (rayPoint b u o s e) Q‖ ≤
        C * ‖(b : ℂ)‖ ^ (-(s * m)) := by
  refine ⟨∑ β ∈ Q.coeff.support,
    ‖Q.coeff β‖ * ‖(torusCharacter u β : ℂ)‖ * ‖(b : ℂ)‖ ^ (-(e ⬝ᵥ β)), fun s ↦ ?_⟩
  rw [addMonoidAlgebraLift_rayPoint, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun β hβ ↦ ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_zpow, norm_zpow]
  gcongr
  rw [← zpow_natCast, ← zpow_mul]
  exact zpow_le_zpow_right₀ hb (by nlinarith [hm β hβ, s.cast_nonneg (α := ℤ)])

/-- **Vanishing of coefficients of low level, quotient form.** Let `‖b‖ > 1`, `u : ι → ℂˣ`, and
let `P` and `Q` be Laurent polynomials with `P = Q * f` at the points `rayPoint b u o s e` for
large `s`, where `f` is `O(‖b‖ ^ (-(s * K)))` there for every `e`. If `o ⬝ᵥ γ < K + o ⬝ᵥ β` for
every `β` in the support of `Q`, then `P.coeff γ = 0`.

For a sign vector `ε`, take `b = 2`, `u = ε` and `f = off_l ∘ (J · diag)` with `J = diag ε`: at
the twisted ray points `J · diag x` is `diag (2 ^ (-(s * o a + e a)))`, so this is §7.3 (c) of
the roadmap ShortGRH/HolomorphicDiscreteSeriesOfUnitaryGroups, with `hf` the bound of (b). -/
theorem coeff_eq_zero_of_addMonoidAlgebraLift_rayPoint_eq_mul (hb : 1 < ‖(b : ℂ)‖)
    {P Q : AddMonoidAlgebra ℂ (ι → ℤ)} {f : (ι → ℂˣ) → ℂ} {o : ι → ℤ} {K : ℤ}
    (hPQ : ∀ e : ι → ℤ, ∀ᶠ s : ℕ in atTop,
      (Pi.basisFun ℤ ι).addMonoidAlgebraLift (rayPoint b u o s e) P =
        (Pi.basisFun ℤ ι).addMonoidAlgebraLift (rayPoint b u o s e) Q * f (rayPoint b u o s e))
    (hf : ∀ e : ι → ℤ, ∃ c : ℝ, ∀ᶠ s : ℕ in atTop,
      ‖f (rayPoint b u o s e)‖ ≤ c * ‖(b : ℂ)‖ ^ (-(s * K)))
    {γ : ι → ℤ} (hγ : ∀ β ∈ Q.coeff.support, o ⬝ᵥ γ < K + o ⬝ᵥ β) : P.coeff γ = 0 := by
  obtain ⟨m, hm, hγm⟩ : ∃ m : ℤ, (∀ β ∈ Q.coeff.support, m ≤ o ⬝ᵥ β) ∧ o ⬝ᵥ γ < K + m := by
    rcases Q.coeff.support.eq_empty_or_nonempty with hQ | hQ
    · exact ⟨o ⬝ᵥ γ - K + 1, by simp [hQ], by omega⟩
    · obtain ⟨β₀, hβ₀, hmin⟩ := Q.coeff.support.exists_min_image (o ⬝ᵥ ·) hQ
      exact ⟨_, hmin, hγ β₀ hβ₀⟩
  refine coeff_eq_zero_of_norm_addMonoidAlgebraLift_rayPoint_le (u := u) hb (N := K + m)
    (fun e ↦ ?_) hγm
  obtain ⟨C, hC⟩ := norm_addMonoidAlgebraLift_rayPoint_le (u := u) hb.le hm e
  obtain ⟨c, hc⟩ := hf e
  refine ⟨C * c, ?_⟩
  filter_upwards [hPQ e, hc] with s hs hcs
  rw [hs, norm_mul]
  calc _ ≤ (C * ‖(b : ℂ)‖ ^ (-(s * m))) * (c * ‖(b : ℂ)‖ ^ (-(s * K))) :=
        mul_le_mul (hC s) hcs (norm_nonneg _) ((norm_nonneg _).trans (hC s))
    _ = C * c * ‖(b : ℂ)‖ ^ (-(s * (K + m))) := by
        rw [mul_add, neg_add, zpow_add₀ (norm_ne_zero_iff.2 b.ne_zero)]
        ring

end TauCeti
