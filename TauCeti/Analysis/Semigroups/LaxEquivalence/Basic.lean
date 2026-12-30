/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Semigroups.Generator.Basic
public import TauCeti.Analysis.Semigroups.GrowthBound
import TauCeti.Analysis.LocallyConvex.StrongOperatorTopology.Basic
import TauCeti.Analysis.Normed.Operator.Dense.Basic
import TauCeti.Analysis.Semigroups.Generator.Approximation
import TauCeti.Analysis.Semigroups.Orbit.Continuity
import TauCeti.Analysis.Semigroups.SchemeBounds

/-!
# Scheme predicates and the Lax equivalence theorem

The family `C` gives one continuous linear step operator for each positive step size.
The exact evolution in `IsConsistentScheme` and `IsConvergentScheme` is given by a
`Semigroups.StronglyContinuousSemigroup`; `IsStableScheme` only uses `C`.
The exact step scheme satisfies all three predicates on a Banach space, using the
semigroup's finite-horizon operator norm bound and continuity of its orbits.
The estimate `norm_pow_apply_sub_le` combines the semigroup law with a scheme power bound
and a local error bound along the exact orbit.

Consistency is stated with the semigroup, as in the texts of Trefethen and Chern, so that no
generator enters the definition. Lax and Richtmyer state it with the generator `A` of `S`, as
`(C τ - 1) u / τ → A u` along the exact solutions `u = S t x`, uniformly in the time. On a Banach
space the two forms agree for initial values `x` in the domain of `A`. If `(C τ - 1) x / τ → A x`
for every such `x`, the uniformity in the time is automatic.

## Main results

* `Semigroups.StronglyContinuousSemigroup.tendstoUniformlyOn_inv_smul_sub_iff_generator`: along the
  orbit of a vector in the domain of the generator, the consistency condition with the semigroup and
  the one with the generator are equivalent.
* `isConsistentScheme_of_tendstoUniformlyOn_generator`: a scheme satisfying the condition with the
  generator on a dense subset of its domain is consistent.
* `isConsistentScheme_of_tendsto_generator`: if `(C τ - 1) x / τ → A x` for every `x` in the domain
  of the generator `A`, then the scheme `C` is consistent at every horizon.
* `IsStableScheme.add_of_isBigO`: stability survives perturbations of size `O(τ)`, with the
  explicit power bound of `Semigroups.norm_add_pow_le`.
* `IsConvergentScheme.isStableScheme`: on a Banach space, a convergent scheme is stable. Otherwise
  powers of unbounded norm at steps tending to zero, with discrete times converging along a
  subsequence, would contradict the Banach–Steinhaus theorem.
* `IsStableScheme.isConvergentScheme`: on a Banach space, a stable scheme that is consistent with
  `S` converges to `S`. On the dense set of consistency the global error bound
  `Semigroups.norm_pow_apply_sub_le` makes the error tend to zero, and the eventual power bound
  extends the convergence to every initial value.
* `isConvergentScheme_iff_isStableScheme`, the **Lax equivalence theorem**: on a Banach space, a
  scheme consistent with `S` converges to `S` if and only if it is stable.

## References

* I-L. Chern, *Finite Difference Methods for Solving Differential Equations*, lecture notes,
  National Taiwan University, 2018, Theorem 4.1, p. 63, whose proof of the Lax equivalence
  theorem the proofs here follow.
* L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial Differential
  Equations*, §4.2, equations (4.2.7) and (4.2.8) for convergence and stability,
  Theorem 4.1, p. 157, for the Lax equivalence theorem (stated there without proof), and
  Theorem 4.2, p. 157, for the global error bound.
* P. D. Lax and R. D. Richtmyer, *Survey of the stability of linear finite difference equations*,
  Comm. Pure Appl. Math. 9 (1956), 267–293, whose §5, equation (6), p. 272, is the consistency
  condition with the generator.
* A. Bátkai, P. Csomós, B. Farkas and A. Ostermann, *Operator Semigroups for Numerical Analysis*,
  lecture notes of the 15th Internet Seminar, 2011/12, Proposition 4.5, pp. 40–41, for consistency
  from pointwise convergence to the generator.
-/

public section

open Filter Topology NNReal

namespace TauCeti

open Semigroups

section Stability

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- A scheme `C` is stable up to time `T` if, for all sufficiently small positive steps `τ`,
one operator-norm bound controls all powers `C τ ^ n` with `n * τ ≤ T`. -/
def IsStableScheme (C : ℝ≥0 → X →L[ℝ] X) (T : ℝ≥0) : Prop :=
  ∃ τ₀ : ℝ≥0, 0 < τ₀ ∧ ∃ K : ℝ, ∀ τ : ℝ≥0, 0 < τ → τ ≤ τ₀ → ∀ n : ℕ,
    (n : ℝ≥0) * τ ≤ T → ‖C τ ^ n‖ ≤ K

/-- Stability of `C` up to `T` is a uniform bound on powers at sufficiently small positive steps.
This is not a simp lemma: the bound witnesses should be exposed only when requested. -/
theorem isStableScheme_iff {C : ℝ≥0 → X →L[ℝ] X} {T : ℝ≥0} :
    IsStableScheme C T ↔
      ∃ τ₀ : ℝ≥0, 0 < τ₀ ∧ ∃ K : ℝ, ∀ τ : ℝ≥0, 0 < τ → τ ≤ τ₀ → ∀ n : ℕ,
        (n : ℝ≥0) * τ ≤ T → ‖C τ ^ n‖ ≤ K :=
  Iff.rfl

/-- Stability is preserved when the time horizon is decreased. -/
theorem IsStableScheme.mono {C : ℝ≥0 → X →L[ℝ] X} {T T' : ℝ≥0}
    (h : IsStableScheme C T) (hT : T' ≤ T) : IsStableScheme C T' := by
  obtain ⟨τ₀, hτ₀, K, hK⟩ := isStableScheme_iff.mp h
  exact isStableScheme_iff.mpr ⟨τ₀, hτ₀, K, fun τ hτ hle n hn =>
    hK τ hτ hle n (hn.trans hT)⟩

/-- Every scheme `C` is stable at horizon zero: only the zeroth power is tested. -/
@[simp]
theorem isStableScheme_zero (C : ℝ≥0 → X →L[ℝ] X) : IsStableScheme C 0 := by
  refine isStableScheme_iff.mpr ⟨1, zero_lt_one, ‖(1 : X →L[ℝ] X)‖, ?_⟩
  intro τ hτ _ n hn
  have hmul : (n : ℝ≥0) * τ = 0 := le_antisymm hn bot_le
  have hn₀ : n = 0 := Nat.cast_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hτ.ne' )
  simp only [hn₀, pow_zero, le_refl]

/-- **Stability survives perturbations of size `O(τ)`.** If the scheme `C` is stable up to time
`T` and `‖B τ‖ = O(τ)` as `τ → 0⁺`, then the perturbed scheme `τ ↦ C τ + B τ` is stable up to
`T`. If the powers of `C` are bounded by `K` and `‖B τ‖ ≤ L τ` for small `τ`, the powers of the
perturbed scheme are bounded by `K e^(K L T)` (`Semigroups.norm_add_pow_le`). -/
theorem IsStableScheme.add_of_isBigO {C B : ℝ≥0 → X →L[ℝ] X} {T : ℝ≥0}
    (hC : IsStableScheme C T) (hB : B =O[𝓝[>] 0] fun τ : ℝ≥0 ↦ (τ : ℝ)) :
    IsStableScheme (fun τ ↦ C τ + B τ) T := by
  obtain ⟨τ₀, hτ₀, K, hK⟩ := isStableScheme_iff.mp hC
  obtain ⟨L, hL⟩ := hB.bound
  obtain ⟨τ₁, hτ₁, hτ₁L⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hL
  refine isStableScheme_iff.mpr ⟨min τ₀ τ₁, lt_min hτ₀ hτ₁, K * Real.exp (K * L * T),
    fun τ hτ hle n hn ↦ norm_add_pow_le C B
      (fun σ hσ hσle m hm ↦ hK σ hσ (hσle.trans (min_le_left _ _)) m hm)
      (fun σ hσ hσle ↦ ?_) hτ hle hn⟩
  simpa only [Set.mem_ofPred_eq, NNReal.norm_eq] using hτ₁L ⟨hσ, hσle.trans (min_le_right _ _)⟩

end Stability

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- At a fixed positive step size `τ`, a power bound `K` and an order-`p + 1` local error
bound along the exact orbit give a global error at most `K * c * T * τ ^ p` for iterates
with `n * τ ≤ T`.
This is a quantitative form of Trefethen, Theorem 4.2, which states the global error
`O(τ ^ p)`; the constant is derived here. -/
theorem norm_pow_apply_sub_le (S : StronglyContinuousSemigroup X) {C : X →L[ℝ] X}
    {τ T : ℝ≥0} {K c p : ℝ} {n : ℕ} {x : X} (hτ : 0 < τ)
    (hn : (n : ℝ≥0) * τ ≤ T)
    (hK : ∀ m : ℕ, m < max n 1 → ‖C ^ m‖ ≤ K)
    (hlocal : ∀ m : ℕ, m < max n 1 →
      ‖C (S ((m : ℝ≥0) * τ) x) - S τ (S ((m : ℝ≥0) * τ) x)‖ ≤
        c * (τ : ℝ) ^ (p + 1)) :
    ‖(C ^ n) x - S ((n : ℝ≥0) * τ) x‖ ≤ K * c * (T : ℝ) * (τ : ℝ) ^ p := by
  have hτ' : 0 < (τ : ℝ) := NNReal.coe_pos.mpr hτ
  have hK₀ : 0 ≤ K := (norm_nonneg (C ^ (0 : ℕ))).trans (hK 0 (by simp))
  have hc₀ : 0 ≤ c := by
    have h := (norm_nonneg _).trans (hlocal 0 (by simp))
    exact nonneg_of_mul_nonneg_left h (Real.rpow_pos_of_pos hτ' _)
  let mixed (m : ℕ) : X := (C ^ (n - m)) (S ((m : ℝ≥0) * τ) x)
  have hstep (m : ℕ) (hm : m < n) :
      dist (mixed m) (mixed (m + 1)) ≤ K * (c * (τ : ℝ) ^ (p + 1)) := by
    have hpow : n - m = n - (m + 1) + 1 := by omega
    have hnext : S (((m + 1 : ℕ) : ℝ≥0) * τ) x = S τ (S ((m : ℝ≥0) * τ) x) := by
      simp only [S.map_natCast_mul, pow_succ', mul_apply_eq_comp]
    -- Factor the remaining scheme steps out of the one-step error.
    dsimp only [mixed]
    simp only [dist_eq_norm, hpow, pow_succ, mul_apply_eq_comp, hnext, ← map_sub]
    refine ((C ^ (n - (m + 1))).le_opNorm _).trans ?_
    gcongr
    · apply hK
      omega
    · exact hlocal _ (by omega)
  have hend : dist (mixed 0) (mixed n) = ‖(C ^ n) x - S ((n : ℝ≥0) * τ) x‖ := by
    simp only [mixed, dist_eq_norm, Nat.sub_zero, Nat.cast_zero, zero_mul,
      S.map_zero_apply, Nat.sub_self, pow_zero, one_apply_eq_self]
  have htime : (n : ℝ) * (τ : ℝ) ≤ (T : ℝ) := by exact_mod_cast hn
  calc
    _ = dist (mixed 0) (mixed n) := hend.symm
    _ ≤ ∑ _m ∈ Finset.range n, K * (c * (τ : ℝ) ^ (p + 1)) :=
      dist_le_range_sum_of_dist_le n (fun {m} hm ↦ hstep m hm)
    _ = K * c * ((n : ℝ) * (τ : ℝ)) * (τ : ℝ) ^ p := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Real.rpow_add hτ', Real.rpow_one]
      ring
    _ ≤ _ := by gcongr

/-- A scheme `C` is consistent with `S` up to time `T` if on a dense set of initial values `x`,
the one-step error along the exact orbit `S t x` is little-o of the positive step size `τ`,
uniformly for `t ≤ T`. -/
def IsConsistentScheme (S : StronglyContinuousSemigroup X) (C : ℝ≥0 → X →L[ℝ] X) (T : ℝ≥0) : Prop :=
  ∃ D : Set X, Dense D ∧ ∀ x ∈ D, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0, 0 < δ ∧
    ∀ τ : ℝ≥0, 0 < τ → τ < δ → ∀ t : ℝ≥0, t ≤ T →
      ‖C τ (S t x) - S τ (S t x)‖ ≤ ε * (τ : ℝ)

/-- Consistency of `C` with `S` up to `T` is a uniform one-step error estimate on a dense set.
This is not a simp lemma: default simplification should not expose the dense-set witness. -/
theorem isConsistentScheme_iff {S : StronglyContinuousSemigroup X} {C : ℝ≥0 → X →L[ℝ] X}
    {T : ℝ≥0} : IsConsistentScheme S C T ↔
      ∃ D : Set X, Dense D ∧ ∀ x ∈ D, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0, 0 < δ ∧
        ∀ τ : ℝ≥0, 0 < τ → τ < δ → ∀ t : ℝ≥0, t ≤ T →
          ‖C τ (S t x) - S τ (S t x)‖ ≤ ε * (τ : ℝ) :=
  Iff.rfl

/-- Consistency is preserved when the time horizon is decreased. -/
theorem IsConsistentScheme.mono {S : StronglyContinuousSemigroup X}
    {C : ℝ≥0 → X →L[ℝ] X} {T T' : ℝ≥0}
    (h : IsConsistentScheme S C T) (hT : T' ≤ T) : IsConsistentScheme S C T' := by
  obtain ⟨D, hD, hδ⟩ := isConsistentScheme_iff.mp h
  refine isConsistentScheme_iff.mpr ⟨D, hD, fun x hx ε hε => ?_⟩
  obtain ⟨δ, hδ₀, hbound⟩ := hδ x hx ε hε
  exact ⟨δ, hδ₀, fun τ hτ hτδ t ht => hbound τ hτ hτδ t (ht.trans hT)⟩

/-- Consistency of `C` with `S` up to `T` as uniform convergence: on a dense set of initial values
`x`, the one-step error along the exact orbit `S t x`, divided by the step size `τ`, tends to zero
as `τ → 0⁺`, uniformly for `t ≤ T`. -/
theorem isConsistentScheme_iff_tendstoUniformlyOn {S : StronglyContinuousSemigroup X}
    {C : ℝ≥0 → X →L[ℝ] X} {T : ℝ≥0} :
    IsConsistentScheme S C T ↔ ∃ D : Set X, Dense D ∧ ∀ x ∈ D,
      TendstoUniformlyOn (fun (τ t : ℝ≥0) ↦ (τ : ℝ)⁻¹ • (C τ (S t x) - S τ (S t x))) 0
        (𝓝[>] 0) (Set.Iic T) := by
  rw [isConsistentScheme_iff]
  refine exists_congr fun D ↦ and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  simp only [SeminormedAddGroup.tendstoUniformlyOn_zero, (nhdsGT_basis (0 : ℝ≥0)).eventually_iff,
    norm_smul, norm_inv, NNReal.norm_eq, Set.mem_Ioo, Set.mem_Iic, and_imp]
  constructor <;> intro h ε hε
  · obtain ⟨δ, hδ, h⟩ := h (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun τ hτ hτδ t ht ↦ (inv_mul_lt_iff₀ (NNReal.coe_pos.2 hτ)).2 ?_⟩
    rw [mul_comm]
    exact (h τ hτ hτδ t ht).trans_lt
      (mul_lt_mul_of_pos_right (half_lt_self hε) (NNReal.coe_pos.2 hτ))
  · obtain ⟨δ, hδ, h⟩ := h ε hε
    refine ⟨δ, hδ, fun τ hτ hτδ t ht ↦ ?_⟩
    rw [mul_comm]
    exact ((inv_mul_lt_iff₀ (NNReal.coe_pos.2 hτ)).1 (h hτ hτδ t ht)).le

/-- **The two forms of the consistency condition agree.** Let `x` lie in the domain of the generator
`A` of a strongly continuous semigroup `S` on a Banach space. For a family `C` of bounded step
operators, the one-step error `C τ (S t x) - S τ (S t x)` divided by `τ` tends to zero as `τ → 0⁺`,
uniformly for `t` in a bounded set of times, if and only if `(C τ - 1) (S t x) / τ` tends to
`S t (A x) = A (S t x)` uniformly on that set. -/
theorem Semigroups.StronglyContinuousSemigroup.tendstoUniformlyOn_inv_smul_sub_iff_generator
    [CompleteSpace X] (S : StronglyContinuousSemigroup X) (C : ℝ≥0 → X →L[ℝ] X)
    (x : S.generator.domain) {K : Set ℝ≥0} (hK : BddAbove K) :
    TendstoUniformlyOn (fun (τ t : ℝ≥0) ↦ (τ : ℝ)⁻¹ • (C τ (S t x) - S τ (S t x))) 0 (𝓝[>] 0) K ↔
      TendstoUniformlyOn (fun (τ t : ℝ≥0) ↦ (τ : ℝ)⁻¹ • (C τ (S t x) - S t x))
        (fun t ↦ S t (S.generator x)) (𝓝[>] 0) K := by
  -- The two quotients differ by the difference quotient `(S τ - 1) (S t x) / τ` of the orbit.
  have hS := S.generator_tendstoUniformlyOn x hK
  constructor <;> intro h
  · simpa only [Pi.add_def, ← smul_add, sub_add_sub_cancel, Pi.zero_apply, zero_add] using h.add hS
  · simpa only [Pi.sub_def, ← smul_sub, sub_sub_sub_cancel_right, sub_self] using h.sub hS

/-- **Consistency from the generator.** If, on a dense set of initial values `x` in the domain of
the generator `A` of `S`, the quotients `(C τ - 1) (S t x) / τ` tend to `S t (A x) = A (S t x)` as
`τ → 0⁺`, uniformly for `t ≤ T`, then the scheme `C` is consistent with `S` up to time `T`. -/
theorem isConsistentScheme_of_tendstoUniformlyOn_generator [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {C : ℝ≥0 → X →L[ℝ] X} {T : ℝ≥0} {D : Set X}
    (hD : Dense D) (hDS : D ⊆ S.generator.domain)
    (h : ∀ x (hx : x ∈ D), TendstoUniformlyOn
      (fun (τ t : ℝ≥0) ↦ (τ : ℝ)⁻¹ • (C τ (S t x) - S t x))
      (fun t ↦ S t (S.generator ⟨x, hDS hx⟩)) (𝓝[>] 0) (Set.Iic T)) :
    IsConsistentScheme S C T :=
  isConsistentScheme_iff_tendstoUniformlyOn.2 ⟨D, hD, fun x hx ↦
    (S.tendstoUniformlyOn_inv_smul_sub_iff_generator C ⟨x, hDS hx⟩ bddAbove_Iic).2 (h x hx)⟩

/-- **Consistency from pointwise convergence to the generator.** If `(C τ - 1) x / τ → A x` as
`τ → 0⁺` for every `x` in the domain of the generator `A` of `S`, then the scheme `C` is consistent
with `S` at every horizon `T`. No uniformity in the time has to be checked. -/
theorem isConsistentScheme_of_tendsto_generator [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {C : ℝ≥0 → X →L[ℝ] X}
    (h : ∀ x : S.generator.domain,
      Tendsto (fun τ : ℝ≥0 ↦ (τ : ℝ)⁻¹ • (C τ x - x)) (𝓝[>] 0) (𝓝 (S.generator x))) (T : ℝ≥0) :
    IsConsistentScheme S C T :=
  isConsistentScheme_of_tendstoUniformlyOn_generator S.dense_domain S.generator_domain.ge
    fun x hx ↦ S.tendstoUniformlyOn_inv_smul_sub_of_tendsto_generator h
      ⟨x, S.generator_domain.ge hx⟩ bddAbove_Iic

/-- A scheme `C` converges to `S` up to time `T` if, for each initial value `x`, its iterates
`(C (τ j) ^ n j) x` tend to `S t x` along positive steps `τ j` tending to zero whenever the
discrete times `n j * τ j` are bounded by `T` and tend to `t`. -/
def IsConvergentScheme (S : StronglyContinuousSemigroup X) (C : ℝ≥0 → X →L[ℝ] X) (T : ℝ≥0) : Prop :=
  ∀ (x : X) (τ : ℕ → ℝ≥0) (n : ℕ → ℕ) {t : ℝ≥0}, (∀ j, 0 < τ j) →
    Tendsto τ atTop (𝓝 0) → (∀ j, (n j : ℝ≥0) * τ j ≤ T) →
    Tendsto (fun j => (n j : ℝ≥0) * τ j) atTop (𝓝 t) →
    Tendsto (fun j => (C (τ j) ^ n j) x) atTop (𝓝 (S t x))

/-- Convergence of `C` to `S` up to `T` is pointwise convergence along all vanishing positive step
sequences whose bounded discrete times converge.
This is not a simp lemma: default simplification should not introduce quantifiers over sequences. -/
theorem isConvergentScheme_iff {S : StronglyContinuousSemigroup X} {C : ℝ≥0 → X →L[ℝ] X}
    {T : ℝ≥0} : IsConvergentScheme S C T ↔
      ∀ (x : X) (τ : ℕ → ℝ≥0) (n : ℕ → ℕ) {t : ℝ≥0}, (∀ j, 0 < τ j) →
        Tendsto τ atTop (𝓝 0) → (∀ j, (n j : ℝ≥0) * τ j ≤ T) →
        Tendsto (fun j => (n j : ℝ≥0) * τ j) atTop (𝓝 t) →
        Tendsto (fun j => (C (τ j) ^ n j) x) atTop (𝓝 (S t x)) :=
  Iff.rfl

/-- Convergence is preserved when the time horizon is decreased. -/
theorem IsConvergentScheme.mono {S : StronglyContinuousSemigroup X}
    {C : ℝ≥0 → X →L[ℝ] X} {T T' : ℝ≥0}
    (h : IsConvergentScheme S C T) (hT : T' ≤ T) : IsConvergentScheme S C T' := by
  apply isConvergentScheme_iff.mpr
  intro x τ n t hτ hzero hle ht
  exact isConvergentScheme_iff.mp h x τ n hτ hzero (fun j => (hle j).trans hT) ht

/-- The exact step scheme of a strongly continuous semigroup on a Banach space is stable
at every finite horizon, since its powers are the exact operators at the discrete times. -/
@[simp]
theorem Semigroups.StronglyContinuousSemigroup.isStableScheme [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) (T : ℝ≥0) : IsStableScheme S T := by
  obtain ⟨K, _, hK⟩ := S.exists_norm_realOperator_le T
  refine isStableScheme_iff.mpr ⟨1, zero_lt_one, K, fun τ _ _ n hn => ?_⟩
  simpa only [S.realOperator_coe, S.map_natCast_mul] using
    hK (↑((n : ℝ≥0) * τ)) (NNReal.coe_le_coe.mpr hn)

/-- The scheme taking the exact step `S τ` is consistent at every horizon `T`. -/
@[simp]
theorem Semigroups.StronglyContinuousSemigroup.isConsistentScheme
    (S : StronglyContinuousSemigroup X) (T : ℝ≥0) : IsConsistentScheme S S T := by
  refine isConsistentScheme_iff.mpr ⟨Set.univ, dense_univ, ?_⟩
  intro x _ ε hε
  refine ⟨1, zero_lt_one, ?_⟩
  intro τ _ _ t _
  have hnonneg : 0 ≤ ε * (τ : ℝ) := mul_nonneg hε.le τ.coe_nonneg
  simpa only [sub_self, norm_zero] using hnonneg

/-- The exact step scheme of a strongly continuous semigroup on a Banach space converges
at every horizon by continuity of each exact orbit in time. -/
@[simp]
theorem Semigroups.StronglyContinuousSemigroup.isConvergentScheme [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) (T : ℝ≥0) : IsConvergentScheme S S T := by
  apply isConvergentScheme_iff.mpr
  intro x τ n t _ _ _ ht
  simpa only [Function.comp_def, S.map_natCast_mul] using
    ((S.continuous_orbit x).tendsto t).comp ht

/-- Every scheme `C` converges to `S` at horizon zero: neither evolution advances time. -/
@[simp]
theorem Semigroups.StronglyContinuousSemigroup.isConvergentScheme_zero
    (S : StronglyContinuousSemigroup X) (C : ℝ≥0 → X →L[ℝ] X) :
    IsConvergentScheme S C 0 := by
  apply isConvergentScheme_iff.mpr
  intro x τ n t hτ _ hle ht
  have htime (j : ℕ) : (n j : ℝ≥0) * τ j = 0 := le_antisymm (hle j) bot_le
  have hn (j : ℕ) : n j = 0 :=
    Nat.cast_eq_zero.mp ((mul_eq_zero.mp (htime j)).resolve_right (hτ j).ne')
  have hlimit : Tendsto (fun j => (n j : ℝ≥0) * τ j) atTop (𝓝 0) := by
    simpa only [htime] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0)) atTop (𝓝 0))
  have ht₀ : t = 0 := tendsto_nhds_unique ht hlimit
  simpa only [hn, pow_zero, one_apply_eq_self, ht₀, S.map_zero_apply] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x))

/-! ### The Lax equivalence theorem -/

/-- **Convergence implies stability.** On a Banach space, a scheme `C` that converges to `S` up to
time `T` is stable up to `T`. -/
theorem IsConvergentScheme.isStableScheme [CompleteSpace X] {S : StronglyContinuousSemigroup X}
    {C : ℝ≥0 → X →L[ℝ] X} {T : ℝ≥0} (h : IsConvergentScheme S C T) : IsStableScheme C T := by
  by_contra hns
  -- Failure of stability gives, for each `j`, a step `τ j ≤ ε j` and a count `n j` with
  -- `n j * τ j ≤ T` at which the power has norm greater than `j`.
  obtain ⟨ε, -, hε, hε0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ≥0)
  have hbad (j : ℕ) : ∃ τ : ℝ≥0, 0 < τ ∧ τ ≤ ε j ∧
      ∃ n : ℕ, (n : ℝ≥0) * τ ≤ T ∧ (j : ℝ) < ‖C τ ^ n‖ := by
    by_contra hj
    push Not at hj
    exact hns (isStableScheme_iff.mpr ⟨ε j, hε j, j, hj⟩)
  choose τ hτ hτε n hnT hnorm using hbad
  have hτ0 : Tendsto τ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε0 (fun _ ↦ bot_le) hτε
  -- The discrete times lie in the compact interval `[0, T]`, so they converge along a subsequence.
  obtain ⟨t, -, φ, hφ, ht⟩ := isCompact_Icc.tendsto_subseq
    (x := fun j ↦ (n j : ℝ≥0) * τ j) fun j ↦ ⟨bot_le, hnT j⟩
  -- Along it the scheme converges at every vector, so its powers are pointwise bounded.
  have hconv (x : X) : Tendsto (fun j ↦ (C (τ (φ j)) ^ n (φ j)) x) atTop (𝓝 (S t x)) :=
    isConvergentScheme_iff.mp h x (τ ∘ φ) (n ∘ φ) (fun j ↦ hτ _)
      (hτ0.comp hφ.tendsto_atTop) (fun j ↦ hnT _) ht
  obtain ⟨K, hK⟩ := ContinuousLinearMap.exists_norm_le_of_tendsto_pointwise hconv
  obtain ⟨j, hj⟩ := exists_nat_gt K
  have hφj : (j : ℝ) ≤ φ j := by exact_mod_cast hφ.id_le j
  exact (hK j).not_gt (hj.trans_le hφj |>.trans (hnorm (φ j)))

/-- **Stability and consistency imply convergence.** On a Banach space, a stable scheme `C` that is
consistent with `S` up to time `T` converges to `S` up to `T`. -/
theorem IsStableScheme.isConvergentScheme [CompleteSpace X] {S : StronglyContinuousSemigroup X}
    {C : ℝ≥0 → X →L[ℝ] X} {T : ℝ≥0} (hs : IsStableScheme C T) (hc : IsConsistentScheme S C T) :
    IsConvergentScheme S C T := by
  obtain ⟨τ₀, hτ₀, K, hK⟩ := isStableScheme_iff.mp hs
  obtain ⟨D, hD, hDc⟩ := isConsistentScheme_iff.mp hc
  refine isConvergentScheme_iff.mpr fun x τ n t hτ hτ0 hnT ht ↦ ?_
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans (hK τ₀ hτ₀ le_rfl 0 (by simp))
  -- On `D` the global error bound with order `p = 0` makes the error tend to zero, and the exact
  -- step scheme converges to `S`.
  have hDconv (y : X) (hy : y ∈ D) :
      Tendsto (fun j ↦ (C (τ j) ^ n j) y) atTop (𝓝 (S t y)) := by
    have herr : Tendsto (fun j ↦ (C (τ j) ^ n j) y - (S (τ j) ^ n j) y) atTop (𝓝 0) := by
      refine NormedAddGroup.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
      have hKT : 0 < K * T + 1 := by positivity
      obtain ⟨δ, hδ, hδc⟩ := hDc y hy (ε / (K * T + 1)) (by positivity)
      filter_upwards [(tendsto_order.mp hτ0).2 (min τ₀ (δ / 2)) (by positivity)] with j hj
      have hbound := Semigroups.norm_pow_apply_sub_le S C (τ₀ := min τ₀ (δ / 2)) (p := 0)
        (fun τ' hτ' hle m hm ↦ hK τ' hτ' (hle.trans (min_le_left _ _)) m hm)
        (fun τ' hτ' hle t' ht' ↦ by
          rw [zero_add, Real.rpow_one]
          exact hδc τ' hτ' ((hle.trans (min_le_right _ _)).trans_lt (half_lt_self hδ)) t' ht')
        (hτ j) hj.le (hnT j)
      rw [Real.rpow_zero, mul_one, S.map_natCast_mul] at hbound
      calc ‖(C (τ j) ^ n j) y - (S (τ j) ^ n j) y‖ ≤ K * (ε / (K * T + 1)) * T := hbound
        _ = ε * (K * T / (K * T + 1)) := by ring
        _ < ε * 1 := by gcongr; exact (div_lt_one hKT).mpr (lt_add_one _)
        _ = ε := mul_one ε
    simpa only [sub_add_cancel, zero_add] using
      herr.add (isConvergentScheme_iff.mp (S.isConvergentScheme T) y τ n hτ hτ0 hnT ht)
  -- Eventually `τ j ≤ τ₀`, so the powers are eventually bounded by `K`, and convergence on the
  -- dense set `D` extends to every initial value.
  have hbound : ∀ᶠ j in atTop, ‖C (τ j) ^ n j‖ ≤ K := by
    filter_upwards [(tendsto_order.mp hτ0).2 τ₀ hτ₀] with j hj
    exact hK _ (hτ j) hj.le _ (hnT j)
  exact ContinuousLinearMap.tendsto_apply_of_dense hD hbound hDconv x

/-- **The Lax equivalence theorem.** On a Banach space, a scheme `C` that is consistent with `S` up
to time `T` converges to `S` up to `T` if and only if it is stable up to `T`. -/
theorem isConvergentScheme_iff_isStableScheme [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {C : ℝ≥0 → X →L[ℝ] X} {T : ℝ≥0}
    (hc : IsConsistentScheme S C T) : IsConvergentScheme S C T ↔ IsStableScheme C T :=
  ⟨IsConvergentScheme.isStableScheme, fun hs ↦ hs.isConvergentScheme hc⟩

end TauCeti
