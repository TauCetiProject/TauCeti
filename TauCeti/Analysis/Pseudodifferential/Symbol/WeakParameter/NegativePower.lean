/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Balakrishnan
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Parametrix

/-!
# The Balakrishnan integral of the parametrix of `1 - r p`

Let `p` be a symbol of order `d`, parameter-elliptic on an open set `R` of reciprocal spectral
parameters `r = 1 / λ` containing the open negative real axis. For `0 < σ < 1` the negative power
`A^{-σ}` of a strictly positive operator `A` with symbol `p` is Balakrishnan's integral
`(sin (π σ) / π) ∫₀^∞ t ^ (-σ - 1) t (A + t)⁻¹ dt` of its normalized resolvent
`t (A + t)⁻¹ = (1 - r A)⁻¹` at `r = -t⁻¹`. Seeley's construction of the symbol of `A^{-σ}`
replaces the normalized resolvent by a parametrix of `1 - r p` and integrates it in the same way
(`TauCeti.WeakParameterSymbol.balakrishnanIntegral`). That integral is only defined for symbols
that *decay in the parameter* (`TauCeti.WeakParameterSymbol.HasParameterDecay`): `r a(x, ξ, r)`
must be weakly parameter-dependent of order `m - d`, which controls the integrand near `t = 0`.

This file shows that the parametrices of `1 - r p` in the weakly parametric calculus
(`TauCeti.WeakParameterSymbol.leftNormalizedResolventTerms`,
`TauCeti.WeakParameterSymbol.rightNormalizedResolventTerms`) decay in the parameter, term by term,
so that their Balakrishnan integrals exist, and computes the leading part of these integrals.

* **Decay of the composition terms.** The terms `sharpTerm b a k` of the composition expansion
  decay in the parameter as soon as one of the two factors does
  (`TauCeti.WeakParameterSymbol.HasParameterDecay.sharpTerm_left`,
  `TauCeti.WeakParameterSymbol.HasParameterDecay.sharpTerm_right`). The parameter `r` is a passive
  variable of the expansion, so `r sharpTerm b a k = sharpTerm (r b) a k`; formally this follows
  from the recursion defining `sharpTerm`, since decay is preserved by pointwise composition, by
  derivatives in the position and the frequency and by finite sums.
* **Decay of the parametrix.** The leading term `q₀ = (1 - r p)⁻¹` decays, since `r (1 - r p)⁻¹` is
  the resolvent symbol of order `-d`. The recursion
  `q_{N+1} = (∑_{j ≤ N} sharpTerm qⱼ p (N + 1 - j)) ∘ r (1 - r p)⁻¹` builds every further term of
  the left parametrix from composition terms of the earlier ones with `p`, so every term decays by
  induction; symmetrically on the right. Hence so do the truncations `Bₙ = ∑_{j < N} qⱼ`
  (`TauCeti.WeakParameterSymbol.hasParameterDecay_leftNormalizedResolventParametrix`,
  `TauCeti.WeakParameterSymbol.hasParameterDecay_rightNormalizedResolventParametrix`). The
  resolvent factor `r (1 - r p)⁻¹` itself does not decay: `r² (1 - r p)⁻¹` grows like `‖r‖`.
* **The integral of the parametrix.** The Balakrishnan integral of `Bₙ` is the sum of the
  integrals of its terms (`TauCeti.WeakParameterSymbol.balakrishnanIntegral_sum`), the `j`-th of
  order `-j - d σ`. So for `N ≥ 1` it is the integral of the normalized resolvent plus a symbol of
  order `-1 - d σ`, and at every `(x, ξ)` where `p(x, ξ)` is a strictly positive operator on a
  Hilbert space it is `p(x, ξ) ^ (-σ)` plus that symbol
  (`exists_coefficient_balakrishnanIntegral_leftNormalizedResolventParametrix_eq_rpow_add` and
  its right counterpart, in the namespace `TauCeti.WeakParameterSymbol`). In this sense the
  integral of the parametrix has principal part `p ^ (-σ)`, the expected symbol of `A^{-σ}`.

## Main results

* `TauCeti.WeakParameterSymbol.HasParameterDecay.sharpTerm_left`,
  `TauCeti.WeakParameterSymbol.HasParameterDecay.sharpTerm_right`: the composition terms of a
  decaying symbol with any symbol decay.
* `TauCeti.WeakParameterSymbol.hasParameterDecay_leftNormalizedResolventTerms`,
  `TauCeti.WeakParameterSymbol.hasParameterDecay_rightNormalizedResolventTerms`: every term of the
  formal parametrices of `1 - r p` decays in the parameter.
* `TauCeti.WeakParameterSymbol.hasParameterDecay_leftNormalizedResolventParametrix`,
  `TauCeti.WeakParameterSymbol.hasParameterDecay_rightNormalizedResolventParametrix`: so do the
  truncated parametrices, whose Balakrishnan integrals are therefore defined.
* `exists_balakrishnanIntegral_leftNormalizedResolventParametrix_eq_add` and
  `exists_balakrishnanIntegral_rightNormalizedResolventParametrix_eq_add`, in the namespace
  `TauCeti.WeakParameterSymbol`: the integral of a truncated parametrix with at least one term is
  the integral of the normalized resolvent up to a symbol of order `-1 - d σ`.
* `exists_coefficient_balakrishnanIntegral_leftNormalizedResolventParametrix_eq_rpow_add` and
  `exists_coefficient_balakrishnanIntegral_rightNormalizedResolventParametrix_eq_rpow_add`, in the
  namespace `TauCeti.WeakParameterSymbol`: where `p(x, ξ)` is strictly positive, that integral is
  `p(x, ξ) ^ (-σ)` up to the same symbol of order `-1 - d σ`.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
* G. Grubb and L. Hansen, *Complex powers of resolvents of pseudodifferential operators*,
  Comm. Partial Differential Equations 27 (2002), §§2 and 4.
-/

public section

noncomputable section

open Finset

namespace TauCeti

namespace WeakParameterSymbol

variable {n : ℕ} {R : TopologicalSpace.Opens ℂ} {V W U : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U]
  [NormedSpace ℂ U] {d m m' σ : ℝ}

/-! ### Decay under the operations of the calculus -/

section Calculus

variable [CompleteSpace W] [CompleteSpace U]

/-- The terms `sharpTerm b a k` of the composition expansion decay in the parameter if the left
factor `b` does. -/
theorem HasParameterDecay.sharpTerm_left {b : WeakParameterSymbol n R W U d m'}
    (hb : b.HasParameterDecay) (a : WeakParameterSymbol n R V W d m) (k : ℕ) :
    (b.sharpTerm a k).HasParameterDecay := by
  induction k generalizing m' b a with
  | zero =>
    rw [sharpTerm_zero]
    exact (hb.comp_left a).inclusion _
  | succ k ih =>
    rw [sharpTerm_succ]
    exact (HasParameterDecay.sum _ fun l _ ↦
      (ih (hb.frequencyDeriv l) (WeakParameterSymbol.spatialDeriv l a)).inclusion _).smul _

/-- The terms `sharpTerm b a k` of the composition expansion decay in the parameter if the right
factor `a` does. -/
theorem HasParameterDecay.sharpTerm_right (b : WeakParameterSymbol n R W U d m')
    {a : WeakParameterSymbol n R V W d m} (ha : a.HasParameterDecay) (k : ℕ) :
    (b.sharpTerm a k).HasParameterDecay := by
  induction k generalizing m' b a with
  | zero =>
    rw [sharpTerm_zero]
    exact (ha.comp_right b).inclusion _
  | succ k ih =>
    rw [sharpTerm_succ]
    exact (HasParameterDecay.sum _ fun l _ ↦
      (ih (WeakParameterSymbol.frequencyDeriv l b) (ha.spatialDeriv l)).inclusion _).smul _

end Calculus

/-! ### Decay of the parametrices of `1 - r p` -/

section Parametrix

/-- The orders of the summands in the recursions for the parametrices: `-j - (N + 1 - j)` is at
most `-(N + 1)` for every `j`, with truncated subtraction. -/
private theorem neg_sub_tsub_le (N j : ℕ) :
    -(j : ℝ) - ((N + 1 - j : ℕ) : ℝ) ≤ -((N + 1 : ℕ) : ℝ) := by
  rcases le_total j (N + 1) with h | h
  · rw [Nat.cast_sub h]
    linarith
  · have h' := (Nat.cast_le (α := ℝ)).2 h
    rw [Nat.sub_eq_zero_of_le h]
    push_cast at h' ⊢
    linarith

variable [CompleteSpace V] {p : Symbol n V V d} (hp : p.IsParameterElliptic R)

/-- **The terms of the left parametrix decay in the parameter.** Every term `qⱼ` of the formal left
parametrix of `1 - r p` decays in the parameter: `r qⱼ` is weakly parameter-dependent of order
`-j - d`. -/
theorem hasParameterDecay_leftNormalizedResolventTerms (N : ℕ) :
    (leftNormalizedResolventTerms p hp N).HasParameterDecay := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases N with _ | N
    · rw [show leftNormalizedResolventTerms p hp 0 =
          inclusion (by simp) le_rfl (normalizedResolvent p hp) from
        ext_of_mem fun q r _ ↦ by simp]
      exact (hasParameterDecay_normalizedResolvent hp).inclusion _
    · -- `q_{N+1} = X ∘ r (1 - r p)⁻¹`, where `X = ∑_{j ≤ N} sharpTerm qⱼ p (N + 1 - j)` decays.
      set X : WeakParameterSymbol n R V V d (d - ((N + 1 : ℕ) : ℝ)) :=
        ∑ j ∈ range (N + 1), inclusion (by linarith [neg_sub_tsub_le N j])
          le_rfl ((leftNormalizedResolventTerms p hp j).sharpTerm
            (ofSymbol p : WeakParameterSymbol n R V V d d) (N + 1 - j))
      have hX : X.HasParameterDecay := HasParameterDecay.sum _ fun j hj ↦
        ((ih j (mem_range.1 hj)).sharpTerm_left _ _).inclusion _
      rw [show leftNormalizedResolventTerms p hp (N + 1) =
          inclusion (le_of_eq (by ring)) le_rfl (X.comp (resolvent p hp)) from
        ext_of_mem fun q r _ ↦ by
          simp [X, coefficient_leftNormalizedResolventTerms_succ, coefficient_sum]]
      exact (hX.comp_left _).inclusion _

/-- **The terms of the right parametrix decay in the parameter.** Every term `qⱼ` of the formal
right parametrix of `1 - r p` decays in the parameter: `r qⱼ` is weakly parameter-dependent of
order `-j - d`. -/
theorem hasParameterDecay_rightNormalizedResolventTerms (N : ℕ) :
    (rightNormalizedResolventTerms p hp N).HasParameterDecay := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases N with _ | N
    · rw [show rightNormalizedResolventTerms p hp 0 =
          inclusion (by simp) le_rfl (normalizedResolvent p hp) from
        ext_of_mem fun q r _ ↦ by simp]
      exact (hasParameterDecay_normalizedResolvent hp).inclusion _
    · -- `q_{N+1} = r (1 - r p)⁻¹ ∘ X`, where `X = ∑_{j ≤ N} sharpTerm p qⱼ (N + 1 - j)` decays.
      set X : WeakParameterSymbol n R V V d (d - ((N + 1 : ℕ) : ℝ)) :=
        ∑ j ∈ range (N + 1), inclusion (by linarith [neg_sub_tsub_le N j])
          le_rfl ((ofSymbol p : WeakParameterSymbol n R V V d d).sharpTerm
            (rightNormalizedResolventTerms p hp j) (N + 1 - j))
      have hX : X.HasParameterDecay := HasParameterDecay.sum _ fun j hj ↦
        ((ih j (mem_range.1 hj)).sharpTerm_right _ _).inclusion _
      rw [show rightNormalizedResolventTerms p hp (N + 1) =
          inclusion (le_of_eq (by ring)) le_rfl ((resolvent p hp).comp X) from
        ext_of_mem fun q r _ ↦ by
          simp [X, coefficient_rightNormalizedResolventTerms_succ, coefficient_sum]]
      exact (hX.comp_right _).inclusion _

/-- The truncation `Bₙ = ∑_{j < N} qⱼ` of the formal left parametrix of `1 - r p` decays in the
parameter. -/
theorem hasParameterDecay_leftNormalizedResolventParametrix (N : ℕ) :
    (leftNormalizedResolventParametrix p hp N).HasParameterDecay := by
  induction N with
  | zero => simpa using hasParameterDecay_zero
  | succ N ih =>
    rw [leftNormalizedResolventParametrix_succ]
    exact ih.add ((hasParameterDecay_leftNormalizedResolventTerms hp N).inclusion _)

/-- The truncation `Bₙ = ∑_{j < N} qⱼ` of the formal right parametrix of `1 - r p` decays in the
parameter. -/
theorem hasParameterDecay_rightNormalizedResolventParametrix (N : ℕ) :
    (rightNormalizedResolventParametrix p hp N).HasParameterDecay := by
  induction N with
  | zero => simpa using hasParameterDecay_zero
  | succ N ih =>
    rw [rightNormalizedResolventParametrix_succ]
    exact ih.add ((hasParameterDecay_rightNormalizedResolventTerms hp N).inclusion _)

end Parametrix

/-! ### The Balakrishnan integral of the parametrices -/

section Integral

variable (hR : ∀ t : ℝ, t < 0 → (t : ℂ) ∈ R) (hσ0 : 0 < σ) (hσ1 : σ < 1)

/-- The bookkeeping shared by the truncated left and right parametrices: if the coefficients of `a`
are those of `∑_{j ≤ N} tⱼ`, for decaying symbols `tⱼ` of frequency orders `-j`, then the
Balakrishnan integral of `a` is that of `t₀` (or of any `b` with the coefficients of `t₀`) plus a
symbol of order `-1 - d σ`. -/
private theorem exists_balakrishnanIntegral_eq_add_of_coefficient_eq_sum
    {a : WeakParameterSymbol n R V W d 0} (ha : a.HasParameterDecay)
    {t : ∀ j : ℕ, WeakParameterSymbol n R V W d (-(j : ℝ))} (ht : ∀ j, (t j).HasParameterDecay)
    {N : ℕ} (h : a.coefficient = ∑ j ∈ range (N + 1), (t j).coefficient)
    {b : WeakParameterSymbol n R V W d 0} (hb : b.HasParameterDecay)
    (hb0 : (t 0).coefficient = b.coefficient) :
    ∃ c : Symbol n V W (-1 - d * σ),
      balakrishnanIntegral hR hσ0 hσ1 ha =
        balakrishnanIntegral hR hσ0 hσ1 hb + Symbol.inclusion (by linarith) c := by
  refine ⟨∑ j ∈ range N, Symbol.inclusion (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])
    (balakrishnanIntegral hR hσ0 hσ1 (ht (j + 1))), Symbol.ext ?_⟩
  rw [coefficient_balakrishnanIntegral_congr hR hσ0 hσ1 _
      (HasParameterDecay.sum (range (N + 1)) fun j _ ↦
        (ht j).inclusion (neg_nonpos.2 (Nat.cast_nonneg j)))
      (by simp [h, coefficient_sum]),
    balakrishnanIntegral_sum hR hσ0 hσ1 _ _ ht, sum_range_succ', Symbol.coefficient_add,
    Symbol.coefficient_add, Symbol.coefficient_inclusion _ (balakrishnanIntegral hR hσ0 hσ1 (ht 0)),
    coefficient_balakrishnanIntegral_congr hR hσ0 hσ1 (ht 0) hb hb0, add_comm]
  simp [Symbol.coefficient_sum]

variable [CompleteSpace V] {p : Symbol n V V d} (hp : p.IsParameterElliptic R)

/-- **The Balakrishnan integral of the truncated left parametrix.** For every `N` the Balakrishnan
integral of the truncation `B_{N+1} = ∑_{j ≤ N} qⱼ` of the formal left parametrix of `1 - r p`, a
symbol of order `-d σ`, is the integral of the normalized resolvent `(1 - r p)⁻¹` plus a symbol of
order `-1 - d σ`, the sum of the integrals of the terms `qⱼ`, `1 ≤ j ≤ N`. -/
theorem exists_balakrishnanIntegral_leftNormalizedResolventParametrix_eq_add (N : ℕ) :
    ∃ c : Symbol n V V (-1 - d * σ),
      balakrishnanIntegral hR hσ0 hσ1
          (hasParameterDecay_leftNormalizedResolventParametrix hp (N + 1)) =
        balakrishnanIntegral hR hσ0 hσ1 (hasParameterDecay_normalizedResolvent hp) +
          Symbol.inclusion (by linarith) c :=
  exists_balakrishnanIntegral_eq_add_of_coefficient_eq_sum hR hσ0 hσ1 _
    (hasParameterDecay_leftNormalizedResolventTerms hp)
    (coefficient_leftNormalizedResolventParametrix (N + 1)) _
    (funext fun q ↦ funext fun r ↦ coefficient_leftNormalizedResolventTerms_zero q r)

/-- **The Balakrishnan integral of the truncated right parametrix.** For every `N` the
Balakrishnan integral of the truncation `B_{N+1} = ∑_{j ≤ N} qⱼ` of the formal right parametrix of
`1 - r p`, a symbol of order `-d σ`, is the integral of the normalized resolvent `(1 - r p)⁻¹` plus
a symbol of order `-1 - d σ`, the sum of the integrals of the terms `qⱼ`, `1 ≤ j ≤ N`. -/
theorem exists_balakrishnanIntegral_rightNormalizedResolventParametrix_eq_add (N : ℕ) :
    ∃ c : Symbol n V V (-1 - d * σ),
      balakrishnanIntegral hR hσ0 hσ1
          (hasParameterDecay_rightNormalizedResolventParametrix hp (N + 1)) =
        balakrishnanIntegral hR hσ0 hσ1 (hasParameterDecay_normalizedResolvent hp) +
          Symbol.inclusion (by linarith) c :=
  exists_balakrishnanIntegral_eq_add_of_coefficient_eq_sum hR hσ0 hσ1 _
    (hasParameterDecay_rightNormalizedResolventTerms hp)
    (coefficient_rightNormalizedResolventParametrix (N + 1)) _
    (funext fun q ↦ funext fun r ↦ coefficient_rightNormalizedResolventTerms_zero q r)

end Integral

/-! ### The principal part `p ^ (-σ)` -/

section Power

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  (hR : ∀ t : ℝ, t < 0 → (t : ℂ) ∈ R) (hσ0 : 0 < σ) (hσ1 : σ < 1)
  {p : Symbol n V V d} (hp : p.IsParameterElliptic R)

/-- **The Balakrishnan integral of the left parametrix is `p ^ (-σ)` up to lower order.** For every
`N` there is a symbol `c` of order `-1 - d σ` such that at every `q = (x, ξ)` where `p(q)` is a
strictly positive operator, the Balakrishnan integral of the truncation `B_{N+1} = ∑_{j ≤ N} qⱼ` of
the formal left parametrix of `1 - r p` is `p(q) ^ (-σ) + c(q)`. -/
theorem exists_coefficient_balakrishnanIntegral_leftNormalizedResolventParametrix_eq_rpow_add
    (N : ℕ) :
    ∃ c : Symbol n V V (-1 - d * σ), ∀ q, IsStrictlyPositive (p.coefficient q) →
      (balakrishnanIntegral hR hσ0 hσ1
          (hasParameterDecay_leftNormalizedResolventParametrix hp (N + 1))).coefficient q =
        p.coefficient q ^ (-σ) + c.coefficient q := by
  obtain ⟨c, hc⟩ := exists_balakrishnanIntegral_leftNormalizedResolventParametrix_eq_add hR hσ0 hσ1
    hp N
  exact ⟨c, fun q hq ↦ by
    rw [hc, Symbol.coefficient_add, Pi.add_apply, Symbol.coefficient_inclusion,
      coefficient_balakrishnanIntegral_normalizedResolvent hR hσ0 hσ1 hp hq]⟩

/-- **The Balakrishnan integral of the right parametrix is `p ^ (-σ)` up to lower order.** For
every `N` there is a symbol `c` of order `-1 - d σ` such that at every `q = (x, ξ)` where `p(q)` is
a strictly positive operator, the Balakrishnan integral of the truncation `B_{N+1} = ∑_{j ≤ N} qⱼ`
of the formal right parametrix of `1 - r p` is `p(q) ^ (-σ) + c(q)`. -/
theorem exists_coefficient_balakrishnanIntegral_rightNormalizedResolventParametrix_eq_rpow_add
    (N : ℕ) :
    ∃ c : Symbol n V V (-1 - d * σ), ∀ q, IsStrictlyPositive (p.coefficient q) →
      (balakrishnanIntegral hR hσ0 hσ1
          (hasParameterDecay_rightNormalizedResolventParametrix hp (N + 1))).coefficient q =
        p.coefficient q ^ (-σ) + c.coefficient q := by
  obtain ⟨c, hc⟩ := exists_balakrishnanIntegral_rightNormalizedResolventParametrix_eq_add hR hσ0
    hσ1 hp N
  exact ⟨c, fun q hq ↦ by
    rw [hc, Symbol.coefficient_add, Pi.add_apply, Symbol.coefficient_inclusion,
      coefficient_balakrishnanIntegral_normalizedResolvent hR hσ0 hσ1 hp hq]⟩

end Power

end WeakParameterSymbol

end TauCeti
