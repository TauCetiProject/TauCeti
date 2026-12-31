/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.SmulLeft
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Balakrishnan
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.ParameterOrder.Basic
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
  integrals of its terms, the `j`-th of order `-j - d σ`, since the integral respects linear
  relations between symbols of different orders
  (`TauCeti.WeakParameterSymbol.coefficient_balakrishnanIntegral_sub_sum`). So for `N ≥ 1` it is
  the integral of the normalized resolvent plus a symbol of order `-1 - d σ`, and at every
  `(x, ξ)` where `p(x, ξ)` is a strictly positive operator on a Hilbert space it is
  `p(x, ξ) ^ (-σ)` plus that symbol
  (`exists_coefficient_balakrishnanIntegral_leftNormalizedResolventParametrix_eq_rpow_add` and
  its right counterpart, in the namespace `TauCeti.WeakParameterSymbol`). In this sense the
  integral of the parametrix has principal part `p ^ (-σ)`, the expected symbol of `A^{-σ}`.
* **The full parametrix and its classical integral.** Since every term decays, the terms have an
  asymptotic sum `b ∼ ∑ⱼ qⱼ` whose remainders decay in the parameter
  (`TauCeti.WeakParameterSymbol.exists_isDecayingAsymptoticSum`), a full parametrix of `1 - r p`.
  If `p` is homogeneous of degree `d` at large frequencies, the `qⱼ` are quasi-homogeneous of
  degree `-j` there
  (`TauCeti.WeakParameterSymbol.isQuasiHomogeneousAbove_leftNormalizedResolventTerms`), so the
  Balakrishnan integral of `b` is a classical symbol of order `-d σ`
  (`TauCeti.WeakParameterSymbol.classicalBalakrishnanIntegral`): its homogeneous terms are the
  integrals of the `qⱼ` at large frequencies, and its principal symbol is the integral of the
  normalized resolvent of `p`: `p ^ (-σ)` where `p` is strictly positive, and `T A ^ (-σ) T⁻¹`
  where `p = T A T⁻¹` for a strictly positive `A` read through an isomorphism `T` of Hilbert
  spaces. So the symbol that Seeley's construction assigns to `A^{-σ}`, `0 < σ < 1`, is
  classical when `p` is homogeneous at large frequencies. The comparison of its quantization with
  the operator `A^{-σ}` is not made here.
* **Truncated against full parametrices.** The integral of a truncation `Bₙ` differs from that of
  a full parametrix `b` by a symbol of order `-N - d σ`, the integral of the decaying remainder
  `b - Bₙ`
  (`IsDecayingAsymptoticSum.exists_balakrishnanIntegral_leftNormalizedResolventParametrix_eq_sub`
  and its right counterpart, in the namespace `TauCeti.WeakParameterSymbol`). The truncations are
  the parametrices whose remainders have finite order, as needed to compare them with resolvents;
  this relation is what replaces their integrals by the one symbol, independent of `N`, of `b`.
* **The classical symbol of the truncations.** Combining the last two points, for any symbols `Bₙ`
  with the coefficients of the truncations `∑_{j < N} tⱼ` of terms `tⱼ` that decay and are
  quasi-homogeneous at large frequencies, with `t₀` the normalized resolvent of `p`, there is one
  classical symbol `c` of order `-d σ` such that the integral of every `Bₙ` is `c` up to a symbol of
  order `-N - d σ`
  (`TauCeti.WeakParameterSymbol.exists_classicalSymbol_forall_balakrishnanIntegral_eq_sub`). The
  same holds after multiplication by a smooth function `ψ` of the position, with a classical
  symbol that vanishes where `ψ = 0` and whose principal symbol is `ψ` times the integral of the
  normalized resolvent, and remainders vanishing where `ψ = 0`
  (`exists_classicalSymbol_forall_balakrishnanIntegral_ofSpatial_comp_eq_sub` in the namespace
  `TauCeti.WeakParameterSymbol`).
  The truncations of the parametrices of an expansion `1 - r (p + a₀ + a₁ + ⋯)` are the case of
  interest (`TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Expansion.NegativePower`).

## Main results

* `TauCeti.WeakParameterSymbol.hasParameterDecay_iff_coefficient_mem_weakParameterSymbols`: decay
  in the parameter says that `a` lies in the class `S^{m - d, 1}` of parameter order `1`.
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
* `exists_isDecayingAsymptoticSum_leftNormalizedResolventTerms` and
  `exists_isDecayingAsymptoticSum_rightNormalizedResolventTerms`, in the namespace
  `TauCeti.WeakParameterSymbol`: the full parametrices, asymptotic sums of all the terms with
  remainders decaying in the parameter.
* `exists_classicalSymbol_balakrishnanIntegral_of_isDecayingAsymptoticSum_left` and
  `exists_classicalSymbol_balakrishnanIntegral_of_isDecayingAsymptoticSum_right`, in the namespace
  `TauCeti.WeakParameterSymbol`: for `p` homogeneous at large frequencies, the Balakrishnan
  integral of a full parametrix is a classical symbol of order `-d σ` whose principal symbol at
  nonzero frequencies above the radius of homogeneity is the integral of the normalized resolvent
  of `p`.
* `IsDecayingAsymptoticSum.exists_balakrishnanIntegral_leftNormalizedResolventParametrix_eq_sub`
  and
  `IsDecayingAsymptoticSum.exists_balakrishnanIntegral_rightNormalizedResolventParametrix_eq_sub`,
  in the namespace `TauCeti.WeakParameterSymbol`: the integral of a truncated parametrix with `N`
  terms is that of a full parametrix up to a symbol of order `-N - d σ`.
* `TauCeti.WeakParameterSymbol.exists_classicalSymbol_forall_balakrishnanIntegral_eq_sub`: one
  classical symbol of order `-d σ` is the integral of every truncation up to order `-N - d σ`.
* `exists_classicalSymbol_forall_balakrishnanIntegral_ofSpatial_comp_eq_sub`, in the namespace
  `TauCeti.WeakParameterSymbol`: the same for the truncations cut off by a smooth function of the
  position.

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

open scoped ContDiff

namespace TauCeti

namespace WeakParameterSymbol

variable {n : ℕ} {R : TopologicalSpace.Opens ℂ} {V W U : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U]
  [NormedSpace ℂ U] {d m m' σ : ℝ}

/-! ### Decay as a parameter order -/

/-- A weakly parameter-dependent symbol `a` has parameter decay, as needed for its Balakrishnan
integrals to be symbols, if and only if it lies in `S^{m - d, 1}`. -/
theorem hasParameterDecay_iff_coefficient_mem_weakParameterSymbols (h0 : (0 : ℂ) ∉ R)
    {a : WeakParameterSymbol n R V W d m} :
    a.HasParameterDecay ↔ a.coefficient ∈ weakParameterSymbols n R V W d (m - d) 1 := by
  have h := mem_weakParameterSymbols_intCast_iff (R := R) (d := d) (m := m - d)
    (a := a.coefficient) (k := 1)
  rw [Int.cast_one] at h
  rw [hasParameterDecay_iff, h]
  refine exists_congr fun b ↦ forall₂_congr fun q r ↦ ?_
  by_cases hr : r ∈ R
  · rw [zpow_neg_one, eq_inv_smul_iff₀ (ne_of_mem_of_not_mem hr h0), eq_comm]
  · simp [coefficient_of_notMem _ q r hr]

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

variable [CompleteSpace V] {p : Symbol n V V d} (hp : p.IsParameterElliptic R)

omit [CompleteSpace V] in
/-- **The remainder of the truncated parametrices decays.** If the weakly parameter-dependent
symbols `σⱼₖ` decay in the parameter, so does the sum `remainderTermSum σ N K` of those with
`j < N`, `k < K` and `j + k ≥ min N K`, which the composition terms of the truncated parametrices
leave over (`TauCeti.WeakParameterSymbol.sum_range_sum_range_eq_id_add_smul`). -/
theorem HasParameterDecay.remainderTermSum
    {σ : (j k : ℕ) → WeakParameterSymbol n R V V d (d - ((j + k : ℕ) : ℝ))}
    (hσ : ∀ j k, (σ j k).HasParameterDecay) (N K : ℕ) :
    (remainderTermSum σ N K).HasParameterDecay := by
  rw [remainderTermSum_def]
  exact HasParameterDecay.sum _ fun j _ ↦ HasParameterDecay.sum _ fun l _ ↦ (hσ _ _).inclusion _

/-- **The terms of the left parametrix decay in the parameter.** Every term `qⱼ` of the formal left
parametrix of `1 - r p` decays in the parameter: `r qⱼ` is weakly parameter-dependent of order
`-j - d`. -/
theorem hasParameterDecay_leftNormalizedResolventTerms (N : ℕ) :
    (leftNormalizedResolventTerms p hp N).HasParameterDecay := by
  -- The definition of `qⱼ` is not exposed outside its module, so we compare coefficients.
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases N with _ | N
    · exact (hasParameterDecay_normalizedResolvent hp).of_coefficient_eq (by simp)
        (funext fun q ↦ funext fun r ↦ coefficient_leftNormalizedResolventTerms_zero q r)
    · -- `q_{N+1} = X ∘ r (1 - r p)⁻¹`, where `X = ∑_{j ≤ N} sharpTerm qⱼ p (N + 1 - j)` decays.
      have hX := HasParameterDecay.sum univ fun j (_ : j ∈ (univ : Finset (Fin (N + 1)))) ↦
        ((ih j j.isLt).sharpTerm_left (ofSymbol p : WeakParameterSymbol n R V V d d)
          (N + 1 - j)).inclusion (m' := d - ((N + 1 : ℕ) : ℝ))
          (by rw [Nat.cast_sub j.isLt.le]; push_cast; linarith)
      refine (hX.comp_left (resolvent p hp)).of_coefficient_eq (le_of_eq (by ring)) ?_
      funext q r
      simp [coefficient_leftNormalizedResolventTerms_succ, coefficient_sum,
        ← Fin.sum_univ_eq_sum_range]

/-- **The terms of the right parametrix decay in the parameter.** Every term `qⱼ` of the formal
right parametrix of `1 - r p` decays in the parameter: `r qⱼ` is weakly parameter-dependent of
order `-j - d`. -/
theorem hasParameterDecay_rightNormalizedResolventTerms (N : ℕ) :
    (rightNormalizedResolventTerms p hp N).HasParameterDecay := by
  -- The definition of `qⱼ` is not exposed outside its module, so we compare coefficients.
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases N with _ | N
    · exact (hasParameterDecay_normalizedResolvent hp).of_coefficient_eq (by simp)
        (funext fun q ↦ funext fun r ↦ coefficient_rightNormalizedResolventTerms_zero q r)
    · -- `q_{N+1} = r (1 - r p)⁻¹ ∘ X`, where `X = ∑_{j ≤ N} sharpTerm p qⱼ (N + 1 - j)` decays.
      have hX := HasParameterDecay.sum univ fun j (_ : j ∈ (univ : Finset (Fin (N + 1)))) ↦
        ((ih j j.isLt).sharpTerm_right (ofSymbol p : WeakParameterSymbol n R V V d d)
          (N + 1 - j)).inclusion (m' := d - ((N + 1 : ℕ) : ℝ))
          (by rw [Nat.cast_sub j.isLt.le]; push_cast; linarith)
      refine (hX.comp_right (resolvent p hp)).of_coefficient_eq (le_of_eq (by ring)) ?_
      funext q r
      simp [coefficient_rightNormalizedResolventTerms_succ, coefficient_sum,
        ← Fin.sum_univ_eq_sum_range]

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

/-- **The full left parametrix.** The terms of the formal left parametrix of `1 - r p` have an
asymptotic sum `b ∼ ∑ⱼ qⱼ` whose remainders decay in the parameter. It is in particular a full
left parametrix (`TauCeti.WeakParameterSymbol.IsDecayingAsymptoticSum.isAsymptoticSum`,
`exists_sum_coefficient_sharpTerm_eq_add_of_isAsymptoticSum_leftNormalizedResolventTerms`), and
its Balakrishnan integral is defined. -/
theorem exists_isDecayingAsymptoticSum_leftNormalizedResolventTerms :
    ∃ b : WeakParameterSymbol n R V V d (-((0 : ℕ) : ℝ)),
      b.IsDecayingAsymptoticSum (leftNormalizedResolventTerms p hp) :=
  exists_isDecayingAsymptoticSum (fun _ _ h ↦ neg_le_neg (Nat.cast_le.2 h))
    (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    (hasParameterDecay_leftNormalizedResolventTerms hp)

/-- **The full right parametrix.** The terms of the formal right parametrix of `1 - r p` have an
asymptotic sum `b ∼ ∑ⱼ qⱼ` whose remainders decay in the parameter. It is in particular a full
right parametrix (`TauCeti.WeakParameterSymbol.IsDecayingAsymptoticSum.isAsymptoticSum`,
`exists_sum_coefficient_sharpTerm_eq_add_of_isAsymptoticSum_rightNormalizedResolventTerms`), and
its Balakrishnan integral is defined. -/
theorem exists_isDecayingAsymptoticSum_rightNormalizedResolventTerms :
    ∃ b : WeakParameterSymbol n R V V d (-((0 : ℕ) : ℝ)),
      b.IsDecayingAsymptoticSum (rightNormalizedResolventTerms p hp) :=
  exists_isDecayingAsymptoticSum (fun _ _ h ↦ neg_le_neg (Nat.cast_le.2 h))
    (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    (hasParameterDecay_rightNormalizedResolventTerms hp)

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
  -- `a - ∑_{j < N} t_{j+1}` has the coefficients of `t₀`, hence those of `b`.
  have hab : a.coefficient - ∑ j ∈ range N, (t (j + 1)).coefficient = b.coefficient := by
    rw [h, sum_range_succ', add_sub_cancel_left, hb0]
  refine ⟨∑ j ∈ range N, Symbol.inclusion (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])
    (balakrishnanIntegral hR hσ0 hσ1 (ht (j + 1))), Symbol.ext ?_⟩
  -- The integrals satisfy the same relation, by linearity of the Balakrishnan integral.
  rw [Symbol.coefficient_add, ← coefficient_balakrishnanIntegral_sub_sum hR hσ0 hσ1 (range N) ha
    (fun j ↦ ht (j + 1)) hb hab]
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

/-- **The truncated and the full left parametrix.** If `b ∼ ∑ⱼ qⱼ` is an asymptotic sum, with
remainders decaying in the parameter, of the terms of the formal left parametrix of `1 - r p`
(`TauCeti.WeakParameterSymbol.exists_isDecayingAsymptoticSum_leftNormalizedResolventTerms`), then
for every `N` the Balakrishnan integral of the truncation `Bₙ = ∑_{j < N} qⱼ` is that of `b` minus a
symbol of order `-N - d σ`. -/
theorem
    IsDecayingAsymptoticSum.exists_balakrishnanIntegral_leftNormalizedResolventParametrix_eq_sub
    {b : WeakParameterSymbol n R V V d (-((0 : ℕ) : ℝ))}
    (hb : b.IsDecayingAsymptoticSum (leftNormalizedResolventTerms p hp)) (N : ℕ) :
    ∃ e : Symbol n V V (-N - d * σ),
      balakrishnanIntegral hR hσ0 hσ1 (hasParameterDecay_leftNormalizedResolventParametrix hp N) =
        Symbol.inclusion (le_of_eq (by simp))
            (balakrishnanIntegral hR hσ0 hσ1 hb.hasParameterDecay) -
          Symbol.inclusion (by linarith [Nat.cast_nonneg (α := ℝ) N]) e :=
  hb.exists_balakrishnanIntegral_sum_eq_sub hR hσ0 hσ1 (by simp)
    (neg_nonpos.2 (Nat.cast_nonneg N)) (hasParameterDecay_leftNormalizedResolventTerms hp) _
    (coefficient_leftNormalizedResolventParametrix N)

/-- **The truncated and the full right parametrix.** If `b ∼ ∑ⱼ qⱼ` is an asymptotic sum, with
remainders decaying in the parameter, of the terms of the formal right parametrix of `1 - r p`
(`TauCeti.WeakParameterSymbol.exists_isDecayingAsymptoticSum_rightNormalizedResolventTerms`), then
for every `N` the Balakrishnan integral of the truncation `Bₙ = ∑_{j < N} qⱼ` is that of `b` minus a
symbol of order `-N - d σ`. So the Balakrishnan integrals of the truncations, which come from
parametrices of `1 - r A` with remainders of finite order, all agree with one symbol, independent
of `N`, up to orders tending to `-∞`. -/
theorem
    IsDecayingAsymptoticSum.exists_balakrishnanIntegral_rightNormalizedResolventParametrix_eq_sub
    {b : WeakParameterSymbol n R V V d (-((0 : ℕ) : ℝ))}
    (hb : b.IsDecayingAsymptoticSum (rightNormalizedResolventTerms p hp)) (N : ℕ) :
    ∃ e : Symbol n V V (-N - d * σ),
      balakrishnanIntegral hR hσ0 hσ1 (hasParameterDecay_rightNormalizedResolventParametrix hp N) =
        Symbol.inclusion (le_of_eq (by simp))
            (balakrishnanIntegral hR hσ0 hσ1 hb.hasParameterDecay) -
          Symbol.inclusion (by linarith [Nat.cast_nonneg (α := ℝ) N]) e :=
  hb.exists_balakrishnanIntegral_sum_eq_sub hR hσ0 hσ1 (by simp)
    (neg_nonpos.2 (Nat.cast_nonneg N)) (hasParameterDecay_rightNormalizedResolventTerms hp) _
    (coefficient_rightNormalizedResolventParametrix N)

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

/-! ### The classical symbol of the negative power -/

section Classical

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  (hR : ∀ t : ℝ, t < 0 → (t : ℂ) ∈ R) (hσ0 : 0 < σ) (hσ1 : σ < 1)
  {p : Symbol n V V d} (hp : p.IsParameterElliptic R) {ρ : ℝ}

/-- **The classical Balakrishnan integral of a resolvent parametrix.** Let `b ∼ ∑ⱼ tⱼ` be an
asymptotic sum, with remainders decaying in the parameter, of terms `tⱼ` of orders `-j` that decay
in the parameter and are quasi-homogeneous of degree `-j` above every radius larger than `ρ`, with
`t₀` the normalized resolvent of `p`, homogeneous of degree `d` above `ρ`. Then the Balakrishnan
integral of `b` is a classical symbol of order `-d σ`, whose homogeneous terms are the integrals of
the `tⱼ` at large frequencies and whose principal symbol is the integral of the normalized
resolvent of `p` at nonzero frequencies of norm at least `ρ`: `p(x, ξ) ^ (-σ)` where `p(x, ξ)` is
strictly positive
(`TauCeti.WeakParameterSymbol.coefficient_balakrishnanIntegral_normalizedResolvent`), and
`T A ^ (-σ) T⁻¹` where `p(x, ξ) = T A T⁻¹` for a strictly positive `A` read through an isomorphism
`T` of Hilbert spaces
(`coefficient_balakrishnanIntegral_normalizedResolvent_eq_conjContinuousAlgEquiv_rpow`). This is
the common part of the classical integrals of the full left and right
parametrices of `1 - r p` and of an expansion `1 - r (p + a₀ + a₁ + ⋯)`. -/
theorem exists_classicalSymbol_balakrishnanIntegral_of_isDecayingAsymptoticSum
    {t : ∀ j : ℕ, WeakParameterSymbol n R V V d (-(j : ℝ))} (ht : ∀ j, (t j).HasParameterDecay)
    (htq : ∀ j ρ', ρ < ρ' → (t j).IsQuasiHomogeneousAbove (-j) ρ')
    (ht0 : (t 0).coefficient = (normalizedResolvent p hp).coefficient)
    (hpd : p.IsHomogeneousAbove d ρ) {b : WeakParameterSymbol n R V V d (-((0 : ℕ) : ℝ))}
    (hb : b.IsDecayingAsymptoticSum t) :
    ∃ a : ClassicalSymbol n V V (0 - d * σ),
      a.toSymbol.coefficient = (balakrishnanIntegral hR hσ0 hσ1 hb.hasParameterDecay).coefficient ∧
      (∀ j ρ', ρ < ρ' → ∀ x ξ, ρ' ≤ ‖ξ‖ → ξ ≠ 0 →
        (a.term j).coefficient (x, ξ) =
          (balakrishnanIntegral hR hσ0 hσ1 (ht j)).coefficient (x, ξ)) ∧
      ∀ x ξ, ρ ≤ ‖ξ‖ → ξ ≠ 0 →
        a.principal.coefficient (x, ξ) =
          (balakrishnanIntegral hR hσ0 hσ1 (hasParameterDecay_normalizedResolvent hp)).coefficient
            (x, ξ) := by
  -- Reindex the expansion by the orders `0 - j` of `classicalBalakrishnanIntegral`.
  set bs : ∀ j : ℕ, WeakParameterSymbol n R V V d (0 - j) := fun j ↦
    inclusion (le_of_eq (by ring)) le_rfl (t j)
  set b₀ : WeakParameterSymbol n R V V d 0 := inclusion (by simp) le_rfl b
  have hb' : IsDecayingAsymptoticSum (ms := fun j : ℕ ↦ 0 - j) (inclusion (by simp) le_rfl b₀)
      bs := by
    refine isDecayingAsymptoticSum_iff.2 fun N ↦ ?_
    obtain ⟨c, hc, hbc⟩ := isDecayingAsymptoticSum_iff.1 hb N
    exact ⟨inclusion (le_of_eq (by ring)) le_rfl c, hc.inclusion _, by simpa [bs, b₀] using hbc⟩
  have hbq : ∀ j ρ', ρ < ρ' → (bs j).IsQuasiHomogeneousAbove (0 - j) ρ' := fun j ρ' hρ' ↦
    ((htq j ρ' hρ').inclusion _).congr_degree (by ring)
  have hbs : ∀ j, ∃ ρ', (bs j).IsQuasiHomogeneousAbove (0 - j) ρ' := fun j ↦
    ⟨ρ + 1, hbq j _ (lt_add_one ρ)⟩
  have hρ : (bs 0).IsQuasiHomogeneousAbove (0 - ((0 : ℕ) : ℝ)) ρ :=
    isQuasiHomogeneousAbove_iff.2 fun x ξ hξ r hr s hs hsr ↦ by
      simpa [bs, ht0] using isQuasiHomogeneousAbove_iff.1
        (isQuasiHomogeneousAbove_normalizedResolvent (hp := hp) hpd) x ξ hξ r hr s hs hsr
  refine ⟨classicalBalakrishnanIntegral hR hσ0 hσ1 b₀ bs hbs hb', ?_,
    fun j ρ' hρ' x ξ hξ hξ0 ↦ ?_, fun x ξ hξ hξ0 ↦ ?_⟩
  · rw [toSymbol_classicalBalakrishnanIntegral]
    funext q
    simp [coefficient_balakrishnanIntegral, b₀]
  · rw [coefficient_term_classicalBalakrishnanIntegral hR hσ0 hσ1 hbs hb' j (hbq j ρ' hρ') hξ hξ0]
    simp [coefficient_balakrishnanIntegral, bs]
  · rw [coefficient_principal_classicalBalakrishnanIntegral hR hσ0 hσ1 hbs hb' hρ hξ hξ0]
    simp [coefficient_balakrishnanIntegral, bs, ht0]

/-- **The Balakrishnan integrals of truncated parametrices are classical up to any order.** In the
setting of `exists_classicalSymbol_balakrishnanIntegral_of_isDecayingAsymptoticSum` (namespace
`TauCeti.WeakParameterSymbol`), let `Bₙ` be symbols of frequency order `0` that decay in the
parameter and have the coefficients of the truncations `∑_{j < N} tⱼ`. Then there is one classical
symbol `c` of order `-d σ`, whose homogeneous terms are the integrals of the `tⱼ` at large
frequencies and whose principal symbol is the integral of the normalized resolvent of `p` at
nonzero frequencies of norm at least `ρ`, such that for every `N` the Balakrishnan integral of `Bₙ`
is `c` minus a symbol of order `-N - d σ`. No asymptotic sum of the `tⱼ` appears in the statement:
the truncations, whose remainders as parametrices have finite order, are the symbols that operator
identities produce, and the same `c` describes the integrals of all of them. -/
theorem exists_classicalSymbol_forall_balakrishnanIntegral_eq_sub
    {t : ∀ j : ℕ, WeakParameterSymbol n R V V d (-(j : ℝ))} (ht : ∀ j, (t j).HasParameterDecay)
    (htq : ∀ j ρ', ρ < ρ' → (t j).IsQuasiHomogeneousAbove (-j) ρ')
    (ht0 : (t 0).coefficient = (normalizedResolvent p hp).coefficient)
    (hpd : p.IsHomogeneousAbove d ρ) {B : ℕ → WeakParameterSymbol n R V V d 0}
    (hB : ∀ N, (B N).HasParameterDecay)
    (hBt : ∀ N, (B N).coefficient = ∑ j ∈ range N, (t j).coefficient) :
    ∃ c : ClassicalSymbol n V V (0 - d * σ),
      (∀ j ρ', ρ < ρ' → ∀ x ξ, ρ' ≤ ‖ξ‖ → ξ ≠ 0 →
        (c.term j).coefficient (x, ξ) =
          (balakrishnanIntegral hR hσ0 hσ1 (ht j)).coefficient (x, ξ)) ∧
      (∀ x ξ, ρ ≤ ‖ξ‖ → ξ ≠ 0 →
        c.principal.coefficient (x, ξ) =
          (balakrishnanIntegral hR hσ0 hσ1 (hasParameterDecay_normalizedResolvent hp)).coefficient
            (x, ξ)) ∧
      ∀ N : ℕ, ∃ e : Symbol n V V (-N - d * σ),
        balakrishnanIntegral hR hσ0 hσ1 (hB N) =
          c.toSymbol - Symbol.inclusion (by linarith [Nat.cast_nonneg (α := ℝ) N]) e := by
  -- The integral of an asymptotic sum `b ∼ ∑ⱼ tⱼ` is classical, and that of every truncation
  -- differs from it by the integral of the remainder `b - ∑_{j < N} tⱼ`.
  obtain ⟨b, hb⟩ := exists_isDecayingAsymptoticSum (fun _ _ h ↦ neg_le_neg (Nat.cast_le.2 h))
    (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) ht
  obtain ⟨c, hc, hterm, hprin⟩ :=
    exists_classicalSymbol_balakrishnanIntegral_of_isDecayingAsymptoticSum hR hσ0 hσ1 hp ht htq
      ht0 hpd hb
  refine ⟨c, hterm, hprin, fun N ↦ ?_⟩
  obtain ⟨e, he⟩ := hb.exists_balakrishnanIntegral_sum_eq_sub hR hσ0 hσ1 (by simp)
    (neg_nonpos.2 (Nat.cast_nonneg N)) ht (hB N) (hBt N)
  refine ⟨e, Symbol.ext ?_⟩
  simp [he, hc]

/-- **The Balakrishnan integrals of truncated parametrices, cut off in the position.** In the
setting of `exists_classicalSymbol_forall_balakrishnanIntegral_eq_sub` (namespace
`TauCeti.WeakParameterSymbol`), let `ψ` be a smooth real function of the position. There is one
classical symbol `c` of order `-d σ`, vanishing at the positions where `ψ = 0`, whose principal
symbol at nonzero frequencies of norm at least `ρ` is `ψ(x)` times the integral of the normalized
resolvent of `p`, such that for every `N` the Balakrishnan integral of `ψ Bₙ` is `c` minus a symbol
of order `-N - d σ` vanishing where `ψ = 0`. These are the symbols whose quantizations, between
cutoffs of a chart, appear in Balakrishnan's formula for the negative powers of an operator on a
manifold. -/
theorem exists_classicalSymbol_forall_balakrishnanIntegral_ofSpatial_comp_eq_sub
    {t : ∀ j : ℕ, WeakParameterSymbol n R V V d (-(j : ℝ))} (ht : ∀ j, (t j).HasParameterDecay)
    (htq : ∀ j ρ', ρ < ρ' → (t j).IsQuasiHomogeneousAbove (-j) ρ')
    (ht0 : (t 0).coefficient = (normalizedResolvent p hp).coefficient)
    (hpd : p.IsHomogeneousAbove d ρ) {B : ℕ → WeakParameterSymbol n R V V d 0}
    (hB : ∀ N, (B N).HasParameterDecay)
    (hBt : ∀ N, (B N).coefficient = ∑ j ∈ range N, (t j).coefficient)
    {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ∃ c : ClassicalSymbol n V V (0 - d * σ),
      (∀ x ξ, ρ ≤ ‖ξ‖ → ξ ≠ 0 →
        c.principal.coefficient (x, ξ) = ψ x •
          (balakrishnanIntegral hR hσ0 hσ1 (hasParameterDecay_normalizedResolvent hp)).coefficient
            (x, ξ)) ∧
      (∀ x, ψ x = 0 → ∀ ξ, c.toSymbol.coefficient (x, ξ) = 0) ∧
      ∀ N : ℕ, ∃ e : Symbol n V V (-N - d * σ),
        (∀ x, ψ x = 0 → ∀ ξ, e.coefficient (x, ξ) = 0) ∧
        (balakrishnanIntegral hR hσ0 hσ1 (HasParameterDecay.comp_right
          (ofSymbol (Symbol.ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ V)
            (hψ.smul contDiff_const))) (hB N))).coefficient =
          c.toSymbol.coefficient - e.coefficient := by
  obtain ⟨c, -, hprin, hc⟩ :=
    exists_classicalSymbol_forall_balakrishnanIntegral_eq_sub hR hσ0 hσ1 hp ht htq ht0 hpd hB hBt
  have hψc : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ ψ) := Complex.ofRealCLM.contDiff.comp hψ
  refine ⟨c.smulLeft hψc, fun x ξ hξ hξ0 ↦ ?_, fun x hx ξ ↦ by simp [hx], fun N ↦ ?_⟩
  · simp [ClassicalSymbol.coefficient_principal_smulLeft, hprin x ξ hξ hξ0, Complex.coe_smul]
  -- Multiplying by `ψ` commutes with the integral, so it passes to `c` and to the remainder.
  obtain ⟨e, he⟩ := hc N
  refine ⟨Symbol.smulLeft hψc e, fun x hx ξ ↦ by simp [hx], funext fun q ↦ ?_⟩
  rw [balakrishnanIntegral_ofSymbol_comp (ha := hB N)]
  simp [he, Complex.coe_smul]

/-- **Seeley's symbol of the negative power is classical (left parametrix).** Let `p` be a symbol
of order `d` with values in the operators on a complex Hilbert space, parameter-elliptic on a set
of reciprocal parameters containing the open negative real axis and homogeneous of degree `d`
above the radius `ρ`, and let `0 < σ < 1`. For every asymptotic sum `b ∼ ∑ⱼ qⱼ` of the terms of
the formal left parametrix of `1 - r p` whose remainders decay in the parameter (such sums exist,
`TauCeti.WeakParameterSymbol.exists_isDecayingAsymptoticSum_leftNormalizedResolventTerms`), the
Balakrishnan integral of `b`, the symbol of `A^{-σ}` in Seeley's construction, is a classical
symbol of order `-d σ`:

* its homogeneous term of degree `-d σ - j` is the Balakrishnan integral of `qⱼ` at frequencies of
  norm at least any radius larger than `ρ`;
* its principal symbol at every nonzero frequency of norm at least `ρ` is the Balakrishnan
  integral of the normalized resolvent of `p`, which is `p(x, ξ) ^ (-σ)` where `p(x, ξ)` is
  strictly positive. -/
theorem exists_classicalSymbol_balakrishnanIntegral_of_isDecayingAsymptoticSum_left
    (hpd : p.IsHomogeneousAbove d ρ) {b : WeakParameterSymbol n R V V d (-((0 : ℕ) : ℝ))}
    (hb : b.IsDecayingAsymptoticSum (leftNormalizedResolventTerms p hp)) :
    ∃ a : ClassicalSymbol n V V (0 - d * σ),
      a.toSymbol.coefficient = (balakrishnanIntegral hR hσ0 hσ1 hb.hasParameterDecay).coefficient ∧
      (∀ j ρ', ρ < ρ' → ∀ x ξ, ρ' ≤ ‖ξ‖ → ξ ≠ 0 →
        (a.term j).coefficient (x, ξ) = (balakrishnanIntegral hR hσ0 hσ1
          (hasParameterDecay_leftNormalizedResolventTerms hp j)).coefficient (x, ξ)) ∧
      ∀ x ξ, ρ ≤ ‖ξ‖ → ξ ≠ 0 →
        a.principal.coefficient (x, ξ) =
          (balakrishnanIntegral hR hσ0 hσ1 (hasParameterDecay_normalizedResolvent hp)).coefficient
            (x, ξ) :=
  exists_classicalSymbol_balakrishnanIntegral_of_isDecayingAsymptoticSum hR hσ0 hσ1 hp
    (hasParameterDecay_leftNormalizedResolventTerms hp)
    (fun j _ hρ' ↦ isQuasiHomogeneousAbove_leftNormalizedResolventTerms hpd hρ' j)
    (funext fun q ↦ funext fun r ↦ coefficient_leftNormalizedResolventTerms_zero q r) hpd hb

/-- **Seeley's symbol of the negative power is classical (right parametrix).** The counterpart of
`exists_classicalSymbol_balakrishnanIntegral_of_isDecayingAsymptoticSum_left` for an asymptotic
sum `b ∼ ∑ⱼ qⱼ`, with remainders decaying in the parameter, of the terms of the formal right
parametrix of `1 - r p`: the Balakrishnan integral of `b` is a classical symbol of order `-d σ`,
with homogeneous terms the integrals of the `qⱼ` at large frequencies and principal symbol the
integral of the normalized resolvent of `p`, which is `p(x, ξ) ^ (-σ)` where `p(x, ξ)` is strictly
positive. -/
theorem exists_classicalSymbol_balakrishnanIntegral_of_isDecayingAsymptoticSum_right
    (hpd : p.IsHomogeneousAbove d ρ) {b : WeakParameterSymbol n R V V d (-((0 : ℕ) : ℝ))}
    (hb : b.IsDecayingAsymptoticSum (rightNormalizedResolventTerms p hp)) :
    ∃ a : ClassicalSymbol n V V (0 - d * σ),
      a.toSymbol.coefficient = (balakrishnanIntegral hR hσ0 hσ1 hb.hasParameterDecay).coefficient ∧
      (∀ j ρ', ρ < ρ' → ∀ x ξ, ρ' ≤ ‖ξ‖ → ξ ≠ 0 →
        (a.term j).coefficient (x, ξ) = (balakrishnanIntegral hR hσ0 hσ1
          (hasParameterDecay_rightNormalizedResolventTerms hp j)).coefficient (x, ξ)) ∧
      ∀ x ξ, ρ ≤ ‖ξ‖ → ξ ≠ 0 →
        a.principal.coefficient (x, ξ) =
          (balakrishnanIntegral hR hσ0 hσ1 (hasParameterDecay_normalizedResolvent hp)).coefficient
            (x, ξ) :=
  exists_classicalSymbol_balakrishnanIntegral_of_isDecayingAsymptoticSum hR hσ0 hσ1 hp
    (hasParameterDecay_rightNormalizedResolventTerms hp)
    (fun j _ hρ' ↦ isQuasiHomogeneousAbove_rightNormalizedResolventTerms hpd hρ' j)
    (funext fun q ↦ funext fun r ↦ coefficient_rightNormalizedResolventTerms_zero q r) hpd hb

end Classical

end WeakParameterSymbol

/-! ### Large negative spectral parameters -/

/-- **Large negative spectral parameters.** Let `R` be a set of reciprocal spectral parameters
containing the open negative real axis, and `r₀ᵢ > 0` finitely many radii. For
`τ > ∑ᵢ r₀ᵢ⁻¹`, the spectral parameter `-τ` is nonzero and its reciprocal lies in every
`R ∩ {‖r‖ < r₀ᵢ}`. Parametrices built from symbols that are elliptic with parameter only for small
reciprocal parameters, in each of finitely many charts, are thus available on the half-line
`{-τ | τ > ∑ᵢ r₀ᵢ⁻¹}`, as Balakrishnan's formula for the negative powers needs. -/
theorem neg_ofReal_ne_zero_and_inv_mem_of_sum_inv_lt {ι : Type*} [Fintype ι] {r₀ : ι → ℝ}
    (hr₀ : ∀ i, 0 < r₀ i) {R : TopologicalSpace.Opens ℂ} (hR : ∀ τ : ℝ, τ < 0 → (τ : ℂ) ∈ R)
    {τ : ℝ} (hτ : ∑ i, (r₀ i)⁻¹ < τ) :
    -(τ : ℂ) ≠ 0 ∧ ∀ i, (-(τ : ℂ))⁻¹ ∈ (R ⊓ ⟨Metric.ball 0 (r₀ i), Metric.isOpen_ball⟩ :
      TopologicalSpace.Opens ℂ) := by
  have hτ0 : 0 < τ := (sum_nonneg fun i _ ↦ (inv_pos.2 (hr₀ i)).le).trans_lt hτ
  refine ⟨neg_ne_zero.2 (Complex.ofReal_ne_zero.2 hτ0.ne'), fun i ↦ ?_⟩
  rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_inf, Set.mem_inter_iff, SetLike.mem_coe,
    TopologicalSpace.Opens.coe_mk]
  refine ⟨?_, ?_⟩
  · rw [← Complex.ofReal_neg, ← Complex.ofReal_inv]
    exact hR _ (inv_neg_iff.2 (neg_neg_iff_pos.2 hτ0))
  · simp only [Metric.mem_ball, dist_zero_right, inv_neg, norm_neg, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hτ0.le]
    refine (inv_lt_comm₀ hτ0 (hr₀ i)).2 (lt_of_le_of_lt ?_ hτ)
    exact single_le_sum (fun j _ ↦ (inv_pos.2 (hr₀ j)).le) (mem_univ i)

/-- **Negative spectral parameters.** Let `Rᵢ` be sets of reciprocal spectral parameters
containing the open negative real axis. For `τ > 0`, the spectral parameter `-τ` is nonzero and
its reciprocal lies in every `Rᵢ`. Parametrices built from symbols that are elliptic with
parameter on the whole of the `Rᵢ` are thus available on the whole half-line `{-τ | τ > 0}`. -/
theorem neg_ofReal_ne_zero_and_forall_inv_mem {ι : Type*} {R : ι → TopologicalSpace.Opens ℂ}
    (hR : ∀ i, ∀ τ : ℝ, τ < 0 → (τ : ℂ) ∈ R i) {τ : ℝ} (hτ : 0 < τ) :
    -(τ : ℂ) ≠ 0 ∧ ∀ i, (-(τ : ℂ))⁻¹ ∈ R i := by
  refine ⟨neg_ne_zero.2 (Complex.ofReal_ne_zero.2 hτ.ne'), fun i ↦ ?_⟩
  rw [inv_neg, ← Complex.ofReal_inv, ← Complex.ofReal_neg]
  exact hR i _ (neg_neg_iff_pos.2 (inv_pos.2 hτ))

end TauCeti
