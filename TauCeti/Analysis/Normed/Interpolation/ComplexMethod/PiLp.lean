/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Basic
public import TauCeti.Analysis.Normed.Interpolation.PiLp
public import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Density
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Map
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.SemicontinuousMajorant
import TauCeti.MeasureTheory.Integral.GeometricMean

/-!
# Complex interpolation of finite `ℓ^q` sums: `[ℓ^{q₀}(X₀), ℓ^{q₁}(X₁)]_θ = ℓ^q([X₀, X₁]_θ)`

Let `(X₀, X₁)` be a compatible couple of complex normed spaces, `ι` a finite index type,
`1 ≤ q₀, q₁ ≤ ∞`, `0 ≤ θ ≤ 1` and `1 / q = (1 - θ) / q₀ + θ / q₁`, with `q < ∞` unless
`q₀ = q₁ = ∞`. Every finite family `u` of
elements of `[X₀, X₁]_θ` is an element of the complex interpolation space of the couple
`(ℓ^{q₀}(ι; X₀), ℓ^{q₁}(ι; X₁))` (`TauCeti.CompatibleCouple.piLp`), with

`‖u‖_{[ℓ^{q₀}(X₀), ℓ^{q₁}(X₁)]_θ} ≤ ‖(‖u k‖_θ)_k‖_{ℓ^q}`.

Conversely, every element `v` of `[ℓ^{q₀}(X₀), ℓ^{q₁}(X₁)]_θ` has its coordinates `v k` in
`[X₀, X₁]_θ` (`TauCeti.CompatibleCouple.ComplexMethodSpace.piLpProj`), and for `0 < θ < 1`

`‖(‖v k‖_θ)_k‖_{ℓ^q} ≤ ‖v‖_{[ℓ^{q₀}(X₀), ℓ^{q₁}(X₁)]_θ}`.

Together they give the identity `[ℓ^{q₀}(X₀), ℓ^{q₁}(X₁)]_θ = ℓ^q([X₀, X₁]_θ)` with equal norms
for `0 < θ < 1` (Bergh–Löfström, Theorem 5.1.2, for finite sequences).

## Main declarations

* `TauCeti.CompatibleCouple.ComplexMethodSpace.ofPiLp`: the inclusion
  `ℓ^q([X₀, X₁]_θ) → [ℓ^{q₀}(X₀), ℓ^{q₁}(X₁)]_θ`, a continuous linear map of norm at most one
  (`norm_ofPiLp_le`) lying over the identity of `ι → V`
  (`sumSpaceEmbed_toSum_ofPiLp`).
* `TauCeti.CompatibleCouple.ComplexMethodSpace.piLpProj`: the coordinate projections
  `[ℓ^{q₀}(X₀), ℓ^{q₁}(X₁)]_θ → [X₀, X₁]_θ`, of norm at most one, which are left inverse to
  `ofPiLp` (`piLpProj_ofPiLp`) and jointly right inverse to it (`ofPiLp_toLp_piLpProj`).
* `TauCeti.CompatibleCouple.ComplexMethodSpace.norm_toLp_piLpProj_le`: the reverse inequality
  `‖(‖v k‖_θ)_k‖_{ℓ^q} ≤ ‖v‖` for `0 < θ < 1`, so that `ofPiLp` preserves norms
  (`norm_ofPiLp`).
* `TauCeti.CompatibleCouple.ComplexMethodSpace.piLpEquiv`: for `0 < θ < 1`, the linear isometry
  equivalence `ℓ^q([X₀, X₁]_θ) ≃ₗᵢ[ℂ] [ℓ^{q₀}(X₀), ℓ^{q₁}(X₁)]_θ`.
* `TauCeti.CompatibleCouple.ComplexMethodSpace.piLpReflEquiv`: for a single normed space `X`, the
  linear isometry equivalence `[ℓ^{q₀}(X), ℓ^{q₁}(X)]_θ ≃ₗᵢ[ℂ] ℓ^q(X)` with plain values.

## The argument

Normalize so that `N = ‖(c k)_k‖_{ℓ^q}` with `c k > ‖u k‖_θ`, and pick bounded-boundary strip
functions `F k` with `F k θ = u k` and boundary traces of norm less than `c k`. Put `b k = c k / N`
and `r_j = q / q_j` (with `q / ∞ = 0`; `r_j = 1` when `q = ∞`), so that `(1 - θ) r₀ + θ r₁ = 1`.
The family

`z ↦ (b k ^ ((z - θ) (r₁ - r₀)) F k z)_k`

is a bounded-boundary strip function for the couple of `ℓ^q` sums with value `u` at `θ`. On the
line `re z = j` its `k`-th coordinate has norm at most `b k ^ ((j - θ) (r₁ - r₀)) c k =
N b k ^ r_j`, and `‖(N b k ^ r_j)_k‖_{ℓ^{q_j}} = N (∑ₖ b k ^ q) ^ (1 / q_j) = N`. Letting
`c k ↓ ‖u k‖_θ` gives the bound.

For the reverse inequality with `q < ∞` (the case `q = ∞` is the coordinatewise bound), rescale
so that `‖v‖ < 1` and pick a bounded-boundary strip function `F` with `F θ = v` and boundary traces
`g₀, g₁` of norm less than one. Its `k`-th coordinate is a strip function for `(X₀, X₁)`, so
Calderón's logarithmic bound (`norm_le_exp_stripPoisson`) gives, for every `ε > 0`,

`‖v k‖_θ ≤ exp (∫ P(θ, t) log (‖g₀ t k‖ + ε) dt + ∫ P(1 - θ, t) log (‖g₁ t k‖ + ε) dt)`,

with the strip Poisson kernels `P(θ, ·)` and `P(1 - θ, ·)` of masses `1 - θ` and `θ`. Raised to
the power `q`, the right side is a geometric mean against the weights `(q / q₀) P(θ, ·)` and
`(q / q₁) P(1 - θ, ·)` of total mass one (a weight with `q / ∞ = 0` drops out), so the
geometric–arithmetic mean inequality bounds `‖v k‖_θ ^ q` by the corresponding integrals of
`‖g₀ t k‖ ^ q₀` and `‖g₁ t k‖ ^ q₁`, up to errors vanishing with `ε`. Summed over `k`, the
integrands become `‖g₀ t‖ ^ q₀ ≤ 1` and `‖g₁ t‖ ^ q₁ ≤ 1`, so `∑ₖ ‖v k‖_θ ^ q ≤ 1`
(`TauCeti.sum_rpow_le_one_of_forall_le_exp`).

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223,
  Springer, 1976, §4.3 (Lemma 4.3.2) and §5.1 (Theorem 5.1.2).
-/

public noncomputable section

open Complex Complex.HadamardThreeLines Set
open scoped ENNReal

namespace TauCeti.CompatibleCouple

variable {X₀ X₁ V : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  {C : CompatibleCouple ℂ X₀ X₁ V} {ι : Type*} [Fintype ι]
  {q₀ q₁ q : ℝ≥0∞} [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] {θ : ℝ}

/-! ### The scalar multipliers `b ^ ((z - θ) s)` -/

section Coefficient

/-- On a boundary line `re w = j`, the multiplier `b ^ ((w - θ) s)` turns a bound `‖x‖ ≤ c` with
`c = N b` into `‖b ^ ((w - θ) s) • x‖ ≤ N b ^ r` for the exponent `r = (j - θ) s + 1`. -/
private theorem norm_cpow_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {b N c : ℝ} (hb : 0 < b) (hc : c = N * b) {w : ℂ} {j s r : ℝ} (hw : w.re = j)
    (hr : (j - θ) * s + 1 = r) {x : E} (hx : ‖x‖ ≤ c) :
    ‖(b : ℂ) ^ ((w - θ) * (s : ℂ)) • x‖ ≤ ‖N * b ^ r‖ := by
  have hre : ((w - θ) * (s : ℂ)).re = (j - θ) * s := by
    simp only [mul_re, sub_re, ofReal_re, ofReal_im, mul_zero, sub_zero, hw]
  calc ‖(b : ℂ) ^ ((w - θ) * (s : ℂ)) • x‖ = b ^ ((j - θ) * s) * ‖x‖ := by
        rw [norm_smul, norm_cpow_eq_rpow_re_of_pos hb, hre]
    _ ≤ b ^ ((j - θ) * s) * c := by gcongr
    _ = N * b ^ r := by rw [← hr, Real.rpow_add_one hb.ne', hc]; ring
    _ ≤ ‖N * b ^ r‖ := Real.le_norm_self _

end Coefficient

/-! ### The inclusion `ℓ^q([X₀, X₁]_θ) ⊆ [ℓ^{q₀}(X₀), ℓ^{q₁}(X₁)]_θ` -/

section Inclusion

/-- Coordinatewise bounded-boundary strip functions `F k`, multiplied by entire scalars `m k`
bounded on the strip, assemble into a bounded-boundary strip function `z ↦ (m k z • F k z)_k` of
the couple `(ℓ^{q₀}(X₀), ℓ^{q₁}(X₁))`. -/
private theorem isBoundedStripFunction_sum_sumSingle_smul [DecidableEq ι]
    {F : ι → ℂ → C.SumSpace}
    {g : ι → BoundedContinuousFunction ℝ X₀ × BoundedContinuousFunction ℝ X₁}
    (hF : ∀ k, C.IsBoundedStripFunction (F k) (g k)) {m : ι → ℂ → ℂ}
    (hm : ∀ k, Differentiable ℂ (m k)) {K : ι → ℝ}
    (hK : ∀ k, ∀ z ∈ verticalClosedStrip 0 1, ‖m k z‖ ≤ K k)
    {G : BoundedContinuousFunction ℝ (PiLp q₀ fun _ : ι => X₀) ×
      BoundedContinuousFunction ℝ (PiLp q₁ fun _ : ι => X₁)}
    (hG₀ : ∀ t, G.1 t = WithLp.toLp q₀ fun k => m k (t * I) • (g k).1 t)
    (hG₁ : ∀ t, G.2 t = WithLp.toLp q₁ fun k => m k (1 + t * I) • (g k).2 t) :
    (C.piLp ι q₀ q₁).IsBoundedStripFunction
      (∑ k, fun z => C.sumSingle q₀ q₁ k (m k z • F k z)) G := by
  choose M hM using fun k => (hF k).exists_norm_le
  refine ⟨Finset.sum_induction _ (fun f => DiffContOnCl ℂ f (verticalStrip 0 1))
      (fun _ _ => DiffContOnCl.add) diffContOnCl_const fun k _ =>
        (C.sumSingle q₀ q₁ k).differentiable.comp_diffContOnCl
          ((hm k).diffContOnCl.smul (hF k).diffContOnCl),
    isBounded_iff_forall_norm_le.2 ⟨∑ k : ι, ‖C.sumSingle q₀ q₁ k‖ * (K k * M k), ?_⟩,
    fun t => ?_, fun t => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [Finset.sum_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    refine ((C.sumSingle q₀ q₁ k).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [norm_smul]
    exact mul_le_mul (hK k z hz) (hM k z hz) (norm_nonneg _) ((norm_nonneg _).trans (hK k z hz))
  · conv_rhs => rw [← PiLp.univ_sum_single (G.1 t)]
    simp [hG₀, map_sum, (hF _).apply_mul_I]
  · conv_rhs => rw [← PiLp.univ_sum_single (G.2 t)]
    simp [hG₁, map_sum, (hF _).apply_one_add_mul_I]

/-- The core estimate: if `c k > ‖u k‖_θ` and the families `(N (c k / N) ^ r_j)_k` have
`ℓ^{q_j}` norm at most `N`, for exponents with `(1 - θ) r₀ + θ r₁ = 1`, then `u` is an element of
`[ℓ^{q₀}(X₀), ℓ^{q₁}(X₁)]_θ` of norm at most `N`. -/
private theorem exists_sumSpaceEmbed_toSum_eq_and_norm_le_of_lt (hθ : θ ∈ Icc 0 1) {r₀ r₁ : ℝ}
    (hr : (1 - θ) * r₀ + θ * r₁ = 1) (u : ι → C.ComplexMethodSpace θ) {c : ι → ℝ}
    (hc : ∀ k, ‖u k‖ < c k) {N : ℝ} (hN : 0 < N)
    (h₀ : ‖WithLp.toLp q₀ fun k => N * (c k / N) ^ r₀‖ ≤ N)
    (h₁ : ‖WithLp.toLp q₁ fun k => N * (c k / N) ^ r₁‖ ≤ N) :
    ∃ v : (C.piLp ι q₀ q₁).ComplexMethodSpace θ,
      (C.piLp ι q₀ q₁).sumSpaceEmbed (ComplexMethodSpace.toSum v) =
        (fun k => C.sumSpaceEmbed (ComplexMethodSpace.toSum (u k))) ∧ ‖v‖ ≤ N := by
  classical
  choose F g hF hFθ hg using fun k =>
    (ComplexMethodSpace.norm_lt_iff_exists_isBoundedStripFunction hθ).1 (hc k)
  have hb (k : ι) : 0 < c k / N := div_pos ((norm_nonneg _).trans_lt (hc k)) hN
  have hcN (k : ι) : c k = N * (c k / N) := by field_simp
  -- the multiplier `(c k / N) ^ ((z - θ) (r₁ - r₀))` of the `k`-th coordinate
  set m : ι → ℂ → ℂ := fun k z => ((c k / N : ℝ) : ℂ) ^ ((z - θ) * ((r₁ - r₀ : ℝ) : ℂ))
  have hm (k : ι) : Differentiable ℂ (m k) :=
    ((differentiable_id.sub_const _).mul_const _).const_cpow (.inl (by exact_mod_cast (hb k).ne'))
  -- on the line `re z = j`, the `k`-th coordinate has norm at most `N (c k / N) ^ r_j`
  have hb₀ (k : ι) (t : ℝ) : ‖m k (t * I) • (g k).1 t‖ ≤ ‖N * (c k / N) ^ r₀‖ :=
    norm_cpow_smul_le (j := 0) (hb k) (hcN k) (by simp) (by linear_combination -hr)
      (((g k).1.norm_coe_le_norm t).trans ((norm_fst_le _).trans (hg k).le))
  have hb₁ (k : ι) (t : ℝ) : ‖m k (1 + t * I) • (g k).2 t‖ ≤ ‖N * (c k / N) ^ r₁‖ :=
    norm_cpow_smul_le (j := 1) (hb k) (hcN k) (by simp) (by linear_combination -hr)
      (((g k).2.norm_coe_le_norm t).trans ((norm_snd_le _).trans (hg k).le))
  -- the boundary traces of the family, of norm at most `N`
  have hG₀ (t : ℝ) : ‖WithLp.toLp q₀ fun k => m k (t * I) • (g k).1 t‖ ≤ N :=
    (PiLp.norm_mono fun k => hb₀ k t).trans h₀
  have hG₁ (t : ℝ) : ‖WithLp.toLp q₁ fun k => m k (1 + t * I) • (g k).2 t‖ ≤ N :=
    (PiLp.norm_mono fun k => hb₁ k t).trans h₁
  let G₀ : BoundedContinuousFunction ℝ (PiLp q₀ fun _ : ι => X₀) :=
    .ofNormedAddCommGroup (fun t => WithLp.toLp q₀ fun k => m k (t * I) • (g k).1 t)
      ((PiLp.continuous_toLp _ _).comp <| continuous_pi fun k =>
        (((hm k).continuous).comp (by fun_prop)).smul (g k).1.continuous)
      N hG₀
  let G₁ : BoundedContinuousFunction ℝ (PiLp q₁ fun _ : ι => X₁) :=
    .ofNormedAddCommGroup (fun t => WithLp.toLp q₁ fun k => m k (1 + t * I) • (g k).2 t)
      ((PiLp.continuous_toLp _ _).comp <| continuous_pi fun k =>
        (((hm k).continuous).comp (by fun_prop)).smul (g k).2.continuous)
      N hG₁
  have hΦ := isBoundedStripFunction_sum_sumSingle_smul (G := (G₀, G₁)) hF hm
    (fun k _ hz => Complex.HadamardThreeLines.norm_ofReal_cpow_sub_mul_le (hb k) hθ (r₁ - r₀) hz)
    (fun _ => rfl) (fun _ => rfl)
  obtain ⟨v, hv⟩ :=
    (ComplexMethodSpace.exists_toSum_eq_iff_isBoundedStripFunction hθ).2 ⟨_, _, hΦ, rfl⟩
  refine ⟨v, ?_, (ComplexMethodSpace.norm_le_of_isBoundedStripFunction hθ hΦ hv).trans ?_⟩
  · rw [hv]
    simp [m, ← hFθ, map_sum, Finset.univ_sum_single]
  · exact norm_prod_le_iff.2 ⟨BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hN.le hG₀,
      BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hN.le hG₁⟩

variable [Fact (1 ≤ q)]

/-- For every family `c` strictly dominating the coordinate norms of `u ∈ ℓ^q([X₀, X₁]_θ)`, `u` is
an element of `[ℓ^{q₀}(X₀), ℓ^{q₁}(X₁)]_θ` of norm at most `‖c‖_{ℓ^q}`. -/
private theorem exists_sumSpaceEmbed_toSum_eq_and_norm_le_norm_toLp [Nonempty ι]
    (hθ : θ ∈ Icc 0 1) (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hq_top : q = ∞ → q₀ = ∞ ∧ q₁ = ∞) (u : PiLp q fun _ : ι => C.ComplexMethodSpace θ)
    {c : ι → ℝ} (hc : ∀ k, ‖u k‖ < c k) : ∃ v : (C.piLp ι q₀ q₁).ComplexMethodSpace θ,
      (C.piLp ι q₀ q₁).sumSpaceEmbed (ComplexMethodSpace.toSum v) =
        (fun k => C.sumSpaceEmbed (ComplexMethodSpace.toSum (u k))) ∧
        ‖v‖ ≤ ‖WithLp.toLp q c‖ := by
  have hc₀ (k : ι) : 0 < c k := (norm_nonneg _).trans_lt (hc k)
  have hN : 0 < ‖WithLp.toLp q c‖ := PiLp.norm_pos_of_norm_apply_pos
    (x := WithLp.toLp q c) (norm_pos_iff.2 (hc₀ (Classical.arbitrary ι)).ne')
  by_cases hqt : q = ∞
  · -- all exponents are infinite: take `r₀ = r₁ = 1`
    obtain ⟨rfl, rfl⟩ := hq_top hqt
    subst hqt
    have hcN : (fun k => ‖WithLp.toLp ∞ c‖ * (c k / ‖WithLp.toLp ∞ c‖) ^ (1 : ℝ)) = c := by
      ext k
      rw [Real.rpow_one]
      field_simp
    exact exists_sumSpaceEmbed_toSum_eq_and_norm_le_of_lt hθ (r₀ := 1) (r₁ := 1) (by ring) u hc
      hN (by rw [hcN]) (by rw [hcN])
  -- `q < ∞`: take `r_j = q / q_j`
  have hne (p : ℝ≥0∞) [Fact (1 ≤ p)] : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  exact exists_sumSpaceEmbed_toSum_eq_and_norm_le_of_lt hθ
    (one_sub_mul_toReal_div_add_mul_toReal_div_eq_one (hne q₀) (hne q₁) hθ hq hqt) u hc hN
    (PiLp.norm_toLp_mul_div_rpow (hne q) hqt (hne q₀) (fun k ↦ (hc₀ k).le)).le
    (PiLp.norm_toLp_mul_div_rpow (hne q) hqt (hne q₁) (fun k ↦ (hc₀ k).le)).le

/-- Every family `u ∈ ℓ^q([X₀, X₁]_θ)` is an element of `[ℓ^{q₀}(X₀), ℓ^{q₁}(X₁)]_θ` of norm at
most `‖u‖`. -/
private theorem exists_sumSpaceEmbed_toSum_eq_and_norm_le (hθ : θ ∈ Icc 0 1)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hq_top : q = ∞ → q₀ = ∞ ∧ q₁ = ∞) (u : PiLp q fun _ : ι => C.ComplexMethodSpace θ) :
    ∃ v : (C.piLp ι q₀ q₁).ComplexMethodSpace θ,
      (C.piLp ι q₀ q₁).sumSpaceEmbed (ComplexMethodSpace.toSum v) =
        (fun k => C.sumSpaceEmbed (ComplexMethodSpace.toSum (u k))) ∧ ‖v‖ ≤ ‖u‖ := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, funext isEmptyElim, by simp⟩
  obtain ⟨v, hv, -⟩ := exists_sumSpaceEmbed_toSum_eq_and_norm_le_norm_toLp hθ hq hq_top u
    (c := fun k => ‖u k‖ + 1) fun k => by linarith
  refine ⟨v, hv, le_of_forall_pos_lt_add fun δ hδ => ?_⟩
  -- `v` is determined by `u`, so it obeys the bound for `c k = ‖u k‖ + ε` with `ε > 0` small
  set K := ‖WithLp.toLp q fun _ : ι => (1 : ℝ)‖
  have hε : 0 < δ / (K + 1) := div_pos hδ (by positivity)
  obtain ⟨v', hv', hnorm⟩ := exists_sumSpaceEmbed_toSum_eq_and_norm_le_norm_toLp hθ hq hq_top u
    (c := fun k => ‖u k‖ + δ / (K + 1)) fun k => by linarith
  obtain rfl : v' = v := ComplexMethodSpace.ext (sumSpace_ext _ (hv'.trans hv.symm))
  have hsplit : (WithLp.toLp q fun k => ‖u k‖ + δ / (K + 1)) =
      WithLp.toLp q (fun k => ‖u k‖) + (δ / (K + 1)) • WithLp.toLp q fun _ : ι => (1 : ℝ) :=
    WithLp.ofLp_injective q <| funext fun k => by simp
  calc ‖v'‖ ≤ ‖WithLp.toLp q fun k => ‖u k‖ + δ / (K + 1)‖ := hnorm
    _ ≤ ‖u‖ + δ / (K + 1) * K := by
        rw [hsplit]
        refine (norm_add_le _ _).trans_eq ?_
        rw [PiLp.norm_norm, norm_smul, Real.norm_of_nonneg hε.le]
    _ < ‖u‖ + δ := by
        have : δ * K / (K + 1) < δ := by
          rw [div_lt_iff₀ (by positivity)]
          nlinarith
        rw [div_mul_eq_mul_div]
        linarith

variable (hθ : θ ∈ Icc 0 1) (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
  (hq_top : q = ∞ → q₀ = ∞ ∧ q₁ = ∞)

private theorem sumSpaceEmbed_toSum_choose (u : PiLp q fun _ : ι => C.ComplexMethodSpace θ) :
    (C.piLp ι q₀ q₁).sumSpaceEmbed (ComplexMethodSpace.toSum
        (exists_sumSpaceEmbed_toSum_eq_and_norm_le hθ hq hq_top u).choose) =
      fun k => C.sumSpaceEmbed (ComplexMethodSpace.toSum (u k)) :=
  (exists_sumSpaceEmbed_toSum_eq_and_norm_le hθ hq hq_top u).choose_spec.1

namespace ComplexMethodSpace

/-- **Complex interpolation of finite `ℓ^q` sums, `ℓ^q([X₀, X₁]_θ) ⊆ [ℓ^{q₀}(X₀), ℓ^{q₁}(X₁)]_θ`.**
For `0 ≤ θ ≤ 1` and `1 / q = (1 - θ) / q₀ + θ / q₁` (with `q < ∞` unless `q₀ = q₁ = ∞`), the
inclusion of the finite families of elements of `[X₀, X₁]_θ`, normed in `ℓ^q`, into the complex
interpolation space of the couple `(ℓ^{q₀}(ι; X₀), ℓ^{q₁}(ι; X₁))`. It lies over the identity of
`ι → V` (`sumSpaceEmbed_toSum_ofPiLp`) and has norm at most one (`norm_ofPiLp_le`). -/
def ofPiLp : (PiLp q fun _ : ι => C.ComplexMethodSpace θ) →L[ℂ]
    (C.piLp ι q₀ q₁).ComplexMethodSpace θ :=
  LinearMap.mkContinuous
    { toFun u := (exists_sumSpaceEmbed_toSum_eq_and_norm_le hθ hq hq_top u).choose
      map_add' u w := ext <| sumSpace_ext _ <| by
        simp only [map_add, sumSpaceEmbed_toSum_choose hθ hq hq_top]
        ext k
        simp
      map_smul' a u := ext <| sumSpace_ext _ <| by
        simp only [map_smul, sumSpaceEmbed_toSum_choose hθ hq hq_top]
        ext k
        simp }
    1 fun u => by
      simpa using (exists_sumSpaceEmbed_toSum_eq_and_norm_le hθ hq hq_top u).choose_spec.2

/-- The inclusion `ℓ^q([X₀, X₁]_θ) → [ℓ^{q₀}(X₀), ℓ^{q₁}(X₁)]_θ` lies over the identity of
`ι → V`: the element it produces has coordinates `u k`. -/
@[simp]
theorem sumSpaceEmbed_toSum_ofPiLp (u : PiLp q fun _ : ι => C.ComplexMethodSpace θ) :
    (C.piLp ι q₀ q₁).sumSpaceEmbed (toSum (ofPiLp hθ hq hq_top u)) =
      fun k => C.sumSpaceEmbed (toSum (u k)) :=
  (exists_sumSpaceEmbed_toSum_eq_and_norm_le hθ hq hq_top u).choose_spec.1

/-- The inclusion `ℓ^q([X₀, X₁]_θ) → [ℓ^{q₀}(X₀), ℓ^{q₁}(X₁)]_θ` does not increase norms:
`‖u‖_{[ℓ^{q₀}(X₀), ℓ^{q₁}(X₁)]_θ} ≤ ‖(‖u k‖_θ)_k‖_{ℓ^q}`. -/
theorem norm_ofPiLp_le (u : PiLp q fun _ : ι => C.ComplexMethodSpace θ) :
    ‖ofPiLp hθ hq hq_top u‖ ≤ ‖u‖ :=
  (exists_sumSpaceEmbed_toSum_eq_and_norm_le hθ hq hq_top u).choose_spec.2

/-- The inclusion `ℓ^q([X₀, X₁]_θ) → [ℓ^{q₀}(X₀), ℓ^{q₁}(X₁)]_θ` has operator norm at most one. -/
theorem opNorm_ofPiLp_le :
    ‖(ofPiLp hθ hq hq_top : (PiLp q fun _ : ι => C.ComplexMethodSpace θ) →L[ℂ]
      (C.piLp ι q₀ q₁).ComplexMethodSpace θ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    simpa using norm_ofPiLp_le hθ hq hq_top u

variable (q₀ q₁) in
/-- The projection `[ℓ^{q₀}(X₀), ℓ^{q₁}(X₁)]_θ → [X₀, X₁]_θ` onto the `k`-th coordinate, induced
by the coordinate projections of `ℓ^{q₀}(X₀)` and `ℓ^{q₁}(X₁)`. It lies over the coordinate
projection of the sum spaces (`toSum_piLpProj`) and does not increase norms
(`norm_piLpProj_le`). -/
def piLpProj (k : ι) : (C.piLp ι q₀ q₁).ComplexMethodSpace θ →L[ℂ] C.ComplexMethodSpace θ :=
  map θ (PiLp.proj q₀ (fun _ : ι => X₀) k) (PiLp.proj q₁ (fun _ : ι => X₁) k) fun x =>
    sumSpace_ext _ <| by simpa using congrFun ((C.piLp ι q₀ q₁).embed₀_interFst x) k

/-- The coordinate projection of the complex interpolation spaces lies over the coordinate
projection of the sum spaces. -/
@[simp]
theorem toSum_piLpProj (k : ι) (v : (C.piLp ι q₀ q₁).ComplexMethodSpace θ) :
    toSum (piLpProj q₀ q₁ k v) = C.sumProj q₀ q₁ k (toSum v) := by
  rw [piLpProj, toSum_map]
  exact DFunLike.congr_fun ((C.piLp ι q₀ q₁).sumLift_unique _ _ _
    (by ext; simp) (by ext; simp)).symm (toSum v)

/-- The coordinate projection `[ℓ^{q₀}(X₀), ℓ^{q₁}(X₁)]_θ → [X₀, X₁]_θ` does not increase norms. -/
theorem norm_piLpProj_le (k : ι) (v : (C.piLp ι q₀ q₁).ComplexMethodSpace θ) :
    ‖piLpProj q₀ q₁ k v‖ ≤ ‖v‖ :=
  norm_map_le_of_norm_le _ _ _ (fun x => PiLp.norm_apply_le x k) (fun x => PiLp.norm_apply_le x k) v

/-- The coordinate projections are left inverse to the inclusion
`ℓ^q([X₀, X₁]_θ) → [ℓ^{q₀}(X₀), ℓ^{q₁}(X₁)]_θ`. -/
@[simp]
theorem piLpProj_ofPiLp (k : ι) (u : PiLp q fun _ : ι => C.ComplexMethodSpace θ) :
    piLpProj q₀ q₁ k (ofPiLp hθ hq hq_top u) = u k :=
  ext <| sumSpace_ext _ <| by simp

/-- The inclusion `ℓ^q([X₀, X₁]_θ) → [ℓ^{q₀}(X₀), ℓ^{q₁}(X₁)]_θ` is injective. -/
theorem ofPiLp_injective :
    Function.Injective (ofPiLp hθ hq hq_top :
      (PiLp q fun _ : ι => C.ComplexMethodSpace θ) → (C.piLp ι q₀ q₁).ComplexMethodSpace θ) :=
  fun u w h => WithLp.ofLp_injective q <| funext fun k => by
    simpa using congrArg (piLpProj q₀ q₁ k) h

end ComplexMethodSpace

end Inclusion

/-! ### The reverse inequality `‖(‖v k‖_θ)_k‖_{ℓ^q} ≤ ‖v‖` -/

section Reverse

open MeasureTheory TauCeti.Complex.HadamardThreeLines

namespace ComplexMethodSpace

/-- The `k`-th coordinate of a bounded-boundary strip function for the couple
`(ℓ^{q₀}(X₀), ℓ^{q₁}(X₁))` is a bounded-boundary strip function for `(X₀, X₁)`, whose boundary
traces are the `k`-th coordinates of the given ones. -/
private theorem isBoundedStripFunction_sumProj {F : ℂ → (C.piLp ι q₀ q₁).SumSpace}
    {G : BoundedContinuousFunction ℝ (PiLp q₀ fun _ : ι => X₀) ×
      BoundedContinuousFunction ℝ (PiLp q₁ fun _ : ι => X₁)}
    (hF : (C.piLp ι q₀ q₁).IsBoundedStripFunction F G) (k : ι) :
    C.IsBoundedStripFunction (fun z => C.sumProj q₀ q₁ k (F z))
      ((PiLp.proj q₀ (𝕜 := ℂ) (fun _ : ι => X₀) k).compLeftContinuousBounded ℝ G.1,
        (PiLp.proj q₁ (𝕜 := ℂ) (fun _ : ι => X₁) k).compLeftContinuousBounded ℝ G.2) := by
  have h (x : (C.piLp ι q₀ q₁).inter) :
      C.fstToSum (PiLp.proj q₀ (𝕜 := ℂ) (fun _ : ι => X₀) k ((C.piLp ι q₀ q₁).interFst x)) =
        C.sndToSum (PiLp.proj q₁ (𝕜 := ℂ) (fun _ : ι => X₁) k ((C.piLp ι q₀ q₁).interSnd x)) :=
    sumSpace_ext _ <| by simpa using congrFun ((C.piLp ι q₀ q₁).embed₀_interFst x) k
  -- Identify `sumProj` by its endpoint restrictions, without unfolding its hidden body.
  have hproj := (C.piLp ι q₀ q₁).sumLift_unique
    (C.fstToSum.comp (PiLp.proj q₀ (𝕜 := ℂ) (fun _ : ι => X₀) k))
    (C.sndToSum.comp (PiLp.proj q₁ (𝕜 := ℂ) (fun _ : ι => X₁) k)) h (f := C.sumProj q₀ q₁ k)
    (by ext; simp) (by ext; simp)
  rw [hproj]
  exact hF.map (D := C) (PiLp.proj q₀ (fun _ : ι => X₀) k) (PiLp.proj q₁ (fun _ : ι => X₁) k) h

/-- The normalized reverse inequality: for `0 < θ < 1` and `q < ∞`, if `F` is a bounded-boundary
strip function for `(ℓ^{q₀}(X₀), ℓ^{q₁}(X₁))` with `F θ = v` and boundary traces of norm at most
one, then the coordinates of `v` satisfy `∑ₖ ‖v k‖_θ ^ q ≤ 1`. The hypothesis `0 < q.toReal`
says that `0 < q < ∞`. -/
private theorem sum_norm_piLpProj_rpow_le_one (hθ : θ ∈ Ioo 0 1)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) (hp : 0 < q.toReal)
    {v : (C.piLp ι q₀ q₁).ComplexMethodSpace θ} {F : ℂ → (C.piLp ι q₀ q₁).SumSpace}
    {G : BoundedContinuousFunction ℝ (PiLp q₀ fun _ : ι => X₀) ×
      BoundedContinuousFunction ℝ (PiLp q₁ fun _ : ι => X₁)}
    (hF : (C.piLp ι q₀ q₁).IsBoundedStripFunction F G) (hFθ : toSum v = F θ) (hG : ‖G‖ ≤ 1) :
    ∑ k, ‖piLpProj q₀ q₁ k v‖ ^ q.toReal ≤ 1 := by
  have hne (p : ℝ≥0∞) [Fact (1 ≤ p)] : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hθ' : 1 - θ ∈ Ioo (0 : ℝ) 1 := Set.Ioo.one_sub_mem hθ
  have hG₀ (t : ℝ) : ‖G.1 t‖ ≤ 1 := (G.1.norm_coe_le_norm t).trans ((norm_fst_le G).trans hG)
  have hG₁ (t : ℝ) : ‖G.2 t‖ ≤ 1 := (G.2.norm_coe_le_norm t).trans ((norm_snd_le G).trans hG)
  -- an exponent `p ≥ 1` has `p.toReal = 0` (for `p = ∞`) or `p.toReal ≥ 1`
  have hσ (p : ℝ≥0∞) [Fact (1 ≤ p)] : p.toReal = 0 ∨ 1 ≤ p.toReal :=
    (ENNReal.dichotomy p).imp_left fun h => by simp [h]
  have hsum₀ (t : ℝ) (h : q₀.toReal ≠ 0) : ∑ k, ‖G.1 t k‖ ^ q₀.toReal ≤ 1 := by
    rw [← PiLp.norm_rpow_eq_sum (ENNReal.toReal_nonneg.lt_of_ne' h)]
    exact Real.rpow_le_one (norm_nonneg _) (hG₀ t) ENNReal.toReal_nonneg
  have hsum₁ (t : ℝ) (h : q₁.toReal ≠ 0) : ∑ k, ‖G.2 t k‖ ^ q₁.toReal ≤ 1 := by
    rw [← PiLp.norm_rpow_eq_sum (ENNReal.toReal_nonneg.lt_of_ne' h)]
    exact Real.rpow_le_one (norm_nonneg _) (hG₁ t) ENNReal.toReal_nonneg
  -- the weights are the Poisson kernels of the strip at `θ`, of masses `1 - θ` and `θ`
  refine sum_rpow_le_one_of_forall_le_exp (μ := volume)
    (K := ![stripPoissonKernel θ, stripPoissonKernel (1 - θ)]) (σ := ![q₀.toReal, q₁.toReal])
    (b := ![fun k t => ‖G.1 t k‖, fun k t => ‖G.2 t k‖])
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ => norm_nonneg _)
    fun k ε hε => ?_
  · rw [Fin.forall_fin_two]
    exact ⟨.of_forall fun t => (stripPoissonKernel_pos hθ t).le,
      .of_forall fun t => (stripPoissonKernel_pos hθ' t).le⟩
  · rw [Fin.forall_fin_two]
    exact ⟨integrable_stripPoissonKernel _, integrable_stripPoissonKernel _⟩
  · rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [integral_stripPoissonKernel ⟨hθ.1, by linarith [hθ.2]⟩,
      integral_stripPoissonKernel ⟨hθ'.1, by linarith [hθ'.2]⟩]
    linear_combination one_sub_mul_toReal_div_add_mul_toReal_div_eq_one (hne q₀) (hne q₁)
      (Ioo_subset_Icc_self hθ) hq (ENNReal.toReal_pos_iff.1 hp).2.ne
  · rw [Fin.forall_fin_two]
    exact ⟨hσ q₀, hσ q₁⟩
  · rw [Fin.forall_fin_two]
    exact ⟨fun k => ((PiLp.continuous_apply _ _ k).comp G.1.continuous).norm.aestronglyMeasurable,
      fun k => ((PiLp.continuous_apply _ _ k).comp G.2.continuous).norm.aestronglyMeasurable⟩
  · rw [Fin.forall_fin_two]
    exact ⟨fun _ => .of_forall fun _ => norm_nonneg _, fun _ => .of_forall fun _ => norm_nonneg _⟩
  · rw [Fin.forall_fin_two]
    exact ⟨fun _ k => .of_forall fun t => (PiLp.norm_apply_le (G.1 t) k).trans (hG₀ t),
      fun _ k => .of_forall fun t => (PiLp.norm_apply_le (G.2 t) k).trans (hG₁ t)⟩
  · rw [Fin.forall_fin_two]
    exact ⟨fun h => .of_forall fun t => hsum₀ t h, fun h => .of_forall fun t => hsum₁ t h⟩
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    simpa only [ContinuousLinearMap.compLeftContinuousBounded_apply, PiLp.proj_apply] using
      norm_le_exp_stripPoisson hθ (isBoundedStripFunction_sumProj hF k)
        (by rw [toSum_piLpProj, hFθ]) hε

/-- **Complex interpolation of finite `ℓ^q` sums, the reverse inequality.** For `0 < θ < 1` and
`1 / q = (1 - θ) / q₀ + θ / q₁`, the coordinates of an element `v` of
`[ℓ^{q₀}(X₀), ℓ^{q₁}(X₁)]_θ` satisfy `‖(‖v k‖_θ)_k‖_{ℓ^q} ≤ ‖v‖`. Together with
`norm_ofPiLp_le` this identifies `[ℓ^{q₀}(X₀), ℓ^{q₁}(X₁)]_θ` with `ℓ^q([X₀, X₁]_θ)`
isometrically (`piLpEquiv`). -/
theorem norm_toLp_piLpProj_le (hθ : θ ∈ Ioo 0 1)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (v : (C.piLp ι q₀ q₁).ComplexMethodSpace θ) :
    ‖WithLp.toLp q fun k => piLpProj q₀ q₁ k v‖ ≤ ‖v‖ := by
  rcases eq_or_ne q ∞ with rfl | hqt
  · rw [PiLp.norm_eq_ciSup]
    exact Real.iSup_le (fun k => norm_piLpProj_le k v) (norm_nonneg v)
  -- the interpolated exponent lies between `q₀ ≥ 1` and `q₁ ≥ 1`
  have : Fact (1 ≤ q) := ⟨one_le_of_inv_eq Fact.out Fact.out (Ioo_subset_Icc_self hθ) hq⟩
  have hp : 0 < q.toReal := (ENNReal.toReal_pos_iff_ne_top q).2 hqt
  -- rescale `v` to `w = r⁻¹ v` of norm less than one, for every `r > ‖v‖`
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  have hr0 : 0 < r := (norm_nonneg v).trans_lt hr
  have hc : ‖((r⁻¹ : ℝ) : ℂ)‖ = r⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hr0.le)]
  have hw : ‖((r⁻¹ : ℝ) : ℂ) • v‖ < 1 := by
    rwa [norm_smul, hc, inv_mul_lt_iff₀ hr0, mul_one]
  obtain ⟨F, G, hF, hFθ, hG⟩ :=
    (norm_lt_iff_exists_isBoundedStripFunction (Ioo_subset_Icc_self hθ)).1 hw
  have h : ‖WithLp.toLp q fun k => piLpProj q₀ q₁ k (((r⁻¹ : ℝ) : ℂ) • v)‖ ≤ 1 := by
    by_contra! h
    refine (Real.one_lt_rpow h hp).not_ge ?_
    rw [PiLp.norm_rpow_eq_sum hp]
    exact sum_norm_piLpProj_rpow_le_one hθ hq hp hF hFθ hG.le
  have heq : (WithLp.toLp q fun k => piLpProj q₀ q₁ k (((r⁻¹ : ℝ) : ℂ) • v)) =
      ((r⁻¹ : ℝ) : ℂ) • WithLp.toLp q fun k => piLpProj q₀ q₁ k v :=
    WithLp.ofLp_injective q <| funext fun k => by simp
  rwa [heq, norm_smul, hc, inv_mul_le_iff₀ hr0, mul_one] at h

variable [Fact (1 ≤ q)]

/-- Every element of `[ℓ^{q₀}(X₀), ℓ^{q₁}(X₁)]_θ` is the image under `ofPiLp` of its family of
coordinates. -/
@[simp]
theorem ofPiLp_toLp_piLpProj (hθ : θ ∈ Icc 0 1)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hq_top : q = ∞ → q₀ = ∞ ∧ q₁ = ∞) (v : (C.piLp ι q₀ q₁).ComplexMethodSpace θ) :
    ofPiLp hθ hq hq_top (WithLp.toLp q fun k => piLpProj q₀ q₁ k v) = v :=
  ext <| sumSpace_ext _ <| funext fun k => by simp

/-- For `0 < θ < 1` the inclusion `ℓ^q([X₀, X₁]_θ) → [ℓ^{q₀}(X₀), ℓ^{q₁}(X₁)]_θ` preserves
norms. -/
@[simp]
theorem norm_ofPiLp (hθ : θ ∈ Ioo 0 1)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hq_top : q = ∞ → q₀ = ∞ ∧ q₁ = ∞) (u : PiLp q fun _ : ι => C.ComplexMethodSpace θ) :
    ‖ofPiLp (Ioo_subset_Icc_self hθ) hq hq_top u‖ = ‖u‖ :=
  (norm_ofPiLp_le _ hq hq_top u).antisymm <| by
    simpa using norm_toLp_piLpProj_le hθ hq (ofPiLp (Ioo_subset_Icc_self hθ) hq hq_top u)

/-- **Complex interpolation of finite `ℓ^q` sums (Bergh–Löfström, Theorem 5.1.2).** For
`0 < θ < 1` and `1 / q = (1 - θ) / q₀ + θ / q₁`, the complex interpolation space of the couple
`(ℓ^{q₀}(ι; X₀), ℓ^{q₁}(ι; X₁))` is the `ℓ^q` sum of copies of `[X₀, X₁]_θ`, with equal norms:
`[ℓ^{q₀}(X₀), ℓ^{q₁}(X₁)]_θ = ℓ^q([X₀, X₁]_θ)`. The equivalence is `ofPiLp`
(`piLpEquiv_apply`), and its inverse takes the coordinates (`piLpEquiv_symm_apply`). -/
def piLpEquiv (hθ : θ ∈ Ioo 0 1)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) :
    (PiLp q fun _ : ι => C.ComplexMethodSpace θ) ≃ₗᵢ[ℂ] (C.piLp ι q₀ q₁).ComplexMethodSpace θ :=
  LinearIsometryEquiv.ofSurjective
    (⟨(ofPiLp (Ioo_subset_Icc_self hθ) hq (eq_top_iff_of_inv_eq hθ hq).1).toLinearMap,
      norm_ofPiLp hθ hq _⟩ :
      (PiLp q fun _ : ι => C.ComplexMethodSpace θ) →ₗᵢ[ℂ] (C.piLp ι q₀ q₁).ComplexMethodSpace θ)
    fun v => ⟨_, ofPiLp_toLp_piLpProj (Ioo_subset_Icc_self hθ) hq (eq_top_iff_of_inv_eq hθ hq).1 v⟩

@[simp]
theorem piLpEquiv_apply (hθ : θ ∈ Ioo 0 1)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (u : PiLp q fun _ : ι => C.ComplexMethodSpace θ) :
    piLpEquiv hθ hq u = ofPiLp (Ioo_subset_Icc_self hθ) hq (eq_top_iff_of_inv_eq hθ hq).1 u :=
  (congrFun (LinearIsometryEquiv.coe_ofSurjective _ _) u).trans <| by
    rw [LinearIsometry.coe_mk, ContinuousLinearMap.coe_coe]

@[simp]
theorem piLpEquiv_symm_apply (hθ : θ ∈ Ioo 0 1)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (v : (C.piLp ι q₀ q₁).ComplexMethodSpace θ) :
    (piLpEquiv hθ hq).symm v = WithLp.toLp q fun k => piLpProj q₀ q₁ k v :=
  (piLpEquiv hθ hq).symm_apply_eq.2 <| by
    rw [piLpEquiv_apply]
    exact (ofPiLp_toLp_piLpProj (Ioo_subset_Icc_self hθ) hq _ v).symm

end ComplexMethodSpace

end Reverse

/-! ### A single space: `[ℓ^{q₀}(X), ℓ^{q₁}(X)]_θ = ℓ^q(X)` -/

section Refl

namespace ComplexMethodSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [Fact (1 ≤ q)]

/-- For a normed space `X`, `0 < θ < 1` and `1 / q = (1 - θ) / q₀ + θ / q₁`, the complex
interpolation space of the couple `(ℓ^{q₀}(ι; X), ℓ^{q₁}(ι; X))` is `ℓ^q(ι; X)`, with equal
norms: `[ℓ^{q₀}(X), ℓ^{q₁}(X)]_θ = ℓ^q(X)`. This is `piLpEquiv` for the couple `(X, X)`, combined
with `[X, X]_θ = X` (`reflEquiv`). The equivalence sends an element to the family it represents
(`ofLp_piLpReflEquiv`). -/
def piLpReflEquiv (hθ : θ ∈ Ioo 0 1)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) :
    ((refl ℂ X).piLp ι q₀ q₁).ComplexMethodSpace θ ≃ₗᵢ[ℂ] PiLp q fun _ : ι => X :=
  (piLpEquiv hθ hq).symm.trans
    (LinearIsometryEquiv.piLpCongrRight q fun _ => reflEquiv (Ioo_subset_Icc_self hθ))

/-- The identification `[ℓ^{q₀}(X), ℓ^{q₁}(X)]_θ = ℓ^q(X)` sends an element to the family it
represents. -/
@[simp]
theorem ofLp_piLpReflEquiv (hθ : θ ∈ Ioo 0 1)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (v : ((refl ℂ X).piLp ι q₀ q₁).ComplexMethodSpace θ) :
    WithLp.ofLp (piLpReflEquiv hθ hq v) = ((refl ℂ X).piLp ι q₀ q₁).sumSpaceEmbed (toSum v) := by
  funext k
  simp [piLpReflEquiv]

/-- The inverse of `[ℓ^{q₀}(X), ℓ^{q₁}(X)]_θ = ℓ^q(X)` sends a family to the element representing
it. -/
@[simp]
theorem sumSpaceEmbed_toSum_piLpReflEquiv_symm (hθ : θ ∈ Ioo 0 1)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (f : PiLp q fun _ : ι => X) :
    ((refl ℂ X).piLp ι q₀ q₁).sumSpaceEmbed (toSum ((piLpReflEquiv hθ hq).symm f)) =
      WithLp.ofLp f := by
  rw [← ofLp_piLpReflEquiv hθ hq, LinearIsometryEquiv.apply_symm_apply]

end ComplexMethodSpace

end Refl

end TauCeti.CompatibleCouple
