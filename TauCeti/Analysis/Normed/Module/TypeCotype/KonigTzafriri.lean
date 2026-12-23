/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.BlockMinimum
public import TauCeti.Analysis.Normed.Module.TypeCotype.Bochner
public import TauCeti.Analysis.Normed.Module.TypeCotype.PhaseGrid
public import TauCeti.Analysis.Normed.Module.TypeCotype.SignGrid

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Probability.RandomSums.Norm.Sign
import TauCeti.Probability.RandomSums.UnitRandomization

/-!
# A finite cotype exponent from type: the theorem of König and Tzafriri

A space of type `p > 1` has finite cotype, with an explicit exponent and constant. If the
type constant `τ(p)` at moment `p` is at most `T`, then the cotype constant `c(q)` is at most `J`
for `q = 2 + (L T) ^ p'`, where `p'` is the conjugate exponent and `(J, L) = (2, 2)` for real
signs over `ℝ` (`TauCeti.TypeCotype.cot_rademacherMeasure_le_two_of_tau_le`) and `(3, 6)` for
uniform phases over `ℂ` (`TauCeti.TypeCotype.cot_phaseLaw_le_three_of_tau_le`). The cotype
estimate holds at every moment `s ≥ p`, in particular at `s = q` when `p ≤ 2`.

The proof runs through the block minimum constant `γ(n)` of
`TauCeti.TypeCotype.blockMinimum`, at moment `r`.

* **Supremum blocks.** Normalized nearly extremal blocks span the supremum space `ℓ∞_M` in
  `Lʳ(E)` with distortion close to `γ(M)⁻¹`: rescaling the blocks costs nothing by contraction,
  and deleting all but one block does not increase the random norm. Since `Lʳ(E)` inherits the
  type constants of `E` for `p ≤ r ≤ s`, this gives `γ(M) τ(p, ℓ∞_M; s) ≤ τ(p, E; s)`
  (`TauCeti.TypeCotype.blockMinimum_mul_typeAt_pi_le`).
* **The grids.** The sign grid embeds `ℓ¹_{m+1}` isometrically in `ℓ∞_{2^m}` over `ℝ`, and the
  phase grid embeds it in `ℓ∞_{3^m}` with distortion `2` over `ℂ`, so `γ(2 ^ m)` and `γ(3 ^ m)`
  decay like `(m + 1) ^ (1/p - 1)`.
* **Summation.** The `j`-th largest length of a tuple is at most `γ(j)` times its random norm
  (`TauCeti.TypeCotype.sum_enorm_mul_rpow_le`). Submultiplicativity gives `γ(n) ≤ γ(M) ^ k` on
  `[M ^ k, M ^ (k + 1))`, and the `q`-th powers sum to a geometric series
  (`TauCeti.TypeCotype.sum_range_blockMinimum_rpow_le`). Once `γ(J ^ m) ≤ J⁻¹` and
  `q ≥ m + 2`, the cotype constant at exponent `q` is at most `J`
  (`TauCeti.TypeCotype.cot_le_of_blockMinimum_pow_le`); choosing the least `m` allowed by the
  grid bound gives the explicit exponent
  (`TauCeti.TypeCotype.cot_le_of_forall_blockMinimum_mul_rpow_le`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1, 7.1.14–7.1.15, pp. 64–66.
* H. König and L. Tzafriri, *Some estimates for type and cotype constants*, Math. Ann. 256
  (1981), 85–94.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti.TypeCotype

section Embedding

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {g ν : Measure 𝕜} [IsProbabilityMeasure g] {p r s : ℝ≥0∞} {M n : ℕ}

/-- Rescaling the blocks by the coordinates of `a` multiplies the random norm of their
concatenation by at most the supremum norm of `a` (contraction principle). -/
private theorem lawNorm_smul_blocks_le (hg : SymmetricLaw 𝕜 id g) (hr : 1 ≤ r) {ι : Type*}
    [Fintype ι] (x : Fin M → ι → E) (a : Fin M → 𝕜) :
    lawNorm g r (fun kl : Fin M × ι ↦ a kl.1 • x kl.1 kl.2) ≤
      ‖a‖₊ * lawNorm g r (Function.uncurry x) :=
  lawNorm_smul_le_of_forall_norm_le hg hr (a := fun kl : Fin M × ι ↦ a kl.1)
    (fun kl ↦ norm_le_pi_norm a kl.1) (Function.uncurry x)

/-- For blocks whose concatenation has finite random norm, rescaling the blocks by the
coordinates of `a` and forming the random sum is a linear map from `Fin M → 𝕜` into `Lʳ`. Its
norm at `a` is the random norm of the rescaled tuple. -/
private theorem exists_linearMap_Lp_norm_eq [Fact (1 ≤ r)] (hg : SymmetricLaw 𝕜 id g)
    {ι : Type*} [Fintype ι] (x : Fin M → ι → E) (hx : lawNorm g r (Function.uncurry x) ≠ ∞) :
    ∃ f : (Fin M → 𝕜) →ₗ[𝕜] Lp E r (Measure.pi fun _ : Fin M × ι ↦ g), ∀ a,
      ‖f a‖ = (lawNorm g r fun kl : Fin M × ι ↦ a kl.1 • x kl.1 kl.2).toReal := by
  have hr₁ : (1 : ℝ≥0∞) ≤ r := Fact.out
  let y : (Fin M → 𝕜) → Fin M × ι → E := fun a kl ↦ a kl.1 • x kl.1 kl.2
  have hmem (a : Fin M → 𝕜) :
      MemLp (fun z : Fin M × ι → 𝕜 ↦ ∑ kl, z kl • y a kl) r (Measure.pi fun _ ↦ g) := by
    rw [memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hr₁).ne', ← lawNorm_def]
    exact (lawNorm_smul_blocks_le hg hr₁ x a).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hx.lt_top)
  have hadd (a b : Fin M → 𝕜) :
      (fun z : Fin M × ι → 𝕜 ↦ ∑ kl, z kl • y (a + b) kl) =
        (fun z ↦ ∑ kl, z kl • y a kl) + fun z ↦ ∑ kl, z kl • y b kl := by
    funext z
    simp [y, add_smul, smul_add, Finset.sum_add_distrib]
  have hsmul (c : 𝕜) (a : Fin M → 𝕜) :
      (fun z : Fin M × ι → 𝕜 ↦ ∑ kl, z kl • y (c • a) kl) =
        c • fun z ↦ ∑ kl, z kl • y a kl := by
    funext z
    simp [y, Finset.smul_sum, mul_smul, smul_comm c]
  refine ⟨{ toFun a := (hmem a).toLp
            map_add' a b := by
              rw [← MemLp.toLp_add]
              exact MemLp.toLp_congr _ _ (.of_forall (congrFun (hadd a b)))
            map_smul' c a := by
              rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
              exact MemLp.toLp_congr _ _ (.of_forall (congrFun (hsmul c a))) }, fun a ↦ ?_⟩
  rw [lawNorm_def]
  exact Lp.norm_toLp _ (hmem a)

/-- Blocks whose random norms are all at least `c` times the random norm of their concatenation
span a copy of the supremum space `ℓ∞_M` inside `Lʳ`, with distortion at most `c⁻¹`; the type
constants of `ℓ∞_M` are therefore at most `c⁻¹` times those of `E`. -/
private theorem coe_mul_typeAt_pi_le [Fact (1 ≤ p)] [Fact (1 ≤ r)] [SigmaFinite ν]
    (hg : SymmetricLaw 𝕜 id g) (hpr : p ≤ r) (hr : r ≠ ∞) (hrs : r ≤ s)
    {ι : Type*} [Fintype ι] (x : Fin M → ι → E) {c : ℝ≥0}
    (hx₀ : lawNorm g r (Function.uncurry x) ≠ 0) (hx : lawNorm g r (Function.uncurry x) ≠ ∞)
    (hc : ∀ k, c * lawNorm g r (Function.uncurry x) ≤ lawNorm g r (x k)) :
    c * typeAt (Fin M → 𝕜) ν p s n ≤ typeAt E ν p s n := by
  have := hg.isNegInvariant
  have hr₁ : (1 : ℝ≥0∞) ≤ r := Fact.out
  obtain rfl | hc₀ := eq_or_ne c 0
  · simp
  set H := lawNorm g r (Function.uncurry x)
  obtain ⟨f, hf⟩ := exists_linearMap_Lp_norm_eq hg x hx
  have hy (a : Fin M → 𝕜) := lawNorm_smul_blocks_le hg hr₁ x a
  have hH : 0 < H.toReal := ENNReal.toReal_pos hx₀ hx
  -- Upper bound: contraction.
  have hupper (a : Fin M → 𝕜) : ‖f a‖ ≤ H.toNNReal * ‖a‖ := by
    rw [hf, ENNReal.coe_toNNReal_eq_toReal, mul_comm]
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hx) (hy a)
    simpa [ENNReal.toReal_mul] using this
  -- Lower bound: each rescaled block is a subtuple of the whole rescaled tuple.
  have hlower (a : Fin M → 𝕜) : ‖a‖ ≤ (c * H.toNNReal)⁻¹ * ‖f a‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k ↦ ?_
    have hblock :
        ‖a k‖ₑ * (c * H) ≤ lawNorm g r (fun kl : Fin M × ι ↦ a kl.1 • x kl.1 kl.2) := by
      calc
        _ ≤ ‖a k‖ₑ * lawNorm g r (x k) := by gcongr; exact hc k
        _ = lawNorm g r (a k • x k) := (lawNorm_smul _ _).symm
        _ ≤ lawNorm g r (fun kl : Fin M × ι ↦ a kl.1 • x kl.1 kl.2) :=
          lawNorm_le_lawNorm_uncurry hr₁ (fun k l ↦ a k • x k l) k
    have hreal := ENNReal.toReal_mono
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hx) (hy a)) hblock
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_eNorm, ENNReal.coe_toReal, ← hf] at hreal
    rw [NNReal.coe_inv, NNReal.coe_mul, ENNReal.coe_toNNReal_eq_toReal, ← div_eq_inv_mul,
      le_div_iff₀ (by positivity)]
    exact hreal
  have htransport := LinearMap.typeAt_le (ν := ν) (p := p) (s := s) (n := n) f hlower hupper
  have hLp := typeAt_Lp_le (E := E) (μ := Measure.pi fun _ : Fin M × ι ↦ g) (ν := ν) (p := p)
    (s := s) (n := n) hr hrs
  rw [min_eq_left hpr] at hLp
  have hK : (((c * H.toNNReal)⁻¹ : ℝ≥0) : ℝ≥0∞) * (H.toNNReal : ℝ≥0∞) = (c : ℝ≥0∞)⁻¹ := by
    have hH₀ : H.toNNReal ≠ 0 := by simpa [ENNReal.toNNReal_eq_zero_iff] using ⟨hx₀, hx⟩
    rw [ENNReal.coe_inv (mul_ne_zero hc₀ hH₀), ENNReal.coe_mul, ENNReal.mul_inv (by simp)
      (by simp), mul_assoc, ENNReal.inv_mul_cancel (by simpa using hH₀) ENNReal.coe_ne_top,
      mul_one]
  set τL := typeAt (Lp E r (Measure.pi fun _ : Fin M × ι ↦ g)) ν p s n
  calc
    _ ≤ c * (((c * H.toNNReal)⁻¹ : ℝ≥0) * τL * H.toNNReal) := by
      gcongr
    _ = c * (c : ℝ≥0∞)⁻¹ * τL := by
      rw [mul_right_comm _ τL, hK]
      ring
    _ ≤ typeAt E ν p s n := by
      rw [ENNReal.mul_inv_cancel (by simpa using hc₀) ENNReal.coe_ne_top, one_mul]
      exact hLp

/-- **Supremum blocks from the block minimum constant.** For a field-symmetric probability law
`g` over `ℝ` or `ℂ`, moments `1 ≤ p ≤ r < ∞` and `r ≤ s`, the block minimum constant `γ(M)` at
moment `r` bounds the type constants of the supremum space `ℓ∞_M` against those of `E`:
`γ(M) τ(p, ℓ∞_M; s) ≤ τ(p, E; s)` at every length, for every coefficient law `ν`. Nearly extremal
blocks span `ℓ∞_M` in `Lʳ(E)` with distortion close to `γ(M)⁻¹`, and `Lʳ(E)` inherits the type
constants of `E`. -/
theorem blockMinimum_mul_typeAt_pi_le [Fact (1 ≤ p)] [Fact (1 ≤ r)] [SigmaFinite ν]
    (hg : SymmetricLaw 𝕜 id g) (hpr : p ≤ r) (hr : r ≠ ∞) (hrs : r ≤ s) :
    blockMinimum E g r M * typeAt (Fin M → 𝕜) ν p s n ≤ typeAt E ν p s n := by
  have := hg.isNegInvariant
  have hr₁ : (1 : ℝ≥0∞) ≤ r := Fact.out
  obtain rfl | hM := eq_or_ne M 0
  · simp [typeAt_of_subsingleton]
  refine ENNReal.mul_le_of_forall_lt fun c hc t ht ↦ ?_
  obtain ⟨L, x, hcx⟩ := lt_blockMinimum_iff.1 hc
  have hc' : c ≠ ∞ := ne_top_of_lt hc
  lift c to ℝ≥0 using hc'
  set H := lawNorm g r (Function.uncurry x)
  have hblock (k : Fin M) : lawNorm g r (x k) ≤ H := lawNorm_le_lawNorm_uncurry hr₁ x k
  have hx : H ≠ ∞ := by
    rintro hH
    have : (⨅ k, lawNorm g r (x k)) / H = 0 := by
      rw [hH, ENNReal.div_top]
    simp [this] at hcx
  have hx₀ : H ≠ 0 := by
    rintro hH
    have h0 : ⨅ k, lawNorm g r (x k) = 0 :=
      le_antisymm ((iInf_le _ ⟨0, Nat.pos_of_ne_zero hM⟩).trans (hH ▸ hblock _)) bot_le
    simp [h0] at hcx
  have hc (k : Fin M) : c * H ≤ lawNorm g r (x k) :=
    ((ENNReal.lt_div_iff_mul_lt (Or.inl hx₀) (Or.inl hx)).1 hcx).le.trans (iInf_le _ k)
  exact (mul_le_mul' le_rfl ht.le).trans
    (coe_mul_typeAt_pi_le hg hpr hr hrs x hx₀ hx hc)

end Embedding

section Grid

variable {E : Type*} [NormedAddCommGroup E] {r : ℝ≥0∞} {p s : ℝ}

/-- **The real sign grid bounds the block minimum constant.** For a real normed space,
`1 ≤ p` and moments `p ≤ r < ∞`, `r ≤ s`, the block minimum constant of `2 ^ m` blocks at
moment `r` satisfies `γ(2 ^ m) (m + 1) ^ (1 - 1 / p) ≤ τ(p, E; s)` at length `m + 1`: the
coordinate vectors of `ℓ¹_{m+1}` embed isometrically in `ℓ∞_{2^m}`. -/
theorem blockMinimum_mul_rpow_le_typeAt_rademacherMeasure [NormedSpace ℝ E] (hp : 1 ≤ p)
    (hpr : ENNReal.ofReal p ≤ r) (hr : r ≠ ∞) (hrs : r ≤ ENNReal.ofReal s) (m : ℕ) :
    blockMinimum E rademacherMeasure r (2 ^ m) * ENNReal.ofReal ((m + 1 : ℝ) ^ (1 - 1 / p)) ≤
      typeAt E rademacherMeasure (.ofReal p) (.ofReal s) (m + 1) := by
  have hp₁ : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨hp₁⟩
  have : Fact (1 ≤ r) := ⟨hp₁.trans hpr⟩
  have hs : 0 < s := zero_lt_one.trans_le (ENNReal.one_le_ofReal.1 ((hp₁.trans hpr).trans hrs))
  calc
    _ ≤ blockMinimum E rademacherMeasure r (2 ^ m) *
        typeAt (Fin (2 ^ m) → ℝ) rademacherMeasure (.ofReal p) (.ofReal s) (m + 1) := by
      gcongr
      exact ofReal_rpow_le_typeAt_pi (by simp) (by positivity) hs
    _ ≤ _ := blockMinimum_mul_typeAt_pi_le isUnitLaw_rademacherMeasure.symmetricLaw hpr hr hrs

/-- **The complex phase grid bounds the block minimum constant.** For a complex normed space,
`1 ≤ p` and moments `p ≤ r < ∞`, `r ≤ s`, the block minimum constant of `3 ^ m` blocks at
moment `r` for uniform phases satisfies `γ(3 ^ m) (m + 1) ^ (1 - 1 / p) / 2 ≤ τ(p, E; s)` at
length `m + 1`: the coordinate vectors of `ℓ¹_{m+1}` embed in `ℓ∞_{3^m}` with distortion
`sec (π / 3) = 2`. -/
theorem blockMinimum_mul_rpow_div_two_le_typeAt_phaseLaw [NormedSpace ℂ E] (hp : 1 ≤ p)
    (hpr : ENNReal.ofReal p ≤ r) (hr : r ≠ ∞) (hrs : r ≤ ENNReal.ofReal s) (m : ℕ) :
    blockMinimum E phaseLaw r (3 ^ m) * ENNReal.ofReal ((m + 1 : ℝ) ^ (1 - 1 / p) / 2) ≤
      typeAt E phaseLaw (.ofReal p) (.ofReal s) (m + 1) := by
  have hp₁ : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨hp₁⟩
  have : Fact (1 ≤ r) := ⟨hp₁.trans hpr⟩
  have hs : 0 < s := zero_lt_one.trans_le (ENNReal.one_le_ofReal.1 ((hp₁.trans hpr).trans hrs))
  calc
    _ ≤ blockMinimum E phaseLaw r (3 ^ m) *
        typeAt (Fin (3 ^ m) → ℂ) phaseLaw (.ofReal p) (.ofReal s) (m + 1) := by
      gcongr
      have h := ofReal_cos_mul_rpow_le_typeAt_pi_phaseLaw (κ := Fin (3 ^ m)) (J := 3) (n := m)
        le_rfl (by simp) hp hs
      rwa [Nat.cast_ofNat, Real.cos_pi_div_three, one_div_mul_eq_div] at h
    _ ≤ _ := blockMinimum_mul_typeAt_pi_le isUnitLaw_phaseLaw.symmetricLaw hpr hr hrs

end Grid

section Rearrangement

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {g : Measure 𝕜} [IsProbabilityMeasure g] [g.IsNegInvariant] {r : ℝ≥0∞}

/-- **Decreasing rearrangement of the lengths.** For a sign-symmetric probability law over `ℝ`
or `ℂ` with finite `r`-th moment and `1 ≤ r`, the `j`-th largest norm of a coordinate of a tuple,
times the scalar moment, is at most `γ(j)` times the random norm of the tuple. Summing `q`-th
powers bounds the `ℓ^q` norm of the tuple by the random norm with the multiplier
`(∑_{j ≤ n} γ(j) ^ q) ^ (1 / q)`. -/
theorem sum_enorm_mul_rpow_le (hr : 1 ≤ r) (hg : MemLp id r g) {q : ℝ} (hq : 0 ≤ q) {n : ℕ}
    (x : Fin n → E) :
    ∑ i, (‖x i‖ₑ * eLpNorm id r g) ^ q ≤
      (∑ j ∈ Finset.range n, blockMinimum E g r (j + 1) ^ q) * lawNorm g r x ^ q := by
  set σ := Tuple.sortDesc fun i ↦ ‖x i‖
  have hσ : Antitone ((fun i ↦ ‖x i‖) ∘ σ) := Tuple.antitone_sortDesc _
  rw [← Equiv.sum_comp σ, Finset.sum_mul,
    ← Fin.sum_univ_eq_sum_range (fun j ↦ blockMinimum E g r (j + 1) ^ q * lawNorm g r x ^ q)]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hq]
  refine ENNReal.rpow_le_rpow ?_ hq
  -- The first `j + 1` coordinates in decreasing order all have norm at least that of the last.
  let e : Fin (j + 1) ↪ Fin n := (Fin.castLEEmb j.isLt).trans σ.toEmbedding
  refine le_trans ?_ (iInf_enorm_mul_le_blockMinimum_mul hr (Nat.succ_ne_zero j) x e
    (hg.lawNorm_ne_top _))
  gcongr
  refine le_iInf fun k ↦ eNorm_le_iff_norm_le.2 (hσ ?_)
  exact Fin.le_iff_val_le_val.2 (Nat.lt_succ_iff.1 k.isLt)

/-- **Dyadic summation of the block minimum constants.** For a sign-symmetric probability law
over `ℝ` or `ℂ`, `1 ≤ r`, `0 ≤ q` and `M ≥ 2`, the `q`-th powers of the block minimum constants
satisfy `∑_{j ≤ n} γ(j) ^ q ≤ M (1 - M γ(M) ^ q)⁻¹` for every `n`: submultiplicativity gives
`γ(j) ≤ γ(M) ^ k` on `[M ^ k, M ^ (k + 1))`, and the sum is a geometric series. -/
theorem sum_range_blockMinimum_rpow_le (hr : 1 ≤ r) {M : ℕ} (hM : 2 ≤ M) {q : ℝ} (hq : 0 ≤ q)
    (n : ℕ) :
    ∑ j ∈ Finset.range n, blockMinimum E g r (j + 1) ^ q ≤
      M * (1 - M * blockMinimum E g r M ^ q)⁻¹ := by
  set γ := blockMinimum E g r
  have hM₀ : M ≠ 0 := by omega
  have hpow (k : ℕ) : γ (M ^ k) ≤ γ M ^ k := by
    induction k with
    | zero => simpa using blockMinimum_le_one hr one_ne_zero
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact (blockMinimum_mul_le hr (pow_ne_zero k hM₀) hM₀).trans (by gcongr)
  -- On `[M ^ k, M ^ (k + 1))` the constants are at most `γ(M) ^ k`.
  have hterm (j : ℕ) : γ (j + 1) ^ q ≤ (γ M ^ q) ^ Nat.log M (j + 1) := by
    calc
      _ ≤ (γ M ^ Nat.log M (j + 1)) ^ q := by
        gcongr
        exact (blockMinimum_antitone hr (Nat.pow_log_le_self M j.succ_ne_zero)).trans (hpow _)
      _ = _ := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul, mul_comm]
  have hcard (k : ℕ) :
      ((Finset.range n).filter fun j ↦ Nat.log M (j + 1) = k).card ≤ M ^ (k + 1) := by
    refine (Finset.card_le_card fun j hj ↦ ?_).trans (Finset.card_range _).le
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_range, ← hj.2]
    exact (Nat.lt_succ_self j).trans (Nat.lt_pow_succ_log_self (by omega) _)
  calc
    _ ≤ ∑ j ∈ Finset.range n, (γ M ^ q) ^ Nat.log M (j + 1) := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = ∑ k ∈ Finset.range n, ∑ j ∈ (Finset.range n).filter fun j ↦ Nat.log M (j + 1) = k,
        (γ M ^ q) ^ Nat.log M (j + 1) := by
      refine (Finset.sum_fiberwise_of_maps_to (g := fun j ↦ Nat.log M (j + 1))
        (fun j hj ↦ ?_) _).symm
      rw [Finset.mem_range] at hj ⊢
      exact (Nat.log_lt_self M j.succ_ne_zero).trans_le hj
    _ = ∑ k ∈ Finset.range n, ∑ _ ∈ (Finset.range n).filter fun j ↦ Nat.log M (j + 1) = k,
        (γ M ^ q) ^ k :=
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun _ hj ↦ by
        rw [(Finset.mem_filter.1 hj).2]
    _ ≤ ∑ k ∈ Finset.range n, (M : ℝ≥0∞) * (M * γ M ^ q) ^ k := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_pow, ← mul_assoc, ← pow_succ']
      gcongr
      exact_mod_cast hcard k
    _ ≤ M * ∑' k, ((M : ℝ≥0∞) * γ M ^ q) ^ k := by
      rw [← Finset.mul_sum]
      gcongr
      exact sum_le_tsum _
    _ = _ := by rw [ENNReal.tsum_geometric]

/-- If `J ^ m` blocks, `J ≥ 2`, `m ≠ 0`, have block minimum constant at most `J⁻¹`, then for
`q ≥ m + 2` the sum of the `q`-th powers of all block minimum constants is at most `J ^ q`. -/
private theorem sum_range_blockMinimum_rpow_le_rpow (hr : 1 ≤ r) {J m : ℕ} (hJ : 2 ≤ J)
    (hm : m ≠ 0) {q : ℝ} (hq : m + 2 ≤ q) (hγ : blockMinimum E g r (J ^ m) ≤ (J : ℝ≥0∞)⁻¹)
    (n : ℕ) : ∑ j ∈ Finset.range n, blockMinimum E g r (j + 1) ^ q ≤ (J : ℝ≥0∞) ^ q := by
  have hq₀ : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hJ₁ : (1 : ℝ≥0∞) < J := by exact_mod_cast hJ
  have hJ₀ : (J : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans hJ₁).ne'
  have hM : 2 ≤ J ^ m := hJ.trans (Nat.le_self_pow hm J)
  set γ := blockMinimum E g r (J ^ m)
  -- The geometric ratio is at most `J⁻²`.
  have hratio : ((J ^ m : ℕ) : ℝ≥0∞) * γ ^ q ≤ ((J : ℝ≥0∞) ^ 2)⁻¹ := by
    calc
      _ ≤ (J : ℝ≥0∞) ^ m * ((J : ℝ≥0∞)⁻¹) ^ ((m + 2 : ℕ) : ℝ) := by
        rw [Nat.cast_pow]
        gcongr
        refine (ENNReal.rpow_le_rpow hγ hq₀.le).trans ?_
        exact ENNReal.rpow_le_rpow_of_exponent_ge (ENNReal.inv_le_one.2 hJ₁.le)
          (by exact_mod_cast hq)
      _ = _ := by
        rw [ENNReal.rpow_natCast, pow_add, ← mul_assoc, ← mul_pow,
          ENNReal.mul_inv_cancel hJ₀ (by simp), one_pow, one_mul, ENNReal.inv_pow]
  -- Hence the sum of the `q`-th powers of the block minimum constants is at most `J ^ q`.
  refine (sum_range_blockMinimum_rpow_le hr hM hq₀.le n).trans ?_
  calc
    _ ≤ ((J ^ m : ℕ) : ℝ≥0∞) * (1 - ((J : ℝ≥0∞) ^ 2)⁻¹)⁻¹ := by
      gcongr
    _ ≤ (J : ℝ≥0∞) ^ m * (J : ℝ≥0∞) ^ 2 := by
      rw [Nat.cast_pow]
      gcongr
      -- `(1 - J⁻²)⁻¹ ≤ J²` because `J⁻² + J⁻² ≤ 1`.
      have h2 : ((J : ℝ≥0∞) ^ 2)⁻¹ ≤ 2⁻¹ := by
        refine ENNReal.inv_le_inv.2 ?_
        calc
          (2 : ℝ≥0∞) ≤ J := by exact_mod_cast hJ
          _ ≤ (J : ℝ≥0∞) ^ 2 := by
            rw [sq]
            exact le_mul_of_one_le_left' hJ₁.le
      rw [ENNReal.inv_le_iff_inv_le]
      refine ENNReal.le_sub_of_add_le_left (by simp [hJ₀]) ?_
      exact (add_le_add h2 h2).trans_eq ENNReal.inv_two_add_inv_two
    _ = (J : ℝ≥0∞) ^ ((m + 2 : ℕ) : ℝ) := by rw [ENNReal.rpow_natCast, pow_add]
    _ ≤ _ := ENNReal.rpow_le_rpow_of_exponent_le hJ₁.le (by exact_mod_cast hq)

end Rearrangement

section Cotype

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {g : Measure 𝕜} [IsProbabilityMeasure g] {r s : ℝ≥0∞}

/-- **A finite cotype exponent from a decaying block minimum constant.** For a unit law over
`ℝ` or `ℂ`, `1 ≤ r`, an integer `J ≥ 2` and `m + 2 ≤ q`, if `J ^ m` blocks have block minimum
constant `γ(J ^ m) ≤ J⁻¹` at moment `r`, then the cotype constant at sequence exponent `q` and
moment `r` is at most `J`. -/
theorem cot_le_of_blockMinimum_pow_le (hg : IsUnitLaw g) (hr : 1 ≤ r) {J m : ℕ} (hJ : 2 ≤ J)
    {q : ℝ} (hq : m + 2 ≤ q) (hγ : blockMinimum E g r (J ^ m) ≤ (J : ℝ≥0∞)⁻¹) :
    cot E g (ENNReal.ofReal q) r ≤ J := by
  have := hg.symmetricLaw.isNegInvariant
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [cot_of_subsingleton]
  have hr₀ : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have hmem : MemLp id r g := hg.memLp_id r
  have hone : eLpNorm id r g = 1 := hg.eLpNorm_id hr₀
  have hq₀ : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hJ₁ : (1 : ℝ≥0∞) < J := by exact_mod_cast hJ
  -- On a nonzero space `γ(1) = 1`, so the hypothesis forces `m ≠ 0`.
  have hm : m ≠ 0 := by
    rintro rfl
    rw [pow_zero, blockMinimum_one (by simp [hone]) (by simp [hone])] at hγ
    exact (ENNReal.inv_lt_one.2 hJ₁).not_ge hγ
  have hsum := sum_range_blockMinimum_rpow_le_rpow (E := E) hr hJ hm hq hγ
  refine (hmem.cot_le_iff (by simp)).2 fun n x ↦ ?_
  -- The `q`-th power of the `ℓ^q` norm is the sum of the `q`-th powers of the lengths.
  have hlq : ENNReal.ofReal ‖WithLp.toLp (ENNReal.ofReal q) x‖ ^ q = ∑ i, ‖x i‖ₑ ^ q := by
    have h := PiLp.norm_rpow_eq_sum (by rwa [ENNReal.toReal_ofReal hq₀.le])
      (WithLp.toLp (ENNReal.ofReal q) x)
    rw [ENNReal.toReal_ofReal hq₀.le] at h
    rw [ENNReal.ofReal_rpow_of_nonneg (PiLp.norm_nonneg' _) hq₀.le, h,
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.toLp_apply, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq₀.le, ofReal_norm]
  rw [← ENNReal.rpow_le_rpow_iff hq₀, hlq, ENNReal.mul_rpow_of_nonneg _ _ hq₀.le]
  have h := sum_enorm_mul_rpow_le hr hmem hq₀.le x
  simp only [hone, mul_one] at h
  exact h.trans (by gcongr; exact hsum n)

/-- **König–Tzafriri, abstract form.** Let `g` be a unit law over `ℝ` or `ℂ`, `1 ≤ r`, `J ≥ 2`
and `a > 0`. If the block minimum constants of `J ^ m` blocks at moment `r` satisfy
`γ(J ^ m) (m + 1) ^ a ≤ B` for every `m`, then the cotype constant at sequence exponent
`q = 2 + (J B) ^ (1 / a)` and moment `r` is at most `J`. -/
theorem cot_le_of_forall_blockMinimum_mul_rpow_le (hg : IsUnitLaw g) (hr : 1 ≤ r) {J : ℕ}
    (hJ : 2 ≤ J) {a : ℝ} (ha : 0 < a) {B : ℝ≥0}
    (hB : ∀ m : ℕ, blockMinimum E g r (J ^ m) * ENNReal.ofReal ((m + 1 : ℝ) ^ a) ≤ B) :
    cot E g (ENNReal.ofReal (2 + (J * B) ^ a⁻¹)) r ≤ J := by
  set y : ℝ := (J * B : ℝ) ^ a⁻¹
  have hy : 0 ≤ y := by positivity
  -- The least `m` with `y ≤ m + 1`.
  set m := ⌈y⌉₊ - 1
  have hym : y ≤ m + 1 :=
    (Nat.le_ceil y).trans (by exact_mod_cast (by omega : ⌈y⌉₊ ≤ m + 1))
  have hq : (m : ℝ) + 2 ≤ 2 + y := by
    rcases Nat.eq_zero_or_pos ⌈y⌉₊ with h0 | hpos
    · have : m = 0 := by omega
      simp only [this, CharP.cast_eq_zero, zero_add]
      linarith
    · have hm : (m : ℝ) + 1 = ⌈y⌉₊ := by exact_mod_cast (by omega : m + 1 = ⌈y⌉₊)
      linarith [Nat.ceil_lt_add_one hy]
  refine cot_le_of_blockMinimum_pow_le hg hr hJ hq ?_
  -- Since `(m + 1) ^ a ≥ y ^ a = J B`, the hypothesis at `m` gives `γ(J ^ m) ≤ J⁻¹`.
  set A := ENNReal.ofReal ((m + 1 : ℝ) ^ a)
  have hA₁ : 1 ≤ A := ENNReal.one_le_ofReal.2 (Real.one_le_rpow (by linarith) ha.le)
  have hJB : (J : ℝ≥0∞) * B ≤ A := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.rpow_inv_rpow (by positivity : (0 : ℝ) ≤ J * B) ha.ne']
    exact Real.rpow_le_rpow hy hym ha.le
  have hγA := hB m
  obtain hB₀ | hB₀ := eq_or_ne B 0
  · rw [hB₀, ENNReal.coe_zero] at hγA
    exact (le_mul_of_one_le_right' hA₁).trans hγA |>.trans bot_le
  rw [ENNReal.le_inv_iff_mul_le, ← ENNReal.mul_le_mul_iff_left (c := B) (by simpa using hB₀)
    ENNReal.coe_ne_top, one_mul, mul_assoc]
  exact (mul_le_mul' le_rfl hJB).trans hγA

end Cotype

section KonigTzafriri

variable {E : Type*} [NormedAddCommGroup E] {p p' : ℝ} {T : ℝ≥0} {s : ℝ≥0∞}

/-- **König–Tzafriri over `ℝ`.** If a real normed space has real-sign type `p > 1` at moment
`p` with constant at most `T`, then it has cotype `q = 2 + (2 T) ^ p'` with constant at most
`2`, at every moment `s ≥ p`, where `p'` is the conjugate exponent. -/
theorem cot_rademacherMeasure_le_two_of_tau_le [NormedSpace ℝ E] (hpp' : p.HolderConjugate p')
    (hT : tau E rademacherMeasure (.ofReal p) (.ofReal p) ≤ T) (hs : ENNReal.ofReal p ≤ s) :
    cot E rademacherMeasure (.ofReal (2 + (2 * T) ^ p')) s ≤ 2 := by
  have h := cot_le_of_forall_blockMinimum_mul_rpow_le (E := E) (r := .ofReal p)
    isUnitLaw_rademacherMeasure (ENNReal.one_le_ofReal.2 hpp'.lt.le) le_rfl
    (by rw [one_div, hpp'.one_sub_inv]; exact hpp'.symm.inv_pos) fun m ↦
      (blockMinimum_mul_rpow_le_typeAt_rademacherMeasure hpp'.lt.le le_rfl ENNReal.ofReal_ne_top
        le_rfl m).trans ((typeAt_le_tau _).trans hT)
  rw [one_div, hpp'.one_sub_inv, inv_inv] at h
  exact_mod_cast (cot_anti_moment hs).trans h

/-- **König–Tzafriri over `ℂ`.** If a complex normed space has phase type `p > 1` at moment
`p` with constant at most `T`, then it has phase cotype `q = 2 + (6 T) ^ p'` with constant at
most `3`, at every moment `s ≥ p`, where `p'` is the conjugate exponent. -/
theorem cot_phaseLaw_le_three_of_tau_le [NormedSpace ℂ E] (hpp' : p.HolderConjugate p')
    (hT : tau E phaseLaw (.ofReal p) (.ofReal p) ≤ T) (hs : ENNReal.ofReal p ≤ s) :
    cot E phaseLaw (.ofReal (2 + (6 * T) ^ p')) s ≤ 3 := by
  have hB (m : ℕ) : blockMinimum E phaseLaw (.ofReal p) (3 ^ m) *
      ENNReal.ofReal ((m + 1 : ℝ) ^ (1 - 1 / p)) ≤ (2 * T : ℝ≥0) := by
    have h := (blockMinimum_mul_rpow_div_two_le_typeAt_phaseLaw (E := E) hpp'.lt.le le_rfl
      ENNReal.ofReal_ne_top le_rfl m).trans ((typeAt_le_tau _).trans hT)
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat, ← mul_div_assoc,
      ENNReal.div_le_iff (by simp) (by simp)] at h
    rwa [ENNReal.coe_mul, ENNReal.coe_ofNat, mul_comm (2 : ℝ≥0∞)]
  have h := cot_le_of_forall_blockMinimum_mul_rpow_le (E := E) (r := .ofReal p)
    isUnitLaw_phaseLaw (ENNReal.one_le_ofReal.2 hpp'.lt.le) (J := 3) (by norm_num)
    (by rw [one_div, hpp'.one_sub_inv]; exact hpp'.symm.inv_pos) hB
  rw [one_div, hpp'.one_sub_inv, inv_inv] at h
  have h6 : ((3 : ℕ) : ℝ) * ((2 * T : ℝ≥0) : ℝ) = 6 * T := by push_cast; ring
  rw [h6] at h
  exact_mod_cast (cot_anti_moment hs).trans h

end KonigTzafriri

end TauCeti.TypeCotype
