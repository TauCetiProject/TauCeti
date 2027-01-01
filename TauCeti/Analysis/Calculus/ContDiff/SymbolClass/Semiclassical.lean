/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.SymbolClass.Global
import TauCeti.Data.ENNReal.Mul

/-!
# Semiclassical symbol classes `S^m_δ`

A semiclassical family of symbols is a map `a : ℝ → E → F`, `h ↦ a h`, of which only the members
`a h` with `h` in a set `I` of parameters matter; typically `I` is a subset of `(0, 1]` accumulating
at `0`, and no measurability or continuity in `h` is asked. For a real order `m` and a type
`0 ≤ δ < 1`, the family lies in `S^m_δ` (`TauCeti.IsSemiclassicalSymbol I δ m a`) when each
member is smooth and

`h ^ (δ k) ⟨ξ⟩ ^ (k - m) ‖D^k (a h)(ξ)‖`, `⟨ξ⟩ = (1 + ‖ξ‖ ^ 2) ^ (1 / 2)`,

is bounded uniformly in `h ∈ I` and `ξ` for every degree `k`: each derivative may cost a factor
`h ^ (-δ)`. The suprema are the seminorms `TauCeti.semiclassicalSymbolSeminorm I δ m k a`, the
`h ^ (δ k)`-weighted suprema over `h ∈ I` of the symbol seminorms `TauCeti.symbolSeminorm` of the
members. A member may vary on the frequency scale `h ^ (-δ)`, as the moving bump
`ξ ↦ φ (h ^ (-δ) • (ξ - ω))` does; the type `δ = 0` is the case of families bounded in `S^m`, such
as the rescalings `h ↦ a (h • ·)` of a symbol `a` of order `m ≥ 0` that enter semiclassical
quantization.

## Main results

* `TauCeti.isSemiclassicalSymbol_iff`: the class in terms of explicit constants `C_k`;
* `TauCeti.semiclassicalSymbolSeminorm_antitone`, `TauCeti.IsSemiclassicalSymbol.mono_order`:
  `S^m_δ ⊆ S^n_δ` for `m ≤ n`, over any set of parameters;
* `TauCeti.IsSemiclassicalSymbol.mono`: `S^m_δ ⊆ S^n_ε` for `m ≤ n` and `δ ≤ ε`, for parameters in
  `(0, 1]`;
* `TauCeti.IsSemiclassicalSymbol.iteratedFDeriv`: a derivative of degree `r` maps `S^m_δ` to
  `h ^ (-δ r) S^(m - r)_δ`;
* `TauCeti.semiclassicalSymbolSeminorm_bilinear_le`, `TauCeti.IsSemiclassicalSymbol.bilinear`:
  for a continuous bilinear map `B`, `(a, b) ↦ B (a h ·) (b h ·)` maps `S^m_δ × S^n_δ` to
  `S^(m + n)_δ`, continuously; in particular pointwise products add orders
  (`TauCeti.IsSemiclassicalSymbol.mul`);
* `TauCeti.IsSemiclassicalSymbol.sum`, `TauCeti.IsSemiclassicalSymbol.congr`: finite sums stay in
  `S^m_δ`, and membership depends only on the members `a h` with `h ∈ I`;
* `TauCeti.isSemiclassicalSymbol_const_of_norm_le`: a uniformly bounded family of constants lies in
  `S^0_δ`;
* `TauCeti.IsGlobalSymbol.isSemiclassicalSymbol_const`: a symbol of order `m` independent of `h`
  lies in every `S^m_δ` with `δ ≥ 0`, over parameters in `[0, 1]`;
* `TauCeti.semiclassicalSymbolSeminorm_comp_smul_le`,
  `TauCeti.IsGlobalSymbol.isSemiclassicalSymbol_comp_smul`: the rescaled family
  `h ↦ a (h • ·)` of a symbol of order `m ≥ 0` lies in `S^m_0`, with seminorms no larger than
  those of `a`.

## References

* P. D. Nelson and A. Venkatesh, *The orbit method and analysis of automorphic forms*,
  Acta Math. 226 (2021), Definition 4.3 and §§4.4–4.5.
* M. Zworski, *Semiclassical Analysis*, Graduate Studies in Mathematics 138, AMS (2012), §4.4.
-/

public section

open Set Finset
open scoped ContDiff ENNReal

namespace TauCeti

variable {E F G V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- The **semiclassical symbol seminorm** `sup_{h ∈ I} h ^ (δ k) ‖a h‖_{m,k}` of a family of
symbols `a` over the set `I` of parameters, where `‖·‖_{m,k}` is `TauCeti.symbolSeminorm`.

The weight `h ^ (δ k)` is `Real.rpow`, clipped at `0` by `ENNReal.ofReal`: when `δ k ≠ 0`, it
vanishes at `h = 0` and may vanish for `h < 0`, so such members are effectively unconstrained. The
seminorm is meant for `I ⊆ Ioi 0`; for `δ = 0` the weight is identically `1`, which is why the
rescaling results allow `I ⊆ Icc (-1) 1`. -/
noncomputable def semiclassicalSymbolSeminorm (I : Set ℝ) (δ m : ℝ) (k : ℕ) (a : ℝ → E → F) :
    ℝ≥0∞ :=
  ⨆ h ∈ I, ENNReal.ofReal (h ^ (δ * k)) * symbolSeminorm m k (a h)

variable {I J : Set ℝ} {δ ε m n : ℝ} {k : ℕ} {a : ℝ → E → F} {b : ℝ → E → G}

theorem ofReal_mul_symbolSeminorm_le_semiclassicalSymbolSeminorm {h : ℝ} (hh : h ∈ I) :
    ENNReal.ofReal (h ^ (δ * k)) * symbolSeminorm m k (a h) ≤
      semiclassicalSymbolSeminorm I δ m k a :=
  le_iSup₂ (f := fun h (_ : h ∈ I) ↦ ENNReal.ofReal (h ^ (δ * k)) * symbolSeminorm m k (a h)) h hh

theorem semiclassicalSymbolSeminorm_le_iff {c : ℝ≥0∞} :
    semiclassicalSymbolSeminorm I δ m k a ≤ c ↔
      ∀ h ∈ I, ENNReal.ofReal (h ^ (δ * k)) * symbolSeminorm m k (a h) ≤ c :=
  iSup₂_le_iff

/-- A pointwise bound `h ^ (δ k) ⟨ξ⟩ ^ (k - m) ‖D^k (a h)(ξ)‖ ≤ C` for every `h ∈ I` and every `ξ`
bounds the seminorm `sup_{h ∈ I} h ^ (δ k) ‖a h‖_{m,k}` by `C`. -/
theorem semiclassicalSymbolSeminorm_le_ofReal {C : ℝ}
    (hC : ∀ h ∈ I, ∀ ξ, h ^ (δ * k) * ((1 + ‖ξ‖ ^ 2) ^ ((k - m) / 2) *
      ‖iteratedFDeriv ℝ k (a h) ξ‖) ≤ C) :
    semiclassicalSymbolSeminorm I δ m k a ≤ ENNReal.ofReal C := by
  refine semiclassicalSymbolSeminorm_le_iff.2 fun h hh ↦ ?_
  rcases le_or_gt (h ^ (δ * k)) 0 with ht | ht
  · simp [ENNReal.ofReal_of_nonpos ht]
  · have hmem : symbolSeminorm m k (a h) ≤ ENNReal.ofReal (C / h ^ (δ * k)) :=
      symbolSeminorm_le_ofReal fun ξ ↦ by
        rw [le_div_iff₀ ht, mul_comm]
        exact hC h hh ξ
    calc ENNReal.ofReal (h ^ (δ * k)) * symbolSeminorm m k (a h)
        ≤ ENNReal.ofReal (h ^ (δ * k)) * ENNReal.ofReal (C / h ^ (δ * k)) := by gcongr
      _ = ENNReal.ofReal C := by rw [← ENNReal.ofReal_mul ht.le, mul_div_cancel₀ _ ht.ne']

/-- A finite semiclassical seminorm bounds the seminorm of each member `a h` with `h > 0`. -/
theorem symbolSeminorm_ne_top_of_semiclassicalSymbolSeminorm_ne_top {h : ℝ} (hh : h ∈ I)
    (h0 : 0 < h) (hfin : semiclassicalSymbolSeminorm I δ m k a ≠ ⊤) :
    symbolSeminorm m k (a h) ≠ ⊤ := fun htop ↦ by
  have hle := ofReal_mul_symbolSeminorm_le_semiclassicalSymbolSeminorm (δ := δ) (m := m)
    (k := k) (a := a) hh
  rw [htop, ENNReal.mul_top (by simpa using Real.rpow_pos_of_pos h0 (δ * k))] at hle
  exact hfin (top_le_iff.1 hle)

/-- The seminorms only increase with the set of parameters. -/
theorem semiclassicalSymbolSeminorm_mono (hJI : J ⊆ I) :
    semiclassicalSymbolSeminorm J δ m k a ≤ semiclassicalSymbolSeminorm I δ m k a :=
  semiclassicalSymbolSeminorm_le_iff.2 fun _ hh ↦
    ofReal_mul_symbolSeminorm_le_semiclassicalSymbolSeminorm (hJI hh)

/-- The seminorms of the zero family vanish. -/
@[simp]
theorem semiclassicalSymbolSeminorm_zero (I : Set ℝ) (δ m : ℝ) (k : ℕ) :
    semiclassicalSymbolSeminorm I δ m k (0 : ℝ → E → F) = 0 := by
  simp [semiclassicalSymbolSeminorm]

/-- The seminorms are invariant under negation. -/
@[simp]
theorem semiclassicalSymbolSeminorm_neg (I : Set ℝ) (δ m : ℝ) (k : ℕ) (a : ℝ → E → F) :
    semiclassicalSymbolSeminorm I δ m k (-a) = semiclassicalSymbolSeminorm I δ m k a := by
  simp only [semiclassicalSymbolSeminorm, Pi.neg_apply, symbolSeminorm_neg]

/-- The seminorms are subadditive on families of `C^k` maps. -/
theorem semiclassicalSymbolSeminorm_add_le {a₁ a₂ : ℝ → E → F}
    (h₁ : ∀ h ∈ I, ContDiff ℝ k (a₁ h)) (h₂ : ∀ h ∈ I, ContDiff ℝ k (a₂ h)) :
    semiclassicalSymbolSeminorm I δ m k (a₁ + a₂) ≤
      semiclassicalSymbolSeminorm I δ m k a₁ + semiclassicalSymbolSeminorm I δ m k a₂ := by
  refine semiclassicalSymbolSeminorm_le_iff.2 fun h hh ↦ ?_
  calc ENNReal.ofReal (h ^ (δ * k)) * symbolSeminorm m k ((a₁ + a₂) h)
      ≤ ENNReal.ofReal (h ^ (δ * k)) * (symbolSeminorm m k (a₁ h) + symbolSeminorm m k (a₂ h)) :=
        mul_le_mul_right (symbolSeminorm_add_le (h₁ h hh) (h₂ h hh)) _
    _ ≤ _ := by
        rw [mul_add]
        exact add_le_add (ofReal_mul_symbolSeminorm_le_semiclassicalSymbolSeminorm hh)
          (ofReal_mul_symbolSeminorm_le_semiclassicalSymbolSeminorm hh)

/-- The seminorms are absolutely homogeneous on families of `C^k` maps. -/
theorem semiclassicalSymbolSeminorm_const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] (c : 𝕜) (ha : ∀ h ∈ I, ContDiff ℝ k (a h)) :
    semiclassicalSymbolSeminorm I δ m k (fun h ξ ↦ c • a h ξ) =
      ‖c‖ₑ * semiclassicalSymbolSeminorm I δ m k a := by
  simp only [semiclassicalSymbolSeminorm, ENNReal.mul_iSup]
  refine iSup_congr fun h ↦ iSup_congr fun hh ↦ ?_
  rw [symbolSeminorm_const_smul c (ha h hh), mul_left_comm]

/-- **Raising the order lowers the seminorms**, over any set of parameters. -/
theorem semiclassicalSymbolSeminorm_antitone (I : Set ℝ) (δ : ℝ) (k : ℕ) (a : ℝ → E → F) :
    Antitone fun m : ℝ ↦ semiclassicalSymbolSeminorm I δ m k a := fun _ _ hmn ↦
  semiclassicalSymbolSeminorm_le_iff.2 fun h hh ↦
    (mul_le_mul' le_rfl (symbolSeminorm_antitone k (a h) hmn)).trans
      (ofReal_mul_symbolSeminorm_le_semiclassicalSymbolSeminorm hh)

/-- For parameters in `(0, 1]`, raising the order `m` and the type `δ` lowers the seminorms. -/
theorem semiclassicalSymbolSeminorm_le_of_le (hI : I ⊆ Ioc 0 1) (hm : m ≤ n) (hδ : δ ≤ ε) :
    semiclassicalSymbolSeminorm I ε n k a ≤ semiclassicalSymbolSeminorm I δ m k a := by
  refine le_trans ?_ (semiclassicalSymbolSeminorm_antitone I δ k a hm)
  refine semiclassicalSymbolSeminorm_le_iff.2 fun h hh ↦ le_trans ?_
    (ofReal_mul_symbolSeminorm_le_semiclassicalSymbolSeminorm hh)
  obtain ⟨h0, h1⟩ := hI hh
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge h0 h1
    (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg k)))) le_rfl

/-- **The Leibniz bound, uniformly in the parameter.** For a continuous bilinear map `B` and
families of `C^k` maps over positive parameters, the seminorm of order `m + n`, type `δ` and degree
`k` of `h ↦ B (a h ·) (b h ·)` is at most `‖B‖ ∑_{i ≤ k} (k choose i) ‖a‖_{δ,m,i} ‖b‖_{δ,n,k-i}`. -/
theorem semiclassicalSymbolSeminorm_bilinear_le (hI : I ⊆ Ioi 0) (B : F →L[ℝ] G →L[ℝ] V)
    (ha : ∀ h ∈ I, ContDiff ℝ k (a h)) (hb : ∀ h ∈ I, ContDiff ℝ k (b h)) :
    semiclassicalSymbolSeminorm I δ (m + n) k (fun h ξ ↦ B (a h ξ) (b h ξ)) ≤
      ‖B‖ₑ * ∑ i ∈ range (k + 1), (k.choose i : ℝ≥0∞) * semiclassicalSymbolSeminorm I δ m i a *
        semiclassicalSymbolSeminorm I δ n (k - i) b := by
  refine semiclassicalSymbolSeminorm_le_iff.2 fun h hh ↦ ?_
  have h0 : 0 < h := hI hh
  -- The weight `h ^ (δ k)` splits as the product of the weights of the two Leibniz factors.
  have hsplit : ∀ i ∈ range (k + 1), ENNReal.ofReal (h ^ (δ * k)) =
      ENNReal.ofReal (h ^ (δ * i)) * ENNReal.ofReal (h ^ (δ * (k - i : ℕ))) := fun i hi ↦ by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add h0,
      Nat.cast_sub (Nat.lt_succ_iff.mp (mem_range.mp hi))]
    ring_nf
  calc ENNReal.ofReal (h ^ (δ * k)) * symbolSeminorm (m + n) k (fun ξ ↦ B (a h ξ) (b h ξ))
      ≤ ENNReal.ofReal (h ^ (δ * k)) * (‖B‖ₑ * ∑ i ∈ range (k + 1),
          (k.choose i : ℝ≥0∞) * symbolSeminorm m i (a h) * symbolSeminorm n (k - i) (b h)) := by
        gcongr
        exact symbolSeminorm_bilinear_le B (ha h hh) (hb h hh)
    _ = ‖B‖ₑ * ∑ i ∈ range (k + 1), (k.choose i : ℝ≥0∞) *
          (ENNReal.ofReal (h ^ (δ * i)) * symbolSeminorm m i (a h)) *
          (ENNReal.ofReal (h ^ (δ * (k - i : ℕ))) * symbolSeminorm n (k - i) (b h)) := by
        rw [mul_left_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [hsplit i hi]
        ring
    _ ≤ ‖B‖ₑ * ∑ i ∈ range (k + 1), (k.choose i : ℝ≥0∞) * semiclassicalSymbolSeminorm I δ m i a *
          semiclassicalSymbolSeminorm I δ n (k - i) b := by
        gcongr with i
        · exact ofReal_mul_symbolSeminorm_le_semiclassicalSymbolSeminorm hh
        · exact ofReal_mul_symbolSeminorm_le_semiclassicalSymbolSeminorm hh

/-! ### The classes `S^m_δ` -/

/-- A family `a : ℝ → E → F` is a **semiclassical symbol of order `m` and type `δ`** over the set
`I` of parameters, `a ∈ S^m_δ`, if every member `a h`, `h ∈ I`, is smooth and every seminorm
`sup_{h ∈ I} h ^ (δ k) ‖a h‖_{m,k}` is finite.

The weight `h ^ (δ k)` is `Real.rpow`: when `δ k ≠ 0`, it vanishes at `h = 0` and for `h < 0` it
has the sign of `cos (δ k π)`, so the seminorm bounds on members with `h ≤ 0` are not meaningful
(their smoothness is still required). The class is meant for `I ⊆ Ioi 0`. For `δ = 0` the weight
is identically `1`, which is why the rescaling results allow `I ⊆ Icc (-1) 1`. -/
def IsSemiclassicalSymbol (I : Set ℝ) (δ m : ℝ) (a : ℝ → E → F) : Prop :=
  (∀ h ∈ I, ContDiff ℝ ∞ (a h)) ∧ ∀ k : ℕ, semiclassicalSymbolSeminorm I δ m k a ≠ ⊤

theorem isSemiclassicalSymbol_def :
    IsSemiclassicalSymbol I δ m a ↔
      (∀ h ∈ I, ContDiff ℝ ∞ (a h)) ∧ ∀ k : ℕ, semiclassicalSymbolSeminorm I δ m k a ≠ ⊤ :=
  Iff.rfl

/-- Over positive parameters, a family lies in `S^m_δ` exactly when its members are smooth and
satisfy `h ^ (δ k) ‖D^k (a h)(ξ)‖ ≤ C_k ⟨ξ⟩ ^ (m - k)` with constants `C_k` independent of `h`. -/
theorem isSemiclassicalSymbol_iff (hI : I ⊆ Ioi 0) :
    IsSemiclassicalSymbol I δ m a ↔ (∀ h ∈ I, ContDiff ℝ ∞ (a h)) ∧
      ∀ k : ℕ, ∃ C, ∀ h ∈ I, ∀ ξ,
        h ^ (δ * k) * ‖iteratedFDeriv ℝ k (a h) ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - k) / 2) := by
  refine and_congr_right fun _ ↦ forall_congr' fun k ↦ ⟨fun hfin ↦ ?_, fun ⟨C, hC⟩ ↦ ?_⟩
  · refine ⟨(semiclassicalSymbolSeminorm I δ m k a).toReal, fun h hh ξ ↦ ?_⟩
    have hp : 0 < h ^ (δ * k) := Real.rpow_pos_of_pos (hI hh) _
    have hne := symbolSeminorm_ne_top_of_semiclassicalSymbolSeminorm_ne_top hh (hI hh) hfin
    -- Multiply the pointwise bound of the member `a h` by `h ^ (δ k)`.
    calc h ^ (δ * k) * ‖iteratedFDeriv ℝ k (a h) ξ‖
        ≤ h ^ (δ * k) * ((symbolSeminorm m k (a h)).toReal * (1 + ‖ξ‖ ^ 2) ^ ((m - k) / 2)) :=
          mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_le_toReal_symbolSeminorm hne ξ) hp.le
      _ = (ENNReal.ofReal (h ^ (δ * k)) * symbolSeminorm m k (a h)).toReal *
            (1 + ‖ξ‖ ^ 2) ^ ((m - k) / 2) := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le, mul_assoc]
      _ ≤ (semiclassicalSymbolSeminorm I δ m k a).toReal * (1 + ‖ξ‖ ^ 2) ^ ((m - k) / 2) := by
          gcongr
          exact ofReal_mul_symbolSeminorm_le_semiclassicalSymbolSeminorm hh
  · refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C))
      (semiclassicalSymbolSeminorm_le_iff.2 fun h hh ↦ ?_)
    have hp : 0 < h ^ (δ * k) := Real.rpow_pos_of_pos (hI hh) _
    -- The member `a h` has seminorm at most `C / h ^ (δ k)`.
    have hmem : symbolSeminorm m k (a h) ≤ ENNReal.ofReal (C / h ^ (δ * k)) :=
      symbolSeminorm_le_ofReal_of_norm_le fun ξ ↦ by
        rw [div_mul_eq_mul_div, le_div_iff₀ hp, mul_comm]
        exact hC h hh ξ
    calc ENNReal.ofReal (h ^ (δ * k)) * symbolSeminorm m k (a h)
        ≤ ENNReal.ofReal (h ^ (δ * k)) * ENNReal.ofReal (C / h ^ (δ * k)) := by gcongr
      _ = ENNReal.ofReal C := by
          rw [← ENNReal.ofReal_mul hp.le, mul_div_cancel₀ _ hp.ne']

namespace IsSemiclassicalSymbol

theorem contDiff (ha : IsSemiclassicalSymbol I δ m a) {h : ℝ} (hh : h ∈ I) :
    ContDiff ℝ ∞ (a h) :=
  ha.1 h hh

theorem semiclassicalSymbolSeminorm_ne_top (ha : IsSemiclassicalSymbol I δ m a) (k : ℕ) :
    semiclassicalSymbolSeminorm I δ m k a ≠ ⊤ :=
  ha.2 k

/-- Each member `a h` with `h > 0` of a family in `S^m_δ` is a symbol of order `m`. -/
theorem isGlobalSymbol (ha : IsSemiclassicalSymbol I δ m a) {h : ℝ} (hh : h ∈ I) (h0 : 0 < h) :
    IsGlobalSymbol m (a h) :=
  isGlobalSymbol_def.2 ⟨ha.1 h hh, fun k ↦
    symbolSeminorm_ne_top_of_semiclassicalSymbolSeminorm_ne_top hh h0 (ha.2 k)⟩

/-- Restricting the parameters to a subset preserves `S^m_δ`. -/
theorem subset (ha : IsSemiclassicalSymbol I δ m a) (hJI : J ⊆ I) :
    IsSemiclassicalSymbol J δ m a :=
  ⟨fun h hh ↦ ha.1 h (hJI hh), fun k ↦
    ne_top_of_le_ne_top (ha.2 k) (semiclassicalSymbolSeminorm_mono hJI)⟩

/-- **Inclusion in the order**: `S^m_δ ⊆ S^n_δ` when `m ≤ n`, over any set of parameters. -/
theorem mono_order (ha : IsSemiclassicalSymbol I δ m a) (hm : m ≤ n) :
    IsSemiclassicalSymbol I δ n a :=
  ⟨ha.1, fun k ↦ ne_top_of_le_ne_top (ha.2 k) (semiclassicalSymbolSeminorm_antitone I δ k a hm)⟩

/-- **Inclusion**: for parameters in `(0, 1]`, `S^m_δ ⊆ S^n_ε` when `m ≤ n` and `δ ≤ ε`. -/
theorem mono (ha : IsSemiclassicalSymbol I δ m a) (hI : I ⊆ Ioc 0 1) (hm : m ≤ n) (hδ : δ ≤ ε) :
    IsSemiclassicalSymbol I ε n a :=
  ⟨ha.1, fun k ↦ ne_top_of_le_ne_top (ha.2 k) (semiclassicalSymbolSeminorm_le_of_le hI hm hδ)⟩

/-- **Derivatives cost `h ^ (-δ)` each**: over positive parameters, the `r`-th derivative of a
family in `S^m_δ` lies in `h ^ (-δ r) S^(m - r)_δ`, that is,
`h ↦ h ^ (δ r) • D^r (a h)` lies in `S^(m - r)_δ`. -/
theorem iteratedFDeriv (ha : IsSemiclassicalSymbol I δ m a) (hI : I ⊆ Ioi 0) (r : ℕ) :
    IsSemiclassicalSymbol I δ (m - r) fun h ξ ↦ h ^ (δ * r) • iteratedFDeriv ℝ r (a h) ξ := by
  refine ⟨fun h hh ↦ ((ha.1 h hh).iteratedFDeriv_right (by simp)).const_smul _, fun k ↦ ?_⟩
  refine ne_top_of_le_ne_top (ha.2 (k + r)) (semiclassicalSymbolSeminorm_le_iff.2 fun h hh ↦ ?_)
  have h0 : 0 < h := hI hh
  refine le_of_eq_of_le ?_ (ofReal_mul_symbolSeminorm_le_semiclassicalSymbolSeminorm hh)
  rw [symbolSeminorm_const_smul _ ((ha.1 h hh).iteratedFDeriv_right (by simp)),
    symbolSeminorm_iteratedFDeriv, ← ofReal_norm, Real.norm_of_nonneg (by positivity),
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add h0]
  push_cast
  ring_nf

/-- **Products add orders**: over positive parameters, for a continuous bilinear map `B`, if
`a ∈ S^m_δ` and `b ∈ S^n_δ`, then `h ↦ B (a h ·) (b h ·)` lies in `S^(m + n)_δ`. -/
theorem bilinear (ha : IsSemiclassicalSymbol I δ m a) (hb : IsSemiclassicalSymbol I δ n b)
    (hI : I ⊆ Ioi 0) (B : F →L[ℝ] G →L[ℝ] V) :
    IsSemiclassicalSymbol I δ (m + n) fun h ξ ↦ B (a h ξ) (b h ξ) := by
  refine ⟨fun h hh ↦ B.isBoundedBilinearMap.contDiff.comp ((ha.1 h hh).prodMk (hb.1 h hh)),
    fun k ↦ ?_⟩
  exact ne_top_of_le_ne_top (ENNReal.mul_sum_choose_mul_mul_ne_top eNorm_ne_top ha.2 hb.2 k)
    (semiclassicalSymbolSeminorm_bilinear_le hI B (fun h hh ↦ (ha.1 h hh).of_le (by simp))
      (fun h hh ↦ (hb.1 h hh).of_le (by simp)))

/-- The zero family lies in every `S^m_δ`. -/
theorem zero : IsSemiclassicalSymbol I δ m (0 : ℝ → E → F) :=
  ⟨fun _ _ ↦ contDiff_const, fun k ↦ by simp⟩

theorem add {a₁ a₂ : ℝ → E → F} (h₁ : IsSemiclassicalSymbol I δ m a₁)
    (h₂ : IsSemiclassicalSymbol I δ m a₂) : IsSemiclassicalSymbol I δ m (a₁ + a₂) :=
  ⟨fun h hh ↦ (h₁.1 h hh).add (h₂.1 h hh), fun k ↦
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h₁.2 k, h₂.2 k⟩)
      (semiclassicalSymbolSeminorm_add_le (fun h hh ↦ (h₁.1 h hh).of_le (by simp))
        (fun h hh ↦ (h₂.1 h hh).of_le (by simp)))⟩

theorem neg (ha : IsSemiclassicalSymbol I δ m a) : IsSemiclassicalSymbol I δ m (-a) :=
  ⟨fun h hh ↦ (ha.1 h hh).neg, fun k ↦ by rw [semiclassicalSymbolSeminorm_neg]; exact ha.2 k⟩

theorem sub {a₁ a₂ : ℝ → E → F} (h₁ : IsSemiclassicalSymbol I δ m a₁)
    (h₂ : IsSemiclassicalSymbol I δ m a₂) : IsSemiclassicalSymbol I δ m (a₁ - a₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

/-- A finite sum of families in `S^m_δ` lies in `S^m_δ`. -/
theorem sum {ι : Type*} (s : Finset ι) {a : ι → ℝ → E → F}
    (ha : ∀ i ∈ s, IsSemiclassicalSymbol I δ m (a i)) :
    IsSemiclassicalSymbol I δ m fun h ξ ↦ ∑ i ∈ s, a i h ξ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ha i (mem_insert_self i s)).add (ih fun j hj ↦ ha j (mem_insert_of_mem hj))

/-- Membership in `S^m_δ` depends only on the members `a h` with `h ∈ I`. -/
theorem congr (ha : IsSemiclassicalSymbol I δ m a) {a' : ℝ → E → F} (haa' : ∀ h ∈ I, a h = a' h) :
    IsSemiclassicalSymbol I δ m a' := by
  have hseminorm (k : ℕ) :
      semiclassicalSymbolSeminorm I δ m k a' = semiclassicalSymbolSeminorm I δ m k a := by
    simp only [semiclassicalSymbolSeminorm]
    exact iSup_congr fun h ↦ iSup_congr fun hh ↦ by rw [haa' h hh]
  exact ⟨fun h hh ↦ haa' h hh ▸ ha.1 h hh, fun k ↦ hseminorm k ▸ ha.2 k⟩

end IsSemiclassicalSymbol

/-- A constant family lies in `S^0_δ`, over any set of parameters and for any type `δ`. -/
theorem isSemiclassicalSymbol_const (c : F) : IsSemiclassicalSymbol I δ 0 fun _ (_ : E) ↦ c := by
  refine ⟨fun _ _ ↦ contDiff_const, fun k ↦ ne_top_of_le_ne_top (eNorm_ne_top (x := c))
    (semiclassicalSymbolSeminorm_le_iff.2 fun h _ ↦ ?_)⟩
  rw [symbolSeminorm_const]
  split_ifs with hk
  · simp [hk]
  · simp

/-- A family of constants that is bounded uniformly in the parameter lies in `S^0_δ`, over any set
of parameters and for any type `δ`. -/
theorem isSemiclassicalSymbol_const_of_norm_le {c : ℝ → F} {C : ℝ} (hc : ∀ h ∈ I, ‖c h‖ ≤ C) :
    IsSemiclassicalSymbol I δ 0 fun h (_ : E) ↦ c h := by
  refine ⟨fun _ _ ↦ contDiff_const, fun k ↦ ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C))
    (semiclassicalSymbolSeminorm_le_iff.2 fun h hh ↦ ?_)⟩
  rw [symbolSeminorm_const]
  split_ifs with hk
  · simpa [hk, ← ofReal_norm] using ENNReal.ofReal_le_ofReal (hc h hh)
  · simp

namespace IsSemiclassicalSymbol

/-- Over positive parameters, scalar multiples of a family in `S^n_δ` by a scalar family in
`S^m_δ` lie in `S^(m + n)_δ`. -/
theorem smul {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F]
    [IsScalarTower ℝ 𝕜 F] {c : ℝ → E → 𝕜} (hc : IsSemiclassicalSymbol I δ m c)
    (ha : IsSemiclassicalSymbol I δ n a) (hI : I ⊆ Ioi 0) :
    IsSemiclassicalSymbol I δ (m + n) fun h ξ ↦ c h ξ • a h ξ :=
  hc.bilinear ha hI (ContinuousLinearMap.lsmul ℝ 𝕜)

/-- A constant multiple of a family in `S^m_δ` lies in `S^m_δ`, over any set of parameters. -/
theorem const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F]
    [IsScalarTower ℝ 𝕜 F] (ha : IsSemiclassicalSymbol I δ m a) (c : 𝕜) :
    IsSemiclassicalSymbol I δ m fun h ξ ↦ c • a h ξ :=
  ⟨fun h hh ↦ (ha.1 h hh).const_smul c, fun k ↦ by
    rw [semiclassicalSymbolSeminorm_const_smul c fun h hh ↦ (ha.1 h hh).of_le (by simp)]
    exact ENNReal.mul_ne_top eNorm_ne_top (ha.2 k)⟩

/-- Over positive parameters, pointwise products of families in `S^m_δ` and `S^n_δ` lie in
`S^(m + n)_δ`. -/
theorem mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {a b : ℝ → E → A}
    (ha : IsSemiclassicalSymbol I δ m a) (hb : IsSemiclassicalSymbol I δ n b) (hI : I ⊆ Ioi 0) :
    IsSemiclassicalSymbol I δ (m + n) fun h ξ ↦ a h ξ * b h ξ :=
  ha.bilinear hb hI (ContinuousLinearMap.mul ℝ A)

end IsSemiclassicalSymbol

/-- A symbol of order `m` that does not depend on the parameter lies in every `S^m_δ`, `δ ≥ 0`,
over parameters in `[0, 1]`. -/
theorem IsGlobalSymbol.isSemiclassicalSymbol_const {a : E → F} (ha : IsGlobalSymbol m a)
    (hI : I ⊆ Icc 0 1) (hδ : 0 ≤ δ) : IsSemiclassicalSymbol I δ m fun _ ↦ a := by
  refine ⟨fun _ _ ↦ ha.contDiff, fun k ↦ ne_top_of_le_ne_top (ha.symbolSeminorm_ne_top k)
    (semiclassicalSymbolSeminorm_le_iff.2 fun h hh ↦ ?_)⟩
  obtain ⟨h0, h1⟩ := hI hh
  refine mul_le_of_le_one_left (by positivity) (ENNReal.ofReal_le_one.2 ?_)
  exact Real.rpow_le_one h0 h1 (by positivity)

/-- **Rescaling is uniformly bounded on `S^m` for `m ≥ 0`.** For parameters with `|h| ≤ 1`, the
rescaled family `h ↦ a (h • ·)` has `S^m_0` seminorms no larger than the `S^m` seminorms of `a`. -/
theorem semiclassicalSymbolSeminorm_comp_smul_le (hm : 0 ≤ m) (hI : I ⊆ Icc (-1) 1) (k : ℕ)
    (a : E → F) :
    semiclassicalSymbolSeminorm I 0 m k (fun h ξ ↦ a (h • ξ)) ≤ symbolSeminorm m k a :=
  semiclassicalSymbolSeminorm_le_iff.2 fun _ hh ↦ by
    simpa using symbolSeminorm_comp_smul_le hm (abs_le.2 (hI hh)) k a

/-- The rescaled family `h ↦ a (h • ·)` of a symbol `a` of order `m ≥ 0`, over parameters with
`|h| ≤ 1`, lies in `S^m_0`. -/
theorem IsGlobalSymbol.isSemiclassicalSymbol_comp_smul {a : E → F} (ha : IsGlobalSymbol m a)
    (hm : 0 ≤ m) (hI : I ⊆ Icc (-1) 1) : IsSemiclassicalSymbol I 0 m fun h ξ ↦ a (h • ξ) :=
  ⟨fun h _ ↦ ha.contDiff.comp (contDiff_const_smul h), fun k ↦
    ne_top_of_le_ne_top (ha.symbolSeminorm_ne_top k)
      (semiclassicalSymbolSeminorm_comp_smul_le hm hI k a)⟩

end TauCeti
