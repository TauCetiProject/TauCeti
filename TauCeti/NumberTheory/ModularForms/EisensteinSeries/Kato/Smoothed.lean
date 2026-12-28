/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Kato
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.Smoothing

/-!
# Kato's smoothed Eisenstein series

For a natural number `c` (Kato takes `c > 1` prime to `6N`), Kato's smoothed Eisenstein series of
level `Γ(N)` at the torsion index `(α, β) = (a₀ / N, a₁ / N)` are

`c-E^(k)_(α,β) = c² E^(k)_(α,β) - c^k E^(k)_(cα,cβ)` and
`c-F^(k)_(α,β) = c² F^(k)_(α,β) - c^(2-k) F^(k)_(cα,cβ)`,

with `E~^(2)` in place of `E^(2)` in weight two. Kato defines `c-E^(k)` algebraically, as the
pullback along the torsion section of `D^(k-1) dlog c-θ` for the theta function `c-θ` with divisor
`c²[0] - E[c]`; here the smoothed series are built from the analytic series `E^(k)` and `F^(k)`
through the smoothing formulas above. They, rather than `E^(k)` and `F^(k)` themselves, are the
series that come with the smoothed Siegel units `c-g_(α,β)`: in weight two,
`dlog c-g_(α,β) = -c-F^(2)_(α,β)`
(`TauCeti.ModularForm.logDeriv_smoothedTheta_eq_smoothedKatoEisensteinF2`). Each of them is the
rational smoothing `c² g - g_c` of `TauCeti.ModularForm.rationalSmoothing`, applied to the series
at `(α, β)` and the rescaled series at `(cα, cβ)`.

In weight one `F^(1) = E^(1)` (`TauCeti.EisensteinSeries.katoEisensteinF1_eq_katoEisensteinE1`),
and the two smoothings `c² E^(1)_(α,β) - c E^(1)_(cα,cβ)` and `c² F^(1)_(α,β) - c F^(1)_(cα,cβ)`
agree, so a single series `TauCeti.EisensteinSeries.smoothedKatoEisensteinE1` represents both.

## Main definitions

* `TauCeti.EisensteinSeries.smoothedKatoEisensteinE`,
  `TauCeti.EisensteinSeries.smoothedKatoEisensteinF`: `c-E^(k)` and `c-F^(k)` for `k ≥ 3`.
* `TauCeti.EisensteinSeries.smoothedKatoEisensteinE1`: `c-E^(1) = c-F^(1)`.
* `TauCeti.EisensteinSeries.smoothedKatoEisensteinE2`,
  `TauCeti.EisensteinSeries.smoothedKatoEisensteinF2`: `c-E~^(2)` and `c-F^(2)`.

## Main results

* `TauCeti.ModularForm.rationalSmoothing_eq_smul_sub`: the rational smoothing of modular forms
  with complex scalars.
* `TauCeti.EisensteinSeries.smoothedKatoEisensteinE_eq` and its analogues: the defining linear
  combinations, with complex scalars.
* `TauCeti.EisensteinSeries.smoothedKatoEisensteinF2_eq_sub_smul_of_smul_eq` and its analogues: at
  an index fixed by multiplication by `c`, the smoothing multiplies the series by `c² - c^k`,
  respectively `c² - c^(2-k)`; in particular `c-F^(2) = (c² - 1) F^(2)`, which is `24 F^(2)` at
  `c = 5`.
* `TauCeti.EisensteinSeries.coe_smoothedKatoEisensteinE_slash` and its analogues: the
  `SL(2, ℤ)` action on the torsion index through the right action of rows,
  `c-E^(k)_a ∣[k] γ = c-E^(k)_(a γ)`.
* `TauCeti.EisensteinSeries.qExpansion_smoothedKatoEisensteinF2_coeff_zero`: for `c a ≠ 0`, the
  constant term of `c-F^(2)_(a/N)` is `-(c² B₂(α) - B₂(⟨c α⟩)) / 2`, with `0 ≤ α = a₀ / N < 1`,
  `⟨·⟩` the fractional part and `B₂(x) = x² - x + 1/6`: minus the smoothed Bernoulli exponent of
  `q` in the product formula of the smoothed Siegel unit `c-g_(α,β)`.

## References

* K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*, Astérisque 295
  (2004), 117–290: §§3.2–3.5 (the series `c-E^(k)` and `c-F^(k)` and their smoothing formulas),
  pp. 135–137, and the definitions after 4.2, p. 143.
-/

public section

noncomputable section

open ModularForm UpperHalfPlane Matrix CongruenceSubgroup Complex
open scoped MatrixGroups

namespace TauCeti.ModularForm

/-- The rational smoothing of two modular forms, computed with complex scalars: for `c ∈ ℚ`,
`rationalSmoothing c f g = c² • f - g` with `c²` acting as a complex number. -/
theorem rationalSmoothing_eq_smul_sub {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] {k : ℤ}
    (c : ℚ) (f g : ModularForm Γ k) :
    rationalSmoothing c f g = (c : ℂ) ^ 2 • f - g := by
  ext τ
  simp [rationalSmoothing_eq, Rat.smul_def]

end TauCeti.ModularForm

open TauCeti.ModularForm (rationalSmoothing rationalSmoothing_eq_smul_sub)

namespace TauCeti.EisensteinSeries

variable {N : ℕ} [NeZero N]

/-! ### Weight at least three -/

section Weight

variable (k : ℕ) (hk : 3 ≤ k)

/-- **Kato's smoothed Eisenstein series** `c-E^(k)_(α,β) = c² E^(k)_(α,β) - c^k E^(k)_(cα,cβ)` of
weight `k ≥ 3` and level `Γ(N)`, at the torsion index `(α, β) = (a₀ / N, a₁ / N)`: the rational
smoothing of `E^(k)_(a/N)` and `c^k E^(k)_(c a/N)`. -/
def smoothedKatoEisensteinE (c : ℕ) (a : Fin 2 → ZMod N) : ModularForm Γ(N) k :=
  rationalSmoothing c (katoEisensteinE k hk a) ((c : ℂ) ^ k • katoEisensteinE k hk (c • a))

/-- `c-E^(k)_(α,β) = c² E^(k)_(α,β) - c^k E^(k)_(cα,cβ)`. -/
theorem smoothedKatoEisensteinE_eq (c : ℕ) (a : Fin 2 → ZMod N) :
    smoothedKatoEisensteinE k hk c a =
      (c : ℂ) ^ 2 • katoEisensteinE k hk a - (c : ℂ) ^ k • katoEisensteinE k hk (c • a) := by
  rw [smoothedKatoEisensteinE, rationalSmoothing_eq_smul_sub, Rat.cast_natCast]

/-- At an index fixed by multiplication by `c`, `c-E^(k)_(α,β) = (c² - c^k) E^(k)_(α,β)`. -/
theorem smoothedKatoEisensteinE_eq_sub_smul_of_smul_eq {c : ℕ} {a : Fin 2 → ZMod N}
    (h : c • a = a) :
    smoothedKatoEisensteinE k hk c a = ((c : ℂ) ^ 2 - (c : ℂ) ^ k) • katoEisensteinE k hk a := by
  rw [smoothedKatoEisensteinE_eq, h, sub_smul]

/-- **The group action on `c-E^(k)`.** For `γ ∈ SL(2, ℤ)`, `c-E^(k)_a ∣[k] γ = c-E^(k)_(a γ)`,
where `a γ` is the right action of `γ mod N` on the row vector `a`. -/
theorem coe_smoothedKatoEisensteinE_slash (c : ℕ) (a : Fin 2 → ZMod N) (γ : SL(2, ℤ)) :
    ⇑(smoothedKatoEisensteinE k hk c a) ∣[(k : ℤ)] γ =
      ⇑(smoothedKatoEisensteinE k hk c
        (a ᵥ* ((γ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)))) := by
  simp only [smoothedKatoEisensteinE_eq, FunLike.coe_sub, FunLike.coe_smul, SlashAction.sub_slash,
    SL_smul_slash, coe_katoEisensteinE_slash, smul_vecMul]

/-- **Kato's smoothed Eisenstein series** `c-F^(k)_(α,β) = c² F^(k)_(α,β) - c^(2-k) F^(k)_(cα,cβ)`
of weight `k ≥ 3` and level `Γ(N)`, at the torsion index `(α, β) = (a₀ / N, a₁ / N)`: the rational
smoothing of `F^(k)_(a/N)` and `c^(2-k) F^(k)_(c a/N)`. -/
def smoothedKatoEisensteinF (c : ℕ) (a : Fin 2 → ZMod N) : ModularForm Γ(N) k :=
  rationalSmoothing c (katoEisensteinF k hk a)
    ((c : ℂ) ^ (2 - k : ℤ) • katoEisensteinF k hk (c • a))

/-- `c-F^(k)_(α,β) = c² F^(k)_(α,β) - c^(2-k) F^(k)_(cα,cβ)`. -/
theorem smoothedKatoEisensteinF_eq (c : ℕ) (a : Fin 2 → ZMod N) :
    smoothedKatoEisensteinF k hk c a = (c : ℂ) ^ 2 • katoEisensteinF k hk a -
      (c : ℂ) ^ (2 - k : ℤ) • katoEisensteinF k hk (c • a) := by
  rw [smoothedKatoEisensteinF, rationalSmoothing_eq_smul_sub, Rat.cast_natCast]

/-- At an index fixed by multiplication by `c`, `c-F^(k)_(α,β) = (c² - c^(2-k)) F^(k)_(α,β)`. -/
theorem smoothedKatoEisensteinF_eq_sub_smul_of_smul_eq {c : ℕ} {a : Fin 2 → ZMod N}
    (h : c • a = a) :
    smoothedKatoEisensteinF k hk c a =
      ((c : ℂ) ^ 2 - (c : ℂ) ^ (2 - k : ℤ)) • katoEisensteinF k hk a := by
  rw [smoothedKatoEisensteinF_eq, h, sub_smul]

/-- **The group action on `c-F^(k)`.** For `γ ∈ SL(2, ℤ)`, `c-F^(k)_a ∣[k] γ = c-F^(k)_(a γ)`. -/
theorem coe_smoothedKatoEisensteinF_slash (c : ℕ) (a : Fin 2 → ZMod N) (γ : SL(2, ℤ)) :
    ⇑(smoothedKatoEisensteinF k hk c a) ∣[(k : ℤ)] γ =
      ⇑(smoothedKatoEisensteinF k hk c
        (a ᵥ* ((γ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)))) := by
  simp only [smoothedKatoEisensteinF_eq, FunLike.coe_sub, FunLike.coe_smul, SlashAction.sub_slash,
    SL_smul_slash, coe_katoEisensteinF_slash, smul_vecMul]

end Weight

/-! ### Weight one -/

/-- **Kato's smoothed Eisenstein series** `c-E^(1)_(α,β) = c² E^(1)_(α,β) - c E^(1)_(cα,cβ)` of
weight one and level `Γ(N)`, at the torsion index `(α, β) = (a₀ / N, a₁ / N)`. Since
`F^(1) = E^(1)` (`katoEisensteinF1_eq_katoEisensteinE1`), it is also Kato's
`c-F^(1)_(α,β) = c² F^(1)_(α,β) - c^(2-1) F^(1)_(cα,cβ)`. -/
def smoothedKatoEisensteinE1 (c : ℕ) (a : Fin 2 → ZMod N) : ModularForm Γ(N) 1 :=
  rationalSmoothing c (katoEisensteinE1 a) ((c : ℂ) • katoEisensteinE1 (c • a))

/-- `c-E^(1)_(α,β) = c² E^(1)_(α,β) - c E^(1)_(cα,cβ)`. -/
theorem smoothedKatoEisensteinE1_eq (c : ℕ) (a : Fin 2 → ZMod N) :
    smoothedKatoEisensteinE1 c a =
      (c : ℂ) ^ 2 • katoEisensteinE1 a - (c : ℂ) • katoEisensteinE1 (c • a) := by
  rw [smoothedKatoEisensteinE1, rationalSmoothing_eq_smul_sub, Rat.cast_natCast]

/-- At an index fixed by multiplication by `c`, `c-E^(1)_(α,β) = (c² - c) E^(1)_(α,β)`. -/
theorem smoothedKatoEisensteinE1_eq_sub_smul_of_smul_eq {c : ℕ} {a : Fin 2 → ZMod N}
    (h : c • a = a) :
    smoothedKatoEisensteinE1 c a = ((c : ℂ) ^ 2 - c) • katoEisensteinE1 a := by
  rw [smoothedKatoEisensteinE1_eq, h, sub_smul]

/-- **The group action on `c-E^(1)`.** For `γ ∈ SL(2, ℤ)`, `c-E^(1)_a ∣[1] γ = c-E^(1)_(a γ)`. -/
theorem coe_smoothedKatoEisensteinE1_slash (c : ℕ) (a : Fin 2 → ZMod N) (γ : SL(2, ℤ)) :
    ⇑(smoothedKatoEisensteinE1 c a) ∣[(1 : ℤ)] γ =
      ⇑(smoothedKatoEisensteinE1 c
        (a ᵥ* ((γ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)))) := by
  simp only [smoothedKatoEisensteinE1_eq, FunLike.coe_sub, FunLike.coe_smul, SlashAction.sub_slash,
    SL_smul_slash, coe_katoEisensteinE1_slash, smul_vecMul]

/-! ### Weight two -/

/-- **Kato's smoothed Eisenstein series** `c-E~^(2)_(α,β) = c² E~^(2)_(α,β) - c² E~^(2)_(cα,cβ)`
of weight two and level `Γ(N)`, at the torsion index `(α, β) = (a₀ / N, a₁ / N)`: the smoothing
`c² E^(2)_(α,β) - c^k E^(2)_(cα,cβ)` at `k = 2`, with the holomorphic `E~^(2)` in place of the
non-holomorphic `E^(2)`. The two agree, since the terms `E^(2)_(0,0)` cancel. -/
def smoothedKatoEisensteinE2 (c : ℕ) (a : Fin 2 → ZMod N) : ModularForm Γ(N) 2 :=
  rationalSmoothing c (katoEisensteinE2 a) ((c : ℂ) ^ 2 • katoEisensteinE2 (c • a))

/-- `c-E~^(2)_(α,β) = c² E~^(2)_(α,β) - c² E~^(2)_(cα,cβ)`. -/
theorem smoothedKatoEisensteinE2_eq (c : ℕ) (a : Fin 2 → ZMod N) :
    smoothedKatoEisensteinE2 c a =
      (c : ℂ) ^ 2 • katoEisensteinE2 a - (c : ℂ) ^ 2 • katoEisensteinE2 (c • a) := by
  rw [smoothedKatoEisensteinE2, rationalSmoothing_eq_smul_sub, Rat.cast_natCast]

/-- At an index fixed by multiplication by `c`, `c-E~^(2)_(α,β) = 0`: the factor `c² - c^k`
vanishes at `k = 2`. -/
theorem smoothedKatoEisensteinE2_eq_zero_of_smul_eq {c : ℕ} {a : Fin 2 → ZMod N}
    (h : c • a = a) :
    smoothedKatoEisensteinE2 c a = 0 := by
  rw [smoothedKatoEisensteinE2_eq, h, sub_self]

/-- **The group action on `c-E~^(2)`.** For `γ ∈ SL(2, ℤ)`,
`c-E~^(2)_a ∣[2] γ = c-E~^(2)_(a γ)`. -/
theorem coe_smoothedKatoEisensteinE2_slash (c : ℕ) (a : Fin 2 → ZMod N) (γ : SL(2, ℤ)) :
    ⇑(smoothedKatoEisensteinE2 c a) ∣[(2 : ℤ)] γ =
      ⇑(smoothedKatoEisensteinE2 c
        (a ᵥ* ((γ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)))) := by
  simp only [smoothedKatoEisensteinE2_eq, FunLike.coe_sub, FunLike.coe_smul, SlashAction.sub_slash,
    SL_smul_slash, coe_katoEisensteinE2_slash, smul_vecMul]

/-- **Kato's smoothed Eisenstein series** `c-F^(2)_(α,β) = c² F^(2)_(α,β) - F^(2)_(cα,cβ)` of
weight two and level `Γ(N)`, at the torsion index `(α, β) = (a₀ / N, a₁ / N)`: the rational
smoothing of `F^(2)_(a/N)` and `F^(2)_(c a/N)`, the factor `c^(2-k)` being `1` at `k = 2`. -/
def smoothedKatoEisensteinF2 (c : ℕ) (a : Fin 2 → ZMod N) : ModularForm Γ(N) 2 :=
  rationalSmoothing c (katoEisensteinF2 a) (katoEisensteinF2 (c • a))

/-- `c-F^(2)_(α,β) = c² F^(2)_(α,β) - F^(2)_(cα,cβ)`. -/
theorem smoothedKatoEisensteinF2_eq (c : ℕ) (a : Fin 2 → ZMod N) :
    smoothedKatoEisensteinF2 c a = (c : ℂ) ^ 2 • katoEisensteinF2 a - katoEisensteinF2 (c • a) := by
  rw [smoothedKatoEisensteinF2, rationalSmoothing_eq_smul_sub, Rat.cast_natCast]

/-- At an index fixed by multiplication by `c`, `c-F^(2)_(α,β) = (c² - 1) F^(2)_(α,β)`: `24 F^(2)`
at `c = 5` and `48 F^(2)` at `c = 7`, the factors of the smoothed Siegel units. -/
theorem smoothedKatoEisensteinF2_eq_sub_smul_of_smul_eq {c : ℕ} {a : Fin 2 → ZMod N}
    (h : c • a = a) :
    smoothedKatoEisensteinF2 c a = ((c : ℂ) ^ 2 - 1) • katoEisensteinF2 a := by
  rw [smoothedKatoEisensteinF2_eq, h, sub_smul, one_smul]

/-- **The group action on `c-F^(2)`.** For `γ ∈ SL(2, ℤ)`, `c-F^(2)_a ∣[2] γ = c-F^(2)_(a γ)`. -/
theorem coe_smoothedKatoEisensteinF2_slash (c : ℕ) (a : Fin 2 → ZMod N) (γ : SL(2, ℤ)) :
    ⇑(smoothedKatoEisensteinF2 c a) ∣[(2 : ℤ)] γ =
      ⇑(smoothedKatoEisensteinF2 c
        (a ᵥ* ((γ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)))) := by
  simp only [smoothedKatoEisensteinF2_eq, FunLike.coe_sub, FunLike.coe_smul, SlashAction.sub_slash,
    SL_smul_slash, coe_katoEisensteinF2_slash, smul_vecMul]

/-- **The constant term of `c-F^(2)`.** For `c a ≠ 0`, the constant coefficient of `c-F^(2)_(a/N)`
in `q_N = e^{2πiτ/N}` is `-(c² B₂(α) - B₂(⟨c α⟩)) / 2`, where `α = a₀ / N` with `0 ≤ a₀ < N`,
`⟨c α⟩` is the fractional part of `c α` and `B₂(x) = x² - x + 1/6`. -/
theorem qExpansion_smoothedKatoEisensteinF2_coeff_zero {c : ℕ} {a : Fin 2 → ZMod N}
    (hca : c • a ≠ 0) :
    (qExpansion N (smoothedKatoEisensteinF2 c a)).coeff 0 =
      -((c : ℂ) ^ 2 * bernoulliFun 2 ((a 0).val / N) - bernoulliFun 2 ((c • a 0).val / N)) / 2 := by
  have ha : a ≠ 0 := by
    rintro rfl
    exact hca (smul_zero c)
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hP : (N : ℝ) ∈ (Gamma N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  rw [smoothedKatoEisensteinF2_eq, FunLike.coe_sub, ModularForm.qExpansion_sub hN hP,
    FunLike.coe_smul, ModularForm.qExpansion_smul hN hP, map_sub, PowerSeries.coeff_smul,
    smul_eq_mul, qExpansion_katoEisensteinF2_coeff_zero ha,
    qExpansion_katoEisensteinF2_coeff_zero hca, Pi.smul_apply]
  ring

end TauCeti.EisensteinSeries
