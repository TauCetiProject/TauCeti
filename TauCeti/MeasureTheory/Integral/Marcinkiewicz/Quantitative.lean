/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Marcinkiewicz.Superlevel
public import TauCeti.MeasureTheory.Integral.Marcinkiewicz.TruncationMoments

/-!
# Marcinkiewicz interpolation with explicit constants

Let `T` act on `Lˢ(μ; E) + Lʳ(μ; E)` for a real or complex normed space `E`, with values in
`[0, ∞]`-valued functions on `β` (typically `T g = ‖S g(·)‖` for an operator `S` into `Y`-valued
functions). Suppose that `T` is subadditive almost everywhere on that sum, of weak type `(s, s)`
with constant `A₀` and either of weak type `(r, r)` with constant `A₁` or bounded on `L^∞` with
constant `B`:

`c ^ s ν {T g > c} ≤ A₀ ∫ ‖g‖ ^ s dμ`, `c ^ r ν {T g > c} ≤ A₁ ∫ ‖g‖ ^ r dμ`,
`T g ≤ B ‖g‖_∞` a.e.

Then for `0 < s < p < r` the operator is bounded on `Lᵖ` and on weak `Lᵖ`, on an arbitrary pair
of measure spaces, with explicit constants built from

`a(s, p) = Γ(s + 1) Γ(p - s) / Γ(p)` and `b(r, p) = r / (r - p)`.

At each height `t > 0` the input is split by the radial retraction `R_λ` at the radius
`λ = c t` into `f - R_λ f ∈ Lˢ` and `R_λ f ∈ Lʳ`. A weak `Lᵖ` input lies in the domain of `T`
because of this splitting (`TauCeti.MemLorentz.memLp_sub_radialRetraction`,
`TauCeti.MemLorentz.memLp_radialRetraction`). Subadditivity and the two endpoint bounds bound the
superlevel set `{T f > t}` by the moments of the two parts, and those moments were computed in
`TauCeti.MeasureTheory.Integral.Marcinkiewicz.TruncationMoments`. For any splitting weights
`d, e > 0` with `d + e ≤ 1` and any scale `c > 0`:

* `∫ (T f) ^ p dν ≤ K ∫ ‖f‖ ^ p dμ` for `f ∈ Lᵖ`, where
  `K = a(s, p) c ^ (s - p) d ^ (-s) A₀ + b(r, p) c ^ (r - p) e ^ (-r) A₁`;
* `‖T f‖_{p, ∞} ^ p ≤ K ‖f‖_{p, ∞} ^ p` for `f ∈ L^{p, ∞}`.

With `1 / p = (1 - θ) / s + θ / r`, the weights `d = 1 - θ`, `e = θ` give the coefficient
`a(s, p) (A₀ / (1 - θ) ^ s) c ^ (s - p) + b(r, p) (A₁ / θ ^ r) c ^ (r - p)`, to be minimized
over `c`.
When the second endpoint is the `L^∞` bound, the scale `c = e / B` makes the image of `R_{c t} f`
stay below `e t`, so only the first moment contributes, and the constant becomes
`a(s, p) (B / e) ^ (p - s) d ^ (-s) A₀`, also when `B = 0`. For `s = 1` and `θ = 1 - 1 / p` its
`p`-th root is `p' A₀ ^ (1 / p) B ^ (1 / p')`.

Compared with the hard truncation `f 1_{‖f‖ > c t}` used in
`TauCeti.MeasureTheory.Integral.Marcinkiewicz.General`, the radial retraction gives the smaller
first coefficient `a(s, p)` in place of `p / (p - s)`.

## Main statements

* `TauCeti.meas_ofReal_lt_le_add_lintegral_radialRetraction`: the superlevel-set estimate between
  two finite exponents.
* `TauCeti.lintegral_rpow_le_of_rpow_mul_meas_lt_le_of_memLp`: the strong `Lᵖ` bound.
* `TauCeti.rpow_mul_meas_lt_le_of_rpow_mul_meas_lt_le_of_memLp`,
  `TauCeti.eLorentzNorm_top_rpow_le_of_rpow_mul_meas_lt_le_of_memLp`: the weak `Lᵖ` bound.
* `TauCeti.meas_ofReal_lt_le_lintegral_sub_radialRetraction`,
  `TauCeti.lintegral_rpow_le_of_le_eLpNormEssSup_of_memLp`,
  `TauCeti.lintegral_rpow_le_div_rpow_of_le_eLpNormEssSup_of_memLp`,
  `TauCeti.eLorentzNorm_top_rpow_le_of_le_eLpNormEssSup_of_memLp`: the same with an `L^∞`
  endpoint.

## References

* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, *Analysis in Banach Spaces*, Vol. I,
  Springer, 2016, Theorems 2.2.3–2.2.5.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., GTM 249, Springer, 2014, §1.3.
-/

public section

namespace TauCeti

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-! ### Elementary identities for the powers of the height -/

/-- `(d t) ^ (-s) t ^ (p - 1) = d ^ (-s) t ^ (p - s - 1)` in `ℝ≥0∞`. -/
private theorem ofReal_mul_rpow_neg_mul_ofReal_rpow_sub_one {d t : ℝ} (hd : 0 < d) (ht : 0 < t)
    (s p : ℝ) :
    ENNReal.ofReal ((d * t) ^ (-s)) * ENNReal.ofReal (t ^ (p - 1)) =
      ENNReal.ofReal (d ^ (-s)) * ENNReal.ofReal (t ^ (p - s - 1)) := by
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    Real.mul_rpow hd.le ht.le, mul_assoc, ← Real.rpow_add ht, show -s + (p - 1) = p - s - 1 by ring]

/-- `t ^ p (d t) ^ (-s) a (c t) ^ (s - p) = a c ^ (s - p) d ^ (-s)` in `ℝ≥0∞`: at the scale
`λ = c t` the powers of the height `t` cancel in the weak-type bound. -/
private theorem ofReal_rpow_mul_ofReal_mul_rpow_neg_mul_ofReal_mul_rpow {a c d t : ℝ}
    (ha : 0 ≤ a) (hc : 0 < c) (hd : 0 < d) (ht : 0 < t) (s p : ℝ) :
    ENNReal.ofReal (t ^ p) * ENNReal.ofReal ((d * t) ^ (-s)) *
        ENNReal.ofReal (a * (c * t) ^ (s - p)) =
      ENNReal.ofReal (a * c ^ (s - p)) * ENNReal.ofReal (d ^ (-s)) := by
  have hpow : t ^ p * t ^ (-s) * t ^ (s - p) = 1 := by
    rw [← Real.rpow_add ht, ← Real.rpow_add ht, show p + -s + (s - p) = 0 by ring,
      Real.rpow_zero]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow hd.le ht.le, Real.mul_rpow hc.le ht.le]
  congr 1
  calc t ^ p * (d ^ (-s) * t ^ (-s)) * (a * (c ^ (s - p) * t ^ (s - p)))
      = a * c ^ (s - p) * d ^ (-s) * (t ^ p * t ^ (-s) * t ^ (s - p)) := by ring
    _ = a * c ^ (s - p) * d ^ (-s) := by rw [hpow, mul_one]

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  [SeminormedAddCommGroup E] [NormedSpace ℝ E] {T : (α → E) → β → ℝ≥0∞} {f : α → E}
  {s p r c d e t l : ℝ} {A₀ A₁ : ℝ≥0∞}

/-- The moment `∫ (g - c t) ^ s dμ` of the part above the height `c t` is antitone, hence
measurable, in `t`. -/
private theorem measurable_lintegral_tsub_rpow_comp_mul (g : α → ℝ≥0∞) (hs : 0 ≤ s)
    (hc : 0 ≤ c) : Measurable fun t => ∫⁻ x, (g x - ENNReal.ofReal (c * t)) ^ s ∂μ :=
  (Antitone.comp_monotone (g := fun l => ∫⁻ x, (g x - ENNReal.ofReal l) ^ s ∂μ)
    (fun _ _ h => lintegral_mono fun _ =>
      ENNReal.rpow_le_rpow (tsub_le_tsub_left (ENNReal.ofReal_le_ofReal h) _) hs)
    (monotone_id.const_mul hc)).measurable

/-- The moment `∫ min(g, c t) ^ r dμ` of the part below the height `c t` is monotone, hence
measurable, in `t`. -/
private theorem measurable_lintegral_min_rpow_comp_mul (g : α → ℝ≥0∞) (hr : 0 ≤ r)
    (hc : 0 ≤ c) : Measurable fun t => ∫⁻ x, min (g x) (ENNReal.ofReal (c * t)) ^ r ∂μ :=
  (Monotone.comp (g := fun l => ∫⁻ x, min (g x) (ENNReal.ofReal l) ^ r ∂μ)
    (fun _ _ h => lintegral_mono fun _ =>
      ENNReal.rpow_le_rpow (min_le_min_left _ (ENNReal.ofReal_le_ofReal h)) hr)
    (monotone_id.const_mul hc)).measurable

/-- The layer cake identity for the part above the height `c t`, after rescaling the height:
`p ∫₀^∞ t ^ (p - s - 1) ∫ (g - c t)₊ ^ s dμ dt = a(s, p) c ^ (s - p) ∫ g ^ p dμ` with
`a(s, p) = Γ(s + 1) Γ(p - s) / Γ(p)`. -/
private theorem ofReal_mul_setLIntegral_lintegral_tsub_rpow_comp_mul {g : α → ℝ≥0∞}
    (hg : AEMeasurable g μ) (hs : 0 < s) (hsp : s < p) (hc : 0 < c) :
    ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
        (∫⁻ x, (g x - ENNReal.ofReal (c * t)) ^ s ∂μ) * ENNReal.ofReal (t ^ (p - s - 1)) =
      ENNReal.ofReal (Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p * c ^ (s - p)) *
        ∫⁻ x, g x ^ p ∂μ := by
  have hp : 0 < p := hs.trans hsp
  have h := setLIntegral_comp_mul_left_mul_rpow (S := Ioi 0)
    (fun l => ∫⁻ x, (g x - ENNReal.ofReal l) ^ s ∂μ) hc measurableSet_Ioi
    (fun t => by simp only [mem_Ioi, mul_pos_iff_of_pos_left hc]) Ioi_subset_Ici_self (p - s - 1)
  beta_reduce at h
  rw [h, show -(p - s - 1 + 1) = s - p by ring, mul_left_comm,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ENNReal.ofReal_mul (gamma_add_one_mul_gamma_sub_div_gamma_pos hs hsp).le, mul_right_comm,
    ← lintegral_ofReal_mul_lintegral_tsub_rpow hs hsp hg, mul_comm]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [ENNReal.ofReal_mul hp.le]
  ring

/-- The layer cake identity for the part below the height `c t`, after rescaling the height:
`p ∫₀^∞ t ^ (p - r - 1) ∫ min(g, c t) ^ r dμ dt = r / (r - p) c ^ (r - p) ∫ g ^ p dμ`. -/
private theorem ofReal_mul_setLIntegral_lintegral_min_rpow_comp_mul {g : α → ℝ≥0∞}
    (hg : AEMeasurable g μ) (hp : 0 < p) (hpr : p < r) (hc : 0 < c) :
    ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
        (∫⁻ x, min (g x) (ENNReal.ofReal (c * t)) ^ r ∂μ) * ENNReal.ofReal (t ^ (p - r - 1)) =
      ENNReal.ofReal (r / (r - p) * c ^ (r - p)) * ∫⁻ x, g x ^ p ∂μ := by
  have h := setLIntegral_comp_mul_left_mul_rpow (S := Ioi 0)
    (fun l => ∫⁻ x, min (g x) (ENNReal.ofReal l) ^ r ∂μ) hc measurableSet_Ioi
    (fun t => by simp only [mem_Ioi, mul_pos_iff_of_pos_left hc]) Ioi_subset_Ici_self (p - r - 1)
  beta_reduce at h
  rw [h, show -(p - r - 1 + 1) = r - p by ring, mul_left_comm,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ENNReal.ofReal_mul (div_pos (hp.trans hpr) (sub_pos.2 hpr)).le, mul_right_comm,
    ← lintegral_ofReal_mul_lintegral_min_rpow hp hpr hg, mul_comm]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [ENNReal.ofReal_mul hp.le]
  ring

/-! ### Two finite exponents -/

section Finite

variable
    (hadd : ∀ g h : α → E, MemLp g (ENNReal.ofReal s) μ → MemLp h (ENNReal.ofReal r) μ →
      T (g + h) ≤ᵐ[ν] T g + T h)
    (hweak₀ : ∀ g : α → E, MemLp g (ENNReal.ofReal s) μ → ∀ c : ℝ≥0∞,
      c ^ s * ν {y | c < T g y} ≤ A₀ * ∫⁻ x, ‖g x‖ₑ ^ s ∂μ)
    (hweak₁ : ∀ g : α → E, MemLp g (ENNReal.ofReal r) μ → ∀ c : ℝ≥0∞,
      c ^ r * ν {y | c < T g y} ≤ A₁ * ∫⁻ x, ‖g x‖ₑ ^ r ∂μ)
include hadd hweak₀ hweak₁

/-- **The superlevel-set estimate between two finite exponents.** Let `T` be subadditive on
`Lˢ + Lʳ`, of weak type `(s, s)` with constant `A₀` and of weak type `(r, r)` with constant `A₁`.
If the radial retraction splits `f` into `f - R_l f ∈ Lˢ` and `R_l f ∈ Lʳ`, then for `t > 0` and
splitting weights `d, e > 0` with `d + e ≤ 1`

`ν {T f > t} ≤ A₀ (d t) ^ (-s) ∫ ‖f - R_l f‖ ^ s dμ + A₁ (e t) ^ (-r) ∫ ‖R_l f‖ ^ r dμ`. -/
theorem meas_ofReal_lt_le_add_lintegral_radialRetraction (ht : 0 < t) (hd : 0 < d) (he : 0 < e)
    (hde : d + e ≤ 1) (hf₀ : MemLp (fun x => f x - radialRetraction l (f x)) (ENNReal.ofReal s) μ)
    (hf₁ : MemLp (fun x => radialRetraction l (f x)) (ENNReal.ofReal r) μ) :
    ν {y | ENNReal.ofReal t < T f y} ≤
      A₀ * ENNReal.ofReal ((d * t) ^ (-s)) * ∫⁻ x, ‖f x - radialRetraction l (f x)‖ₑ ^ s ∂μ +
        A₁ * ENNReal.ofReal ((e * t) ^ (-r)) * ∫⁻ x, ‖radialRetraction l (f x)‖ₑ ^ r ∂μ := by
  have hsplit : (fun x => f x - radialRetraction l (f x)) + (fun x => radialRetraction l (f x)) =
      f := funext fun x => sub_add_cancel _ _
  have hTf := hadd _ _ hf₀ hf₁
  rw [hsplit] at hTf
  refine (measure_mono_ae (setOf_ofReal_lt_ae_le_union ht.le hd.le he.le hde hTf)).trans
    ((measure_union_le _ _).trans (add_le_add ?_ ?_))
  · exact (meas_ofReal_lt_le_of_weak (mul_pos hd ht) (hweak₀ _ hf₀ _)).trans_eq (by ring)
  · exact (meas_ofReal_lt_le_of_weak (mul_pos he ht) (hweak₁ _ hf₁ _)).trans_eq (by ring)

/-- The superlevel-set estimate at the radius `c t`, weighted by `t ^ (p - 1)` and written with
the scalar truncations of `‖f‖`, ready for the layer cake formula. -/
private theorem meas_ofReal_lt_mul_ofReal_rpow_le_add (hf : MemLorentz f (ENNReal.ofReal p) ∞ μ)
    (hs : 0 < s) (hsp : s < p) (hpr : p < r) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hde : d + e ≤ 1) (ht : 0 < t) :
    ν {y | ENNReal.ofReal t < T f y} * ENNReal.ofReal (t ^ (p - 1)) ≤
      A₀ * ENNReal.ofReal (d ^ (-s)) * ((∫⁻ x, (‖f x‖ₑ - ENNReal.ofReal (c * t)) ^ s ∂μ) *
          ENNReal.ofReal (t ^ (p - s - 1))) +
        A₁ * ENNReal.ofReal (e ^ (-r)) * ((∫⁻ x, min ‖f x‖ₑ (ENNReal.ofReal (c * t)) ^ r ∂μ) *
          ENNReal.ofReal (t ^ (p - r - 1))) := by
  have hct : 0 < c * t := mul_pos hc ht
  have h := meas_ofReal_lt_le_add_lintegral_radialRetraction hadd hweak₀ hweak₁ ht hd he hde
    (hf.memLp_sub_radialRetraction hs hsp hct)
    (hf.memLp_radialRetraction (hs.trans hsp) hpr hct.le)
  simp_rw [enorm_sub_radialRetraction hct.le, enorm_radialRetraction hct.le] at h
  generalize ∫⁻ x, (‖f x‖ₑ - ENNReal.ofReal (c * t)) ^ s ∂μ = M₀ at h ⊢
  generalize ∫⁻ x, min ‖f x‖ₑ (ENNReal.ofReal (c * t)) ^ r ∂μ = M₁ at h ⊢
  calc ν {y | ENNReal.ofReal t < T f y} * ENNReal.ofReal (t ^ (p - 1))
      ≤ (A₀ * ENNReal.ofReal ((d * t) ^ (-s)) * M₀ +
          A₁ * ENNReal.ofReal ((e * t) ^ (-r)) * M₁) * ENNReal.ofReal (t ^ (p - 1)) :=
        mul_le_mul_left h _
    _ = A₀ * (ENNReal.ofReal ((d * t) ^ (-s)) * ENNReal.ofReal (t ^ (p - 1))) * M₀ +
          A₁ * (ENNReal.ofReal ((e * t) ^ (-r)) * ENNReal.ofReal (t ^ (p - 1))) * M₁ := by
        ring
    _ = _ := by
        rw [ofReal_mul_rpow_neg_mul_ofReal_rpow_sub_one hd ht,
          ofReal_mul_rpow_neg_mul_ofReal_rpow_sub_one he ht]
        ring

/-- **Marcinkiewicz interpolation with explicit constant, strong form.** Let `T` be subadditive
on `Lˢ + Lʳ`, of weak type `(s, s)` with constant `A₀` and of weak type `(r, r)` with constant
`A₁`, where `0 < s < p < r`. Then for every `f ∈ Lᵖ`, every scale `c > 0` and all splitting
weights `d, e > 0` with `d + e ≤ 1`

`∫ (T f) ^ p dν ≤ (a(s, p) c ^ (s - p) d ^ (-s) A₀ + r / (r - p) c ^ (r - p) e ^ (-r) A₁)
  ∫ ‖f‖ ^ p dμ`

with `a(s, p) = Γ(s + 1) Γ(p - s) / Γ(p)`. With `1 / p = (1 - θ) / s + θ / r`, the weights
`d = 1 - θ`, `e = θ` give the constant `a(s, p) (A₀ / (1 - θ) ^ s) c ^ (s - p) +
r / (r - p) (A₁ / θ ^ r) c ^ (r - p)`. -/
theorem lintegral_rpow_le_of_rpow_mul_meas_lt_le_of_memLp (hf : MemLp f (ENNReal.ofReal p) μ)
    (hs : 0 < s) (hsp : s < p) (hpr : p < r) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hde : d + e ≤ 1) :
    ∫⁻ y, T f y ^ p ∂ν ≤
      (ENNReal.ofReal (Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p * c ^ (s - p)) *
          (A₀ * ENNReal.ofReal (d ^ (-s))) +
        ENNReal.ofReal (r / (r - p) * c ^ (r - p)) * (A₁ * ENNReal.ofReal (e ^ (-r)))) *
        ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  have hp : 0 < p := hs.trans hsp
  have hr : 0 < r := hp.trans hpr
  have hfL : MemLorentz f (ENNReal.ofReal p) ∞ μ :=
    (memLorentz_self.2 hf).mono_exponent (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
      (ENNReal.ofReal_pos.2 hp).ne' le_top
  have hm₀ : Measurable fun t => (∫⁻ x, (‖f x‖ₑ - ENNReal.ofReal (c * t)) ^ s ∂μ) *
      ENNReal.ofReal (t ^ (p - s - 1)) :=
    (measurable_lintegral_tsub_rpow_comp_mul _ hs.le hc.le).mul (by fun_prop)
  have hm₁ : Measurable fun t => (∫⁻ x, min ‖f x‖ₑ (ENNReal.ofReal (c * t)) ^ r ∂μ) *
      ENNReal.ofReal (t ^ (p - r - 1)) :=
    (measurable_lintegral_min_rpow_comp_mul _ hr.le hc.le).mul (by fun_prop)
  calc ∫⁻ y, T f y ^ p ∂ν
      ≤ ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
          ν {y | ENNReal.ofReal t < T f y} * ENNReal.ofReal (t ^ (p - 1)) :=
        ν.lintegral_rpow_le_lintegral_meas_ofReal_lt_mul hp
    _ ≤ ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
          (A₀ * ENNReal.ofReal (d ^ (-s)) * ((∫⁻ x, (‖f x‖ₑ - ENNReal.ofReal (c * t)) ^ s ∂μ) *
              ENNReal.ofReal (t ^ (p - s - 1))) +
            A₁ * ENNReal.ofReal (e ^ (-r)) * ((∫⁻ x, min ‖f x‖ₑ (ENNReal.ofReal (c * t)) ^ r ∂μ) *
              ENNReal.ofReal (t ^ (p - r - 1)))) := by
        gcongr ENNReal.ofReal p * ?_
        exact setLIntegral_mono' measurableSet_Ioi fun t ht =>
          meas_ofReal_lt_mul_ofReal_rpow_le_add hadd hweak₀ hweak₁ hfL hs hsp hpr hc hd he hde ht
    _ = A₀ * ENNReal.ofReal (d ^ (-s)) * (ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
            (∫⁻ x, (‖f x‖ₑ - ENNReal.ofReal (c * t)) ^ s ∂μ) * ENNReal.ofReal (t ^ (p - s - 1))) +
          A₁ * ENNReal.ofReal (e ^ (-r)) * (ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
            (∫⁻ x, min ‖f x‖ₑ (ENNReal.ofReal (c * t)) ^ r ∂μ) *
              ENNReal.ofReal (t ^ (p - r - 1))) := by
        rw [lintegral_add_left (hm₀.const_mul _), lintegral_const_mul _ hm₀,
          lintegral_const_mul _ hm₁]
        ring
    _ = _ := by
        rw [ofReal_mul_setLIntegral_lintegral_tsub_rpow_comp_mul hf.aestronglyMeasurable.eNorm hs
            hsp hc,
          ofReal_mul_setLIntegral_lintegral_min_rpow_comp_mul hf.aestronglyMeasurable.eNorm hp hpr
            hc]
        ring

/-- **Marcinkiewicz interpolation with explicit constant, distributional weak form.** Under the
hypotheses of `TauCeti.lintegral_rpow_le_of_rpow_mul_meas_lt_le_of_memLp`, for every
`f ∈ L^{p, ∞}` and every height `t > 0`

`t ^ p ν {T f > t} ≤ (a(s, p) c ^ (s - p) d ^ (-s) A₀ + r / (r - p) c ^ (r - p) e ^ (-r) A₁)
  ‖f‖_{p, ∞} ^ p`.

No measurability of `T f` is needed. -/
theorem rpow_mul_meas_lt_le_of_rpow_mul_meas_lt_le_of_memLp
    (hf : MemLorentz f (ENNReal.ofReal p) ∞ μ) (hs : 0 < s) (hsp : s < p) (hpr : p < r)
    (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hde : d + e ≤ 1) (ht : 0 < t) :
    ENNReal.ofReal t ^ p * ν {y | ENNReal.ofReal t < T f y} ≤
      (ENNReal.ofReal (Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p * c ^ (s - p)) *
          (A₀ * ENNReal.ofReal (d ^ (-s))) +
        ENNReal.ofReal (r / (r - p) * c ^ (r - p)) * (A₁ * ENNReal.ofReal (e ^ (-r)))) *
        eLorentzNorm f (ENNReal.ofReal p) ∞ μ ^ p := by
  have hp : 0 < p := hs.trans hsp
  have hct : 0 < c * t := mul_pos hc ht
  set W := eLorentzNorm f (ENNReal.ofReal p) ∞ μ ^ p
  have h := meas_ofReal_lt_le_add_lintegral_radialRetraction hadd hweak₀ hweak₁ ht hd he hde
    (hf.memLp_sub_radialRetraction hs hsp hct) (hf.memLp_radialRetraction hp hpr hct.le)
  calc ENNReal.ofReal t ^ p * ν {y | ENNReal.ofReal t < T f y}
      ≤ ENNReal.ofReal (t ^ p) *
          (A₀ * ENNReal.ofReal ((d * t) ^ (-s)) *
              (ENNReal.ofReal (Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p *
                (c * t) ^ (s - p)) * W) +
            A₁ * ENNReal.ofReal ((e * t) ^ (-r)) *
              (ENNReal.ofReal (r / (r - p) * (c * t) ^ (r - p)) * W)) := by
        rw [ENNReal.ofReal_rpow_of_pos ht]
        gcongr ENNReal.ofReal (t ^ p) * ?_
        exact h.trans (add_le_add
          (mul_le_mul_right (lintegral_enorm_sub_radialRetraction_rpow_le hs hsp hct f) _)
          (mul_le_mul_right (lintegral_enorm_radialRetraction_rpow_le hp hpr hct.le f) _))
    _ = A₀ * (ENNReal.ofReal (t ^ p) * ENNReal.ofReal ((d * t) ^ (-s)) *
            ENNReal.ofReal (Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p *
              (c * t) ^ (s - p))) * W +
          A₁ * (ENNReal.ofReal (t ^ p) * ENNReal.ofReal ((e * t) ^ (-r)) *
            ENNReal.ofReal (r / (r - p) * (c * t) ^ (r - p))) * W := by ring
    _ = _ := by
        rw [ofReal_rpow_mul_ofReal_mul_rpow_neg_mul_ofReal_mul_rpow
            (gamma_add_one_mul_gamma_sub_div_gamma_pos hs hsp).le hc hd ht,
          ofReal_rpow_mul_ofReal_mul_rpow_neg_mul_ofReal_mul_rpow
            (div_pos (hp.trans hpr) (sub_pos.2 hpr)).le hc he ht]
        ring

/-- **Marcinkiewicz interpolation with explicit constant, weak form.** Under the hypotheses of
`TauCeti.lintegral_rpow_le_of_rpow_mul_meas_lt_le_of_memLp`, for every `f ∈ L^{p, ∞}` with
a.e. measurable image `T f`

`‖T f‖_{p, ∞} ^ p ≤ (a(s, p) c ^ (s - p) d ^ (-s) A₀ + r / (r - p) c ^ (r - p) e ^ (-r) A₁)
  ‖f‖_{p, ∞} ^ p`,

with the same constant as the strong bound. -/
theorem eLorentzNorm_top_rpow_le_of_rpow_mul_meas_lt_le_of_memLp
    (hf : MemLorentz f (ENNReal.ofReal p) ∞ μ) (hTf : AEMeasurable (T f) ν) (hs : 0 < s)
    (hsp : s < p) (hpr : p < r) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hde : d + e ≤ 1) :
    eLorentzNorm (T f) (ENNReal.ofReal p) ∞ ν ^ p ≤
      (ENNReal.ofReal (Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p * c ^ (s - p)) *
          (A₀ * ENNReal.ofReal (d ^ (-s))) +
        ENNReal.ofReal (r / (r - p) * c ^ (r - p)) * (A₁ * ENNReal.ofReal (e ^ (-r)))) *
        eLorentzNorm f (ENNReal.ofReal p) ∞ μ ^ p :=
  eLorentzNorm_top_rpow_le_of_rpow_mul_measure_le (hs.trans hsp) hTf.aestronglyMeasurable
    fun t ht => by
      simpa only [eNorm_eq_self] using rpow_mul_meas_lt_le_of_rpow_mul_meas_lt_le_of_memLp
        hadd hweak₀ hweak₁ hf hs hsp hpr hc hd he hde ht

end Finite

/-! ### An `L^∞` endpoint -/

section Infinite

variable {B : ℝ}
    (hadd : ∀ g h : α → E, MemLp g (ENNReal.ofReal s) μ → MemLp h ∞ μ →
      T (g + h) ≤ᵐ[ν] T g + T h)
    (hweak₀ : ∀ g : α → E, MemLp g (ENNReal.ofReal s) μ → ∀ c : ℝ≥0∞,
      c ^ s * ν {y | c < T g y} ≤ A₀ * ∫⁻ x, ‖g x‖ₑ ^ s ∂μ)
    (hinfty : ∀ g : α → E, MemLp g ∞ μ → T g ≤ᵐ[ν] fun _ => ENNReal.ofReal B * eLpNormEssSup g μ)
include hadd hweak₀ hinfty

/-- **The superlevel-set estimate with an `L^∞` endpoint.** Let `T` be subadditive on
`Lˢ + L^∞`, of weak type `(s, s)` with constant `A₀` and bounded on `L^∞` with constant `B`.
If `f - R_l f ∈ Lˢ` and the radius obeys `B l ≤ e t`, then the image of `R_l f` stays below `e t`,
and for splitting weights `d, e > 0` with `d + e ≤ 1`

`ν {T f > t} ≤ A₀ (d t) ^ (-s) ∫ ‖f - R_l f‖ ^ s dμ`. -/
theorem meas_ofReal_lt_le_lintegral_sub_radialRetraction (hf : AEStronglyMeasurable f μ)
    (ht : 0 < t) (hl : 0 ≤ l) (hd : 0 < d) (he : 0 < e) (hde : d + e ≤ 1) (hBl : B * l ≤ e * t)
    (hf₀ : MemLp (fun x => f x - radialRetraction l (f x)) (ENNReal.ofReal s) μ) :
    ν {y | ENNReal.ofReal t < T f y} ≤
      A₀ * ENNReal.ofReal ((d * t) ^ (-s)) * ∫⁻ x, ‖f x - radialRetraction l (f x)‖ₑ ^ s ∂μ := by
  have hess : eLpNormEssSup (fun x => radialRetraction l (f x)) μ ≤ ENNReal.ofReal l :=
    eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun x => by
      rw [enorm_radialRetraction hl]
      exact min_le_right _ _)
  have hf₁ : MemLp (fun x => radialRetraction l (f x)) ∞ μ := by
    rw [memLp_iff, eLpNorm_exponent_top
      ((lipschitzWith_radialRetraction hl).continuous.comp_aestronglyMeasurable hf)]
    exact hess.trans_lt ENNReal.ofReal_lt_top
  have hsplit : (fun x => f x - radialRetraction l (f x)) + (fun x => radialRetraction l (f x)) =
      f := funext fun x => sub_add_cancel _ _
  have hTf := hadd _ _ hf₀ hf₁
  rw [hsplit] at hTf
  -- The image of the retracted part never exceeds `e t`.
  have hnull : ν {y | ENNReal.ofReal (e * t) < T (fun x => radialRetraction l (f x)) y} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hinfty _ hf₁] with y hy hlt
    refine not_lt.2 (hy.trans ?_) (mem_ofPred.1 hlt)
    calc ENNReal.ofReal B * eLpNormEssSup (fun x => radialRetraction l (f x)) μ
        ≤ ENNReal.ofReal B * ENNReal.ofReal l := by
          gcongr
      _ ≤ ENNReal.ofReal (e * t) := by
          rw [← ENNReal.ofReal_mul' hl]
          exact ENNReal.ofReal_le_ofReal hBl
  refine (measure_mono_ae (setOf_ofReal_lt_ae_le_union ht.le hd.le he.le hde hTf)).trans
    ((measure_union_le _ _).trans ?_)
  rw [hnull, add_zero]
  exact (meas_ofReal_lt_le_of_weak (mul_pos hd ht) (hweak₀ _ hf₀ _)).trans_eq (by ring)

/-- **Marcinkiewicz interpolation with an `L^∞` endpoint and explicit constant, strong form.**
Let `T` be subadditive on `Lˢ + L^∞`, of weak type `(s, s)` with constant `A₀` and bounded on
`L^∞` with constant `B`, where `0 < s < p`. Then for every `f ∈ Lᵖ`, every scale `c > 0`
with `B c ≤ e` and all splitting weights `d, e > 0` with `d + e ≤ 1`

`∫ (T f) ^ p dν ≤ a(s, p) c ^ (s - p) d ^ (-s) A₀ ∫ ‖f‖ ^ p dμ`

with `a(s, p) = Γ(s + 1) Γ(p - s) / Γ(p)`. -/
theorem lintegral_rpow_le_of_le_eLpNormEssSup_of_memLp (hf : MemLp f (ENNReal.ofReal p) μ)
    (hs : 0 < s) (hsp : s < p) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hde : d + e ≤ 1)
    (hBc : B * c ≤ e) :
    ∫⁻ y, T f y ^ p ∂ν ≤
      ENNReal.ofReal (Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p * c ^ (s - p)) *
        (A₀ * ENNReal.ofReal (d ^ (-s))) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  have hp : 0 < p := hs.trans hsp
  have hfL : MemLorentz f (ENNReal.ofReal p) ∞ μ :=
    (memLorentz_self.2 hf).mono_exponent (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
      (ENNReal.ofReal_pos.2 hp).ne' le_top
  -- The superlevel-set estimate at the radius `c t`, weighted by `t ^ (p - 1)`.
  have hlevel : ∀ t ∈ Ioi (0 : ℝ),
      ν {y | ENNReal.ofReal t < T f y} * ENNReal.ofReal (t ^ (p - 1)) ≤
        A₀ * ENNReal.ofReal (d ^ (-s)) * ((∫⁻ x, (‖f x‖ₑ - ENNReal.ofReal (c * t)) ^ s ∂μ) *
          ENNReal.ofReal (t ^ (p - s - 1))) := by
    intro t ht
    have ht : 0 < t := ht
    have hct : 0 < c * t := mul_pos hc ht
    have h := meas_ofReal_lt_le_lintegral_sub_radialRetraction hadd hweak₀ hinfty
      hf.aestronglyMeasurable ht hct.le hd he hde
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hBc ht.le)
      (hfL.memLp_sub_radialRetraction hs hsp hct)
    simp_rw [enorm_sub_radialRetraction hct.le] at h
    generalize ∫⁻ x, (‖f x‖ₑ - ENNReal.ofReal (c * t)) ^ s ∂μ = M₀ at h ⊢
    calc ν {y | ENNReal.ofReal t < T f y} * ENNReal.ofReal (t ^ (p - 1))
        ≤ A₀ * ENNReal.ofReal ((d * t) ^ (-s)) * M₀ * ENNReal.ofReal (t ^ (p - 1)) :=
          mul_le_mul_left h _
      _ = A₀ * (ENNReal.ofReal ((d * t) ^ (-s)) * ENNReal.ofReal (t ^ (p - 1))) * M₀ := by ring
      _ = _ := by
          rw [ofReal_mul_rpow_neg_mul_ofReal_rpow_sub_one hd ht]
          ring
  have hm₀ : Measurable fun t => (∫⁻ x, (‖f x‖ₑ - ENNReal.ofReal (c * t)) ^ s ∂μ) *
      ENNReal.ofReal (t ^ (p - s - 1)) :=
    (measurable_lintegral_tsub_rpow_comp_mul _ hs.le hc.le).mul (by fun_prop)
  calc ∫⁻ y, T f y ^ p ∂ν
      ≤ ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
          ν {y | ENNReal.ofReal t < T f y} * ENNReal.ofReal (t ^ (p - 1)) :=
        ν.lintegral_rpow_le_lintegral_meas_ofReal_lt_mul hp
    _ ≤ ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
          A₀ * ENNReal.ofReal (d ^ (-s)) * ((∫⁻ x, (‖f x‖ₑ - ENNReal.ofReal (c * t)) ^ s ∂μ) *
            ENNReal.ofReal (t ^ (p - s - 1))) := by
        gcongr ENNReal.ofReal p * ?_
        exact setLIntegral_mono' measurableSet_Ioi hlevel
    _ = _ := by
        rw [lintegral_const_mul _ hm₀, mul_left_comm,
          ofReal_mul_setLIntegral_lintegral_tsub_rpow_comp_mul hf.aestronglyMeasurable.eNorm hs
            hsp hc]
        ring

/-- **Marcinkiewicz interpolation with an `L^∞` endpoint, the optimal scale.** Let `T` be
subadditive on `Lˢ + L^∞`, of weak type `(s, s)` with finite constant `A₀` and bounded on `L^∞`
with constant `B ≥ 0`, where `0 < s < p`. Then for every `f ∈ Lᵖ` and all splitting weights
`d, e > 0` with `d + e ≤ 1`

`∫ (T f) ^ p dν ≤ a(s, p) (B / e) ^ (p - s) d ^ (-s) A₀ ∫ ‖f‖ ^ p dμ`

with `a(s, p) = Γ(s + 1) Γ(p - s) / Γ(p)`; in particular `T f = 0` a.e. when `B = 0`. The
finiteness of `A₀` matters only in that case. With `s = 1`, `d = 1 / p` and `e = 1 - 1 / p`, the
`p`-th root of the constant is `p' A₀ ^ (1 / p) B ^ (1 / p')`. -/
theorem lintegral_rpow_le_div_rpow_of_le_eLpNormEssSup_of_memLp
    (hf : MemLp f (ENNReal.ofReal p) μ) (hs : 0 < s) (hsp : s < p) (hB : 0 ≤ B) (hd : 0 < d)
    (he : 0 < e) (hde : d + e ≤ 1) (hA₀ : A₀ ≠ ∞) :
    ∫⁻ y, T f y ^ p ∂ν ≤
      ENNReal.ofReal (Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p * (B / e) ^ (p - s)) *
        (A₀ * ENNReal.ofReal (d ^ (-s))) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  rcases hB.eq_or_lt with rfl | hB
  · -- With `B = 0` every scale is admissible, and the constants `c ^ (s - p)` tend to zero.
    have hp : 0 < p := hs.trans hsp
    have hfin : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ ≠ ∞ := by
      have h := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (ENNReal.ofReal_pos.2 hp).ne'
        ENNReal.ofReal_ne_top hf
      rw [ENNReal.toReal_ofReal hp.le] at h
      exact h.ne
    set K := A₀ * ENNReal.ofReal (d ^ (-s)) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ
    have hK : K ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hA₀ ENNReal.ofReal_ne_top) hfin
    have hlim : Tendsto (fun c : ℝ => ENNReal.ofReal
        (Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p * c ^ (s - p)) * K) atTop
        (𝓝 (ENNReal.ofReal (Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p * 0) * K)) := by
      refine ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (Tendsto.const_mul _ ?_))
        (Or.inr hK)
      simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.2 hsp)
    have hle := ge_of_tendsto hlim ((eventually_gt_atTop 0).mono fun c hc =>
      (lintegral_rpow_le_of_le_eLpNormEssSup_of_memLp hadd hweak₀ hinfty hf hs hsp hc hd he hde
        (by rw [zero_mul]; exact he.le)).trans_eq (mul_assoc _ _ _))
    rw [mul_zero, ENNReal.ofReal_zero, zero_mul] at hle
    rw [zero_div, Real.zero_rpow (sub_pos.2 hsp).ne', mul_zero, ENNReal.ofReal_zero, zero_mul,
      zero_mul]
    exact hle
  · have hc : 0 < e / B := div_pos he hB
    have hpow : (e / B) ^ (s - p) = (B / e) ^ (p - s) := by
      rw [show p - s = -(s - p) by ring, Real.rpow_neg (div_pos hB he).le,
        ← Real.inv_rpow (div_pos hB he).le, inv_div]
    have h := lintegral_rpow_le_of_le_eLpNormEssSup_of_memLp hadd hweak₀ hinfty hf hs hsp hc hd he
      hde (by rw [mul_div_cancel₀ _ hB.ne'])
    rwa [hpow] at h

/-- **Marcinkiewicz interpolation with an `L^∞` endpoint and explicit constant, weak form.**
Under the hypotheses of `TauCeti.lintegral_rpow_le_of_le_eLpNormEssSup_of_memLp`, for every
`f ∈ L^{p, ∞}` with a.e. measurable image `T f`

`‖T f‖_{p, ∞} ^ p ≤ a(s, p) c ^ (s - p) d ^ (-s) A₀ ‖f‖_{p, ∞} ^ p`,

with the same constant as the strong bound. -/
theorem eLorentzNorm_top_rpow_le_of_le_eLpNormEssSup_of_memLp
    (hf : MemLorentz f (ENNReal.ofReal p) ∞ μ) (hTf : AEMeasurable (T f) ν) (hs : 0 < s)
    (hsp : s < p) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hde : d + e ≤ 1) (hBc : B * c ≤ e) :
    eLorentzNorm (T f) (ENNReal.ofReal p) ∞ ν ^ p ≤
      ENNReal.ofReal (Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p * c ^ (s - p)) *
        (A₀ * ENNReal.ofReal (d ^ (-s))) * eLorentzNorm f (ENNReal.ofReal p) ∞ μ ^ p := by
  refine eLorentzNorm_top_rpow_le_of_rpow_mul_measure_le (hs.trans hsp) hTf.aestronglyMeasurable
    fun t ht => ?_
  simp_rw [eNorm_eq_self]
  have hct : 0 < c * t := mul_pos hc ht
  have h := meas_ofReal_lt_le_lintegral_sub_radialRetraction hadd hweak₀ hinfty
    hf.aestronglyMeasurable ht hct.le hd he hde
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hBc ht.le)
    (hf.memLp_sub_radialRetraction hs hsp hct)
  calc ENNReal.ofReal t ^ p * ν {y | ENNReal.ofReal t < T f y}
      ≤ ENNReal.ofReal (t ^ p) * (A₀ * ENNReal.ofReal ((d * t) ^ (-s)) *
          (ENNReal.ofReal (Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p *
            (c * t) ^ (s - p)) * eLorentzNorm f (ENNReal.ofReal p) ∞ μ ^ p)) := by
        rw [ENNReal.ofReal_rpow_of_pos ht]
        gcongr ENNReal.ofReal (t ^ p) * ?_
        exact h.trans (mul_le_mul_right
          (lintegral_enorm_sub_radialRetraction_rpow_le hs hsp hct f) _)
    _ = A₀ * (ENNReal.ofReal (t ^ p) * ENNReal.ofReal ((d * t) ^ (-s)) *
          ENNReal.ofReal (Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p *
            (c * t) ^ (s - p))) * eLorentzNorm f (ENNReal.ofReal p) ∞ μ ^ p := by ring
    _ = _ := by
        rw [ofReal_rpow_mul_ofReal_mul_rpow_neg_mul_ofReal_mul_rpow
          (gamma_add_one_mul_gamma_sub_div_gamma_pos hs hsp).le hc hd ht]
        ring

end Infinite

end TauCeti
