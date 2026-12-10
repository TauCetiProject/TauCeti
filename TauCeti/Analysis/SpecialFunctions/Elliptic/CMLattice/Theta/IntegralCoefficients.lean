/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.TorsionNorm
import TauCeti.Analysis.Normed.Field.UltraInterpolation
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Integral coefficients of theta functions with integral torsion values

Let `(Λ, t, a₁)` be a normalised pointed lattice (`PeriodPair.IsNormalizedPointed`) and
`ι : ℂ →+* K` a ring homomorphism into an ultrametric normed field with `‖ι a₁ ^ 4 - 64‖ = 1`.
Let `f = θ ^ m (P₀(x) + y P₁(x))` off `t + Λ`, where `θ` is the translated theta function and
`x`, `y` are the translated coordinates. If every torsion value of `f` in degree `m` is integral at
`ι`, then so is every coefficient of `P₀` and `P₁`.

## Main results

* `PeriodPair.IsNormalizedPointed.norm_coeff_le_one_of_eq_translatedTheta_pow_mul`: the statement
  above.
* `PeriodPair.IsNormalizedPointed.norm_coeff_le_one_of_norm_eval_translatedX_le_one`: a
  polynomial with integral values at the halving-point nodes `x(t / 2 ^ (i + 1))` has integral
  coefficients.
* `TauCeti.AppellHumbertData.norm_le_one_of_apply_eq_pow_mul`: if `f(u) = g(u) ^ m c` with the
  twisted value of `g` at `u` a unit and that of `f` in degree `m` integral, then `c` is integral.

## Implementation notes

At the halving points `vᵢ = t / 2 ^ (i + 1)` the theta torsion values are units, so the values of
`F = P₀(x) + y P₁(x)` at `±vᵢ` are integral. As `x` is even and `y(v) - y(-v) = x'(v)`, the
difference of the two values is `x'(vᵢ) P₁(x(vᵢ))`, with `x'(vᵢ)` a unit; so `P₁` is integral at
the nodes `x(vᵢ)`, and then so is `P₀`, since `y(vᵢ)` is integral. The nodes are integral with
pairwise differences of norm `1`, and Lagrange interpolation
(`Polynomial.norm_coeff_le_one_of_norm_eval_le_one`) makes the coefficients integral.

## Provenance

Adapted from `New.CMLattice.norm_coeff_le_one_of_hasIntegralValues` in
`grh/src/Lib/CM/Integrality/IntegralSections.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized from CM lattices and `ℂ_[p]` to normalised pointed lattices with
`‖ι a₁ ^ 4 - 64‖ = 1` and any ultrametric normed field.
-/

public section

open scoped Polynomial
open TauCeti

namespace TauCeti.AppellHumbertData

/-- If `f(u) = g(u) ^ m c`, the twisted value `(T_u g)(0)` is a unit at `ι` and the degree-`m`
twisted value `(T_u f)(0)` is integral at `ι`, then `c` is integral at `ι`. -/
theorem norm_le_one_of_apply_eq_pow_mul {Λ : Submodule ℤ ℂ} (D : AppellHumbertData Λ)
    {K : Type*} [NormedField K] (ι : ℂ →+* K) {f g : ℂ → ℂ} {m : ℕ} {u c : ℂ}
    (hfu : f u = g u ^ m * c) (hg : ‖ι (D.twistedTranslate u g 0)‖ = 1)
    (hf : ‖ι ((m • D).twistedTranslate u f 0)‖ ≤ 1) : ‖ι c‖ ≤ 1 := by
  -- The twisting factor of `m • D` is the `m`-th power of that of `D`.
  have hexp : Complex.exp (-(((m • D.form) u) 0 + ((m • D.form) u) u / 2)) =
      Complex.exp (-((D.form u) 0 + (D.form u) u / 2)) ^ m := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    simp only [FunLike.coe_smul, Pi.smul_apply]
    simp only [nsmul_eq_mul]
    ring
  simp only [twistedTranslate_apply, zero_add, hfu, form_nsmul, map_mul, norm_mul] at hf hg
  rwa [hexp, map_pow, norm_pow, map_pow, norm_pow, ← mul_assoc, ← mul_pow, hg, one_pow,
    one_mul] at hf

end TauCeti.AppellHumbertData

namespace PeriodPair.IsNormalizedPointed

variable {L : PeriodPair} {t a₁ : ℂ} {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- The halving point `t / 2 ^ (i + 1)` is a torsion point: `2 ^ (i + 2)` times it is `2t ∈ Λ`. -/
theorem natCast_two_pow_mul_div_two_pow_succ_mem (h : L.IsNormalizedPointed t a₁) (i : ℕ) :
    ((2 ^ (i + 2) : ℕ) : ℂ) * (t / 2 ^ (i + 1)) ∈ L.lattice := by
  have h2 : ((2 ^ (i + 2) : ℕ) : ℂ) * (t / 2 ^ (i + 1)) = 2 * t := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]; field_simp; ring
  rw [h2]; exact h.two_mul_mem

/-- **Interpolation at the halving points.** If `‖ι a₁ ^ 4 - 64‖ = 1` and a polynomial `P` has
integral values at all nodes `x(t / 2 ^ (i + 1))`, `x = L.translatedX t`, then all coefficients of
`P` are integral at `ι`. -/
theorem norm_coeff_le_one_of_norm_eval_translatedX_le_one (h : L.IsNormalizedPointed t a₁)
    (ι : ℂ →+* K) (hdisc : ‖ι a₁ ^ 4 - 64‖ = 1) {P : ℂ[X]}
    (hP : ∀ i : ℕ, ‖ι (P.eval (L.translatedX t (t / 2 ^ (i + 1))))‖ ≤ 1) (n : ℕ) :
    ‖ι (P.coeff n)‖ ≤ 1 := by
  rw [← Polynomial.coeff_map]
  refine Polynomial.norm_coeff_le_one_of_norm_eval_le_one
    (fun i ↦ h.norm_translatedX_le_one ι hdisc (by positivity)
      (h.natCast_two_pow_mul_div_two_pow_succ_mem i)
      (h.norm_twistedTranslate_translatedTheta_div_two_pow_succ ι hdisc i))
    (fun i j hij ↦ h.norm_translatedX_div_two_pow_succ_sub ι hdisc hij) (fun i ↦ ?_) n
  rw [Polynomial.eval_map, Polynomial.eval₂_hom]
  exact hP i

/-- **Integral coefficients.** Let `(Λ, t, a₁)` be normalised pointed and `ι : ℂ →+* K` an
ultrametric place with `‖ι a₁ ^ 4 - 64‖ = 1`. If `f = θ ^ m (P₀(x) + y P₁(x))` off `t + Λ`, with
`θ = L.translatedTheta t`, `x = L.translatedX t`, `y = L.translatedY t a₁`, and every torsion
value `(T_u f)(0)` of `f` in degree `m` has `‖ι (T_u f)(0)‖ ≤ 1`, then every coefficient of `P₀`
and `P₁` has image of norm at most `1`. -/
theorem norm_coeff_le_one_of_eq_translatedTheta_pow_mul (h : L.IsNormalizedPointed t a₁)
    (ι : ℂ →+* K) (hdisc : ‖ι a₁ ^ 4 - 64‖ = 1) {f : ℂ → ℂ} {m : ℕ} {P₀ P₁ : ℂ[X]}
    (h_eq : ∀ z, z + t ∉ L.lattice → f z = L.translatedTheta t z ^ m *
      (P₀.eval (L.translatedX t z) + L.translatedY t a₁ z * P₁.eval (L.translatedX t z)))
    (h_int : ∀ u : ℂ, ∀ n : ℕ, n ≠ 0 → (n : ℂ) * u ∈ L.lattice →
      ‖ι ((m • ZLattice.sigmaSignData L.lattice).twistedTranslate u f 0)‖ ≤ 1) :
    (∀ n, ‖ι (P₀.coeff n)‖ ≤ 1) ∧ ∀ n, ‖ι (P₁.coeff n)‖ ≤ 1 := by
  set D := ZLattice.sigmaSignData L.lattice
  set θ := L.translatedTheta t
  set x := L.translatedX t
  set y := L.translatedY t a₁
  set F : ℂ → ℂ := fun u ↦ P₀.eval (x u) + y u * P₁.eval (x u)
  set v : ℕ → ℂ := fun i ↦ t / 2 ^ (i + 1)
  have hθ (i : ℕ) : ‖ι (D.twistedTranslate (v i) θ 0)‖ = 1 :=
    h.norm_twistedTranslate_translatedTheta_div_two_pow_succ ι hdisc i
  -- `θ` is even, so its torsion values at `v` and `-v` agree.
  have hθneg (i : ℕ) : ‖ι (D.twistedTranslate (-v i) θ 0)‖ = 1 := by
    have h2 : D.twistedTranslate (-v i) θ 0 = D.twistedTranslate (v i) θ 0 := by
      simpa [θ] using L.translatedTheta_even h.two_mul_mem (v i)
    rw [h2, hθ]
  have htor (i : ℕ) := h.natCast_two_pow_mul_div_two_pow_succ_mem i
  have hpos (i : ℕ) : 2 ^ (i + 2) ≠ 0 := by positivity
  have hsub {a b : K} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a - b‖ ≤ 1 :=
    Subring.mem_unitClosedBall.1 (sub_mem (Subring.mem_unitClosedBall.2 ha)
      (Subring.mem_unitClosedBall.2 hb))
  -- Where the theta torsion value is a unit, `F` has an integral value.
  have hF {u : ℂ} {n : ℕ} (hn : n ≠ 0) (hnu : (n : ℂ) * u ∈ L.lattice)
      (hθu : ‖ι (D.twistedTranslate u θ 0)‖ = 1) : ‖ι (F u)‖ ≤ 1 := by
    have hut : u + t ∉ L.lattice := fun hm ↦ by
      simp [θ, (L.translatedTheta_eq_zero_iff h.notMem).2 hm] at hθu
    exact D.norm_le_one_of_apply_eq_pow_mul ι (h_eq u hut) hθu (h_int u n hn hnu)
  have h₁ (i : ℕ) : ‖ι (P₁.eval (x (v i)))‖ ≤ 1 := by
    have hvt : v i + t ∉ L.lattice := fun hm ↦ by
      simpa [θ, (L.translatedTheta_eq_zero_iff h.notMem).2 hm] using hθ i
    have hd : deriv x (v i) * P₁.eval (x (v i)) = F (v i) - F (-v i) := by
      simp only [F, x, L.translatedX_neg h.two_mul_mem,
        ← L.translatedY_sub_translatedY_neg a₁ h.two_mul_mem hvt]
      ring
    have hle : ‖ι (F (v i)) - ι (F (-v i))‖ ≤ 1 := hsub (hF (hpos i) (htor i) (hθ i))
      (hF (hpos i) (by simpa using neg_mem (htor i)) (hθneg i))
    rwa [← map_sub, ← hd, map_mul, norm_mul,
      h.norm_deriv_translatedX_div_two_pow_succ ι hdisc i, one_mul] at hle
  have h₀ (i : ℕ) : ‖ι (P₀.eval (x (v i)))‖ ≤ 1 := by
    have hy := h.norm_translatedY_le_one ι hdisc (hpos i) (htor i) (hθ i)
    have heq : ι (P₀.eval (x (v i))) = ι (F (v i)) - ι (y (v i)) * ι (P₁.eval (x (v i))) := by
      simp only [F, map_add, map_mul]; ring
    rw [heq]
    exact hsub (hF (hpos i) (htor i) (hθ i))
      (Subring.mem_unitClosedBall.1 (mul_mem (Subring.mem_unitClosedBall.2 hy)
        (Subring.mem_unitClosedBall.2 (h₁ i))))
  exact ⟨h.norm_coeff_le_one_of_norm_eval_translatedX_le_one ι hdisc h₀,
    h.norm_coeff_le_one_of_norm_eval_translatedX_le_one ι hdisc h₁⟩

end PeriodPair.IsNormalizedPointed
