/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.TorsionNorm
import TauCeti.Analysis.Polynomial.PairedInterpolation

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

## Implementation notes

At the halving points `vᵢ = t / 2 ^ (i + 1)` the theta torsion values are units, so the values of
`F = P₀(x) + y P₁(x)` at `±vᵢ` are integral. As `x` is even, these are the paired samples
`P₀(x(vᵢ)) + y(±vᵢ) P₁(x(vᵢ))`. The nodes `x(vᵢ)` are integral with pairwise differences of norm
`1`, `y(vᵢ)` is integral and `y(vᵢ) - y(-vᵢ) = x'(vᵢ)` is a unit (`TorsionNorm`), so paired
interpolation (`Polynomial.forall_norm_coeff_le_iff_norm_paired_eval_le`) makes the coefficients
integral.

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

namespace PeriodPair.IsNormalizedPointed

variable {L : PeriodPair} {t a₁ : ℂ} {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- **Integral coefficients.** Let `(Λ, t, a₁)` be normalised pointed and `ι : ℂ →+* K` an
ultrametric place with `‖ι a₁ ^ 4 - 64‖ = 1`. If `f = θ ^ m (P₀(x) + y P₁(x))` off `t + Λ`, with
`θ = L.translatedTheta t`, `x = L.translatedX t`, `y = L.translatedY t a₁`, and every torsion
value `f[u]` of `f` in degree `m` has `‖ι f[u]‖ ≤ 1`, then every coefficient of `P₀` and `P₁` has
image of norm at most `1`. -/
theorem norm_coeff_le_one_of_eq_translatedTheta_pow_mul (h : L.IsNormalizedPointed t a₁)
    (ι : ℂ →+* K) (hdisc : ‖ι a₁ ^ 4 - 64‖ = 1) {f : ℂ → ℂ} {m : ℕ} {P₀ P₁ : ℂ[X]}
    (h_eq : ∀ z, z + t ∉ L.lattice → f z = L.translatedTheta t z ^ m *
      (P₀.eval (L.translatedX t z) + L.translatedY t a₁ z * P₁.eval (L.translatedX t z)))
    (h_int : ∀ u : ℂ, ∀ n : ℕ, n ≠ 0 → (n : ℂ) * u ∈ L.lattice →
      ‖ι ((m • ZLattice.sigmaSignData L.lattice).torsionValue f u)‖ ≤ 1) (n : ℕ) :
    ‖ι (P₀.coeff n)‖ ≤ 1 ∧ ‖ι (P₁.coeff n)‖ ≤ 1 := by
  set D := ZLattice.sigmaSignData L.lattice
  set θ := L.translatedTheta t
  set x := L.translatedX t
  set y := L.translatedY t a₁
  set N := max P₀.natDegree P₁.natDegree + 1
  set v : Fin N → ℂ := fun i ↦ t / 2 ^ ((i : ℕ) + 1)
  have hθ (i : Fin N) : ‖ι (D.twistedTranslate (v i) θ 0)‖ = 1 :=
    h.norm_twistedTranslate_translatedTheta_div_two_pow_succ ι hdisc i
  -- `θ` is even, so its torsion values at `v` and `-v` agree.
  have hθneg (i : Fin N) : ‖ι (D.twistedTranslate (-v i) θ 0)‖ = 1 := by
    have h2 : D.twistedTranslate (-v i) θ 0 = D.twistedTranslate (v i) θ 0 := by
      simpa [θ] using L.translatedTheta_even h.two_mul_mem (v i)
    rw [h2, hθ]
  have htor (i : Fin N) := h.two_pow_succ_mul_div_two_pow_mem ((i : ℕ) + 1)
  have hpos : ∀ i : Fin N, 2 ^ ((i : ℕ) + 1 + 1) ≠ 0 := fun _ ↦ by positivity
  -- Where the theta torsion value is a unit, `F = P₀(x) + y P₁(x)` has an integral value.
  have hF {u : ℂ} {k : ℕ} (hk : k ≠ 0) (hku : (k : ℂ) * u ∈ L.lattice)
      (hθu : ‖ι (D.twistedTranslate u θ 0)‖ = 1) :
      ‖ι (P₀.eval (x u) + y u * P₁.eval (x u))‖ ≤ 1 := by
    have hval := h_int u k hk hku
    have hθ1 : D.twistedTranslate u θ 0 = D.torsionValue 1 u * θ u := by
      simp [AppellHumbertData.torsionValue_eq]
    rw [AppellHumbertData.torsionValue_nsmul,
      h_eq u (h.add_notMem_of_norm_twistedTranslate_translatedTheta_eq_one ι hθu)] at hval
    -- `‖ι (twistedTranslate u θ 0)‖ = ‖ι (torsionValue 1 u)‖ * ‖ι (θ u)‖ = 1`.
    have hθu' : ‖ι (D.torsionValue 1 u)‖ * ‖ι (θ u)‖ = 1 := by simpa [hθ1] using hθu
    simpa [← mul_assoc, ← mul_pow, hθu'] using hval
  have hvt (i : Fin N) := h.add_notMem_of_norm_twistedTranslate_translatedTheta_eq_one ι (hθ i)
  have hdeg (P : ℂ[X]) (hP : P.natDegree < N) : (P.map ι).degree < Fintype.card (Fin N) := by
    rw [Fintype.card_fin]
    exact (Polynomial.degree_map_le).trans_lt
      ((Polynomial.degree_le_natDegree).trans_lt (by exact_mod_cast hP))
  have key := (Polynomial.forall_norm_coeff_le_iff_norm_paired_eval_le (P₀.map ι) (P₁.map ι)
    (x := fun i ↦ ι (x (v i))) (y := fun i ↦ ι (y (v i))) (z := fun i ↦ ι (y (-v i)))
    (hdeg _ (by omega)) (hdeg _ (by omega))
    (fun i ↦ h.norm_translatedX_le_one ι hdisc (hpos i) (htor i) (hθ i))
    (fun i ↦ h.norm_translatedY_le_one ι hdisc (hpos i) (htor i) (hθ i))
    (fun i j hij ↦ (h.norm_translatedX_div_two_pow_succ_sub ι hdisc
      (Fin.val_injective.ne hij)).ge)
    (fun i ↦ by
      rw [← map_sub, L.translatedY_sub_translatedY_neg a₁ h.two_mul_mem (hvt i)]
      exact h.norm_deriv_translatedX_div_two_pow_succ ι hdisc i) 1).2 (fun i ↦ ?_) n
  · simpa only [Polynomial.coeff_map, NNReal.coe_one] using key
  simp only [Polynomial.eval_map, Polynomial.eval₂_hom, ← map_mul, ← map_add, NNReal.coe_one]
  refine ⟨hF (hpos i) (htor i) (hθ i), ?_⟩
  have h2 := hF (hpos i) (by simpa using neg_mem (htor i)) (hθneg i)
  rwa [show x (-v i) = x (v i) from L.translatedX_neg h.two_mul_mem _] at h2

end PeriodPair.IsNormalizedPointed
