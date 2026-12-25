/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import TauCeti.NumberTheory.NumberField.CMField.NeighborSteps
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.CMField.ResidueField
import TauCeti.NumberTheory.NumberField.CMField.Unramified
import TauCeti.NumberTheory.NumberField.ResidueDegree
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.RingTheory.DedekindDomain.PrimesAbove

/-!
# The Dedekind zeta function of `E⁺` at `2s` as an Euler product over the places of `E`

Let `E` be a CM field with maximal real subfield `E⁺`, and let `ε_w = ±1` be the place signs of the
finite places `w` of `E` (`IsDedekindDomain.HeightOneSpectrum.placeSign`): `ε_w = 1` if
`conj w = w`, and `ε_{conj w} = −ε_w` otherwise. For a finite place `v` of `E⁺` write `q_v` for the
order of its residue field, and `q_w` likewise for `E`.

The places of `E` above `v` are `w` and `conj w` for any one of them `w`
(`IsDedekindDomain.HeightOneSpectrum.under_eq_under_iff_eq_or_eq_conjPlace`). If `w ≠ conj w`, the
place `v` splits, `q_w = q_v`, and `(1 − ε_w q_w^{−s}) (1 − ε_{conj w} q_{conj w}^{−s}) =
1 − q_v^{−2s}`. If `w = conj w` and `E / E⁺` is unramified at `w`, then `v` is inert, `ε_w = 1` and
`q_w = q_v²`, so `1 − ε_w q_w^{−s} = 1 − q_v^{−2s}` again. At a ramified place `q_w = q_v` and this
identity can fail: in `ℚ(i)` the place above `2` gives the factor `1 − 2^{−s}` where
`1 − 2^{−2s}` would be needed, and at `s = 1` these are `1/2` and `3/4`.

Hence, if `E / E⁺` is unramified at every finite place, regrouping the factors along the places of
`E⁺` turns the Euler product of `ζ_{E⁺}` at `2s` into a product over the finite places of `E`:
`∏_w (1 − ε_w q_w^{−s})⁻¹ = ζ_{E⁺}(2s)` for `Re s > 1`. This holds when `E` contains a primitive
fourth and a primitive seventh root of unity
(`NumberField.IsCMField.isUnramifiedAt_of_isPrimitiveRoot`).

## Main results

* `IsDedekindDomain.HeightOneSpectrum.absNorm_asIdeal_eq_absNorm_under_of_conjPlace_ne`:
  `q_w = q_v` at a split place.
* `IsDedekindDomain.HeightOneSpectrum.absNorm_asIdeal_eq_absNorm_under_sq_of_conjPlace_eq`:
  `q_w = q_v²` at a place fixed by conjugation at which `E / E⁺` is unramified.
* `IsDedekindDomain.HeightOneSpectrum.prod_one_sub_placeSign_mul_cpow`: for `w` at which `E / E⁺`
  is unramified and complex `s`, `∏_{u ∈ {w, conj w}} (1 − ε_u q_u^{−s}) = 1 − q_v^{−2s}`.
* `TauCeti.NumberField.IsCMField.dedekindZeta_eulerProduct_placeSign_hasProd`: if `E / E⁺` is
  unramified at every finite place, then for `Re s > 1` the product of `(1 − ε_w q_w^{−s})⁻¹` over
  the finite places `w` of `E` is `ζ_{E⁺}(2s)`.

## References

* `grh-lean`, https://github.com/lsernau/grh-lean, folder `grh` at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, file `src/Lib/SiegelWeil/RallisInner/SharpData.lean`
  (`New.placeSign`, `New.vacuumSum_eq_L_div_eulerProd`).
-/

public section

open NumberField NumberField.IsCMField
open scoped Pointwise

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

local notation3 "E⁺" => maximalRealSubfield E

namespace IsDedekindDomain.HeightOneSpectrum

/-- **Residue fields at a split place.** If `conj w ≠ w`, then `w` has residue degree one over
`E⁺`, so its absolute norm is that of the place of `E⁺` below it. -/
theorem absNorm_asIdeal_eq_absNorm_under_of_conjPlace_ne {w : HeightOneSpectrum (𝓞 E)}
    (h : conjPlace w ≠ w) :
    Ideal.absNorm w.asIdeal = Ideal.absNorm (w.under (𝓞 E⁺)).asIdeal := by
  refine absNorm_eq_absNorm_under_of_inertiaDeg_eq_one ?_
  -- the decomposition group of `w` in `{1, conj}` is trivial, and its order is `e f`
  have hst : MulAction.stabilizer (E ≃ₐ[E⁺] E) w.asIdeal = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).2 fun σ hσ ↦ (eq_one_or_eq_complexConj σ).resolve_right ?_
    rintro rfl
    exact h (HeightOneSpectrum.ext ((asIdeal_conjPlace w).trans hσ))
  have he := Ideal.card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (R := 𝓞 E⁺)
    (G := E ≃ₐ[E⁺] E) w.asIdeal
  rw [hst, Subgroup.card_bot] at he
  exact (mul_eq_one.1 he.symm).2

/-- **Residue fields at an inert place.** If `conj w = w` and `E / E⁺` is unramified at `w`, then
the absolute norm of `w` is the square of that of the place of `E⁺` below it. -/
theorem absNorm_asIdeal_eq_absNorm_under_sq_of_conjPlace_eq {w : HeightOneSpectrum (𝓞 E)}
    (h : conjPlace w = w) (hw : Algebra.IsUnramifiedAt (𝓞 E⁺) w.asIdeal) :
    Ideal.absNorm w.asIdeal = Ideal.absNorm (w.under (𝓞 E⁺)).asIdeal ^ 2 := by
  have := w.isMaximal
  simpa only [Ideal.absNorm_apply, Submodule.cardQuot_apply, under_asIdeal] using
    natCard_quotient_eq_sq w.asIdeal (map_asIdeal_of_conjPlace_eq h)
      ((isUnramifiedAt_iff_exists_sub_notMem w.asIdeal).1 hw)

/-- **The Euler factor of `ζ_{E⁺}` at `2s` through the place signs.** Let `w` be a finite place
of a CM field `E` at which `E / E⁺` is unramified, and `v` the place of `E⁺` below it. Then for
every complex `s`, `∏_{u ∈ {w, conj w}} (1 − ε_u q_u^{−s}) = 1 − q_v^{−2s}`; the product has two
factors if `v` splits in `E` and one if `v` is inert. -/
theorem prod_one_sub_placeSign_mul_cpow [DecidableEq (HeightOneSpectrum (𝓞 E))]
    {w : HeightOneSpectrum (𝓞 E)} (hw : Algebra.IsUnramifiedAt (𝓞 E⁺) w.asIdeal) (s : ℂ) :
    ∏ u ∈ {w, conjPlace w}, (1 - u.placeSign * (Ideal.absNorm u.asIdeal : ℂ) ^ (-s)) =
      1 - (Ideal.absNorm (w.under (𝓞 E⁺)).asIdeal : ℂ) ^ (-(2 * s)) := by
  have e : -(2 * s) = (2 : ℕ) * -s := by push_cast; ring
  rw [e]
  by_cases h : conjPlace w = w
  · rw [h, Finset.pair_eq_singleton, Finset.prod_singleton, placeSign_of_conjPlace_eq h,
      absNorm_asIdeal_eq_absNorm_under_sq_of_conjPlace_eq h hw, Complex.natCast_cpow_natCast_mul]
    push_cast
    ring
  · rw [Complex.cpow_nat_mul, ← absNorm_asIdeal_eq_absNorm_under_of_conjPlace_ne h]
    exact prod_one_sub_placeSign_mul h (f := fun u ↦ (Ideal.absNorm u.asIdeal : ℂ) ^ (-s))
      (by rw [absNorm_asIdeal_conjPlace])

end IsDedekindDomain.HeightOneSpectrum

namespace TauCeti.NumberField.IsCMField

open IsDedekindDomain HeightOneSpectrum

/-- **`ζ_{E⁺}(2s)` as an Euler product over the places of `E`.** Let `E` be a CM field which is
unramified over its maximal real subfield `E⁺` at every finite place (for instance a CM field
containing a primitive fourth and a primitive seventh root of unity). Then for `Re s > 1` the
product over the finite places `w` of `E` of `(1 − ε_w q_w^{−s})⁻¹`, with the place signs `ε_w`,
converges unconditionally to the Dedekind zeta value `ζ_{E⁺}(2s)`. -/
theorem dedekindZeta_eulerProduct_placeSign_hasProd
    (hE : ∀ w : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 E⁺) w.asIdeal)
    {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun w : HeightOneSpectrum (𝓞 E) ↦
        (1 - w.placeSign * (Ideal.absNorm w.asIdeal : ℂ) ^ (-s))⁻¹)
      (dedekindZeta E⁺ (2 * s)) := by
  classical
  have h2s : 1 < (2 * s).re := by simpa using (by linarith : (1 : ℝ) < 2 * s.re)
  have hζ0 := TauCeti.dedekindZeta_ne_zero_of_one_lt_re (K := E⁺) h2s
  -- the Euler product of `ζ_{E⁺}` at `2s`, inverted
  have hζ := (TauCeti.dedekindZeta_eulerProduct_hasProd (K := E⁺) h2s).inv₀ hζ0
  simp only [inv_inv] at hζ
  set F : HeightOneSpectrum (𝓞 E) → ℂ :=
    fun w ↦ 1 - w.placeSign * (Ideal.absNorm w.asIdeal : ℂ) ^ (-s)
  -- the factors `1 − ε_w q_w^{−s}` are multipliable, as `∑ q_w^{−Re s}` converges
  have hF : Multipliable F := by
    refine multipliable_one_sub_of_summable
      ((TauCeti.summable_absNorm_rpow_primes_of_one_lt (K := E) hs).congr fun w ↦ ?_)
    have hq : 0 < Ideal.absNorm w.asIdeal :=
      Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot)
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hq, Complex.neg_re, placeSign_def]
    split_ifs <;> simp
  -- the factors above one place `v` of `E⁺` multiply to `1 − q_v^{−2s}`
  let e := Equiv.sigmaFiberEquiv (under (𝓞 E⁺) : HeightOneSpectrum (𝓞 E) → _)
  have hfib (v : HeightOneSpectrum (𝓞 E⁺)) : HasProd (fun u ↦ (F ∘ e) ⟨v, u⟩)
      (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-(2 * s))) := by
    obtain ⟨w, rfl⟩ := under_surjective (𝓞 E⁺) (𝓞 E) v
    have hmem (u : HeightOneSpectrum (𝓞 E)) :
        u ∈ ({w, conjPlace w} : Finset _) ↔ u.under (𝓞 E⁺) = w.under (𝓞 E⁺) := by
      rw [under_eq_under_iff_eq_or_eq_conjPlace, Finset.mem_insert, Finset.mem_singleton]
    let := Fintype.subtype _ hmem
    rw [← prod_one_sub_placeSign_mul_cpow (hE w), Finset.prod_subtype _ hmem]
    exact hasProd_fintype _
  simpa only [inv_inv] using
    (e.hasProd_iff.1 (hζ.sigma_of_hasProd hfib (e.multipliable_iff.2 hF))).inv₀ (inv_ne_zero hζ0)

end TauCeti.NumberField.IsCMField
