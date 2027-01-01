/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.PrimeDensity
public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Frobenius
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
import TauCeti.NumberTheory.Chebotarev.Density.SplitsCompletely
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Artin
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.ContinuationAtOne

/-!
# Prime density of a Hecke character

Let `K` be a number field and `χ ≠ 1` a unitary Hecke character of `K`. The values of `χ` at the
prime idele classes have prime density `0`:

`∑_v χ(ϖ_v) N(v) ^ (-s) = O(1)`  as `s → 1⁺`,

the sum being over the places of degree one
(`TauCeti.GlobalNumberFields.HeckeCharacter.hasPrimeDensity_zero_primeIdeleClass`, which also allows
`|χ|` to be a positive power of the norm, where the series converges at `s = 1`). For two unitary
characters this is the orthogonality relation at the primes: `χ₁ χ₂⁻¹` has density `1` if
`χ₁ = χ₂` and `0` otherwise. Hence a Hecke character, unitary or not, is determined by its values at
almost all prime idele classes
(`TauCeti.GlobalNumberFields.HeckeCharacter.eq_of_eventually_apply_primeIdeleClass_eq`).

The statement says that `L(s, χ)` is holomorphic and nonzero at `s = 1`. It continues to `s = 1` by
`exists_analyticAt_one_primeEulerProduct`, so `χ` has density `-m`, where `m` is the order of
vanishing there. There are two cases for `m = 0`.

* If `χ² ≠ 1`, the `3-4-1` inequality for `χ` and `χ²` gives `m = 0`
  (`exists_analyticAt_one_primeEulerProduct_ne_zero`).
* If `χ² = 1`, then `χ` is a character of a finite abelian extension `L / K`. The places where
  `χ = 1` have density `(1 - m) / 2`, and they include the places that split completely in `L`,
  which have positive density. Hence `m = 0`.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, for the continuation.
* J. Neukirch, *Algebraic number theory*, Chapter VII, §13, for the argument with split places.
-/

public section

open Filter IsDedekindDomain NumberField NumberField.Chebotarev Topology
open TauCeti.ClassFieldTheory

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {K : Type} [Field K] [NumberField K]

/-- The absolute value of a Hecke character `χ` of shift `σ` at the prime idele class of `v` is
`N(v) ^ (-σ)`. -/
theorem norm_apply_primeIdeleClass (χ : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K)) :
    ‖(χ (primeIdeleClass K v) : ℂ)‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-χ.shift) := by
  obtain ⟨π, hπ, h⟩ := exists_isUniformizer_primeIdeleClass_eq K v
  rw [h, ← finiteComponent_apply]
  exact χ.norm_finiteComponent_of_valued_eq_exp_neg_one v
    (v.isUniformizer_iff_valued_eq_exp_neg_one.1 hπ)

/-- A quadratic Hecke character has prime density `0`: the places where it is `1` include the
places that split completely in a finite extension. -/
private theorem eq_zero_of_hasPrimeDensity_neg_of_sq_eq_one {χ : HeckeCharacter K}
    (hχ : χ ^ 2 = 1) {m : ℕ}
    (hm : HasPrimeDensity (fun v ↦ (χ (primeIdeleClass K v) : ℂ)) (-(m : ℂ))) : m = 0 := by
  classical
  have hfin : χ.IsFiniteOrder := isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, hχ⟩
  obtain ⟨𝔪, h𝔪⟩ := exists_forall_mem_range_ofArtin (fun _ : Unit ↦ χ) fun _ ↦ hfin
  obtain ⟨η, rfl⟩ := h𝔪 ()
  set χ := ofArtin η
  set T : Set (HeightOneSpectrum (𝓞 K)) := {v | (χ (primeIdeleClass K v) : ℂ) = 1}
  -- the indicator of `T` is `(1 + χ) / 2`
  have hT : HasPrimeDensity (T.indicator 1) (((1 - m) / 2 : ℝ) : ℂ) := by
    have h := ((hasPrimeDensity_const (K := K) 1).add hm).const_mul (1 / 2)
    convert h using 1
    · funext v
      have hv : (χ (primeIdeleClass K v) : ℂ) ^ 2 = 1 := by
        have hpow : (χ ^ 2) (primeIdeleClass K v) = χ (primeIdeleClass K v) ^ 2 := pow_apply χ 2 _
        rw [← Units.val_pow_eq_pow_val, ← hpow, hχ, one_apply, Units.val_one]
      rcases sq_eq_one_iff.mp hv with h1 | h1
      · rw [Set.indicator_of_mem (show v ∈ T from h1), Pi.add_apply, h1]
        norm_num
      · have hvT : v ∉ T := fun hvT ↦ neg_ne_self.mpr one_ne_zero (h1.symm.trans hvT)
        rw [Set.indicator_of_notMem hvT, Pi.add_apply, h1]
        norm_num
    · push_cast
      ring
  have hsplit : frobeniusPrimeSet K (rayClassField 𝔪) 1 ⊆ T := fun v hv ↦ by
    rw [ConjClasses.one_eq_mk_one] at hv
    rw [Set.mem_ofPred_eq, ofArtin_primeIdeleClass hv, map_one, Circle.coe_one]
  have hle := (hasDirichletDensity_frobeniusPrimeSet_one K (rayClassField 𝔪)).mono hsplit
    hT.hasDirichletDensity
  have hpos : (0 : ℝ) < 1 / Module.finrank K (rayClassField 𝔪) := by
    have := Module.finrank_pos (R := K) (M := rayClassField 𝔪)
    positivity
  have : (m : ℝ) < 1 := by linarith
  exact Nat.lt_one_iff.mp (mod_cast this)

/-- A unitary Hecke character `χ ≠ 1` has prime density `0`. -/
private theorem hasPrimeDensity_zero_primeIdeleClass_of_shift_eq_zero {χ : HeckeCharacter K}
    (hχ₀ : χ.shift = 0) (hχ : χ ≠ 1) :
    HasPrimeDensity (fun v ↦ (χ (primeIdeleClass K v) : ℂ)) 0 := by
  choose ϖ hϖ hclass using exists_isUniformizer_primeIdeleClass_eq K
  have hval (v : HeightOneSpectrum (𝓞 K)) := v.isUniformizer_iff_valued_eq_exp_neg_one.1 (hϖ v)
  have hcomp : (fun v ↦ (χ.finiteComponent v (ϖ v) : ℂ)) =
      fun v ↦ (χ (primeIdeleClass K v) : ℂ) := by
    funext v
    rw [finiteComponent_apply, hclass]
  by_cases h2 : χ ^ 2 = 1
  · obtain ⟨m, hm⟩ := exists_hasPrimeDensity_neg_natCast hχ₀ hχ hval Set.finite_empty
    rw [Set.compl_empty, Set.indicator_univ, hcomp] at hm
    simpa [eq_zero_of_hasPrimeDensity_neg_of_sq_eq_one h2 hm] using hm
  · -- the continuation does not vanish at `s = 1`, so the density `-m` of the coefficients is `0`
    obtain ⟨F, hF, hF1, -, hF_real, -⟩ :=
      exists_analyticAt_one_primeEulerProduct_ne_zero hχ₀ h2 hval Set.finite_empty
    simp only [Set.compl_empty, Set.indicator_univ, hcomp] at hF_real
    have hF' : AnalyticAt ℝ (fun s : ℝ ↦ F s) 1 := (Complex.ofReal_one ▸ hF).comp_ofReal
    have h := hasPrimeDensity_of_analyticAt_primeEulerProduct
      (fun v ↦ (χ.shift_eq_zero_iff.mp hχ₀ (primeIdeleClass K v)).le) hF'
      (eventually_mem_nhdsWithin.mono fun s (hs : 1 < s) ↦ (hF_real s hs).symm)
    rwa [analyticOrderNatAt, hF'.analyticOrderAt_eq_zero.mpr (by simpa using hF1),
      ENat.toNat_zero, Nat.cast_zero, neg_zero] at h

/-- **Prime density of a Hecke character.** If `χ ≠ 1` is a Hecke character of shift `σ ≥ 0`, for
example a unitary one (`σ = 0`), its values at the prime idele classes have prime density `0`. For
`σ < 0` there may be no prime density: the series of `‖·‖ ^ σ` is `∑ N(v) ^ (-σ - s)`, which
diverges for `s` near `1`. The trivial character has density `1`. -/
theorem hasPrimeDensity_zero_primeIdeleClass {χ : HeckeCharacter K} (hχ₀ : 0 ≤ χ.shift)
    (hχ : χ ≠ 1) :
    HasPrimeDensity (fun v ↦ (χ (primeIdeleClass K v) : ℂ)) 0 := by
  rcases hχ₀.eq_or_lt with h0 | h0
  · exact hasPrimeDensity_zero_primeIdeleClass_of_shift_eq_zero h0.symm hχ
  refine hasPrimeDensity_zero_of_summable <|
    (summable_absNorm_rpow_primes_of_one_lt (lt_add_of_pos_right 1 h0)).congr fun v ↦ ?_
  have hN : (0 : ℝ) < Ideal.absNorm v.asIdeal := two_pos.trans_le (two_le_absNorm_asIdeal_real v)
  rw [norm_apply_primeIdeleClass, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hN]
  ring_nf

/-- A Hecke character that is `1` at the prime idele classes of almost all finite places is
trivial. -/
theorem eq_one_of_eventually_apply_primeIdeleClass_eq_one {χ : HeckeCharacter K}
    (h : ∀ᶠ v in cofinite, χ (primeIdeleClass K v) = 1) : χ = 1 := by
  obtain ⟨v, hv⟩ := h.exists
  -- The absolute value at one place shows that `χ` is unitary.
  have h0 : χ.shift = 0 := by
    have hN : (1 : ℝ) < Ideal.absNorm v.asIdeal :=
      one_lt_two.trans_le (two_le_absNorm_asIdeal_real v)
    have hv' := χ.norm_apply_primeIdeleClass v
    rw [hv, Units.val_one, norm_one, ← Real.rpow_zero (Ideal.absNorm v.asIdeal : ℝ),
      Real.rpow_right_inj (one_pos.trans hN) hN.ne'] at hv'
    exact neg_eq_zero.1 hv'.symm
  by_contra hχ
  exact zero_ne_one <| (hasPrimeDensity_zero_primeIdeleClass h0.ge hχ).unique <|
    (hasPrimeDensity_const 1).congr_cofinite <| h.mono fun v hv _ ↦ by rw [hv, Units.val_one]

/-- **Strong multiplicity one for Hecke characters.** Two Hecke characters with the same values at
the prime idele classes of almost all finite places are equal. They need not be unitary. -/
theorem eq_of_eventually_apply_primeIdeleClass_eq {χ ψ : HeckeCharacter K}
    (h : ∀ᶠ v in cofinite, χ (primeIdeleClass K v) = ψ (primeIdeleClass K v)) : χ = ψ :=
  div_eq_one.1 <| eq_one_of_eventually_apply_primeIdeleClass_eq_one <|
    h.mono fun _ hv ↦ div_eq_one.2 hv

end TauCeti.GlobalNumberFields.HeckeCharacter
