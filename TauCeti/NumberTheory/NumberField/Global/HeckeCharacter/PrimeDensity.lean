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
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
import TauCeti.NumberTheory.Chebotarev.Density.SplitsCompletely
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Completed
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Artin
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.ContinuationAtOne
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Radial

/-!
# Prime density of a Hecke character

Let `K` be a number field and `χ ≠ 1` a unitary Hecke character of `K`. The values of `χ` at the
prime idele classes have prime density `0`:

`∑_v χ(ϖ_v) N(v) ^ (-s) = O(1)`  as `s → 1⁺`,

the sum being over the places of degree one
(`TauCeti.GlobalNumberFields.HeckeCharacter.hasPrimeDensity_primeIdeleClass`, which also allows
`|χ|` to be a positive power of the norm, where the series converges at `s = 1`). For two unitary
characters this is the orthogonality relation at the primes: `χ₁ χ₂⁻¹` has density `1` if
`χ₁ = χ₂` and `0` otherwise.

The statement says that `L(s, χ)` is holomorphic and nonzero at `s = 1`. There are three cases.

* The function `L(s, χ)` continues to `s = 1`: if `χ` is nontrivial on the norm-one idele classes
  this is `exists_analyticAt_one_primeEulerProduct`, and otherwise `χ = ‖·‖ ^ (it)` with `t ≠ 0`,
  so that the Euler product is `ζ_K(s + it)`. Hence `χ` has density `-m`, where `m` is the order of
  vanishing at `s = 1`.
* If `χ² ≠ 1`, the same continuation for `χ²` and the `3-4-1` inequality give `m = 0`.
* If `χ² = 1`, then `χ` is a character of a finite abelian extension `L / K`. The places where
  `χ = 1` have density `(1 - m) / 2`, and they include the places that split completely in `L`,
  which have positive density. Hence `m = 0`.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, for the continuation.
* J. Neukirch, *Algebraic number theory*, Chapter VII, §13, for the argument with split places.
-/

public section

open Filter IsDedekindDomain NumberField NumberField.Chebotarev Topology
open TauCeti.ClassFieldTheory TauCeti.LFunctions

namespace TauCeti.GlobalNumberFields.HeckeCharacter

section Unitary

variable {K : Type*} [Field K] [NumberField K]

/-- **The Euler product of a norm character** `‖·‖ ^ w` is a translate of the Dedekind zeta
function: `∏_v (1 - N(v) ^ (-w) N(v) ^ (-s))⁻¹ = ζ_K(s + w)` for `Re (s + w) > 1`. -/
theorem primeEulerProduct_finiteComponent_normPow
    {ϖ : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ}
    (hϖ : ∀ v, Valued.v (ϖ v : v.adicCompletion K) = WithZero.exp (-1)) {w s : ℂ}
    (hs : 1 < (s + w).re) :
    primeEulerProduct (fun v ↦ ((normPow K w).finiteComponent v (ϖ v) : ℂ)) s =
      dedekindZeta K (s + w) := by
  rw [primeEulerProduct_def, ← (dedekindZeta_eulerProduct_hasProd hs).tprod_eq]
  refine tprod_congr fun v ↦ ?_
  rw [coe_finiteComponent_normPow_of_valued_eq_exp_neg_one w v (hϖ v),
    ← Complex.cpow_sub _ _ v.natCast_absNorm_ne_zero]
  ring_nf

/-- **Continuation to `s = 1` of the `L`-function of a nontrivial unitary Hecke character**, on the
real axis. -/
theorem exists_analyticAt_one_eventuallyEq_primeEulerProduct {χ : HeckeCharacter K}
    (hχ₀ : χ.shift = 0) (hχ : χ ≠ 1)
    {ϖ : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ}
    (hϖ : ∀ v, Valued.v (ϖ v : v.adicCompletion K) = WithZero.exp (-1)) :
    ∃ F : ℝ → ℂ, AnalyticAt ℝ F 1 ∧
      (fun s : ℝ ↦ primeEulerProduct (fun v ↦ (χ.finiteComponent v (ϖ v) : ℂ)) s) =ᶠ[𝓝[>] 1]
        F := by
  by_cases h : ∀ c : IdeleClassGroup.normOne K, χ c = 1
  · obtain ⟨w, rfl⟩ := χ.forall_apply_normOne_eq_one_iff.mp h
    rw [shift_normPow] at hχ₀
    have hw : (1 : ℂ) + w ≠ 1 := fun h0 ↦ hχ (by rw [add_eq_left.mp h0, normPow_zero])
    refine ⟨fun s ↦ dedekindZetaC K (s + w), ?_, ?_⟩
    · have hana : AnalyticAt ℂ (fun s : ℂ ↦ dedekindZetaC K (s + w)) ((1 : ℝ) : ℂ) :=
        (analyticAt_dedekindZetaC K (by simpa using hw)).comp (by fun_prop)
      exact hana.comp_ofReal
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
      have hs' : 1 < ((s : ℂ) + w).re := by simpa [hχ₀] using hs
      rw [primeEulerProduct_finiteComponent_normPow hϖ hs', dedekindZetaC_eq_dedekindZeta K hs']
  · obtain ⟨F, hF, -, hF_real⟩ := exists_analyticAt_one_primeEulerProduct hχ₀
      (not_forall.mp h) hϖ Set.finite_empty
    have hF' : AnalyticAt ℂ F ((1 : ℝ) : ℂ) := by simpa using hF
    refine ⟨fun s ↦ F s, hF'.comp_ofReal, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    simpa using (hF_real s hs).symm

/-- **The square criterion.** If `χ` is a unitary Hecke character with `χ ^ 2 ≠ 1`, its values at
uniformizers have prime density `0`. -/
private theorem hasPrimeDensity_finiteComponent_of_sq_ne_one {χ : HeckeCharacter K}
    (hχ₀ : χ.shift = 0) (hχ : χ ^ 2 ≠ 1)
    {ϖ : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ}
    (hϖ : ∀ v, Valued.v (ϖ v : v.adicCompletion K) = WithZero.exp (-1)) :
    HasPrimeDensity (fun v ↦ (χ.finiteComponent v (ϖ v) : ℂ)) 0 := by
  obtain ⟨F, hF, hEqF⟩ := exists_analyticAt_one_eventuallyEq_primeEulerProduct hχ₀
    (fun h ↦ hχ (h.symm ▸ one_pow (M := HeckeCharacter K) 2)) hϖ
  obtain ⟨G, hG, hEqG⟩ := exists_analyticAt_one_eventuallyEq_primeEulerProduct (χ := χ ^ 2)
    (by rw [sq, shift_mul, hχ₀, add_zero]) hχ hϖ
  have ha (v : HeightOneSpectrum (𝓞 K)) : ‖(χ.finiteComponent v (ϖ v) : ℂ)‖ ≤ 1 :=
    (norm_finiteComponent_eq_one_of_shift_eq_zero hχ₀ v (ϖ v)).le
  have hsq : (fun v ↦ (χ.finiteComponent v (ϖ v) : ℂ)) ^ 2 =
      fun v ↦ ((χ ^ 2).finiteComponent v (ϖ v) : ℂ) := by
    funext v
    simp [finiteComponent_pow]
  have hF1 : F 1 ≠ 0 := primeEulerProduct_boundary_ne_zero ha hF hG hEqF (by rwa [hsq])
  have h := hasPrimeDensity_of_analyticAt_primeEulerProduct ha hF hEqF
  rwa [analyticOrderNatAt, hF.analyticOrderAt_eq_zero.mpr hF1, ENat.toNat_zero, Nat.cast_zero,
    neg_zero] at h

end Unitary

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
private theorem hasPrimeDensity_primeIdeleClass_of_shift_eq_zero {χ : HeckeCharacter K}
    (hχ₀ : χ.shift = 0) (hχ : χ ≠ 1) :
    HasPrimeDensity (fun v ↦ (χ (primeIdeleClass K v) : ℂ)) 0 := by
  choose ϖ hϖ hclass using exists_isUniformizer_primeIdeleClass_eq K
  have hval (v : HeightOneSpectrum (𝓞 K)) := v.isUniformizer_iff_valued_eq_exp_neg_one.1 (hϖ v)
  have hcomp : (fun v ↦ (χ.finiteComponent v (ϖ v) : ℂ)) =
      fun v ↦ (χ (primeIdeleClass K v) : ℂ) := by
    funext v
    rw [finiteComponent_apply, hclass]
  by_cases h2 : χ ^ 2 = 1
  · obtain ⟨F, hF, hEqF⟩ := exists_analyticAt_one_eventuallyEq_primeEulerProduct hχ₀ hχ hval
    have h := hasPrimeDensity_of_analyticAt_primeEulerProduct
      (fun v ↦ (norm_finiteComponent_eq_one_of_shift_eq_zero hχ₀ v (ϖ v)).le) hF hEqF
    rw [hcomp] at h
    simpa [eq_zero_of_hasPrimeDensity_neg_of_sq_eq_one h2 h] using h
  · exact hcomp ▸ hasPrimeDensity_finiteComponent_of_sq_ne_one hχ₀ h2 hval

/-- **Prime density of a Hecke character.** If `χ ≠ 1` is a Hecke character of shift `σ ≥ 0`, for
example a unitary one (`σ = 0`), its values at the prime idele classes have prime density `0`. For
`σ < 0` there may be no prime density: the series of `‖·‖ ^ σ` is `∑ N(v) ^ (-σ - s)`, which
diverges for `s` near `1`. The trivial character has density `1`. -/
theorem hasPrimeDensity_primeIdeleClass {χ : HeckeCharacter K} (hχ₀ : 0 ≤ χ.shift) (hχ : χ ≠ 1) :
    HasPrimeDensity (fun v ↦ (χ (primeIdeleClass K v) : ℂ)) 0 := by
  rcases hχ₀.eq_or_lt with h0 | h0
  · exact hasPrimeDensity_primeIdeleClass_of_shift_eq_zero h0.symm hχ
  refine hasPrimeDensity_zero_of_summable <|
    (summable_absNorm_rpow_primes_of_one_lt (lt_add_of_pos_right 1 h0)).congr fun v ↦ ?_
  have hN : (0 : ℝ) < Ideal.absNorm v.asIdeal := two_pos.trans_le (two_le_absNorm_asIdeal_real v)
  rw [norm_apply_primeIdeleClass, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hN]
  ring_nf

end TauCeti.GlobalNumberFields.HeckeCharacter
