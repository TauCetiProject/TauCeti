/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.NumberTheory.Padics.Distribution.LocallyAnalytic.Derivative
import TauCeti.Algebra.Regular.NatCast
import TauCeti.NumberTheory.Padics.QuotientTower

/-!
# Locally polynomial functions of bounded degree

A locally analytic function on `ℤ_p` is *locally polynomial of degree at most `N`* when, for some
level `h`, its restriction to every disc `a + pʰℤ_p` is a polynomial of degree at most `N`. Here
`N` is a natural number or `∞`. These functions form the submodule
`TauCeti.LocallyAnalytic.locallyPolynomial p E S N` of `LA(ℤ_p, E)`, the increasing union over the
levels of the coefficient submodules `TauCeti.AnalyticStage.polynomialSubmodule S k`, `k ≤ N`. It
is spanned by the coordinate functions, equal to `((x - a) / pʰ)ᵏ • e` on a disc `a + pʰℤ_p` and to
`0` elsewhere, with `k ≤ N`.

Locally polynomial functions approximate locally analytic ones by Taylor expansion. Re-expanding
`c ∈ LA_h(E)` on the smaller discs of level `l` and dropping the terms of degree greater than `k`
costs `O(p ^ (-(l - h) (k + 1)))` in the norm of `LA_l(E)`, which is `o(p ^ (-r l))` as `l → ∞`
whenever `r < k + 1`
(`TauCeti.AnalyticStage.tendsto_rpow_mul_norm_transitionLE_sub_polynomialTruncation`). This
comparison is what makes a distribution of order `r < k + 1` computable from its values on the
locally polynomial functions of degree at most `k`.

The derivative of order `n > N` kills the locally polynomial functions of degree at most `N`
(`TauCeti.LocallyAnalytic.iterate_derivative_apply_eq_zero`), which is why the condition
`r < k + 1` cannot be relaxed.
For `N = 0` the converse holds: a locally analytic function with derivative zero is locally
polynomial of degree `0` (`TauCeti.LocallyAnalytic.ker_derivative`), that is, locally constant
(`TauCeti.LocallyAnalytic.derivative_eq_zero_iff_isLocallyConstant`).

## Main definitions

* `TauCeti.LocallyAnalytic.locallyPolynomial p E S N`: the locally polynomial functions of degree
  at most `N`, for `N : ℕ∞`.

## Main results

* `TauCeti.LocallyAnalytic.locallyPolynomial_eq_span`: they are spanned by the coordinate
  functions of degree at most `N`.
* `TauCeti.LocallyAnalytic.map_eval_locallyPolynomial`: for `N = k` finite, their evaluations are
  the functions polynomial of degree at most `k` on the discs of some level.
* `TauCeti.LocallyAnalytic.mem_locallyPolynomial_zero_iff`: for coefficients without `p`-torsion,
  the locally polynomial functions of degree `0` are the locally constant ones.
* `TauCeti.LocallyAnalytic.iterate_derivative_apply_eq_zero`: derivatives of order greater than the
  degree vanish.
* `TauCeti.LocallyAnalytic.ker_derivative` and
  `TauCeti.LocallyAnalytic.derivative_eq_zero_iff_isLocallyConstant`: when `p` is invertible, the
  kernel of `d/dx` is the locally polynomial functions of degree `0`, that is, the locally constant
  functions.

## References

* P. Colmez, *Fonctions d'une variable p-adique*, Astérisque 330 (2010), §I.5 and §II.3.
-/

public section

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {E : Type*} [NormedAddCommGroup E]
  [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E] [IsUltrametricDist E] [CompleteSpace E]
  (S : Type*) [Semiring S] [Module S E] [ContinuousConstSMul S E] [SMulCommClass ℤ_[p] S E]

namespace LocallyAnalytic

open AnalyticStage

variable (p E) in
/-- The **locally polynomial functions of degree at most `N`** on `ℤ_p`, for `N` a natural number
or `∞`: the locally analytic functions given, at some level `h`, by a polynomial of degree at most
`N` on every disc `a + pʰℤ_p`. -/
def locallyPolynomial (N : ℕ∞) : Submodule S (LocallyAnalytic p S E) where
  carrier := {f | ∃ h k : ℕ, (k : ℕ∞) ≤ N ∧
    ∃ c ∈ polynomialSubmodule (p := p) (h := h) (E := E) S k, ofStage S h c = f}
  add_mem' := by
    rintro _ _ ⟨h, k, hk, c, hc, rfl⟩ ⟨h', k', hk', c', hc', rfl⟩
    refine ⟨max h h', max k k', max_rec' (fun j : ℕ ↦ (j : ℕ∞) ≤ N) hk hk',
      transitionLE S (le_max_left h h') c + transitionLE S (le_max_right h h') c',
      add_mem ?_ ?_, by simp⟩
    · exact polynomialSubmodule_mono S (le_max_left k k')
        (transitionLE_mem_polynomialSubmodule S _ hc)
    · exact polynomialSubmodule_mono S (le_max_right k k')
        (transitionLE_mem_polynomialSubmodule S _ hc')
  zero_mem' := ⟨0, 0, zero_le, 0, zero_mem _, map_zero _⟩
  smul_mem' := by
    rintro s _ ⟨h, k, hk, c, hc, rfl⟩
    exact ⟨h, k, hk, s • c, Submodule.smul_mem _ s hc, map_smul _ s c⟩

variable {S} {N : ℕ∞}

/-- A locally analytic function is locally polynomial of degree at most `N` exactly when it is
the class of a coefficient vector of some level whose degree is finite and at most `N`. -/
theorem mem_locallyPolynomial_iff {f : LocallyAnalytic p S E} :
    f ∈ locallyPolynomial p E S N ↔ ∃ h k : ℕ, (k : ℕ∞) ≤ N ∧
      ∃ c ∈ polynomialSubmodule (p := p) (h := h) (E := E) S k, ofStage S h c = f :=
  Iff.rfl

/-- The class of a polynomial coefficient vector of degree at most `k ≤ N` is locally polynomial of
degree at most `N`. -/
theorem ofStage_mem_locallyPolynomial {h k : ℕ} (hk : (k : ℕ∞) ≤ N) {c : AnalyticStage p h E}
    (hc : c ∈ polynomialSubmodule S k) : ofStage S h c ∈ locallyPolynomial p E S N :=
  ⟨h, k, hk, c, hc, rfl⟩

/-- The coordinate function equal to `((x - a) / pʰ)ᵏ • e` on the disc `a + pʰℤ_p` and to `0`
elsewhere is locally polynomial of degree at most `N`, for `k ≤ N`. -/
theorem ofStage_single_mem_locallyPolynomial {h k : ℕ} (hk : (k : ℕ∞) ≤ N) (a : ZMod (p ^ h))
    (e : E) :
    ofStage S h (ZeroAtInftyContinuousMap.single (a, k) e) ∈ locallyPolynomial p E S N :=
  ofStage_mem_locallyPolynomial hk (single_mem_polynomialSubmodule S a le_rfl e)

variable (p E S) in
/-- The locally polynomial functions of degree at most `N` increase with `N`. -/
theorem locallyPolynomial_mono : Monotone (locallyPolynomial p E S) :=
  fun _ _ hN _ ⟨h, k, hk, c, hc, hf⟩ ↦ ⟨h, k, hk.trans hN, c, hc, hf⟩

variable (p E S N) in
/-- The locally polynomial functions of degree at most `N` are spanned by the coordinate functions
of degree at most `N`, equal to `((x - a) / pʰ)ᵏ • e` on a disc `a + pʰℤ_p` and to `0`
elsewhere. -/
theorem locallyPolynomial_eq_span :
    locallyPolynomial p E S N = Submodule.span S {f | ∃ (h : ℕ) (a : ZMod (p ^ h)) (k : ℕ) (e : E),
      (k : ℕ∞) ≤ N ∧ ofStage S h (ZeroAtInftyContinuousMap.single (a, k) e) = f} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨h, k, hk, c, hc, rfl⟩
    rw [← (polynomialTruncation_eq_self_iff S c).mpr hc, polynomialTruncation_eq_sum, map_sum]
    refine Submodule.sum_mem _ fun i hi ↦ Submodule.subset_span ⟨h, i.1, i.2, c i, ?_, rfl⟩
    have hik : i.2 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hi).2)
    exact (Nat.cast_le.mpr hik).trans hk
  · rintro _ ⟨h, a, k, e, hk, rfl⟩
    exact ofStage_single_mem_locallyPolynomial hk a e

variable (p E S) in
/-- The continuous functions defined by the locally polynomial functions of degree at most `k` are
those which are polynomial of degree at most `k` on the discs of some level. -/
theorem map_eval_locallyPolynomial (k : ℕ) :
    (locallyPolynomial p E S k).map (eval S) =
      ⨆ h, locallyPolynomialSubmodule (p := p) (h := h) (E := E) S k := by
  refine le_antisymm ?_ (iSup_le fun h ↦ ?_)
  · rintro _ ⟨_, ⟨h, l, hl, c, hc, rfl⟩, rfl⟩
    rw [eval_ofStage]
    exact Submodule.mem_iSup_of_mem h ((mem_locallyPolynomialSubmodule S _).mpr
      ⟨c, polynomialSubmodule_mono S (Nat.cast_le.mp hl) hc, rfl⟩)
  · intro f hf
    obtain ⟨c, hc, rfl⟩ := (mem_locallyPolynomialSubmodule S f).mp hf
    exact ⟨ofStage S h c, ofStage_mem_locallyPolynomial le_rfl hc, eval_ofStage S h c⟩

/-- **The locally polynomial functions of degree `0` are the locally constant ones.** When
multiplication by `p` on `E` is injective, a locally analytic function is locally polynomial of
degree `0` exactly when the function it defines is locally constant. -/
theorem mem_locallyPolynomial_zero_iff (hpE : IsSMulRegular E (p : ℤ_[p]))
    {f : LocallyAnalytic p S E} :
    f ∈ locallyPolynomial p E S 0 ↔ IsLocallyConstant (eval S f) := by
  constructor
  · rintro ⟨h, k, hk, c, hc, rfl⟩
    obtain rfl : k = 0 := Nat.le_zero.mp (by exact_mod_cast hk)
    -- On the disc of `a`, the function is the constant `c (a, 0)`.
    have heval : ⇑(eval S (ofStage S h c)) = (fun a ↦ c (a, 0)) ∘ PadicInt.toZModPow h := by
      funext x
      conv_lhs => rw [← PadicInt.natCast_val_toZModPow_add_mul_snd_discHomeomorph_symm h x]
      rw [eval_ofStage, eval_polynomial_natCast_val_add_mul S ⟨c, hc⟩]
      simp
    rw [heval]
    exact (IsLocallyConstant.of_discrete _).comp_continuous (PadicInt.continuous_toZModPow h)
  · intro hf
    -- A locally constant function is constant on the discs of some level `h`, so it is the
    -- function of the vector of degree `0` carrying its values.
    obtain ⟨h, g, hg⟩ := hf.exists_comp_toZModPow_eq
    let c := (polynomialEquiv (p := p) (h := h) (E := E) S 0).symm fun i ↦ g i.1
    refine ⟨h, 0, le_rfl, c.val, c.property, eval_injective S hpE ?_⟩
    ext x
    rw [← hg]
    conv_lhs => rw [← PadicInt.natCast_val_toZModPow_add_mul_snd_discHomeomorph_symm h x]
    rw [eval_ofStage, eval_polynomial_natCast_val_add_mul]
    simp [c]

section Derivative

variable {𝕜 : Type*} [Field 𝕜] [NeZero (p : 𝕜)] [Module 𝕜 E] [ContinuousConstSMul 𝕜 E]
  [SMulCommClass ℤ_[p] 𝕜 E]

/-- **Derivatives of order greater than the degree vanish.** If `f` is locally polynomial of degree
at most `N < n`, then `f⁽ⁿ⁾ = 0`. -/
theorem iterate_derivative_apply_eq_zero {n : ℕ} (hn : N < n) {f : LocallyAnalytic p 𝕜 E}
    (hf : f ∈ locallyPolynomial p E 𝕜 N) : (derivative 𝕜)^[n] f = 0 := by
  obtain ⟨h, k, hk, c, hc, rfl⟩ := hf
  have hkn : k < n := Nat.cast_lt.mp (hk.trans_lt hn)
  exact iterate_derivative_ofStage_eq_zero 𝕜 fun a j hj ↦
    (mem_polynomialSubmodule 𝕜 c).mp hc a j (hkn.trans_le hj)

variable (𝕜) in
/-- **The kernel of the derivative is the locally polynomial functions of degree `0`.** -/
theorem ker_derivative :
    LinearMap.ker (derivative (p := p) (E := E) 𝕜) = locallyPolynomial p E 𝕜 0 := by
  have hpE := PadicInt.isSMulRegular_natCast_p_of_module (p := p) 𝕜 (M := E)
  refine le_antisymm (fun f hf ↦ ?_) fun f hf ↦ ?_
  · obtain ⟨h, c, rfl⟩ := exists_ofStage 𝕜 f
    rw [LinearMap.mem_ker, derivative_ofStage, ← map_zero (ofStage 𝕜 h)] at hf
    have hc := ofStage_injective 𝕜 hpE h hf
    refine ofStage_mem_locallyPolynomial le_rfl ((mem_polynomialSubmodule 𝕜 c).mpr ?_)
    intro a n hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    -- The coefficient of degree `j` of the derivative is `p⁻ʰ (j + 1) c(a, j + 1)`.
    have hj := DFunLike.congr_fun hc (a, j)
    rw [AnalyticStage.derivative_apply, zero_apply,
      smul_eq_zero_iff_right (inv_ne_zero (pow_ne_zero _ (NeZero.ne _))),
      ← Nat.cast_smul_eq_nsmul ℤ_[p]] at hj
    exact hpE.natCast_of_coprime_isUnit (fun _ ↦ PadicInt.isUnit_natCast_of_coprime)
      j.succ_ne_zero (hj.trans (smul_zero _).symm)
  · rw [LinearMap.mem_ker]
    simpa using iterate_derivative_apply_eq_zero (n := 1) (by simp) hf

variable (𝕜) in
/-- **The kernel of the derivative is the locally constant functions.** A locally analytic
function has derivative zero exactly when it is locally constant. -/
theorem derivative_eq_zero_iff_isLocallyConstant {f : LocallyAnalytic p 𝕜 E} :
    derivative 𝕜 f = 0 ↔ IsLocallyConstant (eval 𝕜 f) := by
  rw [← LinearMap.mem_ker, ker_derivative,
    mem_locallyPolynomial_zero_iff (PadicInt.isSMulRegular_natCast_p_of_module 𝕜)]

end Derivative

end LocallyAnalytic

end TauCeti
