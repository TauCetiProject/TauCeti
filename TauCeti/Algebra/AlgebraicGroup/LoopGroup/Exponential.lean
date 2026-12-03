/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.Nilpotent
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# The exponential of the congruence subgroups of the positive loop group

Let `G` be the affine group over a commutative ring `k` with commutative coordinate Hopf algebra
`H`, and let `R` be a commutative `k`-algebra which is a `ℚ`-algebra, possibly nonreduced. For
`N ≥ 1` the congruence subgroup `K_N(R) ⊆ G(R⟦t⟧)` consists of the positive loops congruent to `1`
modulo `t ^ N`, and the tangent vectors `t ^ N 𝔤_R⟦t⟧` at the identity of `G(R⟦t⟧)` with values in
`(t ^ N)` are the congruence tangent vectors `TauCeti.Bialgebra.congruenceTangent k H (t ^ N)`.

The **exponential** `exp_N : t ^ N 𝔤_R⟦t⟧ → K_N(R)` sends `d` to `exp δ = ∑ δⁿ / n!`, for `δ` the
convolution element of `d`; the series converges `t`-adically because `δⁿ` has values in
`(t ^ (N n))`. It is a bijection, with inverse the logarithm `log g = ∑ (-1)ⁿ⁺¹ (g - 1)ⁿ / n`
(`TauCeti.HopfAlgebra.congruenceLoopExpEquiv`). Modulo `t ^ M` both series are finite, and the
reduction of `exp_N d` is the exponential of the reduction of `d` in `G(R⟦t⟧ ⧸ (t ^ M))`
(`convPostcomp_mkₐ_congruenceLoopExpEquiv_apply`). So all identities are checked at the finite
levels, where the reduced convolution element is nilpotent and the finite exponential and
logarithm of `TauCeti.Bialgebra.toConv_exp_comp_mul'` and `TauCeti.Bialgebra.toConv_log_comp_mul'`
apply.

The exponential is natural in `R` (`mapValue_congruenceLoopExpEquiv`), independent of `N`
(`congruenceLoopExpEquiv_apply_of_le`), takes commuting sums to products
(`congruenceLoopExpEquiv_add`), and has derivative the identity at `0`: `exp_N d` agrees with
`1 + δ` modulo `t ^ (2 N)` (`X_pow_dvd_congruenceLoopExpEquiv_apply_sub`). It is not a group
homomorphism for the additive group: the group law of `K_N(R)` corresponds to the
Baker–Campbell–Hausdorff law on `t ^ N 𝔤_R⟦t⟧`. Characteristic zero is needed: for `G = 𝔾ₘ` the
exponential of the tangent vector `x ↦ t` is the unit `x ↦ ∑ tⁿ / n!`, which does not exist over
`𝔽_p`.

## Main definitions

* `TauCeti.HopfAlgebra.congruenceLoopExpEquiv`: for `N ≠ 0`, the exponential bijection
  `t ^ N 𝔤_R⟦t⟧ ≃ K_N(R)`, whose inverse is the logarithm.

## Main results

* `TauCeti.HopfAlgebra.coeff_congruenceLoopExpEquiv_apply` and
  `TauCeti.HopfAlgebra.coeff_algEquivSelf_congruenceLoopExpEquiv_symm_apply`: the coefficients of
  the exponential and the logarithm are finite partial sums of their series.
* `TauCeti.HopfAlgebra.convPostcomp_mkₐ_congruenceLoopExpEquiv_apply` and
  `TauCeti.HopfAlgebra.convPostcomp_mkₐ_congruenceLoopExpEquiv_symm_apply`: modulo `t ^ M` they are
  the finite exponential and logarithm.
* `TauCeti.HopfAlgebra.mapValue_congruenceLoopExpEquiv`: naturality in the coefficients.
* `TauCeti.HopfAlgebra.X_pow_dvd_congruenceLoopExpEquiv_apply_sub`: the derivative at `0` is the
  identity.

## References

* E. Frenkel, *Langlands correspondence for loop groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.1.
* M. Demazure and P. Gabriel, *Groupes algébriques*, Tome I, North-Holland (1970), Chapitre II,
  §6, no. 3.
-/

public section

open WithConv PowerSeries Finset
open scoped PowerSeries Nat

namespace TauCeti.HopfAlgebra

open _root_.TauCeti.Bialgebra

variable {k H R : Type*} [CommRing k] [CommRing H] [_root_.HopfAlgebra k H] [CommRing R]
  [Algebra k R]

section Levels

/-- A power series is determined by its reductions modulo all powers of `t`. -/
private theorem eq_of_forall_mk_span_X_pow_eq {p q : R⟦X⟧}
    (h : ∀ M, Ideal.Quotient.mk (Ideal.span {(X : R⟦X⟧) ^ M}) p =
      Ideal.Quotient.mk (Ideal.span {(X : R⟦X⟧) ^ M}) q) : p = q :=
  eq_of_forall_X_pow_dvd_sub fun n => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (h (n + 1)))

/-- The `n`-th convolution power of a linear map with values in `(t ^ a)` has values in
`(t ^ (a * n))`. -/
private theorem X_pow_dvd_convPow_apply {γ : WithConv (H →ₗ[k] R⟦X⟧)} {a : ℕ}
    (hγ : ∀ h, X ^ a ∣ γ.ofConv h) (n : ℕ) (h : H) : X ^ (a * n) ∣ (γ ^ n).ofConv h := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hmem := LinearMap.convPow_apply_mem_pow
    (M := (Ideal.span {(X : R⟦X⟧) ^ a}).restrictScalars k)
    (fun h => Ideal.mem_span_singleton.2 (hγ h)) n h
  rwa [← Submodule.restrictScalars_pow hn.ne', Ideal.span_singleton_pow,
    Submodule.restrictScalars_mem, Ideal.mem_span_singleton, ← pow_mul] at hmem

/-- The `n`-th convolution power of a linear map with values in `(t)` has values in `(t ^ n)`. -/
private theorem X_pow_dvd_convPow_apply_of_X_dvd {γ : WithConv (H →ₗ[k] R⟦X⟧)}
    (hγ : ∀ h, X ∣ γ.ofConv h) (n : ℕ) (h : H) : X ^ n ∣ (γ ^ n).ofConv h := by
  simpa using X_pow_dvd_convPow_apply (a := 1) (by simpa using hγ) n h

/-- Reduction modulo `t ^ M` kills a linear map with values in `(t ^ M)`. -/
private theorem convPostcomp_mkₐ_eq_zero_of_X_pow_dvd {M : ℕ} {f : WithConv (H →ₗ[k] R⟦X⟧)}
    (hf : ∀ h, X ^ M ∣ f.ofConv h) :
    (Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})).convPostcomp f = 0 := by
  ext h
  simpa [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] using hf h

/-- A linear map killed by reduction modulo `t ^ M` has values in `(t ^ M)`. -/
private theorem X_pow_dvd_of_convPostcomp_mkₐ_eq_zero {M : ℕ} {f : WithConv (H →ₗ[k] R⟦X⟧)}
    (hf : (Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})).convPostcomp f = 0) (h : H) :
    X ^ M ∣ f.ofConv h := by
  simpa [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] using
    congrArg (fun F => F.ofConv h) hf

/-- Modulo `t ^ M`, a linear map with values in `(t)` has vanishing `M`-th convolution power. -/
private theorem convPostcomp_mkₐ_pow_eq_zero {γ : WithConv (H →ₗ[k] R⟦X⟧)}
    (hγ : ∀ h, X ∣ γ.ofConv h) (M : ℕ) :
    (Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})).convPostcomp γ ^ M = 0 := by
  rw [← map_pow]
  exact convPostcomp_mkₐ_eq_zero_of_X_pow_dvd (X_pow_dvd_convPow_apply_of_X_dvd hγ M)

/-- A linear map is determined by its reductions modulo all powers of `t`. -/
private theorem eq_of_forall_convPostcomp_mkₐ_eq {f f' : WithConv (H →ₗ[k] R⟦X⟧)}
    (h : ∀ M, (Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})).convPostcomp f =
      (Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})).convPostcomp f') : f = f' := by
  ext a : 2
  refine eq_of_forall_mk_span_X_pow_eq fun M => ?_
  simpa using congrArg (fun F => F.ofConv a) (h M)

end Levels

section Series

variable [Algebra ℚ R]

/-- The partial sum `∑_{n < M} cₙ γⁿ` in the convolution algebra. -/
private noncomputable def convPartialSum (c : ℕ → ℚ) (γ : WithConv (H →ₗ[k] R⟦X⟧)) (M : ℕ) :
    WithConv (H →ₗ[k] R⟦X⟧) :=
  ∑ n ∈ range M, c n • γ ^ n

/-- The series `∑ cₙ γⁿ`, taking its `m`-th coefficient from the partial sum up to `n = m`. For
`γ` with values in `(t)` this is the `t`-adic limit of the partial sums. -/
private noncomputable def convSeries (c : ℕ → ℚ) (γ : WithConv (H →ₗ[k] R⟦X⟧)) :
    WithConv (H →ₗ[k] R⟦X⟧) :=
  toConv
    { toFun h := PowerSeries.mk fun m => coeff m ((convPartialSum c γ (m + 1)).ofConv h)
      map_add' a b := by ext m; simp
      map_smul' r a := by ext m; simp }

private theorem coeff_convSeries (c : ℕ → ℚ) (γ : WithConv (H →ₗ[k] R⟦X⟧)) (m : ℕ) (h : H) :
    coeff m ((convSeries c γ).ofConv h) = coeff m ((convPartialSum c γ (m + 1)).ofConv h) := by
  simp [convSeries]

/-- For `γ` with values in `(t)`, the `m`-th coefficient of a partial sum stabilizes once the
sum contains the term `n = m`. -/
private theorem coeff_convPartialSum_of_lt (c : ℕ → ℚ) {γ : WithConv (H →ₗ[k] R⟦X⟧)}
    (hγ : ∀ h, X ∣ γ.ofConv h) {m M : ℕ} (hmM : m < M) (h : H) :
    coeff m ((convPartialSum c γ M).ofConv h) =
      coeff m ((convPartialSum c γ (m + 1)).ofConv h) := by
  induction M, Nat.succ_le_of_lt hmM using Nat.le_induction with
  | base => rfl
  | succ M hM ih =>
    have hcoeff : coeff m ((γ ^ M).ofConv h) = 0 :=
      (X_pow_dvd_iff.1 (X_pow_dvd_convPow_apply_of_X_dvd hγ M h)) m (by omega)
    rw [← ih (by omega), convPartialSum, convPartialSum, sum_range_succ, ofConv_add,
      LinearMap.add_apply, map_add, ofConv_smul, LinearMap.smul_apply, coeff_smul, hcoeff,
      smul_zero, add_zero]

/-- **Truncation of the series.** Modulo `t ^ M`, the series `∑ cₙ γⁿ` of a linear map with
values in `(t)` is its partial sum `∑_{n < M} cₙ γⁿ`. -/
private theorem convPostcomp_mkₐ_convSeries (c : ℕ → ℚ) {γ : WithConv (H →ₗ[k] R⟦X⟧)}
    (hγ : ∀ h, X ∣ γ.ofConv h) (M : ℕ) :
    (Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})).convPostcomp (convSeries c γ) =
      ∑ n ∈ range M,
        c n • (Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})).convPostcomp γ ^ n := by
  have hsum : ∑ n ∈ range M,
      c n • (Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})).convPostcomp γ ^ n =
        (Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})).convPostcomp
          (convPartialSum c γ M) := by
    simp [convPartialSum, map_sum, map_rat_smul]
  rw [hsum, ← sub_eq_zero, ← map_sub]
  refine convPostcomp_mkₐ_eq_zero_of_X_pow_dvd fun h => X_pow_dvd_iff.2 fun m hm => ?_
  rw [ofConv_sub, LinearMap.sub_apply, map_sub, coeff_convSeries,
    coeff_convPartialSum_of_lt c hγ hm, sub_self]

end Series

section Exp

variable [Algebra ℚ R]

omit [Algebra ℚ R] in
/-- The convolution element of a congruence tangent vector of level `t ^ N`, `N ≠ 0`, has values
in `(t)`. -/
private theorem X_dvd_of_mem_congruenceTangent {N : ℕ} (hN : N ≠ 0)
    {d : Derivation k H (CounitAlgebra k H R⟦X⟧)}
    (hd : d ∈ congruenceTangent k H (Ideal.span {(X : R⟦X⟧) ^ N})) (h : H) :
    X ∣ (toConv ((CounitAlgebra.algEquivSelf k H R⟦X⟧).toLinearMap ∘ₗ
      (d : H →ₗ[k] CounitAlgebra k H R⟦X⟧))).ofConv h :=
  (dvd_pow_self X hN).trans (Ideal.mem_span_singleton.1 (mem_congruenceTangent_iff.1 hd h))

omit [Algebra ℚ R] in
/-- For a point congruent to `1` modulo `t ^ N`, `N ≠ 0`, the linear map `g - 1` has values in
`(t)`. -/
private theorem X_dvd_of_mem_congruenceSubgroup {N : ℕ} (hN : N ≠ 0)
    {g : WithConv (H →ₐ[k] R⟦X⟧)}
    (hg : g ∈ congruenceSubgroup k H (Ideal.span {(X : R⟦X⟧) ^ N})) (h : H) :
    X ∣ (toConv g.ofConv.toLinearMap - 1).ofConv h :=
  (dvd_pow_self X hN).trans (Ideal.mem_span_singleton.1 (by
    simpa using mem_congruenceSubgroup_iff.1 hg h))

omit [Algebra ℚ R] in
/-- Reduction modulo `t ^ M` of the convolution element of a tangent vector is the convolution
element of the reduced tangent vector. -/
private theorem convPostcomp_toConv_algEquivSelf_comp (M : ℕ)
    (d : Derivation k H (CounitAlgebra k H R⟦X⟧)) :
    (Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})).convPostcomp
        (toConv ((CounitAlgebra.algEquivSelf k H R⟦X⟧).toLinearMap ∘ₗ
          (d : H →ₗ[k] CounitAlgebra k H R⟦X⟧))) =
      toConv ((CounitAlgebra.algEquivSelf k H
          (R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧) ^ M})).toLinearMap ∘ₗ
        ((Derivation.mapValue (Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})) d :
            Derivation k H (CounitAlgebra k H (R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧) ^ M}))) :
          H →ₗ[k] CounitAlgebra k H (R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧) ^ M}))) := by
  ext a
  simpa using (CounitAlgebra.algEquivSelf_apply k H _ _).symm

omit [Algebra ℚ R] in
/-- The Leibniz rule for the reduction modulo `t ^ M` of a tangent vector. -/
private theorem convPostcomp_toConv_algEquivSelf_comp_mul' (M : ℕ)
    (d : Derivation k H (CounitAlgebra k H R⟦X⟧)) :
    toConv (((Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})).convPostcomp
        (toConv ((CounitAlgebra.algEquivSelf k H R⟦X⟧).toLinearMap ∘ₗ
          (d : H →ₗ[k] CounitAlgebra k H R⟦X⟧)))).ofConv ∘ₗ LinearMap.mul' k H) =
      mulTensor 1 ((Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})).convPostcomp
          (toConv ((CounitAlgebra.algEquivSelf k H R⟦X⟧).toLinearMap ∘ₗ
            (d : H →ₗ[k] CounitAlgebra k H R⟦X⟧)))) +
        mulTensor ((Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})).convPostcomp
          (toConv ((CounitAlgebra.algEquivSelf k H R⟦X⟧).toLinearMap ∘ₗ
            (d : H →ₗ[k] CounitAlgebra k H R⟦X⟧)))) 1 := by
  rw [convPostcomp_toConv_algEquivSelf_comp, ← Derivation.toConv_algEquivSelf_comp_comp_mul',
    ofConv_toConv, LinearMap.comp_assoc]

/-- The exponential series of a tangent vector whose convolution element `δ` has values in `(t)`.
-/
private noncomputable def expSeries (δ : WithConv (H →ₗ[k] R⟦X⟧)) : WithConv (H →ₗ[k] R⟦X⟧) :=
  convSeries (fun n => (n ! : ℚ)⁻¹) δ

/-- Modulo `t ^ M`, the exponential series is the finite exponential. -/
private theorem convPostcomp_mkₐ_expSeries {δ : WithConv (H →ₗ[k] R⟦X⟧)}
    (hδ : ∀ h, X ∣ δ.ofConv h) (M : ℕ) :
    (Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})).convPostcomp (expSeries δ) =
      IsNilpotent.exp ((Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})).convPostcomp δ) := by
  rw [expSeries, convPostcomp_mkₐ_convSeries _ hδ, IsNilpotent.exp_eq_sum
    (convPostcomp_mkₐ_pow_eq_zero hδ M)]

/-- The logarithm series of a point `g`, in terms of `γ = g - 1` with values in `(t)`. -/
private noncomputable def logSeries (γ : WithConv (H →ₗ[k] R⟦X⟧)) : WithConv (H →ₗ[k] R⟦X⟧) :=
  convSeries (fun n => (-1 : ℚ) ^ (n + 1) / n) γ

/-- Modulo `t ^ M`, the logarithm series of `g` is the finite logarithm. -/
private theorem convPostcomp_mkₐ_logSeries {g : WithConv (H →ₗ[k] R⟦X⟧)}
    (hg : ∀ h, X ∣ (g - 1).ofConv h) (M : ℕ) :
    (Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})).convPostcomp (logSeries (g - 1)) =
      IsNilpotent.log ((Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})).convPostcomp g) := by
  have hpow := convPostcomp_mkₐ_pow_eq_zero hg M
  rw [map_sub, map_one] at hpow
  rw [logSeries, convPostcomp_mkₐ_convSeries _ hg, IsNilpotent.log_eq_sum hpow, map_sub, map_one]

/-- The exponential of a tangent vector whose convolution element has values in `(t)`, a point
of `G(R⟦t⟧)`. Multiplicativity and unitality hold modulo every power of `t`. -/
private noncomputable def expLoop (d : Derivation k H (CounitAlgebra k H R⟦X⟧))
    (hd : ∀ h, X ∣ (toConv ((CounitAlgebra.algEquivSelf k H R⟦X⟧).toLinearMap ∘ₗ
      (d : H →ₗ[k] CounitAlgebra k H R⟦X⟧))).ofConv h) :
    WithConv (H →ₐ[k] R⟦X⟧) :=
  toConv (AlgHom.ofLinearMap
    (expSeries (toConv ((CounitAlgebra.algEquivSelf k H R⟦X⟧).toLinearMap ∘ₗ
      (d : H →ₗ[k] CounitAlgebra k H R⟦X⟧)))).ofConv
    (eq_of_forall_mk_span_X_pow_eq fun M => by
      have hnil : IsNilpotent ((Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})).convPostcomp
          (toConv ((CounitAlgebra.algEquivSelf k H R⟦X⟧).toLinearMap ∘ₗ
            (d : H →ₗ[k] CounitAlgebra k H R⟦X⟧)))) :=
        ⟨M, convPostcomp_mkₐ_pow_eq_zero hd M⟩
      have h := ofConv_exp_apply_one hnil (convPostcomp_toConv_algEquivSelf_comp_mul' M d)
      rw [← convPostcomp_mkₐ_expSeries hd] at h
      simpa using h)
    fun a b => eq_of_forall_mk_span_X_pow_eq fun M => by
      have hnil : IsNilpotent ((Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})).convPostcomp
          (toConv ((CounitAlgebra.algEquivSelf k H R⟦X⟧).toLinearMap ∘ₗ
            (d : H →ₗ[k] CounitAlgebra k H R⟦X⟧)))) :=
        ⟨M, convPostcomp_mkₐ_pow_eq_zero hd M⟩
      have h := congrArg (fun F => F.ofConv (a ⊗ₜ[k] b))
        (toConv_exp_comp_mul' hnil (convPostcomp_toConv_algEquivSelf_comp_mul' M d))
      rw [← convPostcomp_mkₐ_expSeries hd] at h
      simpa using h)

private theorem toConv_expLoop (d : Derivation k H (CounitAlgebra k H R⟦X⟧))
    (hd : ∀ h, X ∣ (toConv ((CounitAlgebra.algEquivSelf k H R⟦X⟧).toLinearMap ∘ₗ
      (d : H →ₗ[k] CounitAlgebra k H R⟦X⟧))).ofConv h) :
    toConv (expLoop d hd).ofConv.toLinearMap =
      expSeries (toConv ((CounitAlgebra.algEquivSelf k H R⟦X⟧).toLinearMap ∘ₗ
        (d : H →ₗ[k] CounitAlgebra k H R⟦X⟧))) :=
  rfl

/-- The logarithm of a point `g` with `g - 1` valued in `(t)`, a tangent vector. The Leibniz rule
holds modulo every power of `t`. -/
private noncomputable def logLoop (g : WithConv (H →ₐ[k] R⟦X⟧))
    (hg : ∀ h, X ∣ (toConv g.ofConv.toLinearMap - 1).ofConv h) :
    Derivation k H (CounitAlgebra k H R⟦X⟧) :=
  have hlevel : ∀ M a b,
      Ideal.Quotient.mk (Ideal.span {(X : R⟦X⟧) ^ M})
          ((logSeries (toConv g.ofConv.toLinearMap - 1)).ofConv (a * b)) =
        Ideal.Quotient.mk (Ideal.span {(X : R⟦X⟧) ^ M})
          (algebraMap k R⟦X⟧ (Coalgebra.counit a) *
              (logSeries (toConv g.ofConv.toLinearMap - 1)).ofConv b +
            algebraMap k R⟦X⟧ (Coalgebra.counit b) *
              (logSeries (toConv g.ofConv.toLinearMap - 1)).ofConv a) := fun M a b => by
    have hnil : IsNilpotent
        ((Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})).convPostcomp
          (toConv g.ofConv.toLinearMap) - 1) := by
      refine ⟨M, ?_⟩
      have := convPostcomp_mkₐ_pow_eq_zero hg M
      rwa [map_sub, map_one] at this
    have h := congrArg (fun F => F.ofConv (a ⊗ₜ[k] b))
      (toConv_log_comp_mul' hnil (AlgHom.toConv_toLinearMap_comp_mul'
        ((Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})).comp g.ofConv)))
    rw [← convPostcomp_mkₐ_logSeries hg] at h
    simp only [AlgHom.convPostcomp_apply_ofConv, LinearMap.comp_apply, LinearMap.mul'_apply,
      ofConv_add, LinearMap.add_apply, mulTensor_apply_tmul, LinearMap.convOne_apply,
      AlgHom.toLinearMap_apply] at h
    rw [← Ideal.Quotient.mkₐ_eq_mk k, h]
    simp only [map_add, map_mul, AlgHom.commutes]
    ring
  { toLinearMap := (CounitAlgebra.algEquivSelf k H R⟦X⟧).symm.toLinearMap ∘ₗ
      (logSeries (toConv g.ofConv.toLinearMap - 1)).ofConv
    map_one_eq_zero' := by
      rw [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, EmbeddingLike.map_eq_zero_iff]
      refine eq_of_forall_mk_span_X_pow_eq fun M => ?_
      have h := hlevel M 1 1
      simp only [mul_one, Bialgebra.counit_one, map_one, one_mul, map_add] at h
      rw [map_zero]
      linear_combination -h
    leibniz' a b := by
      apply (CounitAlgebra.algEquivSelf k H R⟦X⟧).injective
      simp only [LinearMap.coe_comp, Function.comp_apply, AlgEquiv.toLinearMap_apply, map_add,
        CounitAlgebra.algEquivSelf_smul, AlgEquiv.apply_symm_apply]
      exact eq_of_forall_mk_span_X_pow_eq fun M => hlevel M a b }

private theorem toConv_logLoop (g : WithConv (H →ₐ[k] R⟦X⟧))
    (hg : ∀ h, X ∣ (toConv g.ofConv.toLinearMap - 1).ofConv h) :
    toConv ((CounitAlgebra.algEquivSelf k H R⟦X⟧).toLinearMap ∘ₗ
        (logLoop g hg : H →ₗ[k] CounitAlgebra k H R⟦X⟧)) =
      logSeries (toConv g.ofConv.toLinearMap - 1) := by
  refine ofConv_injective (LinearMap.ext fun a => ?_)
  simp only [logLoop, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply]

/-- Modulo `t ^ M`, `expLoop` is the finite exponential of the reduced tangent vector. -/
private theorem convPostcomp_mkₐ_toConv_expLoop (d : Derivation k H (CounitAlgebra k H R⟦X⟧))
    (hd : ∀ h, X ∣ (toConv ((CounitAlgebra.algEquivSelf k H R⟦X⟧).toLinearMap ∘ₗ
      (d : H →ₗ[k] CounitAlgebra k H R⟦X⟧))).ofConv h) (M : ℕ) :
    (Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})).convPostcomp
        (toConv (expLoop d hd).ofConv.toLinearMap) =
      IsNilpotent.exp ((Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})).convPostcomp
        (toConv ((CounitAlgebra.algEquivSelf k H R⟦X⟧).toLinearMap ∘ₗ
          (d : H →ₗ[k] CounitAlgebra k H R⟦X⟧)))) := by
  rw [toConv_expLoop, convPostcomp_mkₐ_expSeries hd]

/-- Modulo `t ^ M`, `logLoop` is the finite logarithm of the reduced point. -/
private theorem convPostcomp_mkₐ_toConv_logLoop (g : WithConv (H →ₐ[k] R⟦X⟧))
    (hg : ∀ h, X ∣ (toConv g.ofConv.toLinearMap - 1).ofConv h) (M : ℕ) :
    (Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})).convPostcomp
        (toConv ((CounitAlgebra.algEquivSelf k H R⟦X⟧).toLinearMap ∘ₗ
          (logLoop g hg : H →ₗ[k] CounitAlgebra k H R⟦X⟧))) =
      IsNilpotent.log ((Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})).convPostcomp
        (toConv g.ofConv.toLinearMap)) := by
  rw [toConv_logLoop, convPostcomp_mkₐ_logSeries hg]

omit [Algebra ℚ R] in
/-- A point of `G(R⟦t⟧)` is determined by its reductions modulo all powers of `t`. -/
private theorem point_eq_of_forall_convPostcomp_mkₐ_eq {g g' : WithConv (H →ₐ[k] R⟦X⟧)}
    (h : ∀ M, (Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})).convPostcomp
        (toConv g.ofConv.toLinearMap) =
      (Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})).convPostcomp
        (toConv g'.ofConv.toLinearMap)) : g = g' :=
  ofConv_injective (AlgHom.toLinearMap_injective
    (congrArg ofConv (eq_of_forall_convPostcomp_mkₐ_eq h)))

omit [Algebra ℚ R] in
/-- A tangent vector with values in `R⟦t⟧` is determined by its reductions modulo all powers of
`t`. -/
private theorem derivation_eq_of_forall_convPostcomp_mkₐ_eq
    {d d' : Derivation k H (CounitAlgebra k H R⟦X⟧)}
    (h : ∀ M, (Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})).convPostcomp
        (toConv ((CounitAlgebra.algEquivSelf k H R⟦X⟧).toLinearMap ∘ₗ
          (d : H →ₗ[k] CounitAlgebra k H R⟦X⟧))) =
      (Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})).convPostcomp
        (toConv ((CounitAlgebra.algEquivSelf k H R⟦X⟧).toLinearMap ∘ₗ
          (d' : H →ₗ[k] CounitAlgebra k H R⟦X⟧)))) : d = d' :=
  Derivation.ext fun a => (CounitAlgebra.algEquivSelf k H R⟦X⟧).injective
    (LinearMap.congr_fun (congrArg ofConv (eq_of_forall_convPostcomp_mkₐ_eq h)) a)

variable {N : ℕ}

/-- The exponential of a congruence tangent vector of level `t ^ N` is congruent to `1` modulo
`t ^ N`: modulo `t ^ N` the tangent vector vanishes, so its exponential is `1`. -/
private theorem expLoop_mem (hN : N ≠ 0) {d : Derivation k H (CounitAlgebra k H R⟦X⟧)}
    (hd : d ∈ congruenceTangent k H (Ideal.span {(X : R⟦X⟧) ^ N})) :
    expLoop d (X_dvd_of_mem_congruenceTangent hN hd) ∈
      congruenceSubgroup k H (Ideal.span {(X : R⟦X⟧) ^ N}) := by
  have h0 := convPostcomp_mkₐ_eq_zero_of_X_pow_dvd (M := N) (f := toConv
    ((CounitAlgebra.algEquivSelf k H R⟦X⟧).toLinearMap ∘ₗ (d : H →ₗ[k] CounitAlgebra k H R⟦X⟧)))
    fun h => Ideal.mem_span_singleton.1 (mem_congruenceTangent_iff.1 hd h)
  refine mem_congruenceSubgroup_iff.2 fun h => Ideal.mem_span_singleton.2 ?_
  have hdvd := X_pow_dvd_of_convPostcomp_mkₐ_eq_zero (M := N)
    (f := toConv (expLoop d (X_dvd_of_mem_congruenceTangent hN hd)).ofConv.toLinearMap - 1) (by
      rw [map_sub, map_one, convPostcomp_mkₐ_toConv_expLoop, h0, IsNilpotent.exp_zero,
        sub_self]) h
  simpa using hdvd

/-- The logarithm of a point congruent to `1` modulo `t ^ N` has values in `(t ^ N)`: modulo
`t ^ N` the point is `1`, so its logarithm vanishes. -/
private theorem logLoop_mem (hN : N ≠ 0) {g : WithConv (H →ₐ[k] R⟦X⟧)}
    (hg : g ∈ congruenceSubgroup k H (Ideal.span {(X : R⟦X⟧) ^ N})) :
    logLoop g (X_dvd_of_mem_congruenceSubgroup hN hg) ∈
      congruenceTangent k H (Ideal.span {(X : R⟦X⟧) ^ N}) := by
  have h1 := convPostcomp_mkₐ_eq_zero_of_X_pow_dvd (M := N)
    (f := toConv g.ofConv.toLinearMap - 1) fun h => Ideal.mem_span_singleton.1 (by
      simpa using mem_congruenceSubgroup_iff.1 hg h)
  rw [map_sub, map_one, sub_eq_zero] at h1
  refine mem_congruenceTangent_iff.2 fun h => Ideal.mem_span_singleton.2 ?_
  have hdvd := X_pow_dvd_of_convPostcomp_mkₐ_eq_zero (M := N) (f := toConv
    ((CounitAlgebra.algEquivSelf k H R⟦X⟧).toLinearMap ∘ₗ
      (logLoop g (X_dvd_of_mem_congruenceSubgroup hN hg) : H →ₗ[k] CounitAlgebra k H R⟦X⟧)))
    (by rw [convPostcomp_mkₐ_toConv_logLoop, h1, IsNilpotent.log_one]) h
  exact hdvd

variable (k H R) in
/-- **The exponential of the congruence subgroup `K_N` of the positive loop group.** For `N ≠ 0`
and a commutative `ℚ`-algebra `R`, the exponential `d ↦ exp δ = ∑ δⁿ / n!`, a `t`-adically
convergent series in the convolution algebra of linear maps `H → R⟦t⟧`, is a bijection from the
tangent vectors `t ^ N 𝔤_R⟦t⟧` with values in `(t ^ N)` onto the congruence subgroup `K_N(R)` of
`G(R⟦t⟧)`. Its inverse is the logarithm `g ↦ ∑ (-1)ⁿ⁺¹ (g - 1)ⁿ / n`. -/
noncomputable def congruenceLoopExpEquiv (hN : N ≠ 0) :
    congruenceTangent k H (Ideal.span {(X : R⟦X⟧) ^ N}) ≃
      congruenceSubgroup k H (Ideal.span {(X : R⟦X⟧) ^ N}) where
  toFun d := ⟨_, expLoop_mem hN d.property⟩
  invFun g := ⟨_, logLoop_mem hN g.property⟩
  left_inv d := Subtype.ext <| derivation_eq_of_forall_convPostcomp_mkₐ_eq fun M => by
    have hnil : IsNilpotent ((Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})).convPostcomp
        (toConv ((CounitAlgebra.algEquivSelf k H R⟦X⟧).toLinearMap ∘ₗ
          ((d : Derivation k H (CounitAlgebra k H R⟦X⟧)) :
            H →ₗ[k] CounitAlgebra k H R⟦X⟧)))) :=
      ⟨M, convPostcomp_mkₐ_pow_eq_zero (X_dvd_of_mem_congruenceTangent hN d.property) M⟩
    rw [convPostcomp_mkₐ_toConv_logLoop, convPostcomp_mkₐ_toConv_expLoop,
      IsNilpotent.log_exp hnil]
  right_inv g := Subtype.ext <| point_eq_of_forall_convPostcomp_mkₐ_eq fun M => by
    have hnil : IsNilpotent ((Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})).convPostcomp
        (toConv (g : WithConv (H →ₐ[k] R⟦X⟧)).ofConv.toLinearMap) - 1) := by
      refine ⟨M, ?_⟩
      have := convPostcomp_mkₐ_pow_eq_zero (X_dvd_of_mem_congruenceSubgroup hN g.property) M
      rwa [map_sub, map_one] at this
    rw [convPostcomp_mkₐ_toConv_expLoop, convPostcomp_mkₐ_toConv_logLoop,
      IsNilpotent.exp_log hnil]

/-- **The exponential series.** The `m`-th coefficient of the exponential of a congruence tangent
vector `d` is that of the partial sum `∑_{n ≤ m} δⁿ / n!`, for `δ` the convolution element of
`d`; the remaining terms of the series have values in `(t ^ (m + 1))`. -/
theorem coeff_congruenceLoopExpEquiv_apply (hN : N ≠ 0)
    (d : congruenceTangent k H (Ideal.span {(X : R⟦X⟧) ^ N})) (m : ℕ) (h : H) :
    coeff m ((congruenceLoopExpEquiv k H R hN d : WithConv (H →ₐ[k] R⟦X⟧)).ofConv h) =
      coeff m ((∑ n ∈ range (m + 1), (n ! : ℚ)⁻¹ •
        toConv ((CounitAlgebra.algEquivSelf k H R⟦X⟧).toLinearMap ∘ₗ
          ((d : Derivation k H (CounitAlgebra k H R⟦X⟧)) :
            H →ₗ[k] CounitAlgebra k H R⟦X⟧)) ^ n).ofConv h) :=
  coeff_convSeries _ _ m h

/-- **The logarithm series.** The `m`-th coefficient of the logarithm of a point `g ∈ K_N(R)` is
that of the partial sum `∑_{n ≤ m} (-1)ⁿ⁺¹ (g - 1)ⁿ / n`. -/
theorem coeff_algEquivSelf_congruenceLoopExpEquiv_symm_apply (hN : N ≠ 0)
    (g : congruenceSubgroup k H (Ideal.span {(X : R⟦X⟧) ^ N})) (m : ℕ) (h : H) :
    coeff m (CounitAlgebra.algEquivSelf k H R⟦X⟧
        (((congruenceLoopExpEquiv k H R hN).symm g : Derivation k H (CounitAlgebra k H R⟦X⟧)) h)) =
      coeff m ((∑ n ∈ range (m + 1), ((-1 : ℚ) ^ (n + 1) / n) •
        (toConv (g : WithConv (H →ₐ[k] R⟦X⟧)).ofConv.toLinearMap - 1) ^ n).ofConv h) := by
  have := congrArg (fun F => coeff m (F.ofConv h)) (toConv_logLoop _
    (X_dvd_of_mem_congruenceSubgroup hN g.property))
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, Derivation.coeFn_coe] at this
  exact this.trans (coeff_convSeries _ _ m h)

/-- **Reduction of the exponential.** Modulo `t ^ M`, the exponential of a congruence tangent
vector is the finite exponential of its reduction, in the convolution algebra of linear maps
`H → R⟦t⟧ ⧸ (t ^ M)`. -/
theorem convPostcomp_mkₐ_congruenceLoopExpEquiv_apply (hN : N ≠ 0)
    (d : congruenceTangent k H (Ideal.span {(X : R⟦X⟧) ^ N})) (M : ℕ) :
    (Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})).convPostcomp
        (toConv (congruenceLoopExpEquiv k H R hN d : WithConv (H →ₐ[k] R⟦X⟧)).ofConv.toLinearMap) =
      IsNilpotent.exp ((Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})).convPostcomp
        (toConv ((CounitAlgebra.algEquivSelf k H R⟦X⟧).toLinearMap ∘ₗ
          ((d : Derivation k H (CounitAlgebra k H R⟦X⟧)) :
            H →ₗ[k] CounitAlgebra k H R⟦X⟧)))) :=
  convPostcomp_mkₐ_toConv_expLoop _ (X_dvd_of_mem_congruenceTangent hN d.property) M

/-- **Reduction of the logarithm.** Modulo `t ^ M`, the logarithm of a point of `K_N(R)` is the
finite logarithm of its reduction. -/
theorem convPostcomp_mkₐ_congruenceLoopExpEquiv_symm_apply (hN : N ≠ 0)
    (g : congruenceSubgroup k H (Ideal.span {(X : R⟦X⟧) ^ N})) (M : ℕ) :
    (Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})).convPostcomp
        (toConv ((CounitAlgebra.algEquivSelf k H R⟦X⟧).toLinearMap ∘ₗ
          (((congruenceLoopExpEquiv k H R hN).symm g : Derivation k H (CounitAlgebra k H R⟦X⟧)) :
            H →ₗ[k] CounitAlgebra k H R⟦X⟧))) =
      IsNilpotent.log ((Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})).convPostcomp
        (toConv (g : WithConv (H →ₐ[k] R⟦X⟧)).ofConv.toLinearMap)) :=
  convPostcomp_mkₐ_toConv_logLoop _ (X_dvd_of_mem_congruenceSubgroup hN g.property) M

/-- **Compatibility in `N`.** The exponential does not depend on the level: on `t ^ N' 𝔤_R⟦t⟧`
with `N ≤ N'`, the exponential for `K_N'` is that for `K_N`. -/
theorem congruenceLoopExpEquiv_apply_of_le {N' : ℕ} (hN : N ≠ 0) (hN' : N' ≠ 0) (hNN' : N ≤ N')
    (d : congruenceTangent k H (Ideal.span {(X : R⟦X⟧) ^ N'})) :
    (congruenceLoopExpEquiv k H R hN' d : WithConv (H →ₐ[k] R⟦X⟧)) =
      congruenceLoopExpEquiv k H R hN ⟨d, congruenceTangent_mono
        (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow X hNN')) d.property⟩ :=
  (rfl)

/-- The exponential of the zero tangent vector is the identity loop. -/
@[simp]
theorem congruenceLoopExpEquiv_zero (hN : N ≠ 0) :
    (congruenceLoopExpEquiv k H R hN 0 : WithConv (H →ₐ[k] R⟦X⟧)) = 1 := by
  refine point_eq_of_forall_convPostcomp_mkₐ_eq fun M => ?_
  rw [convPostcomp_mkₐ_congruenceLoopExpEquiv_apply, AlgHom.toLinearMap_convOne, map_one,
    ZeroMemClass.coe_zero, Derivation.coe_zero_linearMap, LinearMap.comp_zero, toConv_zero,
    map_zero, IsNilpotent.exp_zero]

/-- **The exponential takes commuting sums to products.** If the convolution elements of two
tangent vectors in `t ^ N 𝔤_R⟦t⟧` commute, for instance when `G` is commutative or when they are
multiples of one tangent vector, the exponential of their sum is the product of their
exponentials. -/
theorem congruenceLoopExpEquiv_add (hN : N ≠ 0)
    {d d' : congruenceTangent k H (Ideal.span {(X : R⟦X⟧) ^ N})}
    (hdd' : Commute (toConv ((CounitAlgebra.algEquivSelf k H R⟦X⟧).toLinearMap ∘ₗ
        ((d : Derivation k H (CounitAlgebra k H R⟦X⟧)) : H →ₗ[k] CounitAlgebra k H R⟦X⟧)))
      (toConv ((CounitAlgebra.algEquivSelf k H R⟦X⟧).toLinearMap ∘ₗ
        ((d' : Derivation k H (CounitAlgebra k H R⟦X⟧)) : H →ₗ[k] CounitAlgebra k H R⟦X⟧)))) :
    (congruenceLoopExpEquiv k H R hN (d + d') : WithConv (H →ₐ[k] R⟦X⟧)) =
      congruenceLoopExpEquiv k H R hN d * congruenceLoopExpEquiv k H R hN d' := by
  refine point_eq_of_forall_convPostcomp_mkₐ_eq fun M => ?_
  rw [AlgHom.toLinearMap_convMul, map_mul, convPostcomp_mkₐ_congruenceLoopExpEquiv_apply,
    convPostcomp_mkₐ_congruenceLoopExpEquiv_apply, convPostcomp_mkₐ_congruenceLoopExpEquiv_apply,
    Submodule.coe_add, Derivation.coe_add_linearMap, LinearMap.comp_add, toConv_add, map_add,
    IsNilpotent.exp_add_of_commute (hdd'.map _)
      ⟨M, convPostcomp_mkₐ_pow_eq_zero (X_dvd_of_mem_congruenceTangent hN d.property) M⟩
      ⟨M, convPostcomp_mkₐ_pow_eq_zero (X_dvd_of_mem_congruenceTangent hN d'.property) M⟩]

/-- **The derivative of the exponential at `0` is the identity.** The exponential of a tangent
vector `d ∈ t ^ N 𝔤_R⟦t⟧` agrees with `1 + δ` modulo `t ^ (2 N)`, for `δ` the convolution element
of `d`. -/
theorem X_pow_dvd_congruenceLoopExpEquiv_apply_sub (hN : N ≠ 0)
    (d : congruenceTangent k H (Ideal.span {(X : R⟦X⟧) ^ N})) (h : H) :
    X ^ (2 * N) ∣ (congruenceLoopExpEquiv k H R hN d : WithConv (H →ₐ[k] R⟦X⟧)).ofConv h -
      algebraMap k R⟦X⟧ (Coalgebra.counit h) -
        CounitAlgebra.algEquivSelf k H R⟦X⟧ ((d : Derivation k H (CounitAlgebra k H R⟦X⟧)) h) := by
  set δ := toConv ((CounitAlgebra.algEquivSelf k H R⟦X⟧).toLinearMap ∘ₗ
    ((d : Derivation k H (CounitAlgebra k H R⟦X⟧)) : H →ₗ[k] CounitAlgebra k H R⟦X⟧)) with hδ
  -- Modulo `t ^ (2 N)` the square of `δ` vanishes, so the exponential is `1 + δ`.
  have hsq : (Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ (2 * N)})).convPostcomp δ ^ 2 = 0 := by
    rw [← map_pow]
    refine convPostcomp_mkₐ_eq_zero_of_X_pow_dvd fun h => ?_
    simpa [mul_comm] using X_pow_dvd_convPow_apply (a := N)
      (fun h => Ideal.mem_span_singleton.1 (mem_congruenceTangent_iff.1 d.property h)) 2 h
  have hdvd := X_pow_dvd_of_convPostcomp_mkₐ_eq_zero (M := 2 * N)
    (f := toConv (congruenceLoopExpEquiv k H R hN d : WithConv (H →ₐ[k] R⟦X⟧)).ofConv.toLinearMap -
      1 - δ) (by
      rw [map_sub, map_sub, map_one, convPostcomp_mkₐ_congruenceLoopExpEquiv_apply, ← hδ,
        IsNilpotent.exp_eq_sum hsq]
      simp [sum_range_succ]) h
  simpa [hδ] using hdvd

/-- **Naturality in the coefficients.** Along a homomorphism of `k`-algebras `f : R → S`, the
exponential of the image of a tangent vector in `t ^ N 𝔤_R⟦t⟧` is the image of its exponential. -/
theorem mapValue_congruenceLoopExpEquiv (hN : N ≠ 0) {S : Type*} [CommRing S] [Algebra k S]
    [Algebra ℚ S] (f : R →ₐ[k] S) (d : congruenceTangent k H (Ideal.span {(X : R⟦X⟧) ^ N})) :
    AlgHom.mapValue (PowerSeries.mapAlgHom f)
        (congruenceLoopExpEquiv k H R hN d : WithConv (H →ₐ[k] R⟦X⟧)) =
      congruenceLoopExpEquiv k H S hN
        ⟨Derivation.mapValue (PowerSeries.mapAlgHom f) d,
          mapValue_mem_congruenceTangent _ (by
            rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow,
              PowerSeries.mapAlgHom_apply, map_X]
            exact Ideal.mem_span_singleton_self _) d.property⟩ := by
  -- Applying `f` to the coefficients commutes with the convolution powers and the partial sums.
  have hδ : (PowerSeries.mapAlgHom f).convPostcomp
      (toConv ((CounitAlgebra.algEquivSelf k H R⟦X⟧).toLinearMap ∘ₗ
        ((d : Derivation k H (CounitAlgebra k H R⟦X⟧)) : H →ₗ[k] CounitAlgebra k H R⟦X⟧))) =
      toConv ((CounitAlgebra.algEquivSelf k H S⟦X⟧).toLinearMap ∘ₗ
        ((Derivation.mapValue (PowerSeries.mapAlgHom f) (d : Derivation k H _) :
          Derivation k H (CounitAlgebra k H S⟦X⟧)) : H →ₗ[k] CounitAlgebra k H S⟦X⟧)) := by
    ext a
    simp
  ext h : 2
  refine PowerSeries.ext fun m => ?_
  rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, PowerSeries.mapAlgHom_apply,
    coeff_map, coeff_congruenceLoopExpEquiv_apply, coeff_congruenceLoopExpEquiv_apply]
  simp only [← hδ, ← map_pow, ← map_rat_smul, ← map_sum, AlgHom.convPostcomp_apply_ofConv,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply, PowerSeries.mapAlgHom_apply, coeff_map]

end Exp

end TauCeti.HopfAlgebra
