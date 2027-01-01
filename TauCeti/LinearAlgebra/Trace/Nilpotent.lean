/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Lie.AdjointAction.JordanChevalley
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.PID
import TauCeti.Algebra.Ring.Commutator
import TauCeti.LinearAlgebra.Charpoly.Nilpotent
import TauCeti.LinearAlgebra.Eigenspace.Split
import TauCeti.LinearAlgebra.End.Basic
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Traces and nilpotent endomorphisms in characteristic zero

Over a field of characteristic zero, an endomorphism `f` of a finite-dimensional vector space is
nilpotent exactly when the traces of all its positive powers vanish. One direction holds over any
reduced ring. For the other, factor the characteristic polynomial as `X ^ m * q` with `q(0) ≠ 0`
and choose a Bézout identity `a * X ^ (m + 1) + b * q = 1`. Then `a(f) * f ^ (m + 1)` is an
idempotent polynomial in `f` with zero constant term. Its trace is its rank and also vanishes, so it
is zero, `q(f)` is invertible, and `f ^ m = 0`.

Two consequences for a pair of endomorphisms `A`, `B` with `⁅A, ⁅A, B⁆⁆ = 0` follow.

* **Jacobson's lemma**: `⁅A, B⁆` is nilpotent. Indeed `⁅A, B⁆ ^ (k + 1)` is the commutator of `A`
  with `⁅A, B⁆ ^ k * B`, because `⁅A, B⁆` commutes with `A`, so all these traces vanish.
* If moreover `A` is nilpotent, then `trace (A * B) = 0`. The subspaces `V i = ker (A ^ i)` exhaust
  the space, `A` maps `V (i + 1)` into `V i`, and `B` maps `V i` into `V (i + 1)`. Commuting the
  two restricted maps under the trace, and using that `⁅A, B⁆` is nilpotent on each `V i`, shows
  that the trace of `A * B` on `V i` does not depend on `i`; it vanishes on `V 0 = 0`.

Applied to the adjoint representation, the second statement says that an ad-nilpotent element is
Killing-orthogonal to every element that its adjoint action kills twice. This is the input to the
construction of the neutral element of an `sl₂`-triple in the Jacobson–Morozov theorem.

If the characteristic polynomial of `x` splits, there is also a criterion that tests only the
*replicas* of `x`, the endomorphisms `y` for which `ad y` is a polynomial in `ad x`: if
`trace (x * y) = 0` for all of them, then `x` is nilpotent. To see this, let `s` be the semisimple
part of `x`. For a `ℚ`-linear map `f : K → ℚ`, the endomorphism `f(s)` is a replica of `x`, and the
trace condition gives `∑ f(μ) ^ 2 = 0` over the eigenvalues `μ` of `s`.

## Main results

* `LinearMap.isNilpotent_iff_forall_trace_pow_eq_zero`: in characteristic zero, an endomorphism is
  nilpotent if and only if all traces of its positive powers vanish.
* `AlgHom.isNilpotent_of_forall_trace_mul_eq_zero`: the corresponding nilpotence criterion
  for an algebra faithfully acting on a finite-dimensional vector space.
* `LinearMap.isNilpotent_lie_of_lie_lie_eq_zero`: Jacobson's lemma.
* `LinearMap.trace_mul_eq_zero_of_isNilpotent_of_lie_lie_eq_zero`: if `A` is nilpotent and
  `⁅A, ⁅A, B⁆⁆ = 0`, then `trace (A * B) = 0`.
* `LinearMap.isNilpotent_of_forall_aeval_ad_eq_trace_mul_eq_zero`: an endomorphism with split
  characteristic polynomial that is orthogonal to its replicas for the trace pairing is nilpotent.

## References

* N. Jacobson, *Rational methods in the theory of Lie algebras*, Ann. of Math. **36** (1935),
  875–881, for the nilpotence of `⁅A, B⁆`.
* N. Jacobson, *Lie Algebras*, Interscience (1962), Chapter III, §11, for its use in the proof of
  the Jacobson–Morozov theorem.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §4.3, for the replica
  criterion.
* The proof of the replica criterion is adapted from the proof of
  `LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero_aux`, a step of Cartan's criterion, in
  `Mathlib/Algebra/Lie/CartanCriterion.lean` (Apache 2.0). Original copyright (c) 2026 Janos Wolosz.
  Original author: Janos Wolosz.
-/

public section

namespace LinearMap

open Module Polynomial

section KerPow

variable {R N : Type*} [Semiring R] [AddCommGroup N] [Module R N] {A B : Module.End R N}

/-- If `A` commutes with `⁅A, B⁆`, then `B` maps `ker (A ^ i)` into `ker (A ^ (i + 1))`. -/
private theorem apply_mem_ker_pow_succ_of_commute_lie (hc : Commute A ⁅A, B⁆) {i : ℕ} {v : N}
    (hv : v ∈ ker (A ^ i)) : B v ∈ ker (A ^ (i + 1)) := by
  have hCv := End.apply_mem_ker_pow_of_commute hc hv
  rw [mem_ker] at hv hCv ⊢
  -- Both terms of `A ^ (i + 1) * B = B * A ^ (i + 1) + (i + 1) • (A ^ i * ⁅A, B⁆)` applied to
  -- `v` vanish, since `A ^ i` kills `v` and `⁅A, B⁆ v`.
  have hv' : (A ^ (i + 1)) v = 0 := by rw [pow_succ', _root_.mul_apply_eq_comp, hv, map_zero]
  rw [← _root_.mul_apply_eq_comp, TauCeti.Associative.pow_mul_eq_mul_pow_add_nsmul_of_commutator_eq
    (sub_eq_iff_eq_add'.1 (Ring.lie_def A B).symm) hc (i + 1), Nat.add_sub_cancel]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, _root_.mul_apply_eq_comp, hv', hCv,
    map_zero,
    smul_zero, add_zero]

/-- `A` maps `ker (A ^ (i + 1))` into `ker (A ^ i)`. -/
private theorem apply_mem_ker_pow_of_mem_ker_pow_succ {i : ℕ} {v : N}
    (hv : v ∈ ker (A ^ (i + 1))) : A v ∈ ker (A ^ i) := by
  rw [mem_ker] at hv ⊢
  rwa [← _root_.mul_apply_eq_comp, ← pow_succ]

/-- If `A` commutes with `⁅A, B⁆`, then `A * B` preserves `ker (A ^ i)`. -/
private theorem mul_apply_mem_ker_pow_of_commute_lie (hc : Commute A ⁅A, B⁆) {i : ℕ} {v : N}
    (hv : v ∈ ker (A ^ i)) : (A * B) v ∈ ker (A ^ i) :=
  apply_mem_ker_pow_of_mem_ker_pow_succ (apply_mem_ker_pow_succ_of_commute_lie hc hv)

end KerPow

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] [FiniteDimensional K M]

/-- **Trace criterion for nilpotence.** Over a field of characteristic zero, an endomorphism of a
finite-dimensional vector space is nilpotent if and only if the traces of all its positive powers
vanish. -/
theorem isNilpotent_iff_forall_trace_pow_eq_zero [CharZero K] {f : Module.End K M} :
    IsNilpotent f ↔ ∀ k, 0 < k → trace K M (f ^ k) = 0 := by
  refine ⟨fun hf k hk => (isNilpotent_trace_of_isNilpotent (hf.pow_of_pos hk.ne')).eq_zero,
    fun hf => ?_⟩
  -- A polynomial in `f` without constant term is traceless.
  have htr0 {p : K[X]} (hp : p.coeff 0 = 0) : trace K M (aeval f p) = 0 := by
    rw [aeval_eq_sum_range, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [hp, zero_smul, map_zero]
    · rw [map_smul, hf k hk, smul_zero]
  -- Split off the factor `X ^ m` of the characteristic polynomial.
  obtain ⟨q, hpq, hq⟩ :=
    exists_eq_pow_rootMultiplicity_mul_and_not_dvd f.charpoly f.charpoly_monic.ne_zero 0
  set m := f.charpoly.rootMultiplicity 0
  rw [map_zero, sub_zero] at hpq hq
  obtain ⟨a, b, hab⟩ := ((irreducible_X.coprime_iff_not_dvd.2 hq).pow_left (m := m + 1))
  -- `P = a(f) * f ^ (m + 1)` is an idempotent without constant term.
  set P := aeval f (a * X ^ (m + 1)) with hPdef
  have hPP : P * P = (1 : K) • P := by
    have h : (a * X ^ (m + 1)) * (a * X ^ (m + 1)) - a * X ^ (m + 1) =
        -(a * b * X) * f.charpoly := by
      linear_combination (a * X ^ (m + 1)) * hab + (a * b * X) * hpq
    have h' := congrArg (aeval f) h
    rw [map_sub, map_mul (aeval f) (a * X ^ (m + 1)), map_mul (aeval f) (-(a * b * X)),
      aeval_self_charpoly, mul_zero, sub_eq_zero] at h'
    rw [one_smul]
    exact h'
  have hP : P = 0 := by
    have htr := TauCeti.LinearMap.trace_eq_mul_finrank_range hPP
    rw [htr0 (by simp [mul_coeff_zero]), one_mul,
      eq_comm, Nat.cast_eq_zero, Submodule.finrank_eq_zero, range_eq_bot] at htr
    exact htr
  -- Hence `b(f) * q(f) = 1`, and `f ^ m * q(f) = 0` forces `f ^ m = 0`.
  have hbq : aeval f b * aeval f q = 1 := by
    have h1 := congrArg (aeval f) hab
    rw [map_add, map_one, map_mul (aeval f) b] at h1
    rwa [← hPdef, hP, zero_add] at h1
  have hfq : aeval f q * f ^ m = 0 := by
    rw [← aeval_X_pow (R := K), ← map_mul, mul_comm, ← hpq, aeval_self_charpoly]
  refine ⟨m, ?_⟩
  calc f ^ m = aeval f b * aeval f q * f ^ m := by rw [hbq, one_mul]
    _ = 0 := by rw [mul_assoc, hfq, mul_zero]

variable [CharZero K] {A B : Module.End K M}

/-- **Jacobson's lemma** on commutators. In characteristic zero, if `A` commutes with `⁅A, B⁆`,
then `⁅A, B⁆` is nilpotent: each of its positive powers is a commutator with `A`, hence
traceless. -/
theorem isNilpotent_lie_of_lie_lie_eq_zero (h : ⁅A, ⁅A, B⁆⁆ = 0) : IsNilpotent ⁅A, B⁆ := by
  have hc : Commute A ⁅A, B⁆ := commute_iff_lie_eq.2 h
  -- Left multiplication of `⁅A, B⁆` by anything commuting with `A` gives a commutator with `A`.
  have hcomm (D : Module.End K M) (hD : Commute A D) :
      D * ⁅A, B⁆ = A * (D * B) - D * B * A := by
    simp only [Ring.lie_def, mul_sub, ← mul_assoc, hD.eq]
  refine isNilpotent_iff_forall_trace_pow_eq_zero.2 fun k hk => ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hk
  rw [zero_add, pow_succ, hcomm _ (hc.pow_right k), map_sub, trace_mul_comm, sub_self]

/-- If `A` commutes with `⁅A, B⁆`, then the trace of `A * B` on `ker (A ^ (i + 1))` equals its
trace on `ker (A ^ i)`: on `ker (A ^ (i + 1))`, `A * B` is `B * A` plus the nilpotent `⁅A, B⁆`, and
`B * A` and `A * B` are the two products of `A : ker (A ^ (i + 1)) → ker (A ^ i)` and
`B : ker (A ^ i) → ker (A ^ (i + 1))`. -/
private theorem trace_restrict_mul_ker_pow_succ (hc : Commute A ⁅A, B⁆) (i : ℕ) :
    trace K (ker (A ^ (i + 1)))
        ((A * B).restrict fun _ => mul_apply_mem_ker_pow_of_commute_lie hc) =
      trace K (ker (A ^ i))
        ((A * B).restrict fun _ => mul_apply_mem_ker_pow_of_commute_lie hc) := by
  have hAV (v : M) (hv : v ∈ ker (A ^ (i + 1))) : A v ∈ ker (A ^ i) :=
    apply_mem_ker_pow_of_mem_ker_pow_succ hv
  have hBV (v : M) (hv : v ∈ ker (A ^ i)) : B v ∈ ker (A ^ (i + 1)) :=
    apply_mem_ker_pow_succ_of_commute_lie hc hv
  have hCV (v : M) (hv : v ∈ ker (A ^ (i + 1))) : ⁅A, B⁆ v ∈ ker (A ^ (i + 1)) :=
    End.apply_mem_ker_pow_of_commute hc hv
  have hsplit : (A * B).restrict (fun _ => mul_apply_mem_ker_pow_of_commute_lie hc (i := i + 1)) =
      (B * A).restrict (fun _ hv => hBV _ (hAV _ hv)) + ⁅A, B⁆.restrict hCV := by
    ext v
    simp [Ring.lie_def]
  have hnil : trace K (ker (A ^ (i + 1))) (⁅A, B⁆.restrict hCV) = 0 :=
    (isNilpotent_trace_of_isNilpotent (Module.End.isNilpotent.restrict _
      (isNilpotent_lie_of_lie_lie_eq_zero (commute_iff_lie_eq.1 hc)))).eq_zero
  have hBA : (B * A).restrict (fun _ hv => hBV _ (hAV _ hv)) =
      (B.restrict hBV) ∘ₗ (A.restrict hAV) := by
    ext v
    simp
  have hAB : (A * B).restrict (fun _ => mul_apply_mem_ker_pow_of_commute_lie hc (i := i)) =
      (A.restrict hAV) ∘ₗ (B.restrict hBV) := by
    ext v
    simp
  rw [hsplit, map_add, hnil, add_zero, hBA, hAB, trace_comp_comm']

/-- **The trace of `A * B` vanishes when `A` is nilpotent and commutes with `⁅A, B⁆`.**
In characteristic zero, the trace of `A * B` on `ker (A ^ i)` is independent of `i`, since `B`
raises and `A` lowers the index by one and `⁅A, B⁆` is nilpotent by Jacobson's lemma. -/
theorem trace_mul_eq_zero_of_isNilpotent_of_lie_lie_eq_zero (hA : IsNilpotent A)
    (h : ⁅A, ⁅A, B⁆⁆ = 0) : trace K M (A * B) = 0 := by
  have hc : Commute A ⁅A, B⁆ := commute_iff_lie_eq.2 h
  have hABV (i : ℕ) : ∀ v ∈ ker (A ^ i), (A * B) v ∈ ker (A ^ i) :=
    fun _ => mul_apply_mem_ker_pow_of_commute_lie hc
  have hconst (i : ℕ) : trace K (ker (A ^ i)) ((A * B).restrict (hABV i)) = 0 := by
    induction i with
    | zero =>
      have : Subsingleton (ker (A ^ 0)) := by
        rw [Submodule.subsingleton_iff_eq_bot]
        simp [Module.End.one_eq_id]
      rw [Subsingleton.elim ((A * B).restrict (hABV 0)) 0, map_zero]
    | succ i ih => rw [trace_restrict_mul_ker_pow_succ hc, ih]
  obtain ⟨n, hn⟩ := hA
  rw [← hconst n, trace_restrict_eq_of_forall_mem]
  intro v
  simp only [mem_ker, hn, LinearMap.zero_apply]

open LieAlgebra Algebra Module.End in
attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **The replica criterion for nilpotence.** Let `x` be an endomorphism of a finite-dimensional
vector space over a field of characteristic zero, whose characteristic polynomial splits. If
`trace (x * y) = 0` for every `y` such that `ad y` is a polynomial in `ad x`, then `x` is
nilpotent. -/
theorem isNilpotent_of_forall_aeval_ad_eq_trace_mul_eq_zero (x : End K M) (hx : x.charpoly.Splits)
    (h : ∀ y : End K M, (∃ q : K[X], q.aeval (ad K (End K M) x) = ad K (End K M) y) →
      trace K M (x * y) = 0) : IsNilpotent x := by
  obtain ⟨n, hn_adj, s, hns, hn_nil, hs_ss, rfl⟩ := x.exists_isNilpotent_isSemisimple
  replace hns : Commute n s :=
    commute_of_mem_adjoin_singleton_of_commute hns (commute_of_mem_adjoin_self hn_adj).symm
  suffices s = 0 by simpa [this] using hn_nil
  -- `s` has the characteristic polynomial of `n + s`, so it has a basis of eigenvectors.
  rw [add_comm, charpoly_add_of_commute_of_isNilpotent hns.symm hn_nil] at hx
  obtain ⟨v, μ, hsv⟩ := exists_basis_apply_eq_smul (hs_ss.iSup_eigenspace_eq_top_of_splits
    (hx.of_dvd s.charpoly_monic.ne_zero s.minpoly_dvd_charpoly))
  -- For a `ℚ`-linear functional `f` on `K`, let `y` be `f(s)`.
  suffices hf : ∀ (f : K →ₗ[ℚ] ℚ) (i : Fin (finrank K M)), f (μ i) = 0 by
    refine v.ext fun i ↦ ?_
    rw [hsv, (Module.forall_dual_apply_eq_zero_iff ℚ (μ i)).mp fun f ↦ hf f i, zero_smul,
      LinearMap.zero_apply]
  intro f
  let φ (i : Fin (finrank K M)) : K := f (μ i)
  let y : End K M := (Matrix.diagonal φ).toLin v v
  have hyv (i : Fin (finrank K M)) : y (v i) = φ i • v i :=
    End.mem_eigenspace_iff.mp (hasEigenvector_toLin_diagonal φ i v).1
  -- By Lagrange interpolation `ad y` is a polynomial in `ad s`, and `ad s` is one in `ad (n + s)`.
  have hq : ∃ q : K[X], q.aeval (ad K (End K M) (n + s)) = ad K _ y := by
    obtain ⟨r, hr⟩ : ∃ r : K[X], ∀ p : Fin (finrank K M) × Fin (finrank K M),
        r.eval (μ p.1 - μ p.2) = φ p.1 - φ p.2 := by
      refine (Polynomial.exists_eval_eq_iff _ _).mpr fun p q hpq ↦ by
        simp only [φ, ← Rat.cast_sub, ← map_sub, hpq]
    obtain ⟨p, hp⟩ : ∃ p : K[X], p.aeval (ad K _ (n + s)) = ad K _ s :=
      adjoin_mem_exists_aeval K _ (ad_mem_adjoin_of_isSemisimple hns hn_nil hs_ss)
    refine ⟨r.comp p, ?_⟩
    rw [aeval_comp, hp]
    refine v.end.ext fun p ↦ ?_
    rw [aeval_apply_of_mem_apply_eq_smul (v.lie_end_of_apply_eq_smul μ s hsv p.1 p.2), hr]
    exact (v.lie_end_of_apply_eq_smul φ y hyv p.1 p.2).symm
  have hny : Commute n y := by
    obtain ⟨q, hq⟩ : ∃ q : K[X], ∀ i, q.eval (μ i) = φ i :=
      (Polynomial.exists_eval_eq_iff μ φ).mpr fun i j hij ↦ by simp [φ, hij]
    suffices y ∈ K[s] from commute_of_mem_adjoin_singleton_of_commute this hns
    rw [adjoin_singleton_eq_range_aeval]
    refine ⟨q, v.ext fun i ↦ ?_⟩
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_apply_of_mem_apply_eq_smul (hsv i), hq, hyv]
  have hsum : ∑ i, φ i * μ i = 0 := by
    rw [← h y hq, add_mul, map_add,
      (isNilpotent_trace_of_isNilpotent (hny.isNilpotent_mul_right hn_nil)).eq_zero, zero_add,
      trace_eq_matrix_trace _ v, Matrix.trace]
    exact Finset.sum_congr rfl <| by simp [toMatrix_apply, hyv, hsv]
  have hsq : ∑ i, f (μ i) ^ 2 = 0 := by
    rw [← map_zero f, ← hsum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [φ]
    rw [← Rat.smul_def, map_smul, smul_eq_mul, sq]
  exact fun i ↦ eq_zero_of_pow_eq_zero
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsq i (Finset.mem_univ i))

end LinearMap

namespace AlgHom

/-- An element of an algebra faithfully acting on a finite-dimensional vector space is nilpotent
if its products with all elements have trace zero, in characteristic zero. -/
theorem isNilpotent_of_forall_trace_mul_eq_zero {K A M : Type*} [Field K] [CharZero K]
    [Semiring A] [Algebra K A] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (φ : A →ₐ[K] Module.End K M) (hφ : Function.Injective φ) {x : A}
    (h : ∀ y, LinearMap.trace K M (φ (y * x)) = 0) : IsNilpotent x := by
  refine (IsNilpotent.map_iff hφ).mp ?_
  apply LinearMap.isNilpotent_iff_forall_trace_pow_eq_zero.mpr
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  simpa only [map_mul, map_pow, pow_succ] using h (x ^ m)

end AlgHom
