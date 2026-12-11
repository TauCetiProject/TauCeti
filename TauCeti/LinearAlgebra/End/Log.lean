/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.Exp
public import TauCeti.LinearAlgebra.End.TensorProduct
public import TauCeti.RingTheory.Nilpotent.Log

/-!
# The logarithm of a locally unipotent endomorphism

Let `u` be an endomorphism of a module `M` which is also a `ℚ`-vector space. Call `u` *locally
unipotent* when `u - 1` is locally nilpotent: every vector is killed by some power of `u - 1`,
the power depending on the vector. Then the logarithm series

`log u x = ∑ i ≥ 1, (-1) ^ (i + 1) / i • (u - 1)ⁱ x`

is a finite sum at every vector, and `Module.End.locallyUnipotentLog u hu` is the resulting
endomorphism. It is locally nilpotent, and it is inverse to the exponential
`Module.End.locallyNilpotentExp` of a locally nilpotent endomorphism: exponential and logarithm
are mutually inverse bijections between locally nilpotent and locally unipotent endomorphisms.
Consequently the powers of a locally unipotent endomorphism are polynomial in the exponent,
`u ^ m = exp (m • log u)`.

`IsNilpotent.log` takes the logarithm of an element of a `ℚ`-algebra whose difference from one is
nilpotent, so for an endomorphism it needs a power of `u - 1` killing every vector at once. Local
unipotence without a uniform bound is the situation of a translation by a unipotent point of an
affine group acting on its coordinate ring, which is not finite-dimensional.

## Main definitions

* `Module.End.locallyUnipotentLog`: the logarithm of a locally unipotent endomorphism.

## Main results

* `Module.End.pow_locallyNilpotentSeries_apply_eq_zero`: a rational power series in `f` without
  constant term is killed, at a vector killed by `f ^ n`, by its own `n`-th power.
* `Module.End.locallyUnipotentLog_apply_eq_sum`: at a vector killed by `(u - 1) ^ k`, the
  logarithm is the logarithm series truncated at length `k`.
* `Module.End.locallyUnipotentLog_apply_eq_log_restrict`: on a `u`-stable subspace where `u - 1`
  is nilpotent, the logarithm is `IsNilpotent.log` of the restriction.
* `Module.End.map_locallyUnipotentLog`: an additive map intertwining two locally unipotent
  endomorphisms intertwines their logarithms.
* `Module.End.exists_pow_locallyUnipotentLog_apply_eq_zero`: the logarithm is locally nilpotent.
* `Module.End.locallyNilpotentExp_locallyUnipotentLog` and
  `Module.End.locallyUnipotentLog_locallyNilpotentExp`: exponential and logarithm are inverse to
  each other.
* `Module.End.pow_apply_eq_sum_range_locallyUnipotentLog`: `u ^ m` is the exponential series of
  `m • log u`.
* `Module.End.locallyUnipotentLog_lTensor`: the logarithm of `1 ⊗ u` is `1 ⊗ log u`.

## References

* G. Freudenburg, *Algebraic Theory of Locally Nilpotent Derivations*, Encyclopaedia of
  Mathematical Sciences 136, Springer (2006), Chapter 1.
* J. E. Humphreys, *Linear Algebraic Groups* (1975), §15.1.
-/

public section

open Finset

namespace Module.End

variable {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M] [Module ℚ M]

section Series

variable (f : Module.End R M) (hf : ∀ x, ∃ n, (f ^ n) x = 0) (c : ℕ → ℚ)

/-- A rational power series in `f` without constant term lowers the order of nilpotence of `f`
at a vector: if `f ^ (k + 1)` kills `x`, then `f ^ k` kills the value of the series at `x`. -/
theorem pow_apply_locallyNilpotentSeries_eq_zero (hc : c 0 = 0) {x : M} {k : ℕ}
    (hk : (f ^ (k + 1)) x = 0) : (f ^ k) (locallyNilpotentSeries f hf c x) = 0 := by
  rw [locallyNilpotentSeries_apply_eq_sum f hf c hk, map_sum]
  refine sum_eq_zero fun i _ ↦ ?_
  rcases i with _ | i
  · rw [hc, zero_smul, map_zero]
  · rw [map_rat_smul, ← _root_.mul_apply_eq_comp, ← pow_add,
      pow_map_zero_of_le (by lia) hk, smul_zero]

/-- A rational power series in `f` without constant term is locally nilpotent with the same
orders as `f`: at a vector killed by `f ^ n`, its `n`-th power vanishes. -/
theorem pow_locallyNilpotentSeries_apply_eq_zero (hc : c 0 = 0) {x : M} {n : ℕ}
    (hn : (f ^ n) x = 0) : (locallyNilpotentSeries f hf c ^ n) x = 0 := by
  induction n generalizing x with
  | zero => simpa using hn
  | succ n ih =>
    rw [pow_succ, _root_.mul_apply_eq_comp]
    exact ih (pow_apply_locallyNilpotentSeries_eq_zero f hf c hc hn)

end Series

/-- A `ℚ`-subspace containing a vector killed by `f ^ n`, stable under `f`, on which the `n`-th
power of `f` vanishes. -/
private theorem exists_restrict_pow_eq_zero (f : Module.End R M) {x : M} {n : ℕ}
    (hx : (f ^ n) x = 0) :
    ∃ (V : Submodule ℚ M) (hV : ∀ v ∈ V, f.toAddMonoidHom.toRatLinearMap v ∈ V),
      x ∈ V ∧ f.toAddMonoidHom.toRatLinearMap.restrict hV ^ n = 0 := by
  refine ⟨LinearMap.ker (f.toAddMonoidHom.toRatLinearMap ^ n),
    fun _ hv ↦ apply_mem_ker_pow_of_commute (Commute.refl _) hv, ?_,
    restrict_pow_eq_zero_of_le_ker _ le_rfl⟩
  rwa [LinearMap.mem_ker, _root_.pow_apply_eq_iterate, AddMonoidHom.coe_toRatLinearMap,
    LinearMap.toAddMonoidHom_coe, ← _root_.pow_apply_eq_iterate]

variable (u : Module.End R M) (hu : ∀ x, ∃ n : ℕ, ((u - 1) ^ n) x = 0)

/-- **The logarithm of a locally unipotent endomorphism.** If every vector of `M` is killed by
some power of `u - 1`, the logarithm series `∑ i ≥ 1, (-1) ^ (i + 1) / i • (u - 1)ⁱ x` is a finite
sum at every vector `x`, and it defines an `R`-linear endomorphism of `M`. -/
noncomputable def locallyUnipotentLog : Module.End R M :=
  locallyNilpotentSeries (u - 1) hu fun i ↦ (-1 : ℚ) ^ (i + 1) / i

/-- **The logarithm as a truncated series.** At a vector killed by `(u - 1) ^ k`, the logarithm
of `u` is its logarithm series truncated at length `k`. -/
theorem locallyUnipotentLog_apply_eq_sum {x : M} {k : ℕ} (hk : ((u - 1) ^ k) x = 0) :
    locallyUnipotentLog u hu x = ∑ i ∈ range k, ((-1 : ℚ) ^ (i + 1) / i) • ((u - 1) ^ i) x :=
  locallyNilpotentSeries_apply_eq_sum (u - 1) hu _ hk

/-- The logarithm depends only on the endomorphism, not on the proof of its local unipotence. -/
theorem locallyUnipotentLog_congr {u' : Module.End R M}
    (hu' : ∀ x, ∃ n : ℕ, ((u' - 1) ^ n) x = 0) (h : u = u') :
    locallyUnipotentLog u hu = locallyUnipotentLog u' hu' := by
  subst h
  rfl

/-- **The logarithm on a unipotent piece.** On a `u`-stable `ℚ`-subspace `V` on which `u - 1` is
nilpotent, the logarithm of `u` at a vector of `V` is `IsNilpotent.log` of the restriction of `u`
to `V`. -/
theorem locallyUnipotentLog_apply_eq_log_restrict {V : Submodule ℚ M}
    (hV : ∀ v ∈ V, u.toAddMonoidHom.toRatLinearMap v ∈ V) {n : ℕ}
    (hn : (u.toAddMonoidHom.toRatLinearMap.restrict hV - 1) ^ n = 0) (v : V) :
    locallyUnipotentLog u hu v =
      (IsNilpotent.log (u.toAddMonoidHom.toRatLinearMap.restrict hV) v : M) := by
  have hpow (i : ℕ) (w : V) :
      (((u.toAddMonoidHom.toRatLinearMap.restrict hV - 1) ^ i) w : M) = ((u - 1) ^ i) w := by
    induction i generalizing w with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, pow_succ, _root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp, ih]
      simp
  have hv : ((u - 1) ^ n) v = 0 := by
    rw [← hpow, hn, LinearMap.zero_apply, Submodule.coe_zero]
  rw [IsNilpotent.log_eq_sum hn, locallyUnipotentLog_apply_eq_sum u hu hv, LinearMap.sum_apply,
    Submodule.coe_sum]
  exact sum_congr rfl fun i _ ↦ by rw [LinearMap.smul_apply, Submodule.coe_smul, hpow]

/-- An additive map `g` with `g ∘ u = u' ∘ g` intertwines the powers of `u - 1` and `u' - 1`. The
two endomorphisms may be linear over different semirings. -/
theorem map_pow_sub_one_apply {M : Type*} [AddCommGroup M] [Module R M] {S N F : Type*}
    [Semiring S] [AddCommGroup N] [Module S N] [FunLike F M N] [AddMonoidHomClass F M N]
    {u : Module.End R M} {u' : Module.End S N} (g : F) (hg : Function.Semiconj g u u') (i : ℕ)
    (x : M) : g (((u - 1) ^ i) x) = ((u' - 1) ^ i) (g x) := by
  have hg' : Function.Semiconj g (u - 1 : Module.End R M) (u' - 1 : Module.End S N) := fun y ↦ by
    simp [map_sub, hg.eq y]
  rw [_root_.pow_apply_eq_iterate, _root_.pow_apply_eq_iterate]
  exact hg'.iterate_right i x

/-- **Naturality of the logarithm.** An additive map `g` with `g ∘ u = u' ∘ g` carries the
logarithm of `u` to that of `u'`. The two endomorphisms may be linear over different semirings. -/
theorem map_locallyUnipotentLog {S N F : Type*} [Semiring S] [AddCommGroup N] [Module S N]
    [Module ℚ N] [FunLike F M N] [AddMonoidHomClass F M N] {u' : Module.End S N}
    (hu' : ∀ y, ∃ n : ℕ, ((u' - 1) ^ n) y = 0) (g : F) (hg : Function.Semiconj g u u') (x : M) :
    g (locallyUnipotentLog u hu x) = locallyUnipotentLog u' hu' (g x) := by
  obtain ⟨k, hk⟩ := hu x
  rw [locallyUnipotentLog_apply_eq_sum u hu hk, locallyUnipotentLog_apply_eq_sum u' hu' (k := k)
    (by rw [← map_pow_sub_one_apply g hg, hk, map_zero]), map_sum]
  exact sum_congr rfl fun i _ ↦ by rw [← map_pow_sub_one_apply g hg, map_rat_smul]

/-- The logarithm of a locally unipotent endomorphism `u` is nilpotent at each vector with the
same order as `u - 1`. -/
theorem pow_locallyUnipotentLog_apply_eq_zero {x : M} {n : ℕ} (hn : ((u - 1) ^ n) x = 0) :
    (locallyUnipotentLog u hu ^ n) x = 0 :=
  pow_locallyNilpotentSeries_apply_eq_zero (u - 1) hu _ (by simp) hn

/-- **The logarithm of a locally unipotent endomorphism is locally nilpotent.** -/
theorem exists_pow_locallyUnipotentLog_apply_eq_zero (x : M) :
    ∃ n, (locallyUnipotentLog u hu ^ n) x = 0 :=
  (hu x).imp fun _ ↦ pow_locallyUnipotentLog_apply_eq_zero u hu

/-- **The exponential of the logarithm.** The exponential of the logarithm of a locally unipotent
endomorphism `u` is `u`. -/
theorem locallyNilpotentExp_locallyUnipotentLog
    (h : ∀ x, ∃ n, (locallyUnipotentLog u hu ^ n) x = 0) (x : M) :
    locallyNilpotentExp (locallyUnipotentLog u hu) h x = u x := by
  -- At a vector `x` killed by `(u - 1) ^ n`, this is `IsNilpotent.exp_log` for the restriction of
  -- `u` to a `u`-stable `ℚ`-subspace containing `x` on which `(u - 1) ^ n` vanishes.
  obtain ⟨n, hn⟩ := hu x
  obtain ⟨V, hV₁, hxV, hnV⟩ := exists_restrict_pow_eq_zero (u - 1) hn
  have hV : ∀ v ∈ V, u.toAddMonoidHom.toRatLinearMap v ∈ V := fun v hv ↦ by
    simpa using V.add_mem (hV₁ v hv) hv
  have hres : u.toAddMonoidHom.toRatLinearMap.restrict hV - 1 =
      (u - 1).toAddMonoidHom.toRatLinearMap.restrict hV₁ := by
    ext v
    simp
  rw [← hres] at hnV
  have hlog := locallyUnipotentLog_apply_eq_log_restrict u hu hV hnV
  have hVL : ∀ v ∈ V, (locallyUnipotentLog u hu).toAddMonoidHom.toRatLinearMap v ∈ V :=
    fun v hv ↦ by simpa using (hlog ⟨v, hv⟩).symm ▸ Submodule.coe_mem _
  have hLres : (locallyUnipotentLog u hu).toAddMonoidHom.toRatLinearMap.restrict hVL =
      IsNilpotent.log (u.toAddMonoidHom.toRatLinearMap.restrict hV) := by
    ext v
    simpa using hlog v
  rw [locallyNilpotentExp_apply_eq_exp_restrict _ h hVL (n := n)
    (by rw [hLres]; exact IsNilpotent.pow_log_eq_zero hnV) ⟨x, hxV⟩, hLres,
    IsNilpotent.exp_log ⟨n, hnV⟩]
  simp

/-- **The powers of a locally unipotent endomorphism are polynomial in the exponent.** The `m`-th
power of `u` is the exponential of `m • log u`. -/
theorem locallyNilpotentExp_nsmul_locallyUnipotentLog (m : ℕ)
    (h : ∀ x, ∃ n, ((m • locallyUnipotentLog u hu) ^ n) x = 0) (x : M) :
    locallyNilpotentExp (m • locallyUnipotentLog u hu) h x = (u ^ m) x := by
  have hL := exists_pow_locallyUnipotentLog_apply_eq_zero u hu
  induction m generalizing x with
  | zero =>
    rw [LinearEquiv.congr_fun (locallyNilpotentExp_congr _ h (f' := 0) (fun _ ↦ ⟨1, by simp⟩)
      (zero_nsmul _)) x]
    simp
  | succ m ih =>
    have hm : ∀ x, ∃ n, ((m • locallyUnipotentLog u hu) ^ n) x = 0 := fun y ↦
      (hL y).imp fun n hn ↦ by rw [smul_pow, LinearMap.smul_apply, hn, smul_zero]
    have hc : Commute (m • locallyUnipotentLog u hu) (locallyUnipotentLog u hu) :=
      (Commute.refl _).smul_left m
    rw [LinearEquiv.congr_fun (locallyNilpotentExp_congr _ h
        (exists_pow_add_apply_eq_zero_of_commute hc hm hL) (succ_nsmul _ m)) x,
      locallyNilpotentExp_add_of_commute _ hm hc hL, ih hm,
      locallyNilpotentExp_locallyUnipotentLog u hu hL, pow_succ, _root_.mul_apply_eq_comp]

/-- **The powers of a locally unipotent endomorphism as an exponential series.** At a vector `x`
killed by the `n`-th power of `log u`, the `m`-th power of `u` is the exponential series of
`m • log u` truncated at length `n`, a polynomial in `m`. -/
theorem pow_apply_eq_sum_range_locallyUnipotentLog (m : ℕ) {x : M} {n : ℕ}
    (hn : (locallyUnipotentLog u hu ^ n) x = 0) :
    (u ^ m) x = ∑ k ∈ range n,
      (k.factorial : ℚ)⁻¹ • m ^ k • (locallyUnipotentLog u hu ^ k) x := by
  have hm : ∀ y, ∃ n, ((m • locallyUnipotentLog u hu) ^ n) y = 0 := fun y ↦
    (exists_pow_locallyUnipotentLog_apply_eq_zero u hu y).imp fun n hn ↦ by
      rw [smul_pow, LinearMap.smul_apply, hn, smul_zero]
  rw [← locallyNilpotentExp_nsmul_locallyUnipotentLog u hu m hm,
    locallyNilpotentExp_apply_eq_sum _ hm (k := n)
      (by rw [smul_pow, LinearMap.smul_apply, hn, smul_zero])]
  exact sum_congr rfl fun k _ ↦ by rw [smul_pow, LinearMap.smul_apply]

section Exp

variable (f : Module.End R M) (hf : ∀ x, ∃ n, (f ^ n) x = 0)

/-- The exponential of a locally nilpotent endomorphism `f` is unipotent at each vector with the
same order as `f`. -/
theorem pow_locallyNilpotentExp_sub_one_apply_eq_zero {x : M} {n : ℕ} (hn : (f ^ n) x = 0) :
    (((locallyNilpotentExp f hf : Module.End R M) - 1) ^ n) x = 0 := by
  have hseries : (locallyNilpotentExp f hf : Module.End R M) - 1 =
      locallyNilpotentSeries f hf fun i ↦ if i = 0 then 0 else (i.factorial : ℚ)⁻¹ := by
    ext y
    obtain ⟨k, hk⟩ := hf y
    have hk' : (f ^ (k + 1)) y = 0 := pow_map_zero_of_le k.le_succ hk
    rw [LinearMap.sub_apply, LinearEquiv.coe_toLinearMap, locallyNilpotentExp_apply_eq_sum f hf hk',
      locallyNilpotentSeries_apply_eq_sum f hf _ hk', sum_range_succ', sum_range_succ']
    simp
  rw [hseries]
  exact pow_locallyNilpotentSeries_apply_eq_zero f hf _ (by simp) hn

/-- **The exponential of a locally nilpotent endomorphism is locally unipotent.** -/
theorem exists_pow_locallyNilpotentExp_sub_one_apply_eq_zero (x : M) :
    ∃ n : ℕ, (((locallyNilpotentExp f hf : Module.End R M) - 1) ^ n) x = 0 :=
  (hf x).imp fun _ ↦ pow_locallyNilpotentExp_sub_one_apply_eq_zero f hf

/-- **The logarithm of the exponential.** The logarithm of the exponential of a locally nilpotent
endomorphism `f` is `f`. -/
theorem locallyUnipotentLog_locallyNilpotentExp
    (h : ∀ x, ∃ n : ℕ, (((locallyNilpotentExp f hf : Module.End R M) - 1) ^ n) x = 0) :
    locallyUnipotentLog (locallyNilpotentExp f hf : Module.End R M) h = f := by
  -- At a vector `x` killed by `f ^ n`, this is `IsNilpotent.log_exp` for the restriction of `f`
  -- to an `f`-stable `ℚ`-subspace containing `x` on which `f ^ n` vanishes.
  ext x
  obtain ⟨n, hn⟩ := hf x
  obtain ⟨V, hV, hxV, hnV⟩ := exists_restrict_pow_eq_zero f hn
  have hexp := locallyNilpotentExp_apply_eq_exp_restrict f hf hV hnV
  have hVE : ∀ v ∈ V,
      (locallyNilpotentExp f hf : Module.End R M).toAddMonoidHom.toRatLinearMap v ∈ V :=
    fun v hv ↦ by simpa using (hexp ⟨v, hv⟩).symm ▸ Submodule.coe_mem _
  have hEres : (locallyNilpotentExp f hf : Module.End R M).toAddMonoidHom.toRatLinearMap.restrict
      hVE = IsNilpotent.exp (f.toAddMonoidHom.toRatLinearMap.restrict hV) := by
    ext v
    simpa using hexp v
  rw [locallyUnipotentLog_apply_eq_log_restrict _ h hVE (n := n)
    (by rw [hEres]; exact IsNilpotent.pow_exp_sub_one_eq_zero hnV) ⟨x, hxV⟩, hEres,
    IsNilpotent.log_exp ⟨n, hnV⟩]
  simp

end Exp

end Module.End

namespace LinearMap

open TensorProduct

variable {K V : Type*} [CommSemiring K] [AddCommGroup V] [Module K V]
  (W : Type*) [AddCommGroup W] [Module K W]

/-- **Local unipotence is preserved by tensoring.** If `u` is a locally unipotent endomorphism of
`V`, then `1 ⊗ u` is a locally unipotent endomorphism of `W ⊗ V`. -/
theorem exists_pow_lTensor_sub_one_apply_eq_zero {u : Module.End K V}
    (hu : ∀ x, ∃ n : ℕ, ((u - 1) ^ n) x = 0) (z : W ⊗[K] V) :
    ∃ n : ℕ, ((u.lTensor W - 1 : Module.End K (W ⊗[K] V)) ^ n) z = 0 := by
  have h := Module.End.iSup_wordKer_lTensor_eq_top W (f := fun _ : Unit ↦ u - 1)
    ((Module.End.iSup_wordKer_eq_top_iff _).2 fun x ↦ (hu x).imp fun n hn ↦ by
      rwa [Module.End.wordKer_const, LinearMap.mem_ker])
  obtain ⟨n, hn⟩ := (Module.End.iSup_wordKer_eq_top_iff _).1 h z
  refine ⟨n, ?_⟩
  rwa [Module.End.wordKer_const, LinearMap.mem_ker, lTensor_sub, Module.End.one_eq_id,
    lTensor_id, ← Module.End.one_eq_id] at hn

variable [Module ℚ V] [Module ℚ (W ⊗[K] V)]

/-- **The logarithm commutes with tensoring.** The logarithm of `1 ⊗ u` is `1 ⊗ log u`, for a
locally unipotent endomorphism `u`. -/
theorem locallyUnipotentLog_lTensor (u : Module.End K V) (hu : ∀ x, ∃ n : ℕ, ((u - 1) ^ n) x = 0)
    (h : ∀ z, ∃ n : ℕ, ((u.lTensor W - 1 : Module.End K (W ⊗[K] V)) ^ n) z = 0) :
    Module.End.locallyUnipotentLog (u.lTensor W) h =
      (Module.End.locallyUnipotentLog u hu).lTensor W :=
  TensorProduct.ext' fun w x ↦ by
    rw [lTensor_tmul]
    exact (Module.End.map_locallyUnipotentLog u hu h (TensorProduct.mk K W V w)
      (fun y ↦ by simp) x).symm

end LinearMap
