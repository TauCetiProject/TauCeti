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

* `Module.End.locallyUnipotentLog_apply_eq_sum`: at a vector killed by `(u - 1) ^ k`, the
  logarithm is the logarithm series truncated at length `k`.
* `Module.End.locallyUnipotentLog_eq_log`: for unipotent `u` the logarithm is `IsNilpotent.log u`.
* `Module.End.map_locallyUnipotentLog`: an additive map intertwining two locally unipotent
  endomorphisms intertwines their logarithms.
* `Module.End.comp_log_eq_log_comp` and `Module.End.comp_exp_smul_eq_exp_smul_comp_iff`: linear maps
  which intertwine unipotent endomorphisms, and their logarithms.
* `Module.End.locallyUnipotentLog_apply_eq_log_restrict`: on a `u`-stable subspace where `u - 1`
  is nilpotent, the logarithm is `IsNilpotent.log` of the restriction.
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

/-- **The logarithm of the identity is zero.** -/
@[simp]
theorem locallyUnipotentLog_one (h : ∀ x, ∃ n : ℕ, (((1 : Module.End R M) - 1) ^ n) x = 0) :
    locallyUnipotentLog (1 : Module.End R M) h = 0 := by
  ext x
  rw [locallyUnipotentLog_apply_eq_sum _ h (k := 1) (by simp)]
  simp

/-- For a unipotent endomorphism, the logarithm is `IsNilpotent.log`. -/
theorem locallyUnipotentLog_eq_log (hnil : IsNilpotent (u - 1)) :
    locallyUnipotentLog u hnil.exists_pow_apply_eq_zero = IsNilpotent.log u := by
  obtain ⟨k, hk⟩ := hnil
  ext x
  rw [locallyUnipotentLog_apply_eq_sum u _ (by rw [hk, LinearMap.zero_apply]),
    IsNilpotent.log_eq_sum hk, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply]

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

/-- **The logarithm on a unipotent piece.** On a `u`-stable `ℚ`-subspace `V` on which `u - 1` is
nilpotent, the logarithm of `u` at a vector of `V` is `IsNilpotent.log` of the restriction of `u`
to `V`: the inclusion of `V` intertwines the restriction with `u`, hence their logarithms. -/
theorem locallyUnipotentLog_apply_eq_log_restrict {V : Submodule ℚ M}
    (hV : ∀ v ∈ V, u.toAddMonoidHom.toRatLinearMap v ∈ V) {n : ℕ}
    (hn : (u.toAddMonoidHom.toRatLinearMap.restrict hV - 1) ^ n = 0) (v : V) :
    locallyUnipotentLog u hu v =
      (IsNilpotent.log (u.toAddMonoidHom.toRatLinearMap.restrict hV) v : M) := by
  have hnil : IsNilpotent (u.toAddMonoidHom.toRatLinearMap.restrict hV - 1) := ⟨n, hn⟩
  rw [← locallyUnipotentLog_eq_log _ hnil]
  exact (map_locallyUnipotentLog _ hnil.exists_pow_apply_eq_zero hu V.subtype (fun _ ↦ rfl) v).symm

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
@[simp]
theorem locallyNilpotentExp_locallyUnipotentLog
    (h : ∀ x, ∃ n, (locallyUnipotentLog u hu ^ n) x = 0) (x : M) :
    locallyNilpotentExp (locallyUnipotentLog u hu) h x = u x := by
  -- At a vector `x` killed by `(u - 1) ^ n`, this is `IsNilpotent.exp_log` for the restriction of
  -- `u` to a `u`-stable `ℚ`-subspace `V` containing `x` on which `(u - 1) ^ n` vanishes. The
  -- inclusion of `V` intertwines the logarithm of the restriction with the logarithm of `u`.
  obtain ⟨n, hn⟩ := hu x
  obtain ⟨V, hV₁, hxV, hnV⟩ := exists_restrict_toRatLinearMap_pow_eq_zero (u - 1) hn
  have hV : ∀ v ∈ V, u.toAddMonoidHom.toRatLinearMap v ∈ V := fun v hv ↦ by
    simpa using V.add_mem (hV₁ v hv) hv
  have hres : u.toAddMonoidHom.toRatLinearMap.restrict hV - 1 =
      (u - 1).toAddMonoidHom.toRatLinearMap.restrict hV₁ := by
    ext v
    simp
  rw [← hres] at hnV
  have hnil : IsNilpotent (IsNilpotent.log (u.toAddMonoidHom.toRatLinearMap.restrict hV)) :=
    ⟨n, IsNilpotent.pow_log_eq_zero hnV⟩
  calc locallyNilpotentExp (locallyUnipotentLog u hu) h x
      = (locallyNilpotentExp (IsNilpotent.log (u.toAddMonoidHom.toRatLinearMap.restrict hV))
          hnil.exists_pow_apply_eq_zero ⟨x, hxV⟩ : M) :=
        (map_locallyNilpotentExp _ hnil.exists_pow_apply_eq_zero h V.subtype
          (fun v ↦ (locallyUnipotentLog_apply_eq_log_restrict u hu hV hnV v).symm) ⟨x, hxV⟩).symm
    _ = u x := by
        rw [← LinearEquiv.coe_toLinearMap, locallyNilpotentExp_eq_exp _ hnil,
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
    have hm := exists_pow_smul_apply_eq_zero hL m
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
  have hm := exists_pow_smul_apply_eq_zero (exists_pow_locallyUnipotentLog_apply_eq_zero u hu) m
  rw [← locallyNilpotentExp_nsmul_locallyUnipotentLog u hu m hm,
    locallyNilpotentExp_apply_eq_sum _ hm (pow_smul_apply_eq_zero hn m)]
  exact sum_congr rfl fun k _ ↦ by rw [smul_pow, LinearMap.smul_apply]

/-- **The logarithm of the exponential.** The logarithm of the exponential of a locally nilpotent
endomorphism `f` is `f`. -/
@[simp]
theorem locallyUnipotentLog_locallyNilpotentExp (f : Module.End R M)
    (hf : ∀ x, ∃ n, (f ^ n) x = 0)
    (h : ∀ x, ∃ n : ℕ, (((locallyNilpotentExp f hf : Module.End R M) - 1) ^ n) x = 0) :
    locallyUnipotentLog (locallyNilpotentExp f hf : Module.End R M) h = f := by
  -- At a vector `x` killed by `f ^ n`, this is `IsNilpotent.log_exp` for the restriction of `f`
  -- to an `f`-stable `ℚ`-subspace `V` containing `x` on which `f ^ n` vanishes. The inclusion of
  -- `V` intertwines the exponential of the restriction with the exponential of `f`.
  ext x
  obtain ⟨n, hn⟩ := hf x
  obtain ⟨V, hV, hxV, hnV⟩ := exists_restrict_toRatLinearMap_pow_eq_zero f hn
  have hnil : IsNilpotent (IsNilpotent.exp (f.toAddMonoidHom.toRatLinearMap.restrict hV) - 1) :=
    ⟨n, IsNilpotent.pow_exp_sub_one_eq_zero hnV⟩
  calc locallyUnipotentLog (locallyNilpotentExp f hf : Module.End R M) h x
      = (locallyUnipotentLog (IsNilpotent.exp (f.toAddMonoidHom.toRatLinearMap.restrict hV))
          hnil.exists_pow_apply_eq_zero ⟨x, hxV⟩ : M) :=
        (map_locallyUnipotentLog _ hnil.exists_pow_apply_eq_zero h V.subtype
          (fun v ↦ (locallyNilpotentExp_apply_eq_exp_restrict f hf hV hnV v).symm) ⟨x, hxV⟩).symm
    _ = f x := by
        rw [locallyUnipotentLog_eq_log _ hnil, IsNilpotent.log_exp ⟨n, hnV⟩]
        simp

/-- A linear map which intertwines two unipotent endomorphisms intertwines their logarithms. -/
theorem comp_log_eq_log_comp {R M M' : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [Module ℚ M] [AddCommGroup M'] [Module R M'] [Module ℚ M'] {f : M →ₗ[R] M'}
    {a : Module.End R M} {b : Module.End R M'} (ha : IsNilpotent (a - 1))
    (hb : IsNilpotent (b - 1)) (h : f ∘ₗ a = b ∘ₗ f) :
    f ∘ₗ IsNilpotent.log a = IsNilpotent.log b ∘ₗ f := by
  rw [← locallyUnipotentLog_eq_log (u := a) ha, ← locallyUnipotentLog_eq_log (u := b) hb]
  exact LinearMap.ext (map_locallyUnipotentLog (u := a) ha.exists_pow_apply_eq_zero
    hb.exists_pow_apply_eq_zero f (LinearMap.congr_fun h))

/-- The logarithm undoes the exponential of a nilpotent endomorphism. The coefficient semiring needs
no rational scalars: `IsNilpotent.log_exp` applies to the rational algebra of the endomorphisms. -/
theorem log_exp {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M] [Module ℚ M]
    {N : Module.End R M} (hN : IsNilpotent N) : IsNilpotent.log (IsNilpotent.exp N) = N := by
  let : Algebra ℚ (Module.End R M) := Algebra.ofModule smul_mul_assoc mul_smul_comm
  exact IsNilpotent.log_exp hN

/-- For nilpotent `N` and `N'` and an invertible scalar `a`, a linear map `f` satisfies
`f ∘ exp (a • N) = exp ((a * b) • N') ∘ f` exactly when `f ∘ N = (b • N') ∘ f`. -/
theorem comp_exp_smul_eq_exp_smul_comp_iff {R M M' : Type*} [CommSemiring R]
    [AddCommGroup M] [Module R M] [Module ℚ M] [AddCommGroup M'] [Module R M'] [Module ℚ M']
    {f : M →ₗ[R] M'} {N : Module.End R M} {N' : Module.End R M'}
    (hN : IsNilpotent N) (hN' : IsNilpotent N')
    {a b : R} (ha : IsUnit a) :
    f ∘ₗ IsNilpotent.exp (a • N) = IsNilpotent.exp ((a * b) • N') ∘ₗ f ↔
      f ∘ₗ N = (b • N') ∘ₗ f := by
  constructor
  · intro h
    have h1 := comp_log_eq_log_comp (IsNilpotent.isNilpotent_exp_sub_one (hN.smul a))
      (IsNilpotent.isNilpotent_exp_sub_one (hN'.smul (a * b))) h
    rw [log_exp (hN.smul a), log_exp (hN'.smul (a * b)),
      LinearMap.comp_smul, mul_smul, LinearMap.smul_comp] at h1
    exact ha.smul_left_cancel.mp h1
  · intro h
    refine LinearMap.ext (map_exp _ (hN.smul a) (hN'.smul (a * b)) f fun x ↦ ?_)
    simpa [mul_smul] using congrArg (a • ·) (LinearMap.congr_fun h x)

end Module.End

namespace LinearMap

open TensorProduct

variable {K V : Type*} [CommSemiring K] [AddCommGroup V] [Module K V] [Module ℚ V]
  (W : Type*) [AddCommGroup W] [Module K W] [Module ℚ (W ⊗[K] V)]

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
