/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex
-/
module

public import Mathlib.Algebra.Module.LinearMap.Rat
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.RingTheory.Nilpotent.Exp
public import TauCeti.LinearAlgebra.End.Basic
public import TauCeti.LinearAlgebra.End.LocallyNilpotent
import Mathlib.Algebra.Module.BigOperators
import Mathlib.LinearAlgebra.Eigenspace.Zero
import TauCeti.Algebra.Ring.Commutator.Binomial
import TauCeti.Data.Nat.Choose.Cast
import TauCeti.LinearAlgebra.End.TensorProduct
import TauCeti.RingTheory.Nilpotent.Exp.Basic
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# The exponential of a nilpotent or locally nilpotent endomorphism

Let `f` be an endomorphism of a module `M` over a semiring `R`, where `M` is also a `ℚ`-vector
space. Call `f` *locally nilpotent* when every vector is killed by some power of `f`, the power
depending on the vector. Then the exponential series

`exp f x = ∑ i, (fⁱ x) / i!`

is a finite sum at every vector, and `Module.End.locallyNilpotentExp f hf` is the resulting
`R`-linear automorphism of `M`. Its inverse is the exponential of `-f`.

Mathlib's `IsNilpotent.exp` exponentiates an element of a `ℚ`-algebra that is nilpotent, so for an
endomorphism it needs a power of `f` killing every vector at once. For nilpotent `f` the two
exponentials agree (`Module.End.locallyNilpotentExp_eq_exp`). Local nilpotence without a uniform
bound is the situation of the adjoint action of a Chevalley generator on a Lie algebra presented by
generators and relations, such as Mathlib's Serre construction `Matrix.ToLieAlgebra`, which is not
known to be finite-dimensional in advance.

The section on nilpotent exponentials and algebra automorphisms is adapted from
`Mei/LinearAlgebra/End/Exp.lean` in [yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `3d2e9c869ee44c41ae9c7b5c6e2042898430d0ca` (Apache 2.0).

## Main definitions

* `Module.End.locallyNilpotentExp`: the exponential of a locally nilpotent endomorphism, as a
  linear automorphism.
* `Module.End.expAlgEquiv`: the exponential of a nilpotent derivation, as an algebra automorphism.

## Main results

* `Module.End.locallyNilpotentExp_apply_eq_sum`: at a vector killed by `f ^ k`, the exponential is
  the exponential series truncated at length `k`.
* `Module.End.locallyNilpotentExp_apply_eq_exp_restrict`: on an `f`-stable subspace where `f` is
  nilpotent, the exponential is Mathlib's `IsNilpotent.exp` of the restriction.
* `Module.End.locallyNilpotentExp_symm_apply_eq_sum`: the inverse is the exponential series of
  `-f`.
* `Module.End.locallyNilpotentExp_symm`: the inverse is the exponential of `-f`.
* `Module.End.map_locallyNilpotentExp`: an additive map intertwining two locally nilpotent
  endomorphisms intertwines their exponentials.
* `Module.End.locallyNilpotentExp_apply_sub_self_mem`: the exponential moves `x` by an element of
  every submodule containing the vectors `fⁿ (f x)`.
* `Module.End.locallyNilpotentExp_apply_mem_iff`: the exponential and its inverse preserve every
  submodule which is stable under `f` and whose coefficient semiring carries a compatible
  `ℚ`-action.
* `Module.End.exists_restrict_toRatLinearMap_pow_eq_zero`: a vector killed by `f ^ n` lies in an
  `f`-stable `ℚ`-subspace on which `f ^ n` vanishes.
* `Module.End.exists_pow_locallyNilpotentExp_sub_one_apply_eq_zero`: the exponential of a locally
  nilpotent endomorphism is locally unipotent.
* `Module.End.locallyNilpotentExp_add_of_commute`: the exponential of a sum of commuting locally
  nilpotent endomorphisms is the composite of their exponentials.
* `Module.End.locallyNilpotentExp_lsmul_add_smul`: for `t` acting locally nilpotently,
  `e^{(y + z) t} = e^{y t} e^{z t}`.
* `Module.End.locallyNilpotentExp_eq_exp`: for nilpotent `f` the exponential is
  `IsNilpotent.exp f`.
* `Module.End.locallyNilpotentExp_apply_eq_sum_of_mul_eq_add`: conjugating an operator by the
  exponential of `f` applies the exponential series of its iterated commutators with `f`.
* `AddMonoidHom.locallyNilpotentExp_biadditive_of_leibniz`: a Leibniz-compatible biadditive pairing
  intertwines the exponentials of locally nilpotent endomorphisms.
* `Module.End.locallyNilpotentExp_mul_of_leibniz`: the exponential of a locally nilpotent
  derivation of a possibly noncommutative, nonassociative algebra is multiplicative.
* `Module.End.map_exp`: an additive map intertwining two nilpotent endomorphisms intertwines
  their exponentials `IsNilpotent.exp`.
* `Module.End.restrictScalars_exp`: scalar restriction commutes with `IsNilpotent.exp`.
* `Module.End.exp_apply_mem_of_forall_mem`: `IsNilpotent.exp` of an endomorphism preserves every
  submodule stable under it whose coefficient semiring carries a compatible `ℚ`-action.
* `Module.End.exp_apply_of_apply_eq_zero`: the exponential of a nilpotent endomorphism fixes the
  vectors in its kernel.
* `IsNilpotent.exp_eq_sum_range_finrank`: on a finite free module over an integral domain, the
  exponential of a nilpotent endomorphism `N` is its exponential series truncated at the rank;
  over a field, `IsNilpotent.exp_smul_eq_sum_range_finrank` is the form for `x • N`, with
  coefficients `x ^ i / i!` in the field.
* `LinearMap.exp_bilinear_of_leibniz`: a Leibniz-compatible bilinear pairing intertwines the
  exponentials of nilpotent endomorphisms.
-/

public section

open Finset

namespace Module.End

variable {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M] [Module ℚ M]
  (f : Module.End R M)

variable (hf : ∀ x, ∃ n, (f ^ n) x = 0)

/-- The truncated exponential series `∑ (fⁱ x) / i!`, as a linear map. -/
private noncomputable abbrev expLinearMap : M →ₗ[R] M :=
  locallyNilpotentSeries f hf fun i ↦ (i.factorial : ℚ)⁻¹

/-- Viewing `f` as a `ℚ`-linear map does not change its values. -/
private theorem toRatLinearMap_apply (v : M) : f.toAddMonoidHom.toRatLinearMap v = f v := by
  rw [AddMonoidHom.coe_toRatLinearMap, LinearMap.toAddMonoidHom_coe]

/-- Viewing `f` as a `ℚ`-linear map does not change its powers. -/
private theorem toRatLinearMap_pow_apply (n : ℕ) (v : M) :
    (f.toAddMonoidHom.toRatLinearMap ^ n) v = (f ^ n) v := by
  rw [_root_.pow_apply_eq_iterate, _root_.pow_apply_eq_iterate, AddMonoidHom.coe_toRatLinearMap,
    LinearMap.toAddMonoidHom_coe]

/-- The kernel of `f ^ n`, viewed as a `ℚ`-linear map, consists of the vectors killed by
`f ^ n`. -/
private theorem mem_ker_toRatLinearMap_pow_iff {n : ℕ} {x : M} :
    x ∈ LinearMap.ker (f.toAddMonoidHom.toRatLinearMap ^ n) ↔ (f ^ n) x = 0 := by
  rw [LinearMap.mem_ker, toRatLinearMap_pow_apply]

/-- **A nilpotent piece around a vector.** A vector killed by `f ^ n` lies in an `f`-stable
`ℚ`-subspace on which the `n`-th power of `f` vanishes, namely the kernel of `f ^ n`. -/
theorem exists_restrict_toRatLinearMap_pow_eq_zero {x : M} {n : ℕ} (hx : (f ^ n) x = 0) :
    ∃ (V : Submodule ℚ M) (hV : ∀ v ∈ V, f.toAddMonoidHom.toRatLinearMap v ∈ V),
      x ∈ V ∧ f.toAddMonoidHom.toRatLinearMap.restrict hV ^ n = 0 :=
  ⟨LinearMap.ker (f.toAddMonoidHom.toRatLinearMap ^ n),
    fun _ hv ↦ apply_mem_ker_pow_of_commute (Commute.refl _) hv,
    (mem_ker_toRatLinearMap_pow_iff f).2 hx, restrict_pow_eq_zero_of_le_ker _ le_rfl⟩

/-- On an `f`-stable `ℚ`-subspace `V` on which `f` is nilpotent, the exponential series of `f` at
a vector of `V` is Mathlib's `IsNilpotent.exp` of the restriction of `f` to `V`. -/
private theorem coe_exp_restrict_apply {V : Submodule ℚ M}
    (hV : ∀ v ∈ V, f.toAddMonoidHom.toRatLinearMap v ∈ V) {n : ℕ}
    (hn : f.toAddMonoidHom.toRatLinearMap.restrict hV ^ n = 0) (v : V) :
    (IsNilpotent.exp (f.toAddMonoidHom.toRatLinearMap.restrict hV) v : M) =
      expLinearMap f hf v := by
  have hpow (i : ℕ) :
      ((f.toAddMonoidHom.toRatLinearMap.restrict hV ^ i) v : M) = (f ^ i) v := by
    rw [Module.End.pow_restrict, LinearMap.coe_restrict_apply, toRatLinearMap_pow_apply]
  have hv : (f ^ n) v = 0 := by rw [← hpow, hn, LinearMap.zero_apply, Submodule.coe_zero]
  rw [IsNilpotent.exp_eq_sum hn, locallyNilpotentSeries_apply_eq_sum f hf _ hv,
    LinearMap.sum_apply, Submodule.coe_sum]
  exact sum_congr rfl fun i _ ↦ by rw [LinearMap.smul_apply, Submodule.coe_smul, hpow]

/-- The exponential series of `-f` inverts that of `f`. At a vector killed by `f ^ n`, this is
Mathlib's `IsNilpotent.exp_neg_mul_exp_self` for the restriction of `f` to an `f`-stable
`ℚ`-subspace containing the vector on which `f` is nilpotent. The endomorphism `-f` is passed as
any `g` equal to it, so that both composites of the two series are instances. -/
private theorem expLinearMap_expLinearMap_of_eq_neg {g : Module.End R M} (hfg : g = -f)
    (hg : ∀ x, ∃ n, (g ^ n) x = 0) (x : M) : expLinearMap g hg (expLinearMap f hf x) = x := by
  subst hfg
  obtain ⟨n, hn⟩ := hf x
  obtain ⟨V, hV, hx, hnil⟩ := exists_restrict_toRatLinearMap_pow_eq_zero f hn
  have hV' : ∀ v ∈ V, (-f).toAddMonoidHom.toRatLinearMap v ∈ V := fun v hv ↦ V.neg_mem (hV v hv)
  have hneg : (-f).toAddMonoidHom.toRatLinearMap.restrict hV' =
      -f.toAddMonoidHom.toRatLinearMap.restrict hV := by
    ext v
    simp only [LinearMap.coe_restrict_apply, LinearMap.neg_apply, Submodule.coe_neg,
      toRatLinearMap_apply]
  have hnil' : (-f).toAddMonoidHom.toRatLinearMap.restrict hV' ^ n = 0 := by
    rw [hneg, neg_pow (R := Module.End ℚ V), hnil, mul_zero]
  rw [← coe_exp_restrict_apply f hf hV hnil ⟨x, hx⟩, ← coe_exp_restrict_apply (-f) hg hV' hnil',
    hneg, ← _root_.mul_apply_eq_comp, IsNilpotent.exp_neg_mul_exp_self ⟨n, hnil⟩,
    _root_.one_apply_eq_self]

/-- **The exponential of a locally nilpotent endomorphism.** If every vector of `M` is killed by
some power of `f`, the exponential series `∑ (fⁱ x) / i!` is a finite sum at every vector `x`, and
it defines an `R`-linear automorphism of `M` whose inverse is the exponential series of `-f`. -/
noncomputable def locallyNilpotentExp : M ≃ₗ[R] M :=
  LinearEquiv.ofLinearMap (expLinearMap f hf)
    (expLinearMap (-f) (by simpa only [neg_pow_apply_eq_zero_iff] using hf))
    (LinearMap.ext fun x ↦
      expLinearMap_expLinearMap_of_eq_neg (-f) (by simpa only [neg_pow_apply_eq_zero_iff] using hf)
        (neg_neg f).symm hf x)
    (LinearMap.ext fun x ↦
      expLinearMap_expLinearMap_of_eq_neg f hf rfl
        (by simpa only [neg_pow_apply_eq_zero_iff] using hf) x)

/-- **The exponential as a truncated series.** At a vector killed by `f ^ k`, the exponential of
`f` is its exponential series truncated at length `k`. -/
theorem locallyNilpotentExp_apply_eq_sum {x : M} {k : ℕ} (hk : (f ^ k) x = 0) :
    locallyNilpotentExp f hf x = ∑ i ∈ range k, (i.factorial : ℚ)⁻¹ • (f ^ i) x :=
  locallyNilpotentSeries_apply_eq_sum f hf _ hk

/-- **The displacement of the exponential.** The exponential of `f` moves `x` by an element of every
submodule which contains the vectors `fⁿ (f x)` and whose coefficient semiring carries a compatible
`ℚ`-action. The submodule need not be stable under `f`. -/
theorem locallyNilpotentExp_apply_sub_self_mem {K : Type*} [Semiring K] [Module K M] [SMul ℚ K]
    [IsScalarTower ℚ K M] (S : Submodule K M) {x : M} (hx : ∀ n, (f ^ n) (f x) ∈ S) :
    locallyNilpotentExp f hf x - x ∈ S := by
  obtain ⟨k, hk⟩ := hf x
  rw [locallyNilpotentExp_apply_eq_sum f hf (pow_map_zero_of_le k.le_succ hk), sum_range_succ']
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero,
    _root_.one_apply_eq_self, add_sub_cancel_right]
  exact S.sum_mem fun n _ ↦ S.smul_of_tower_mem _ (by
    simpa only [pow_succ, _root_.mul_apply_eq_comp] using hx n)

/-- **The exponential on a nilpotent piece.** On an `f`-stable `ℚ`-subspace `V` on which `f` is
nilpotent, the exponential of `f` at a vector of `V` is Mathlib's `IsNilpotent.exp` of the
restriction of `f` to `V`. -/
theorem locallyNilpotentExp_apply_eq_exp_restrict {V : Submodule ℚ M}
    (hV : ∀ v ∈ V, f.toAddMonoidHom.toRatLinearMap v ∈ V) {n : ℕ}
    (hn : f.toAddMonoidHom.toRatLinearMap.restrict hV ^ n = 0) (v : V) :
    locallyNilpotentExp f hf v =
      (IsNilpotent.exp (f.toAddMonoidHom.toRatLinearMap.restrict hV) v : M) :=
  (coe_exp_restrict_apply f hf hV hn v).symm

/-- **The inverse of the exponential.** At a vector killed by `f ^ k`, the inverse of the
exponential of `f` is the exponential series of `-f` truncated at length `k`. -/
theorem locallyNilpotentExp_symm_apply_eq_sum {x : M} {k : ℕ} (hk : (f ^ k) x = 0) :
    (locallyNilpotentExp f hf).symm x = ∑ i ∈ range k, (i.factorial : ℚ)⁻¹ • ((-f) ^ i) x :=
  locallyNilpotentSeries_apply_eq_sum (-f) (by simpa only [neg_pow_apply_eq_zero_iff] using hf) _
    ((neg_pow_apply_eq_zero_iff f k x).2 hk)

/-- **The inverse of the exponential is the exponential of `-f`.** -/
@[simp]
theorem locallyNilpotentExp_symm :
    (locallyNilpotentExp f hf).symm =
      locallyNilpotentExp (-f) (by simpa only [neg_pow_apply_eq_zero_iff] using hf) := by
  ext x
  obtain ⟨k, hk⟩ := hf x
  rw [locallyNilpotentExp_symm_apply_eq_sum f hf hk,
    locallyNilpotentExp_apply_eq_sum (-f) _ ((neg_pow_apply_eq_zero_iff f k x).2 hk)]

/-- **The exponential preserves stable submodules**, in both directions. A submodule which is stable
under `f`, and whose coefficient semiring carries a compatible `ℚ`-action, contains the exponential
of `f` at `x` exactly when it contains `x`. -/
theorem locallyNilpotentExp_apply_mem_iff {K : Type*} [Semiring K] [Module K M] [SMul ℚ K]
    [IsScalarTower ℚ K M] {S : Submodule K M} (hS : ∀ y ∈ S, f y ∈ S) {x : M} :
    locallyNilpotentExp f hf x ∈ S ↔ x ∈ S := by
  have key {g : Module.End R M} (hg : ∀ x, ∃ n, (g ^ n) x = 0) (hgS : ∀ y ∈ S, g y ∈ S) {y : M}
      (hy : y ∈ S) : locallyNilpotentExp g hg y ∈ S :=
    sub_add_cancel (locallyNilpotentExp g hg y) y ▸ S.add_mem
      (locallyNilpotentExp_apply_sub_self_mem g hg S fun n ↦ by
        rw [_root_.pow_apply_eq_iterate]
        exact Set.MapsTo.iterate hgS n (hgS y hy)) hy
  refine ⟨fun h ↦ ?_, key hf hS⟩
  rw [← (locallyNilpotentExp f hf).symm_apply_apply x, locallyNilpotentExp_symm]
  exact key _ (fun y hy ↦ by
    simpa using S.smul_of_tower_mem (-1 : ℚ) (hS y hy)) h

/-- **Naturality of the exponential.** An additive map `g` with `g ∘ f = f' ∘ g` carries the
exponential of `f` to that of `f'`. The two endomorphisms may be linear over different semirings. -/
theorem map_locallyNilpotentExp {S N F : Type*} [Semiring S] [AddCommGroup N] [Module S N]
    [Module ℚ N] [FunLike F M N] [AddMonoidHomClass F M N] {f' : Module.End S N}
    (hf' : ∀ y, ∃ n, (f' ^ n) y = 0) (g : F) (hg : Function.Semiconj g f f') (x : M) :
    g (locallyNilpotentExp f hf x) = locallyNilpotentExp f' hf' (g x) := by
  have hpow (i : ℕ) : (f' ^ i) (g x) = g ((f ^ i) x) := by
    rw [_root_.pow_apply_eq_iterate, _root_.pow_apply_eq_iterate]
    exact (hg.iterate_right i x).symm
  obtain ⟨k, hk⟩ := hf x
  rw [locallyNilpotentExp_apply_eq_sum f hf hk,
    locallyNilpotentExp_apply_eq_sum f' hf' (k := k) (by rw [hpow, hk, map_zero]), map_sum]
  exact sum_congr rfl fun i _ ↦ by rw [hpow, map_rat_smul]

/-- The exponential depends only on the endomorphism, not on the proof of its local nilpotence. -/
theorem locallyNilpotentExp_congr {f' : Module.End R M} (hf' : ∀ x, ∃ n, (f' ^ n) x = 0)
    (h : f = f') : locallyNilpotentExp f hf = locallyNilpotentExp f' hf' := by
  subst h
  rfl

/-- **The exponential of zero is the identity.** -/
@[simp]
theorem locallyNilpotentExp_zero (h : ∀ x, ∃ n, ((0 : Module.End R M) ^ n) x = 0) :
    locallyNilpotentExp (0 : Module.End R M) h = LinearEquiv.refl R M := by
  ext x
  rw [locallyNilpotentExp_apply_eq_sum _ h (k := 1) (by simp)]
  simp

/-- **The exponential of a sum of commuting endomorphisms.** If `f` and `g` are commuting
locally nilpotent endomorphisms, the exponential of `f + g` is the composite of the exponentials
of `f` and `g`. -/
theorem locallyNilpotentExp_add_of_commute {g : Module.End R M} (hfg : Commute f g)
    (hg : ∀ x, ∃ n, (g ^ n) x = 0) (x : M) :
    locallyNilpotentExp (f + g) (exists_pow_add_apply_eq_zero_of_commute hfg hf hg) x =
      locallyNilpotentExp f hf (locallyNilpotentExp g hg x) := by
  -- At a vector `x` killed by `f ^ k` and `g ^ m`, this is Mathlib's
  -- `IsNilpotent.exp_add_of_commute` for the restrictions of `f` and `g` to the `ℚ`-subspace
  -- `ker (f ^ k) ⊓ ker (g ^ m)`, which both preserve and on which both are nilpotent.
  obtain ⟨k, hk⟩ := hf x
  obtain ⟨m, hm⟩ := hg x
  set F := f.toAddMonoidHom.toRatLinearMap
  set G := g.toAddMonoidHom.toRatLinearMap
  have hFG : Commute F G := LinearMap.ext fun v ↦ by
    simpa [F, G] using LinearMap.congr_fun hfg.eq v
  set V := LinearMap.ker (F ^ k) ⊓ LinearMap.ker (G ^ m)
  have hVF : ∀ v ∈ V, F v ∈ V := fun _ ↦
    apply_mem_ker_pow_inf_ker_pow_of_commute (Commute.refl F) hFG.symm
  have hVG : ∀ v ∈ V, G v ∈ V := fun _ ↦
    apply_mem_ker_pow_inf_ker_pow_of_commute hFG (Commute.refl G)
  have hsum : (f + g).toAddMonoidHom.toRatLinearMap = F + G := LinearMap.ext fun v ↦ by
    simp [F, G]
  have hVFG : ∀ v ∈ V, (f + g).toAddMonoidHom.toRatLinearMap v ∈ V := fun v hv ↦ by
    rw [hsum]
    exact V.add_mem (hVF v hv) (hVG v hv)
  have hres : (f + g).toAddMonoidHom.toRatLinearMap.restrict hVFG =
      F.restrict hVF + G.restrict hVG := by
    ext v
    simp [F, G]
  have hFk : F.restrict hVF ^ k = 0 := restrict_pow_eq_zero_of_le_ker hVF inf_le_left
  have hGm : G.restrict hVG ^ m = 0 := restrict_pow_eq_zero_of_le_ker hVG inf_le_right
  have hc := LinearMap.restrict_commute hFG hVF hVG
  have hn := ker_pow_inf_ker_pow_le_ker_add_pow_of_commute hFG k m
  rw [← hsum] at hn
  have hx : x ∈ V :=
    Submodule.mem_inf.2 ⟨(mem_ker_toRatLinearMap_pow_iff f).2 hk,
      (mem_ker_toRatLinearMap_pow_iff g).2 hm⟩
  rw [locallyNilpotentExp_apply_eq_exp_restrict (f + g) _ hVFG
    (restrict_pow_eq_zero_of_le_ker hVFG hn) ⟨x, hx⟩, hres,
    IsNilpotent.exp_add_of_commute hc ⟨k, hFk⟩ ⟨m, hGm⟩, _root_.mul_apply_eq_comp,
    ← locallyNilpotentExp_apply_eq_exp_restrict f hf hVF hFk,
    ← locallyNilpotentExp_apply_eq_exp_restrict g hg hVG hGm]

/-- For a nilpotent endomorphism, the exponential is Mathlib's `IsNilpotent.exp`. -/
theorem locallyNilpotentExp_eq_exp (hnil : IsNilpotent f) :
    (locallyNilpotentExp f hnil.exists_pow_apply_eq_zero : Module.End R M) = IsNilpotent.exp f := by
  obtain ⟨k, hk⟩ := hnil
  ext x
  rw [LinearEquiv.coe_toLinearMap,
    locallyNilpotentExp_apply_eq_sum f _ (by rw [hk, LinearMap.zero_apply]),
    IsNilpotent.exp_eq_sum hk, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply]

/-- **Naturality of Mathlib's exponential.** An additive map `g` with `g ∘ f = f' ∘ g` carries
`IsNilpotent.exp f` to `IsNilpotent.exp f'` for nilpotent `f` and `f'`. The two endomorphisms may
be linear over different semirings. -/
theorem map_exp {S N F : Type*} [Semiring S] [AddCommGroup N] [Module S N] [Module ℚ N]
    [FunLike F M N] [AddMonoidHomClass F M N] {f' : Module.End S N} (hnil : IsNilpotent f)
    (hnil' : IsNilpotent f') (g : F) (hg : Function.Semiconj g f f') (x : M) :
    g (IsNilpotent.exp f x) = IsNilpotent.exp f' (g x) := by
  rw [← LinearMap.congr_fun (locallyNilpotentExp_eq_exp f hnil) x,
    ← LinearMap.congr_fun (locallyNilpotentExp_eq_exp f' hnil') (g x), LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap]
  exact map_locallyNilpotentExp f _ _ g hg x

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

section Lsmul

variable {F K X : Type*} [CommSemiring F] [CommSemiring K] [Algebra F K] [AddCommGroup X]
  [Module K X] [Module ℚ X] {t : K} (ht : ∀ v : X, ∃ n, t ^ n • v = 0)

include ht in
/-- **`e^{(y + z) t} = e^{y t} e^{z t}`.** For `t ∈ K` acting locally nilpotently on `X` and
scalars `y`, `z` of a `K`-algebra structure, the exponential of `(y + z) • t`, acting through
`Algebra.lsmul`, is the composite of the exponentials of `y • t` and `z • t`. -/
theorem locallyNilpotentExp_lsmul_add_smul (y z : F) (v : X) :
    locallyNilpotentExp _ (Algebra.exists_pow_lsmul_smul_apply_eq_zero ht (y + z)) v =
      locallyNilpotentExp _ (Algebra.exists_pow_lsmul_smul_apply_eq_zero ht y)
        (locallyNilpotentExp _ (Algebra.exists_pow_lsmul_smul_apply_eq_zero ht z) v) := by
  have hc : Commute (Algebra.lsmul K K X (y • t)) (Algebra.lsmul K K X (z • t)) :=
    (Commute.all _ _).map _
  have hyz : Algebra.lsmul K K X ((y + z) • t) =
      Algebra.lsmul K K X (y • t) + Algebra.lsmul K K X (z • t) := by
    rw [add_smul, map_add]
  rw [locallyNilpotentExp_congr _ _ (hyz ▸ Algebra.exists_pow_lsmul_smul_apply_eq_zero ht (y + z))
    hyz]
  exact locallyNilpotentExp_add_of_commute _ _ hc _ v

end Lsmul

end Module.End

section BiadditivePairings

open TensorProduct

/-- **A Leibniz-compatible biadditive pairing intertwines locally nilpotent exponentials.** If
`D₃ (B x y) = B x (D₂ y) + B (D₁ x) y` for locally nilpotent `D₁`, `D₂` and `D₃`, then
`exp D₃ (B x y) = B (exp D₁ x) (exp D₂ y)`. The three endomorphisms may be linear over different
semirings. -/
theorem AddMonoidHom.locallyNilpotentExp_biadditive_of_leibniz {R₁ R₂ R₃ M N P : Type*}
    [Semiring R₁] [Semiring R₂] [Semiring R₃]
    [AddCommGroup M] [Module R₁ M] [Module ℚ M] [AddCommGroup N] [Module R₂ N] [Module ℚ N]
    [AddCommGroup P] [Module R₃ P] [Module ℚ P] (B : M →+ N →+ P)
    {D₁ : Module.End R₁ M} {D₂ : Module.End R₂ N} {D₃ : Module.End R₃ P}
    (h : ∀ x y, D₃ (B x y) = B x (D₂ y) + B (D₁ x) y)
    (h₁ : ∀ x, ∃ n, (D₁ ^ n) x = 0) (h₂ : ∀ y, ∃ n, (D₂ ^ n) y = 0)
    (h₃ : ∀ z, ∃ n, (D₃ ^ n) z = 0) (x : M) (y : N) :
    D₃.locallyNilpotentExp h₃ (B x y) =
      B (D₁.locallyNilpotentExp h₁ x) (D₂.locallyNilpotentExp h₂ y) := by
  -- As in `Module.End.exp_mul_of_derivation`, the pairing carries the sum of the commuting
  -- endomorphisms `1 ⊗ D₂` and `D₁ ⊗ 1` of `M ⊗ N` to `D₃`.
  let DL : Module.End ℤ (M ⊗[ℤ] N) := D₂.toAddMonoidHom.toIntLinearMap.lTensor M
  let DR : Module.End ℤ (M ⊗[ℤ] N) := D₁.toAddMonoidHom.toIntLinearMap.rTensor N
  have hL (x : M) : Function.Semiconj (TensorProduct.mk ℤ M N x) D₂ DL := fun y ↦ by simp [DL]
  have hR (y : N) : Function.Semiconj ((TensorProduct.mk ℤ M N).flip y) D₁ DR := fun x ↦ by
    simp [DR]
  have hDL : ∀ t, ∃ n, (DL ^ n) t = 0 := Module.End.exists_pow_apply_eq_zero_of_tmul fun x y ↦
    (h₂ y).imp fun n hn ↦ by
      rw [pow_apply_eq_iterate] at hn ⊢
      simpa [hn] using ((hL x).iterate_right n y).symm
  have hDR : ∀ t, ∃ n, (DR ^ n) t = 0 := Module.End.exists_pow_apply_eq_zero_of_tmul fun x y ↦
    (h₁ x).imp fun n hn ↦ by
      rw [pow_apply_eq_iterate] at hn ⊢
      simpa [hn] using ((hR y).iterate_right n x).symm
  have hc : Commute DL DR := (Module.End.commute_rTensor_lTensor _ _).symm
  let m : M ⊗[ℤ] N →+ P := TensorProduct.liftAddHom B fun r x y ↦ by simp
  have hm (t) : m ((DL + DR) t) = D₃ (m t) := by
    induction t with
    | tmul x y => simp [DL, DR, m, h]
    | add a b ha hb => simp only [map_add, ha, hb]
  have key := Module.End.map_locallyNilpotentExp (DL + DR)
    (Module.End.exists_pow_add_apply_eq_zero_of_commute hc hDL hDR) h₃ m hm (x ⊗ₜ y)
  have e₁ := Module.End.map_locallyNilpotentExp D₁ h₁ hDR _ (hR y) x
  have e₂ := Module.End.map_locallyNilpotentExp D₂ h₂ hDL _ (hL (D₁.locallyNilpotentExp h₁ x)) y
  simp only [LinearMap.flip_apply, TensorProduct.mk_apply] at e₁ e₂
  rw [Module.End.locallyNilpotentExp_add_of_commute DL hDL hc hDR, ← e₁, ← e₂] at key
  simpa [m] using key.symm

namespace Module.End

/-- **Conjugation by an exponential.** Let `f` be a locally nilpotent endomorphism and let
`g 0, g 1, …` be the iterated commutators `g (i + 1) = f * g i - g i * f` of `f` with `g 0`. If the
operators `g i` with `i ≥ k` kill all the vectors `fʲ x`, then
`exp f (g 0 x) = (∑_{i < k} g i / i!) (exp f x)`. The iterated commutators need only be nilpotent on
the orbit of `x`, not as operators. -/
theorem locallyNilpotentExp_apply_eq_sum_of_mul_eq_add {R M : Type*} [Semiring R] [AddCommGroup M]
    [Module R M] [Module ℚ M] (f : Module.End R M) (hf : ∀ x, ∃ n, (f ^ n) x = 0)
    {g : ℕ → Module.End R M} (hg : ∀ i, f * g i = g (i + 1) + g i * f) {k : ℕ} {x : M}
    (hk : ∀ i ≥ k, ∀ j, g i ((f ^ j) x) = 0) :
    locallyNilpotentExp f hf (g 0 x) =
      ∑ i ∈ range k, (i.factorial : ℚ)⁻¹ • g i (locallyNilpotentExp f hf x) := by
  obtain ⟨m, hm⟩ := hf x
  let F (p : ℕ × ℕ) : M := (p.1.factorial : ℚ)⁻¹ • (p.2.factorial : ℚ)⁻¹ • g p.1 ((f ^ p.2) x)
  have hF {p : ℕ × ℕ} (hp : p ∉ range k ×ˢ range m) : F p = 0 := by
    rw [mem_product, mem_range, mem_range, not_and_or, not_lt, not_lt] at hp
    rcases hp with hp | hp
    · simp [F, hk _ hp]
    · simp [F, pow_map_zero_of_le hp hm]
  have hterm (n : ℕ) : (n.factorial : ℚ)⁻¹ • (f ^ n) (g 0 x) = ∑ p ∈ antidiagonal n, F p := by
    rw [← mul_apply_eq_comp, TauCeti.Associative.pow_mul_eq_sum_of_mul_eq_add
      (fun i ↦ (hg i).trans (add_comm _ _)), LinearMap.sum_apply, smul_sum]
    refine sum_congr rfl fun p hp ↦ ?_
    simp only [F, LinearMap.smul_apply, mul_apply_eq_comp, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      Nat.inv_factorial_mul_choose n p.1 p.2 (mem_antidiagonal.1 hp)]
  have hzero : (f ^ (k + m)) (g 0 x) = 0 := by
    have h : ∑ p ∈ antidiagonal (k + m), F p = 0 := sum_eq_zero fun p hp ↦ hF <| by
      have := mem_antidiagonal.1 hp
      simp only [mem_product, mem_range]
      omega
    rwa [← hterm, smul_eq_zero_iff_right (by positivity)] at h
  rw [locallyNilpotentExp_apply_eq_sum f hf hzero, locallyNilpotentExp_apply_eq_sum f hf hm]
  calc _ = ∑ n ∈ range (k + m), ∑ p ∈ range k ×ˢ range m with p.1 + p.2 = n, F p := by
        refine sum_congr rfl fun n _ ↦ (hterm n).trans (sum_subset_zero_on_sdiff ?_ ?_ ?_).symm
        · exact fun p hp ↦ mem_antidiagonal.2 (mem_filter.1 hp).2
        · refine fun p hp ↦ hF fun hp' ↦ (mem_sdiff.1 hp).2 (mem_filter.2 ⟨hp', ?_⟩)
          exact mem_antidiagonal.1 (mem_sdiff.1 hp).1
        · exact fun _ _ ↦ rfl
    _ = ∑ p ∈ range k ×ˢ range m, F p := sum_fiberwise_of_maps_to (fun p hp ↦ by
        simp only [mem_product, mem_range] at hp ⊢; omega) F
    _ = _ := by
        rw [sum_product]
        exact sum_congr rfl fun i _ ↦ by simp [F, map_sum, smul_sum, map_rat_smul]

variable {R A : Type*} [Semiring R] [NonUnitalNonAssocRing A] [Module R A] [Module ℚ A]
  {f : Module.End R A}

/-- **The exponential of a locally nilpotent derivation is multiplicative.** Neither associativity
nor commutativity of the multiplication is required. -/
theorem locallyNilpotentExp_mul_of_leibniz (hleib : ∀ x y : A, f (x * y) = f x * y + x * f y)
    (hf : ∀ x, ∃ n, (f ^ n) x = 0) (x y : A) :
    locallyNilpotentExp f hf (x * y) = locallyNilpotentExp f hf x * locallyNilpotentExp f hf y :=
  AddMonoidHom.mul.locallyNilpotentExp_biadditive_of_leibniz
    (fun x y ↦ (hleib x y).trans (add_comm _ _)) hf hf hf x y

end Module.End

end BiadditivePairings

/-!
### Nilpotent exponentials and algebra automorphisms

This section studies Mathlib's `IsNilpotent.exp` of an endomorphism. It commutes with scalar
restriction and preserves stable submodules whose coefficient semiring carries a compatible
`ℚ`-action. For a nilpotent endomorphism it fixes the vectors in the kernel, and a
Leibniz-compatible bilinear pairing intertwines the exponentials of nilpotent endomorphisms.
Consequently, a nilpotent derivation of an algebra exponentiates to an algebra automorphism.
-/

section BilinearPairings

namespace LinearMap

open IsNilpotent

variable {R M N P : Type*} [CommSemiring R]
  [AddCommGroup M] [Module R M] [Module ℚ M]
  [AddCommGroup N] [Module R N] [Module ℚ N]
  [AddCommGroup P] [Module R P] [Module ℚ P]

/-- A Leibniz-compatible bilinear pairing intertwines nilpotent exponentials.

This generalizes `Module.End.exp_mul_of_derivation` from algebra multiplication to an `R`-bilinear
pairing. It is the nilpotent case of `AddMonoidHom.locallyNilpotentExp_biadditive_of_leibniz`. -/
theorem exp_bilinear_of_leibniz
    (f : M →ₗ[R] N →ₗ[R] P)
    (D₁ : Module.End R M) (D₂ : Module.End R N) (D₃ : Module.End R P)
    (h : ∀ x y, D₃ (f x y) = f x (D₂ y) + f (D₁ x) y)
    (h₁ : IsNilpotent D₁) (h₂ : IsNilpotent D₂) (h₃ : IsNilpotent D₃)
    (x : M) (y : N) :
    exp D₃ (f x y) = f (exp D₁ x) (exp D₂ y) := by
  simpa only [← Module.End.locallyNilpotentExp_eq_exp, h₁, h₂, h₃, LinearEquiv.coe_toLinearMap,
    AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearMap.toAddMonoidHom'_apply] using
    (LinearMap.toAddMonoidHom'.comp f.toAddMonoidHom).locallyNilpotentExp_biadditive_of_leibniz h
      h₁.exists_pow_apply_eq_zero h₂.exists_pow_apply_eq_zero h₃.exists_pow_apply_eq_zero x y

end LinearMap

end BilinearPairings

namespace Module.End

section RestrictScalars

variable {R S M : Type*} [Semiring R] [Semiring S] [AddCommGroup M]
  [Module R M] [Module S M] [Module ℚ M] [LinearMap.CompatibleSMul M M R S]

/-- Restricting the scalars of an endomorphism commutes with Mathlib's exponential. For a
non-nilpotent endomorphism both sides are the junk value `0`, since scalar restriction preserves
and reflects nilpotence. -/
@[simp]
theorem restrictScalars_exp (D : Module.End S M) :
    (IsNilpotent.exp D).restrictScalars R = IsNilpotent.exp (D.restrictScalars R) := by
  by_cases hD : IsNilpotent D
  · simpa only [restrictScalarsRingHom_apply] using hD.map_exp (restrictScalarsRingHom R S M)
  · rw [IsNilpotent.exp_eq_zero_of_not_isNilpotent hD,
      IsNilpotent.exp_eq_zero_of_not_isNilpotent (isNilpotent_restrictScalars_iff.not.2 hD),
      LinearMap.restrictScalars_zero]

end RestrictScalars

/-! ### Invariant submodules

Mathlib's exponential of an endomorphism preserves every submodule stable under it whose
coefficient semiring carries a compatible `ℚ`-action. The compatibility is expressed by
`SMul ℚ K`, `Module ℚ M`, and `IsScalarTower ℚ K M`; the endomorphism may use a different
semiring.
-/

/-- With compatible `ℚ`-actions on the semiring and the module, Mathlib's exponential preserves
every submodule stable under its endomorphism. -/
theorem exp_apply_mem_of_forall_mem {R K M : Type*} [Semiring R] [Semiring K] [AddCommGroup M]
    [Module R M] [Module K M] [Module ℚ M] [SMul ℚ K] [IsScalarTower ℚ K M]
    (D : Module.End R M) (S : Submodule K M)
    (hS : ∀ x ∈ S, D x ∈ S) {x : M} (hx : x ∈ S) :
    IsNilpotent.exp D x ∈ S := by
  have hpow : ∀ n : ℕ, (D ^ n) x ∈ S := by
    intro n
    induction n generalizing x with
    | zero => simpa
    | succ n ih =>
      rw [pow_succ, _root_.mul_apply_eq_comp]
      exact ih (hS x hx)
  rw [IsNilpotent.exp, LinearMap.sum_apply]
  exact S.sum_mem fun n _ => S.smul_of_tower_mem _ (hpow n)

/-- Exponentiating a nilpotent endomorphism fixes every vector in its kernel. -/
theorem exp_apply_of_apply_eq_zero {R M : Type*} [Semiring R] [AddCommGroup M]
    [Module R M] [Module ℚ M] (D : Module.End R M) (hD : IsNilpotent D) {m : M}
    (hm : D m = 0) : IsNilpotent.exp D m = m := by
  have h : (D ^ 1) • m = 0 := by simpa using hm
  simpa using IsNilpotent.exp_smul_eq_sum h hD

section AlgebraAutomorphisms

variable {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A] [Module ℚ A]

/-- The exponential of a nilpotent associative derivation is an algebra automorphism. -/
noncomputable def expAlgEquiv (D : Module.End R A)
    (hder : ∀ a b, D (a * b) = a * D b + D a * b) (hD : IsNilpotent D) :
    A ≃ₐ[R] A :=
  AlgEquiv.ofBijective
    (AlgHom.ofLinearMap (IsNilpotent.exp D)
      (exp_apply_of_apply_eq_zero D hD (by simpa using hder 1 1))
      (LinearMap.exp_bilinear_of_leibniz (LinearMap.mul R A) D D D hder hD hD hD))
    ((Module.End.isUnit_iff _).mp hD.isUnit_exp)

/-- The automorphism acts by Mathlib's exponential. -/
theorem expAlgEquiv_apply (D : Module.End R A)
    (hder : ∀ a b, D (a * b) = a * D b + D a * b) (hD : IsNilpotent D) (a : A) :
    D.expAlgEquiv hder hD a = IsNilpotent.exp D a :=
  -- By definition. `AlgEquiv.ofBijective_apply` cannot rewrite it: the `map_mul` field is the
  -- `LinearMap.mul` form of `LinearMap.exp_bilinear_of_leibniz`, equal to `f (x * y) = f x * f y`
  -- only after unfolding `LinearMap.mul`.
  (rfl)

/-- The underlying map of the automorphism is Mathlib's exponential. -/
@[simp]
theorem expAlgEquiv_toLinearMap (D : Module.End R A)
    (hder : ∀ a b, D (a * b) = a * D b + D a * b) (hD : IsNilpotent D) :
    (D.expAlgEquiv hder hD : A →ₗ[R] A) = IsNilpotent.exp D :=
  LinearMap.ext (expAlgEquiv_apply D hder hD)

/-- The inverse acts by the exponential of the negative endomorphism. -/
theorem expAlgEquiv_symm_apply (D : Module.End R A)
    (hder : ∀ a b, D (a * b) = a * D b + D a * b) (hD : IsNilpotent D) (a : A) :
    (D.expAlgEquiv hder hD).symm a = IsNilpotent.exp (-D) a := by
  apply (D.expAlgEquiv hder hD).injective
  simp only [AlgEquiv.apply_symm_apply, expAlgEquiv_apply]
  exact (LinearMap.congr_fun hD.exp_mul_exp_neg_self a).symm

/-- The zero derivation exponentiates to the identity algebra automorphism. -/
@[simp]
theorem expAlgEquiv_zero (hder : ∀ a b, (0 : Module.End R A) (a * b) =
    a * (0 : Module.End R A) b + (0 : Module.End R A) a * b)
    (hD : IsNilpotent (0 : Module.End R A)) :
    (0 : Module.End R A).expAlgEquiv hder hD = AlgEquiv.refl := by
  ext
  simp [expAlgEquiv_apply]

/-- The inverse of a derivation's exponential automorphism is the exponential of its negation. -/
@[simp]
theorem expAlgEquiv_symm (D : Module.End R A)
    (hder : ∀ a b, D (a * b) = a * D b + D a * b) (hD : IsNilpotent D) :
    (D.expAlgEquiv hder hD).symm = (-D).expAlgEquiv
      (fun a b => by simp [hder a b, add_comm]) hD.neg := by
  ext
  simp [expAlgEquiv_apply, expAlgEquiv_symm_apply]

end AlgebraAutomorphisms

section RestrictScalars

variable {R S A : Type*} [CommSemiring R] [CommSemiring S] [Ring A]
  [Algebra R S] [Algebra S A] [Algebra R A] [IsScalarTower R S A] [Module ℚ A]

/-- Scalar restriction commutes with exponentiating a nilpotent derivation. -/
@[simp]
theorem restrictScalars_expAlgEquiv (D : Module.End S A)
    (hder : ∀ a b, D (a * b) = a * D b + D a * b) (hD : IsNilpotent D) :
    (D.expAlgEquiv hder hD).restrictScalars R =
      Module.End.expAlgEquiv (D.restrictScalars R) (fun a b => hder a b)
        ((isNilpotent_restrictScalars_iff (R := R) (D := D)).2 hD) := by
  ext a
  rw [AlgEquiv.restrictScalars_apply, expAlgEquiv_apply, ← LinearMap.restrictScalars_apply R,
    restrictScalars_exp]
  exact (expAlgEquiv_apply _ _ _ a).symm

end RestrictScalars

end Module.End

section FiniteFree

/-- On a finite free module over an integral domain, the exponential of a nilpotent endomorphism
`N` is the sum of `(i!)⁻¹ • N ^ i` over `i < finrank R M`. -/
theorem IsNilpotent.exp_eq_sum_range_finrank {R M : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M] [Module ℚ M]
    {N : Module.End R M} (hN : IsNilpotent N) :
    IsNilpotent.exp N =
      ∑ i ∈ range (Module.finrank R M), (i.factorial : ℚ)⁻¹ • N ^ i := by
  refine IsNilpotent.exp_eq_sum ?_
  have h := N.aeval_self_charpoly
  rwa [hN.charpoly_eq_X_pow_finrank, map_pow, Polynomial.aeval_X] at h

/-- On a finite-dimensional vector space, the exponential of a multiple `x • N` of a nilpotent
endomorphism `N` is the sum of `(x ^ i / i!) • N ^ i` over `i < finrank K V`. -/
theorem IsNilpotent.exp_smul_eq_sum_range_finrank {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [Module ℚ V] {N : Module.End K V} (hN : IsNilpotent N)
    (x : K) :
    IsNilpotent.exp (x • N) =
      ∑ i ∈ range (Module.finrank K V), (x ^ i / (i.factorial : K)) • N ^ i := by
  rw [(hN.smul x).exp_eq_sum_range_finrank]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_pow, inv_natCast_smul_eq ℚ K, smul_smul, div_eq_inv_mul]

end FiniteFree
