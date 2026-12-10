/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.FieldTheory.Finite.Minpoly.Orbit

import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.Data.Nat.ModEq
import TauCeti.FieldTheory.Finite.Minpoly.BaseChange

/-!
# Base change of `k[X]/(P)` along an extension of finite fields

Let `k ⊆ k'` be finite fields, `q = |k|`, `l = [k' : k]`, `P ∈ k[X]` irreducible of degree `r`
with a root `x` in a field `K ⊇ k'`, and `d = gcd(r, l)`. Over `k'`, `P` is a unit times the
product of the `d` distinct minimal polynomials of the `x ^ q ^ j`, `j < d`, each of degree `r / d`
(`Irreducible.map_eq_C_leadingCoeff_mul_prod_minpoly_pow_card_pow`). This file describes the
corresponding splitting of the `k'`-algebra `k' ⊗_k k[X]/(P)`.

For a root `y` of `P` in a `k'`-algebra `C`, `AdjoinRoot.evalTensor y` is the `k'`-algebra map
`k' ⊗_k k[X]/(P) → C`, `c ⊗ b ↦ c · b(y)`. Write `ψ_a = AdjoinRoot.evalTensorPow k' hx a` for the
evaluation at `x ^ q ^ a`. Then:

* `ψ_a` depends only on `a` modulo `r`, the `|k'|`-th power map sends `ψ_a` to `ψ_{a + l}`, and
  twisting the factor `k'` by a power `F ^ s` of the Frobenius `F` of `k'/k` turns `ψ_0` into
  `ψ_{r l - s} ^ q ^ s`. In particular `ψ_0` of the norm `∏_{τ ∈ Gal(k'/k)} (τ ⊗ 1) t` is
  `∏_{s < l} ψ_{r l - s}(t) ^ q ^ s` (`AdjoinRoot.evalTensorPow_zero_prod_map`).
* `t ↦ (ψ_{r - j} t)_{j < d}` is an isomorphism of `k'`-algebras from `k' ⊗_k k[X]/(P)` onto
  `k'(x) ^ d` (`AdjoinRoot.bijective_evalTensorPi`). It is injective because the `ψ_{r - j}`
  followed by the powers of the Frobenius of `k'` are evaluations at `r` distinct roots of `P`,
  which separate the points of `k' ⊗_k k[X]/(P)`
  (`AdjoinRoot.eq_zero_of_forall_evalTensor_eq_zero`), and both sides have dimension `r` over `k'`.

This is the splitting of the torus `(k' ⊗_k k[X]/(P))ˣ` used in Shintani lifting of Green's
characters along `k'/k`.

## Main results

* `AdjoinRoot.evalTensor`: the evaluation `k' ⊗_k k[X]/(P) → C` at a root of `P`.
* `AdjoinRoot.evalTensorPow_zero_prod_map`: `ψ_0` of the norm from `k' ⊗_k k[X]/(P)`.
* `AdjoinRoot.bijective_evalTensorPi`: `k' ⊗_k k[X]/(P) ≅ k'(x) ^ gcd(deg P, [k' : k])`.

## References

* The matching of the Frobenius twists of `k'` with the conjugates of `x` follows the proof of
  `New.exists_isChar_descendsTo_labelChar` in `src/Lib/LocalGL/Shintani/LiftingGreenCharacters.lean`
  of the folder `grh` of https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic PBC); the
  isomorphism with `k'(x) ^ d` is not stated there.
-/

public section

open Module Polynomial
open scoped IntermediateField TensorProduct

namespace AdjoinRoot

section EvalTensor

variable {k k' C : Type*} [Field k] [Field k'] [Algebra k k'] [CommRing C] [Algebra k C]
  [Algebra k' C] [IsScalarTower k k' C] {P : k[X]}

/-- The `k'`-algebra map `k' ⊗_k k[X]/(P) → C`, `c ⊗ b ↦ c · b(y)`, for a root `y ∈ C` of `P`. -/
noncomputable def evalTensor (y : C) (hy : aeval y P = 0) : k' ⊗[k] AdjoinRoot P →ₐ[k'] C :=
  Algebra.TensorProduct.lift (Algebra.ofId k' C)
    (AdjoinRoot.liftAlgHom P (Algebra.ofId k C) y (by rwa [aeval_def] at hy))
    fun _ _ ↦ Commute.all _ _

/-- `evalTensor y` sends `c ⊗ b` to `c · b(y)`. -/
@[simp]
theorem evalTensor_tmul (y : C) (hy : aeval y P = 0) (c : k') (b : AdjoinRoot P) :
    evalTensor y hy (c ⊗ₜ b) =
      algebraMap k' C c * AdjoinRoot.liftAlgHom P (Algebra.ofId k C) y
        (by rwa [aeval_def] at hy) b :=
  Algebra.TensorProduct.lift_tmul _ _ _ c b

/-- `evalTensor y` sends `1 ⊗ X` to the root `y`. -/
theorem evalTensor_one_tmul_root (y : C) (hy : aeval y P = 0) :
    evalTensor y hy (1 ⊗ₜ AdjoinRoot.root P : k' ⊗[k] AdjoinRoot P) = y := by
  simp [AdjoinRoot.liftAlgHom_root]

/-- `evalTensor` depends only on the root. -/
theorem evalTensor_congr {y y' : C} (hy : aeval y P = 0) (hy' : aeval y' P = 0) (h : y = y') :
    evalTensor (k' := k') y hy = evalTensor y' hy' := by
  subst h; rfl

/-- Composing with an algebra map `f : C → D` evaluates at `f y`. -/
theorem comp_evalTensor {D : Type*} [CommRing D] [Algebra k D] [Algebra k' D]
    [IsScalarTower k k' D] (f : C →ₐ[k'] D) (y : C) (hy : aeval y P = 0) :
    f.comp (evalTensor y hy) =
      evalTensor (f y) (by simpa [hy] using aeval_algHom_apply (f.restrictScalars k) y P) := by
  refine Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AdjoinRoot.algHom_ext ?_)
  simp [AdjoinRoot.liftAlgHom_root]

/-- The Frobenius of `k'` (the `|k'|`-th power map) moves the root: `(evalTensor y t) ^ |k'| ^ n`
is `evalTensor (y ^ |k'| ^ n) t`. -/
theorem evalTensor_pow_card_pow [Fintype k'] (y : C) (hy : aeval y P = 0) (n : ℕ)
    (hy' : aeval (y ^ Fintype.card k' ^ n) P = 0) (t : k' ⊗[k] AdjoinRoot P) :
    evalTensor y hy t ^ Fintype.card k' ^ n = evalTensor _ hy' t := by
  have hf (z : C) : (FiniteField.frobeniusAlgHom k' C ^ n) z = z ^ Fintype.card k' ^ n := by
    rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]
  rw [← hf, ← AlgHom.comp_apply, comp_evalTensor, evalTensor_congr _ hy' (hf y)]

/-- Twisting the factor `k'` by a power `F ^ s` of the Frobenius `F` of `k'/k` is undone by the
`|k| ^ s`-th power map: if `y ^ |k| ^ s = x`, then
`evalTensor x ((F ^ s ⊗ 1) t) = (evalTensor y t) ^ |k| ^ s`. -/
theorem evalTensor_map_frobenius_pow [Fintype k] [Algebra.IsAlgebraic k k'] (s : ℕ) {x y : C}
    (hx : aeval x P = 0) (hy : aeval y P = 0) (hyx : y ^ Fintype.card k ^ s = x)
    (t : k' ⊗[k] AdjoinRoot P) :
    evalTensor x hx (Algebra.TensorProduct.map
        (FiniteField.frobeniusAlgEquivOfAlgebraic k k' ^ s).toAlgHom (AlgHom.id k _) t) =
      evalTensor y hy t ^ Fintype.card k ^ s := by
  have hf (z : C) : (FiniteField.frobeniusAlgHom k C ^ s) z = z ^ Fintype.card k ^ s := by
    rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]
  have key : ((evalTensor x hx).restrictScalars k).comp (Algebra.TensorProduct.map
      (FiniteField.frobeniusAlgEquivOfAlgebraic k k' ^ s).toAlgHom (AlgHom.id k _)) =
      (FiniteField.frobeniusAlgHom k C ^ s).comp ((evalTensor y hy).restrictScalars k) := by
    refine Algebra.TensorProduct.ext (AlgHom.ext fun c ↦ ?_) (AdjoinRoot.algHom_ext ?_)
    · simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.map_tmul, AlgHom.restrictScalars_apply, evalTensor_tmul,
        map_one, mul_one, hf]
      rw [AlgEquiv.coe_toAlgHom, AlgEquiv.coe_pow,
        FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, map_pow]
    · simpa [AdjoinRoot.liftAlgHom_root, FiniteField.coe_frobeniusAlgHom, pow_iterate] using
        hyx.symm
  have := congrArg (· t) key
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at this
  rw [this, hf]

end EvalTensor

section FrobeniusConjugates

variable {k k' K : Type*} [Field k] [Finite k] [Field k'] [Fintype k'] [Algebra k k'] [Field K]
  [Algebra k K] [Algebra k' K] [IsScalarTower k k' K] {P : k[X]} {x : K}

variable (k') in
/-- The evaluation `ψ_a : k' ⊗_k k[X]/(P) → K` at the Frobenius conjugate `x ^ |k| ^ a`. -/
noncomputable abbrev evalTensorPow (hx : aeval x P = 0) (a : ℕ) :
    k' ⊗[k] AdjoinRoot P →ₐ[k'] K :=
  evalTensor (x ^ Nat.card k ^ a) (TauCeti.FiniteField.aeval_pow_card_pow_eq_zero hx a)

omit [Fintype k'] in
/-- `ψ_a` only depends on `a` modulo `deg P`. -/
theorem evalTensorPow_congr (hP : Irreducible P) (hx : aeval x P = 0) {a b : ℕ}
    (h : a ≡ b [MOD P.natDegree]) : evalTensorPow k' hx a = evalTensorPow k' hx b := by
  have := Fintype.ofFinite k
  refine evalTensor_congr _ _ ?_
  rw [Nat.card_eq_fintype_card]
  exact (TauCeti.FiniteField.pow_card_pow_eq_pow_card_pow_iff hP hx).2 h

/-- The `|k'| ^ n`-th power map sends `ψ_a` to `ψ_{a + [k' : k] n}`. -/
theorem evalTensorPow_pow_card_pow (hx : aeval x P = 0) (a n : ℕ) (t : k' ⊗[k] AdjoinRoot P) :
    evalTensorPow k' hx a t ^ Fintype.card k' ^ n =
      evalTensorPow k' hx (a + finrank k k' * n) t := by
  have := Fintype.ofFinite k
  have h : (x ^ Nat.card k ^ a) ^ Fintype.card k' ^ n = x ^ Nat.card k ^ (a + finrank k k' * n) :=
    by rw [Module.card_eq_pow_finrank (K := k) (V := k'), Nat.card_eq_fintype_card, ← pow_mul,
      ← pow_mul, ← pow_add]
  rw [evalTensorPow,
    evalTensor_pow_card_pow _ _ _ (h ▸ TauCeti.FiniteField.aeval_pow_card_pow_eq_zero hx _),
    evalTensor_congr _ _ h]

omit [Fintype k'] in
/-- Twisting `k'` by `F ^ s`, for `F` the Frobenius of `k'/k`, turns `ψ_0` into the
`|k| ^ s`-th power of `ψ_a` whenever `deg P ∣ a + s`. -/
theorem evalTensorPow_zero_map_frobenius_pow [Fintype k] [Finite k'] (hP : Irreducible P)
    (hx : aeval x P = 0) {a s : ℕ} (h : P.natDegree ∣ a + s) (t : k' ⊗[k] AdjoinRoot P) :
    evalTensorPow k' hx 0 (Algebra.TensorProduct.map
        (FiniteField.frobeniusAlgEquivOfAlgebraic k k' ^ s).toAlgHom (AlgHom.id k _) t) =
      evalTensorPow k' hx a t ^ Fintype.card k ^ s := by
  have : Algebra.IsAlgebraic k k' := Algebra.IsAlgebraic.of_finite k k'
  refine evalTensor_map_frobenius_pow s _ _ ?_ t
  simp only [Nat.card_eq_fintype_card, pow_zero, pow_one]
  rw [← pow_mul, ← pow_add, (TauCeti.FiniteField.pow_card_pow_eq_self_iff hP hx).2 h]


omit [Fintype k'] in
/-- `ψ_0` of the norm `∏_{τ ∈ Gal(k'/k)} (τ ⊗ 1) t` is the product of the Frobenius powers
`ψ_{r l - s}(t) ^ |k| ^ s`, `s < l`, where `r = deg P` and `l = [k' : k]`. -/
theorem evalTensorPow_zero_prod_map [Fintype k] [Finite k'] (hP : Irreducible P)
    (hx : aeval x P = 0) (t : k' ⊗[k] AdjoinRoot P) :
    evalTensorPow k' hx 0
        (∏ τ : k' ≃ₐ[k] k', Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id k _) t) =
      ∏ s : Fin (finrank k k'),
        evalTensorPow k' hx (P.natDegree * finrank k k' - s) t ^ Fintype.card k ^ (s : ℕ) := by
  have : Algebra.IsAlgebraic k k' := Algebra.IsAlgebraic.of_finite k k'
  rw [map_prod, ← Fintype.prod_bijective _
    (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k k') _ _ fun _ ↦ rfl]
  refine Fintype.prod_congr _ _ fun s ↦ evalTensorPow_zero_map_frobenius_pow hP hx ⟨finrank k k',
    Nat.sub_add_cancel (s.isLt.le.trans (Nat.le_mul_of_pos_left _ hP.natDegree_pos))⟩ t

omit [Fintype k'] in
/-- The values of `ψ_a` lie in the field with `(|k| ^ r) ^ (l / d)` elements, where `r = deg P`,
`l = [k' : k]` and `d = gcd(r, l)`. -/
theorem evalTensorPow_pow_eq_self [Finite k'] (hP : Irreducible P) (hx : aeval x P = 0) (a : ℕ)
    (t : k' ⊗[k] AdjoinRoot P) :
    evalTensorPow k' hx a t ^
        (Nat.card k ^ P.natDegree) ^ (finrank k k' / P.natDegree.gcd (finrank k k')) =
      evalTensorPow k' hx a t := by
  have := Fintype.ofFinite k
  have := Fintype.ofFinite k'
  set r := P.natDegree
  set l := finrank k k'
  have hdr : r.gcd l ∣ r := Nat.gcd_dvd_left r l
  have hdl : r.gcd l ∣ l := Nat.gcd_dvd_right r l
  rw [Nat.card_eq_fintype_card, ← pow_mul, ← Nat.mul_div_assoc _ hdl, mul_comm,
    Nat.mul_div_assoc _ hdr, pow_mul, ← Module.card_eq_pow_finrank (K := k) (V := k'),
    evalTensorPow_pow_card_pow]
  refine congrArg (· t) (evalTensorPow_congr hP hx ?_)
  refine (Nat.modEq_zero_iff_dvd.2 ?_).add_left a |>.trans (by rw [add_zero])
  rw [← Nat.mul_div_assoc _ hdr, mul_comm, Nat.mul_div_assoc _ hdl]
  exact dvd_mul_right r _

end FrobeniusConjugates

section Decomposition

variable {k k' K : Type*} [Field k] [Fintype k] [Field k'] [Finite k'] [Algebra k k'] [Field K]
  [Algebra k K] [Algebra k' K] [IsScalarTower k k' K] {P : k[X]} {x : K}

omit [Fintype k] [Finite k'] in
/-- Evaluations at `deg P` distinct roots of an irreducible `P` separate the points of
`k' ⊗_k k[X]/(P)`: in the basis `1 ⊗ X ^ i`, an element killed by them gives a polynomial of
degree `< deg P` with `deg P` roots. -/
theorem eq_zero_of_forall_evalTensor_eq_zero (hP : Irreducible P) {ι : Type*} [Fintype ι]
    {y : ι → K} (hy : ∀ i, aeval (y i) P = 0) (hinj : Function.Injective y)
    (hcard : P.natDegree ≤ Fintype.card ι) {t : k' ⊗[k] AdjoinRoot P}
    (ht : ∀ i, evalTensor (y i) (hy i) t = 0) : t = 0 := by
  classical
  set B := (AdjoinRoot.powerBasis hP.ne_zero).basis.baseChange k'
  set f : k'[X] := ∑ i, C (B.repr t i) * X ^ (i : ℕ)
  have heval (z : K) (hz : aeval z P = 0) : evalTensor z hz t = aeval z f := by
    conv_lhs => rw [← B.sum_repr t]
    simp [B, f, map_sum, Algebra.smul_def, AdjoinRoot.liftAlgHom_root]
  have hdeg : f.natDegree < P.natDegree := by
    by_cases hf : f = 0
    · rw [hf, natDegree_zero]; exact hP.natDegree_pos
    · exact (natDegree_lt_iff_degree_lt hf).2 (degree_sum_fin_lt _)
  have hf : f = 0 := by
    refine (Polynomial.map_eq_zero_iff (algebraMap k' K).injective).1
      (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj (fun i ↦ ?_)
        (natDegree_map_le.trans_lt (hdeg.trans_le hcard)))
    rw [eval_map_algebraMap, ← heval _ (hy i), ht i]
  have hc : B.repr t = 0 := by
    ext i
    have := congrArg (fun p : k'[X] ↦ p.coeff i) hf
    simpa [f, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj] using this
  rw [← B.sum_repr t, hc]
  simp

variable (k') in
omit [Fintype k] [Finite k'] in
/-- The Frobenius conjugates of `x` are roots of `P` in `k'(x)`. -/
theorem aeval_pow_card_pow_mem_adjoin_eq_zero [Finite k] (hx : aeval x P = 0) (a : ℕ) :
    aeval (⟨x ^ Nat.card k ^ a, pow_mem (IntermediateField.mem_adjoin_simple_self k' x) _⟩ :
      k'⟮x⟯) P = 0 := by
  rw [← ZeroMemClass.coe_eq_zero, ← IntermediateField.aeval_coe]
  exact TauCeti.FiniteField.aeval_pow_card_pow_eq_zero hx _

variable (k') in
/-- The `k'`-algebra map `k' ⊗_k k[X]/(P) → k'(x) ^ d`, `d = gcd(deg P, [k' : k])`, whose
`j`-th component is the evaluation `ψ_{deg P - j}` at `x ^ |k| ^ (deg P - j)`. -/
noncomputable def evalTensorPi (hx : aeval x P = 0) :
    k' ⊗[k] AdjoinRoot P →ₐ[k'] (Fin (P.natDegree.gcd (finrank k k')) → k'⟮x⟯) :=
  AlgHom.pi fun j ↦ evalTensor
    (⟨x ^ Nat.card k ^ (P.natDegree - j),
      pow_mem (IntermediateField.mem_adjoin_simple_self k' x) _⟩ : k'⟮x⟯)
    (aeval_pow_card_pow_mem_adjoin_eq_zero k' hx _)

omit [Finite k'] in
/-- The `j`-th component of `evalTensorPi`, seen in `K`, is `ψ_{deg P - j}`. -/
@[simp]
theorem coe_evalTensorPi_apply (hx : aeval x P = 0) (t : k' ⊗[k] AdjoinRoot P)
    (j : Fin (P.natDegree.gcd (finrank k k'))) :
    (evalTensorPi k' hx t j : K) = evalTensorPow k' hx (P.natDegree - j) t :=
  congrArg (· t) (comp_evalTensor (k'⟮x⟯.val) _ (aeval_pow_card_pow_mem_adjoin_eq_zero k' hx _))

/-- **The torus of `k' ⊗_k k[X]/(P)` splits.** For `P` irreducible with root `x ∈ K` and
`d = gcd(deg P, [k' : k])`, the map `t ↦ (ψ_{deg P - j} t)_{j < d}` is an isomorphism of
`k' ⊗_k k[X]/(P)` onto `k'(x) ^ d`. -/
theorem bijective_evalTensorPi (hP : Irreducible P) (hx : aeval x P = 0) :
    Function.Bijective (evalTensorPi k' hx) := by
  classical
  have := Fintype.ofFinite k'
  set r := P.natDegree
  set l := finrank k k'
  have hr0 : 0 < r := hP.natDegree_pos
  have hdr : r.gcd l ∣ r := Nat.gcd_dvd_left r l
  have hxint : IsIntegral k' x :=
    (IsAlgebraic.isIntegral ⟨P, hP.ne_zero, hx⟩).tower_top
  have : FiniteDimensional k' k'⟮x⟯ := IntermediateField.adjoin.finiteDimensional hxint
  have : Module.Finite k (AdjoinRoot P) := (AdjoinRoot.powerBasis hP.ne_zero).finite
  have hinj : Function.Injective (evalTensorPi k' hx) := by
    refine (injective_iff_map_eq_zero _).2 fun t ht ↦ ?_
    have hzero (j : Fin (r.gcd l)) : evalTensorPow k' hx (r - j) t = 0 := by
      rw [← coe_evalTensorPi_apply, ht]
      rfl
    refine eq_zero_of_forall_evalTensor_eq_zero hP (ι := Fin (r.gcd l) × Fin (r / r.gcd l))
      (y := fun p ↦ x ^ Nat.card k ^ (r - p.1 + l * p.2))
      (fun p ↦ TauCeti.FiniteField.aeval_pow_card_pow_eq_zero hx _) (fun p p' h ↦ ?_) ?_
      fun p ↦ ?_
    · obtain ⟨⟨j, hj⟩, ⟨v, hv⟩⟩ := p
      obtain ⟨⟨j', hj'⟩, ⟨v', hv'⟩⟩ := p'
      have hjr : j ≤ r := hj.le.trans (Nat.le_of_dvd hr0 hdr)
      have hj'r : j' ≤ r := hj'.le.trans (Nat.le_of_dvd hr0 hdr)
      simp only [Nat.card_eq_fintype_card] at h
      have h1 := ((TauCeti.FiniteField.pow_card_pow_eq_pow_card_pow_iff hP hx).1 h).add_right
        (j + j')
      have h2 : r + (j' + l * v) ≡ r + (j + l * v') [MOD r] := by
        convert h1 using 1 <;> omega
      obtain ⟨rfl, rfl⟩ := Nat.eq_and_eq_of_add_mul_modEq hr0 hj' hj hv hv'
        (Nat.ModEq.add_left_cancel' r h2)
      rfl
    · exact (by simp [Nat.mul_div_cancel' hdr] :
        Fintype.card (Fin (r.gcd l) × Fin (r / r.gcd l)) = r).ge
    · rw [show evalTensor _ _ t = evalTensorPow k' hx (r - p.1 + l * p.2) t from rfl,
        ← evalTensorPow_pow_card_pow, hzero, zero_pow (pow_ne_zero _ Fintype.card_ne_zero)]
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (evalTensorPi k' hx).toLinearMap) ?_).1 hinj⟩
  rw [Module.finrank_baseChange, (AdjoinRoot.powerBasis hP.ne_zero).finrank,
    AdjoinRoot.powerBasis_dim, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, IntermediateField.adjoin.finrank hxint,
    hP.natDegree_minpoly_baseChange hx, Nat.mul_div_cancel' hdr]

end Decomposition
end AdjoinRoot
