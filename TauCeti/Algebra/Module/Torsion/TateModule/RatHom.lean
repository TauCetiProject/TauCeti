/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.TateModule

import TauCeti.Algebra.Group.Hom.CompatibleRoots
import TauCeti.Data.Nat.Prime.Basic
import TauCeti.GroupTheory.Divisible.Rat

/-!
# Homomorphisms from `ℚ` vanishing at `1` and the Tate modules at all primes

For an abelian group `A`, a homomorphism `χ : ℚ →+ A` with `χ 1 = 0` is a homomorphism
`ℚ/ℤ →+ A`. For a natural number `ℓ`, its values `χ (1 / ℓ ^ k)` form a point of the `ℓ`-adic
Tate module `TauCeti.TateModule ℓ A = lim_k A[ℓ ^ k]`. Over all primes `ℓ` these points determine
`χ`, and every family of points comes from some `χ`: the group of such `χ` is the product over all
primes `ℓ` of the Tate modules `T_ℓ A`. For `A` the units of a ring, this identifies the Tate
module `Hom(ℚ/ℤ, Rˣ)` of the multiplicative group with the product of its `ℓ`-adic Tate modules
`T_ℓ(Rˣ) = lim_k μ_{ℓ ^ k}(R)`.

The inverse sends a family `(x_ℓ)_ℓ` to the homomorphism given at `1 / n` by the sum, over the
primes `ℓ` dividing `n`, of `u⁻¹ • x_{ℓ, v}`, where `n = ℓ ^ v * u` with `u` prime to `ℓ` and `u⁻¹`
is the inverse of `u` in `ℤ_[ℓ]`.

## Main definitions

* `TauCeti.TateModule.ofRatKer ℓ`: the homomorphism `χ ↦ (χ (1 / ℓ ^ k))_k` from the
  homomorphisms `ℚ →+ A` vanishing at `1` to `TauCeti.TateModule ℓ A`.
* `TauCeti.ratKerEquivPiTateModule A`: the group of homomorphisms `ℚ →+ A` vanishing at `1` is
  isomorphic to the product of the Tate modules `TauCeti.TateModule ℓ A` over all primes `ℓ`,
  through `χ ↦ (ℓ ↦ TauCeti.TateModule.ofRatKer ℓ χ)`.

## Main results

* `TauCeti.TateModule.coe_proj_ofRatKer`: the `k`-th component of `ofRatKer ℓ χ` is
  `χ (1 / ℓ ^ k)`.
* `TauCeti.TateModule.map_ofRatKer`: `ofRatKer` is natural in `A`.
* `TauCeti.ratKerEquivPiTateModule_apply`,
  `TauCeti.ratKerEquivPiTateModule_symm_apply_inv_pow`: the isomorphism and its inverse on the
  values `χ (1 / ℓ ^ k)`.

## References

* J. S. Milne, *Étale Cohomology*, Princeton University Press (1980), the Tate module of the
  multiplicative group.
-/

public section

noncomputable section

variable {A : Type*} [AddCommGroup A]

namespace TauCeti

namespace TateModule

variable (ℓ : ℕ)

/-- The point `(χ (1 / ℓ ^ k))_k` of the `ℓ`-adic Tate module of `A` attached to a homomorphism
`χ : ℚ →+ A` with `χ 1 = 0`. -/
def ofRatKer : (AddMonoidHom.eval (1 : ℚ) : (ℚ →+ A) →+ A).ker →+ TateModule ℓ A :=
  lift (fun k ↦ ((AddMonoidHom.eval ((ℓ ^ k : ℕ) : ℚ)⁻¹).comp
      (AddMonoidHom.eval (1 : ℚ) : (ℚ →+ A) →+ A).ker.subtype).codRestrict _
        fun χ ↦ AddSubgroup.torsionBy.nsmul_iff.mpr
          (nsmul_apply_inv_natCast_eq_zero (AddMonoidHom.mem_ker.mp χ.property) _))
    fun k ↦ AddMonoidHom.ext fun χ ↦ Subtype.ext <| by
      simpa using nsmul_apply_inv_pow_succ (AddMonoidHom.mem_ker.mp χ.property) ℓ k

variable {ℓ}

/-- The `k`-th component of `ofRatKer ℓ χ` is `χ (1 / ℓ ^ k)`. -/
@[simp]
theorem coe_proj_ofRatKer (χ : (AddMonoidHom.eval (1 : ℚ) : (ℚ →+ A) →+ A).ker) (k : ℕ) :
    (proj k (ofRatKer ℓ χ) : A) = χ.val ((ℓ : ℚ) ^ k)⁻¹ := by
  rw [ofRatKer, ← AddMonoidHom.comp_apply, proj_lift]
  simp

/-- `ofRatKer` is natural: if `ψ = f ∘ χ` for an additive map `f : A →+ B`, then the point of the
Tate module of `B` attached to `ψ` is the image under `TateModule.map f` of the point attached to
`χ`. -/
theorem map_ofRatKer {B : Type*} [AddCommGroup B] (f : A →+ B)
    {χ : (AddMonoidHom.eval (1 : ℚ) : (ℚ →+ A) →+ A).ker}
    {ψ : (AddMonoidHom.eval (1 : ℚ) : (ℚ →+ B) →+ B).ker} (h : ∀ q, ψ.val q = f (χ.val q)) :
    map f (ofRatKer ℓ χ) = ofRatKer ℓ ψ :=
  ext fun k ↦ Subtype.ext <| by rw [proj_map, levelMap_apply, coe_proj_ofRatKer,
    coe_proj_ofRatKer, h]

variable {p : Nat.Primes}

/-- The `p`-part of the value at `1 / n` of the homomorphism attached to `x ∈ T_p A`: writing
`n = p ^ v * u` with `u` prime to `p`, it is `u⁻¹ • x_v`, with `u⁻¹ ∈ ℤ_[p]`. -/
private def ratKerComponent (x : TateModule p A) (n : ℕ) : A :=
  proj (n.factorization p) (Ring.inverse ((ordCompl[p] n : ℕ) : ℤ_[p]) • x)

private theorem ratKerComponent_eq_zero (x : TateModule p A) {n : ℕ} (h : ¬(p : ℕ) ∣ n) :
    ratKerComponent x n = 0 := by
  rw [ratKerComponent, Nat.factorization_eq_zero_of_not_dvd h, coe_proj_zero]

private theorem ratKerComponent_pow (x : TateModule p A) (k : ℕ) :
    ratKerComponent x ((p : ℕ) ^ k) = proj k x := by
  rw [ratKerComponent, Nat.ordCompl_self_pow p.prop, Nat.factorization_pow_self p.prop,
    Nat.cast_one, Ring.inverse_one, one_smul]

/-- The `p`-parts are compatible: `m • c (m * n) = c n`. -/
private theorem nsmul_ratKerComponent (x : TateModule p A) {m : ℕ} (hm : m ≠ 0) (n : ℕ) :
    m • ratKerComponent x (m * n) = ratKerComponent x n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ratKerComponent]
  have hunit : IsUnit ((ordCompl[p] m : ℕ) : ℤ_[p]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr (Nat.coprime_ordCompl p.prop hm))
  have hv : (m * n).factorization p = n.factorization p + m.factorization p := by
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply, add_comm]
  have hmu : m = ordCompl[p] m * ordProj[p] m :=
    (Nat.ordProj_mul_ordCompl_eq_self m p).symm.trans (mul_comm _ _)
  have hinv : Ring.inverse ((ordCompl[p] (m * n) : ℕ) : ℤ_[p]) =
      Ring.inverse ((ordCompl[p] n : ℕ) : ℤ_[p]) * Ring.inverse ((ordCompl[p] m : ℕ) : ℤ_[p]) := by
    rw [Nat.ordCompl_mul, Nat.cast_mul, Ring.mul_inverse_rev]
  -- Write `m = u * p ^ a` with `p ∤ u`.
  set u := ordCompl[p] m
  set a := m.factorization p
  set c := Ring.inverse ((ordCompl[p] n : ℕ) : ℤ_[p])
  -- The factor `u` cancels its inverse in `ℤ_[p]`.
  have hcancel : (u : ℤ_[p]) • (c * Ring.inverse (u : ℤ_[p])) • x = c • x := by
    rw [smul_smul, mul_left_comm, Ring.mul_inverse_cancel _ hunit, mul_one]
  calc m • ratKerComponent x (m * n)
      = u • (p : ℕ) ^ a •
          (proj (n.factorization p + a) ((c * Ring.inverse (u : ℤ_[p])) • x) : A) := by
        rw [ratKerComponent, hinv, hv, ← mul_smul, ← hmu]
    -- The factor `p ^ a` moves down `a` levels.
    _ = u • (proj (n.factorization p) ((c * Ring.inverse (u : ℤ_[p])) • x) : A) := by
        rw [← coe_proj_eq_pow_nsmul]
    _ = ratKerComponent x n := by
        rw [ratKerComponent, ← hcancel, Nat.cast_smul_eq_nsmul, map_nsmul, AddSubgroup.coe_nsmul]

/-- The primes dividing `n`, as a finite set of `Nat.Primes`. -/
private def primesDvd (n : ℕ) : Finset Nat.Primes :=
  n.primeFactors.subtype Nat.Prime

private theorem mem_primesDvd {n : ℕ} (hn : n ≠ 0) {ℓ : Nat.Primes} :
    ℓ ∈ primesDvd n ↔ (ℓ : ℕ) ∣ n := by
  unfold primesDvd
  exact Finset.mem_subtype.trans (by simp [Nat.mem_primeFactors, ℓ.prop, hn])

/-- The value at `1 / n` of the homomorphism attached to a family `x` of points of the Tate
modules at all primes: the sum of the `ℓ`-parts over the primes `ℓ` dividing `n`. -/
private def ratKerRoot (x : ∀ ℓ : Nat.Primes, TateModule ℓ A) (n : ℕ) : A :=
  ∑ ℓ ∈ primesDvd n, ratKerComponent (x ℓ) n

private theorem nsmul_ratKerRoot (x : ∀ ℓ : Nat.Primes, TateModule ℓ A) {m : ℕ}
    (hm : m ≠ 0) (n : ℕ) : m • ratKerRoot x (m * n) = ratKerRoot x n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ratKerRoot, ratKerComponent]
  rw [ratKerRoot, ratKerRoot, Finset.smul_sum]
  simp_rw [nsmul_ratKerComponent _ hm n]
  -- The primes dividing `m * n` but not `n` contribute `0`.
  refine (Finset.sum_subset (Finset.subtype_mono
    (Nat.primeFactors_mono (dvd_mul_left n m) (mul_ne_zero hm hn))) fun ℓ _ hℓ ↦ ?_).symm
  exact ratKerComponent_eq_zero _ fun hdvd ↦ hℓ ((mem_primesDvd hn).mpr hdvd)

private theorem ratKerRoot_compat (x : ∀ ℓ : Nat.Primes, TateModule ℓ A) (m n : ℕ+) :
    Multiplicative.ofAdd (ratKerRoot x (m * n : ℕ+)) ^ (m : ℕ) =
      Multiplicative.ofAdd (ratKerRoot x n) := by
  rw [← ofAdd_nsmul, PNat.mul_coe, nsmul_ratKerRoot x m.ne_zero]

/-- The homomorphism `ℚ →+ A` attached to a family of points of the Tate modules at all
primes, built from the compatible values `ratKerRoot x n` at `1 / n`. -/
private def ratKerHom (x : ∀ ℓ : Nat.Primes, TateModule ℓ A) : ℚ →+ A :=
  (AddMonoidHom.toMultiplicative (α := ℚ) (β := A)).symm (ratHomOfCompatibleRoots
    (fun n ↦ Multiplicative.ofAdd (ratKerRoot x n)) (ratKerRoot_compat x))

private theorem ratKerHom_apply_inv (x : ∀ ℓ : Nat.Primes, TateModule ℓ A) (n : ℕ+) :
    ratKerHom x ((n : ℕ) : ℚ)⁻¹ = ratKerRoot x n := by
  rw [ratKerHom, AddMonoidHom.toMultiplicative_symm_apply_apply,
    ratHomOfCompatibleRoots_ofAdd_inv_natCast, toAdd_ofAdd]

private theorem ratKerRoot_pow (x : ∀ ℓ : Nat.Primes, TateModule ℓ A) (ℓ : Nat.Primes)
    (k : ℕ) : ratKerRoot x ((ℓ : ℕ) ^ k) = proj k (x ℓ) := by
  have hn : (ℓ : ℕ) ^ k ≠ 0 := pow_ne_zero k ℓ.prop.ne_zero
  -- Only `ℓ` itself can divide `ℓ ^ k`, so every other summand vanishes.
  have hzero (ℓ' : Nat.Primes) (h : ℓ' ≠ ℓ) : ratKerComponent (x ℓ') ((ℓ : ℕ) ^ k) = 0 :=
    ratKerComponent_eq_zero _ fun hdvd ↦ h <| Subtype.ext <|
      (Nat.prime_dvd_prime_iff_eq ℓ'.prop ℓ.prop).mp (ℓ'.prop.dvd_of_dvd_pow hdvd)
  rw [ratKerRoot, Finset.sum_eq_single ℓ (fun ℓ' _ h ↦ hzero ℓ' h), ratKerComponent_pow]
  intro hℓ
  rcases k with _ | k
  · exact ratKerComponent_eq_zero _ (by simpa using ℓ.prop.not_dvd_one)
  · exact absurd ((mem_primesDvd hn).mpr (dvd_pow_self _ (Nat.succ_ne_zero k))) hℓ

/-- The homomorphism `ℚ →+ A`, vanishing at `1`, attached to a family of points of the Tate
modules at all primes. -/
private def ratKerOfPi (x : ∀ ℓ : Nat.Primes, TateModule ℓ A) :
    (AddMonoidHom.eval (1 : ℚ) : (ℚ →+ A) →+ A).ker :=
  ⟨ratKerHom x, by
    have h := ratKerHom_apply_inv x 1
    rw [PNat.one_coe, Nat.cast_one, inv_one] at h
    rw [AddMonoidHom.mem_ker, AddMonoidHom.eval_apply_apply, h, ratKerRoot]
    exact Finset.sum_eq_zero fun ℓ _ ↦ ratKerComponent_eq_zero _ ℓ.prop.not_dvd_one⟩

private theorem ratKerOfPi_val (x : ∀ ℓ : Nat.Primes, TateModule ℓ A) :
    (ratKerOfPi x).val = ratKerHom x :=
  rfl

private theorem ratKerOfPi_apply_inv_pow (x : ∀ ℓ : Nat.Primes, TateModule ℓ A)
    (ℓ : Nat.Primes) (k : ℕ) : (ratKerOfPi x).val ((ℓ : ℚ) ^ k)⁻¹ = proj k (x ℓ) := by
  rw [ratKerOfPi_val]
  have h := (ratKerHom_apply_inv x ⟨(ℓ : ℕ) ^ k, pow_pos ℓ.prop.pos k⟩).trans
    (ratKerRoot_pow x ℓ k)
  rw [PNat.mk_coe, Nat.cast_pow] at h
  exact h

/-- A homomorphism `χ : ℚ →+ A` with `χ 1 = 0` vanishing at every `1 / ℓ ^ k`, `ℓ` prime, is
zero. -/
private theorem eq_zero_of_forall_ofRatKer_eq_zero
    (χ : (AddMonoidHom.eval (1 : ℚ) : (ℚ →+ A) →+ A).ker)
    (h : ∀ ℓ : Nat.Primes, ofRatKer ℓ χ = 0) : χ = 0 := by
  have hinv (n : ℕ) : χ.val (n : ℚ)⁻¹ = 0 := by
    induction n using Nat.recOnPosPrimePosCoprime with
    | prime_pow p k hp _ =>
      simpa using congrArg (fun y ↦ (proj k y : A)) (h ⟨p, hp⟩)
    | zero => simp
    | one =>
      rw [Nat.cast_one, inv_one]
      exact χ.property
    | coprime a b ha hb hab iha ihb =>
      obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hab
      -- Bézout: `1 / (a * b) = u / b + v / a` when `u * a + v * b = 1`.
      have hq : ((a * b : ℕ) : ℚ)⁻¹ = u • (b : ℚ)⁻¹ + v • (a : ℚ)⁻¹ := by
        have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have huv' : (u : ℚ) * a + v * b = 1 := by exact_mod_cast huv
        rw [zsmul_eq_mul, zsmul_eq_mul, Nat.cast_mul]
        field_simp
        linear_combination -huv'
      rw [hq, map_add, map_zsmul, map_zsmul, iha, ihb]
      simp
  refine Subtype.ext (AddMonoidHom.ext fun q ↦ ?_)
  have hq : q = q.num • (q.den : ℚ)⁻¹ := by
    rw [zsmul_eq_mul, ← div_eq_mul_inv, Rat.num_div_den]
  rw [ZeroMemClass.coe_zero, AddMonoidHom.zero_apply, hq, map_zsmul, hinv, smul_zero]

end TateModule

open TateModule

variable (A) in
/-- **The Tate module `Hom(ℚ/ℤ, A)` is the product of the `ℓ`-adic Tate modules.** The group of
homomorphisms `χ : ℚ →+ A` with `χ 1 = 0` is isomorphic to the product over all primes `ℓ` of
the Tate modules `T_ℓ A = lim_k A[ℓ ^ k]`, through `χ ↦ (ℓ ↦ (χ (1 / ℓ ^ k))_k)`. -/
def ratKerEquivPiTateModule :
    (AddMonoidHom.eval (1 : ℚ) : (ℚ →+ A) →+ A).ker ≃+ ∀ ℓ : Nat.Primes, TateModule ℓ A :=
  AddEquiv.ofBijective (AddMonoidHom.pi fun ℓ : Nat.Primes ↦ ofRatKer ℓ)
    ⟨(injective_iff_map_eq_zero _).mpr fun χ hχ ↦
        eq_zero_of_forall_ofRatKer_eq_zero χ fun ℓ ↦ congrFun hχ ℓ,
      fun x ↦ ⟨ratKerOfPi x, funext fun ℓ ↦ ext fun k ↦ Subtype.ext <| by
        simp [ratKerOfPi_apply_inv_pow]⟩⟩

/-- The component at `ℓ` of `ratKerEquivPiTateModule A χ` is `ofRatKer ℓ χ`, the point
`(χ (1 / ℓ ^ k))_k`. -/
@[simp]
theorem ratKerEquivPiTateModule_apply (χ : (AddMonoidHom.eval (1 : ℚ) : (ℚ →+ A) →+ A).ker)
    (ℓ : Nat.Primes) : ratKerEquivPiTateModule A χ ℓ = ofRatKer ℓ χ := by
  rw [ratKerEquivPiTateModule]
  exact congrFun (AddEquiv.ofBijective_apply _ _ χ) ℓ

/-- The homomorphism attached to a family `x` of points of the Tate modules sends `1 / ℓ ^ k` to
the `k`-th component of `x ℓ`. -/
@[simp]
theorem ratKerEquivPiTateModule_symm_apply_inv_pow (x : ∀ ℓ : Nat.Primes, TateModule ℓ A)
    (ℓ : Nat.Primes) (k : ℕ) :
    ((ratKerEquivPiTateModule A).symm x).val ((ℓ : ℚ) ^ k)⁻¹ = proj k (x ℓ) := by
  rw [← coe_proj_ofRatKer, ← ratKerEquivPiTateModule_apply, AddEquiv.apply_symm_apply]

end TauCeti
